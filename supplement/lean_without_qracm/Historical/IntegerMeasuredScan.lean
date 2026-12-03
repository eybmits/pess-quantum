import Historical.IntegerMeasuredRead
import Historical.IntegerHeadlineLifts

/-! Recover original mask pairs after one real measurement, including all
integer lifts. The primary table and the correction transitions are shared
between all visits to (target,label,rank). -/
namespace PESS.IntegerMeasuredScan
open PivotAccess IntegerMeasuredRead IntegerHeadlinePrimary IntegerHeadlineRecovery
open CorrectionRank CorrectionAccess DictionaryWords CountingEncoding CountingAutomaton CountingDigits
open IntegerHeadlineLifts IntegerHeadlineBudget
open scoped BigOperators

abbrev Address (t : ℕ) := ℤ × Fin t × ℕ

def visits (targets : List ℤ) (t cap : ℕ) : List (Address t) :=
  targets.flatMap fun v => (List.finRange t).flatMap fun i => (List.range cap).map fun j => (v,i,j)

theorem visits_length (ts : List ℤ) (t cap : ℕ) : (visits ts t cap).length = ts.length*(t*cap) := by
  induction ts with
  | nil => simp [visits]
  | cons x xs ih =>
    simp [visits,List.length_flatMap,Nat.succ_mul] at ih ⊢
    omega

def addressRead {p m t : ℕ} [NeZero m] (F : IntegerRunResources.Tables p m)
    (ws os : List ℕ) (steps : List (Step (2*m))) (cap : ℕ) (a : Address t) : Option MaskPair × ℕ :=
  match F.rows[a.2.1.val]? with
  | none => (none,8)
  | some row =>
    let hit := queryCost ws os row.2.primary (F.correction (a.1-row.1.val)) steps cap a.2.2 a.1
    (hit.1, hit.2+8)

variable (ws os : List ℕ) (p d w : ℕ) [NeZero (modulus ws p)] [NeZero (modulus [] p)]
variable {t : ℕ} (tape : Fin t → Fin p)

private abbrev tab := IntegerRunResources.build ws os p 1 d w tape
private abbrev transitions := boxSteps (CorrectionAccess.digits ws os p)
private abbrev one := @addressRead p (modulus ws p) t _ (tab ws os p d w tape) ws os (transitions ws os p)

theorem one_value (cap : ℕ) (a : Address t) : (one ws os p d w tape cap a).1 =
    read (build ws os p d w tape) ws os cap a.1 a.2.1.val a.2.2 := by
  rw [read_slot]
  simp only [one,addressRead,tab,IntegerRunResources.build,Array.getElem?_ofFn,dite_eq_left a.2.1.isLt]
  apply query_value

theorem one_work (cap : ℕ) (a : Address t) : (one ws os p d w tape cap a).2 ≤
    12*(2*ws.length+os.length)+5*(ws.length+os.length)+7*ws.length+3*os.length+ws.sum.size+52 := by
  simp only [one,addressRead,tab,IntegerRunResources.build,Array.getElem?_ofFn,dite_eq_left a.2.1.isLt]
  apply (Nat.add_le_add_right (query_work ..) 8).trans
  dsimp only [select,IntegerRunResources.prepareRow]
  obtain ⟨h,l⟩ := IntegerRunResources.digit_lengths ws os p
  rw [h,l]

private def collect {α : Type} (f : α → Option MaskPair × ℕ) :
    List α → List MaskPair × ℕ
  | [] => ([],0)
  | x::xs =>
    let item := f x
    let tail := collect f xs
    (match item.1 with | none => tail.1 | some y => y::tail.1, 4+item.2+tail.2)

private theorem collect_val {α : Type} (f : α → Option MaskPair × ℕ) (xs : List α) :
    (collect f xs).1 = xs.filterMap (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : (f x).1 <;> simp [collect,h,ih]

private theorem collect_work {α : Type} (f : α → Option MaskPair × ℕ) (xs : List α) (B : ℕ)
    (bound : ∀a, (f a).2 ≤ B) : (collect f xs).2 ≤ (B+4)*xs.length := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    have := bound x
    simp only [collect,List.length_cons,Nat.mul_succ]
    omega

def gatherTable {m : ℕ} [NeZero m] (F : IntegerRunResources.Tables p m)
    (steps : List (Step (2*m))) (cap : ℕ) (ts : List ℤ) :=
  collect (addressRead (t:=t) F ws os steps cap) (visits ts t cap)

def gathered (cap : ℕ) (ts : List ℤ) :=
  gatherTable (t:=t) ws os p (tab ws os p d w tape) (transitions ws os p) cap ts

theorem gathered_value (cap : ℕ) (ts : List ℤ) : (gathered ws os p d w tape cap ts).1 =
    candidates (build ws os p d w tape) ws os t cap ts := by
  change (collect (one ws os p d w tape cap) (visits ts t cap)).1 = _
  simp only [collect_val,visits,candidates,List.filterMap_flatMap,List.filterMap_map,
    Function.comp_def,one_value]
  congr 1
  funext v
  have vals : (List.finRange t).map Fin.val = List.range t := by
    apply List.ext_getElem <;> simp
  rw [← vals, List.flatMap_map]

theorem gathered_work (cap : ℕ) (ts : List ℤ) :
    (gathered ws os p d w tape cap ts).2 ≤
    (12*(2*ws.length+os.length)+5*(ws.length+os.length)+7*ws.length+3*os.length+ws.sum.size+56)*
      (ts.length*(t*cap)) := by
  exact (collect_work _ _ _ (one_work ws os p d w tape cap)).trans_eq (by rw [visits_length])

/-- Original modulus, exact original order of the pair, and a stored primary
table for the entire read phase. -/
def recover (cap limit q r : ℕ) :=
  let F := tab ws os p d w tape
  match IntegerRunResources.early F with
  | some z => some (liftEarly os z)
  | none => (scan (gatherTable (t:=t) ws os p F (transitions ws os p) cap (lifts q r limit)).1).1

theorem recover_eq (cap limit q r : ℕ) : recover ws os p d w tape cap limit q r =
    findPair (build ws os p d w tape) ws os t cap (lifts q r limit) (residue q) := by
  rw [findPair_exact,recover]
  change (match IntegerRunResources.early (tab ws os p d w tape) with
    | some z => some (liftEarly os z)
    | none => (scan (gathered ws os p d w tape cap (lifts q r limit)).1).1) = _
  simp only [tab,IntegerRunResources.early_eq,gathered_value]
  cases early (build ws os p d w tape) <;> rfl

end PESS.IntegerMeasuredScan
