import Historical.IntegerRunResourcesEnvelope

/-! Costed stable sorting of precomputed subset sums and a duplicate-safe
linear scan. Sorting compares only integer keys and scanning checks the actual
bits of masks. The returned pair agrees with the dense experiment. -/
namespace PESS.IntegerRunResources
open IntegerHeadlinePrimary IntegerHeadlineBatches PivotAccess PaperBirthday ResidueFamily
open PESSProof.Integer

abbrev Entry := ℤ × Mask

def entry (ws : List ℕ) (x : Mask) : Entry := (pivotKey ws x,x)

def decorate (ws : List ℕ) : List Mask → List Entry × ℕ
  | [] => ([],1)
  | x::xs =>
    let key := sumKey ws x
    let rest := decorate ws xs
    (((key.1:ℤ),x)::rest.1,key.2+rest.2+1)

theorem decorate_value (ws : List ℕ) (xs : List Mask) : (decorate ws xs).1 = xs.map (entry ws) := by
  induction xs <;> simp_all [decorate,entry,pivotKey,sumKey_value]

theorem decorate_work (ws : List ℕ) (xs : List Mask) :
    (decorate ws xs).2 ≤ (ws.length+2)*xs.length+1 := by
  induction xs with
  | nil => simp [decorate]
  | cons x xs ih =>
    have hh := sumKey_work ws x
    simp only [decorate,List.length_cons,Nat.mul_succ]; omega

def checkAdjacent : List Entry → Option (Mask × Mask) × ℕ
  | [] | [_] => (none,1)
  | a::b::xs =>
    if a.1=b.1 then
      let same := equalBits a.2 b.2
      if same.1 then
        let next := checkAdjacent (b::xs)
        (next.1,same.2+next.2+2)
      else (some (a.2,b.2),same.2+2)
    else
      let next := checkAdjacent (b::xs)
      (next.1,next.2+1)

theorem adjacent_value (ws : List ℕ) (xs : List Mask) :
    (checkAdjacent (xs.map (entry ws))).1 = (adjacent (pivotKey ws) xs).1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      by_cases hk : pivotKey ws a=pivotKey ws b <;> by_cases he : a=b <;>
        simp_all [checkAdjacent,adjacent,entry,equalBits_value]

theorem checkAdjacent_work (h : ℕ) (xs : List Entry) (bounded : ∀ x ∈ xs,x.2.length≤h) :
    (checkAdjacent xs).2 ≤ (h+3)*xs.length+1 := by
  induction xs with
  | nil => simp [checkAdjacent]
  | cons a xs ih =>
    cases xs with
    | nil => simp [checkAdjacent]
    | cons b ys =>
      have hn := ih (fun x hx => bounded x (by simp [hx]))
      have ha := bounded a (by simp)
      have he := equalBits_work a.2 b.2
      simp only [checkAdjacent,List.length_cons,Nat.mul_succ] at *
      split_ifs <;> omega

def byKey (a b : Entry) := decide (a.1≤b.1)

def terminal (ws : List ℕ) (xs : List Mask) : Option (Mask × Mask) × ℕ :=
  let raw := decorate ws xs
  let sorted := SortCost.sortWithCost byKey raw.1
  let xy := checkAdjacent sorted.1
  (xy.1,raw.2+sorted.2+xy.2)

theorem terminal_value (ws : List ℕ) (xs : List Mask) :
    (terminal ws xs).1 = (sortScan (pivotKey ws) xs).1 := by
  have commute := List.map_mergeSort (l := xs) (f := entry ws)
    (r := fun x y => decide (pivotKey ws x≤pivotKey ws y)) (s := byKey) (fun _ _ _ _ => rfl)
  simpa only [terminal,sortScan,decorate_value,SortCost.sort_output,←commute] using
    adjacent_value ws (xs.mergeSort (fun a b => decide (pivotKey ws a≤pivotKey ws b)))

theorem terminal_work (ws : List ℕ) (xs : List Mask) (valid : ∀ x∈xs,x.length≤ws.length) :
    (terminal ws xs).2 ≤ (5*(xs.length.log2+1)+2*ws.length+5)*xs.length+2 := by
  let raw := (decorate ws xs).1
  let sorted := (SortCost.sortWithCost byKey raw).1
  have len : raw.length=xs.length := by simp [raw,decorate_value]
  have slen : sorted.length=xs.length := (SortCost.sort_length byKey raw).trans len
  have keep (z : Entry) (hz : z∈sorted) : z.2.length≤ ws.length := by
    have perm : sorted.Perm raw := by simpa [sorted,SortCost.sort_output] using List.mergeSort_perm raw byKey
    have hmem := perm.mem_iff.mp hz
    rw [show raw=xs.map (entry ws) from decorate_value ..] at hmem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hmem
    exact valid x hx
  have a := decorate_work ws xs
  have b := SortCost.sort_work_bound byKey raw
  have c := checkAdjacent_work ws.length sorted keep
  rw [len] at b
  rw [slen] at c
  change (decorate ws xs).2+(SortCost.sortWithCost byKey raw).2+(checkAdjacent sorted).2 ≤ _
  nlinarith

def fullFinish (ws : List ℕ) (B : DensePlan Mask) (k : ℕ) (e : B.History k) :=
  match B.early e.1.1 with
  | some xy => (some xy,1)
  | none => terminal ws (decodedTapes (B.decode e.1.1 e.1.2) e.2)

theorem fullFinish_value (ws : List ℕ) (B : DensePlan Mask) (k : ℕ) (e : B.History k) :
    (fullFinish ws B k e).1 = (finish B k (pivotKey ws) e).1 := by
  cases he : B.early e.1.1 <;> simp only [fullFinish,finish,he,terminal_value]

theorem fullFinish_work (ws os : List ℕ) (C : Parameters ws os) (k : ℕ)
    (e : C.flatPlan.History k) :
    (fullFinish (ws++os) C.flatPlan k e).2 ≤
      (5*((2*k).log2+1)+2*(ws++os).length+5)*(2*k)+2 := by
  simp only [fullFinish]
  split
  · dsimp only; omega
  · let xs := decodedTapes (C.flatPlan.decode e.1.1 e.1.2) e.2
    have hlen := retained_le_draws (C.flatPlan.decode e.1.1 e.1.2) e.2
    change xs.length ≤ 2*k at hlen
    have hlog : xs.length.log2 ≤ (2*k).log2 := by
      simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right (b:=2) hlen
    apply (terminal_work (ws++os) xs ?_).trans
    · gcongr
    · intro x hx
      obtain ⟨a,_,hit⟩ := List.mem_filterMap.mp hx
      obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hit
      have ⟨lh,lo⟩ := C.decode_sound _ _ _ hy
      simp [merge,lh,lo]


def lengthIs {α : Type} : ℕ → List α → Bool × ℕ
  | 0, [] => (true,1)
  | n+1, _::xs => let out := lengthIs n xs; (out.1,out.2+1)
  | _,_ => (false,1)

theorem lengthIs_value {α : Type} (n : ℕ) (xs : List α) :
    (lengthIs n xs).1=true ↔ xs.length=n := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [lengthIs]
  | succ n ih => cases xs <;> simp [lengthIs,ih]

theorem lengthIs_work {α : Type} (n : ℕ) (xs : List α) :
    (lengthIs n xs).2≤n+1 := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs with
    | nil => simp [lengthIs]
    | cons a xs => simpa [lengthIs] using ih xs

/-- A flat mask array supports a single membership test at every output position. -/
def mark (m : ℕ) (x : Mask) : Finset (Fin m) × ℕ :=
  let bits := x.toArray
  (Finset.univ.filter (fun i : Fin m => bits[i.val]!), x.length+3*m+2)

theorem mark_value (m : ℕ) (x : Mask) : (mark m x).1 = IntegerHeadlineMasks.positions m x := by
  simp only [mark,IntegerHeadlineMasks.positions,List.getElem!_toArray]

def finalCheck (ws : List ℕ) (z : Mask × Mask) : Option (IntegerDenseRun.Pair ws.length) × ℕ :=
  let l := lengthIs ws.length z.1
  let r := lengthIs ws.length z.2
  if l.1 && r.1 then
    let sk := sumKey ws z.1
    let tk := sumKey ws z.2
    let equal := equalBits z.1 z.2
    let cost := l.2+r.2+sk.2+tk.2+equal.2+5
    if !equal.1 && (sk.1==tk.1) then
      let s := mark ws.length z.1
      let t := mark ws.length z.2
      (some (s.1,t.1),cost+s.2+t.2)
    else (none,cost)
  else (none,l.2+r.2+2)

theorem finalCheck_value (ws : List ℕ) (z : Mask × Mask) :
    (finalCheck ws z).1=IntegerDenseRun.check ws z := by
  by_cases ha : z.1.length=ws.length <;> by_cases hb : z.2.length=ws.length <;>
    simp [finalCheck,IntegerDenseRun.check,lengthIs_value,ha,hb,mark_value,
      pivotKey,sumKey_value,equalBits_value]
  split <;> simp_all

theorem finalCheck_work (ws : List ℕ) (z : Mask × Mask) : (finalCheck ws z).2 ≤ 14*ws.length+16 := by
  have a := lengthIs_work ws.length z.1
  have b := lengthIs_work ws.length z.2
  simp only [finalCheck]
  split
  · next h =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    have lx := (lengthIs_value _ _).1 h1
    have ly := (lengthIs_value _ _).1 h2
    have c := sumKey_work ws z.1
    have d := sumKey_work ws z.2
    have e := equalBits_work z.1 z.2
    split <;> simp only [mark] <;> omega
  · dsimp only; omega

def finishChecked (ws : List ℕ) (B : DensePlan Mask) (k : ℕ) (e : B.History k) :=
  next (fullFinish ws B k e) (finalCheck ws)

theorem finishChecked_value (ws : List ℕ) (B : DensePlan Mask) (k : ℕ) (e : B.History k) :
    (finishChecked ws B k e).1=(finish B k (pivotKey ws) e).1.bind (IntegerDenseRun.check ws) := by
  simp only [finishChecked,next_value,fullFinish_value,finalCheck_value]

theorem finishChecked_work (ws os : List ℕ) (C : Parameters ws os) (k : ℕ)
    (e : C.flatPlan.History k) :
    (finishChecked (ws++os) C.flatPlan k e).2 ≤
      (5*((2*k).log2+1)+2*(ws++os).length+5)*(2*k)+14*(ws++os).length+19 := by
  have small := fullFinish_work ws os C k e
  have h := next_work (fullFinish (ws++os) C.flatPlan k e) (finalCheck (ws++os))
    (14*(ws++os).length+16) (fun x _ => finalCheck_work _ _)
  dsimp only [finishChecked]; omega

end PESS.IntegerRunResources
