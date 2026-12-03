import Historical.ModularOriginalMasks
import Historical.ModularWorkBudget
import Analysis.IntegerHeadlineThreshold
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Ordinary input and output operations of the modular solver. Index masks
refer to the reduced prefix and its positions in the original signed input.
The output loop charges list indexing and a linear scan for insertion even
if the implementation represents the finite set by an unsorted list. -/
namespace PESS.ModularPrefixWork
open PaperModular ModularOriginalMasks Polynomial

/-- Read the mask at the indicated prefix positions. The suffix size in the
insertion charge bounds the number of earlier collected output indices. -/
def collect {m n : ℕ} (hm : m ≤ n) (bs : List Bool) : List (Fin m) → Finset (Fin n) × ℕ
  | [] => (∅,1)
  | i :: is =>
    let rest := collect hm bs is
    if bs[i.val]! then (insert (embedIndex hm i) rest.1,rest.2 + i.val + is.length + 8)
    else (rest.1,rest.2 + i.val + 5)

theorem collect_mem {m n : ℕ} (hm : m ≤ n) (bs : List Bool) (js : List (Fin m)) (v : Fin n) :
    v ∈ (collect hm bs js).1 ↔ ∃ i ∈ js, bs[i.val]! = true ∧ embedIndex hm i = v := by
  induction js with
  | nil => simp [collect]
  | cons i js ih =>
    simp only [collect,List.mem_cons]
    by_cases h : bs[i.val]! = true
    · rw [ite_eq_left h, Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨j,mem,b,rfl⟩)
        · exact ⟨i,Or.inl rfl,h,rfl⟩
        · exact ⟨j,Or.inr mem,b,rfl⟩
      · rintro ⟨j,rfl | mem,b,rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨j,mem,b,rfl⟩
    · rw [ite_eq_right h,ih]
      constructor
      · rintro ⟨j,mem,b,rfl⟩
        exact ⟨j,Or.inr mem,b,rfl⟩
      · rintro ⟨j,rfl | mem,b,rfl⟩
        · contradiction
        · exact ⟨j,mem,b,rfl⟩

theorem collect_cost {m n : ℕ} (hm : m ≤ n) (bs : List Bool) (js : List (Fin m))
    (len : js.length ≤ m) : (collect hm bs js).2 ≤ (2*m+8)*js.length+1 := by
  induction js with
  | nil => simp [collect]
  | cons i js ih =>
    have h := ih (show js.length ≤ m by simpa only [List.length_cons] using Nat.le_trans (Nat.le_succ _) len)
    have hi := i.isLt
    simp only [List.length_cons] at len ⊢
    simp only [collect,Nat.mul_succ]
    split <;> simp only <;> omega

def decode {m n : ℕ} (hm : m ≤ n) (bs : List Bool) := collect hm bs (List.finRange m)

theorem decode_value {m n : ℕ} (hm : m ≤ n) (bs : List Bool) :
    (decode hm bs).1 = indexSet hm bs := by
  ext v
  simp [decode,collect_mem,indexSet,Finset.mem_map,Finset.mem_filter]

theorem decode_cost {m n : ℕ} (hm : m ≤ n) (bs : List Bool) :
    (decode hm bs).2 ≤ (2*m+8)*m+1 := by
  simpa [decode] using collect_cost hm bs (List.finRange m) (by simp)

/-- Count shifts on the positive modulus when computing the prefix length. -/
def width (q : ℕ) : ℕ × ℕ :=
  if h : 2 ≤ q then
    let t := width (q/2)
    (t.1+1,t.2+4)
  else (1,2)
termination_by q
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem width_spec (q : ℕ) : (width q).1=prefixLength q ∧ (width q).2=4*q.log2+2 := by
  rw [width]
  unfold prefixLength
  rw [Nat.log2_def q]
  split
  next h =>
    obtain ⟨v,c⟩ := width_spec (q/2)
    unfold prefixLength at v
    change (width (q/2)).1+1=(q/2).log2+1+1 ∧ (width (q/2)).2+4=4*((q/2).log2+1)+2
    rw [v,c]
    constructor <;> omega
  next _ => decide
termination_by q
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

/-- Copy the materialized prefix once, converting each signed remainder to
its canonical natural representative. -/
def copy {m : ℕ} (r : PrefixRun) : List (Fin m) → List ℕ × ℕ
  | [] => ([],1)
  | i::js =>
    let rest := copy r js
    (r.data[i.val]!.toNat :: rest.1,rest.2+4)

theorem copy_spec {m : ℕ} (r : PrefixRun) (js : List (Fin m)) :
    (copy r js).1=js.map (fun i => r.data[i.val]!.toNat) ∧ (copy r js).2=4*js.length+1 := by
  induction js with
  | nil => simp [copy]
  | cons i js ih => simp only [copy,List.map_cons,List.length_cons,ih.1,ih.2,true_and]; omega

def splitWords (xs : List ℕ) (h : ℕ) : (List ℕ × List ℕ) × ℕ :=
  match xs,h with
  | [],_ => (([],[]),1)
  | xs@(_::_),0 => (([],xs),1)
  | x::ys,k+1 =>
    let t := splitWords ys k
    ((x::t.1.1,t.1.2),t.2+4)

theorem split_spec (xs : List ℕ) (h : ℕ) :
    (splitWords xs h).1=(xs.take h,xs.drop h) ∧ (splitWords xs h).2≤4*xs.length+1 := by
  induction xs generalizing h with
  | nil => simp [splitWords]
  | cons x ys ih =>
    cases h with
    | zero => simp [splitWords]
    | succ k =>
      obtain ⟨val,cost⟩ := ih k
      simp only [splitWords,val,List.take_succ_cons,List.drop_succ_cons,List.length_cons,true_and]
      omega

/-- Read and reduce the prefix, choose the ambient dimension and block, and
materialize its two lists. The quadratic reserve covers constructing prefix
index ranges for the copy and for both later output scans. -/
def prepare {n : ℕ} (q : ℕ) (a : Fin n → ℤ) : (List ℕ × List ℕ) × ℕ :=
  let w := width q
  let m := w.1
  let r := prefixRun q m a
  let xs := copy r (List.finRange m)
  let cut := splitWords xs.1 (IntegerHeadlineThreshold.block (ModularWorkBudget.ambient m) m)
  (cut.1,w.2+r.scalarOps+xs.2+cut.2+8*(m+1)^2+10)

theorem prepare_spec {n : ℕ} (q : ℕ) (a : Fin n → ℤ) :
    let m := prefixLength q
    let xs := words q a
    let h := IntegerHeadlineThreshold.block (ModularWorkBudget.ambient m) m
    (prepare q a).1=(xs.take h,xs.drop h) ∧
    (prepare q a).2 ≤ (prefixRun q m a).scalarOps + 32*(m+1)^2 := by
  let m := prefixLength q
  let r := prefixRun q m a
  have words_eq : (copy r (List.finRange m)).1=words q a := by
    rw [(copy_spec ..).1,words,List.ofFn_eq_map]
  have count := (copy_spec r (List.finRange m)).2
  rw [List.length_finRange] at count
  let h := IntegerHeadlineThreshold.block (ModularWorkBudget.ambient m) m
  dsimp only
  have cut := split_spec (words q a) h
  have w := width_spec q
  have log : q.log2+1=m := rfl
  change _ ∧ _ ≤ r.scalarOps+32*(m+1)^2
  dsimp only [prepare]
  rw [w.1,w.2]
  change (splitWords (copy r (List.finRange m)).1 h).1=_ ∧ _
  rw [words_eq,cut.1,count]
  refine ⟨rfl,?_⟩
  have less := cut.2
  rw [words_length] at less
  change _ ≤ 4*m+1 at less
  change 4*q.log2+2+r.scalarOps+(4*m+1)+(splitWords (words q a) h).2+8*(m+1)^2+10 ≤ _
  nlinarith only [less,log,Nat.zero_le (m*m),Nat.zero_le m]

/-- Both output masks can be decoded within this envelope. The polynomial
allowance includes forming the prefix index ranges, copying and splitting
its reduced words, and computing the block lengths and schedule parameters. -/
def controller {R : Type*} [CommSemiring R] (m : R) := 2*((2*m+8)*m+1)+32*(m+1)^2

def charge {n : ℕ} (q : ℕ) (a : Fin n → ℤ) :=
  let m := prefixLength q
  (prepare q a).2 + 2*((2*m+8)*m+1)

noncomputable def polynomial : ℕ[X] := 5*X+1+controller X

theorem charge_bound {n q N : ℕ} (a : Fin n → ℤ) (len : prefixLength q ≤ N) :
    charge q a ≤ polynomial.eval N := by
  let m := prefixLength q
  have h := (prepare_spec q a).2
  change (prepare q a).2 ≤ (prefixRun q m a).scalarOps+32*(m+1)^2 at h
  rw [prefixRun,reduce_ops] at h
  have input : m+1+4*m≤5*N+1 := by change m≤N at len; omega
  unfold charge
  apply (Nat.add_le_add_right h _).trans
  simp only [polynomial,controller,eval_add,eval_mul,eval_X,eval_one,eval_ofNat,eval_pow]
  change _ ≤ 5*N+1+(2*((2*N+8)*N+1)+32*(N+1)^2)
  rw [Nat.add_comm (2*((2*N+8)*N+1)),←Nat.add_assoc]
  gcongr

/-- The same ordinary reservation used in the hybrid execution pays the
entire read/split loop and both actual output conversions for any masks. -/
theorem charged_decoding {n q : ℕ} (a : Fin n → ℤ) (hm : prefixLength q ≤ n)
    (x y : List Bool) :
    (prepare q a).2+(decode hm x).2+(decode hm y).2 ≤ charge q a := by
  have hx := decode_cost hm x
  have hy := decode_cost hm y
  dsimp only [charge]
  omega

end PESS.ModularPrefixWork
