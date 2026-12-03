import Historical.PaddedDenseEncoding
import Historical.ModularPrefix

/-! Transport the two-branch solver's list masks back to original signed
input indices. The canonical naturals are read from the materialized prefix
in input order. Equal input values at different positions remain distinct. -/
namespace PESS.ModularOriginalMasks
open scoped BigOperators
open PaperModular PivotAccess PESSProof.Integer

def words {n : ℕ} (q : ℕ) (a : Fin n → ℤ) : List ℕ :=
  List.ofFn (fun i : Fin (prefixLength q) => (prefixRun q (prefixLength q) a).data[i.val]!.toNat)

@[simp] theorem words_length {n : ℕ} (q : ℕ) (a : Fin n → ℤ) :
    (words q a).length=prefixLength q := List.length_ofFn

theorem reduced_prefix {n q : ℕ} (a : Fin n → ℤ) (hq : 0<q) (hp : q<2^n) :
    (words q a).length ≤ n ∧ q < 2^(words q a).length ∧ 2^(words q a).length ≤ 2*q ∧
      ∀ w∈words q a,w<q := by
  simp only [words_length]
  obtain ⟨hm,hlo,hhi⟩ := prefix_bounds hq hp
  refine ⟨hm,hlo,hhi,?_⟩
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  have h := prefix_record hq hm a i
  dsimp only at h
  omega

private theorem record_cast {n q : ℕ} [NeZero q] (a : Fin n → ℤ) (hm : prefixLength q ≤ n)
    (i : Fin (prefixLength q)) :
    (((prefixRun q (prefixLength q) a).data[i.val]!.toNat : ℕ) : ZMod q) = (a (embedIndex hm i) : ZMod q) := by
  have b := prefix_record (NeZero.pos q) hm a i
  dsimp only at b
  have h := congrFun (prefix_vector (q:=q) hm a) i
  rw [← h,← Int.toNat_of_nonneg b.1]
  simp

/-- Original coordinate numbers selected by a prefix list mask. -/
def indexSet {m n : ℕ} (hm : m ≤ n) (bits : Mask) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin m => bits[i.val]!).map (embedIndex hm)

private theorem reconstruct {m : ℕ} (bits : Mask) (len : bits.length=m) :
    List.ofFn (fun i : Fin m => bits[i.val]!)=bits := by
  subst m
  convert List.ofFn_get bits using 1
  apply congrArg List.ofFn
  funext i
  exact getElem!_pos bits i.val i.isLt

theorem indexSet_injective {m n : ℕ} (hm : m ≤ n) (x y : Mask)
    (hx : x.length=m) (hy : y.length=m) (h : indexSet hm x = indexSet hm y) : x=y := by
  have eq := Finset.map_injective (embedIndex hm) h
  have hbit (i : Fin m) : x[i.val]! = y[i.val]! := by
    have mem := Finset.ext_iff.mp eq i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at mem
    cases h₁ : x[i.val]! <;> cases h₂ : y[i.val]! <;> simp_all
  calc x = List.ofFn (fun i : Fin m => x[i.val]!) := (reconstruct x hx).symm
       _ = List.ofFn (fun i : Fin m => y[i.val]!) := congrArg List.ofFn (funext hbit)
       _ = y := reconstruct y hy

private theorem selected_ofFn (m : ℕ) (ws : Fin m → ℕ) (bs : Fin m → Bool) :
    selectedSum (List.ofFn ws) (List.ofFn bs) = ∑ i, if bs i then ws i else 0 := by
  induction m with
  | zero => simp [selectedSum]
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ,selectedSum,ih,Fin.sum_univ_succ]

theorem selected_original {n q : ℕ} [NeZero q] (a : Fin n → ℤ) (hm : prefixLength q≤n)
    (x : Mask) (hx : x.length=prefixLength q) :
    (selectedSum (words q a) x : ZMod q) = ∑ i ∈ indexSet hm x, (a i : ZMod q) := by
  rw [indexSet,Finset.sum_map,Finset.sum_filter]
  let f := fun i : Fin (prefixLength q) => (prefixRun q (prefixLength q) a).data[i.val]!.toNat
  have sel := selected_ofFn _ f (fun i => x[i.val]!)
  rw [reconstruct x hx] at sel
  change (selectedSum (List.ofFn f) x : ZMod q)=_
  rw [sel,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [f,record_cast a hm i]

/-- Soundness on arbitrary signed integers, including modulus one. The
returned finite sets consist of distinct original indices at the original
input modulus, with no claim that the two sets are disjoint. -/
theorem signed_solution {n q : ℕ} [NeZero q] (a : Fin n → ℤ) (hp : q<2^n)
    (ab : Mask × Mask) (h : PaddedDense.originalSolution (words q a) q ab) :
    let hm := (prefix_bounds (NeZero.pos q) hp).1
    indexSet hm ab.1 ≠ indexSet hm ab.2 ∧
      (∑ i ∈ indexSet hm ab.1, (a i : ZMod q)) = ∑ i ∈ indexSet hm ab.2, (a i : ZMod q) := by
  let hm := (prefix_bounds (NeZero.pos q) hp).1
  obtain ⟨ha,hb,hne,he⟩ := h
  rw [words_length] at ha hb
  refine ⟨fun bad => hne (indexSet_injective hm _ _ ha hb bad),?_⟩
  rw [←selected_original a hm _ ha,←selected_original a hm _ hb]
  apply ZMod.val_injective q
  simpa only [ZMod.val_natCast] using he

/-- A literal ordered signed list is addressed by Fin a.length. -/
theorem signed_list_solution (a : List ℤ) (q : ℕ) [NeZero q] (hp : q<2^a.length)
    (ab : Mask × Mask) (h : PaddedDense.originalSolution (words q a.get) q ab) :
    let hm := (prefix_bounds (NeZero.pos q) hp).1
    indexSet hm ab.1 ≠ indexSet hm ab.2 ∧
      (∑ i ∈ indexSet hm ab.1, (a.get i : ZMod q)) = ∑ i ∈ indexSet hm ab.2, (a.get i : ZMod q) :=
  signed_solution a.get hp ab h

/-- For the integer PESS promise, nonnegative inputs have all their subset
sums in [0,sum a]. Taking q=sum a+1 therefore yields actual equality. -/
theorem integer_list_solution (a : List ℕ) (hp : a.sum+1 < 2^a.length) (ab : Mask × Mask)
    (h : PaddedDense.originalSolution (words (a.sum+1) (fun i : Fin a.length => (a.get i : ℤ))) (a.sum+1) ab) :
    let hm := (prefix_bounds (Nat.succ_pos a.sum) hp).1
    indexSet hm ab.1 ≠ indexSet hm ab.2 ∧
      (∑ i ∈ indexSet hm ab.1, a.get i) = ∑ i ∈ indexSet hm ab.2, a.get i := by
  let hm := (prefix_bounds (Nat.succ_pos a.sum) hp).1
  obtain ⟨hne,he⟩ := signed_solution (q:=a.sum+1) (fun i : Fin a.length => (a.get i:ℤ)) hp ab h
  refine ⟨hne,?_⟩
  have total : (∑ i : Fin a.length, a.get i)=a.sum := by rw [←List.sum_ofFn,List.ofFn_get]
  have bd (s : Finset (Fin a.length)) : ∑ i ∈ s,a.get i < a.sum+1 := by
    have h' : ∑ i ∈ s,a.get i ≤ ∑ i,a.get i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [total] at h'; omega
  have eqn : ((∑ i ∈ indexSet hm ab.1,a.get i : ℕ) : ZMod (a.sum+1)) =
      ((∑ i ∈ indexSet hm ab.2,a.get i : ℕ) : ZMod (a.sum+1)) := by
    simpa only [Nat.cast_sum,Int.cast_natCast] using he
  have v := congrArg ZMod.val eqn
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (bd _)] using v

end PESS.ModularOriginalMasks
