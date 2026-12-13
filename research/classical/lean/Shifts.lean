import ShiftSpec
import IntegralDual

/-! Independent exact rows and block differences give small integral
translations for each level, also when the exact totals are dependent. -/
namespace PESS.ClassicalBridge.Matrices.Pivot
open Module Submodule Finset ClassicalMass Typical Fibre SparseProjection
noncomputable section
set_option maxHeartbeats 800000
variable {m : ℕ}

def toQ (x : Fin m → ℤ) : Fin m → ℚ := fun i => x i

def exactRow (v w : Columns m) (b : Bool) (i : Fin m) :=
  if b then total (v i) else total (w i)

def blockRow (v w : Columns m) (k : ℕ) (j : Fin (nodes k)) (i : Fin m) :=
  sumValue k j.val (v i) - sumValue k j.val (w i)

theorem exact_span (v w : Columns m) :
    span ℚ (Set.range (toQ ∘ exactRow v w)) = exactSpace (A v) (A w) 1 := by
  have he : Set.range (toQ ∘ exactRow v w) = {A v 1, A w 1} := by
    ext x
    constructor
    · rintro ⟨b,rfl⟩
      cases b
      · exact Or.inr (show (toQ ∘ exactRow v w) false = A w 1 from funext fun i =>
          (A_one _ _).symm)
      · exact Or.inl (show (toQ ∘ exactRow v w) true = A v 1 from funext fun i =>
          (A_one _ _).symm)
    · rintro (rfl | h)
      · exact ⟨true,funext fun i => (A_one _ _).symm⟩
      · rw [Set.mem_singleton_iff] at h
        rw [h]
        exact ⟨false,funext fun i => (A_one _ _).symm⟩
  rw [he,span_insert,exactSpace]

theorem quotient_dim (v w : Columns m) (k : ℕ) (hk : k < 4) :
    let T := exactSpace (A v) (A w) 1
    finrank ℚ (span ℚ (Set.range (T.mkQ ∘ (toQ ∘ blockRow v w k)))) =
      levelRank (A v) (A w) 1 (level k) := by
  let D := A v - A w
  have he : toQ ∘ blockRow v w k = D ∘ (basis k hk.le) := by
    funext j i
    simp only [Function.comp_apply,D,toQ,blockRow,LinearMap.sub_apply,
      Pi.sub_apply,A_basis,Int.cast_sub]
  dsimp only
  rw [he,levelRank,← basis_span k hk.le, map_span, map_span, ← Set.range_comp,
    ← Set.range_comp]

private theorem trit_abs (z : Trit) : z.val.natAbs ≤ 1 := by
  rcases Encoding.trit_cases z with h|h|h <;> rw [h] <;> decide

private theorem total_abs (c : Column) : (total c).natAbs ≤ 16 := by
  apply (Int.natAbs_sum_le _ _).trans
  apply le_trans (b := ∑ _ : Fin 16, (1:ℕ))
  · exact sum_le_sum (fun _ _ => trit_abs _)
  · simp

private theorem block_abs (c : Column) (k j : ℕ) (hk : k < 4) :
    (sumValue k j c).natAbs ≤ 8 := by
  rw [sumValue_range]
  apply (Int.natAbs_sum_le _ _).trans
  apply le_trans (b := ∑ _ ∈ Finset.range (2^k), (1:ℕ))
  · exact sum_le_sum (fun _ _ => trit_abs _)
  · simp only [sum_const,card_range,smul_eq_mul,mul_one]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 3 by omega)

theorem bounded_exact (v w : Columns m) (b : Bool) (i : Fin m) :
    (exactRow v w b i).natAbs ≤ 16 := by
  unfold exactRow
  split <;> exact total_abs _

theorem bounded_diff (v w : Columns m) (k : ℕ) (hk : k < 4)
    (j : Fin (nodes k)) (i : Fin m) :
    (blockRow v w k j i).natAbs ≤ 16 := by
  have h₁ := block_abs (v i) k j.val hk
  have h₂ := block_abs (w i) k j.val hk
  unfold blockRow
  omega

def evaluate (u : Fin m → ℤ) : (Fin m → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, x i * (u i:ℚ)
  map_add' x y := by simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, mul_sum]

theorem evaluate_int (u t : Fin m → ℤ) :
    toQ t ∈ (evaluate u).ker ↔ ∑ i, t i * u i = 0 := by
  rw [LinearMap.mem_ker]
  change ∑ i, (t i:ℚ) * (u i:ℚ) = 0 ↔ _
  norm_cast

theorem shifts (v w : Columns m) (k p : ℕ) (hk : k < 4) :
    Nonempty (Shifts v w k p (levelRank (A v) (A w) 1 (level k))) := by
  let T := exactSpace (A v) (A w) 1
  let s := finrank ℚ T
  let n := levelRank (A v) (A w) 1 (level k)
  obtain ⟨a,ha,hs,hl⟩ := subfamily (toQ ∘ exactRow v w)
    (show finrank ℚ (span ℚ (Set.range (toQ ∘ exactRow v w))) = s by
      rw [exact_span])
  rw [exact_span] at hs
  obtain ⟨b,hb,_,hq⟩ := subfamily _ (quotient_dim v w k hk)
  let B : (Fin s ⊕ Fin n) → Fin m → ℤ :=
    Sum.elim (exactRow v w ∘ a) (blockRow v w k ∘ b)
  have hind : LinearIndependent ℚ (fun i j => (B i j : ℚ)) := by
    let f : Fin s → T := fun i => ⟨toQ (exactRow v w (a i)),
      by
        unfold T
        rw [← hs]
        exact subset_span (Set.mem_range_self i)⟩
    have hf : LinearIndependent ℚ f := LinearIndependent.of_comp T.subtype hl
    let g := toQ ∘ (blockRow v w k ∘ b)
    have hg : LinearIndependent ℚ (Submodule.Quotient.mk (p := T) ∘ g) := hq
    have he : (fun i j => (B i j : ℚ)) = Sum.elim (fun i => (f i).val) g := by
      funext i
      cases i <;> rfl
    rw [he]
    exact LinearIndependent.sumElim_of_quotient hf g hg
  have hc : Fintype.card (Fin s ⊕ Fin n) ≤ 18 := by
    have h₁ : s ≤ 2 := by simpa using Fintype.card_le_of_injective a ha
    have h₂ : n ≤ nodes k := by simpa using Fintype.card_le_of_injective b hb
    have h₃ : nodes k ≤ 16 := Nat.div_le_self _ _
    rw [Fintype.card_sum, Fintype.card_fin,Fintype.card_fin]
    omega
  have hB (i) (j) : (B i j).natAbs ≤ 16 := by
    cases i with
    | inl x => exact bounded_exact v w (a x) j
    | inr x => exact bounded_diff v w k hk (b x) j
  obtain ⟨d,S,hd,hd',hdual,hsmall⟩ := integral_dual B hind hc hB
  let y (z : Fin n → Fin p) : Fin s ⊕ Fin n → ℤ :=
    Sum.elim (fun _ => 0) (fun j => (z j).val)
  have hz (z : Fin n → Fin p) : T ≤ (evaluate (S (y z))).ker := by
    change exactSpace (A v) (A w) 1 ≤ _
    rw [← hs,span_le]
    rintro _ ⟨i,rfl⟩
    apply (evaluate_int _ _).mpr
    exact (hdual (y z) (.inl i)).trans (mul_zero d)
  have htot (z : Fin n → Fin p) (e : Bool) :
      ∑ i, exactRow v w e i * S (y z) i = 0 := by
    apply (evaluate_int _ _).mp
    apply hz
    change toQ (exactRow v w e) ∈ exactSpace (A v) (A w) 1
    rw [← exact_span]
    exact subset_span (Set.mem_range_self e)
  refine ⟨⟨b,d,hd,hd',fun z => S (y z), ?_, fun z => htot z true, fun z => htot z false,
    fun z j => hdual (y z) (.inr j)⟩⟩
  intro z
  apply hsmall p
  intro i
  cases i with
  | inl x => exact Nat.zero_le _
  | inr x => exact (z x).isLt.le

end
end PESS.ClassicalBridge.Matrices.Pivot

#print axioms PESS.ClassicalBridge.Matrices.Pivot.exact_span
#print axioms PESS.ClassicalBridge.Matrices.Pivot.quotient_dim
#print axioms PESS.ClassicalBridge.Matrices.Pivot.shifts
