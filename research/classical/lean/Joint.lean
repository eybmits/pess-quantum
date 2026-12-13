import PrimeTranslate

/-!
For each level multiply its translations by the product of the other
three moduli. Summing these vectors preserves both equalities. Reduction
at one level eliminates all three other summands and recovers its index.
-/
namespace PESS.ClassicalBridge.Matrices.Pivot
open Parameters ClassicalMass Typical Fibre Finset
noncomputable section
set_option maxHeartbeats 600000
variable {m : ℕ} (P : Params) (v w : Columns m)

abbrev Plans := ∀ k : Fin 4, Shifts v w k (modulus P k) (ell v w k)
abbrev Codes := ∀ k : Fin 4, Fin (ell v w k) → Fin (modulus P k)

theorem code_size : Fintype.card (Codes P v w) =
    P.a^ell v w 0 * P.b^ell v w 1 * P.c^ell v w 2 * P.d^ell v w 3 := by
  unfold Codes
  rw [Fintype.card_pi, Fin.prod_univ_four]
  simp only [Fintype.card_fun, Fintype.card_fin]
  rfl

variable (S : Plans P v w)

def translate (g : Codes P v w) (i : Fin m) :=
  ∑ k : Fin 4, (scale P k : ℤ) * (S k).shift (g k) i

theorem translate_bound (g : Codes P v w) (i : Fin m) :
    (translate P v w S g i).natAbs ≤ (4*shiftFactor)*(P.a*P.b*P.c*P.d) := by
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, shiftFactor * (P.a*P.b*P.c*P.d) := by
      apply sum_le_sum
      intro k _
      rw [Int.natAbs_mul, Int.natAbs_natCast, ← scale_mul P k, mul_left_comm shiftFactor]
      exact Nat.mul_le_mul_left _ ((S k).bound _ _)
    _ = _ := by simp [Nat.mul_assoc]

theorem distribute (g : Codes P v w) (d : Fin m → ℤ) :
    (∑ i, d i * translate P v w S g i) =
      ∑ k : Fin 4, (scale P k : ℤ) * ∑ i, d i * (S k).shift (g k) i := by
  simp only [translate, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem translate_total (g : Codes P v w) (d : Fin m → ℤ)
    (hd : ∀ k, ∑ i, d i * (S k).shift (g k) i = 0) :
    ∑ i, d i * translate P v w S g i = 0 := by
  rw [distribute]
  simp only [hd, mul_zero, sum_const_zero]

theorem isolate (x : Fin m → ℤ) (g : Codes P v w) (k : Fin 4)
    (d : Fin m → ℤ) (hd : (modulus P k:ℤ) ∣ ∑ i, d i * x i) :
    (∑ i, d i * (x + translate P v w S g) i) ≡
      (scale P k : ℤ) * (∑ i, d i * (S k).shift (g k) i) [ZMOD (modulus P k:ℤ)] := by
  simp only [Pi.add_apply, mul_add, sum_add_distrib, distribute]
  rw [← sum_erase_add _ _ (mem_univ k), ← add_assoc]
  have h : (modulus P k:ℤ) ∣ (∑ i, d i * x i) +
      ∑ t ∈ univ.erase k, (scale P t:ℤ) * ∑ i, d i * (S t).shift (g t) i := by
    refine dvd_add hd (dvd_sum fun t ht => dvd_mul_of_dvd_left ?_ _)
    exact_mod_cast scale_off P (mem_erase.mp ht).1.symm
  simpa only [zero_add] using (Int.modEq_zero_iff_dvd.mpr h).add_right
    ((scale P k:ℤ) * ∑ i, d i * (S k).shift (g k) i)

theorem separate (hs : Sizes P p₀ p₁ p₂ p₃ m) (x y : Fin m → ℤ)
    (g h : Codes P v w)
    (hx : ∀ k < 4, ∀ j < nodes k, (modulus P k : ℤ) ∣
      ∑ i, (sumValue k j (v i)-sumValue k j (w i))*x i)
    (hy : ∀ k < 4, ∀ j < nodes k, (modulus P k : ℤ) ∣
      ∑ i, (sumValue k j (v i)-sumValue k j (w i))*y i)
    (he : x + translate P v w S g = y + translate P v w S h) : g=h := by
  funext k j
  let row := (S k).rows j
  let d (i : Fin m) := sumValue k row.val (v i) - sumValue k row.val (w i)
  have hl := isolate P v w S x g k d (hx k k.isLt row row.isLt)
  have hr := isolate P v w S y h k d (hy k k.isLt row row.isLt)
  rw [he] at hl
  have hh := hl.symm.trans hr
  have hb (z : Codes P v w) : (∑ i, d i * (S k).shift (z k) i) =
      (S k).det * (z k j).val := (S k).block _ _
  rw [hb g, hb h] at hh
  exact residue_inj P hs k (S k).det_ne (S k).det_le _ _ hh

theorem combined (hs : Sizes P p₀ p₁ p₂ p₃ m)
    (h : ∀ k p, k < 4 → Nonempty (Shifts v w k p (ell v w k))) :
    Nonempty (Combined P v w) := by
  let S : Plans P v w := fun k => Classical.choice (h k (modulus P k) k.isLt)
  let e := (Fintype.equivFin (Codes P v w)).symm
  refine ⟨⟨Fintype.card (Codes P v w), code_size P v w, fun g => translate P v w S (e g),
      fun g => translate_bound P v w S (e g), ?_, ?_, ?_⟩⟩
  · intro z
    exact translate_total P v w S (e z) _ (fun k => (S k).zero_v _)
  · intro z
    exact translate_total P v w S (e z) _ (fun k => (S k).zero_w _)
  · intro x y g h hx hy he
    exact e.injective (separate P v w S hs x y (e g) (e h) hx hy he)

set_option pp.fullNames true
#print axioms code_size
#print axioms translate_bound
#print axioms translate_total
#print axioms isolate
#print axioms separate
#print axioms combined
end
end PESS.ClassicalBridge.Matrices.Pivot
