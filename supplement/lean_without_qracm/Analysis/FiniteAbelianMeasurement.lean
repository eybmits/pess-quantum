import Analysis.FiniteAbelianCoefficients
import PESS.QuantumPhaseBounds

/-! Read a product-group Fourier label by phase-estimating each coordinate
translation. The coordinate post-measurement state is retained between
registers. This is valid for entangled frequency states. -/
namespace PESS.FiniteAbelianMeasurement

set_option maxHeartbeats 1500000
open scoped BigOperators
open QuantumAmplification FiniteAbelianCoefficients
open FiniteAbelianSampler QuantumFourierMeasurement
noncomputable section
open Classical

variable {k : ℕ} (q : Fin k → ℕ) [∀ i, NeZero (q i)]

def axis (i : Fin k) (t : ℕ) : Dual (Group q) :=
  character q (Pi.single i (t : ZMod (q i)))

theorem axis_apply (i : Fin k) (t : ℕ) (v : Group q) :
    axis q i t v = ZMod.stdAddChar ((t:ZMod (q i))*v i) := by
  let e : Group q := Pi.single i (t : ZMod (q i))
  change (∏ j : Fin k, ZMod.stdAddChar (e j * v j)) = _
  rw [Finset.prod_eq_single i]
  · simp [e]
  · intro j _ h; simp [e,Pi.single_eq_of_ne h]
  · simp

theorem label_translation (s : Group q) (i : Fin k) (t : ℕ) :
    character q s + axis q i t = character q (s + Pi.single i (t : ZMod (q i))) := by
  ext x
  simp [axis, character,add_mul,AddChar.map_add_eq_mul,Finset.prod_mul_distrib]

private theorem inverse_sum_smul {T G : Type*} [Fintype T] [AddCommGroup G] [Fintype G]
    (c : T → ℂ) (z : T → Dual G → ℂ) (v : G) :
    inverse (fun χ => ∑ t, c t * z t χ) v = ∑ t, c t * inverse (z t) v := by
  simp only [inverse, Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  ring

private theorem inverse_shift {G : Type*} [AddCommGroup G] [Fintype G]
    (s : Dual G) (z : Dual G → ℂ) (v : G) :
    inverse (fun χ => z (χ+s)) v = s v * inverse z v := by
  unfold inverse
  rw [← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Fintype.sum_equiv (Equiv.addRight s)
  intro χ
  simp only [Equiv.coe_addRight,AddChar.add_apply,map_mul]
  have H := Complex.mul_conj (s v)
  have hn : Complex.normSq (s v)=1 := by rw [Complex.normSq_eq_norm_sq,s.norm_apply]; norm_num
  rw [hn,Complex.ofReal_one] at H
  linear_combination -(starRingEnd ℂ (χ v) * z (χ+s)) * H

variable {M : ℕ} [NeZero M]

/-- At one coordinate, translate by the time register and apply its inverse
Fourier transform. The output is the unnormalized state for outcome y. -/
def measureAt (i : Fin k) (y : ZMod M) (z : Dual (Group q) → ℂ) (χ : Dual (Group q)) : ℂ :=
  QuantumExcessExecution.inverseQFT
    (fun t : ZMod M => z (χ + axis q i t.val) / (Real.sqrt M : ℂ)) y

theorem diagonal (i : Fin k) (y : ZMod M) (z : Dual (Group q) → ℂ) (v : Group q) :
    inverse (measureAt q i y z) v = inverse z v * phaseKernel (v i) y := by
  have H : measureAt q i y z = fun χ => ∑ t : ZMod M,
      (ZMod.stdAddChar (-(t*y))/(M:ℂ)) * z (χ+axis q i t.val) := by
    funext χ
    simp only [measureAt,QuantumExcessExecution.inverseQFT,ZMod.dft_apply, smul_eq_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t _
    have hs : (Real.sqrt M : ℂ)^2=M := by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg M)
    calc _ = ZMod.stdAddChar (-(t*y)) * z (χ+axis q i t.val) / (Real.sqrt M:ℂ)^2 := by ring
         _ = _ := by rw [hs]; ring
  rw [H,inverse_sum_smul,phaseKernel_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [inverse_shift,axis_apply]
  ring

def runRegisters (y : Fin k → ZMod M) : List (Fin k) → (Dual (Group q) → ℂ) → (Dual (Group q) → ℂ)
  | [], z => z
  | i::is, z => measureAt q i (y i) (runRegisters y is z)

theorem run_diagonal (y : Fin k → ZMod M) (is : List (Fin k)) (z : Dual (Group q) → ℂ)
    (v : Group q) : inverse (runRegisters q y is z) v =
    inverse z v * (is.map fun i => phaseKernel (v i) (y i)).prod := by
  induction is with
  | nil => simp [runRegisters]
  | cons i is ih => rw [runRegisters,diagonal,ih,List.map_cons,List.prod_cons]; ring

/-- The measured outcomes are a mixture of products of the actual phase
estimation kernels, with mixing weights from the group inverse Fourier transform. -/
theorem mixture (y : Fin k → ZMod M) (z : Dual (Group q) → ℂ) :
    mass (runRegisters q y (List.finRange k) z) = ∑ v, Complex.normSq (inverse z v) *
      ∏ i, Complex.normSq (phaseKernel (v i) (y i)) := by
  rw [← inverse_mass (runRegisters q y (List.finRange k) z)]
  unfold mass
  simp only [run_diagonal, Complex.normSq_mul, ← List.ofFn_eq_map, List.prod_ofFn, map_prod]

def decoded (y : Fin k → ZMod M) : Group q := fun i => QuantumPhaseBounds.decode (q:=q i) (y i)

theorem normalized (z : Dual (Group q) → ℂ) :
    (∑ y : Fin k → ZMod M, mass (runRegisters q y (List.finRange k) z)) = mass z := by
  simp only [mixture]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h (v : Group q) : (∑ y : Fin k → ZMod M, ∏ i, Complex.normSq (phaseKernel (v i) (y i))) = 1 := by
    rw [← Fintype.prod_sum (fun (i : Fin k) (t : ZMod M) => Complex.normSq (phaseKernel (v i) t))]
    simp [phaseKernel_normalized]
  simp_rw [h,mul_one]
  exact inverse_mass z

theorem decoded_lower (ε : ℝ) (hε' : ε ≤ 1) (budget : ∀ i, (q i:ℝ)^2 / M ≤ ε)
    (keep : Group q → Bool) (z : Dual (Group q) → ℂ) :
    (1-(k:ℝ)*ε) * markedMass keep (inverse z) ≤
      ∑ y : Fin k → ZMod M, if keep (decoded q y) then mass (runRegisters q y (List.finRange k) z) else 0 := by
  have row (v : Group q) :
      1-(k:ℝ)*ε ≤ ∑ y : Fin k → ZMod M, if decoded q y = v then
      ∏ i, Complex.normSq (phaseKernel (v i) (y i)) else 0 := by
    calc
      _ ≤ (1-ε)^k := by
        have h := one_add_mul_le_pow (show (-2:ℝ) ≤ -ε by linarith) k
        simpa [sub_eq_add_neg] using h
      _ ≤ ∏ i, ∑ u : ZMod M, if QuantumPhaseBounds.decode (q:=q i) u = v i then
          Complex.normSq (phaseKernel (v i) u) else 0 := by
        rw [show (1-ε)^k = ∏ _i : Fin k, (1-ε) by simp]
        apply Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hε')
        intro i _
        exact (sub_le_sub_left (budget i) 1).trans (QuantumPhaseBounds.correct_kernel_mass (v i))
      _ = _ := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases H : decoded q y = v
        · have hv (i : Fin k) : QuantumPhaseBounds.decode (y i) = v i := congrFun H i
          simp [H,hv]
        · obtain ⟨i,hi⟩ : ∃ i, QuantumPhaseBounds.decode (y i) ≠ v i := by
            by_contra! h; exact H (funext h)
          rw [ite_eq_right H,Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  simp_rw [mixture]
  have swap (y : Fin k → ZMod M) : (if keep (decoded q y) then ∑ v, Complex.normSq (inverse z v) *
      ∏ i, Complex.normSq (phaseKernel (v i) (y i)) else 0) = ∑ v,
      Complex.normSq (inverse z v) * (if keep (decoded q y) then
      ∏ i, Complex.normSq (phaseKernel (v i) (y i)) else 0) := by
    cases keep (decoded q y) <;> simp
  simp_rw [swap]
  rw [Finset.sum_comm,markedMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [← Finset.mul_sum]
  by_cases hv : keep v = true
  · rw [ite_eq_left hv,mul_comm (1-k*ε)]
    apply mul_le_mul_of_nonneg_left _ (Complex.normSq_nonneg _)
    apply (row v).trans
    apply Finset.sum_le_sum
    intro y _
    by_cases h : decoded q y = v
    · simp [h,hv]
    · rw [ite_eq_right h]; split
      · exact Finset.prod_nonneg (fun _ _ => Complex.normSq_nonneg _)
      · exact le_rfl
  · rw [ite_eq_right hv,mul_zero]
    apply mul_nonneg (Complex.normSq_nonneg _) (Finset.sum_nonneg _)
    intro y _
    split
    · exact Finset.prod_nonneg (fun _ _ => Complex.normSq_nonneg _)
    · exact le_rfl

end
end PESS.FiniteAbelianMeasurement
