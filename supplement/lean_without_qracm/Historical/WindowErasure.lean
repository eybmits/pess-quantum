import Historical.WindowHalves
import PESS.SearchTrace
import PESS.SearchBudget

/-! Coherent multi-bit recovery and erasure. A successful search address
may have many representations, but every validated address gives the same
word. The recovered word is XORed into an independent register and the
entire search workspace is reversed. All errors below are squared Hilbert
norms (sums of complex squared amplitudes). -/
namespace PESS.PaperWindowErasure
open scoped BigOperators
open QuantumPreparation QuantumAmplification
local instance (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin,BitVec.toFin,fun _ => rfl,fun _ => rfl⟩

variable {W : Type*} [Fintype W] {b : ℕ}

def copyWord (rd : W → BitVec b) : (W × BitVec b) ≃ (W × BitVec b) where
  toFun z := (z.1,z.2 ^^^ rd z.1)
  invFun z := (z.1,z.2 ^^^ rd z.1)
  left_inv := by rintro ⟨w,z⟩; simp [BitVec.xor_assoc]
  right_inv := by rintro ⟨w,z⟩; simp [BitVec.xor_assoc]

def withWord (v : State W) (y : BitVec b) : State (W × BitVec b) :=
  fun p => if p.2 = y then v p.1 else 0

noncomputable def actWorkspace (U : Unitary W) (v : State (W × BitVec b)) : State (W × BitVec b) :=
  fun p => U (fun w => v (w,p.2)) p.1

theorem act_mass (U : Unitary W) (v : State (W × BitVec b)) :
    mass (actWorkspace U v) = mass v := by
  unfold mass
  simp only [Fintype.sum_prod_type,actWorkspace]
  rw [Finset.sum_comm]
  calc _ = ∑ z : BitVec b, ∑ w : W, Complex.normSq (v (w,z)) := by
         apply Finset.sum_congr rfl
         intro z _; exact U.mass_preserved (fun w => v (w,z))
       _ = _ := Finset.sum_comm

theorem act_sub (U : Unitary W) (v t : State (W × BitVec b)) :
    actWorkspace U (v-t) = actWorkspace U v - actWorkspace U t := by
  funext p; exact congrFun (U.toLinearEquiv.map_sub (fun w => v (w,p.2)) (fun w => t (w,p.2))) p.1

theorem act_word (U : Unitary W) (v : State W) (y : BitVec b) :
    actWorkspace U (withWord v y) = withWord (U v) y := by
  funext p
  by_cases he : p.2=y
  · simp [actWorkspace,withWord,he]
  · simp only [actWorkspace,withWord,he,ite_false]
    exact congrFun U.toLinearEquiv.map_zero _

noncomputable def erase (U : Unitary W) (rd : W → BitVec b) (v : State W) (y : BitVec b) :=
  actWorkspace U.inverse (QuantumCleanCircuit.permutationState (copyWord rd)
    (actWorkspace U (withWord v y)))

noncomputable def wrong (rd : W → BitVec b) (y : BitVec b) (v : State W) : ℝ :=
  ∑ w, if rd w=y then 0 else Complex.normSq (v w)

private theorem xor_iff (z r y : BitVec b) : z ^^^ r = y ↔ z = y ^^^ r := by
  constructor
  · intro h; rw [←h,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  · rintro rfl; simp [BitVec.xor_assoc]

private theorem two_spikes (u : ℂ) (y r : BitVec b) :
    (∑ z : BitVec b, Complex.normSq ((if z ^^^ r=y then u else 0) - (if z=0 then u else 0))) =
      2*(if r=y then 0 else Complex.normSq u) := by
  classical
  simp_rw [xor_iff]
  by_cases he : r=y
  · subst r; simp
  · have nz : y ^^^ r ≠ 0 := fun hz => he (BitVec.xor_eq_zero_iff.mp hz).symm
    have row (z : BitVec b) : Complex.normSq ((if z=y ^^^ r then u else 0)-(if z=0 then u else 0)) =
        (if z=y ^^^ r then Complex.normSq u else 0)+(if z=0 then Complex.normSq u else 0) := by
      by_cases e : z=y ^^^ r
      · subst z; simp only [ite_true, nz, ite_false, sub_zero, add_zero]
      · simp only [e,ite_false,zero_add]; by_cases ez : z=0 <;> simp only [ez,ite_true,ite_false,zero_sub,Complex.normSq_neg,Complex.normSq_zero]
    simp only [row,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,he,ite_false]
    ring

/-- Exact error for copying a whole word and restoring the clean workspace.
Every wrong word contributes two orthogonal basis components. -/
theorem erase_error (U : Unitary W) (rd : W → BitVec b) (v : State W) (y : BitVec b) :
    mass (erase U rd v y - withWord v 0) = 2*wrong rd y (U v) := by
  have ret : withWord v (0:BitVec b) = actWorkspace U.inverse (withWord (U v) 0) := by
    rw [act_word,U.inverse_apply]
  rw [ret,erase,←act_sub,act_mass,act_word]
  unfold mass wrong
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact two_spikes (U v w) y (rd w)

variable {Q : Type*} [Fintype Q]

noncomputable def erasedSectors (amp : Q → ℂ) (U : Q → Unitary W) (rd : Q → W → BitVec b)
    (v : State W) (wanted : Q → BitVec b) : State (Q × (W × BitVec b)) :=
  fun p => amp p.1 * erase (U p.1) (rd p.1) v (wanted p.1) p.2

def cleanSectors (amp : Q → ℂ) (v : State W) : State (Q × (W × BitVec b)) :=
  fun p => amp p.1 * withWord v 0 p.2

theorem sector_error (amp : Q → ℂ) (U : Q → Unitary W) (rd : Q → W → BitVec b)
    (v : State W) (wanted : Q → BitVec b) :
    mass (erasedSectors amp U rd v wanted - cleanSectors amp v) =
    ∑ k, Complex.normSq (amp k)*(2*wrong (rd k) (wanted k) (U k v)) := by
  unfold mass
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [←erase_error, mass, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change Complex.normSq (amp k * _ - amp k * _) = Complex.normSq (amp k)*Complex.normSq (_-_)
  rw [←mul_sub,Complex.normSq_mul]

/-- Only occupied residue sectors need high-probability decoding. A later
unitary, including the forward half QFT with spectators, preserves the
same bound. -/
theorem after_QFT {amp : Q → ℂ} (unit : mass amp = 1) (U : Q → Unitary W)
    (rd : Q → W → BitVec b) (v : State W) (wanted : Q → BitVec b)
    (A : Unitary (Q × (W × BitVec b))) (δ : ℝ)
    (accuracy : ∀ k, amp k ≠ 0 → wrong (rd k) (wanted k) (U k v) ≤ δ) :
    mass (A (erasedSectors amp U rd v wanted) - A (cleanSectors amp v)) ≤ 2*δ := by
  have he : A (erasedSectors amp U rd v wanted - cleanSectors amp v) =
      A (erasedSectors amp U rd v wanted) - A (cleanSectors amp v) := A.toLinearEquiv.map_sub _ _
  rw [←he,A.mass_preserved,sector_error]
  calc _ ≤ ∑ k, Complex.normSq (amp k)*(2*δ) := by
         apply Finset.sum_le_sum; intro k _
         by_cases h : amp k=0
         · simp [h]
         · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (accuracy k h) (by norm_num)) (Complex.normSq_nonneg _)
       _ = _ := by rw [←Finset.sum_mul,show ∑ k, Complex.normSq (amp k)=1 from unit,one_mul]

end PESS.PaperWindowErasure
