import Encoding
import Discard

/-!
## Exact waste bound for the encoded sixteen-row trial

The row and column tests are charged once, in the unconditioned product law.
Atypical solutions incur the additional factor 1/U by the one-coordinate
argument on a full box. This estimate does not require independent labels.
-/

namespace PESS.ClassicalBridge.Matrices.Encoding
open ClassicalMass ClassicalMass.Transfer ClassicalSurvival ClassicalTree
open Finset Filter Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (P : Params) {m : ℕ}

def origins (q : Point (m+6)) (i : Fin m) : ℤ := ↑(P.U * first q i + 1)

theorem dot_sample (q : Point (m+6)) (u : Prefix P m) (d : Fin m → ℤ) :
    Box.dot (origins P q) d u = ∑ i, d i * (sample P q u i : ℤ) := by
  apply sum_congr rfl
  intro i _
  unfold origins sample SixSeed.entry
  push_cast
  ring

variable (cap : ℕ) (hc : 0 < cap) (typical : Columns m → Prop)

/-- Discarding an atypical representation loses its probability precisely
when its nonzero total solves the equation. -/
theorem loss_eq (ht : ∀ v, typical v → shape 4 (encode v))
    (x : Point m) (v : Columns m) :
    (if solves x (ClassicalMass.total ∘ v) then prob v else 0) -
        weight (plan P cap hc typical) x v =
      (if solves x (ClassicalMass.total ∘ v) then
         (if typical v then 0 else prob v) else 0) := by
  by_cases hs : solves x (ClassicalMass.total ∘ v)
  · rw [ite_eq_left hs, ite_eq_left hs]
    by_cases h : typical v
    · rw [ite_eq_left h]
      by_cases hp : 0 < prob v
      · rw [weight, ite_eq_left (eligible_of_shape P cap hc typical x v hs hp h (ht v h)),
          sub_self]
      · have hz := le_antisymm (le_of_not_gt hp) (prob_nonneg v)
        simp [weight, hz]
    · have he : ¬eligible (plan P cap hc typical) x v := fun h' => h h'.2.1
      rw [weight, ite_eq_right he, ite_eq_right h, sub_zero]
  · have he : ¬eligible (plan P cap hc typical) x v := fun h' => hs h'.1
    rw [weight, ite_eq_right he, ite_eq_right hs, ite_eq_right hs, sub_zero]

theorem loss_one (q : Point (m+6)) (v : Columns m) :
    avg (fun u : Prefix P m =>
      if solves (sample P q u) (ClassicalMass.total ∘ v)
        then (if typical v then 0 else prob v) else 0) ≤
      (if typical v then 0 else prob v) / (P.U:ℝ) := by
  let d := ClassicalMass.total ∘ v
  let w := if typical v then 0 else prob v
  have hw : 0 ≤ w := by unfold w; split; exact le_rfl; exact prob_nonneg v
  have hu : 0 < (P.U:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  by_cases hz : d = 0
  · have hs (u : Prefix P m) : ¬solves (sample P q u) (ClassicalMass.total ∘ v) :=
      fun h => h.1 hz
    simp only [hs, ↓reduceIte, avg_const]
    exact div_nonneg hw hu.le
  · have he (u : Prefix P m) :
        solves (sample P q u) (ClassicalMass.total ∘ v) ↔
          Box.dot (origins P q) d u = 0 := by
      rw [dot_sample]
      exact and_iff_right hz
    have hh := mul_le_mul_of_nonneg_left (Box.exact_fraction (origins P q) d hz P.U) hw
    simp_rw [he]
    simpa only [avg, ← mul_div_assoc, mul_sum, mul_ite, mul_one, mul_zero] using hh

theorem avg_sum {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => ∑ b, f a b) = ∑ b, avg (fun a => f a b) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

/-- The factor 20L is the reciprocal of the survival threshold. -/
theorem waste_bound (q : Point (m+6)) (ht : ∀ v, typical v → shape 4 (encode v)) :
    (trial (plan P cap hc typical) q).waste ≤
      20 * (population m : ℝ) * (∑ v, if typical v then 0 else prob v) / P.U := by
  have h : avg (fun u : Prefix P m =>
      solvedWeight (sample P q u) ClassicalMass.total (mixture ClassicalMass.total base) -
      mass (weight (plan P cap hc typical) (sample P q u))) ≤
      (∑ v, if typical v then 0 else prob v) / (P.U:ℝ) := by
    change avg (fun u : Prefix P m => (∑ v : Columns m,
        if solves (sample P q u) (ClassicalMass.total ∘ v) then prob v else 0) -
      ∑ v, weight (plan P cap hc typical) (sample P q u) v) ≤ _
    simp_rw [← sum_sub_distrib, loss_eq P cap hc typical ht]
    rw [avg_sum]
    apply le_trans (sum_le_sum (fun v _ => loss_one P typical q v))
    simp only [div_eq_mul_inv, sum_mul]
    exact le_rfl
  change _ / (1 / (20 * (population m : ℝ))) ≤ _
  rw [one_div, div_inv_eq_mul, mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end
end PESS.ClassicalBridge.Matrices.Encoding

#print axioms PESS.ClassicalBridge.Matrices.Encoding.loss_eq
#print axioms PESS.ClassicalBridge.Matrices.Encoding.loss_one
#print axioms PESS.ClassicalBridge.Matrices.Encoding.waste_bound
