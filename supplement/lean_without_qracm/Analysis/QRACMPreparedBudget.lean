import Analysis.QRACMPreparedDecoders
import Historical.WindowCappedTables
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Prepared-factor lookup-stage budget at the manuscript radius

This counts the guarded decoder stages of the actual finite search schedule,
including the repeated table seeds and both forward and inverse circuits.
The implementation and cost of each address marker are separate.
-/

namespace PESS.QRACMPrepared

open QuantumPreparation QuantumAmplification SearchExecution
open WindowCappedTables WindowCappedPivot

def addressOverhead (ws : List ℕ) (d : ℕ) : ℕ :=
  (ws.length + 1) * ((4000 * SmallSchedule.w ws d) * (8 * SmallSchedule.w ws d))

def tableOverhead (left right : List ℕ) : ℕ :=
  (left.length + right.length + 1) *
    (addressOverhead left (left.length / 10) + addressOverhead right (right.length / 10))

private theorem padded_address_bound (left right : List ℕ) (q : ℕ) (hq : 0 < q)
    (hl : ∀ a ∈ left, a < q) (hr : ∀ a ∈ right, a < q)
    (hUV : left.length ≤ right.length) :
    Fintype.card (Fin (left.length + right.length + 1) ×
      Addresses left right (left.length / 10) (right.length / 10) q) ≤
      tableOverhead left right * 2 ^ (right.length / 10) := by
  let d := right.length / 10
  have hd : left.length / 10 ≤ d := Nat.div_le_div_right hUV
  have hL : Fintype.card (Address left (left.length / 10) q) ≤
      addressOverhead left (left.length / 10) * 2 ^ d := calc
    _ ≤ _ := address_bound left (left.length / 10) q hq hl
    _ = addressOverhead left (left.length / 10) * 2 ^ (left.length / 10) := by
      unfold addressOverhead
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)
  have hR : Fintype.card (Address right d q) ≤ addressOverhead right d * 2 ^ d := by
    have H := address_bound right d q hq hr
    convert H using 1
    unfold addressOverhead
    ring
  rw [Fintype.card_prod, Fintype.card_fin]
  unfold Addresses
  rw [Fintype.card_sum]
  change _ ≤ (left.length + right.length + 1) *
    (addressOverhead left (left.length / 10) + addressOverhead right d) * 2 ^ d
  have hs : Fintype.card (Address left (left.length / 10) q) +
      Fintype.card (Address right d q) ≤
      (addressOverhead left (left.length / 10) + addressOverhead right d) * 2 ^ d := by
    rw [add_mul]
    exact Nat.add_le_add hL hR
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ hs

/-- The decoder-stage count in all rounds has the claimed binary exponent.
The explicit overhead includes both table families and all repetitions. -/
theorem balanced_stage_budget (left right : List ℕ) (q : ℕ) (hq : 0 < q)
    (hl : ∀ a ∈ left, a < q) (hr : ∀ a ∈ right, a < q)
    (hUV : left.length ≤ right.length) (hbal : right.length ≤ left.length + 1) (j : ℕ)
    (hj : j < preparedCap (2 ^ right.length)) :
    let ell := left.length + right.length
    let A := Fin (ell + 1) × Addresses left right (left.length / 10) (right.length / 10) q
    (((amplificationCode j).count Instruction.prepare +
      (amplificationCode j).count Instruction.inversePrepare : ℕ) : ℝ) *
      ((2 * (20 * (ell+1)) * searchCap A : ℕ) : ℝ) ≤
      8192 * (20 * ((ell : ℝ) + 1)) * Real.sqrt (tableOverhead left right) *
        (2 : ℝ) ^ ((11 : ℝ) * ((ell : ℝ) + 1) / 40) := by
  intro ell A
  let d := right.length / 10
  let h := right.length
  have haddr : Fintype.card A ≤ tableOverhead left right * 2 ^ d :=
    padded_address_bound left right q hq hl hr hUV
  have haddr' : (Fintype.card A : ℝ) ≤
      (tableOverhead left right : ℝ) * (2 : ℝ) ^ d := by exact_mod_cast haddr
  have hpow : ((h + d : ℕ) : ℝ) * (1/2 : ℝ) ≤ (11 : ℝ) * ((ell : ℝ) + 1) / 40 := by
    have hd : (d : ℝ) * 10 ≤ h := by exact_mod_cast Nat.div_mul_le_self right.length 10
    have H : (h : ℝ) ≤ left.length + 1 := by exact_mod_cast hbal
    dsimp only [ell]
    push_cast
    linarith
  calc
    _ ≤ 8192 * (20 * ((ell : ℝ) + 1)) * Real.sqrt ((2 ^ h : ℕ) : ℝ) *
        Real.sqrt (Fintype.card A) := guarded_stages_total (A := A) ell (2 ^ h) j (by positivity) hj
    _ ≤ 8192 * (20 * ((ell : ℝ) + 1)) * Real.sqrt ((2 ^ h : ℕ) : ℝ) *
        Real.sqrt ((tableOverhead left right : ℝ) * (2 : ℝ) ^ d) := by gcongr
    _ = 8192 * (20 * ((ell : ℝ) + 1)) * Real.sqrt (tableOverhead left right) *
        (2 : ℝ) ^ (((h+d : ℕ) : ℝ) * (1/2 : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_mul (x := (tableOverhead left right : ℝ)) (by positivity)]
      have hs : Real.sqrt ((2 : ℝ) ^ h) * Real.sqrt ((2 : ℝ) ^ d) =
          (2 : ℝ) ^ (((h+d : ℕ) : ℝ) * (1/2 : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), ← pow_add, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← hs]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow) (by positivity)

end PESS.QRACMPrepared
