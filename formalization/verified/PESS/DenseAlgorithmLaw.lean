module
public import PESS.DenseBin
public import PESS.ProbabilisticControl
public import PESS.SearchBudget

@[expose] public section

/-!
# Finite execution laws for the dense algorithm

All branch and continuation laws below are constructed by finite probability
composition. The quantum primitive is the actual capped execution weights
from `SearchExecution`, with its failure mass retained explicitly.
-/

namespace PESS.DenseAlgorithmLaw

open scoped BigOperators
open PESS.DenseBin

noncomputable section

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- A deterministic return. -/
def pureLaw [DecidableEq α] (x : α) : Law α where
  weight y := if x = y then 1 else 0
  weight_nonneg y := by split_ifs <;> norm_num
  weight_sum := by simp

/-- Execute the first finite procedure and then its selected continuation. -/
def bindLaw (p : Law α) (q : α → Law β) : Law β where
  weight y := ∑ x, p.weight x * (q x).weight y
  weight_nonneg y := Finset.sum_nonneg (fun x _ => mul_nonneg (p.weight_nonneg x) ((q x).weight_nonneg y))
  weight_sum := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, Law.weight_sum, mul_one, p.weight_sum]

/-- Execute a deterministic map after a finite procedure. -/
def mapLaw [DecidableEq β] (p : Law α) (f : α → β) : Law β :=
  bindLaw p (fun x => pureLaw (f x))

theorem pure_expect [DecidableEq α] (x : α) (f : α → ℝ) :
    (pureLaw x).expect f = f x := by simp [Law.expect, pureLaw]

theorem bind_expect (p : Law α) (q : α → Law β) (f : β → ℝ) :
    (bindLaw p q).expect f = p.expect (fun x => (q x).expect f) := by
  simp only [Law.expect, bindLaw, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc]

theorem map_expect [DecidableEq β] (p : Law α) (g : α → β) (f : β → ℝ) :
    (mapLaw p g).expect f = p.expect (fun x => f (g x)) := by
  rw [mapLaw, bind_expect]
  simp only [pure_expect]

/-- A deterministic postprocessor assigns zero weight outside its actual image. -/
theorem map_weight_zero [DecidableEq β] (p : Law α) (f : α → β) (y : β)
    (h : ∀ x, f x ≠ y) : (mapLaw p f).weight y = 0 := by
  unfold mapLaw bindLaw
  apply Finset.sum_eq_zero
  intro x _
  simp only [pureLaw, ite_eq_right (h x), mul_zero]

/-- Postprocessing cannot place positive weight outside the image of supported states. -/
theorem map_weight_zero_of_support [DecidableEq β] (p : Law α) (f : α → β) (y : β)
    (h : ∀ x, f x = y → p.weight x = 0) : (mapLaw p f).weight y = 0 := by
  unfold mapLaw bindLaw
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : f x = y
  · rw [h x hx, zero_mul]
  · simp only [pureLaw, ite_eq_right hx, mul_zero]

def success (p : Law (Option α)) : ℝ := ∑ x, p.weight (some x)

theorem success_nonneg (p : Law (Option α)) : 0 ≤ success p :=
  Finset.sum_nonneg (fun x _ => p.weight_nonneg (some x))

theorem success_le_one (p : Law (Option α)) : success p ≤ 1 := by
  rw [success, PESS.ProbabilisticControl.attempt_sum_some]
  linarith [p.weight_nonneg none]

theorem success_expect (p : Law (Option α)) :
    success p = p.expect (fun o => if o.isSome then 1 else 0) := by
  simp [success, Law.expect, Fintype.sum_option]

theorem pure_success [DecidableEq α] (o : Option α) :
    success (pureLaw o) = if o.isSome then 1 else 0 := by
  rw [success_expect, pure_expect]

theorem bind_success (p : Law α) (q : α → Law (Option β)) :
    success (bindLaw p q) = p.expect (fun x => success (q x)) := by
  simp only [success, bindLaw]
  rw [Finset.sum_comm]
  simp only [Law.expect, ← Finset.mul_sum]

/-- A postprocessor preserves success when it is total on all positive-weight outputs. -/
theorem mapOption_success [DecidableEq β] (p : Law (Option α)) (f : α → Option β)
    (hs : ∀ x, f x = none → p.weight (some x) = 0) :
    success (mapLaw p (fun o => o.bind f)) = success p := by
  rw [success_expect, map_expect]
  simp only [Law.expect, Fintype.sum_option, Option.bind_none, Option.isSome_none,
    Bool.false_eq_true, ite_false, mul_zero, zero_add, Option.bind_some, success]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (f x).isSome = true
  · rw [ite_eq_left h, mul_one]
  · have hf : f x = none := Option.not_isSome_iff_eq_none.mp h
    rw [ite_eq_right h, mul_zero, hs x hf]

variable [Nonempty α]

/-- The actual padded quantum execution with validation and explicit failure. -/
def searchLaw (p : α → Bool) (cap : ℕ) : Law (Option α) where
  weight o := match o with
    | none => 1 - ∑ x, SearchExecution.cappedOutputWeight p cap x
    | some x => SearchExecution.cappedOutputWeight p cap x
  weight_nonneg o := by
    cases o with
    | none => exact sub_nonneg.mpr (SearchExecution.cappedOutputWeight_sum_le_one p cap)
    | some x => exact SearchExecution.cappedOutputWeight_nonneg p cap x
  weight_sum := by rw [Fintype.sum_option]; ring

theorem search_success (p : α → Bool) (cap : ℕ) :
    success (searchLaw p cap) = ∑ x, SearchExecution.cappedOutputWeight p cap x := rfl

/-- Exact witness recovery cannot discard any already validated search success. -/
theorem recovered_success [DecidableEq β] (f : α → Option β) (cap : ℕ) :
    success (mapLaw (searchLaw (fun x => (f x).isSome) cap) (fun o => o.bind f)) =
      ∑ x, SearchExecution.cappedOutputWeight (fun x => (f x).isSome) cap x := by
  rw [success_expect, map_expect]
  simp only [Law.expect, Fintype.sum_option, searchLaw, Option.bind_none, Option.isSome_none,
    Bool.false_eq_true, ite_false, mul_zero, zero_add, Option.bind_some]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : (f x).isSome = true
  · rw [ite_eq_left h, mul_one]
  · have hf : (f x).isSome = false := Bool.eq_false_iff.mpr h
    have hz := SearchExecution.cappedOutputWeight_invalid (fun x => (f x).isSome) cap x hf
    rw [ite_eq_right h, mul_zero, hz]

end

end PESS.DenseAlgorithmLaw
