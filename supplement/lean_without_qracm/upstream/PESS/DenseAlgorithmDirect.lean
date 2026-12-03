module

public import PESS.QuantumCompactAccess
public import PESS.DenseAlgorithmLaw
public import PESS.DenseAlgorithmFibers

@[expose] public section

/-!
# The actual many-pairs branch of the dense collision procedure

Every ordered full collision has exactly one compact pair-search position.
The search uses the executable rational cap for the guessed lower bound
Delta²/S. Its output is recovered through the fixed dictionary and checked
exactly. A counted number of fresh repetitions yields constant success.
-/

namespace PESS.DenseAlgorithmDirect

open scoped BigOperators
open DenseBin DenseAlgorithmLaw DenseAlgorithmFibers CompactDictionary SearchExecution

section CountPairs
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Fiber multiplicities count exactly all ordered, distinct equal-key pairs. -/
theorem orderedPairs_card (key : X → ℤ) :
    ExcessProfile.orderedPairs (profile key Finset.univ) =
      Fintype.card {xy : X × X // xy.1 ≠ xy.2 ∧ key xy.1 = key xy.2} := by
  classical
  let pairs : Finset (X × X) := Finset.univ.filter (fun xy => xy.1 ≠ xy.2 ∧ key xy.1 = key xy.2)
  have hmap : (↑pairs : Set (X × X)).MapsTo (fun xy => key xy.1) (Finset.univ.image key) := by
    intro xy hxy
    exact Finset.mem_image.mpr ⟨xy.1, Finset.mem_univ _, rfl⟩
  have hf (v : ℤ) : pairs.filter (fun xy => key xy.1 = v) =
      (Finset.univ.filter (fun x => key x = v)).offDiag := by
    ext xy
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    aesop
  have hc := Finset.card_eq_sum_card_fiberwise hmap
  simp_rw [hf, Finset.offDiag_card] at hc
  rw [Fintype.card_subtype]
  change _ = pairs.card
  rw [hc]
  unfold ExcessProfile.orderedPairs
  change (∑ i : Keys key Finset.univ, count key Finset.univ i.val * (count key Finset.univ i.val - 1)) = _
  rw [Finset.sum_coe_sort (Finset.univ.image key) (fun v => count key Finset.univ v * (count key Finset.univ v - 1))]
  apply Finset.sum_congr rfl
  intro v hv
  simp [count, Nat.mul_sub_left_distrib]

end CountPairs

variable {X L R K : Type*} [AddGroup K] [DecidableEq K]
  [Fintype X] [Nonempty X] [DecidableEq X] [Fintype R] [Nonempty R] [DecidableEq R]
variable (D : Split X L R K) (code : K → ℤ) (hcode : Function.Injective code)
  (leftInputs : List L) (hcomplete : ∀ l, l ∈ leftInputs)

def key (x : X) : ℤ := code (D.value x)

/-- Exact postprocessing of a compact pair-search position. -/
def recoverPair (u : X × R) : Option (X × X) :=
  match recover D code leftInputs (D.value u.1) u.2 with
  | none => none
  | some y => if u.1 ≠ y ∧ key D code u.1 = key D code y then some (u.1, y) else none

theorem recoverPair_valid (u : X × R) (xy : X × X)
    (h : recoverPair D code leftInputs u = some xy) :
    xy.1 ≠ xy.2 ∧ key D code xy.1 = key D code xy.2 := by
  unfold recoverPair at h
  split at h
  · contradiction
  · split_ifs at h with hv
    · have he := Option.some.inj h
      simpa only [← he] using hv

include hcode hcomplete in
theorem recoverPair_predicate
    (hclean : (prepared D code leftInputs).collision = none) :
    (fun u => (recoverPair D code leftInputs u).isSome) = pairMarked D code leftInputs := by
  funext u
  cases hr : recover D code leftInputs (D.value u.1) u.2 with
  | none => simp [recoverPair, pairMarked, hr]
  | some y =>
    have hy := (recover_iff D code hcode leftInputs hcomplete hclean (D.value u.1) u.2 y).mp hr
    by_cases h : u.1 = y <;> simp [recoverPair, pairMarked, hr, key, hy.2, h]

include hcode hcomplete in
theorem direct_marked_count
    (hclean : (prepared D code leftInputs).collision = none) :
    markedCount (fun u => (recoverPair D code leftInputs u).isSome) =
      ExcessProfile.orderedPairs (profile (key D code) Finset.univ) := by
  rw [recoverPair_predicate D code hcode leftInputs hcomplete hclean]
  change (Finset.univ.filter (fun u => pairMarked D code leftInputs u = true)).card = _
  rw [← Fintype.card_subtype]
  rw [ordered_collision_count D code hcode leftInputs hcomplete hclean, orderedPairs_card]
  apply Fintype.card_congr
  exact Equiv.subtypeEquivRight (fun xy => by simp only [key, hcode.eq_iff])

/-- The supplied parameters determine an entirely executable natural search cap. -/
def directCap (S Δ : ℕ) : ℕ :=
  SearchBudget.rationalCap (Fintype.card X * Fintype.card R) (Δ ^ 2) S

/-- The quantum predicate receives the already sorted fixed table as a captured value. -/
def capturedRecoverPair (table : SortedDictionary.Prepared L) (u : X × R) : Option (X × X) :=
  match (QuantumCompactAccess.query D code table (D.value u.1) u.2).value with
  | none => none
  | some y => if u.1 ≠ y ∧ key D code u.1 = key D code y then some (u.1, y) else none

theorem capturedRecoverPair_refines :
    capturedRecoverPair D code (prepared D code leftInputs) = recoverPair D code leftInputs := rfl

noncomputable def directAttemptPrepared (table : SortedDictionary.Prepared L) (S Δ : ℕ) :
    Law (Option (X × X)) :=
  mapLaw (searchLaw (fun u => (capturedRecoverPair D code table u).isSome)
      (directCap (X := X) (R := R) S Δ))
    (fun o => o.bind (capturedRecoverPair D code table))

noncomputable def directAttempt (S Δ : ℕ) : Law (Option (X × X)) :=
  let table := prepared D code leftInputs
  directAttemptPrepared D code table S Δ

theorem directAttempt_support (S Δ : ℕ) (xy : X × X)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ key D code xy.1 = key D code xy.2)) :
    (directAttempt D code leftInputs S Δ).weight (some xy) = 0 := by
  apply map_weight_zero
  intro o ho
  cases o with
  | none => simp at ho
  | some u => exact hbad (recoverPair_valid D code leftInputs u xy ho)

include hcode hcomplete in
/-- Many actual ordered collisions give a quarter-success compact quantum search. -/
theorem directAttempt_success
    (hclean : (prepared D code leftInputs).collision = none) (S Δ : ℕ)
    (hS : 0 < S) (hΔ : 0 < Δ)
    (hmany : (Δ : ℝ) ^ 2 / S ≤
      ExcessProfile.orderedPairs (profile (key D code) Finset.univ)) :
    (1 : ℝ) / 4 ≤ success (directAttempt D code leftInputs S Δ) := by
  rw [directAttempt, directAttemptPrepared, recovered_success]
  have hmarked : ((Δ ^ 2 : ℕ) : ℝ) / S ≤
      markedCount (fun u => (recoverPair D code leftInputs u).isSome) := by
    rw [direct_marked_count D code hcode leftInputs hcomplete hclean]
    simpa using hmany
  have hcard : Fintype.card (X × R) ≤ Fintype.card X * Fintype.card R := by simp
  have hlarge : Δ ^ 2 ≤ (Fintype.card X * Fintype.card R) * S := by
    have hcount : (markedCount (fun u => (recoverPair D code leftInputs u).isSome) : ℝ) ≤
        Fintype.card X * Fintype.card R := by
      exact_mod_cast (markedCount_le (fun u => (recoverPair D code leftInputs u).isSome)).trans hcard
    have h := (div_le_iff₀ (by exact_mod_cast hS : (0 : ℝ) < S)).mp (hmarked.trans hcount)
    exact_mod_cast h
  exact SearchBudget.rational_search_success _ _ _ _ hcard (by positivity) hS hlarge hmarked

noncomputable def directSolver (S Δ : ℕ) : Law (Option (X × X)) :=
  ProbabilisticControl.retryLaw (directAttempt D code leftInputs S Δ) 8

include hcode hcomplete in
theorem directSolver_success
    (hclean : (prepared D code leftInputs).collision = none) (S Δ : ℕ)
    (hS : 0 < S) (hΔ : 0 < Δ)
    (hmany : (Δ : ℝ) ^ 2 / S ≤
      ExcessProfile.orderedPairs (profile (key D code) Finset.univ)) :
    (2 : ℝ) / 3 ≤ success (directSolver D code leftInputs S Δ) := by
  apply ProbabilisticControl.retry_two_thirds
  have hs := directAttempt_success D code hcode leftInputs hcomplete hclean S Δ hS hΔ hmany
  rw [success, ProbabilisticControl.attempt_sum_some] at hs
  norm_num
  linarith

theorem directSolver_support (S Δ : ℕ) (xy : X × X)
    (hbad : ¬ (xy.1 ≠ xy.2 ∧ key D code xy.1 = key D code xy.2)) :
    (directSolver D code leftInputs S Δ).weight (some xy) = 0 := by
  apply ProbabilisticControl.retry_preserves_support
    (directAttempt D code leftInputs S Δ) (fun xy => xy.1 ≠ xy.2 ∧ key D code xy.1 = key D code xy.2)
  · exact directAttempt_support D code leftInputs S Δ
  · exact hbad

/-- This cap bound holds for every positive excess guess, even when it overestimates marks. -/
theorem directCap_budget (S Δ : ℕ) (hΔ : 0 < Δ) :
    (directCap (X := X) (R := R) S Δ : ℝ) ≤
      4 * Real.sqrt (((Fintype.card X * Fintype.card R * S : ℕ) : ℝ) / (Δ ^ 2 : ℕ)) + 4 :=
  SearchBudget.rationalCap_upper _ _ _ (by positivity)

end PESS.DenseAlgorithmDirect
