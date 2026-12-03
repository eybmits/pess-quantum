module

public import PESS.DenseAlgorithmEndToEnd

@[expose] public section

/-!
# Complete dense history cost, including all unsuccessful trials

The bound is attached to the exact execution whose output refines the dense
solver. It charges the actual sieve, selected suffix tables, bounded rank
sampling, sorting, fixed-table searches, direct branch, and repetitions.
It counts word/decoder macros. Circuit realization and the bit cost of each
macro are deliberately not asserted by this theorem.
-/

namespace PESS.DenseWholeCost

set_option maxRecDepth 2000
set_option maxHeartbeats 1200000

open scoped BigOperators
open PESS.DenseBin PESS.DenseAlgorithmLaw PESS.DenseAlgorithmExecution
open PESS.DenseAlgorithmMixture PESS.DenseAlgorithmTape PESS.DenseAlgorithmBinTrace
open PESS.CountingBitAdditive PESS.PrimeHashList PESS.DenseAlgorithmParameters

def inputWidth (program : Program) : ℕ :=
  PESS.DenseAlgorithmParameters.width (PESS.CountingResource.programBits program) (keyBits program)

noncomputable def scale (program : Program) (S Δ : ℕ) : ℝ :=
  S + (Fintype.card (InputBox program) : ℝ) / (S * Real.sqrt Δ)

theorem scale_nonneg (program : Program) (S Δ : ℕ) : 0 ≤ scale program S Δ := by
  unfold scale
  positivity

theorem le_scale (program : Program) (S Δ : ℕ) : (S : ℝ) ≤ scale program S Δ := by
  unfold scale
  exact le_add_of_nonneg_right (by positivity)

theorem width_ge (program : Program) : 20 ≤ inputWidth program := by
  unfold inputWidth PESS.DenseAlgorithmParameters.width
  omega

private theorem pow_mono (program : Program) {a b : ℕ} (h : a ≤ b) :
    (inputWidth program : ℝ) ^ a ≤ (inputWidth program : ℝ) ^ b := by
  apply pow_le_pow_right₀
  · exact_mod_cast (show 1 ≤ inputWidth program from le_trans (by decide) (width_ge program))
  · exact h

private theorem scaled_power_bound (program : Program) (S Δ a b : ℕ) (hab : a ≤ b) :
    (S : ℝ) * (inputWidth program : ℝ) ^ a ≤
      (inputWidth program : ℝ) ^ b * scale program S Δ := by
  have h := mul_le_mul (le_scale program S Δ) (pow_mono program hab)
    (by positivity) (scale_nonneg program S Δ)
  simpa only [mul_comm] using h

theorem selected_bounded (program : Program) (S Δ : ℕ)
    (hS : 0 < S) (hSM : S ≤ Fintype.card (InputBox program)) (hΔ : 0 < Δ)
    (primes : Vector ℕ (2 ^ primeExponent program S))
    (hprimes : primes = primeTable (primeExponent program S))
    (z : Choice (primeExponent program S)) :
    (PESS.DenseAlgorithmEndToEnd.selected program (primeExponent program S) S Δ primes hprimes z).Bounded
      (33554432 * (inputWidth program : ℝ) ^ 4 * scale program S Δ) := by
  let ell := PESS.CountingResource.programBits program
  let L := keyBits program
  let c := PESS.CountingRankerCost.selected program (primeExponent program S) primes hprimes z
  have hL : 0 < L := by unfold L keyBits; omega
  have hSpow : S ≤ 2 ^ ell := hSM.trans (PESS.CountingResource.program_population_le program)
  have hsize : c.1.size ≤ 2 ^ ell := by
    rw [c.1.size_eq_card]
    exact (Finset.card_le_univ _).trans (PESS.CountingResource.program_population_le program)
  have hb := PESS.DenseAlgorithmRankExecution.generated_bounded c.1 (key program)
    S L ell (Fintype.card (InputBox program)) Δ hS hL hSM hSpow hΔ hsize
  have hc := PESS.DenseAlgorithmPreprocessCost.generated_selected program S L ell hS hL hSpow
    le_rfl primes hprimes z
  have hcr : (c.2 : ℝ) ≤ 2048 * (S : ℝ) * (inputWidth program : ℝ) ^ 3 := by exact_mod_cast hc
  have hcp : (c.2 : ℝ) ≤ 2048 * (inputWidth program : ℝ) ^ 4 * scale program S Δ := by
    have h := scaled_power_bound program S Δ 3 4 (by decide)
    nlinarith only [hcr, h]
  intro history
  have he := Execution.prepend_bounded _ [.classical c.2] _ hb history
  change (traceCount ((PESS.DenseAlgorithmEndToEnd.selected program
    (primeExponent program S) S Δ primes hprimes z).trace history) : ℝ) ≤ _ at he
  have he' : (traceCount ((PESS.DenseAlgorithmEndToEnd.selected program
      (primeExponent program S) S Δ primes hprimes z).trace history) : ℝ) ≤
      (c.2 : ℝ) + 16777216 * (inputWidth program : ℝ) ^ 4 * scale program S Δ := by
    simpa only [inputWidth, scale, ell, L, traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Event.count, add_zero] using he
  have hn : 0 ≤ (inputWidth program : ℝ) ^ 4 * scale program S Δ :=
    mul_nonneg (by positivity) (scale_nonneg program S Δ)
  nlinarith only [he', hcp, hn]

theorem primeAttempt_bounded (program : Program) (S Δ : ℕ)
    (hS : 0 < S) (hSM : S ≤ Fintype.card (InputBox program)) (hΔ : 0 < Δ)
    (primes : Vector ℕ (2 ^ primeExponent program S))
    (hprimes : primes = primeTable (primeExponent program S)) :
    (PESS.DenseAlgorithmEndToEnd.primeAttempt program (primeExponent program S) S Δ primes hprimes).Bounded
      (67108864 * (inputWidth program : ℝ) ^ 4 * scale program S Δ) := by
  have hSpow := hSM.trans (PESS.CountingResource.program_population_le program)
  have hj := prime_exponent_le S (keyBits program) (PESS.CountingResource.programBits program) hS hSpow
  have hs := size_le_self (primeExponent program S + 1)
  have hbits : primeExponent program S + rangeExponent (primeExponent program S) ≤ 4 * inputWidth program := by
    unfold rangeExponent inputWidth PESS.DenseAlgorithmParameters.width primeExponent at *
    omega
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hw : (1 : ℝ) ≤ inputWidth program := by exact_mod_cast (width_ge program).trans' (by decide)
  have hp : (inputWidth program : ℝ) ≤ (inputWidth program : ℝ) ^ 4 := by
    simpa only [pow_one] using pow_mono program (by decide : 1 ≤ 4)
  have hsc : (1 : ℝ) ≤ scale program S Δ := hSr.trans (le_scale program S Δ)
  have hbitR : ((primeExponent program S + rangeExponent (primeExponent program S) : ℕ) : ℝ) ≤
      4 * (inputWidth program : ℝ) ^ 4 * scale program S Δ := by
    calc
      _ ≤ 4 * (inputWidth program : ℝ) := by exact_mod_cast hbits
      _ ≤ 4 * (inputWidth program : ℝ) ^ 4 * scale program S Δ := by nlinarith
  have hb := Execution.mixed_bounded (PESS.DenseAlgorithmFibers.primeLaw (primeExponent program S))
    (PESS.DenseAlgorithmEndToEnd.selected program (primeExponent program S) S Δ primes hprimes)
    _ (selected_bounded program S Δ hS hSM hΔ primes hprimes)
  intro history
  have he := Execution.prepend_bounded _ [.classical
    (primeExponent program S + rangeExponent (primeExponent program S))] _ hb history
  have he' : (traceCount ((PESS.DenseAlgorithmEndToEnd.primeAttempt program
      (primeExponent program S) S Δ primes hprimes).trace history) : ℝ) ≤
      ((primeExponent program S + rangeExponent (primeExponent program S) : ℕ) : ℝ) +
        33554432 * (inputWidth program : ℝ) ^ 4 * scale program S Δ := by
    simpa only [PESS.DenseAlgorithmEndToEnd.primeAttempt, traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Event.count, add_zero] using he
  have hn : 0 ≤ (inputWidth program : ℝ) ^ 4 * scale program S Δ :=
    mul_nonneg (by positivity) (scale_nonneg program S Δ)
  nlinarith only [he', hbitR, hn]

theorem prime_bounded (program : Program) (S Δ : ℕ)
    (hS : 0 < S) (hSM : S ≤ Fintype.card (InputBox program)) (hΔ : 0 < Δ) :
    (PESS.DenseAlgorithmEndToEnd.prime program (primeExponent program S) S Δ).Bounded
      (2199023255552 * (inputWidth program : ℝ) ^ 6 * scale program S Δ) := by
  have hSpow := hSM.trans (PESS.CountingResource.program_population_le program)
  have hL : 0 < keyBits program := by unfold keyBits; omega
  have hr := generated_repetitions_le S (keyBits program) (PESS.CountingResource.programBits program)
    hS hL hSpow
  have hrr : (repetitions (primeExponent program S) S : ℝ) ≤ 16640 * (inputWidth program : ℝ) ^ 2 := by
    exact_mod_cast hr
  have ht := PESS.DenseAlgorithmPreprocessCost.generated_prime_table S (keyBits program)
    (PESS.CountingResource.programBits program) hS hL hSpow
  have htr : ((PESS.PrimeHashCost.tableWithCost (primeExponent program S)).2 : ℝ) ≤
      8192 * (S : ℝ) * (inputWidth program : ℝ) ^ 3 := by exact_mod_cast ht
  have htp : ((PESS.PrimeHashCost.tableWithCost (primeExponent program S)).2 : ℝ) ≤
      8192 * (inputWidth program : ℝ) ^ 6 * scale program S Δ := by
    have h := scaled_power_bound program S Δ 3 6 (by decide)
    nlinarith only [htr, h]
  have hrep : (repetitions (primeExponent program S) S : ℝ) *
      (67108864 * (inputWidth program : ℝ) ^ 4 * scale program S Δ) ≤
      1116691496960 * (inputWidth program : ℝ) ^ 6 * scale program S Δ := by
    calc
      _ ≤ (16640 * (inputWidth program : ℝ) ^ 2) *
          (67108864 * (inputWidth program : ℝ) ^ 4 * scale program S Δ) :=
        mul_le_mul_of_nonneg_right hrr (by positivity [scale_nonneg program S Δ])
      _ = _ := by ring
  have hb := Execution.repeated_bounded
    (PESS.DenseAlgorithmEndToEnd.primeAttempt program (primeExponent program S) S Δ
      (PESS.PrimeHashCost.tableWithCost (primeExponent program S)).1
      (PESS.PrimeHashCost.table_output _))
    (repetitions (primeExponent program S) S)
    (67108864 * (inputWidth program : ℝ) ^ 4 * scale program S Δ)
    (by positivity [scale_nonneg program S Δ])
    (primeAttempt_bounded program S Δ hS hSM hΔ _ _)
  intro history
  have he := Execution.prepend_bounded _ [.classical
    (PESS.PrimeHashCost.tableWithCost (primeExponent program S)).2] _ hb history
  have he' : (traceCount ((PESS.DenseAlgorithmEndToEnd.prime program
      (primeExponent program S) S Δ).trace history) : ℝ) ≤
      ((PESS.PrimeHashCost.tableWithCost (primeExponent program S)).2 : ℝ) +
        repetitions (primeExponent program S) S *
          (67108864 * (inputWidth program : ℝ) ^ 4 * scale program S Δ) := by
    simpa only [PESS.DenseAlgorithmEndToEnd.prime, traceCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Event.count, add_zero] using he
  have hn : 0 ≤ (inputWidth program : ℝ) ^ 6 * scale program S Δ :=
    mul_nonneg (by positivity) (scale_nonneg program S Δ)
  nlinarith only [he', htp, hrep, hn]

private theorem log2_le_of_le_pow (n ell : ℕ) (hn : n ≤ 2 ^ ell) : n.log2 ≤ ell := by
  by_cases hz : n = 0
  · simp [hz]
  · have hp : n < 2 ^ (ell + 1) := by
      rw [pow_succ]
      have hpos := Nat.two_pow_pos ell
      omega
    have hl := (Nat.log2_lt hz).mpr hp
    omega

section Direct

variable {X L R K : Type} [AddGroup K] [DecidableEq K]
  [Fintype X] [Nonempty X] [DecidableEq X]
  [Fintype R] [Nonempty R] [DecidableEq R]

/-- The direct branch's actual random ticket and table probes obey O(S) times input width. -/
theorem direct_bounded (D : PESS.CompactDictionary.Split X L R K)
    (code : K → ℤ) (table : PESS.SortedDictionary.Prepared L) (S Δ ell W : ℕ)
    (hS : 1 ≤ S) (hΔ : 0 < Δ) (hsize : table.data.size ≤ S)
    (hSpow : S ≤ 2 ^ ell) (hW : ell + 3 ≤ W)
    (hR : Fintype.card R * S ≤ 4 * Fintype.card X)
    (hdense : Fintype.card X ≤ S * Δ) :
    (PESS.DenseAlgorithmEndToEnd.direct D code table S Δ).Bounded (100 * (S : ℝ) * W) := by
  let Q := PESS.DenseAlgorithmDirect.directCap (X := X) (R := R) S Δ
  have hQ : (Q : ℝ) ≤ 8 * S + 4 := directCap_upper _ _ _ _ hΔ hR hdense
  have hlog : table.data.size.log2 ≤ ell := log2_le_of_le_pow _ _ (hsize.trans hSpow)
  have hqlog : (Q.log2 : ℝ) ≤ Q := by exact_mod_cast Nat.log2_le_self Q
  have hlogR : (table.data.size.log2 : ℝ) + 2 ≤ W := by exact_mod_cast (by omega : table.data.size.log2 + 2 ≤ W)
  have hSr : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hWr : (1 : ℝ) ≤ W := by exact_mod_cast (show 1 ≤ W by omega)
  have hcost : ((Q.log2 + 1 + (2 * Q + 1) * (table.data.size.log2 + 2) : ℕ) : ℝ) ≤
      100 * (S : ℝ) * W := by
    push_cast
    have hmult := mul_le_mul
      (show (2 : ℝ) * Q + 1 ≤ 16 * S + 9 by linarith) hlogR
      (by positivity : (0 : ℝ) ≤ table.data.size.log2 + 2) (by positivity : (0 : ℝ) ≤ 16 * S + 9)
    have hSW := mul_le_mul_of_nonneg_left hWr (Nat.cast_nonneg S)
    have hWS := mul_le_mul_of_nonneg_left hSr (Nat.cast_nonneg W)
    nlinarith
  intro history
  exact (PESS.DenseAlgorithmEndToEnd.direct_bounded D code table S Δ history).trans hcost

end Direct

/-- The complete integer dense branch, on every finite history, including failure histories. -/
theorem run_bounded (program : Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) (hΔ : 0 < Δ)
    (hdense : Fintype.card (InputBox program) ≤ S * Δ) :
    (PESS.DenseAlgorithmEndToEnd.run program S Δ hS hSN).Bounded
      (4398046511104 * (inputWidth program : ℝ) ^ 6 * scale program S Δ) := by
  let c := PESS.CountingBitSplit.choice program S hS hSN
  letI : Nonempty (PESS.CompactBoxSplit.Right (PESS.CountingBitSplit.radix program) c.index c.lowSize) :=
    ⟨PESS.CompactBoxSplit.zeroRight _ (PESS.CountingBitSplit.radix_positive program) c.index c.lowSize⟩
  let D := PESS.CountingBitSplit.chosenSplit program S hS hSN
  let xs := PESS.CompactBoxSplit.leftInputs (PESS.CountingBitSplit.radix program) c.index c.lowSize
  let table := PESS.DenseAlgorithmDictionaryCost.prepareWithCost (fun l => D.leftKey l) xs
  have hlen : xs.length ≤ S := by
    rw [PESS.CompactBoxSplit.leftInputs_length]
    exact c.left_le
  have hsize : table.1.data.size ≤ S := by
    rw [PESS.DenseAlgorithmDictionaryCost.prepare_output, PESS.SortedDictionary.prepare_size]
    exact hlen
  have hright : Fintype.card (PESS.CompactBoxSplit.Right (PESS.CountingBitSplit.radix program)
      c.index c.lowSize) * S ≤ 4 * Fintype.card (InputBox program) := by
    have h := PESS.CompactBoxSplit.right_budget (PESS.CountingBitSplit.radix program)
      (PESS.CountingBitSplit.radix_positive program) c.index c.lowSize S c.withinDigit c.left_large
    rw [PESS.CountingBitSplit.population_eq_card] at h
    simpa only [Nat.mul_comm] using h.le
  have hSpow : S ≤ 2 ^ PESS.CountingResource.programBits program :=
    hSN.le.trans (PESS.CountingResource.program_population_le program)
  have hW : PESS.CountingResource.programBits program + 3 ≤ inputWidth program := by
    unfold inputWidth PESS.DenseAlgorithmParameters.width
    omega
  have hdirect := direct_bounded D id table.1 S Δ (PESS.CountingResource.programBits program)
    (inputWidth program) hS hΔ hsize hSpow hW hright hdense
  have hrepeat := Execution.repeated_bounded _ 8 _ (by positivity) hdirect
  have hprime := prime_bounded program S Δ hS hSN.le hΔ
  have hcombined := Execution.followed_bounded _ _ _ _
    (mul_nonneg (by positivity) (scale_nonneg program S Δ)) hrepeat hprime
  have hlog : xs.length.log2 ≤ PESS.CountingResource.programBits program :=
    log2_le_of_le_pow _ _ (hlen.trans hSpow)
  have hsort := PESS.DenseAlgorithmDictionaryCost.prepare_work (fun l => D.leftKey l) xs
  have hpre : table.2 + xs.length ≤ 8 * S * inputWidth program := by
    have hb : (xs.length.log2 + 1) * xs.length ≤ inputWidth program * S :=
      Nat.mul_le_mul (by omega) hlen
    have hSW : S ≤ S * inputWidth program := by
      have hm := Nat.mul_le_mul_left S (show 1 ≤ inputWidth program by have := width_ge program; omega)
      simpa using hm
    change table.2 ≤ 7 * (xs.length.log2 + 1) * xs.length at hsort
    nlinarith
  have hscale : (S : ℝ) * inputWidth program ≤ (inputWidth program : ℝ) ^ 6 * scale program S Δ := by
    simpa only [pow_one] using scaled_power_bound program S Δ 1 6 (by decide)
  have hpreR : ((table.2 + xs.length : ℕ) : ℝ) ≤
      8 * (inputWidth program : ℝ) ^ 6 * scale program S Δ := by
    have h := (show ((table.2 + xs.length : ℕ) : ℝ) ≤ 8 * (S : ℝ) * inputWidth program by exact_mod_cast hpre)
    nlinarith
  have hfinal : ((table.2 + xs.length : ℕ) : ℝ) +
      (8 * (100 * (S : ℝ) * inputWidth program) +
        2199023255552 * (inputWidth program : ℝ) ^ 6 * scale program S Δ) ≤
      4398046511104 * (inputWidth program : ℝ) ^ 6 * scale program S Δ := by
    have hn : 0 ≤ (inputWidth program : ℝ) ^ 6 * scale program S Δ :=
      mul_nonneg (by positivity) (scale_nonneg program S Δ)
    nlinarith only [hpreR, hscale, hn]
  have hbound : (PESS.DenseAlgorithmEndToEnd.run program S Δ hS hSN).Bounded
      (((table.2 + xs.length : ℕ) : ℝ) + (8 * (100 * (S : ℝ) * inputWidth program) +
        2199023255552 * (inputWidth program : ℝ) ^ 6 * scale program S Δ)) := by
    unfold PESS.DenseAlgorithmEndToEnd.run
    apply Execution.prepend_bounded
    split
    · intro history
      simp only [Execution.atom, traceCount, List.map_nil, List.sum_nil, Nat.cast_zero]
      positivity [scale_nonneg program S Δ]
    · exact hcombined
  intro history
  exact (hbound history).trans hfinal

section Cyclic

variable {q : ℕ} [NeZero q]

theorem padding_cost_promises (digits : List (List (PESS.CountingDigits.Place q))) (S Δ : ℕ)
    (hΔ : 0 < Δ)
    (hdense : Fintype.card (PESS.DenseAlgorithmCyclic.Original digits) ≤ S * Δ) :
    0 < PESS.CountingCyclic.paddingExcess digits Δ ∧
    Fintype.card (InputBox (PESS.CountingCyclic.augmentedProgram digits
      (PESS.CountingCyclic.paddingHeight digits))) ≤
      (2 * S) * PESS.CountingCyclic.paddingExcess digits Δ := by
  have hH := PESS.DenseAlgorithmCyclic.paddingHeight_pos digits
  have hC := PESS.CyclicReduction.centralCount_at_least_half
    (show 2 * PESS.CountingCyclic.liftLevels digits ≤ PESS.CountingCyclic.paddingHeight digits from le_rfl)
  have hpos : 0 < PESS.CyclicReduction.centralCount
      (PESS.CountingCyclic.liftLevels digits) (PESS.CountingCyclic.paddingHeight digits) := by omega
  refine ⟨Nat.mul_pos hpos hΔ, ?_⟩
  rw [PESS.CountingCyclic.augmented_population digits _ hH]
  unfold PESS.CountingCyclic.paddingExcess
  nlinarith [Nat.mul_le_mul_left (PESS.CountingCyclic.paddingHeight digits) hdense,
    Nat.mul_le_mul_right (S * Δ) hC]

theorem padding_scale_bound (digits : List (List (PESS.CountingDigits.Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hΔ : 0 < Δ) :
    scale (PESS.CountingCyclic.augmentedProgram digits (PESS.CountingCyclic.paddingHeight digits))
      (2 * S) (PESS.CountingCyclic.paddingExcess digits Δ) ≤
      (PESS.CountingCyclic.paddingHeight digits : ℝ) *
        (S + (Fintype.card (PESS.DenseAlgorithmCyclic.Original digits) : ℝ) / (S * Real.sqrt Δ)) := by
  have hH : 2 ≤ PESS.CountingCyclic.paddingHeight digits := by
    unfold PESS.CountingCyclic.paddingHeight PESS.CountingCyclic.liftLevels
    omega
  have hC : 1 ≤ PESS.CyclicReduction.centralCount
      (PESS.CountingCyclic.liftLevels digits) (PESS.CountingCyclic.paddingHeight digits) := by
    unfold PESS.CyclicReduction.centralCount PESS.CountingCyclic.paddingHeight PESS.CountingCyclic.liftLevels
    omega
  have hDp : Δ ≤ PESS.CountingCyclic.paddingExcess digits Δ := by
    have h := Nat.mul_le_mul_right Δ hC
    simpa only [Nat.one_mul, PESS.CountingCyclic.paddingExcess] using h
  have hsqrt : Real.sqrt (Δ : ℝ) ≤ Real.sqrt (PESS.CountingCyclic.paddingExcess digits Δ : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hDp)
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have hDpos : (0 : ℝ) < Real.sqrt (Δ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hΔ)
  have hden : (S : ℝ) * Real.sqrt Δ ≤ (2 * S : ℕ) * Real.sqrt (PESS.CountingCyclic.paddingExcess digits Δ) := by
    exact mul_le_mul (by push_cast; nlinarith) hsqrt (Real.sqrt_nonneg _) (by positivity)
  have hdiv := div_le_div_of_nonneg_left
    (show (0 : ℝ) ≤ PESS.CountingCyclic.paddingHeight digits *
      Fintype.card (PESS.DenseAlgorithmCyclic.Original digits) by positivity)
    (mul_pos hSpos hDpos) hden
  have hlin : ((2 * S : ℕ) : ℝ) ≤ (PESS.CountingCyclic.paddingHeight digits : ℝ) * S := by
    exact_mod_cast Nat.mul_le_mul_right S hH
  unfold scale
  rw [PESS.CountingCyclic.augmented_population digits _ (PESS.DenseAlgorithmCyclic.paddingHeight_pos digits)]
  have hsum := add_le_add hlin hdiv
  push_cast at hsum ⊢
  convert hsum using 1 <;> ring

/-- The original cyclic population appears in the same-history bound; padding costs only
its explicit linear height and the augmented encoded width. -/
theorem cyclicRun_bounded (digits : List (List (PESS.CountingDigits.Place q))) (S Δ : ℕ)
    (hS : 1 ≤ S) (hSN : S < Fintype.card (PESS.DenseAlgorithmCyclic.Original digits))
    (hΔ : 0 < Δ)
    (hdense : Fintype.card (PESS.DenseAlgorithmCyclic.Original digits) ≤ S * Δ) :
    (PESS.DenseAlgorithmEndToEnd.cyclicRun digits S Δ hS hSN).Bounded
      (4398046511104 * (PESS.CountingCyclic.paddingHeight digits : ℝ) *
        (inputWidth (PESS.CountingCyclic.augmentedProgram digits (PESS.CountingCyclic.paddingHeight digits)) : ℝ) ^ 6 *
          (S + (Fintype.card (PESS.DenseAlgorithmCyclic.Original digits) : ℝ) / (S * Real.sqrt Δ))) := by
  have hp := padding_cost_promises digits S Δ hΔ hdense
  have hb := run_bounded
    (PESS.CountingCyclic.augmentedProgram digits (PESS.CountingCyclic.paddingHeight digits))
    (2 * S) (PESS.CountingCyclic.paddingExcess digits Δ) (by omega)
    (PESS.DenseAlgorithmCyclic.padded_budget_lt digits S hSN) hp.1 hp.2
  have hs := mul_le_mul_of_nonneg_left (padding_scale_bound digits S Δ hS hΔ)
    (show (0 : ℝ) ≤ 4398046511104 *
      (inputWidth (PESS.CountingCyclic.augmentedProgram digits (PESS.CountingCyclic.paddingHeight digits)) : ℝ) ^ 6
      by positivity)
  intro history
  exact (hb history).trans (by convert hs using 1 <;> ring)

end Cyclic

end PESS.DenseWholeCost
