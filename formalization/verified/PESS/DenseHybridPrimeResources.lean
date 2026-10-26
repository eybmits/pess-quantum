module

public import PESS.DenseHybridPrime
public import PESS.DenseWholeCost

@[expose] public section

/-! Uniform same-history native overhead for every prime, label, and retry. -/

namespace PESS.HybridExecution.Execution

open DenseAlgorithmBinTrace

theorem overhead_mono {A : Type} (e : HybridExecution.Execution A) (a b : ℝ)
    (hab : a ≤ b) (ha : e.Overhead a) : e.Overhead b := by
  intro h
  exact (ha h).trans (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

end PESS.HybridExecution.Execution

namespace PESS.DenseHybridPrimeResources

open CountingBitAdditive CountingBox DenseAlgorithmMixture PrimeHashList
open DenseHybridPrime HybridExecution DenseAlgorithmBinTrace

set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

def width (program : CountingBitAdditive.Program) (j : ℕ) : ℕ :=
  CountingResource.programBits program + keyBits program + program.length + j + 30

def factor (program : CountingBitAdditive.Program) (j : ℕ) : ℕ :=
  1073741824 * width program j ^ 3

theorem width_pos (program : CountingBitAdditive.Program) (j : ℕ) : 1 ≤ width program j := by
  unfold width
  omega

theorem factor_pos (program : CountingBitAdditive.Program) (j : ℕ) : 1 ≤ factor program j := by
  have h := Nat.one_le_pow 3 _ (width_pos program j)
  unfold factor
  omega

theorem key_log_bound (program : CountingBitAdditive.Program) :
    (CountingBitAdditive.width program).log2 ≤ keyBits program := by
  have hw : CountingBitAdditive.width program ≤ 2 ^ keyBits program := by
    have h := Nat.lt_size_self (2 * CountingBitAdditive.width program)
    have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
      (show (2 * CountingBitAdditive.width program).size ≤ keyBits program by unfold keyBits; omega)
    omega
  have h := BinHybridBackendResources.log2_mono hw
  simpa only [Nat.log2_two_pow] using h

theorem bin_width {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) (j : ℕ)
    (hp : p ≤ primeRange j) {r : ZMod p} (C : Certified (reduced p program) r) :
    BinHybridBackendResources.width program C (sampleSize j) ≤ 8 * width program j := by
  have hstate : 2 * p ≤ 2 ^ (rangeExponent j + 1) := by
    rw [pow_succ]
    change 2 * p ≤ 2 ^ rangeExponent j * 2
    dsimp only [primeRange] at hp
    omega
  have hlog := BinHybridBackendResources.log2_mono hstate
  rw [Nat.log2_two_pow] at hlog
  unfold rangeExponent at hlog
  have hkey := key_log_bound program
  have hsize := PrimeHashList.size_le_self (j + 1)
  unfold BinHybridBackendResources.width BinWordKey.width BinWordDecoder.width
  rw [BinWordKey.table_bits program C, DenseAlgorithmParameters.sampleSize_power_two, Nat.log2_two_pow]
  unfold FixedPredicateExecution.descriptionSize width rangeExponent
  omega

theorem bin_factor {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) (j : ℕ)
    (hp : p ≤ primeRange j) {r : ZMod p} (C : Certified (reduced p program) r) :
    BinHybridBackendResources.factor program C (sampleSize j) + 2 ≤ factor program j := by
  have h := Nat.pow_le_pow_left (bin_width program j hp C) 3
  have hpos := Nat.one_le_pow 3 _ (width_pos program j)
  unfold BinHybridBackendResources.factor factor
  nlinarith

theorem classical_overhead (operations : ℕ) (F : ℝ) (hF : 1 ≤ F) :
    ((HybridBinExecution.classicalUse operations).work : ℝ) ≤ F * (traceCount [.classical operations] : ℝ) := by
  simp only [HybridBinExecution.classicalUse_work, traceCount, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Event.count, add_zero]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hF (Nat.cast_nonneg operations)

theorem residueBody_overhead {p : ℕ} [NeZero p] (program : CountingBitAdditive.Program) (j : ℕ)
    (hp : p ≤ primeRange j) (r : ZMod p) (B num den : ℕ) :
    (residueBody program r (sampleSize j) B num den).Overhead (factor program j) := by
  apply HybridExecution.Execution.overhead_mono _
    ((BinHybridBackendResources.factor program (certified program r) (sampleSize j) : ℝ) + 2) _
  · exact_mod_cast bin_factor program j hp (certified program r)
  · exact HybridExecution.Execution.mapped_overhead _ _ _
      (BinHybridBackendResources.run_overhead program (certified program r) (sampleSize j) B num den)

theorem selectedPrime_overhead (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (z : Choice j) (p : ℕ) (hpEq : p = primeAt j z.1) :
    (selectedPrime program j S Δ z p hpEq).Overhead (factor program j) := by
  have hp := primeList_spec j p (hpEq ▸ primeAt_mem j z.1)
  letI : NeZero p := ⟨hp.1.ne_zero⟩
  have hF : (1 : ℝ) ≤ factor program j := by exact_mod_cast factor_pos program j
  dsimp only [selectedPrime]
  apply HybridExecution.Execution.prepend_overhead
  · have hc : 1 ≤ (CountingRankerCost.selectedPrime program j z p hpEq).2 := by
      dsimp only [CountingRankerCost.selectedPrime]
      split_ifs <;> dsimp only <;> omega
    have ht := DenseTicketCoins.count_bound program S Δ
    have hw : width program j ≤ width program j ^ 3 := by
      simpa using Nat.pow_le_pow_right (width_pos program j) (show 1 ≤ 3 by decide)
    have hf : DenseTicketCoins.count program S Δ + 1 ≤ factor program j := by
      have ht' : DenseTicketCoins.count program S Δ + 1 ≤ 2*width program j := by
        unfold width
        omega
      unfold factor
      nlinarith only [ht', hw, Nat.zero_le (width program j ^ 3)]
    have hm := Nat.mul_le_mul_right (CountingRankerCost.selectedPrime program j z p hpEq).2 hf
    have hb : (CountingRankerCost.selectedPrime program j z p hpEq).2 +
        DenseTicketCoins.count program S Δ ≤ factor program j *
          (CountingRankerCost.selectedPrime program j z p hpEq).2 := by
      nlinarith only [hm, Nat.mul_le_mul_left (DenseTicketCoins.count program S Δ) hc]
    simp only [HybridBinExecution.classicalUse_work, traceCount, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Event.count, add_zero]
    exact_mod_cast hb
  · split_ifs with ht
    · apply HybridExecution.Execution.retain_overhead
      exact residueBody_overhead program j hp.2 _ _ _ _
    · exact zeroRun_overhead _ _ _ _ _ _ _ _ (by positivity)

theorem selected_overhead (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) (z : Choice j) :
    (selected program j S Δ primes hprimes z).Overhead (factor program j) :=
  selectedPrime_overhead program j S Δ z _ _

theorem primeAttempt_overhead (program : CountingBitAdditive.Program) (j S Δ : ℕ)
    (primes : Vector ℕ (2 ^ j)) (hprimes : primes = primeTable j) :
    (primeAttempt program j S Δ primes hprimes).Overhead (factor program j) := by
  apply HybridExecution.Execution.prepend_overhead
  · exact classical_overhead _ _ (by exact_mod_cast factor_pos program j)
  · apply HybridExecution.Execution.mixed_overhead
    intro z
    exact selected_overhead program j S Δ primes hprimes z

theorem prime_overhead (program : CountingBitAdditive.Program) (j S Δ : ℕ) :
    (prime program j S Δ).Overhead (factor program j) := by
  apply HybridExecution.Execution.prepend_overhead
  · exact classical_overhead _ _ (by exact_mod_cast factor_pos program j)
  · apply HybridExecution.Execution.retain_overhead
    apply HybridExecution.Execution.repeated_overhead
    exact primeAttempt_overhead program j S Δ _ _

def inputWidth (program : CountingBitAdditive.Program) : ℕ := DenseWholeCost.inputWidth program + program.length

theorem generated_width (program : CountingBitAdditive.Program) (S : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    width program (primeExponent program S) ≤ 2 * inputWidth program := by
  have hj := DenseAlgorithmParameters.prime_exponent_le S (keyBits program)
    (CountingResource.programBits program) (by omega)
    (hSN.le.trans (CountingResource.program_population_le program))
  unfold width primeExponent inputWidth DenseWholeCost.inputWidth DenseAlgorithmParameters.width
  omega

theorem generated_overhead (program : CountingBitAdditive.Program) (S Δ : ℕ) (hS : 1 ≤ S)
    (hSN : S < Fintype.card (InputBox program)) :
    (prime program (primeExponent program S) S Δ).Overhead
      (8589934592 * (inputWidth program : ℝ) ^ 3) := by
  apply HybridExecution.Execution.overhead_mono _ _ _ ?_ (prime_overhead program _ _ _)
  have h := Nat.pow_le_pow_left (generated_width program S hS hSN) 3
  have hbound : factor program (primeExponent program S) ≤ 8589934592 * inputWidth program ^ 3 := by
    unfold factor
    nlinarith
  exact_mod_cast hbound

end PESS.DenseHybridPrimeResources
