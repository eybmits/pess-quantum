module

public import PESS.NativeLoaderExecution
public import PESS.LoaderWidthBound

@[expose] public section

/-!
# Polynomial resources of the literal native Fourier loader

These bounds count gates and allocated physical bits of the emitted circuit.
Every signed range contract was proved for the integer source; there is no
caller-supplied arithmetic compiler, range invariant, or coefficient oracle.
The common size parameter includes the binary sizes of all public constants.
-/

open scoped BigOperators

namespace PESS.NativeLoaderResources

open NativeLoaderExecution RawLoaderSafeTrace

set_option maxHeartbeats 2000000

/-- The source arithmetic-step parameter is bounded by the common input-size
parameter used in the finite-word width bound. -/
theorem source_parameter_le {m q : ℕ} (p B R : ℕ) (d : Fin m → ℕ) :
    RawCoefficientCost.parameter p d ≤ LoaderWidthBound.parameter (q := q) p B R d + 1 := by
  unfold RawCoefficientCost.parameter RawCoefficientCost.roundsTotal LoaderWidthBound.parameter
  omega

private theorem size_facts {m q : ℕ} (p B R : ℕ) (d : Fin m → ℕ) :
    let K := LoaderWidthBound.parameter (q := q) p B R d + 1
    1 ≤ K ∧ m ≤ K ∧ QuantumAngleEncoding.width p ≤ 6 * K := by
  dsimp [LoaderWidthBound.parameter, QuantumAngleEncoding.width]
  omega

/-- The product governing native multiplication and long division is a
polynomial in public input size. The numerical coefficient is deliberately
loose, so its proof is independent of small implementation changes. -/
theorem arithmetic_term_polynomial {m q : ℕ} [NeZero q] (p B R : ℕ)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    (loaderWidth p B R d a + 1) ^ 2 * (m + 1) * (RawCoefficientCost.parameter p d) ^ 2 ≤
      1800120002 * (LoaderWidthBound.parameter (q := q) p B R d + 1) ^ 15 := by
  let K := LoaderWidthBound.parameter (q := q) p B R d + 1
  have hf := size_facts (q := q) p B R d
  change 1 ≤ K ∧ m ≤ K ∧ QuantumAngleEncoding.width p ≤ 6 * K at hf
  have hw := LoaderWidthBound.loaderWidth_polynomial p B R d a
  change loaderWidth p B R d a ≤ 30000 * K ^ 6 at hw
  have h16 : 1 ≤ K ^ 6 := one_le_pow₀ hf.1
  have hw1 : loaderWidth p B R d a + 1 ≤ 30001 * K ^ 6 := by omega
  have hws : (loaderWidth p B R d a + 1) ^ 2 ≤ (30001 * K ^ 6) ^ 2 :=
    Nat.pow_le_pow_left hw1 2
  have hm : m + 1 ≤ 2 * K := by omega
  have hp := source_parameter_le (q := q) p B R d
  change RawCoefficientCost.parameter p d ≤ K at hp
  have hp2 := Nat.pow_le_pow_left hp 2
  change _ ≤ 1800120002 * K ^ 15
  calc
    _ ≤ (30001 * K ^ 6) ^ 2 * (2 * K) * K ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul hws hm) hp2
    _ = 1800120002 * K ^ 15 := by ring

/-- Polynomial gate-event bound for the actual emitted native
compute/copy/uncompute circuit. -/
theorem event_polynomial {m q : ℕ} [NeZero q] (p B R : ℕ) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    (circuit p B R beta d a).eventCost.card ≤
      10 ^ 18 * (LoaderWidthBound.parameter (q := q) p B R d + 1) ^ 15 := by
  let K := LoaderWidthBound.parameter (q := q) p B R d + 1
  have hf := size_facts (q := q) p B R d
  change 1 ≤ K ∧ m ≤ K ∧ QuantumAngleEncoding.width p ≤ 6 * K at hf
  have h615 : K ^ 6 ≤ K ^ 15 := Nat.pow_le_pow_right hf.1 (by decide)
  have h115 : K ≤ K ^ 15 := by simpa using Nat.pow_le_pow_right hf.1 (by decide : 1 ≤ 15)
  have h15 : 1 ≤ K ^ 15 := one_le_pow₀ hf.1
  have hw : loaderWidth p B R d a ≤ 30000 * K ^ 15 :=
    (LoaderWidthBound.loaderWidth_polynomial p B R d a).trans (Nat.mul_le_mul_left 30000 h615)
  have hout : QuantumAngleEncoding.width p ≤ 6 * K ^ 15 := hf.2.2.trans (Nat.mul_le_mul_left 6 h115)
  have ht := arithmetic_term_polynomial p B R d a
  change _ ≤ 1800120002 * K ^ 15 at ht
  have he := circuit_event_bound p B R beta d a
  change _ ≤ 10 ^ 18 * K ^ 15
  nlinarith only [he, ht, hw, hout, h15]

/-- Polynomial bound for the actual input, workspace and output bits allocated
by the emitted native circuit. -/
theorem physicalBits_polynomial {m q : ℕ} [NeZero q] (p B R : ℕ) (beta : Bool)
    (d : Fin m → ℕ) (a : Fin m → ZMod q) :
    physicalBits p B R beta d a ≤
      10 ^ 18 * (LoaderWidthBound.parameter (q := q) p B R d + 1) ^ 15 := by
  let K := LoaderWidthBound.parameter (q := q) p B R d + 1
  have hf := size_facts (q := q) p B R d
  change 1 ≤ K ∧ m ≤ K ∧ QuantumAngleEncoding.width p ≤ 6 * K at hf
  have h615 : K ^ 6 ≤ K ^ 15 := Nat.pow_le_pow_right hf.1 (by decide)
  have h115 : K ≤ K ^ 15 := by simpa using Nat.pow_le_pow_right hf.1 (by decide : 1 ≤ 15)
  have h15 : 1 ≤ K ^ 15 := one_le_pow₀ hf.1
  have hw : loaderWidth p B R d a ≤ 30000 * K ^ 15 :=
    (LoaderWidthBound.loaderWidth_polynomial p B R d a).trans (Nat.mul_le_mul_left 30000 h615)
  have hout : QuantumAngleEncoding.width p ≤ 6 * K ^ 15 := hf.2.2.trans (Nat.mul_le_mul_left 6 h115)
  have ht := arithmetic_term_polynomial p B R d a
  change _ ≤ 1800120002 * K ^ 15 at ht
  have he := physicalBits_bound p B R beta d a
  change _ ≤ 10 ^ 18 * K ^ 15
  nlinarith only [he, ht, hw, hout, h15]

end PESS.NativeLoaderResources
