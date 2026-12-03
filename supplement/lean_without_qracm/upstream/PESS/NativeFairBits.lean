module

public import PESS.NativeHadamard
public import PESS.DenseAlgorithmFibers
public import PESS.DenseSamplerCoins
public import PESS.SearchTrace
import all Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Concrete fair-bit sources for every dense random choice

Each source below is the Born law of the actual emitted native Hadamard
word.  The classical hybrid machine may equivalently invoke one fair-bit
instruction per bit.  All domains are powers of two; padding failures and
the capped rejection sampler are retained by exact law equalities.
-/

namespace PESS.NativeFairBits

open DenseBin DenseAlgorithmLaw DenseAlgorithmTape QuantumAmplification
open PrimeHashList DenseAlgorithmSampleExecution

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

noncomputable def law (w : ℕ) : Law (Fin (2^w)) where
  weight x := Complex.normSq (NativePhaseGate.binaryApply (NativeHadamard.circuit w)
    (QuantumPreparation.ket 0) x)
  weight_nonneg _ := Complex.normSq_nonneg _
  weight_sum := by
    simp only [NativeHadamard.executes]
    exact (SearchTrace.fairBitsLaw w).weight_sum

theorem law_eq (w : ℕ) : law w = SearchTrace.fairBitsLaw w := by
  have he : (law w).weight = (SearchTrace.fairBitsLaw w).weight := by
    funext x
    simp only [law, SearchTrace.fairBitsLaw, NativeHadamard.executes]
  cases h : law w
  cases h' : SearchTrace.fairBitsLaw w
  simp only [h, h'] at he
  cases he
  rfl

theorem uniform (w : ℕ) : law w = PrimeHash.uniformLaw (Fin (2^w)) :=
  (law_eq w).trans (SearchTrace.fairBitsLaw_uniform w)

theorem native_events (w : ℕ) : (NativeHadamard.circuit w).eventCost.card = w :=
  NativeHadamard.circuit_events w

noncomputable def independent {X Y : Type} [Fintype X] [Fintype Y]
    (p : Law X) (q : Law Y) : Law (X × Y) where
  weight z := p.weight z.1*q.weight z.2
  weight_nonneg z := mul_nonneg (p.weight_nonneg z.1) (q.weight_nonneg z.2)
  weight_sum := by
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, p.weight_sum, q.weight_sum, one_mul]

theorem independent_uniform {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (p : Law X) : independent p (PrimeHash.uniformLaw Y) = HashMoments.withUniformLabel p := by
  have he : (independent p (PrimeHash.uniformLaw Y)).weight = (HashMoments.withUniformLabel (T := Y) p).weight := by
    funext z
    change p.weight z.1 * (1 / (Fintype.card Y : ℝ)) = p.weight z.1 / (Fintype.card Y : ℝ)
    exact mul_one_div _ _
  cases h : independent p (PrimeHash.uniformLaw Y)
  cases h' : HashMoments.withUniformLabel (T := Y) p
  simp only [h, h'] at he
  cases he
  rfl

/-- Born law of two independently measured native Hadamard registers. -/
noncomputable def primeChoice (j : ℕ) : Law (Fin (2^j) × Fin (2^rangeExponent j)) :=
  independent (law j) (law (rangeExponent j))

theorem primeChoice_eq (j : ℕ) : primeChoice j = DenseAlgorithmFibers.primeLaw j := by
  rw [primeChoice, uniform, uniform, independent_uniform]
  rfl

noncomputable def rankTape (w cap k : ℕ) : Law (Tape (Tape (Rank w) cap) k) :=
  tapeLaw (tapeLaw (law w) cap) k

theorem rankTape_eq (w cap k : ℕ) : rankTape w cap k =
    tapeLaw (tapeLaw (PrimeHash.uniformLaw (Rank w)) cap) k := by rw [rankTape, uniform]

noncomputable def sampledRanks (w b cap k : ℕ) : Law (Option (Finset (Rank w))) :=
  mapLaw (rankTape w cap k) (fun tape => setOutput (runWithCost b cap tape).1)

theorem sampledRanks_eq (w b cap k : ℕ) : sampledRanks w b cap k = runLaw w b cap k := by
  rw [sampledRanks, rankTape_eq]
  rfl

theorem sampledRanks_distinct (w b cap k : ℕ) (hk : k ≤ (domain w b).card) :
    sampledRanks w b cap k = DenseAlgorithmDistinct.distinctLaw (domain w b) cap k hk := by
  rw [sampledRanks_eq]
  exact runLaw_eq_distinct w b cap k hk

noncomputable def ticket (B num den : ℕ) : Law (Fin (SearchBudget.rationalCap B num den)) :=
  law (Nat.log2 (4*(Nat.sqrt (B*den/num)+1)))

theorem ticket_eq (B num den : ℕ) [NeZero (SearchBudget.rationalCap B num den)] :
    ticket B num den = PrimeHash.uniformLaw (Fin (SearchBudget.rationalCap B num den)) :=
  uniform _

theorem ticket_events (B num den : ℕ) :
    (NativeHadamard.circuit (Nat.log2 (4*(Nat.sqrt (B*den/num)+1)))).eventCost.card =
      (SearchBudget.rationalCap B num den).log2 := by
  rw [native_events, SearchBudget.rationalCap, Nat.log2_two_pow]

theorem cappedSearch {X : Type} [Fintype X] [Nonempty X]
    (p : X → Bool) (B num den : ℕ) :
    bindLaw (ticket B num den) (fun j => SearchTrace.searchLawAt p j.val) =
      searchLaw p (SearchBudget.rationalCap B num den) := by
  letI : NeZero (SearchBudget.rationalCap B num den) :=
    ⟨(SearchBudget.rationalCap_pos B num den).ne'⟩
  rw [ticket_eq]
  exact SearchTrace.searchLawAt_average p _

end PESS.NativeFairBits
