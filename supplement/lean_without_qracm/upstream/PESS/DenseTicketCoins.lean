module

public import PESS.BinHybridBackendResources
public import PESS.DenseAlgorithmMixture

@[expose] public section

/-! A uniform encoded-input bound for the bin iteration ticket, including
wrong guesses and zero numerators. -/

namespace PESS.DenseTicketCoins

open CountingBitAdditive DenseAlgorithmMixture

def count (program : Program) (S Δ : ℕ) : ℕ :=
  (SearchBudget.rationalCap (searchBound (Fintype.card (InputBox program)) S)
    (numerator S Δ) (Fintype.card (InputBox program))).log2

theorem count_bound (program : Program) (S Δ : ℕ) :
    count program S Δ ≤ 2*CountingResource.programBits program+10 := by
  let M := Fintype.card (InputBox program)
  let B := searchBound M S
  let n := numerator S Δ
  have hM : 1 ≤ M := Fintype.card_pos_iff.mpr inferInstance
  have hB : B ≤ 128*M := by
    have hd := Nat.div_le_self M S
    dsimp [B, searchBound]
    omega
  have hd := Nat.div_le_self (B*M) n
  have hr := Nat.sqrt_le_self (B*M/n)
  have hround := (SearchBudget.rationalCap_rounding B n M).1
  have hBM := Nat.mul_le_mul_right M hB
  have hcap : SearchBudget.rationalCap B n M ≤ 1024*M^2 := by nlinarith
  have hpop := CountingResource.program_population_le program
  change M ≤ 2^CountingResource.programBits program at hpop
  have hp := Nat.pow_le_pow_left hpop 2
  have heq : 1024*(2^CountingResource.programBits program)^2 =
      2^(2*CountingResource.programBits program+10) := by
    rw [pow_add, Nat.mul_comm 2, pow_mul]
    norm_num
    ring
  have hcap' : SearchBudget.rationalCap B n M ≤
      2^(2*CountingResource.programBits program+10) := by
    rw [← heq]
    nlinarith only [hcap, hp]
  have hlog := BinHybridBackendResources.log2_mono hcap'
  simpa only [Nat.log2_two_pow, B, n, M, count] using hlog

end PESS.DenseTicketCoins
