module

public import PESS.DenseAlgorithmSampleExecution

@[expose] public section

/-! Exact fair-bit consumption of the lazy capped distinct-rank sampler.
Only reached draws are generated.  Unused suffixes of the finite proof tape
need neither time nor storage in the streaming implementation. -/

namespace PESS.DenseSamplerCoins

open DenseAlgorithmTape DenseAlgorithmTrie DenseAlgorithmSampleExecution

def rejectCoins {w : ℕ} (b : ℕ) (s : State w) :
    {cap : ℕ} → Tape (Rank w) cap → ℕ
  | 0, _ => 0
  | _+1, (r, rest) =>
      if decide (r.val < b) && !(lookupWithCost s.tree (rankBits w r)).1 then w
      else w + rejectCoins b s rest

theorem rejectCoins_le {w : ℕ} (b : ℕ) (s : State w) {cap : ℕ}
    (tape : Tape (Rank w) cap) : rejectCoins b s tape ≤ (rejectWithCost b s tape).2 := by
  induction cap with
  | zero => simp [rejectCoins, rejectWithCost]
  | succ cap ih =>
      rcases tape with ⟨r, rest⟩
      have hw := lookup_work s.tree (rankBits w r)
      rw [rankBits_length] at hw
      have ht := ih rest
      simp only [rejectCoins, rejectWithCost]
      split_ifs <;> dsimp only <;> omega

def runCoins {w : ℕ} (b cap : ℕ) :
    {k : ℕ} → Tape (Tape (Rank w) cap) k → ℕ
  | 0, _ => 0
  | _+1, (block, rest) =>
      let prev := runWithCost b cap rest
      match prev.1 with
      | none => runCoins b cap rest
      | some s => runCoins b cap rest + rejectCoins b s block

theorem runCoins_le {w : ℕ} (b cap : ℕ) {k : ℕ}
    (tape : Tape (Tape (Rank w) cap) k) :
    runCoins b cap tape ≤ (runWithCost b cap tape).2 := by
  induction k with
  | zero => simp [runCoins, runWithCost]
  | succ k ih =>
      rcases tape with ⟨block, rest⟩
      have hp := ih rest
      simp only [runCoins, runWithCost]
      cases he : (runWithCost b cap rest).1 with
      | none => dsimp only; omega
      | some s =>
          have hr := rejectCoins_le b s block
          cases h : (rejectWithCost b s block).1 <;> simp only [h] <;> omega

end PESS.DenseSamplerCoins
