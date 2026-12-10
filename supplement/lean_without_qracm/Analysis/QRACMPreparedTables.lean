import Analysis.QRACMPreparedDecoders
import Historical.WindowCappedTables

set_option maxRecDepth 3000

/-!
# Mixing the prepared sampler with the actual half-table draws

Independent prime-and-label choices specify the compressed decoder for each
half. The output law includes all such choices, including bad seeds.
-/

namespace PESS.QRACMPrepared

open scoped BigOperators
open QuantumAmplification DenseBin DenseAlgorithmLaw DenseAlgorithmTape
open PaperWindowHalves ModularBranchLaw PivotAccess WindowCappedHalves WindowCappedTables

noncomputable section

variable {b q : ℕ} [NeZero q]
variable (left right : List ℕ) (dl dr : ℕ)

private abbrev TableTape :=
  Tape (Seeds left right dl dr) (left.length + right.length + 1)

private def perTape (nl : Word left → BitVec b) (nr : Word right → BitVec b)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q))
    (B : ℝ) (t : TableTape left right dl dr) : Law (Option (ZMod q)) :=
  runSampler (WindowCappedPivot.key left q) (WindowCappedPivot.key right q) nl nr
    (readAt (lread left right dl dr q) t) (readAt (rread left right dl dr q) t)
    (left.length + right.length) B il ir

/-- Build both families of capped compressed tables, then run the
prepared-factor sampler from their coherent decoders. -/
def tableSampler (nl : Word left → BitVec b) (nr : Word right → BitVec b)
    (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q)) (B : ℝ) :
    Law (Option (ZMod q)) :=
  bindLaw (tapeLaw (pairLaw left right dl dr hl hr) (left.length + right.length + 1))
    (perTape left right dl dr nl nr il ir B)

theorem bind_residue_event {Ω : Type} [Fintype Ω] (p : Law Ω)
    (sampler : Ω → Law (Option (ZMod q))) (mark : ZMod q → Bool) :
    (∑ r, if mark r then (bindLaw p sampler).weight (some r) else 0) =
      p.expect (fun t => ∑ r, if mark r then (sampler t).weight (some r) else 0) := by
  simp only [bindLaw, Law.expect, Finset.mul_sum]
  have h (r : ZMod q) :
      (if mark r then (∑ t, p.weight t * (sampler t).weight (some r)) else 0) =
      ∑ t, if mark r then p.weight t * (sampler t).weight (some r) else 0 := by
    cases mark r <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro r _
  cases mark r <;> simp

/-- For injective halves, the complete table-seeded prepared sampler has
success probability at least `99/1000` at a correct surplus guess. -/
theorem tableSampler_success (nl : Word left → BitVec b) (nr : Word right → BitVec b)
    (hl : dl ≤ left.length) (hr : dr ≤ right.length)
    (il : Function.Injective (WindowCappedPivot.key left q))
    (ir : Function.Injective (WindowCappedPivot.key right q))
    (hell : 4 ≤ left.length + right.length)
    (hUV : left.length ≤ right.length)
    (hQ : q ≤ 2 ^ (left.length + right.length)) (B : ℝ) (hB : 0 < B)
    (hF : (ExcessProfile.excess (ExcessFourier.multiplicity (combined
      (WindowCappedPivot.key left q) (WindowCappedPivot.key right q))) : ℝ) ≤ B)
    (hGuess : B ≤ 2 * (ExcessProfile.excess (ExcessFourier.multiplicity (combined
      (WindowCappedPivot.key left q) (WindowCappedPivot.key right q))) : ℝ)) :
    (99 : ℝ) / 1000 ≤
      ∑ r : ZMod q, if collision (WindowCappedPivot.key left q) (WindowCappedPivot.key right q) r then
        (tableSampler left right dl dr nl nr hl hr il ir B).weight (some r) else 0 := by
  classical
  let ell := left.length + right.length
  let a := WindowCappedPivot.key left q
  let c := WindowCappedPivot.key right q
  let p := tapeLaw (pairLaw left right dl dr hl hr) (ell+1)
  let rl := lread left right dl dr q
  let rr := rread left right dl dr q
  let trial (t : TableTape left right dl dr) :=
    ∑ r, if collision a c r then (perTape left right dl dr nl nr il ir B t).weight (some r) else 0
  let good (t : TableTape left right dl dr) :=
    error a c nl nr rl rr t ell ≤ (1/64 : ℝ) ^ ell
  have hgood : (99 : ℝ) / 100 ≤ p.mass good :=
    linear_repetitions left right dl dr q nl nr hl hr il ir
  have hsize : Fintype.card (Word right) ≤ 2 ^ ell := by
    rw [count_words]
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [ell]; omega)
  have hUV' : Fintype.card (Word left) ≤ Fintype.card (Word right) := by
    rw [count_words, count_words]
    exact Nat.pow_le_pow_right (by decide) hUV
  have hQ' : q ≤ Fintype.card (Word left) * Fintype.card (Word right) := by
    rw [count_words, count_words, ← pow_add]
    exact hQ
  have hpoint (t : TableTape left right dl dr) :
      (1 : ℝ) / 10 * (if good t then 1 else 0) ≤ trial t := by
    by_cases ht : good t
    · simp only [ht, ite_true, mul_one]
      exact runSampler_success_from_error a c nl nr (readAt rl t) (readAt rr t)
        ell B il ir ht hell hsize hQ' hUV' hB hF hGuess
    · simp only [ht, ite_false, mul_zero]
      exact Finset.sum_nonneg fun r _ => by
        cases collision a c r <;> simp [(perTape left right dl dr nl nr il ir B t).weight_nonneg]
  have H := p.expect_mono hpoint
  rw [p.expect_mul_const] at H
  change (1 : ℝ) / 10 * p.mass good ≤ p.expect trial at H
  unfold tableSampler
  rw [bind_residue_event]
  change (99 : ℝ) / 1000 ≤ p.expect trial
  linarith

end
end PESS.QRACMPrepared
