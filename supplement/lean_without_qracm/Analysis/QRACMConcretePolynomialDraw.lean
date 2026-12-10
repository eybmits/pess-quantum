import Analysis.QRACMConcreteDraw
import Analysis.QRACMConcreteLiveCount

/-! The concrete measured QRACM draw with polynomial probability loss.
The canonical-address bound removes the factor `2^d` from the average
number of live addresses, while the full address space still includes it. -/
namespace PESS.QRACMConcretePolynomialDraw

open DenseAlgorithmLaw SearchExecution QRACMConcreteTable QRACMConcreteDraw
open PESSProof.Dictionary

noncomputable section

variable (ws os : List ℕ)

/-- Explicit polynomial in the input length and the bit width of the total weight. -/
def overhead : ℕ :=
  let n := inputWidth ws os
  let bits := bitWidth ws os
  let width := ConcreteDense.width n bits
  1024*(hashOverhead ws os+2)+32000*width^2*ConcreteDense.bucketCap n bits+8000*width^2

variable (d : ℕ) (hd : d≤ws.length) (ok : balancedTest ws d=none)

private theorem hash_budget : 1024*(hashOverhead ws os+2)≤overhead ws os := by
  dsimp [overhead]
  omega

private theorem address_budget :
    ((concrete ws os d hd ok).addressSize:ℝ) ≤
      (overhead ws os:ℝ)*(2:ℝ)^d*Population ws os/BlockSize ws := by
  have addr := ConcreteDense.address_bound ws os d (inputWidth ws os) (bitWidth ws os) d
    hd ok (Nat.le_add_right ..) (Nat.size_le_size (Nat.le_add_right ..)) le_rfl
  have loss : ConcreteDense.addressLoss (inputWidth ws os) (bitWidth ws os) d ≤
      overhead ws os * 2^d := by
    unfold ConcreteDense.addressLoss
    apply Nat.mul_le_mul_right
    dsimp [overhead]
    omega
  apply (le_div_iff₀ (by unfold BlockSize; positivity)).2
  exact_mod_cast addr.trans (Nat.mul_le_mul_right _ loss)

/-- The polynomial live-address expectation for the actual decoded table. -/
theorem live_budget :
    (HashMoments.withUniformLabel (T:=Fin (4*BlockSize ws)) (tables (concrete ws os d hd ok))).expect
      (fun z => (markedCount (fun a => (readResidue (concrete ws os d hd ok) rfl z a).isSome):ℝ))
      ≤ (overhead ws os:ℝ)*Population ws os/BlockSize ws := by
  let c := concrete ws os d hd ok
  have w : c.w ≤ ConcreteDense.width (inputWidth ws os) (bitWidth ws os) := by
    apply (ConcretePrimes.cap_in_input_bits (h:=ws.length) (d:=d) ws.sum.size).trans
    unfold ConcreteDense.width
    gcongr
    · exact Nat.le_add_right ..
    · exact Nat.size_le_size (Nat.le_add_right ..)
  have bound : 8000*c.w^2 ≤ overhead ws os := by
    apply (Nat.mul_le_mul_left 8000 (Nat.pow_le_pow_left w 2)).trans
    dsimp [overhead]
    omega
  exact (QRACMConcreteLiveCount.live_mean c rfl).trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)) (by positivity))

/-- The measured draw succeeds on actual table seeds with a polynomial
overhead, given fixed collision pairs of the required size. -/
theorem success_bound {D : ℕ} (left right : Fin D → Input ws os)
    (leftInj : Function.Injective left) (rightInj : Function.Injective right)
    (valid : ∀ i, left i≠right i ∧ key ws os (left i)=key ws os (right i))
    (T Δ : ℕ) (hΔ : 0<Δ) (hDK : BlockSize ws≤D) (ΔD : Δ≤2*D)
    (hT : T*BlockSize ws≤Population ws os)
    (hscale : 4096*(overhead ws os)^2*Population ws os≤T*Δ) :
    (5:ℝ)/(72*overhead ws os) ≤ success (run ws os d hd ok T (overhead ws os) Δ) :=
  run_success ws os d hd ok left right leftInj rightInj valid T (overhead ws os) Δ hΔ hDK ΔD
    (hash_budget ws os) hT hscale (address_budget ws os d hd ok) (live_budget ws os d hd ok)

end
end PESS.QRACMConcretePolynomialDraw
