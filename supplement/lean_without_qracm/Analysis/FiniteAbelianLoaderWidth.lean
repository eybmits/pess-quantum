import Analysis.FiniteAbelianLoaderProgram

/-! Every comparison and division of the one-rank program is safe at the
derived signed word width, including out-of-range dyadic padding. -/
namespace PESS.FiniteAbelianLoaderWidth
open RawProgram RawNumeric RawNumericProgram CoefficientProgramSafe CoefficientSafeTrace
open NumericSafeTrace RawWordLowering FiniteAbelianDigitProgram FiniteAbelianCompiledCoefficient
open FiniteAbelianArithmetic FiniteAbelianLoaderProgram FiniteAbelianCoefficients
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {k m n : ℕ} (q : Fin k → ℕ) [∀ i,NeZero (q i)] (d : Fin m → ℕ) (a : ∀ i,Fin (d i) → Group q)

def coefficientBits (p : ℕ) :=
  ((branch q d a p false).width q)+literalBits (dc q d)+1
def scaledBits (p B : ℕ) :=
  scalarBits (Scalar.constant (mkRat 1 (4*B)))+coefficientBits q d a p

noncomputable def width (p B R : ℕ) := rangeBits q R + insideWidth (List.ofFn q).prod R + R.log2+3+
  2*scaledBits q d a p B+7

theorem raw_bound (p j : ℕ) : PairBound (coefficientBits q d a p) (rawValue q d a p j) := by
  unfold rawValue
  split
  · have h := (FiniteAbelianArithmetic.Expr.literal (k:=k) (dc q d)).bounded (digit q j) q
    apply pairBound_mono h
    simp only [Expr.width,coefficientBits]; omega
  · apply pairBound_mono ((branch q d a p false).bounded (digit q j) q)
    unfold coefficientBits; omega

private theorem scale_bound (B : ℕ) :
    ScalarBound (scalarBits (Scalar.constant (mkRat 1 (4*B)))) (Scalar.constant (mkRat 1 (4*B))) := by
  let c := Scalar.constant (mkRat 1 (4*B))
  have top (v : ℕ) (h : v.size≤scalarBits c) : v≤2^scalarBits c :=
    (Nat.lt_size_self v).le.trans (Nat.pow_le_pow_right (by decide) h)
  change ScalarBound (scalarBits c) c
  exact ⟨top _ (by unfold scalarBits; omega), top _ (by unfold scalarBits; omega)⟩

theorem entry_bound (p B j : ℕ) : PairBound (scaledBits q d a p B) (entryValue q d a p B j) := by
  unfold entryValue
  split
  · unfold RawNumericCoefficient.clip
    split
    · exact pairBound_scale (scale_bound B) (raw_bound q d a p j)
    · exact pairBound_zero _
  · exact pairBound_zero _

attribute [local irreducible] RingOnly SafeTrace

private theorem insert_safe (z : Pair) (index : Fin n) (x : PairRegs n) (v : Fin n → ℤ)
    (j R w : ℕ) (hj : v index=j) (hjR : j<R) (hw : R.log2+3≤w) :
    SafeTrace w (insertDC z index x).code v := by
  let c := pairConstant n z
  simp only [insertDC,Build.append,safe_append]
  exact ⟨ringOnly_safe _ (pairConstant_ringOnly ..) _, zeroTest_safe R _ _ j ((c.code.eval_prefix ..).trans hj) hjR hw,
    ringOnly_safe _ (selectPair_ringOnly ..) _⟩

theorem coefficient_safe (p R w : ℕ) (index : Fin n) (v : Fin n → ℤ) (j : ℕ) (hj : v index=j) (hjR : j<R)
    (hw : rangeBits q R + coefficientBits q d a p + R.log2+3 ≤ w) :
    SafeTrace w (FiniteAbelianLoaderProgram.coefficient q d a p index).code v := by
  let ds := collect q (List.finRange k) index (fun _ => index)
  let c := (branch q d a p false).compile ds.result
  have hd := collect_safe q (List.finRange k) index (fun _ => index) v j R hj hjR (show rangeBits q R≤w by omega)
  have he (i : Fin k) : ds.code.eval v (ds.result i) = digit q j i := by
    simpa [ds] using collect_correct q (List.finRange k) index (fun _ => index) v j hj i
  have hi := (branch q d a p false).safe ds.result (ds.code.eval v) (digit q j) q he
    (fun i => Nat.mod_lt _ (NeZero.pos _)) w (by unfold coefficientBits at hw; omega)
  have idx : c.code.eval (ds.code.eval v) (Fin.castLE (ds.code.append c.code).le index)=j := by
    rw [←Program.eval_append]; exact ((ds.code.append c.code).eval_prefix ..).trans hj
  simp only [FiniteAbelianLoaderProgram.coefficient,Build.append,safe_append]
  exact ⟨hd,hi,insert_safe _ _ _ _ j R w idx hjR (by omega)⟩

theorem entry_safe (p B R w : ℕ) (index : Fin n) (v : Fin n → ℤ) (j : ℕ)
    (hj : v index=j) (hjR : j<R) (hw : width q d a p B R≤w) :
    SafeTrace w (entry q d a p B index).code v := by
  let c := FiniteAbelianLoaderProgram.coefficient q d a p index
  let scaled := pairScaleConstant (Scalar.constant (mkRat 1 (4*B))) c.result
  let clipped := RawCoefficientProgram.clip scaled.result
  let before := c.code.append (scaled.code.append clipped.code)
  have hc := coefficient_correct q d a p index v j hj
  have hs := pairScaleConstant_correct (Scalar.constant (mkRat 1 (4*B))) c.result (c.code.eval v) _ hc
  have hb := pairBound_scale (scale_bound B) (raw_bound q d a p j)
  have hidx : before.eval v (Fin.castLE before.le index)=j := (before.eval_prefix ..).trans hj
  have ins := inside_safe (List.ofFn q).prod R (Fin.castLE before.le index) (before.eval v) j hidx hjR
    (show insideWidth (List.ofFn q).prod R≤w by unfold width at hw; omega)
  dsimp only [before] at ins
  simp only [Program.eval_append] at ins
  simp only [entry,Build.append,safe_append]
  refine ⟨coefficient_safe q d a p R w index v j hj hjR (by unfold width scaledBits at hw; omega),
    ringOnly_safe _ (pairScaleConstant_ringOnly ..) _,clip_safe (scaledBits q d a p B) _ _ _ hs hb
      (by unfold width at hw; omega), ins,ringOnly_safe _ (pairConstant_ringOnly ..) _,ringOnly_safe _ (selectPair_ringOnly ..) _⟩

end PESS.FiniteAbelianLoaderWidth
