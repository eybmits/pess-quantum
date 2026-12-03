import Historical.PivotAccessSampler

/-! Sixty-four fresh native-sampler and ordinary-dictionary attempts suffice
at a correct deficit guess. The stopping test is a verified output pair. -/
namespace PESS.PivotAccess

open scoped BigOperators
open DenseBin DenseAlgorithmRejection PaperBirthday PaperSimpleSampler PESSProof.Dictionary

private theorem repeat64 {H : Type*} [Fintype H] (p : Law H) (good : H → Prop)
    (h : (997:ℝ)/(32*1001) ≤ p.mass good) :
    (2:ℝ)/3 ≤ ∑ z, (cappedReject p good 64).weight (some z) := by
  have h0 := p.mass_nonneg (fun z => ¬good z)
  rw [mass_complement] at h0
  have hpower := pow_le_pow_left₀ h0
    (show 1-p.mass good ≤ 1-(997:ℝ)/(32*1001) by linarith) 64
  have hr : (1-(997:ℝ)/(32*1001))^64 ≤ 1/3 := by norm_num
  rw [ProbabilisticControl.attempt_sum_some,capped_failure]
  linarith [hpower.trans hr]

/-- The sum is over the successful stopping histories of at most 64 trials.
Each supported history contains an actual pair returned by `afterSample`. -/
theorem small_deficit_amplified (ws os : List ℕ) (q : ℕ) [NeZero q] (d w B : ℕ)
    (hq : q < 2^(ws++os).length) (hB : 0 < B)
    (hFB : binaryExcess (residueWeights (q:=q) (ws++os)) ≤ B)
    (hBF : B ≤ 2*binaryExcess (residueWeights (q:=q) (ws++os)))
    (ok : balancedTest ws d=none) (hd : d≤ws.length)
    (P : Finset ℕ) [Nonempty P] (pr : ∀ p ∈ P, p.Prime)
    (short : ∀ p ∈ P, p ≤ 2*ws.length.choose d) (hR : 0<ws.length.choose d)
    (mult : 1000*(P.card+ws.length.choose d*ws.sum.size) ≤ w*P.card) :
    let E := NativeSmallExecution.sample (fun _ : Fin (ws++os).length => 2)
      (residueWeights (q:=q) (ws++os)) B hB
    let trial := mixedTrial (fun _ : Option (ZMod q) => FirstDraw P (4000*w)) E.output
      (fun _ => firstPrimeLaw P pr (4000*w))
    let good := fun h : Σ _o : Option (ZMod q), FirstDraw P (4000*w) =>
      ∃ xy, afterSample ws os d w P pr h.2 h.1 = some xy ∧ validPair ws os (residue q) xy
    let R := cappedReject trial good 64
    ((2:ℝ)/3 ≤ ∑ h, R.weight (some h)) ∧ (∀ h, R.weight (some h) ≠ 0 →
      ∃ xy, afterSample ws os d w P pr h.2 h.1 = some xy ∧ validPair ws os (residue q) xy) := by
  dsimp only
  refine ⟨repeat64 _ _ (small_deficit_pair ws os q d w B hq hB hFB hBF ok hd P pr short hR mult),?_⟩
  intro h hnonzero
  by_contra hbad
  exact hnonzero (capped_support _ _ 64 h hbad)

end PESS.PivotAccess
