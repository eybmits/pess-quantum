import Analysis.QRACMTotalAttempt
import Analysis.QRACMSmallModular
import Analysis.QRACMModularPrefix

/-! Part (a) of Theorem 1.3 in exact finite quantum semantics. The procedure
chooses the prefix, splits it, tests both halves, measures from prepared
factors, and validates two distinct masks. Correctness is on the signed
input indices. The theorem below is a probability and soundness theorem. -/
namespace PESS.QRACMModularExecution
open scoped BigOperators
open DenseBin DenseAlgorithmLaw QuantumUniformSolver ProbabilisticControl AlgorithmComposition
open ModularBranchLaw ModularOriginalMasks PaperModular

noncomputable section
open Classical
set_option maxRecDepth 3500

variable (l r : List ℕ) (q : ℕ) [NeZero q]

def scales := guessSchedule (2^(l.length+r.length))

def sweep : Law (Option (Witness (l++r))) :=
  schedule ((scales l r).map (QRACMTotalAttempt.attempt l r q))

def solveHalves : Law (Option (Witness (l++r))) := retryLaw (sweep l r q) 880

theorem solveHalves_success (ell : 4 ≤ l.length+r.length) (bal : l.length ≤ r.length)
    (hq : q < 2^(l.length+r.length)) : (2:ℝ)/3 ≤ success (solveHalves l r q) := by
  let f := QRACMPrepared.modularKey (q:=q) l r
  let F := ExcessProfile.excess (ExcessFourier.multiplicity f)
  have hc : Fintype.card (QRACMRecovery.Input l r) = 2^(l.length+r.length) := by
    rw [Fintype.card_prod,WindowCappedTables.count_words,WindowCappedTables.count_words,pow_add]
  have pos : 0 < F := IdealSampler.excess_pos_of_pigeonhole f (hc ▸ hq)
  have bound : F ≤ 2^(l.length+r.length) := hc ▸ excess_le_population f
  obtain ⟨B,hmem,hB,lo,hi⟩ := guessSchedule_has_correct_scale _ _ pos bound
  have good := QRACMTotalAttempt.success_bound l r q ell bal hq.le B hB lo hi
  have freq : (29403:ℝ)/12800000 ≤ success (sweep l r q) :=
    good.trans (schedule_success_member _ _ (List.mem_map_of_mem hmem))
  apply retry_two_thirds
  rw [success,attempt_sum_some] at freq
  norm_num
  linarith

theorem solveHalves_sound (xy : Witness (l++r))
    (bad : ¬PaddedDense.originalSolution (l++r) q (ModularBranchLaw.raw xy)) :
    (solveHalves l r q).weight (some xy) = 0 := by
  apply retry_preserves_support _ (fun ab => PaddedDense.originalSolution (l++r) q (ModularBranchLaw.raw ab)) _ _ _ bad
  apply schedule_support
  intro p h
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp h
  exact QRACMTotalAttempt.sound l r q B

private def project (a : List ℤ) (hp : q<2^a.length) {xs : List ℕ}
    (xy : Witness xs) : ModularOriginalRun.OriginalPair a.length :=
  let hm := (prefix_bounds (NeZero.pos q) hp).1
  (QRACMModularPrefix.unpack hm xy.1.val xy.2.val).1

/-- At most three prefix entries need only the bounded-memory window
solver on this bounded modulus. Every larger prefix uses the QRACM branch. -/
def run (a : List ℤ) (hp : q<2^a.length) : Law (Option (ModularOriginalRun.OriginalPair a.length)) :=
  let halves := (QRACMModularPrefix.prepare q a.get).1
  if prefixLength q < 4 then (QRACMSmallModular.run q a.get hp).output
  else AlgorithmComposition.push (solveHalves halves.1 halves.2 q) (project q a hp)

theorem signed_list (a : List ℤ) (hp : q<2^a.length) :
    (2:ℝ)/3 ≤ success (run q a hp) ∧
      ∀ xy, ¬(xy.1 ≠ xy.2 ∧ (∑ i∈xy.1,(a.get i:ZMod q)) = ∑ i∈xy.2,(a.get i:ZMod q)) →
        (run q a hp).weight (some xy) = 0 := by
  let ws := words q a.get
  let h := ws.length/2
  have hl : h ≤ ws.length := Nat.div_le_self ..
  have sizes : (ws.take h).length + (ws.drop h).length = ws.length := by simp [Nat.min_eq_left hl]; omega
  have rest : (ws.take h).length ≤ (ws.drop h).length := by simp [h]; omega
  have p := reduced_prefix a.get (NeZero.pos q) hp
  unfold run
  dsimp only
  rw [(QRACMModularPrefix.prepare_spec q a.get).1]
  have L : prefixLength q=ws.length := (words_length q a.get).symm
  rw [L]
  split
  · exact QRACMSmallModular.correct q a.get hp
  · rename_i hbig
    change ¬ ws.length < 4 at hbig
    refine ⟨?_,?_⟩
    · rw [AlgorithmComposition.push_success]
      apply solveHalves_success
      · rw [sizes]; omega
      · exact rest
      · rw [sizes]; exact p.2.1
    · apply AlgorithmComposition.push_support _ _ (fun xy => PaddedDense.originalSolution
        (ws.take h ++ ws.drop h) q (ModularBranchLaw.raw xy)) _ (solveHalves_sound _ _ q)
      intro xy valid
      let ab := ModularBranchLaw.raw xy
      have lift : PaddedDense.originalSolution ws q ab :=
        (congrArg (fun s => PaddedDense.originalSolution s q ab) (List.take_append_drop h ws)).mp valid
      unfold project
      rw [(QRACMModularPrefix.unpack_spec _ _ _).1]
      exact signed_solution a.get hp ab lift

end
end PESS.QRACMModularExecution
