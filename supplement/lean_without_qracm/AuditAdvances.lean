import FullResults
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if let .thmInfo _ := info then
      if let some index := env.getModuleIdxFor? name then
        let owner := env.allImportedModuleNames[index.toNat]!.toString
        if ["Historical.", "Analysis.", "PESSProof."].any (fun pre => owner.startsWith pre) then
          for ax in ← collectAxioms name do
            unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
              throwError "Unapproved axiom {ax} in {name}"
          count := count + 1
  if count == 0 then throwError "No declarations found"
  logInfo m!"Audited project theorems: {count}"

#print axioms PESS.PaperMain.integer_tradeoff
#print axioms PESS.PaperNoReadOriginal.original_modular_no_reads
#print axioms PESS.PaperWindowOriginal.all_budgets
#print axioms PESS.PaperWindowOriginal.cube_root
#print axioms PESS.IntegerKey.from_sorted_input
#print axioms PESS.IntegerStructure.sorted_structure
#print axioms PESS.PaperWindowHalves.measured_amplitude
#print axioms PESS.PaperWindowValidated.half_QFT
#print axioms PESS.DictionaryAddress.recoverable_address
#print axioms PESS.CorrectionAccess.compiled_resources
#print axioms PESS.PaperBirthday.integer_dense_birthday
#print axioms PESS.PaperBirthday.two_stage_law
#print axioms PESSAnalysis.RandomModularLaw.admissible_pair_probability
#print axioms PESSAnalysis.RandomInversion.balanced_two
#print axioms PESSAnalysis.RandomInversion.gaussian_product
#print axioms PESS.NestedSearch.coherent_query
#print axioms PESS.NestedSearch.hybrid
#print axioms PESS.CorrectionCircuit.numerals
#print axioms PESS.CorrectionCircuit.query_cost
#print axioms PESS.PaperWindowCompare.numerical_spectrum
#print axioms PESS.PivotAccess.accepted_exact
#print axioms PESSAnalysis.RandomPlane.scaled_probability_central_box
#print axioms PESSAnalysis.RandomPlane.gaussian_covariance_constant
#print axioms PESS.IntegerKernelRun.small_distance
#print axioms PESS.CompressedSearch.measured_small
#print axioms PESS.CompressedSearch.large
#print axioms PESS.PaperWindowFactorsSource.loaded_profile
#print axioms PESSAnalysis.RandomCentralGaussian.finite_local_limit_two
#print axioms PESS.PivotAccess.small_deficit_amplified
#print axioms PESS.PivotAccess.compiled_and_enumerated
#print axioms PESSAnalysis.RandomOriginal.original_cutoff
#print axioms PESSAnalysis.RandomCentralRates.uniform_two
#print axioms PESS.ResidueBuckets.retained
#print axioms PESSAnalysis.RandomLine.uniform_one
#print axioms PESS.ResidueQuery.from_exact
#print axioms PESS.ConcretePrimes.sampled
#print axioms PESS.ResidueFamily.Parameters.coverage
#print axioms PESS.SmallSchedule.bounded
#print axioms PESS.ConcreteDense.concrete_dense_samples
#print axioms PESS.PaperWindowSelectorAngles.native_angle
#print axioms PESSAnalysis.RandomPairCount.admissible_window
#print axioms PESSAnalysis.RandomFilteredProbability.uniform_accepted_fiber
#print axioms PESS.SmallOriginal.small_deficit
#print axioms PESS.ConcreteDense.bounded_dense
#print axioms PESS.PaddedDense.modular_excess_le
#print axioms PESS.PaddedDense.bounded_modular_dense
#print axioms PESS.PaddedShort.scan_sound
#print axioms PESS.ModularBranchResult.all_deficits
#print axioms PESS.ModularOriginalRun.signed_list
#print axioms PESS.ModularOriginalRun.integer_list
