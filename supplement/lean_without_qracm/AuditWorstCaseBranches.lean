import WorstCaseBranches
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let targets := #[`PESS.IntegerQRACMSelectedPrefix.certified, `PESS.IntegerQRACMSmallModulus.from_input,
    `PESS.WindowCappedTables.linear_repetitions, `PESS.WindowCappedHalfTest.noninjective,
    `PESS.WindowCappedHalfTest.sound, `PESS.WindowCappedHalfTest.time_bound, `PESS.WindowCappedHalfTest.memory_bound,
    `PESS.WindowCappedRelation.valid_output, `PESS.WindowCappedRelation.runtime,
    `PESS.IntegerLimitedStructure.capped_valid, `PESS.IntegerLimitedStructure.small, `PESS.IntegerLimitedStructure.large,
    `PESS.IntegerLimitedBudget.resources, `PESS.IntegerLimitedBudget.key,
    `PESS.IntegerLimitedTrial.capped_success, `PESS.IntegerLimitedDensity.density,
    `PESS.IntegerLimitedFairBatch.ideal_table, `PESS.IntegerLimitedFairBatch.fair_table,
    `PESS.IntegerLimitedLowStream.recover_spec, `PESS.IntegerLimitedLowStorage.buffers_bound,
    `PESS.IntegerLimitedLowStorage.time_bound]
  for target in targets do
    unless ((← getEnv).find? target).any (fun c => c matches .thmInfo _) do
      throwError "Missing component theorem {target}"
    let deps ← collectAxioms target
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"
    logInfo m!"{target}: {deps}"
