import Analysis.Submission
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Reject missing results and dependencies outside the standard
Lean axioms. The verifier also replays the entire local closure. -/
open Lean Elab Command in
run_cmd do
  let targets := #[
    `PESS.Submission.theorem_1_1,
    `PESS.Submission.theorem_1_2,
    `PESS.Submission.theorem_1_3a,
    `PESS.Submission.theorem_1_3b,
    `PESS.FiniteAbelianExcess.cancellation,
    `PESS.FiniteAbelianExcess.transform_bound,
    `PESS.FiniteAbelianExcess.inverse_sum,
    `PESS.FiniteAbelianExcess.parseval,
    `PESS.FiniteAbelianExcess.collision_probability,
    `PESS.FiniteAbelianSubmission.excess_sampler,
    `PESS.Submission.corollary_2_3,
    `PESS.QRACMPhysicalBudget.measure_program,
    `PESS.QRACMPhysicalBudget.program_resources,
    `PESS.FiniteAbelianCollision.clean_phase,
    `PESS.FiniteAbelianCollision.gate_iterations,
    `PESS.ConcreteAllocatorTrackedWorkspace.recorded_workspace_addresses]
  for target in targets do
    unless ((← getEnv).find? target).any (fun c => c matches .thmInfo _) do
      throwError "Missing submission theorem {target}"
    let deps ← collectAxioms target
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"
    logInfo m!"{target}: {deps}"
