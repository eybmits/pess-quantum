import Analysis.FiniteAbelianImplementation
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let targets := #[`PESS.FiniteAbelianExcess.cancellation,
    `PESS.FiniteAbelianExcess.transform_bound, `PESS.FiniteAbelianExcess.inverse_sum,
    `PESS.FiniteAbelianExcess.parseval, `PESS.FiniteAbelianExcess.collision_probability,
    `PESS.FiniteAbelianSampler.correct_guess, `PESS.FiniteAbelianSampler.flagged_correct_guess,
    `PESS.FiniteAbelianCoefficients.character_bijective, `PESS.FiniteAbelianCoefficients.coefficient_error,
    `PESS.FiniteAbelianNumericSource.amplified_error, `PESS.FiniteAbelianMeasurement.label_translation,
    `PESS.FiniteAbelianMeasurement.decoded_lower, `PESS.FiniteAbelianMeasuredSampler.weight_normalized,
    `PESS.FiniteAbelianMeasuredSampler.correct_guess,
    `PESS.FiniteAbelianUniform.initialization_zero, `PESS.FiniteAbelianUniform.state_at,
    `PESS.FiniteAbelianRankedSource.amplified, `PESS.FiniteAbelianNativeMeasurement.registers_correct,
    `PESS.FiniteAbelianNativeMeasurement.events_bound, `PESS.FiniteAbelianImplementation.correct_guess,
    `PESS.FiniteAbelianImplementation.round_and_measurement_bounds,
    `PESS.FiniteAbelianNativeAngles.builder_correct, `PESS.FiniteAbelianNativeAngles.builder_safe,
    `PESS.FiniteAbelianNativeAngles.circuit_refines, `PESS.FiniteAbelianLoaderCost.native_bounds,
    `PESS.FiniteAbelianLoaderState.loader_zero, `PESS.FiniteAbelianLoaderState.loader_inverse,
    `PESS.FiniteAbelianUniformGates.load_correct, `PESS.FiniteAbelianUniformExecution.run_apply,
    `PESS.FiniteAbelianUniformExecution.run_inverse, `PESS.FiniteAbelianUniformExecution.costs,
    `PESS.FiniteAbelianSourceGates.state_correct, `PESS.FiniteAbelianRadixTransfer.moved_clean,
    `PESS.FiniteAbelianReadout.evaluate_correct, `PESS.FiniteAbelianReadout.costs,
    `PESS.FiniteAbelianCircuitSampler.ticket_uniform, `PESS.FiniteAbelianCircuitSampler.success, `PESS.FiniteAbelianSubmission.resources,
    `PESS.FiniteAbelianSubmission.polynomial_resources, `PESS.FiniteAbelianSubmission.excess_sampler]
  for target in targets do
    unless ((← getEnv).find? target).any (fun c => c matches .thmInfo _) do
      throwError "Missing excess-profile theorem {target}"
    let deps ← collectAxioms target
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"
    logInfo m!"{target}: {deps}"
