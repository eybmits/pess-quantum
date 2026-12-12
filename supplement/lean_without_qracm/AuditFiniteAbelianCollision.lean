import Analysis.FiniteAbelianCollisionPredicate
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let targets := #[`PESS.FiniteAbelianCollision.equal_word_value,
    `PESS.FiniteAbelianCollision.cut_bounds,
    `PESS.FiniteAbelianCollision.scan_result,
    `PESS.FiniteAbelianCollision.scan_cut,
    `PESS.FiniteAbelianCollision.extend_value,
    `PESS.FiniteAbelianCollision.digit_output,
    `PESS.FiniteAbelianCollision.decode_rank,
    `PESS.FiniteAbelianCollision.marker_eq,
    `PESS.FiniteAbelianCollision.read_weight,
    `PESS.FiniteAbelianCollision.measured_pair,
    `PESS.FiniteAbelianCollision.test_correct,
    `PESS.FiniteAbelianCollision.physical_mark,
    `PESS.FiniteAbelianCollision.gate_iterations,
    `PESS.FiniteAbelianCollision.clean_kick,
    `PESS.FiniteAbelianCollision.clean_phase,
    `PESS.FiniteAbelianCollision.control_bounds,
    `PESS.FiniteAbelianCollision.widths,
    `PESS.FiniteAbelianCollision.flag_bounds,
    `PESS.FiniteAbelianCollision.search_bounds,
    `PESS.FiniteAbelianCollision.onePass_success,
    `PESS.FiniteAbelianCollision.repeated_success,
    `PESS.FiniteAbelianCollision.solve_success,
    `PESS.FiniteAbelianCollision.original_correct,
    `PESS.FiniteAbelianCollision.pair_measurement,
    `PESS.FiniteAbelianCollision.one_bounds,
    `PESS.FiniteAbelianCollision.loop_output,
    `PESS.FiniteAbelianCollision.loop_all,
    `PESS.FiniteAbelianCollision.setup_work,
    `PESS.FiniteAbelianCollision.execute_output,
    `PESS.FiniteAbelianCollision.execute_limit,
    `PESS.FiniteAbelianCollision.collision_endpoint,
    `PESS.FiniteAbelianCollision.equal_word_safe,
    `PESS.FiniteAbelianCollision.literal_scan_value,
    `PESS.FiniteAbelianCollision.literal_scan_safe,
    `PESS.FiniteAbelianCollision.literal_scan_steps,
    `PESS.FiniteAbelianCollision.coordinate_value,
    `PESS.FiniteAbelianCollision.coordinate_safe,
    `PESS.FiniteAbelianCollision.coordinate_steps,
    `PESS.FiniteAbelianCollision.predicate_value,
    `PESS.FiniteAbelianCollision.predicate_safe,
    `PESS.FiniteAbelianCollision.predicate_steps,
    `PESS.FiniteAbelianCollision.native_predicate_bit,
    `PESS.FiniteAbelianCollision.predicate_gate_bound]
  for target in targets do
    unless ((← getEnv).find? target).any (fun c => c matches .thmInfo _) do
      throwError "Missing finite abelian collision component {target}"
    let deps ← collectAxioms target
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"
    logInfo m!"{target}: {deps}"
