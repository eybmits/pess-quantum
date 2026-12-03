import IntegerWorstCase
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let targets := #[`PESS.IntegerWorstCase.end_to_end, `PESS.IntegerWorstCase.including_arena_init,
    `PESS.IntegerWordArena.allocate_writes, `PESS.IntegerWordArena.width_bound,
    `PESS.IntegerWordArena.segments_disjoint, `PESS.IntegerWordArena.layout_read_write,
    `PESS.IntegerWorstCase.fair_returns_collision, `PESS.IntegerWorstCase.dyadic_envelope,
    `PESS.IntegerFairMain.certified, `PESS.IntegerFairOriginal.correct,
    `PESS.IntegerDenseFairExecution.resources, `PESS.IntegerMeasuredFairExecution.low_work,
    `PESS.IntegerMeasuredFairExecution.low_qubits, `PESS.IntegerMeasuredFairExecution.low_no_reads,
    `PESS.IntegerOrdinaryOverhead.bounded, `PESS.IntegerPrimeRanks.read, `PESS.IntegerPrimeRanks.within_sieve,
    `PESS.IntegerTicketArray.indexed_eq, `PESS.IntegerDrawCount.counted_spec,
    `PESS.IntegerPhaseMemory.total_cells_bound, `PESS.IntegerPhaseMemory.total_address_bits, `PESS.IntegerPhaseMemory.measured_data,
    `PESS.IntegerDenseIndexed.history_eq, `PESS.IntegerDenseIndexed.from_pool_eq, `PESS.IntegerDenseFairExecution.controllers_covered,
    `PESS.IntegerRankTickets.word_law, `PESS.IntegerRankTickets.controls, `PESS.IntegerMeasuredFairExecution.ticket_controls,
    `PESS.IntegerScalarWidths.sample_numerator, `PESS.IntegerScalarWidths.threshold_denominator,
    `PESS.IntegerPhaseMemory.original_cells_bound, `PESS.IntegerPhaseMemory.pointer_width,
    `PESS.IntegerPhaseMemory.terminal_sort_cells, `PESS.IntegerPhaseMemory.dense_layout_bound,
    `PESS.IntegerPhaseMemory.dp_both, `PESS.IntegerPhaseMemory.retainedTable_bound,
    `PESS.IntegerPhaseMemory.address_bits, `PESS.IntegerPhaseMemory.sieve_work_space,
    `PESS.IntegerWorstCase.quantum_and_addresses, `PESS.IntegerTapeBudget.bounded,
    `PESS.IntegerHeadlineStructure.large_from_original,
    `PESS.IntegerHeadlineStructure.small_from_original, `PESS.IntegerHeadlineStructure.headline_budget,
    `PESS.IntegerHeadlineBudget.integer_headline_parameters, `PESS.IntegerHeadlineSampler.small_branch,
    `PESS.IntegerHeadlineSampler.schedule_resources, `PESS.IntegerHeadlineRecovery.findPair_exact,
    `PESS.IntegerHeadlineSampler.capped_branch,
    `PESS.IntegerHeadlineRecovery.measured_lifts, `PESS.IntegerHeadlineBatches.repeated_dense_sorted,
    `PESS.IntegerHeadlineBatches.finish_work, `PESS.IntegerHeadlineDense.draw_cap,
    `PESS.IntegerHeadlineDense.with_visible_parameters, `PESS.IntegerHeadlineOriginal.large_core,
    `PESS.IntegerHeadlineOriginal.large_core_trial,
    `PESS.IntegerHeadlineThreshold.within_excess, `PESS.IntegerHeadlineLifts.normalized_excess,
    `PESS.IntegerHeadlineLifts.original_pair, `PESS.IntegerHeadlineLifts.measured_scan_work,
    `PESS.IntegerHeadlinePadding.padded_run, `PESS.IntegerHeadlineBuckets.decode_eq,
    `PESS.IntegerHeadlineBuckets.compile_work, `PESS.IntegerHeadlineBuckets.lookup_work,
    `PESS.IntegerHeadlinePrimary.lookup_eq, `PESS.IntegerHeadlinePrimary.early_eq,
    `PESS.IntegerHeadlinePrimary.prepare_work, `PESS.IntegerHeadlinePrimary.firstPair_work,
    `PESS.IntegerHeadlinePrimary.keys_eq, `PESS.IntegerHeadlinePrimary.keys_work,
    `PESS.IntegerHeadlinePrimary.lookupBoth_eq, `PESS.IntegerHeadlinePrimary.lookupBoth_work,
    `PESS.IntegerHeadline.ordinary_recovery_cap, `PESS.IntegerHeadline.prime_setup]
  for n in targets do
    unless ((← getEnv).find? n).any (fun c => c matches .thmInfo _) do
      throwError "Missing theorem: {n}"
    let deps ← collectAxioms n
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {n}"
    logInfo m!"{n}: {deps}"
