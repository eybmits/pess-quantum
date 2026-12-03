import ModularWorstCase
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let headline := `PESS.ModularWorstCase.end_to_end
  unless ((← getEnv).find? headline).any (fun c => c matches .thmInfo _) do
    throwError "Missing endpoint theorem {headline}"
  let targets := #[headline, `PESS.ModularLowWork.phase, `PESS.ModularDenseWork.phase,
    `PESS.ModularDenseWork.high_wins, `PESS.ModularDenseWork.extra_covers,
    `PESS.ModularPrefixWork.prepare_spec, `PESS.ModularPrefixWork.charged_decoding,
    `PESS.ModularPrefixWork.decode_value, `PESS.ModularPrefixWork.decode_cost,
    `PESS.ModularWorkBudget.scaled_work]
  for target in targets do
    unless (← getEnv).contains target do
      throwError "Missing modular declaration {target}"
    let deps ← collectAxioms target
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"
    logInfo m!"{target}: {deps}"
