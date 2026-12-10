import Analysis.RationalPessRates
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let targets := #[`PESSRates.rational_pess_entropy_bounds, `PESSRates.rational_pess_radius_eligible,
    `PESSRates.rational_pess_rates, `PESSRates.rational_pess_block_rounding,
    `PESSRates.rational_pess_rounded_rates]
  for target in targets do
    unless ((← getEnv).find? target).any (fun c => c matches .thmInfo _) do
      throwError "Missing rational parameter theorem {target}"
    let deps ← collectAxioms target
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"
    logInfo m!"{target}: {deps}"
