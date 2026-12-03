import FullProof
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if let .thmInfo _ := info then
      if let some idx := env.getModuleIdxFor? name then
        let mod := env.allImportedModuleNames[idx.toNat]!
        if mod.toString.startsWith "Historical." || mod.toString.startsWith "Analysis." then
          for dep in ← collectAxioms name do
            unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
              throwError "Unapproved axiom {dep} in {name}"
          count := count+1
  if count == 0 then throwError "The audit found no declarations."
  logInfo m!"Historical bridge and analysis theorems audited: {count}"

#print axioms PESS.PaperTradeoff.all_budgets
#print axioms PESS.PaperModular.original_modular_native
#print axioms PESS.PaperNativeRead.read_circuit
#print axioms PESSRates.short_circuit_rates
#print axioms PESSRates.short_run_point
#print axioms PESSRates.integer_refinement_table
#print axioms PESSMoments.random_hit_bound
