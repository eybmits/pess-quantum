import PESSProof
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
        if mod.toString.startsWith "PESSProof." then
          for dep in ← collectAxioms name do
            unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
              throwError "Unapproved axiom {dep} in {name}"
          count := count+1
  if count == 0 then throwError "The audit found no declarations."
  logInfo m!"Core theorems audited: {count}"

#print axioms PESSProof.Integer.solve_complete
#print axioms PESSProof.AffineSearch.promised_input_order
#print axioms PESSProof.Dyadic.mask_cover
#print axioms PESSProof.Dictionary.deterministic_dictionary_coverage
#print axioms PESSProof.SprintBudget.all_budgets
