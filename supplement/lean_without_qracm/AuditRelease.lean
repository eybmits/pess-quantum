import PaperResults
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
        if mod.toString.startsWith "Historical." || mod.toString.startsWith "Analysis." || mod.toString.startsWith "PESSProof." then
          for dep in ← collectAxioms name do
            unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
              throwError "Unapproved axiom {dep} in {name}"
          count := count+1
  if count == 0 then throwError "The audit found no declarations."
  logInfo m!"Release theorems audited: {count}"

#print axioms PESS.PaperModular.prepared_original_modular
#print axioms PESS.PaperPrimeLabels.prime_energy
#print axioms PESS.PaperPadding.deficit_preserved
#print axioms PESS.PaperIntegerReduction.subsets_agree
#print axioms PESS.PaperNoReadOriginal.original_modular_no_reads
#print axioms PESS.PaperMain.integer_without_qracm
#print axioms PESS.PaperPivotLabels.energy_bound
#print axioms PESSProof.RandomRanks.rank_one_from_rows
#print axioms PESSProof.RandomRanks.rank_two_count
#print axioms PESS.PaperMain.integer_tradeoff
