import Analysis.ConcreteAllocatorReachedTrieStaging
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let targets := #[`PESS.ConcreteAllocatorTrie.bank_temporary_eq,
    `PESS.ConcreteAllocatorTrie.bank_temporary_le,
    `PESS.ConcreteAllocatorTrackedWorkspace.reached_dense_bank_staging,
    `PESS.ConcreteAllocatorTrackedWorkspace.reached_measured_bank_staging]
  for target in targets do
    let deps ← collectAxioms target
    for ax in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {target}"
    logInfo m!"{target}: {deps}"
