module

import PESS
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for mod in env.allImportedModuleNames do
    if mod.toString.startsWith "PESS." || mod.toString.startsWith "QuantumAlg." then
      logInfo m!"AXIOM_AUDIT_MODULE\t{mod}"
  for (name, _info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let mod := env.allImportedModuleNames[idx.toNat]!
      if mod.toString.startsWith "PESS." || mod.toString.startsWith "QuantumAlg." then
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do
            throwError "Unapproved axiom {dep} in {name}"
        let depText := String.intercalate "," (deps.toList.map Name.toString)
        logInfo m!"AXIOM_AUDIT\t{mod}\t{name}\t{depText}"
        count := count + 1
  logInfo m!"AXIOM_AUDIT_COMPLETE\t{count}"
