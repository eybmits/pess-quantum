import Release
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let deps ← collectAxioms ``PESS.PaperSimpleSampler.correct_guess
  for dep in deps do
    unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
      throwError "Unapproved axiom {dep} in correct_guess"
#print axioms PESS.PaperSimpleSampler.correct_guess
