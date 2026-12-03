import LeanChecker

/-! Replay the declarations in named project modules using the stock
LeanChecker kernel routine. Calling it once for each supplied module keeps
the number of simultaneously loaded mathlib environments bounded. -/
unsafe def replayPESSModules : IO Unit := do
  let some selected ← IO.getEnv "PESS_REPLAY_MODULES"
    | throw <| IO.userError "Set PESS_REPLAY_MODULES to space-separated module names"
  let names := (selected.splitOn " ").filter (· != "")
  if names.isEmpty then throw <| IO.userError "No modules selected"
  for name in names do
    replayFromImports name.toName
    IO.println s!"replaying {name}"
    (← IO.getStdout).flush

#eval replayPESSModules
