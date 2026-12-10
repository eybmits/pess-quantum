import LeanChecker

open Lean

private def replayAlias (info : TheoremVal) (i : Nat) : ConstantInfo :=
  let name := Name.num `PESSClosureReplayDuplicate i
  .thmInfo { info with name := name, all := [name] }

unsafe def replayClosure (modules : Array Name) : IO Unit := do
  let names : NameSet := modules.foldl (fun seen module => seen.insert module) {}
  let mut externals : Array Import := #[]
  let mut importsSeen : Std.HashSet Import := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut regions : Array CompactedRegion := #[]
  let mut duplicates := 0
  for module in modules do
    let mFile ← findOLean module
    let mut partsPaths := #[mFile]
    let server := OLeanLevel.server.adjustFileName mFile
    if ← server.pathExists then
      partsPaths := partsPaths.push server
      let internal := OLeanLevel.private.adjustFileName mFile
      if ← internal.pathExists then
        partsPaths := partsPaths.push internal
    let parts ← readModuleDataParts partsPaths
    let some (publicData, _) := parts[0]? | throw <| IO.userError "empty module data"
    let some (fullData, _) := parts.back? | throw <| IO.userError "empty module data"
    for region in parts do
      regions := regions.push region.2
    for entry in publicData.imports do
      if !names.contains entry.module && !importsSeen.contains entry then
        externals := externals.push entry
        importsSeen := importsSeen.insert entry
    for nm in fullData.constNames, info in fullData.constants do
      if let some prev := constants[nm]? then
        if let (.thmInfo a, .thmInfo b) := (info, prev) then
          if a.name == b.name && a.type == b.type && a.levelParams == b.levelParams && a.all == b.all then
            let alias := replayAlias a duplicates
            constants := constants.insert alias.name alias
            duplicates := duplicates + 1
          else
            throw <| IO.userError s!"incompatible duplicate theorem in {module}: {nm}"
        else
          throw <| IO.userError s!"duplicate declaration in {module}: {nm}"
      else
        constants := constants.insert nm info
  IO.println s!"Loaded {constants.size} declarations from {modules.size} project modules; {duplicates} compatible duplicate theorems"
  (← IO.getStdout).flush
  let (_, state) ← importModulesCore externals |>.run
  let env ← finalizeImport state externals {} 0 false false (isModule := true)
  for (name, info) in constants.toList do
    if let some previous := env.find? name then
      if let (.thmInfo a, .thmInfo b) := (info, previous) then
        if a.name == b.name && a.type == b.type && a.levelParams == b.levelParams && a.all == b.all then
          let alias := replayAlias a duplicates
          constants := (constants.erase name).insert alias.name alias
          duplicates := duplicates + 1
        else
          throw <| IO.userError s!"incompatible external theorem: {name}"
      else
        throw <| IO.userError s!"duplicate external declaration: {name}"
  let checked ← env.toKernelEnv.replay constants
  IO.println s!"Kernel replay passed on {constants.size} project declarations from {modules.size} modules."
  for module in modules do IO.println s!"replaying {module}"
  -- Keep the compacted regions live through the replay.
  unless (checked.find? `Quot.sound).isSome && regions.size ≥ modules.size do
    throw <| IO.userError "incomplete replay environment"

#eval show IO Unit from do
  let some file ← IO.getEnv "PESS_REPLAY_CLOSURE" | throw <| IO.userError "missing closure list"
  let s ← IO.FS.readFile file
  let names := ((s.splitOn "\n").filter (· != "")).toArray.map String.toName
  replayClosure names
