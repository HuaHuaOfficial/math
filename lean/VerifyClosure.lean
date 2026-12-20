import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/- Read the entire project import closure starting at the paper. Replay every safe
   project declaration over only Lean and the pinned external library imports.
   The paper roots are then audited separately for transitive axioms. -/
open Lean

private def externalModule (n : Name) : Bool :=
  n.getRoot ∈ [`Init, `Lean, `Std, `Mathlib]

private def auditRoot (verified : Kernel.Environment) (root : Name) : IO Unit := do
  let mut todo := #[root]
  let mut visited : NameSet := {}
  let mut atoms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := verified.find? n | throw (IO.userError s!"unresolved {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"unsafe dependency {n}")
    if ci matches .axiomInfo _ then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"unexpected axiom {n}")
      atoms := atoms.insert n
    for d in ci.getUsedConstantsAsSet do
      unless visited.contains d do todo := todo.push d
  IO.println s!"checked {root}: {visited.size} dependencies including root, axioms {atoms.toList}"

unsafe def main (args : List String) : IO Unit := do
  if args.length < 2 then
    let inventory := args.headD "sources.tsv"
    let checker := "VerifyClosure.lean"
    let lean := ((← findSysroot) / "bin" / "lean").toString
    for stage in [:33] do
      let child ← IO.Process.spawn {cmd := lean, args := #["--trust=0", "--tstack=400000",
        "-j2", "--run", checker, inventory, toString stage]}
      let code ← child.wait
      unless code == 0 do throw (IO.userError s!"stage {stage+1} failed with exit {code}")
    IO.println "project kernel replay OK"
    return
  let some stageIdx := args[1]!.toNat? | throw (IO.userError "invalid stage")
  initSearchPath (← findSysroot)
  let mut todo := #[`ReciprocalSums]
  let mut seen : NameSet := {}
  let mut ext : NameSet := {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut table : Std.HashMap Name (Array ConstantInfo) := {}
  let mut imports : Std.HashMap Name (Array Name) := {}
  let mut split : NameSet := {}
  let mut skipped := 0
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let path ← findOLean n
    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let file := level.adjustFileName path
      if ← file.pathExists then files := files.push file
    let parts ← readModuleDataParts files
    let some (md, _) := parts.back? | throw (IO.userError s!"missing {n}")
    if files.size > 1 then split := split.insert n
    table := table.insert n md.constants
    imports := imports.insert n (md.imports.map (·.module) |>.filter fun m => !externalModule m)
    for i in md.imports do
      if externalModule i.module then ext := ext.insert i.module
      else todo := todo.push i.module
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        continue
      if ci matches .axiomInfo _ then throw (IO.userError s!"project axiom {ci.name}")
      if let some old := cs[ci.name]? then
        if old == ci then continue
        if old.isTheorem && ci.isTheorem && old.type == ci.type &&
            old.levelParams == ci.levelParams then continue
        throw (IO.userError s!"inconsistent declarations {ci.name}")
      cs := cs.insert ci.name ci
  IO.println s!"closure: {seen.size} project modules, {cs.size} safe declarations, {skipped} unsafe/partial helpers excluded"
  (← IO.getStdout).flush
  unless seen.size == 5545 do throw (IO.userError "unexpected project size")
  unless split.size == 1723 do throw (IO.userError "unexpected split module count")
  let roots := #[`ReciprocalSums.theorem_1_2,
    `ReciprocalSums.theorem_1_3,
    `ReciprocalSums.theorem_6_1,
    `ReciprocalSums.theorem_6_1_open,
    `ReciprocalSums.theorem_6_1_selected,
    `ReciprocalSums.theorem_10_1]
  let mut stages : Std.HashMap Name Nat := {}
  let mut groups : Array (Array Name) := #[]
  let mut last : Array Name := #[]
  let lines := (← IO.FS.readFile (args.headD "sources.tsv")).splitOn "\n"
  for line in lines.drop 1 do
    if line.isEmpty then continue
    let n := ((line.splitOn "\t").headD "").toName
    if !seen.contains n || stages.contains n then throw (IO.userError s!"unexpected module {n}")
    let mut stage := 0
    for dep in imports[n]! do
      let some k := stages[dep]? | throw (IO.userError s!"{n} before {dep}")
      if split.contains n && !split.contains dep then throw (IO.userError s!"legacy import in {n}")
      stage := max stage (k + 1)
    stages := stages.insert n stage
    if split.contains n then
      if stage == groups.size then groups := groups.push #[]
      groups := groups.modify stage (·.push n)
    else last := last.push n
  unless stages.size == seen.size do throw (IO.userError "inventory mismatch")
  groups := groups.push last
  unless groups.size == 33 && stageIdx < groups.size do throw (IO.userError s!"unexpected stage count {groups.size}")
  let mut done : NameSet := {}
  let mut checked : NameSet := {}
  for k in [:groups.size] do
    if k < stageIdx then
      for n in groups[k]! do
        done := done.insert n
        for ci in table[n]! do
          unless ci.isUnsafe || ci.isPartial do checked := checked.insert ci.name
      continue
    if k > stageIdx then break
    let modular := k + 1 < groups.size
    let level := if modular then OLeanLevel.exported else OLeanLevel.private
    let mut imps := ext.toList.toArray.map fun n => ({module := n} : Import)
    for m in done do imps := imps.push {module := m}
    let (_, st) ← importModulesCore imps level |>.run
    let env ← finalizeImport st imps {} 0 false false level (isModule := true)
    for m in env.header.moduleNames do
      if seen.contains m && !done.contains m then throw (IO.userError s!"unchecked import {m}")
    for n in roots do
      unless cs.contains n && !env.contains n do throw (IO.userError s!"missing fresh theorem {n}")
    let mut verified := env.toKernelEnv
    for n in groups[k]! do
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for ci in table[n]! do
        if ci.isUnsafe || ci.isPartial then continue
        if checked.contains ci.name then continue
        checked := checked.insert ci.name
        if let some old := verified.find? ci.name then
          -- A generated simp theorem can also be in an external import.
          -- Replay the project proof under a fresh name to avoid a collision.
          if let .thmInfo info := ci then
            if old.type == ci.type && old.levelParams == ci.levelParams then
              let fresh := `ReplayCopy ++ ci.name
              if (verified.find? fresh).isSome || cs.contains fresh then throw (IO.userError s!"duplicate {fresh}")
              batch := batch.insert fresh (.thmInfo {info with name := fresh, all := [fresh]})
              continue
          throw (IO.userError s!"conflicting prior declaration {ci.name}")
        batch := batch.insert ci.name ci
      IO.println s!"[{done.size+1}/{seen.size}] {n} declarations={batch.size}"
      (← IO.getStdout).flush
      verified ← verified.replay batch
      done := done.insert n
    if !modular then
      unless done.size == seen.size && checked.size == cs.size do
        throw (IO.userError s!"incomplete replay {done.size} modules, {checked.size}/{cs.size} declarations")
      IO.println s!"replayed {checked.size} declarations"
      for n in roots do auditRoot verified n
  IO.println s!"stage {stageIdx+1}/{groups.size} kernel replay OK"
  (← IO.getStdout).flush
