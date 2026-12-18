import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/- Read the entire project import closure starting at the paper. Replay every safe
   project declaration over only Lean and the pinned external library imports.
   The two paper roots are then audited separately for transitive axioms. -/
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

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := #[`ReciprocalSums]
  let mut seen : NameSet := {}
  let mut ext : NameSet := {}
  let mut cs : Std.HashMap Name ConstantInfo := {}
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
  unless seen.size == 5515 do throw (IO.userError "unexpected project size")
  let imps := ext.toList.toArray.map fun n => ({module := n} : Import)
  let (_, st) ← importModulesCore imps |>.run
  let env ← finalizeImport st imps {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    if seen.contains m then throw (IO.userError s!"project module in replay base: {m}")
  let roots := #[`ReciprocalSums.theorem_1_2, `ReciprocalSums.theorem_1_3]
  for n in roots do
    unless cs.contains n && !env.contains n do throw (IO.userError s!"missing fresh theorem {n}")
  IO.println "starting kernel replay"
  (← IO.getStdout).flush
  let verified ← env.toKernelEnv.replay cs
  for n in roots do auditRoot verified n
  IO.println "project kernel replay OK"
  (← IO.getStdout).flush
  env.freeRegions
