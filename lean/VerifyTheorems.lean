import Lean
import Lean.Replay
import Lean.Util.FoldConsts

/-! Replay the two paper entry modules over the explicitly named checked imports. -/
open Lean
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := [`ReciprocalSums.Quantitative.Theorems, `ReciprocalSums]
  let mut imps : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut roots : Array Name := #[]
  for m in mods do
    let path ← findOLean m

    let mut files := #[path]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let file := level.adjustFileName path
      if ← file.pathExists then files := files.push file
    let parts ← readModuleDataParts files
    let some (md, _) := parts.back? | throw (IO.userError "no module data")
    let some (pub, _) := parts[0]? | throw (IO.userError "no public data")
    for i in pub.imports do
      if !mods.contains i.module && !imps.any (·.module == i.module) then imps := imps.push i
    let mut thms := 0
    for ci in md.constants do
      if let some prev := cs[ci.name]? then
        if prev == ci then
          IO.println s!"duplicate-identical {ci.name}"
          continue
        else if prev.type == ci.type && prev.levelParams == ci.levelParams && prev.isTheorem && ci.isTheorem then
          throw (IO.userError s!"same type, different proof {ci.name}")
        else throw (IO.userError s!"duplicate {ci.name}")
      cs := cs.insert ci.name ci
      if ci matches .thmInfo _ then thms := thms + 1
      unless ci.isUnsafe || ci.isPartial do roots := roots.push ci.name
    IO.println s!"{m} constants={md.constants.size} theorems={thms}"
  IO.println s!"base imports {imps.map (·.module)}"
  for i in imps do
    unless [`Init, `ReciprocalSums.RationalLevelSets, `ReciprocalSums.Threshold,
        `ReciprocalSums.Quantitative.RealScales, `ReciprocalSums.Quantitative.LocalOpenSets,
        `ReciprocalSums.Quantitative.GeneralHypotheses, `ReciprocalSums.Quantitative.SimultaneousValues].contains i.module do
      throw (IO.userError s!"unexpected import {i.module}")
  let (_, st) ← importModulesCore imps |>.run
  let env ← finalizeImport st imps {} 0 false false (isModule := true)
  for n in roots do
    if let some old := env.toKernelEnv.find? n then
      let some item := cs[n]? | throw (IO.userError s!"missing {n}")
      if old != item then throw (IO.userError s!"different declaration in base {n}")
      IO.println s!"already verified, identical base declaration {n}"
      cs := cs.erase n
  IO.println "starting paper replay"
  (← IO.getStdout).flush
  let verified ← env.toKernelEnv.replay cs
  IO.println s!"kernel replay OK modules={mods.length} constants={cs.size} safe_total={roots.size}"
  let mut todo := roots
  let mut visited : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := verified.find? n | throw (IO.userError s!"unresolved {n}")
    if ci matches .axiomInfo _ then
      axioms := axioms.insert n
      if ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw (IO.userError s!"unexpected axiom {n}")
    for d in ci.getUsedConstantsAsSet do
      if !visited.contains d then todo := todo.push d
  IO.println s!"dependency scan OK reached={visited.size} axioms={axioms.toList}"
  for (root, required) in [
      (`ReciprocalSums.theorem_1_2, [`ReciprocalSums.theorem_1_3,
        `Reciprocal.original_four_family, `Reciprocal.threshold_lower]),
      (`ReciprocalSums.theorem_1_3, [`ReciprocalSums.RationalRepresentation.full_extension,
        `ReciprocalSums.unique_endpoints, `ReciprocalSums.product_density,
        `ReciprocalSums.product_range]),
      (`ReciprocalSums.theorem_6_1, [`ReciprocalSums.Quantitative.all_frames]),
      (`ReciprocalSums.theorem_6_1_open, [`ReciprocalSums.Quantitative.all_frames]),
      (`ReciprocalSums.theorem_6_1_selected, [`ReciprocalSums.Quantitative.all_frames]),
      (`ReciprocalSums.theorem_10_1, [`ReciprocalSums.Quantitative.all_frames])] do
    unless cs.contains root do throw (IO.userError s!"missing new root {root}")
    let mut stack := #[root]
    let mut seen : Std.HashSet Name := {}
    while !stack.isEmpty do
      let n := stack.back!
      stack := stack.pop
      if seen.contains n then continue
      seen := seen.insert n
      if let some ci := cs[n]? then
        for d in ci.getUsedConstantsAsSet do
          if !seen.contains d then stack := stack.push d
    for n in required do
      unless seen.contains n do throw (IO.userError s!"not reached: {n}")
      IO.println s!"{root} reaches {n}"
  env.freeRegions
