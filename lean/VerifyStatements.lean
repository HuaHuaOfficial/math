import Lean

/- Compare public statements with a reference index. The type fingerprints
   detect changes for review. Kernel replay checks the proofs independently. -/
open Lean

def fingerprint (ci : ConstantInfo) : UInt64 :=
  hash (ci.levelParams, ci.type)

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let some index := args.head? | throw (IO.userError "expected a statement index")
  let mut moduleName := ""
  let mut types : Std.HashMap Name UInt64 := {}
  let mut seen : Std.HashSet String := {}
  let mut checked := 0
  let mut changes := 0
  let mut missing := 0
  let mut roots := 0
  for line in (← IO.FS.readFile index).splitOn "\n" do
    if line.isEmpty then continue
    let [modName, symbol, expected] := line.trimAscii.toString.splitOn "\t"
      | throw (IO.userError "malformed statement index")
    if seen.contains symbol then throw (IO.userError s!"duplicate theorem {symbol}")
    seen := seen.insert symbol
    if modName != moduleName then
      moduleName := modName
      let path ← findOLean modName.toName
      let mut files := #[path]
      for level in [OLeanLevel.server, OLeanLevel.private] do
        let f := level.adjustFileName path
        if ← f.pathExists then files := files.push f
      let parts ← readModuleDataParts files
      let some (md, _) := parts.back? | throw (IO.userError s!"missing {modName}")
      types := {}
      for ci in md.constants do
        if ci.isTheorem then types := types.insert ci.name (fingerprint ci)
    let isRoot := [
      "ReciprocalSums.theorem_1_2",
      "ReciprocalSums.theorem_1_3",
      "ReciprocalSums.theorem_6_1",
      "ReciprocalSums.theorem_6_1_open",
      "ReciprocalSums.theorem_6_1_selected",
      "ReciprocalSums.theorem_10_1"].contains symbol
    let some value := types[symbol.toName]? | do
      missing := missing + 1
      IO.println s!"missing theorem {symbol} in {modName}"
      continue
    if toString value != expected then
      changes := changes + 1
      IO.println s!"review statement {symbol} in {modName}: {expected} -> {value}"
    else if isRoot then
      roots := roots + 1
    checked := checked + 1
  IO.println s!"theorems found={checked} missing={missing} changed={changes} matching paper roots={roots}"
  unless checked == 22147 && roots == 6 && missing == 0 && changes == 0 do
    throw (IO.userError "incomplete theorem index or changed paper statements")
