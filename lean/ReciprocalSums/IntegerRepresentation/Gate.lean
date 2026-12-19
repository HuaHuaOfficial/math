import ReciprocalSums.IntegerRepresentation.Goal
import Lean.Util.CollectAxioms

/-!
Gate for future closed submissions. A matching theorem must have the
expected type definitionally (no specialization or implicit arguments),
be a theorem rather than an axiom/opaque declaration and transitively use
only the three standard axioms. No candidate is supplied by this file.
-/
open Lean Meta Elab Command

namespace ReciprocalSums.IntegerRepresentation

def checkClosed (claim expected : Name) : MetaM Unit := do
  let info ← getConstInfo claim
  unless info matches .thmInfo _ do
    throwError "{claim} is not a theorem"
  unless info.levelParams.isEmpty do
    throwError "{claim} has unexpected universe parameters"
  let target := mkConst expected
  unless ← withTransparency .all (isDefEq info.type target) do
    throwError "{claim} has extra hypotheses or a different conclusion:{indentExpr info.type}"
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let ax ← collectAxioms claim
  for name in ax do
    unless permitted.contains name do
      throwError "{claim}: unexpected dependency {name}"
  logInfo m!"ACCEPTED {claim} : {expected}; axioms {ax}"

elab "#verify_original " claim:ident : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo claim
  liftTermElabM <| checkClosed nm ``OriginalFive

elab "#verify_full " claim:ident : command => do
  let nm ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo claim
  liftTermElabM <| checkClosed nm ``Full

end ReciprocalSums.IntegerRepresentation
