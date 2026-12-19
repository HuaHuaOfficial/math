import ReciprocalSums.IntegerRepresentation.Height
import ReciprocalSums.IntegerRepresentation.Open
import ReciprocalSums.IntegerRepresentation.Gate

/-! Check actual end-to-end declarations against the exact target.
No conditional implication can discharge the closed goal. -/
set_option autoImplicit false
namespace ReciprocalSums.IntegerRepresentation

theorem full_of_product (src : ProductInput) : Full :=
  product_iff_full.mp src

open Lean Meta Elab Command
run_cmd liftTermElabM do
  for claim in [``full_of_product,``full_of_open,``full_of_broad_test,``full_of_cofinite] do
    let ok ← try
      checkClosed claim ``Full
      pure true
    catch _ => pure false
    if ok then throwError "Conditional theorem {claim} passed the closed gate"
    logInfo m!"REJECTED {claim} : Full (extra hypothesis)"

end ReciprocalSums.IntegerRepresentation
