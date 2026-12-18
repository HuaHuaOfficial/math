import DotsExactHeight
import DotsExactOpen
import DotsExactGate

/-! Check actual end-to-end declarations against the exact target.
No conditional implication can discharge the closed goal. -/
set_option autoImplicit false
namespace DotsExact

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

end DotsExact
#print DotsExact.Full
#print DotsExact.RealTestAt
#print DotsExact.CofiniteInput
#check DotsExact.full_of_product
#check DotsExact.full_of_open
#check DotsExact.full_of_broad_test
#check DotsExact.full_of_cofinite
#print axioms DotsExact.full_of_product
#print axioms DotsExact.full_of_open
#print axioms DotsExact.full_of_broad_test
#print axioms DotsExact.full_of_cofinite
