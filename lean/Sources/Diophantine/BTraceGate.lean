import DotsBTraceReceiver
import DotsBTraceClosed
import DotsBTraceSplit

/-! Exact matrix witness, pointwise comparison, and conditional assembly. No existence claim. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsBTrace
open Polynomial DotsCurve DotsCurve.Center AstraSelmer DotsExact DotsATrace
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

def MatrixInput (b : ℕ) (m : ℚ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ),
    CompanionData b m p χ ∧ Detect (fieldParam χ m)

theorem selected_iff (s : Sample K ε m) (b : ℕ) : MatrixInput b m ↔ RankHere m := by
  constructor
  · rintro ⟨p,_,χ,hc,ht⟩
    exact (same_rank s hc.2.2.1 hc.2.2.2.2.1).mp ht
  intro hr
  obtain ⟨p,hp,χ,hc⟩ := actual_quadratic_data s b
  exact ⟨p,hp,χ,hc,(same_rank s hc.2.2.1 hc.2.2.2.2.1).mpr hr⟩

theorem full_of_matrix (b : ℕ) (h : WithSample (MatrixInput b)) : Full :=
  full_of_rank (h.change fun _ _ _ s => (selected_iff s b).mp)

theorem full_of_ribbon (b : ℕ) (h : BroadJoint (MatrixInput b)) : Full := by
  apply full_of_broad
  intro N hN
  obtain ⟨z,hz,hf⟩ := h N hN
  exact ⟨z,hz,(selected_iff ((chosen N hN).ribbon_sample hz) b).mp hf⟩

open Lean Meta Elab Command
run_cmd liftTermElabM do
  for claim in [``full_of_matrix,``full_of_ribbon] do
    let ok ← try
      checkClosed claim ``Full
      pure true
    catch _ => pure false
    if ok then throwError "Conditional theorem {claim} passed the closed gate"
    logInfo m!"REJECTED {claim} : Full (extra hypothesis)"

end DotsBTrace
#print DotsBTrace.MatrixInput
#print DotsBTrace.Detect
#print DotsBTrace.Cert
#print DotsBTrace.Checks
#check DotsBTrace.closed_point
#check DotsBTrace.detected
#check DotsBTrace.receiver
#check DotsBTrace.full_of_matrix
#check DotsBTrace.full_of_ribbon
#print axioms DotsBTrace.detected
#print axioms DotsBTrace.receiver
#print axioms DotsBTrace.full_of_matrix
#print axioms DotsBTrace.full_of_ribbon
