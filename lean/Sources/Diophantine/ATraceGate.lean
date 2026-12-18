import DotsATraceTower
import DotsTracePencil

/-! Same-sample gate for the relative transfer. No point is postulated;
the final theorems still display precisely the missing input. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace DotsATrace
open DotsCurve DotsCurve.Center AstraSelmer DotsCover DotsExact
open scoped Classical
variable {m ε : ℚ} {B p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}

def Tower (m : ℚ) (χ : Quad ℚ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra (cutField χ) L)
    (_ : FiniteDimensional (cutField χ) L), RelTest (χ:=χ) L m

def RelativeInput (B : ℕ) (m : ℚ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ), CompanionData B m p χ ∧ Tower m χ

#print DotsCurve.Center.CompanionData
theorem exact_tower (s : Sample K ε m) (hc : CompanionData B m p χ) :
    Tower m χ ↔ RankHere m := by
  have h : AstraTwisted.Companion (1-m) m p := hc.2.2.1
  have hd : Cuts (-(p:ℚ)) χ := hc.2.2.2.2.1
  constructor
  · rintro ⟨L,_,_,_,ht⟩
    exact relative_to_rank L s h hd ht
  intro hr
  exact ⟨cutField χ,inferInstance,inferInstance,inferInstance,
    (relative_iff (cutField χ) s h hd (by simp)).mpr hr⟩

theorem bounded_iff (s : Sample K ε m) (B : ℕ) : RelativeInput B m ↔ RankHere m := by
  constructor
  · rintro ⟨p,_,χ,hc,ht⟩
    exact (exact_tower s hc).mp ht
  intro hr
  obtain ⟨p,hp,χ,hc⟩ := actual_quadratic_data s B
  exact ⟨p,hp,χ,hc,(exact_tower s hc).mpr hr⟩

theorem same_test (s : Sample K ε m) (hc : CompanionData B m p χ) :
    Tower m χ ↔ DotsCurve.Center.Receiver.Test m χ :=
  (exact_tower s hc).trans (test_for_exact_companion s hc).symm

theorem full_of_relative (B : ℕ) (h : BroadJoint (RelativeInput B)) : Full := by
  apply full_of_broad
  intro N hN
  obtain ⟨z,hz,hf⟩ := h N hN
  exact ⟨z,hz,(bounded_iff ((chosen N hN).ribbon_sample hz) B).mp hf⟩

theorem full_of_selected (h : WithSample (RelativeInput 0)) : Full :=
  full_of_rank (h.change fun _ _ _ s => (bounded_iff s 0).mp)

open Lean Meta Elab Command
run_cmd liftTermElabM do
  for claim in [``full_of_relative,``full_of_selected] do
    let ok ← try
      checkClosed claim ``Full
      pure true
    catch _ => pure false
    if ok then throwError "Conditional theorem {claim} passed the closed gate"
    logInfo m!"REJECTED {claim} : Full (extra hypothesis)"

end DotsATrace
#print DotsATrace.Branch
#print DotsATrace.RelTest
#check DotsATrace.exact_tower
#check DotsATrace.same_test
#check DotsATrace.full_of_relative
#check DotsATrace.full_of_selected
#print axioms DotsATrace.bounded_iff
#print axioms DotsATrace.same_test
#print axioms DotsATrace.full_of_relative
#print axioms DotsATrace.full_of_selected
