import DotsATraceOrbit

/-! The exact new input is a nonzero total, not a nonzero class
modulo two and not an assertion that such a point has been produced.
Any one real sample with its own genuine companion suffices per N. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace DotsATrace
open DotsCurve DotsCurve.Center AstraSelmer DotsCover DotsExact
open scoped Classical
variable {m ε : ℚ} {p K : ℕ} [hP : Fact p.Prime] {χ : Quad ℚ}


def Absolute (m : ℚ) (χ : Quad ℚ) : Prop :=
  ∃ (n d : ℕ) (f : Fin n → Geom m) (τ : Γ ℚ),
    χ τ≠1 ∧ OrbitAt m χ d f ∧ Total τ d f≠0

def AbsoluteInput (B : ℕ) (m : ℚ) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ), CompanionData B m p χ ∧ Absolute m χ

theorem absolute_iff (s : Sample K ε m) {B : ℕ} (hc : CompanionData B m p χ) :
    Absolute m χ ↔ RankHere m := by
  constructor
  · rintro ⟨n,d,f,τ,-,ho,ht⟩
    exact total_to_rank s hc ho ht
  intro hr
  obtain ⟨P,hP',ht⟩ := (alive_iff s hc.2.2.1 hc.2.2.2.2.1).mpr hr
  obtain ⟨τ,hτ⟩ := hc.2.2.2.2.2.1
  let f : Fin 1 → Geom m := fun _ => P
  have ho : OrbitAt m χ 1 f := by
    intro σ hσ
    exact ⟨Equiv.refl _,fun _ => by simpa only [one_smul] using hP' σ hσ⟩
  exact ⟨1,1,f,τ,hτ,ho,by rw [total_double s hc ho];simpa [Partial,f] using ht⟩

theorem abs_selected_iff (s : Sample K ε m) (B : ℕ) : AbsoluteInput B m ↔ RankHere m := by
  constructor
  · rintro ⟨p,_,χ,hc,ht⟩
    exact (absolute_iff s hc).mp ht
  intro hr
  obtain ⟨p,hp,χ,hc⟩ := actual_quadratic_data s B
  exact ⟨p,hp,χ,hc,(absolute_iff s hc).mpr hr⟩

theorem exact_receiver (s : Sample K ε m) {B : ℕ} (hc : CompanionData B m p χ) :
    Absolute m χ ↔ DotsCurve.Center.Receiver.Test m χ :=
  (absolute_iff s hc).trans (test_for_exact_companion s hc).symm

theorem full_of_absolute (B : ℕ) (h : WithSample (AbsoluteInput B)) : Full :=
  full_of_rank (h.change fun _ _ _ s => (abs_selected_iff s B).mp)

theorem full_of_fixed_absolute (B : ℕ) (h : BroadJoint (AbsoluteInput B)) : Full := by
  apply full_of_broad
  intro N hN
  obtain ⟨z,hz,hf⟩ := h N hN
  exact ⟨z,hz,(abs_selected_iff ((chosen N hN).ribbon_sample hz) B).mp hf⟩

open Lean Meta Elab Command
run_cmd liftTermElabM do
  for claim in [``full_of_absolute,``full_of_fixed_absolute] do
    let ok ← try
      checkClosed claim ``Full
      pure true
    catch _ => pure false
    if ok then throwError "Conditional theorem {claim} passed the closed gate"
    logInfo m!"REJECTED {claim} : Full (extra hypothesis)"

end DotsATrace
#print DotsATrace.AbsoluteInput
#print DotsATrace.Absolute
#check DotsATrace.geometric_equality
#check DotsATrace.cut_torsion
#check DotsATrace.read_norm_iff
#check DotsATrace.exact_receiver
#check DotsATrace.full_of_absolute
#check DotsATrace.full_of_fixed_absolute
#print axioms DotsATrace.exact_receiver
#print axioms DotsATrace.full_of_absolute
#print axioms DotsATrace.full_of_fixed_absolute
