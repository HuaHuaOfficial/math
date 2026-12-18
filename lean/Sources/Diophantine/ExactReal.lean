import DotsExactAssembly
import DotsTateRealBase

/-! Use the actual same companion and real conjugation. This theorem is
conditional only on a *single* chosen source curve per natural target
and the stated analytic implication. -/
set_option autoImplicit false
namespace DotsExact
open DotsCurve DotsCurve.Center DotsCurve.TateImage AstraSelmer
open G5.AstraTate
open scoped Classical

def RealCompanion (m : ℚ) (T : ℕ) (p : ℕ) [Fact p.Prime]
    (χ : Quad ℚ) (U : Axes (Geom m)) (τ : Γ ℚ) : Prop :=
  CompanionData T m p χ ∧ RealBase m U χ τ

/-- Selected samples with the analytic comparison for all sufficiently
late companions having the actual real and image data. -/
def RealMatching (m : ℚ) : Prop :=
  ∃ T : ℕ, ∀ (p : ℕ) [Fact p.Prime] (χ : Quad ℚ) (U : Axes (Geom m)) (τ : Γ ℚ),
    RealCompanion m T p χ U τ → Diagram m χ

theorem full_of_real (h : WithSample RealMatching) : Full := by
  refine full_of_trace (h.change ?_)
  rintro N m - s ⟨T,hT⟩
  obtain ⟨p,hp,χ,U,τ,hC,hR⟩ := real_base_exists s T
  exact ⟨χ,hC.2.2.2.2.2.2.2.1,hT p χ U τ ⟨hC,hR⟩⟩

/-- The weakest version along this companion route: one simultaneous
successful choice, with no requirement on all the other twists. -/
def RealChosen (m : ℚ) : Prop :=
  ∃ (T p : ℕ) (_ : Fact p.Prime) (χ : Quad ℚ) (U : Axes (Geom m)) (τ : Γ ℚ),
    RealCompanion m T p χ U τ ∧ Diagram m χ

theorem chosen_of_real (h : WithSample RealMatching) : WithSample RealChosen := by
  refine h.change ?_
  rintro N m - s ⟨T,hT⟩
  obtain ⟨p,hp,χ,U,τ,hC,hR⟩ := real_base_exists s T
  exact ⟨T,p,hp,χ,U,τ,⟨hC,hR⟩,hT p χ U τ ⟨hC,hR⟩⟩

theorem full_of_chosen (h : WithSample RealChosen) : Full := by
  refine full_of_trace (h.change ?_)
  rintro N m - s ⟨T,p,hp,χ,U,τ,⟨hC,hR⟩,hd⟩
  exact ⟨χ,hC.2.2.2.2.2.2.2.1,hd⟩

end DotsExact
#print DotsExact.RealCompanion
#print DotsExact.RealMatching
#print DotsExact.RealChosen
#print axioms DotsExact.full_of_real
#print axioms DotsExact.chosen_of_real
#print axioms DotsExact.full_of_chosen
#print axioms DotsCurve.TateImage.real_base_exists
