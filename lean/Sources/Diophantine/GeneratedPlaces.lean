import DotsRelativeGate

/-! Exact local field interface. The fixed field of the restricted
subgroup is the subfield generated over the local base by the actual
embedded number field. Neither the full algebraic closure nor just
the local base can replace that field in a norm test. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer IntermediateField InfiniteGalois
open scoped Classical
variable {H : Subgroup G}

def generated (H : Subgroup G) (v : Site) (a : G) :
    IntermediateField (atSite v) (Ω (atSite v)) :=
  IntermediateField.adjoin (atSite v) (atRoot v a '' (fixedField H : Set (Ω ℚ)))

theorem atRoot_inj (v : Site) (a : G) : Function.Injective (atRoot v a) :=
  (closureMap (placeMap v)).injective.comp (a⁻¹).injective

theorem generated_eq (ho : IsOpen (H : Set G)) (v : Site) (a : G) :
    generated H v a=fixedField (decomp H v a) := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply (mem_fixedField_iff _ _).mpr
    intro σ hσ
    rw [atRoot_action,(mem_fixedField_iff H x).mp hx (twistedRes v a σ) hσ]
  let U : ClosedSubgroup G := ⟨H,H.isClosed_of_isOpen ho⟩
  have hh : (generated H v a).fixingSubgroup ≤ decomp H v a := by
    intro σ hσ
    change twistedRes v a σ∈U.toSubgroup
    rw [←InfiniteGalois.fixingSubgroup_fixedField U]
    apply (mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    apply atRoot_inj v a
    rw [←atRoot_action]
    exact (mem_fixingSubgroup_iff _ _).mp hσ _ (IntermediateField.subset_adjoin _ _
      (Set.mem_image_of_mem _ hx))
  rw [←InfiniteGalois.fixedField_fixingSubgroup (generated H v a)]
  intro x hx
  exact (mem_fixedField_iff _ x).mpr (fun σ hσ => (mem_fixedField_iff _ x).mp hx σ (hh hσ))

theorem generated_finite (ho : IsOpen (H : Set G)) (v : Site) (a : G) :
    FiniteDimensional (atSite v) (generated H v a) := by
  rw [generated_eq ho]
  exact fixed_finite (decomp_open ho v a)

theorem localEquation_generated {q r : G → Scalar} {x y : Ω ℚ}
    (ho : IsOpen (H : Set G)) (hx : Eigen H q x) (hy : Eigen H r y) :
    LocalEquation hx hy ↔ ∀ v a, ∃ u ∈ generated H v a, ∃ w ∈ generated H v a,
      u^2-(atRoot v a x)^2*w^2=(atRoot v a y)^2 := by
  rw [←local_equation_iff]
  have hh (v : Site) (a : G) (z : Ω (atSite v)) :
      z∈generated H v a ↔ Fixed (decomp H v a) z := by
    rw [generated_eq ho]
    exact mem_fixedField_iff _ _
  constructor
  · intro h v a
    obtain ⟨u,w,hu,hw,e⟩ := h v a
    exact ⟨u,(hh _ _ _).mpr hu,w,(hh _ _ _).mpr hw,e⟩
  intro h v a
  obtain ⟨u,hu,w,hw,e⟩ := h v a
  exact ⟨u,w,(hh _ _ _).mp hu,(hh _ _ _).mp hw,e⟩

end DotsCurve.Tower
#print axioms DotsCurve.Tower.generated_eq
#print axioms DotsCurve.Tower.generated_finite
#print axioms DotsCurve.Tower.localEquation_generated
