import DotsGeneratedPlaces

/-! Every embedding of the fixed number field into the chosen local
algebraic closure is obtained from a conjugate.  Thus no embedding
(and in particular no completion) is lost by the cochain formulation. -/
noncomputable section
namespace DotsCurve.Tower
open AstraSelmer IntermediateField
open scoped Classical
variable {H : Subgroup G}

def rootHom (v : Site) (a : G) : Ω ℚ →+* Ω (atSite v) :=
  (closureMap (placeMap v)).comp (a⁻¹).toRingEquiv.toRingHom

def onFixed (H : Subgroup G) (v : Site) (a : G) :
    fixedField H →+* Ω (atSite v) :=
  (rootHom v a).comp (fixedField H).val.toRingHom

theorem embeddings_exhausted (v : Site) (j : fixedField H →+* Ω (atSite v)) :
    ∃ a : G, onFixed H v a=j := by
  let f : Ω ℚ →+* Ω (atSite v) := closureMap (placeMap v)
  let _ : Algebra (Ω ℚ) (Ω (atSite v)) := f.toAlgebra
  let _ : IsScalarTower ℚ (Ω ℚ) (Ω (atSite v)) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  obtain ⟨φ,hφ⟩ := IntermediateField.exists_algHom_of_splits
    (fun x : Ω ℚ => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩)
    j.toRatAlgHom
  let b : G := φ.restrictNormal' (Ω ℚ)
  refine ⟨b⁻¹,?_⟩
  apply RingHom.ext
  intro x
  change f ((b⁻¹)⁻¹ x.val)=j x
  rw [inv_inv]
  have he : f (b x.val)=φ x.val := φ.restrictNormal_commutes (Ω ℚ) x.val
  exact he.trans (DFunLike.congr_fun hφ x)

theorem generated_range (v : Site) (a : G) :
    generated H v a=IntermediateField.adjoin (atSite v) (Set.range (onFixed H v a)) := by
  unfold generated
  congr 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  rintro ⟨y,rfl⟩
  exact ⟨y.val,y.property,rfl⟩

def EveryEmbedding {F : Type} [Field F] (A B : F) : Prop :=
  ∀ v : Site, ∀ j : F →+* Ω (atSite v),
    let L := IntermediateField.adjoin (atSite v) (Set.range j)
    ∃ u ∈ L, ∃ w ∈ L, u^2-j A*w^2=j B

theorem in_all_embeddings {q r : G → Scalar} {x y : Ω ℚ}
    (ho : IsOpen (H : Set G)) (hx : Eigen H q x) (hy : Eigen H r y) :
    LocalEquation hx hy ↔ EveryEmbedding (entry hx) (entry hy) := by
  have he (v : Site) (a : G) : onFixed H v a (entry hx)=(atRoot v a x)^2 :=
    map_pow (rootHom v a) x 2
  have hf (v : Site) (a : G) : onFixed H v a (entry hy)=(atRoot v a y)^2 :=
    map_pow (rootHom v a) y 2
  rw [localEquation_generated ho hx hy]
  constructor
  · intro h v j
    obtain ⟨a,rfl⟩ := embeddings_exhausted v j
    dsimp only
    rw [←generated_range,he,hf]
    exact h v a
  intro h v a
  specialize h v (onFixed H v a)
  dsimp only at h
  rw [←generated_range,he,hf] at h
  exact h

end DotsCurve.Tower
#print axioms DotsCurve.Tower.embeddings_exhausted
#print axioms DotsCurve.Tower.in_all_embeddings
