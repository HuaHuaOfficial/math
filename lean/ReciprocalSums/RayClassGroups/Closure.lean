import ReciprocalSums.Arithmetic.TowerAligned
import ReciprocalSums.RayClassGroups.Galois

/-!
# Transport to the absolute group used by the scalar Selmer calculation

An actual continuous isomorphism from the automorphisms over K to the
K-fixing subgroup in the rational closure, with its intertwiner.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius NumberField IntermediateField ReciprocalSums.Selmer
open scoped Classical Pointwise

theorem compare_generic (K L : Type) [Field K] [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] : Nonempty (L ≃ₐ[K] Ω K) := by
  let f : L →ₐ[K] Ω K := IsAlgClosed.lift
  let j : Ω K →ₐ[K] L := IsAlgClosed.lift
  have h : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := (Algebra.IsAlgebraic.algHom_bijective (f.comp j)).2 x
    exact ⟨j y,hy⟩
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective,h⟩⟩

theorem compare_closures (K : IntermediateField ℚ AA) : Nonempty (AA ≃ₐ[K] Ω K) :=
  compare_generic K AA

variable {K : IntermediateField ℚ AA}

def Intertwines (i : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup) : Prop :=
  ∀ (σ : Γ K) (x : AA), i ((ρ σ).val x)=σ (i x)

theorem Intertwines.bijective {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
    (he : Intertwines i ρ) : Function.Bijective ρ := by
  constructor
  · intro s t h
    apply AlgEquiv.ext
    intro z
    obtain ⟨x,rfl⟩ := i.surjective z
    rw [←he,←he,h]
  intro g
  let σ : Γ K := (i.symm.trans (K.fixingSubgroupEquiv g)).trans i
  refine ⟨σ,Subtype.ext ?_⟩
  apply AlgEquiv.ext
  intro x
  apply i.injective
  rw [he]
  change i (g.val (i.symm (i x)))=i (g.val x)
  rw [i.symm_apply_apply]

theorem pull_absolute (K : IntermediateField ℚ AA) :
    ∃ (i : AA ≃ₐ[K] Ω K) (ρ : Γ K →* K.fixingSubgroup),
      Intertwines i ρ ∧ Continuous ρ ∧ Function.Bijective ρ := by
  obtain ⟨i⟩ := compare_closures K
  obtain ⟨j,hj,hj'⟩ := compatible (algebraMap ℚ K)
  have hi (x : ℚ) : i.toRingHom (ι ℚ x)=ι K (algebraMap ℚ K x) := by
    rw [←IsScalarTower.algebraMap_apply]
    exact (i.restrictScalars ℚ).commutes x
  obtain ⟨a,ha⟩ := align_embeddings j i.toRingHom hj hi
  let b := resGal (algebraMap ℚ K)
  let F : Γ K →* GI := (MulAut.conj a⁻¹).toMonoidHom.comp b.toMonoidHom
  have hf (σ : Γ K) (x : AA) : i (F σ x)=σ (i x) := by
    change i ((a⁻¹ * b σ * (a⁻¹)⁻¹) x)=σ (i x)
    rw [inv_inv]
    change i.toRingHom _=σ (i.toRingHom x)
    rw [←ha,←ha,←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply]
    exact hj' σ _
  have hm (σ : Γ K) : F σ∈K.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply i.injective
    rw [hf]
    exact (congrArg σ (i.commutes ⟨x,hx⟩)).trans
      ((σ.commutes _).trans (i.commutes ⟨x,hx⟩).symm)
  let ρ := F.codRestrict K.fixingSubgroup hm
  have he : Intertwines i ρ := hf
  refine ⟨i,ρ,he,?_,he.bijective⟩
  apply Continuous.subtype_mk
  change Continuous (fun σ => a⁻¹*b σ*(a⁻¹)⁻¹)
  exact (continuous_const.mul b.continuous).mul continuous_const

end ReciprocalSums.RayClassGroups
