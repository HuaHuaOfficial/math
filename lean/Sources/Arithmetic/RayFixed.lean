import AstraRayPeriod

/-!
# Finite Galois fields of open normal periods

Keep the same rational closure, so the absolute inertia hypotheses
translate directly into unramifiedness over the base number field.
-/
set_option autoImplicit false
noncomputable section
namespace AstraRay
open G5.AstraFrob G5.AstraOnePlace NumberField IntermediateField
open AstraSelmer AstraTame PowerSeries
open scoped Classical Pointwise
variable {K L : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
    {ρ : Γ K →* K.fixingSubgroup} {V : Subgroup (Γ K)}

theorem Intertwines.open_image (he : Intertwines i ρ) (hρ : Continuous ρ)
    (ho : IsOpen (V:Set (Γ K))) : IsOpen (V.map ρ : Set K.fixingSubgroup) := by
  apply isClosed_compl_iff.mp
  have heq : (V.map ρ : Set K.fixingSubgroup)ᶜ=ρ '' (V:Set (Γ K))ᶜ := by
    ext x
    constructor
    · obtain ⟨a,rfl⟩ := he.bijective.2 x
      exact fun ha => ⟨a,fun hx => ha ⟨a,hx,rfl⟩,rfl⟩
    rintro ⟨a,ha,rfl⟩ ⟨b,hb,hb'⟩
    exact ha ((he.bijective.1 hb') ▸ hb)
  rw [heq]
  exact hρ.isClosedMap _ ho.isClosed_compl

theorem Intertwines.normal_image (he : Intertwines i ρ)
    (hV : V.Normal) : (V.map ρ).Normal := by
  constructor
  rintro x ⟨a,ha,rfl⟩ y
  obtain ⟨g,rfl⟩ := he.bijective.2 y
  exact ⟨_,hV.conj_mem a ha g,by rw [map_mul,map_mul,map_inv]⟩

variable {N : Subgroup K.fixingSubgroup}

theorem normal_galois (hN : N.Normal) (h : K≤L)
    (he : ∀ g : K.fixingSubgroup, g∈N ↔ g.val∈L.fixingSubgroup) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois K L := by
  let F := IntermediateField.extendScalars h
  change IsGalois K F
  apply (InfiniteGalois.normal_iff_isGalois F).mp
  let U := N.comap K.fixingSubgroupEquiv.symm.toMonoidHom
  have hh : F.fixingSubgroup=U := by
    ext g
    change g∈F.fixingSubgroup ↔ K.fixingSubgroupEquiv.symm g∈N
    rw [he,IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
    rfl
  rw [hh]
  let : N.Normal := hN
  unfold U
  infer_instance

theorem open_field (ho : IsOpen (K.fixingSubgroup : Set GI))
    (hc : IsOpen (N : Set K.fixingSubgroup)) :
    ∃ L : IntermediateField ℚ AA, NumberField L ∧ K≤L ∧
    ∀ g : K.fixingSubgroup, g∈N ↔ g.val∈L.fixingSubgroup := by
  let U := N.map K.fixingSubgroup.subtype
  have hn : IsOpen (U : Set GI) := ho.isOpenMap_subtype_val _ hc
  refine ⟨fixedField U,finite_fixed hn,?_,fun g => ?_⟩
  · intro x hx
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨y,_,rfl⟩
    exact (IntermediateField.mem_fixingSubgroup_iff K _).mp y.property _ hx
  let W : ClosedSubgroup GI := ⟨U,U.isClosed_of_isOpen hn⟩
  rw [show (fixedField U).fixingSubgroup=U from InfiniteGalois.fixingSubgroup_fixedField W]
  constructor
  · exact fun h => ⟨g,h,rfl⟩
  rintro ⟨x,hx,hx'⟩
  rwa [←show x=g from Subtype.ext hx']

theorem Intertwines.factor_normal [Algebra K L] [IsScalarTower K L AA] [Algebra.IsAlgebraic K L]
    (he : Intertwines i ρ) (hV : V.Normal)
    (hf : ∀ g : K.fixingSubgroup, g.val∈L.fixingSubgroup → g∈V.map ρ)
    (τ : Γ L) : resGal (algebraMap K L) τ∈V := by
  obtain ⟨k⟩ := compare_closures L
  obtain ⟨j,hj,hj'⟩ := compatible (algebraMap K L)
  let f := k.toRingHom.comp i.symm.toRingHom
  have hf' (x : K) : f (ι K x)=ι L (algebraMap K L x) := by
    change k (i.symm (algebraMap K (Ω K) x))=_
    rw [i.symm.commutes,IsScalarTower.algebraMap_apply K L AA,k.commutes]
  obtain ⟨a,ha⟩ := align_embeddings j f hj hf'
  let g := resGal (algebraMap K L) τ
  suffices h : (ρ (a⁻¹*g*a)).val∈L.fixingSubgroup by
    obtain ⟨x,hx,hx'⟩ := hf _ h
    have hv := he.bijective.1 hx'
    have ht := hV.conj_mem _ hx a
    rw [hv] at ht
    simpa only [←mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using ht
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  apply i.injective
  rw [he]
  apply a.injective
  rw [←AlgEquiv.mul_apply,←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul,AlgEquiv.mul_apply]
  apply j.injective
  have hh : j (a (i x))=ι L ⟨x,hx⟩ := by
    rw [ha]
    change k (i.symm (i x))=_
    rw [i.symm_apply_apply]
    exact k.commutes ⟨x,hx⟩
  exact (hj' τ _).trans ((congrArg τ hh).trans ((τ.commutes _).trans hh.symm))

end AstraRay
#print axioms AstraRay.Intertwines.open_image
#print axioms AstraRay.normal_galois
#print axioms AstraRay.Intertwines.factor_normal
