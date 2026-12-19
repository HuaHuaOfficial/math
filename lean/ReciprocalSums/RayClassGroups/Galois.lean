import ReciprocalSums.RayClassGroups.Unramified
import ReciprocalSums.LocalFields.OneBase

/-!
# The finite cyclic field cut out by a continuous character
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IntermediateField
open scoped Classical Pointwise

variable {K L : IntermediateField ℚ AA} {n : ℕ}
    {φ : K.fixingSubgroup →* Digit n}

theorem relative_galois (h : K≤L)
    (he : ∀ g : K.fixingSubgroup, φ g=1 ↔ g.val∈L.fixingSubgroup) :
    letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    IsGalois K L := by
  let F := IntermediateField.extendScalars h
  change IsGalois K F
  apply (InfiniteGalois.normal_iff_isGalois F).mp
  let ψ := φ.comp K.fixingSubgroupEquiv.symm.toMonoidHom
  have hh : F.fixingSubgroup=ψ.ker := by
    ext g
    rw [MonoidHom.mem_ker]
    change g∈F.fixingSubgroup ↔ φ (K.fixingSubgroupEquiv.symm g)=1
    rw [he,IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
    rfl
  rw [hh]
  infer_instance

theorem character_field (ho : IsOpen (K.fixingSubgroup : Set GI))
    (hc : Continuous φ) :
    ∃ L : IntermediateField ℚ AA, NumberField L ∧ K≤L ∧
    ∀ g : K.fixingSubgroup, φ g=1 ↔ g.val∈L.fixingSubgroup := by
  let N := φ.ker.map K.fixingSubgroup.subtype
  have hh : IsOpen (φ.ker : Set K.fixingSubgroup) :=
    (isOpen_discrete ({1} : Set (Digit n))).preimage hc
  have hn : IsOpen (N : Set GI) := ho.isOpenMap_subtype_val _ hh
  refine ⟨fixedField N,finite_fixed hn,?_,fun g => ?_⟩
  · intro x hx
    apply (mem_fixedField_iff _ _).mpr
    rintro _ ⟨y,_,rfl⟩
    exact (IntermediateField.mem_fixingSubgroup_iff K _).mp y.property _ hx
  let U : ClosedSubgroup GI := ⟨N,N.isClosed_of_isOpen hn⟩
  rw [show (fixedField N).fixingSubgroup=N from InfiniteGalois.fixingSubgroup_fixedField U]
  constructor
  · exact fun h => ⟨g,h,rfl⟩
  rintro ⟨x,hx,hx'⟩
  rwa [←show x=g from Subtype.ext hx']

end ReciprocalSums.RayClassGroups
