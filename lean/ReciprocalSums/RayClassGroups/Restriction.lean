import ReciprocalSums.RayClassGroups.Galois
import ReciprocalSums.RayClassGroups.Digit

/-!
# The absolute generator restricts to a generator of the exact degree
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IntermediateField
open scoped Classical Pointwise

variable {K L : IntermediateField ℚ AA} {n : ℕ}
    {φ : K.fixingSubgroup →* Digit n} {s : K.fixingSubgroup}
    [Algebra K L] [IsScalarTower K L AA] [IsGalois K L]

def finite_res (L : IntermediateField ℚ AA) [Algebra K L] [IsScalarTower K L AA]
    [IsGalois K L] : K.fixingSubgroup →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp K.fixingSubgroupEquiv.toMonoidHom

theorem finite_res_apply (g : K.fixingSubgroup) (x : L) :
    ((finite_res L g x : L):AA)=g.val (x:AA) :=
  AlgEquiv.restrictNormal_commutes (K.fixingSubgroupEquiv g) L x

theorem finite_res_one (g : K.fixingSubgroup) :
    finite_res L g=1 ↔ g.val∈L.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    exact (finite_res_apply g (⟨x,hx⟩:L)).symm.trans (by rw [h];rfl)
  intro h
  apply AlgEquiv.ext
  intro x
  exact Subtype.ext ((finite_res_apply g x).trans (h x x.property))

theorem finite_res_eq (he : ∀ g : K.fixingSubgroup, φ g=1 ↔ g.val∈L.fixingSubgroup)
    (x y : K.fixingSubgroup) : finite_res L x=finite_res L y ↔ φ x=φ y := by
  rw [←inv_mul_eq_one,←map_inv,←map_mul,finite_res_one,←he,map_mul,map_inv,inv_mul_eq_one]

theorem finite_res_surj : Function.Surjective (finite_res (K:=K) L) :=
  (AlgEquiv.restrictNormalHom_surjective AA).comp K.fixingSubgroupEquiv.surjective

theorem finite_generator (he : ∀ g : K.fixingSubgroup, φ g=1 ↔ g.val∈L.fixingSubgroup)
    (hs : φ s=Multiplicative.ofAdd 1) :
    ∀ x : Gal(L/K), x∈Subgroup.zpowers (finite_res L s) := by
  intro x
  obtain ⟨g,rfl⟩ := finite_res_surj x
  obtain ⟨j,hj⟩ := digit_spans hs (φ g)
  rw [←(finite_res_eq he _ _).mpr hj,map_pow]
  exact (Subgroup.zpowers (finite_res L s)).pow_mem (Subgroup.mem_zpowers _) _

theorem finite_degree [FiniteDimensional K L]
    (he : ∀ g : K.fixingSubgroup, φ g=1 ↔ g.val∈L.fixingSubgroup)
    (hs : φ s=Multiplicative.ofAdd 1) :
    Module.finrank K L=2^n := by
  have hm : (finite_res (K:=K) L).ker=φ.ker := by
    ext g
    rw [MonoidHom.mem_ker,MonoidHom.mem_ker,finite_res_one,he]
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨j,hj⟩ := digit_spans hs x
    exact ⟨_,hj⟩
  rw [←IsGalois.card_aut_eq_finrank,←Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective _ finite_res_surj).toEquiv,
    hm,Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hφ).toEquiv,
    Nat.card_congr Multiplicative.toAdd,Nat.card_zmod]

end ReciprocalSums.RayClassGroups
