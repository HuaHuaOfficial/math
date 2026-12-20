import ReciprocalSums.RayClassGroups.Radical
import ReciprocalSums.Frobenius.InertiaAdjust

/-!
# Absolute lifts of inertia in a number field

The adjustment acts on the right by the full fixing subgroup of L.
The embedding of the ring of integers is the one induced by L ⊆ AA.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal NumberField IntermediateField ReciprocalSums.Frobenius
open scoped Classical Pointwise

variable {L : IntermediateField ℚ AA} [NumberField L]

omit [NumberField L] in
theorem fixed_integer (x : ZI) (hx : ∀ g : L.fixingSubgroup, g.val • x=x) :
    ∃ y : 𝓞 L, algebraMap (𝓞 L) ZI y=x := by
  have hx' : (x:AA) ∈ L := by
    rw [←InfiniteGalois.fixedField_fixingSubgroup L]
    apply (mem_fixedField_iff _ _).mpr
    intro g hg
    exact congrArg (fun z : ZI => (z:AA)) (hx ⟨g,hg⟩)
  let y : L := ⟨x,hx'⟩
  have hy : IsIntegral ℤ y := by
    rw [←isIntegral_algebraMap_iff (B:=AA)]
    exact x.property
  exact ⟨⟨y,hy⟩,rfl⟩

variable {K : Type} [Field K] [NumberField K] [Algebra K L]

omit [NumberField L] in
theorem extend_absolute (τ : Gal(L/K)) :
    ∃ g : GI, ∀ x : L, g x=(τ x : AA) := by
  let f := τ.restrictScalars ℚ
  exact ⟨f.liftNormal AA,fun x => f.liftNormal_commutes AA x⟩

theorem lift_inertia {P : Ideal (𝓞 L)} [P.IsPrime] {τ : Gal(L/K)}
    (hτ : τ ∈ P.inertia Gal(L/K)) :
    ∃ (Q : Ideal ZI) (g : GI), Q.IsPrime ∧ Q.under (𝓞 L)=P ∧
      (∀ x : L, g x=(τ x : AA)) ∧
      ∀ t : ZI, Ideal.Quotient.mk Q (g • t)=Ideal.Quotient.mk Q t := by
  obtain ⟨g,hg⟩ := extend_absolute τ
  obtain ⟨Q,hQ,hP⟩ := P.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=ZI) (by simp)
  let : CompactSpace L.fixingSubgroup :=
    isCompact_iff_compactSpace.mp L.fixingSubgroup_isClosed.isCompact
  have hgi (x : 𝓞 L) : g • algebraMap (𝓞 L) ZI x=algebraMap (𝓞 L) ZI (τ • x) :=
    RingOfIntegers.ext (hg x)
  have hu : ∀ x : ZI, (∀ h : L.fixingSubgroup, h.val • x=x) →
      Ideal.Quotient.mk Q (g • x)=Ideal.Quotient.mk Q x := by
    intro x hx
    obtain ⟨t,rfl⟩ := fixed_integer x hx
    rw [hgi,Ideal.Quotient.eq,←map_sub,←mem_under,hP]
    exact hτ t
  obtain ⟨w,hw⟩ := inertia_adjust _ Q g hu
  refine ⟨Q,g*w.val,hQ,hP,fun x => ?_,hw⟩
  rw [AlgEquiv.mul_apply,(mem_fixingSubgroup_iff L _).mp w.property _ x.property,hg]

end ReciprocalSums.RayClassGroups
