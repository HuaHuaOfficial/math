import DotsCharacterTest
import DotsPrimitiveDomain

/-! CP153. For an unramified complete coefficient DVR the actual
character-value ring is a DVR, with uniformizer ζ−1. -/
noncomputable section
namespace DotsCurve.Horizontal
open IsLocalRing PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] (h : Irreducible (2:O))

theorem generator_divides (n : ℕ) : specialize (two_mem h) n X ∣ 2 := by
  let e := specialize (two_mem h) n
  have hd : (X : PowerSeries O) ∣ (2 - test X n) := by
    rw [X_dvd_iff,test,map_sub,map_add,map_pow,map_add,constantCoeff_X,map_one,
      map_ofNat,add_zero,one_pow,one_add_one_eq_two,sub_self]
  have he : e (test X n) = 0 := (specialize_kernel (two_mem h) n _).mpr (dvd_refl _)
  simpa only [map_sub,map_ofNat,he,sub_zero] using map_dvd e hd

include h in
theorem value_ring (n : ℕ) :
    ∃ (_ : IsDomain (RootRing O n)) (_ : IsDiscreteValuationRing (RootRing O n)),
      IsLocalRing.maximalIdeal (RootRing O n) = Ideal.span {character O n - 1} := by
  let e := specialize (two_mem h) n
  have hs : Function.Surjective e := specialize_surj (two_mem h) n
  let hd := character_domain h n
  let hl := IsLocalRing.of_surjective' e hs
  let hn := isNoetherianRing_of_surjective _ _ e hs
  let he := IsLocalHom.of_surjective e hs
  have ht : e X ∣ 2 := generator_divides h n
  have htwo : (2:RootRing O n) ≠ 0 := by
    intro hz
    apply h.ne_zero
    apply AdjoinRoot.of.injective_of_monic_of_degree_pos (shift_monic O n) (shift_pos O n)
    rw [map_ofNat,map_zero]
    exact hz
  have hm : maximalIdeal (RootRing O n) = Ideal.span {e X} := by
    ext y
    obtain ⟨z,rfl⟩ := hs y
    rw [Ideal.mem_span_singleton]
    change ¬IsUnit (e z) ↔ _
    rw [isUnit_map_iff e,isUnit_iff_constantCoeff]
    constructor
    · intro hu
      have hz : constantCoeff z ∈ maximalIdeal O := hu
      rw [h.maximalIdeal_eq,Ideal.mem_span_singleton] at hz
      obtain ⟨a,ha⟩ := hz
      have hdiv : X ∣ z - 2*C a := by
        rw [X_dvd_iff,map_sub,map_mul,map_ofNat,constantCoeff_C,ha,sub_self]
      have hw := map_dvd e hdiv
      rw [map_sub,map_mul,map_ofNat] at hw
      simpa only [sub_add_cancel] using dvd_add hw (dvd_mul_of_dvd_left ht (e (C a)))
    intro hz hu
    have hx : IsUnit (e X) := isUnit_of_dvd_unit hz ((isUnit_iff_constantCoeff.mpr hu).map e)
    have hX := (isUnit_map_iff e X).mp hx
    rw [isUnit_iff_constantCoeff,constantCoeff_X] at hX
    exact not_isUnit_zero hX
  have hne : maximalIdeal (RootRing O n) ≠ ⊥ := by
    rw [hm,Ne,Ideal.span_singleton_eq_bot]
    exact fun h0 => htwo (eq_zero_of_zero_dvd (h0 ▸ ht))
  have hj : (maximalIdeal (RootRing O n)).IsPrincipal := ⟨⟨e X,hm⟩⟩
  have hi : IsDiscreteValuationRing (RootRing O n) :=
    ((IsDiscreteValuationRing.TFAE _ (isField_iff_maximalIdeal_eq.not.mpr hne)).out 5 1).mp hj
  refine ⟨hd,hi,?_⟩
  have hx : 1 + e X = character O n := by
    simpa only [map_add,map_one] using specialize_generator (two_mem h) n
  rw [←hx,add_sub_cancel_left]
  exact hm

end DotsCurve.Horizontal
#print axioms DotsCurve.Horizontal.generator_divides
#print axioms DotsCurve.Horizontal.value_ring
