import ReciprocalSums.RayClassGroups.Finite
import ReciprocalSums.Ramification.Finite

/-!
# A nonvanishing residue ratio for elements of the absolute closure

Apply the finite Dedekind-domain calculation to a numerator and a
denominator in a finite normal field. Neither must be a local unit.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace NumberField IntermediateField
open scoped Classical Pointwise

variable {k : Type} [Field k] {ρ : ZI →+* k} {g : GI}

def UnitRatio (ρ : ZI →+* k) (g : GI) (x : AA) : Prop :=
  ∃ a b : ZI, ρ a≠0 ∧ ρ b≠0 ∧ (a:AA)*g x=(b:AA)*x

theorem UnitRatio.div {x y : AA} (hx : UnitRatio ρ g x) (hy : UnitRatio ρ g y)
    (hyn : y≠0) : UnitRatio ρ g (x/y) := by
  obtain ⟨a,b,ha,hb,he⟩ := hx
  obtain ⟨c,d,hc,hd,hf⟩ := hy
  refine ⟨a*d,b*c,by rw [map_mul];exact mul_ne_zero ha hd,
    by rw [map_mul];exact mul_ne_zero hb hc,?_⟩
  have hg : g y≠0 := (map_ne_zero_iff g g.injective).mpr hyn
  rw [map_div₀]
  change (a:AA)*d*(g x/g y)=(b:AA)*c*(x/y)
  rw [←mul_div_assoc,←mul_div_assoc,div_eq_div_iff hg hyn]
  linear_combination (d:AA)*y*he - (b:AA)*x*hf

theorem finite_unit_ratio (hf : ∀ u, ρ u≠0 → ρ (g • u)≠0)
    (L : IntermediateField ℚ AA) [FiniteDimensional ℚ L] [Normal ℚ L]
    [NumberField L] (x : 𝓞 L) (hx : x≠0) :
    UnitRatio ρ g ((x:L):AA) := by
  let e := algebraMap (𝓞 L) ZI
  let τ := AlgEquiv.restrictNormalHom L g
  let f := (sigmaInt τ).toRingHom
  have hc (u : 𝓞 L) : ρ (e u)≠0 → ρ (e (f u))≠0 := by
    rw [show e (f u)=g • e u from restrict_integer L g u]
    exact hf _
  obtain ⟨j,hj⟩ := ReciprocalSums.TameRamification.periodic_int τ x
  obtain ⟨a,ha,b,c,hb,he,hh⟩ :=
    ReciprocalSums.TameRamification.ratio_exists (ρ:=ρ.comp e) (f:=f) hc hx hj
  refine ⟨e b,e c,hb,(hh.trans_ne (mul_ne_zero ha hb)),?_⟩
  have h := congrArg e he
  rw [map_mul,map_mul,show e (f x)=g • e x from restrict_integer L g x] at h
  exact congrArg (fun u : ZI => (u:AA)) h

theorem unit_ratio (hf : ∀ u, ρ u≠0 → ρ (g • u)≠0)
    {x : AA} (hx : x≠0) : UnitRatio ρ g x := by
  let H := MulAction.stabilizer GI x
  have ho : IsOpen (H:Set GI) := stabilizer_isOpen_of_isIntegral (K:=ℚ) x
  obtain ⟨L,hL,hN,hg⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ AA (H:Set GI)).mp
    (ho.mem_nhds H.one_mem)
  let : NumberField L := NumberField.of_module_finite ℚ L
  have hm : x∈L := by
    rw [←InfiniteGalois.fixedField_fixingSubgroup L]
    exact (mem_fixedField_iff _ x).mpr fun τ hτ => hg hτ
  let y : L := ⟨x,hm⟩
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 L) y
  have he' : ((a:L):AA)/((b:L):AA)=x := by
    have ht := congrArg (algebraMap L AA) he
    rw [map_div₀] at ht
    exact ht
  have ha : a≠0 := by
    intro h
    apply hx
    rw [←he',h]
    simp
  have hb' := nonZeroDivisors.ne_zero hb
  have hn : ((b:L):AA)≠0 :=
    (map_ne_zero_iff _ (algebraMap L AA).injective).mpr
      ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hb')
  rw [←he']
  exact (finite_unit_ratio hf L a ha).div (finite_unit_ratio hf L b hb') hn

theorem equal_signs (hf : ∀ u, ρ u≠0 → ρ (g • u)≠0)
    {s : GI} (hs : ∀ u, ρ (s • u)=ρ u) {x : AA} (hx : x≠0)
    {r t : ZI} (hr : s x=(r:AA)*x) (ht : s (g x)=(t:AA)*g x) : ρ r=ρ t := by
  obtain ⟨a,b,ha,hb,he⟩ := unit_ratio (ρ:=ρ) hf hx
  have he' : (s • b)*r*a=(s • a)*t*b := by
    apply RingOfIntegers.ext
    apply mul_right_cancel₀ hx
    have e := congrArg s he
    rw [map_mul,map_mul,hr,ht] at e
    change s (b:AA)*r*a*x=s (a:AA)*t*b*x
    linear_combination s (a:AA)*(t:AA)*he-(a:AA)*e
  have h := congrArg ρ he'
  rw [map_mul,map_mul,map_mul,map_mul,hs,hs] at h
  exact mul_right_cancel₀ (mul_ne_zero ha hb) (by linear_combination h)

end ReciprocalSums.RayClassGroups
