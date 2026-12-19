import ReciprocalSums.RayClassGroups.Stable
import ReciprocalSums.RayClassGroups.Double
import ReciprocalSums.QuadraticOrders.At
import ReciprocalSums.LocalFields.OneReal

/-!
# The induction step at the actual selected prime

The input is a genuine level-n homomorphism of the absolute stabilizer.
The output has twice the order, with no additional prime in its support.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField Ideal IntermediateField
open ReciprocalSums.QuadraticOrders ReciprocalSums.TameSymbols IsDedekindDomain
open scoped Classical Pointwise
variable {K : IntermediateField ℚ AA} [NumberField K]
    [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {n r d : ℕ} [hr : Fact r.Prime] {δ ω α π : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI}

omit [NumberField K] hr in
theorem principal_divides {h : ℕ} (hN : Algebra.norm ℤ π=(r:ℤ)^h) :
    algebraMap (𝓞 K) ZI π ∣ (r:ZI)^h := by
  refine ⟨algebraMap (𝓞 K) ZI (bar (𝓞 K) π),?_⟩
  rw [←map_mul,norm_bar,hN,Int.cast_pow,Int.cast_natCast,map_pow,map_natCast]

variable {s : K.fixingSubgroup} {φ : K.fixingSubgroup →* Digit n}

set_option maxHeartbeats 1000000 in
theorem raise_at (hK : Module.finrank ℚ K=2)
    (hp : d.Prime) (hm : d%8=7) (hd : 4<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=base (algebraMap (𝓞 K) ZI δ))
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f π)
    (hn : 0<n) (hdiv : 2^(n+1+1)∣r-1)
    (hφ : Continuous φ) (hs : φ s=Multiplicative.ofAdd 1)
    (hoff : Supported (algebraMap (𝓞 K) ZI π) φ) :
    ∃ ψ : K.fixingSubgroup →* Digit (n+1), Continuous ψ ∧ ψ s=Multiplicative.ofAdd 1 ∧
      Supported (algebraMap (𝓞 K) ZI π) ψ := by
  let e := algebraMap (𝓞 K) ZI
  have hr' : (e δ)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  have hw' : 2*e ω=1+e δ := by
    rw [show (2:ZI)=e 2 from (map_ofNat _ _).symm,←map_mul,hw,map_add,map_one]
  have ha : (2:ZI)∣e ω*(1-e ω) := by
    simpa only [map_ofNat,map_mul,map_sub,map_one] using map_dvd e (omega_even hm hδ hw)
  have ho : IsOpen (K.fixingSubgroup:Set GI) := by rw [hb];exact base_open _

  obtain ⟨L,hL,hle,hχ⟩ := character_field ho hφ
  let : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : IsScalarTower K L AA := IsScalarTower.of_algebraMap_eq' rfl
  let : IsGalois K L := relative_galois hle hχ
  let : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hg := finite_generator hχ hs
  have hdim := finite_degree hχ hs
  let : IsCyclic Gal(L/K) := ⟨⟨finite_res L s,hg⟩⟩
  have hun : ∀ v : HeightOneSpectrum (𝓞 K), v≠place f →
      Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal :=
    unramified_elsewhere (R:=place f) (π:=π)
      (fun g hG hv => (hχ ⟨g,hG⟩).mp (hoff ⟨g,hG⟩ hv)) h.principal
  have h2 := ram_two (L:=L) (f:=f) hp hm hδ hw h.mod8 (fun v hv _ => hun v hv)
  obtain ⟨θ,v,j,hθ,hj,he,hv⟩ :=
    step_radical (R:=place f) (π:=π) hg hK hdim hp hd hδ hw hun h.principal
  have hπ : (2:𝓞 L)∣algebraMap (𝓞 K) (𝓞 L) π-1 := by
    have hπ₀ : (2:𝓞 K)∣π-1 :=
      dvd_trans (show (2:𝓞 K)∣8 from ⟨4,by norm_num⟩) h.primary
    simpa only [map_ofNat,map_sub,map_one] using map_dvd (algebraMap (𝓞 K) (𝓞 L)) hπ₀
  obtain ⟨a,u,b,h₀,hb',hu,hN⟩ := normal_radical h2 hπ hθ hj he hv
  have had := dyadic_idempotent h2 hr' hw' ha
    (a:=a) (fun g hG => absolute_residue h2 hg hu g (by rw [hb];exact hG))
  let E := algebraMap (𝓞 L) ZI
  have h₀' : 1+2*E a≠0 := by
    simpa only [map_add,map_one,map_mul,map_ofNat] using
      (map_ne_zero_iff E (FaithfulSMul.algebraMap_injective (𝓞 L) ZI)).mpr h₀

  have hb'' : 1+2*E a ∣ (e π)^b := by
    simpa only [map_add,map_one,map_mul,map_ofNat,map_pow,e,E,
      ←IsScalarTower.algebraMap_apply] using map_dvd E hb'
  have hu' : (E u.val)^2*(s.val • (1+2*E a))=1+2*E a := by
    have hh := congrArg E hu
    rw [map_mul,map_pow,finite_res_integer] at hh
    simpa only [map_add,map_one,map_mul,map_ofNat,E] using hh
  have ht := norm_turn hg hN
  rw [hdim] at ht
  have hf (x : K.fixingSubgroup) (hx : φ x=1) (t : 𝓞 L) : x.val • E t=E t :=
    RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff L _).mp
      ((hχ x).mp hx) _ (t:L).property)
  obtain ⟨i,hi⟩ := ZI_pow (p:=2) (-1)
  obtain ⟨c,hc,hc₂,hci⟩ := outer_conjugator hp hr' hi
  let : K.fixingSubgroup.Normal := by rw [hb];exact base_normal hr'
  have hc' : c∉K.fixingSubgroup := by rw [hb];exact hc
  have htwo : ∀ g : GI, g∉K.fixingSubgroup → c*g∈K.fixingSubgroup := by
    rw [hb]
    exact fun g hG => outside_mul hr' hc hG
  have heven : Even (2^n:ℕ) := even_iff_two_dvd.mpr (dvd_pow_self _ hn.ne')
  exact double_supported h.mod8 hdiv hi hci hc' hc₂ htwo ho (principal_divides h.norm)
    hφ hs hoff (by simpa only [map_ofNat,map_mul,map_sub,map_one] using map_dvd E had)
    h₀' hb'' (u.isUnit.map E).ne_zero hu' (fun x hx => ⟨hf x hx a,hf x hx u.val⟩) ht heven

end ReciprocalSums.RayClassGroups
