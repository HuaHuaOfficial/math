import ReciprocalSums.RayClassGroups.Step
import ReciprocalSums.RayClassGroups.Seed
import ReciprocalSums.RayClassGroups.Orient

/-!
# The one-prime tower at every permitted precision
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField Ideal IntermediateField
open ReciprocalSums.QuadraticOrders ReciprocalSums.TameSymbols IsDedekindDomain
open scoped Classical Pointwise
variable {K : IntermediateField ℚ AA} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {n r d : ℕ} [hr : Fact r.Prime] {δ ω α π : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI}

set_option maxHeartbeats 600000 in
theorem one_prime_tower (hK : Module.finrank ℚ K=2)
    (hp : d.Prime) (hm : d%8=7) (hd : 4<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=base (algebraMap (𝓞 K) ZI δ))
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f π) :
    ∃ s : K.fixingSubgroup, AtInertia r s.val ∧
      (∀ c : GI, c∉K.fixingSubgroup → Off (algebraMap (𝓞 K) ZI π) (c*s.val*c⁻¹)) ∧
      ∀ n : ℕ, 0<n → 2^(n+1)∣r-1 → ∃ φ : K.fixingSubgroup →* Digit n,
        Continuous φ ∧ φ s=Multiplicative.ofAdd 1 ∧
          Supported (algebraMap (𝓞 K) ZI π) φ := by
  let e := algebraMap (𝓞 K) ZI
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) (e π)
  obtain ⟨g,hg,hi,hz',hoff⟩ := oriented_generator hp hm hδ h hz
  let s : K.fixingSubgroup := ⟨g,by rw [hb];exact hg⟩
  refine ⟨s,hi,fun c hc => hoff c (by rwa [←hb]),?_⟩
  have hn : z≠0 := by
    intro h0
    have hf := generator_ne (P:=place f) h.principal
    exact (map_ne_zero_iff e (FaithfulSMul.algebraMap_injective (𝓞 K) ZI)).mpr hf
      (by rw [←hz,h0,zero_pow (by decide : 2≠0)])
  have hπ : (8:ZI)∣e π-1 := by
    simpa only [map_ofNat,map_sub,map_one] using map_dvd e h.primary

  have hfix (x : K.fixingSubgroup) : x.val • e π=e π :=
    RingOfIntegers.ext ((IntermediateField.mem_fixingSubgroup_iff K _).mp
      x.property _ (π:K).property)
  obtain ⟨ψ,hψ,hval,hu,_⟩ := primary_seed (s:=s) hπ hz hn hfix hz'
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _ hdiv
    by_cases hzero : n=0
    · subst n
      exact ⟨ψ,hψ,hval,hu⟩
    obtain ⟨φ,hφ,hs,hp'⟩ :=
      ih (Nat.pos_of_ne_zero hzero) (dvd_trans (pow_dvd_pow 2 (Nat.le_succ _)) hdiv)
    exact raise_at hK hp hm hd hδ hw hb h (Nat.pos_of_ne_zero hzero) hdiv hφ hs hp'

end ReciprocalSums.RayClassGroups
