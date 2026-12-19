import ReciprocalSums.RayClassGroups.Tower
import ReciprocalSums.LocalFields.OneAnti

/-!
# Actual tame anticyclotomic characters

The same oriented absolute inertia element maps to 1 in the additive
cyclic target at every permitted precision. The inverse relation holds for
every lift of the nontrivial automorphism of the quadratic field.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField Ideal IntermediateField
open ReciprocalSums.QuadraticOrders ReciprocalSums.TameSymbols
open scoped Classical Pointwise
variable {H : Subgroup GI} {π : ZI} {g c : GI} {n r k : ℕ}

def Signed (r : ℕ) (s : H) (χ : H →* Digit n) : Prop :=
  Continuous χ ∧ χ s=Multiplicative.ofAdd 1 ∧ Supported (r:ZI) χ ∧
  ∀ u : GI, u∉H → ∀ x y : H, y.val=u*x.val*u⁻¹ → χ y=(χ x)⁻¹

theorem Off.conj_nat (h : Off (r:ZI) g) (u : GI) : Off (r:ZI) (u*g*u⁻¹) := by
  obtain ⟨Q,hQ,hn,he⟩ := h
  refine ⟨u • Q,inferInstance,?_,InQ.conj he u⟩
  rwa [mem_pointwise_smul_iff_inv_smul_mem,i_nat]

theorem Off.divisor (h : Off (r:ZI) g) (hπ : π∣(r:ZI)^k) : Off π g := by
  obtain ⟨Q,hQ,hn,he⟩ := h
  exact ⟨Q,hQ,fun ht => hn (hQ.mem_of_pow_mem _ (Q.mem_of_dvd hπ ht)),he⟩

theorem signed_of_supported [H.Normal] (hc : c∉H) (hc₂ : c^2=1)
    (h₂ : ∀ g : GI, g∉H → c*g∈H) (hπ : π∣(r:ZI)^k)
    {s : H} (hs : Off π (c*s.val*c⁻¹))
    {φ : H →* Digit n} (hφ : Continuous φ) (hval : φ s=Multiplicative.ofAdd 1)
    (h : Supported π φ) : Signed r s (anti c φ) := by
  refine ⟨anti_continuous _ hφ,?_,?_,?_⟩
  · rw [anti_apply,hval,h (adj H c s) hs,div_one]
  · intro x hx
    rw [anti_apply,h x (hx.divisor hπ),h (adj H c x) ((hx.conj_nat c).divisor hπ),div_one]
  intro u hu x y hy
  have he : y=adj H u x := Subtype.ext hy
  rw [he,anti_outer hc hc₂ h₂ hu]

theorem Signed.onto {s : H} {χ : H →* Digit n} (h : Signed r s χ) :
    Function.Surjective χ := by
  intro x
  obtain ⟨j,hj⟩ := digit_spans h.2.1 x
  exact ⟨_,hj⟩

variable {K : IntermediateField ℚ AA} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {d : ℕ} [hr : Fact r.Prime] {δ ω α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI}

theorem tame_anticyclotomic (hK : Module.finrank ℚ K=2)
    (hp : d.Prime) (hm : d%8=7) (hd : 4<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=base (algebraMap (𝓞 K) ZI δ))
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x) :
    ∃ s : K.fixingSubgroup, AtInertia r s.val ∧ ∀ n : ℕ, 0<n → 2^(n+1)∣r-1 →
      ∃ χ : K.fixingSubgroup →* Digit n, Signed r s χ ∧ Function.Surjective χ := by
  obtain ⟨s,hs,ho,hχ⟩ := one_prime_tower hK hp hm hd hδ hw hb h
  have hr' : (algebraMap (𝓞 K) ZI δ)^2= -(d:ZI) := by
    rw [←map_pow,hδ,map_neg,map_natCast]
  obtain ⟨i,hi⟩ := ZI_pow (p:=2) (-1)
  obtain ⟨c,hc,hc₂,_⟩ := outer_conjugator hp hr' hi
  let : K.fixingSubgroup.Normal := by rw [hb];exact base_normal hr'
  have hc' : c∉K.fixingSubgroup := by rw [hb];exact hc
  have h₂ : ∀ g : GI, g∉K.fixingSubgroup → c*g∈K.fixingSubgroup := by
    rw [hb]
    exact fun g hG => outside_mul hr' hc hG
  refine ⟨s,hs,fun n hn hdiv => ?_⟩
  obtain ⟨φ,hφ,hval,hu⟩ := hχ n hn hdiv
  have hy := signed_of_supported hc' hc₂ h₂ (principal_divides h.norm)
    (ho c hc') hφ hval hu
  exact ⟨_,hy,hy.onto⟩

end ReciprocalSums.RayClassGroups
