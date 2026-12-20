import ReciprocalSums.RayClassGroups.Full
import ReciprocalSums.RayClassGroups.Bound
import ReciprocalSums.LocalFields.OneJoint

/-!
# The full tame part and the independent dyadic direction

Every modulus dividing the two-part of r−1 is allowed. A single
oriented inertia element works throughout. At the chosen dyadic
quotient and this tame quotient the joint map is surjective.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField Ideal IntermediateField
open ReciprocalSums.QuadraticOrders ReciprocalSums.TameSymbols
open scoped Classical Pointwise
variable {K : IntermediateField ℚ AA} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r d : ℕ} [hr : Fact r.Prime] {δ ω α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI}

theorem full_anticyclotomic (hK : Module.finrank ℚ K=2)
    (hp : d.Prime) (hm : d%8=7) (hd : 4<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (hb : K.fixingSubgroup=base (algebraMap (𝓞 K) ZI δ))
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x) :
    ∃ s : K.fixingSubgroup, AtInertia r s.val ∧ ∀ n : ℕ, 0<n → 2^n∣r-1 →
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
  cases n with
  | zero => omega
  | succ n =>
    by_cases hh : n=0
    · subst n
      obtain ⟨φ,hφ,hval,hu⟩ := hχ 1 (by decide) (by have := h.mod8;norm_num;omega)
      have hy := signed_of_supported hc' hc₂ h₂ (principal_divides h.norm)
        (ho c hc') hφ hval hu
      exact ⟨_,hy,hy.onto⟩
    have hn' := Nat.pos_of_ne_zero hh
    obtain ⟨φ,hφ,hval,hu⟩ := hχ n hn' hdiv
    have hOpen : IsOpen (K.fixingSubgroup:Set GI) := by rw [hb];exact base_open _
    obtain ⟨ψ,hψ⟩ := full_digit hc' hc₂ h₂ hOpen h.mod8 hdiv hn'
      (principal_divides h.norm) (ho c hc') hφ hval hu
    exact ⟨ψ,hψ,hψ.onto⟩

variable {H : Subgroup GI} {a : H} {n : ℕ} {χ : H →* Digit n} {θ : H →* ReciprocalSums.OnePlace.Dyadic}

theorem Signed.joint (hχ : Signed r a χ) (hr8 : r%8=1)
    (ha : AtInertia r a.val) (hθ : Visible H S θ) :
    Function.Surjective (fun g : H => (θ g,χ g)) := by
  have hr' : ¬r∣2 := by
    have := hr.out.one_lt
    intro hh
    have := Nat.le_of_dvd (by decide : 0<2) hh
    omega
  have h : θ a=1 := hθ.2.2.2.1 _ ⟨a.property,r,hr.out,hr',ha⟩
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := hθ.2.1 x
  obtain ⟨k,hk⟩ := digit_spans hχ.2.1 ((χ u)⁻¹*y)
  refine ⟨u*a^k,Prod.ext ?_ ?_⟩
  · change θ (u*a^k)=x
    rw [map_mul,map_pow,h,one_pow,mul_one,hu]
  change χ (u*a^k)=y
  rw [map_mul,hk,mul_inv_cancel_left]

end ReciprocalSums.RayClassGroups
