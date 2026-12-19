import ReciprocalSums.DescentCohomology.CTFinite
import ReciprocalSums.LocalFields.OneLocal

/-!
# Probes for the original strict ramification condition

The set `outside` excludes elements of *every* old inertia group.
It is not enough just to enlarge it to the union of all inertia away
from a product of primes.  We prove, on the actual quadratic Galois
group and for additive characters, the needed implication by negating
a square root at the prime underneath a chosen absolute prime.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Wires
open ReciprocalSums.ResidualRepresentations ReciprocalSums.RayClassGroups ReciprocalSums.Frobenius ReciprocalSums.OnePlace
open NumberField Ideal IntermediateField
open ReciprocalSums.Selmer (Γ Ω)
open scoped Classical Pointwise Topology

theorem downstairs {Q : Ideal ZI} [Q.IsPrime] (hn : Q≠⊥) :
    ∃ p : ℕ, p.Prime ∧ (p:ZI)∈Q := by
  obtain ⟨z,hz,hz'⟩ : ∃ z : ℤ, z∈Q.under ℤ ∧ z≠0 := by
    by_contra! he
    exact (Ideal.under_ne_bot ℤ hn) (eq_bot_iff.mpr (fun z hz => he z hz))
  have h : (z.natAbs:ZI)∈Q := by
    rw [←Int.cast_natCast,Int.natCast_natAbs]
    have hv : algebraMap ℤ ZI z∈Q := hz
    have h' : (z:ZI)∈Q := by simpa using hv
    rcases le_total 0 z with h₀ | h₀
    · rwa [abs_of_nonneg h₀]
    rw [abs_of_nonpos h₀,Int.cast_neg]
    exact Q.neg_mem h'
  obtain ⟨p,hp,_,hm⟩ := prime_factor_in (Int.natAbs_ne_zero.mpr hz') h
  exact ⟨p,hp,hm⟩

theorem zero_prime {g : GI}
    (h : ∀ x : ZI, Ideal.Quotient.mk ⊥ (g • x)=Ideal.Quotient.mk ⊥ x) :
    g=1 := by
  have h' (x : ZI) : g • x=x := sub_eq_zero.mp (Ideal.Quotient.eq.mp (h x))
  apply AlgEquiv.ext
  intro x
  change g x=x
  let H := MulAction.stabilizer GI x
  have ho : IsOpen (H:Set GI) := stabilizer_isOpen_of_isIntegral (K:=ℚ) x
  obtain ⟨L,hL,hN,hg⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ AA (H:Set GI)).mp
    (ho.mem_nhds H.one_mem)
  let : NumberField L := NumberField.of_module_finite ℚ L
  have hm : x∈L := by
    rw [←InfiniteGalois.fixedField_fixingSubgroup L]
    exact (mem_fixedField_iff _ x).mpr fun τ hτ => hg hτ
  let y : L := ⟨x,hm⟩
  obtain ⟨a,b,_,he⟩ := IsFractionRing.div_surjective (𝓞 L) y
  have he' : ((a:L):AA)/((b:L):AA)=x := by
    have ht := congrArg (algebraMap L AA) he
    rw [map_div₀] at ht
    exact ht
  have hf (u : 𝓞 L) : g ((u:L):AA)=((u:L):AA) :=
    congrArg (fun y : ZI => (y:AA)) (h' (algebraMap (𝓞 L) ZI u))
  rw [←he',map_div₀,hf,hf]

variable {K : IntermediateField ℚ AA} {r d : ℕ}
    {δ : ZI} {ρ : Γ K →* K.fixingSubgroup} {S : Finset ℕ}
    {F : K →+* ℚ_[2]} {q : Γ K → ZMod 2}

def allowance (d : ℕ) (S : Finset ℕ) := d * ∏ p ∈ S, p

theorem allowance_ne (hd : d.Prime) (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2) :
    allowance d S ≠ 0 := mul_ne_zero hd.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero)

theorem Bit.off (hq : Bit (outside ρ r S) F q)
    (hρ : Function.Bijective ρ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2)
    (hδ : δ^2= -(d:ZI)) (hb : K.fixingSubgroup=base δ) :
    Bit (unram ρ r (allowance d S)) F q := by
  refine ⟨hq.1,?_,hq.2.2⟩
  intro τ ht
  obtain ⟨Q,hQ,hw,hg⟩ := ht
  have h₂ : (2:ZI)*(r:ZI) ∉ Q := fun hx => hw (Q.mul_mem_right _ hx)
  by_cases h : ∀ p ∈ S, ¬AtInertia p (ρ τ).val
  · exact hq.2.1 τ ⟨⟨Q,hQ,h₂,hg⟩,h⟩
  push Not at h
  obtain ⟨l,hl,hg'⟩ := h
  by_cases hz : Q=⊥
  · subst Q
    have hh : τ=1 := hρ.1 (by rw [map_one]; exact Subtype.ext (zero_prime hg))
    rw [hh,hq.1.one]
  obtain ⟨p,hp,hpq⟩ := downstairs hz
  have : CharP (ZI ⧸ Q) p := prime_char hp hpq
  have hm (n : ℕ) (he : p∣n) : (n:ZI)∈Q := by
    obtain ⟨k,rfl⟩ := he
    rw [Nat.cast_mul]
    exact Q.mul_mem_right _ hpq
  have hp₂ : ¬p∣2 := fun he => h₂ (Q.mul_mem_right _ (by simpa using hm 2 he))
  have hN : ¬p∣allowance d S := fun he => hw (Q.mul_mem_left _ (hm _ he))
  have hd : ¬p∣d := fun he => hN (dvd_mul_of_dvd_left he _)
  have hs : p∉S := fun he => hN (dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun i => i) he) _)
  obtain ⟨z,hz⟩ := ZI_pow (p:=2) (p:ZI)
  have hn : z ≠ -z := by
    intro hh
    have he : (2:ZI)*z=0 := by rw [two_mul];exact eq_neg_iff_add_eq_zero.mp hh
    have he' := (mul_eq_zero.mp he).resolve_left (by norm_num)
    apply (Nat.cast_ne_zero (R:=ZI)).mpr hp.ne_zero
    rw [←hz,he',zero_pow (by decide : 2 ≠ 0)]
  have fixed {g : GI} {k : ℕ} (hk : k ∈ S) (hkg : AtInertia k g) : g • z=z := by
    have hf : ¬k∣p := fun ha => hs ((Nat.prime_dvd_prime_iff_eq (hS k hk).1 hp).mp ha ▸ hk)
    exact hkg.rational (hS k hk).2 hf 1 hz
  have free (g : GI) (he : g • z= -z) : ∀ k ∈ S, ¬AtInertia k g :=
    fun k hk hi => hn ((fixed hk hi).symm.trans he)
  obtain ⟨g,hi,hf⟩ := inertia_at_flip hp hz Q
  have hb' : g ∈ K.fixingSubgroup := by
    rw [hb]
    have hI : AtInertia p g := ⟨Q,hQ,inferInstance,hi⟩
    change g • δ=δ
    exact hI.root hp₂ hd ⟨-δ,by rw [mul_neg,←sq,hδ,neg_neg]⟩
      (by rw [hδ,smul_neg,i_nat])
  obtain ⟨σ,he⟩ := hρ.2 ⟨g,hb'⟩
  have hs₁ : σ ∈ outside ρ r S := by
    unfold outside
    simp only [Set.mem_ofPred_eq]
    rw [he]
    exact ⟨⟨Q,hQ,h₂,hi⟩,free g hf⟩
  have hs₂ : σ*τ ∈ outside ρ r S := by
    unfold outside
    simp only [Set.mem_ofPred_eq]
    rw [map_mul,he]
    exact ⟨⟨Q,hQ,h₂,atInertia_mul Q hi hg⟩,free (g*(ρ τ).val) (by
      rw [mul_smul,fixed hl hg',hf])⟩
  have hv := hq.2.1 _ hs₂
  rwa [hq.1.2 σ (Subgroup.mem_top _) τ (Subgroup.mem_top _),hq.2.1 _ hs₁,zero_add] at hv

variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
  [Fact r.Prime] {i : AA ≃ₐ[K] Ω K} {f : 𝓞 K →+* ZMod r} {x : 𝓞 K}
  {n : ℕ} {α t ω : 𝓞 K} {g : GI}

theorem outside_probe (hd : d.Prime) (hm : d%16=7) (h7 : 7<d)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬p∣2)
    (hδ : t^2= -(d:𝓞 K)) (hw : 2*ω=1+t)
    (hb : K.fixingSubgroup=base (algebraMap (𝓞 K) ZI t))
    (he : Intertwines i ρ) (hρ : Continuous ρ) (F : K →+* ℚ_[2])
    (hx : ReciprocalSums.Primary.PrimeAt (algebraMap (𝓞 K) ZI) t α n S g f x) :
    ∃ a : Tag K (allowance d S) → Γ K, Detect (outside ρ r S) F a := by
  have ho : IsOpen (K.fixingSubgroup : Set GI) := by rw [hb];exact base_open _
  have hz : (algebraMap (𝓞 K) ZI t)^2= -(d:ZI) := by rw [←map_pow,hδ,map_neg,map_natCast]
  obtain ⟨a,ha⟩ := uniform (N:=allowance d S) ho he hρ
    (ReciprocalSums.Arithmetic.Scalar.any_embedding hd hm h7 hδ hw F).1 hx.odd hx.principal hx.norm
  exact ⟨a,fun _ hq => ha _ (hq.off he.bijective hS hz hb)⟩

end ReciprocalSums.DescentCohomology.Wires
