import ReciprocalSums.RayClassGroups.Joint

/-!
# First bit of every nontrivial tame anticyclotomic quotient

This includes order two. Only its first coefficient and a genuine
finite fixed field of definition are used.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols Ideal PowerSeries
open ReciprocalSums.EllipticCurves.Tower
open scoped Classical Pointwise

variable {K : IntermediateField ℚ AA} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {n r d : ℕ} [hr : Fact r.Prime] {δ ω α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI} {s : K.fixingSubgroup}
    {χ : K.fixingSubgroup →* Digit n} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}

theorem Signed.linear (hχ : Signed r s χ)
    (ho : IsOpen (K.fixingSubgroup:Set GI)) (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (hn : 0<n) {κ : Quad K} (hκ : Cuts (r:K) κ) :
    ∀ σ, digit 1 (series (χ.comp ρ)) σ=bits κ σ := by
  have hsurj : Function.Surjective (χ.comp ρ) := hχ.onto.comp he.bijective.2
  have hc : Continuous (χ.comp ρ) := hχ.1.comp hρ
  obtain ⟨t,ht⟩ := extends_bar (K:=K) (A:=𝓞 K)
  have hsq := fun σ => even_anti hn (ξ:=χ.comp ρ) (x:=σ) (y:=resGal t σ)
    (he.bar hχ hd hδ ht σ)
  have hne := nonzero_anti hn hsurj
  obtain ⟨L,hL,hNL,hKL,_,_,hun,hf⟩ := hχ.field ho he h
  have hp1 : ∀ σ, digit 1 (series (χ.comp ρ)) (resGal (algebraMap K L) σ)=0 :=
    fun σ => by rw [digit,hf,coeff_one];simp
  have hp := action_to hc (one_lt_pow₀ (by decide : 1<(2:ℕ)) hn.ne')
  have hq : CharOn ⊤ (digit 1 (series (χ.comp ρ))) := by
    refine ⟨(hp.2 1 le_rfl).1,?_⟩
    intro σ _ τ _
    unfold digit
    rw [(hp.2 1 le_rfl).2,mul1,hp.1,hp.1,one_mul,mul_one,add_comm]
  have hs1 := unramified_support hun.away hp1
  have h2 := ram_two hd (by omega) hδ hw h.mod8 hun
  have hv := ram_vanish hd hd7 hδ hw h.odd h.principal h.primary h.conjugate hun h2 hq hp1
  obtain ⟨_,F,_⟩ := ReciprocalSums.Arithmetic.Scalar.scalar_iso K hd hm hd7 hδ hw
  obtain ⟨G,hfg⟩ := conjugate_exists (𝓞 K) F
  exact linear_rational hd hm hd7 hδ hw h.odd h.principal h.norm h.primary h.conjugate hfg hq
    hs1 (fun σ _ => hv F σ) (fun σ _ => hv G σ) ht hsq hne hκ


def relations (H : Subgroup GI) (r : ℕ) : Set H :=
  {z | Off (r:ZI) z.val ∨ ∃ u : GI, u∉H ∧ ∃ x y : H, y.val=u*x.val*u⁻¹ ∧ z=x*y}

omit hr in
theorem Signed.kills {H : Subgroup GI} {s : H} {χ : H →* Digit n} (hχ : Signed r s χ) :
    ∀ x ∈ relations H r, χ x=1 := by
  rintro x (hx|⟨u,hu,a,b,hb,rfl⟩)
  · exact hχ.2.2.1 x hx
  rw [map_mul,hχ.2.2.2 u hu a b hb,mul_inv_cancel]

theorem Signed.test (hχ : Signed r s χ)
    (ho : IsOpen (K.fixingSubgroup:Set GI)) (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (hn : 0<n) : TestAt (relations K.fixingSubgroup r) s := by
  intro ψ hψ hu hs
  by_contra hne
  obtain ⟨a,ha⟩ : ∃ a, ψ a≠1 := by
    by_contra! h
    exact hne (MonoidHom.ext h)
  have hy : Signed (n:=1) r a ψ := by
    refine ⟨hψ,bit_eq ha,fun z hz => hu z (Or.inl hz),?_⟩
    intro u hup v w hvw
    have ht := hu (v*w) (Or.inr ⟨u,hup,v,w,hvw,rfl⟩)
    rw [map_mul] at ht
    exact (inv_eq_of_mul_eq_one_right ht).symm
  obtain ⟨κ,hκ⟩ := cuts_exists (Nat.cast_ne_zero.mpr hr.out.ne_zero : (r:K)≠0)
  obtain ⟨σ,hσ⟩ := he.bijective.2 s
  have h₁ := hχ.linear ho he hρ hd hm hd7 hδ hw h hn hκ σ
  have h₂ := hy.linear ho he hρ hd hm hd7 hδ hw h (by decide) hκ σ
  have eq := h₁.trans h₂.symm
  rw [linear_digit hn,linear_digit (show 0<1 by decide),MonoidHom.comp_apply,MonoidHom.comp_apply,
    hσ,hχ.2.1,hs,show (Multiplicative.ofAdd (1:ZMod (2^n))).toAdd=1 from rfl,
    show (1:Bit).toAdd=0 from rfl,map_one,map_zero] at eq
  exact one_ne_zero eq

end ReciprocalSums.RayClassGroups
