import ReciprocalSums.RayClassGroups.Field

/-!
# Scalar precision bound for the constructed anticyclotomic characters

The linear digit is the rational radical, and the second digit at either
dyadic place is the unramified nontrivial quadratic class. The field on
which the action dies is produced internally.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols Ideal PowerSeries
open scoped Classical Pointwise

def ScalarBound {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {r n : ℕ} [Fact r.Prime] (f : 𝓞 K →+* ZMod r) (ξ : Γ K →* Digit n) : Prop :=
  Continuous ξ ∧ Function.Surjective ξ ∧
  (∀ t : K →+* K, ExtendsBar (𝓞 K) t → ∀ σ : Γ K, ξ (resGal t σ)=(ξ σ)⁻¹) ∧
  (∀ j, j<2^n → ActTo j (series ξ)) ∧
  (∃ κ : Quad K, Cuts (r:K) κ ∧ ∀ σ, coeff 1 (series ξ σ)=bits κ σ) ∧
  ∀ F : K →+* ℚ_[2], Nat.card (tameStrict f F)=4 ∧ DyadicAction (series ξ) F ∧
    ∀ j, j+3<2^n → ∀ (c : Γ K → PS) (b : PS), CocTo (j+3) (series ξ) c →
    (∀ σ, ∀ i ≤ j+1, coeff i (c (resGal F σ))=coeff i ((series ξ (resGal F σ)-1)*b)) →
    ∀ (M : Type) [Field M] [NumberField M] [Algebra K M],
      UnramifiedAway f M → FactorsTo (j+3) (algebraMap K M) c →
      ∀ σ, X^(j+1)∣c σ-(series ξ σ-1)*b

variable {K : IntermediateField ℚ AA} [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {n r d : ℕ} [hr : Fact r.Prime] {δ ω α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI} {s : K.fixingSubgroup}
    {χ : K.fixingSubgroup →* Digit n} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}

theorem Signed.scalar_bound (hχ : Signed r s χ)
    (ho : IsOpen (K.fixingSubgroup:Set GI)) (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hd : d.Prime) (hm : d%16=7) (hd7 : 7<d)
    (hδ : δ^2= -(d:𝓞 K)) (hw : 2*ω=1+δ)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (hs : 4<2^n) : ScalarBound f (χ.comp ρ) := by
  have hn : 0<n := Nat.pos_of_ne_zero (by intro he';rw [he',pow_zero] at hs;omega)
  have hsurj : Function.Surjective (χ.comp ρ) := hχ.onto.comp he.bijective.2
  have hc : Continuous (χ.comp ρ) := hχ.1.comp hρ
  obtain ⟨t,ht⟩ := extends_bar (K:=K) (A:=𝓞 K)
  have hsq := fun σ => even_anti hn (ξ:=χ.comp ρ) (x:=σ) (y:=resGal t σ)
    (he.bar hχ hd hδ ht σ)
  have hne := nonzero_anti hn hsurj
  obtain ⟨L,hL,hNL,hKL,_,_,hun,hf⟩ := hχ.field ho he h
  have hpL : ∀ σ, ∀ j ≤ 2,
      coeff j (series (χ.comp ρ) (resGal (algebraMap K L) σ))=coeff j 1 :=
    fun σ j _ => by rw [hf]
  obtain ⟨κ,hκ⟩ := cuts_exists (Nat.cast_ne_zero.mpr hr.out.ne_zero : (r:K)≠0)
  obtain ⟨_,F,_⟩ := ReciprocalSums.Arithmetic.Scalar.scalar_iso K hd hm hd7 hδ hw
  obtain ⟨G,hfg⟩ := conjugate_exists (𝓞 K) F
  obtain ⟨hlin,hdy⟩ := tame_digits_of_field hd hm hd7 hδ hw h.mod8 h.odd h.principal
    h.norm h.primary h.conjugate hfg h.two_root (action_to hc hs) ht hsq hne hun hpL hκ
  refine ⟨hc,hsurj,fun t ht => he.bar hχ hd hδ ht,fun _ => action_to hc,⟨κ,hκ,hlin⟩,?_⟩
  intro E
  refine ⟨strict_card hd hm hd7 hδ hw h.odd h.principal h.primary h.conjugate E,hdy E,?_⟩
  intro j hj c b hC hb M _ _ _ hM hfM
  exact field_bound hd hm hd7 hδ hw h (action_to hc (max_lt hs hj)) ht hsq hne hun hpL
    hC hb hM hfM

end ReciprocalSums.RayClassGroups
