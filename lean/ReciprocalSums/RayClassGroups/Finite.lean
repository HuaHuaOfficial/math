import ReciprocalSums.RayClassGroups.Fixed

/-!
# The finite field supporting an inertia-trivial cochain

No auxiliary number field or factorization is assumed. The field can
depend on the requested coefficient precision.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.RayClassGroups
open ReciprocalSums.Frobenius ReciprocalSums.OnePlace ReciprocalSums.Primary NumberField IntermediateField
open ReciprocalSums.Selmer ReciprocalSums.TameSymbols Ideal PowerSeries
open scoped Classical Pointwise

variable {K : IntermediateField ℚ AA}
def TrivialAway (ρ : Γ K →* K.fixingSubgroup) (r j : ℕ) (c : Γ K → PS) : Prop :=
  ∀ τ : Γ K, Off (2*(r:ZI)) (ρ τ).val → ∀ i ≤ j, coeff i (c τ)=0

variable [NumberField K] [Algebra.IsQuadraticExtension ℤ (𝓞 K)]
    {n r j : ℕ} [hr : Fact r.Prime] {δ α x : 𝓞 K}
    {f : 𝓞 K →+* ZMod r} {S : Finset ℕ} {γ : GI} {s : K.fixingSubgroup}
    {χ : K.fixingSubgroup →* Digit n} {i : AA ≃ₐ[K] Ω K} {ρ : Γ K →* K.fixingSubgroup}
    {c : Γ K → PS}

theorem Signed.cochain_field (hχ : Signed r s χ)
    (ho : IsOpen (K.fixingSubgroup:Set GI)) (he : Intertwines i ρ) (hρ : Continuous ρ)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (hc : CocTo j (series (χ.comp ρ)) c) (hu : TrivialAway ρ r j c) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L),
      IsGalois K L ∧ UnramifiedAway f L ∧ FactorsTo j (algebraMap K L) c := by
  have hv := periods_normal hc
  have hv' := periods_open (ξ:=χ.comp ρ) (hχ.1.comp hρ) hc
  obtain ⟨L,hL,hle,hf⟩ := open_field ho (he.open_image hρ hv')
  let : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : IsScalarTower K L AA := IsScalarTower.of_algebraMap_eq' rfl
  let : IsGalois K L := normal_galois (he.normal_image hv) hle hf
  let : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  refine ⟨L,inferInstance,hL,inferInstance,inferInstance,?_,?_⟩
  · intro v hv
    refine unramified_off (π:=2*(r:𝓞 K)) ?_ ?_
    · intro g hg hoff
      apply (hf ⟨g,hg⟩).mp
      rw [map_mul,map_natCast,map_ofNat] at hoff
      obtain ⟨τ,hτ⟩ := he.bijective.2 ⟨g,hg⟩
      have ht : Off (2*(r:ZI)) (ρ τ).val := by rw [hτ];exact hoff
      refine ⟨τ,period_of_zero hc ?_ (hu τ ht),hτ⟩
      apply hχ.2.2.1
      obtain ⟨Q,hQ,hn,hg'⟩ := ht
      exact ⟨Q,hQ,fun hm => hn (Q.mul_mem_left _ hm),hg'⟩
    intro hm
    apply hv
    rcases v.isPrime.mem_or_mem hm with h2 | hr'
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h2)
    by_cases h' : v=place f
    · exact Set.mem_insert_iff.mpr (Or.inl h')
    by_cases h'' : v=place (f.comp (bar (𝓞 K)))
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl h''))
    exact (only_places h.odd h.principal h.norm v h' h'' hr').elim
  intro τ
  exact he.factor_normal (L:=L) hv (fun g => (hf g).mpr) τ


theorem Signed.inertia_bound (hχ : Signed r s χ)
    (ho : IsOpen (K.fixingSubgroup:Set GI)) (he : Intertwines i ρ) (hρ : Continuous ρ)
    (h : PrimeAt (algebraMap (𝓞 K) ZI) δ α
      (Fintype.card (ClassGroup (𝓞 K))) S γ f x)
    (hs : ScalarBound f (χ.comp ρ)) (F : K →+* ℚ_[2]) (hj : j+3<2^n)
    (b : PS) (hc : CocTo (j+3) (series (χ.comp ρ)) c)
    (hu : TrivialAway ρ r (j+3) c)
    (hb : ∀ σ, ∀ l ≤ j+1,
      coeff l (c (resGal F σ))=coeff l ((series (χ.comp ρ) (resGal F σ)-1)*b)) :
    ∀ σ, X^(j+1)∣c σ-(series (χ.comp ρ) σ-1)*b := by
  obtain ⟨L,hL,hNL,hKL,_,hun,hf⟩ := hχ.cochain_field ho he hρ h hc hu
  exact (hs.2.2.2.2.2 F).2.2 j hj c b hc hb L hun hf

end ReciprocalSums.RayClassGroups
