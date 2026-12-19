import ReciprocalSums.DescentCohomology.CTStrictNine

/-!
# Uniform finite probes for the genuine strict residual jets

We use the inertia condition at every prime outside 2rN. In particular
we do *not* infer finiteness of a group of cochains from finiteness of
its values. Each scalar character is cut out by a finite Galois field.
After Kummer and restriction at the distinguished dyadic embedding,
the old prime valuations and the two allowed primes over r separate
these characters. The probe index type is independent of r.
-/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.DescentCohomology.Wires
open ReciprocalSums.Selmer (Γ resGal Ω Cuts ι cuts_exists Quad)
open ReciprocalSums.RayClassGroups ReciprocalSums.TameSymbols ReciprocalSums.EllipticCurves.Tower ReciprocalSums.Frobenius
open NumberField Ideal ReciprocalSums.Arithmetic.Scalar IsDedekindDomain PowerSeries Filter
open scoped Classical Topology Pointwise

section Abstract
variable {K : Type} [Field K]

def Bit (I : Set (Γ K)) (F : K →+* ℚ_[2]) (q : Γ K → ZMod 2) : Prop :=
  CharOn ⊤ q ∧ (∀ τ ∈ I, q τ=0) ∧ ∀ σ, q (resGal F σ)=0

def Detect {J : Type} (I : Set (Γ K)) (F : K →+* ℚ_[2]) (a : J → Γ K) : Prop :=
  ∀ q, Bit I F q → (∀ i, q (a i)=0) → ∀ σ, q σ=0

theorem probes {J : Type} {I : Set (Γ K)} {F : K →+* ℚ_[2]}
    (t : {q // Bit I F q} → J) (ht : Function.Injective t) :
    ∃ a : J → Γ K, Detect I F a := by
  have pick (j : J) : ∃ σ : Γ K, ∀ q : {q // Bit I F q},
      t q=j → q.val σ=0 → ∀ τ, q.val τ=0 := by
    by_cases h : ∃ q : {q // Bit I F q}, t q=j ∧ ∃ τ, q.val τ≠0
    · obtain ⟨q,hq,σ,hσ⟩ := h
      refine ⟨σ,fun q' eq he => ?_⟩
      rw [ht (eq.trans hq.symm)] at he
      exact (hσ he).elim
    exact ⟨1,fun q hq _ τ => Classical.byContradiction (fun hn => h ⟨q,hq,τ,hn⟩)⟩
  choose a ha using pick
  exact ⟨a,fun q hq he => ha (t ⟨q,hq⟩) ⟨q,hq⟩ rfl (he _)⟩

end Abstract

section Arithmetic
variable {K : IntermediateField ℚ AA} {i : AA ≃ₐ[K] Ω K}
  {ρ : Γ K →* K.fixingSubgroup} {N r : ℕ}

def unram (ρ : Γ K →* K.fixingSubgroup) (r N : ℕ) : Set (Γ K) :=
  {τ | Off (2*(r:ZI)*N) (ρ τ).val}

variable [NumberField K] {F : K →+* ℚ_[2]}

/-- The finite Galois field depends on the bit; no single-layer
assumption on the true absolute cochain is used. -/
theorem support (ho : IsOpen (K.fixingSubgroup : Set GI))
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    {q : Γ K → ZMod 2} (hq : Bit (unram ρ r N) F q)
    (z : Classes K) (hz : ∀ σ, q σ=ReciprocalSums.TameSymbols.bits (ReciprocalSums.Selmer.squareEquiv K z) σ) :
    classPush F z=1 ∧ ∀ v : HeightOneSpectrum (𝓞 K),
      (2:𝓞 K)*r*N ∉ v.asIdeal → V v z=1 := by
  refine ⟨?_,?_⟩
  · apply (bits_trivial _).mp
    intro σ
    rw [←bits_restrict,←hz]
    exact hq.2.2 σ
  let φ : Γ K →* Multiplicative (ZMod 2) := {
    toFun := fun τ => Multiplicative.ofAdd (q τ)
    map_one' := congrArg Multiplicative.ofAdd hq.1.one
    map_mul' := fun τ σ =>
      congrArg Multiplicative.ofAdd (hq.1.2 τ (Subgroup.mem_top _) σ (Subgroup.mem_top _)) }
  have hv : IsOpen (φ.ker : Set (Γ K)) := by
    apply φ.ker.isOpen_of_mem_nhds (g:=1)
    filter_upwards [hq.1.1 1] with τ hτ
    change q τ=0
    exact hτ.trans hq.1.one
  have hnorm : φ.ker.Normal := inferInstance
  obtain ⟨L,hL,hle,hf⟩ := open_field ho (he.open_image hρ hv)
  let : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  let : IsScalarTower K L AA := IsScalarTower.of_algebraMap_eq' rfl
  let : IsGalois K L := normal_galois (he.normal_image hnorm) hle hf
  let : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  have hu (v : HeightOneSpectrum (𝓞 K)) (h : (2:𝓞 K)*r*N∉v.asIdeal) :
      Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
    refine unramified_off (L:=L) ?_ h
    intro g hg hoff
    apply (hf ⟨g,hg⟩).mp
    rw [map_mul,map_mul,map_natCast,map_natCast,map_ofNat] at hoff
    obtain ⟨τ,hτ⟩ := he.bijective.2 ⟨g,hg⟩
    refine ⟨τ,?_,hτ⟩
    change q τ=0
    apply hq.2.1
    change Off (2*(r:ZI)*N) (ρ τ).val
    rw [hτ]
    exact hoff
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (Squares K) z
  have hker (σ : Γ L) : q (resGal (algebraMap K L) σ)=0 :=
    he.factor_normal (L:=L) hnorm (fun g => (hf g).mpr) σ
  have hs := restrict_square (algebraMap K L) u
    (fun σ => (hz _).symm.trans (hker σ))
  exact fun v hv => prime_even v (hu v hv) u hs

abbrev Old (K : IntermediateField ℚ AA) [NumberField K] (N : ℕ) :=
  {v : HeightOneSpectrum (𝓞 K) // (N:𝓞 K)∈v.asIdeal}

abbrev Tag (K : IntermediateField ℚ AA) [NumberField K] (N : ℕ) :=
  (Old K N → Multiplicative (ZMod 2)) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

theorem finite_tag (K : IntermediateField ℚ AA) [NumberField K] (hn : N≠0) :
    Finite (Tag K N) := by
  have h : (span {(N : 𝓞 K)} : Ideal (𝓞 K))≠0 :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hn)
  have hv := Ideal.finite_factors h
  simp_rw [Ideal.dvd_span_singleton] at hv
  have : Finite (Old K N) := hv
  infer_instance

variable [Algebra.IsQuadraticExtension ℤ (𝓞 K)] [Fact r.Prime]
  {f : 𝓞 K →+* ZMod r} {x : 𝓞 K} {n : ℕ}

/-- The same finite tag type works for the entire auxiliary family. -/
theorem uniform (ho : IsOpen (K.fixingSubgroup : Set GI))
    (he : Intertwines i ρ) (hρ : Continuous ρ)
    (hf : Function.Injective (localize (𝓞 K) F))
    (hn : Odd n) (hx : (RingHom.ker f)^n=span {x}) (hN : Algebra.norm ℤ x=(r:ℤ)^n) :
    ∃ a : Tag K N → Γ K, Detect (unram ρ r N) F a := by
  let B := {q // Bit (unram ρ r N) F q}
  let P := place f
  let Q := place (f.comp (bar (𝓞 K)))
  choose z hz using (fun q : B => bits_class q.property.1)
  have hu (q : B) := support ho he hρ q.property (z q) (hz q)
  let t : B → Tag K N :=
    fun q => ((fun v => V v.val (z q)),V P (z q),V Q (z q))
  apply probes t
  intro q b hab
  have hh : z q / z b ∈ Dyadic (𝓞 K) K := by
    intro v hv
    change V v (z q / z b)=1
    rw [map_div,div_eq_one]
    by_cases h : (N:𝓞 K) ∈ v.asIdeal
    · exact congrFun (congrArg Prod.fst hab) ⟨v,h⟩
    by_cases hp : v=P
    · subst v
      exact congrArg (fun u : Tag K N => u.2.1) hab
    by_cases hq : v=Q
    · subst v
      exact congrArg (fun u : Tag K N => u.2.2) hab
    have hm : (2:𝓞 K)*r*N ∉ v.asIdeal := by
      intro hm
      have h₂ : (2:𝓞 K)∉v.asIdeal := hv
      exact only_places hn hx hN v hp hq
        ((v.isPrime.mem_or_mem ((v.isPrime.mem_or_mem hm).resolve_right h)).resolve_left h₂)
    exact ((hu q).2 v hm).trans ((hu b).2 v hm).symm
  have hh' : localize (𝓞 K) F ⟨z q/z b,hh⟩=1 := by
    change classPush F (z q/z b)=1
    rw [map_div,(hu q).1,(hu b).1,div_one]
  have hu' := hf (hh'.trans (map_one _).symm)
  have heq : z q=z b := div_eq_one.mp (congrArg Subtype.val hu')
  apply Subtype.ext
  funext σ
  exact (hz q σ).trans (by rw [heq,←hz b])

end Arithmetic
end ReciprocalSums.DescentCohomology.Wires
