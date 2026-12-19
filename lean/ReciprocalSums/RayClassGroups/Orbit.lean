import ReciprocalSums.RayClassGroups.Norm
import ReciprocalSums.RayClassGroups.Root

/-!
# Hilbert 90 and the extended principal ideal of the norm

For an integral Hilbert 90 witness x the orbit consists of associates,
so the ideal of its norm extends to (x)^m.
-/
noncomputable section
namespace ReciprocalSums.RayClassGroups
open Ideal NumberField IsIntegralClosure IsDedekindDomain
open scoped Classical
variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] {σ : Gal(L/K)}
    {x : 𝓞 L} {u : (𝓞 L)ˣ}

omit [NumberField L] [FiniteDimensional K L] in
theorem eigen_assoc (hx : u.val * aut σ x=x) (i : ℕ) :
    span {aut (σ^i) x}=span {x} := by
  induction i with
  | zero => simp [aut]
  | succ i ih =>
    have he : span {aut σ x}=span {x} :=
      span_singleton_eq_span_singleton.mpr ⟨u,by rw [mul_comm,hx]⟩
    have he' := congrArg (Ideal.map (aut (σ^i)).toRingHom) he
    rw [Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton] at he'
    rw [pow_succ,aut,map_mul,AlgEquiv.mul_apply]
    exact he'.trans ih

omit [NumberField L] [FiniteDimensional K L] in
theorem orbit_product (hx : u.val * aut σ x=x) (m : ℕ) :
    span {∏ i ∈ Finset.range m, aut (σ^i) x}=(span {x})^m := by
  induction m with
  | zero => simp [Ideal.one_eq_top]
  | succ m ih =>
    rw [Finset.prod_range_succ,←span_singleton_mul_span_singleton,ih,
      eigen_assoc hx m,pow_succ]

theorem norm_power (hg : ∀ x, x ∈ Subgroup.zpowers σ)
    (hx0 : x≠0) (hx : u.val * aut σ x=x) :
    ∃ I : Ideal (𝓞 K), I≠0 ∧
      I.map (algebraMap (𝓞 K) (𝓞 L))=(span {x})^(Module.finrank K L) := by
  obtain ⟨y,hy,hz⟩ := norm_integral (K:=K) x
  refine ⟨span {y},?_,?_⟩
  · intro he
    have hn := (Algebra.norm_ne_zero_iff (R:=K)).mpr
      ((map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr hx0)
    exact hn (hy.symm.trans (by rw [span_singleton_eq_bot.mp he,map_zero]))
  rw [Ideal.map_span,Set.image_singleton,hz,
    ←prod_range hg (fun τ => aut τ x),orbit_product hx]

theorem integral_witness [IsCyclic Gal(L/K)] (hg : ∀ x, x ∈ Subgroup.zpowers σ)
    (hu : Algebra.norm K (algebraMap (𝓞 L) L u.val)=1) :
    ∃ (x : 𝓞 L) (I : Ideal (𝓞 K)), x≠0 ∧ u.val * aut σ x=x ∧ I≠0 ∧
      I.map (algebraMap (𝓞 K) (𝓞 L))=(span {x})^(Module.finrank K L) := by
  obtain ⟨x,hx,he⟩ := groupCohomology.exists_mul_galRestrict_of_norm_eq_one
    (A:=𝓞 K) hg hu
  obtain ⟨I,hI,hI'⟩ := norm_power hg hx he
  exact ⟨x,I,hx,he,hI,hI'⟩

end ReciprocalSums.RayClassGroups
