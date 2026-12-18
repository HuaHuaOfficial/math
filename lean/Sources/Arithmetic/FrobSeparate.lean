import AstraFrobFixed

/-! A finite, explicit bad support suffices to recognise the automorphism
    of a fixed number field by its residual action. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open Ideal NumberField
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

theorem separate (σ τ : K ≃ₐ[ℚ] K) :
    ∃ x : 𝓞 K, sigmaInt σ x = sigmaInt τ x → σ = τ := by
  by_contra! h
  have hh : σ.toRingEquiv.toRingHom=τ.toRingEquiv.toRingHom := by
    apply IsFractionRing.ringHom_ext (A:=𝓞 K)
    intro x
    exact congrArg (fun t : 𝓞 K => (t:K)) (h x).1
  exact (h 0).2 (AlgEquiv.ext (fun x => DFunLike.congr_fun hh x))

theorem separation_bound :
    ∃ T : ℕ, ∀ (p : ℕ), T<p → ∀ (k : Type*) [Field k] [CharP k p]
      (f : 𝓞 K →+* k) (σ τ : K ≃ₐ[ℚ] K),
      (∀ x, f (sigmaInt σ x) = f (sigmaInt τ x)) → σ = τ := by
  choose x hx using separate K
  let I (σ τ : K ≃ₐ[ℚ] K) := Ideal.span {sigmaInt σ (x σ τ) - sigmaInt τ (x σ τ)}
  obtain ⟨T,hT⟩ := Finite.exists_le
    (fun z : (K ≃ₐ[ℚ] K) × (K ≃ₐ[ℚ] K) => absNorm (I z.1 z.2))
  refine ⟨T,fun p hp k _ _ f σ τ hf => ?_⟩
  have hs : I σ τ ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    change f (sigmaInt σ (x σ τ) - sigmaInt τ (x σ τ))=0
    rw [map_sub,hf,sub_self]
  have ht := hs (Ideal.absNorm_mem (I σ τ))
  rw [RingHom.mem_ker,map_natCast,CharP.cast_eq_zero_iff k p] at ht
  have hn : absNorm (I σ τ)=0 := by
    by_contra he
    exact not_le_of_gt hp ((Nat.le_of_dvd (Nat.pos_of_ne_zero he) ht).trans (hT (σ,τ)))
  apply hx
  exact sub_eq_zero.mp (Ideal.span_singleton_eq_bot.mp (absNorm_eq_zero_iff.mp hn))

end G5.AstraFrob
#print axioms G5.AstraFrob.separation_bound

