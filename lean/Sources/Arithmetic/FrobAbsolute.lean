import Mathlib

/-! The absolute Galois action on the algebraic integers. We put
    the discrete topology on the integers only inside the proof. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Filter
open scoped Classical Topology

abbrev AA := AlgebraicClosure ℚ
abbrev GI := AA ≃ₐ[ℚ] AA
abbrev ZI := 𝓞 AA

theorem integer_invariant : Algebra.IsInvariant ℤ ZI GI := by
  refine ⟨fun b hb => ?_⟩
  have hfix : (b : AA) ∈ (⊥ : IntermediateField ℚ AA) := by
    apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
    intro g
    exact congrArg (fun t : ZI => (t : AA)) (hb g)
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hfix
  have hi : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (B := AA),hq]
    exact b.property
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  subst q
  refine ⟨z,RingOfIntegers.ext ?_⟩
  rw [← IsScalarTower.algebraMap_apply] at hq
  exact (IsScalarTower.algebraMap_apply ℤ ZI AA z).symm.trans hq

theorem integer_stable (x : ZI) (σ : GI) :
    ∀ᶠ τ : GI in 𝓝 σ, τ • x=σ • x := by
  have hc : Tendsto (fun τ : GI => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : GI => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  have hx : ∀ᶠ τ : GI in 𝓝 1, τ (x:AA)=x :=
    (stabilizer_isOpen_of_isIntegral (K:=ℚ) (x:AA)).mem_nhds
      (MulAction.stabilizer GI (x:AA)).one_mem
  filter_upwards [hc.eventually hx] with τ hτ
  apply RingOfIntegers.ext
  change τ (x:AA)=σ (x:AA)
  have e := congrArg σ hτ
  rwa [← AlgEquiv.mul_apply,mul_inv_cancel_left] at e

theorem integer_continuous [TopologicalSpace ZI] [DiscreteTopology ZI] :
    ContinuousSMul GI ZI := by
  constructor
  apply continuous_iff_continuousAt.mpr
  rintro ⟨σ,x⟩
  apply tendsto_const_nhds.congr'
  have hx : ∀ᶠ y : ZI in 𝓝 x, y=x := by simp [nhds_discrete]
  have hf : Tendsto Prod.fst (𝓝 (σ,x)) (𝓝 σ) := continuous_fst.continuousAt
  have hs : Tendsto Prod.snd (𝓝 (σ,x)) (𝓝 x) := continuous_snd.continuousAt
  filter_upwards [hf.eventually (integer_stable x σ),hs.eventually hx] with a ha he
  change σ • x = a.1 • a.2
  rw [he,ha]

end G5.AstraFrob
#print axioms G5.AstraFrob.integer_invariant
#print axioms G5.AstraFrob.integer_continuous

