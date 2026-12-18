import AstraFrobAbsolute

/-! The Krull topology over Q has a countable basis. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraFrob
open NumberField Filter Topology
open scoped Classical Topology

theorem algebraics_countable : Countable AA := by
  apply Set.countable_univ_iff.mp
  apply (Algebraic.countable ℚ AA).mono
  intro x _
  exact Algebra.IsAlgebraic.isAlgebraic x

theorem krull_countable : FirstCountableTopology GI := by
  let : Countable AA := algebraics_countable
  let : TopologicalSpace AA := ⊥
  let : DiscreteTopology AA := ⟨rfl⟩
  let f : GI → (AA → AA) := fun g z => g z
  have hi : Function.Injective f := fun _ _ he => AlgEquiv.ext (congrFun he)
  have hc : Continuous f := by
    apply continuous_pi
    intro x
    apply continuous_iff_continuousAt.mpr
    intro σ
    apply tendsto_const_nhds.congr'
    have ht : Tendsto (fun τ : GI => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
      have h : Continuous (fun τ : GI => σ⁻¹ * τ) := by fun_prop
      simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
    have hx : ∀ᶠ τ : GI in 𝓝 1, τ x=x :=
      (stabilizer_isOpen_of_isIntegral (K:=ℚ) x).mem_nhds (MulAction.stabilizer GI x).one_mem
    filter_upwards [ht.eventually hx] with τ hτ
    have e := congrArg σ hτ
    rw [← AlgEquiv.mul_apply,mul_inv_cancel_left] at e
    exact e.symm
  exact (hc.isClosedEmbedding hi).isEmbedding.firstCountableTopology

end G5.AstraFrob
#print axioms G5.AstraFrob.krull_countable

