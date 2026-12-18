import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-! Red41. True complex surjectivity via the reciprocal of a level-one form.
There is no choice of a branch at an elliptic point and no arithmetic hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace DotsCurve.Center.Receiver.CM.Velu
open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass
  OnePoint Filter EisensteinSeries Asymptotics
open scoped MatrixGroups Topology

private theorem root_at_weight_twelve (f : ModularForm 𝒮ℒ 12)
    (hf : Tendsto f atImInfty (𝓝 1)) : ∃ z : ℍ, f z = 0 := by
  by_contra! hn
  let u : ModularForm 𝒮ℒ 0 := ModularForm.const 1
  have hs (γ : SL(2, ℤ)) :
      (fun z ↦ u z / f z) ∣[(0:ℤ) - 12] γ = fun z ↦ u z / f z := by
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    change (⇑u / ⇑f) ∣[(0:ℤ) - 12] γ = ⇑u / ⇑f
    simp_rw [div_slash_SL2, SL_slash, slash_action_eqn _ _ hγ]
  have hu : Tendsto u atImInfty (𝓝 1) := tendsto_const_nhds
  let r : ModularForm 𝒮ℒ ((0:ℤ) - 12) :=
    { toFun z := u z / f z
      slash_action_eq' := fun _ ⟨γ,hγ⟩ ↦ hγ ▸ hs γ
      holo' := u.holo'.div f.holo' hn
      bdd_at_cusps' {c} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hs, IsBoundedAtImInfty, BoundedAtFilter]
        exact (hu.div hf one_ne_zero).isBigO_one ℝ }
  have he := congrFun (ModularFormClass.levelOne_neg_weight_eq_zero
    (show (0:ℤ) - 12 < 0 by norm_num) r) UpperHalfPlane.I
  exact div_ne_zero (one_ne_zero : (1:ℂ) ≠ 0) (hn UpperHalfPlane.I) he

theorem j_surjective (c : ℂ) :
    ∃ z : ℍ, (ModularForm.E₄ z)^3 / ModularForm.discriminant z = c := by
  let f : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - c • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  have hf (z : ℍ) : f z = (E₄ z)^3 - c * ModularForm.discriminant z := by
    simp only [f, coe_mcast, coe_pow, sub_apply, smul_apply, Pi.pow_apply, smul_eq_mul]
    <;> rfl
  have he : Tendsto (E₄ : ℍ → ℂ) atImInfty (𝓝 1) := tendsto_E_atImInfty
  have hd : Tendsto ModularForm.discriminant atImInfty (𝓝 0) :=
    ModularForm.discriminant_isZeroAtImInfty
  have hlim : Tendsto f atImInfty (𝓝 1) := by
    rw [show ⇑f = fun z ↦ (E₄ z)^3 - c * ModularForm.discriminant z from funext hf]
    simpa using (he.pow 3).sub (hd.const_mul c)
  obtain ⟨z,hz⟩ := root_at_weight_twelve f hlim
  rw [hf] at hz
  exact ⟨z, (div_eq_iff (ModularForm.discriminant_ne_zero z)).mpr (sub_eq_zero.mp hz)⟩

end DotsCurve.Center.Receiver.CM.Velu
#print axioms DotsCurve.Center.Receiver.CM.Velu.j_surjective
