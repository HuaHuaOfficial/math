import ReciprocalSums.Descent.TateModules.TateGenerators
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! Weight twelve trace and the unique discriminant line. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
open scoped MatrixGroups Topology Manifold
open UpperHalfPlane SlashInvariantForm Filter Function ModularForm
local notation "Δ" => ModularForm.discriminant

private theorem tendsto_discriminant (g : ℍ → ℍ)
    (h : ∀ z, z.im ≤ 2*(g z).im) :
    Tendsto (fun z => Δ (g z)) atImInfty (𝓝 0) := by
  apply (show Tendsto Δ atImInfty (𝓝 0) from discriminant_isZeroAtImInfty).comp
  intro S hS
  obtain ⟨t,ht⟩ := (atImInfty_mem _).mp hS
  refine (atImInfty_mem _).mpr ⟨2*t,fun z hz => ht (g z) ?_⟩
  linarith [h z]

theorem trace₂_zero : IsZeroAtImInfty trace₂ := by
  have A := tendsto_discriminant A₂ (by
    intro z;change z.im≤2*(2*(z:ℂ)).im;norm_num;linarith [z.im_pos])
  have B := tendsto_discriminant B₂ (by
    intro z;change z.im≤2*((z:ℂ)/2).im;norm_num [Complex.div_ofNat_im];linarith)
  have C := tendsto_discriminant C₂ (by
    intro z;change z.im≤2*(((z:ℂ)+1)/2).im;norm_num [Complex.div_ofNat_im];linarith)
  change Tendsto (fun x => (2:ℂ)^12 * Δ (A₂ x)+ Δ (B₂ x)+ Δ (C₂ x)) atImInfty (𝓝 0)
  simpa only [mul_zero,zero_add] using (((tendsto_const_nhds (x:=(2:ℂ)^12)).mul A).add B).add C

theorem holo (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (h : ∀ z : ℂ, 0 < z.im → 0 < (g z).im) :
    MDiff (fun z : ℍ => Δ ⟨g z,h z z.im_pos⟩) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (f:=fun z => ModularForm.eta (g z)^24) ?_ ?_
  · intro z hz
    have hη := ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (h z hz)
    exact ((hη.comp z (hg z)).pow 24).differentiableWithinAt
  intro z hz
  simp [ofComplex_apply_of_im_pos hz]
  rfl

def traceCusp : CuspForm 𝒮ℒ 12 where
  toFun := trace₂
  slash_action_eq' A hA := by
    obtain ⟨A,rfl⟩ := hA
    exact slash_action_generators_SL2Z trace₂_S trace₂_T A
  holo' := by
    have a := holo (fun z => 2*z) (by fun_prop) (by intro z hz;norm_num;linarith)
    have b := holo (fun z => z/2) (by fun_prop)
      (by intro z hz;norm_num [Complex.div_ofNat_im];linarith)
    have c := holo (fun z => (z+1)/2) (by fun_prop)
      (by intro z hz;norm_num [Complex.div_ofNat_im];linarith)
    exact (((mdifferentiable_const (c:=(2:ℂ)^12)).mul a).add b).add c
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z trace₂_S trace₂_T]
    exact trace₂_zero

theorem scalar : ∃ c : ℂ, ∀ z : ℍ, trace₂ z = c*Δ z := by
  let g : ModularForm 𝒮ℒ 0 := CuspForm.discriminantEquiv traceCusp
  obtain ⟨c,h⟩ := ModularFormClass.levelOne_weight_zero_const g
  exact ⟨c,fun z => (div_eq_iff (discriminant_ne_zero z)).mp (congrFun h z)⟩

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate
