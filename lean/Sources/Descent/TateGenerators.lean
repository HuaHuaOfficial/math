import ReceiverTate

/-! An elementary weight-twelve Hecke identity at 2. This file
checks the two generators, including the non-diagonal odd neighbor. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped MatrixGroups
open Matrix UpperHalfPlane SlashInvariantForm ModularForm
local notation "Δ" => ModularForm.discriminant

def A₂ (z : ℍ) : ℍ := ⟨2*(z:ℂ),by simpa using z.im_pos⟩
def B₂ (z : ℍ) : ℍ := ⟨(z:ℂ)/2,by simpa using z.im_pos⟩
def C₂ (z : ℍ) : ℍ := ⟨((z:ℂ)+1)/2,by simpa using z.im_pos⟩
def trace₂ (z : ℍ) := (2:ℂ)^12*Δ (A₂ z) + Δ (B₂ z) + Δ (C₂ z)

theorem plus_one {z w : ℍ} (h : (w:ℂ)=z+1) : Δ w = Δ z := by
  have hw : w = ModularGroup.T • z := by
    apply UpperHalfPlane.ext
    rw [h,modular_T_smul]
    simp [add_comm]
  rw [hw,Chart.sl2_discriminant]
  simp

theorem inv₂ {z w : ℍ} (h : (w:ℂ)= -(z:ℂ)⁻¹) : Δ w = (z:ℂ)^12 * Δ z := by
  have hw : w = ModularGroup.S • z := by
    apply UpperHalfPlane.ext
    rw [h,modular_S_smul]
    simp
  rw [hw,Chart.sl2_discriminant]
  simp

theorem invC (z : ℍ) :
    Δ (C₂ (ModularGroup.S • z)) = (z:ℂ)^12 * Δ (C₂ z) := by
  let γ : SL(2,ℤ) := ⟨!![1,-1;2,-1],by norm_num [Matrix.det_fin_two_of]⟩
  have hc : C₂ (ModularGroup.S • z) = γ • (C₂ z) := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply,modular_S_smul]
    change ((-(z:ℂ))⁻¹+1)/2 =
      ((algebraMap ℤ ℝ 1 : ℂ)*((↑z+1)/2)+(algebraMap ℤ ℝ (-1:ℤ) : ℂ)) /
      ((algebraMap ℤ ℝ 2 : ℂ)*((↑z+1)/2)+(algebraMap ℤ ℝ (-1:ℤ) : ℂ))
    push_cast
    rw [map_ofNat,Complex.ofReal_ofNat,inv_neg,show (2:ℂ)*((↑z+1)/2)+ -1=z by ring]
    have hz := UpperHalfPlane.ne_zero z
    field_simp
    ring
  rw [hc,Chart.sl2_discriminant]
  change ((↑(1+1:ℤ):ℂ)*(((z:ℂ)+1)/2)+(↑(-1:ℤ):ℂ))^12 * _ = _
  push_cast
  ring

theorem trace₂_S : (trace₂ ∣[(12:ℤ)] ModularGroup.S) = trace₂ := by
  funext z
  have ha : Δ (A₂ (ModularGroup.S • z)) = (B₂ z:ℂ)^12 * Δ (B₂ z) := by
    apply inv₂
    rw [modular_S_smul]
    change 2*(-(z:ℂ))⁻¹= -((z:ℂ)/2)⁻¹
    rw [inv_neg,inv_div];ring
  have hb : Δ (B₂ (ModularGroup.S • z)) = (A₂ z:ℂ)^12 * Δ (A₂ z) := by
    apply inv₂
    rw [modular_S_smul]
    change (-(z:ℂ))⁻¹/2= -(2*(z:ℂ))⁻¹
    rw [inv_neg,mul_inv];ring
  rw [SL_slash_apply,trace₂,ha,hb,invC]
  have hn := UpperHalfPlane.ne_zero z
  simp only [denom,trace₂,A₂,B₂,_root_.zpow_neg]
  norm_num
  field_simp
  ring

theorem trace₂_T : (trace₂ ∣[(12:ℤ)] ModularGroup.T) = trace₂ := by
  funext z
  have ht : (↑(ModularGroup.T • z):ℂ)=(z:ℂ)+1 := by rw [modular_T_smul];simp [add_comm]
  have ha : Δ (A₂ (ModularGroup.T • z)) = Δ (A₂ z) := by
    trans Δ (ModularGroup.T • A₂ z)
    · apply plus_one
      simp only [A₂,modular_T_smul]
      simp
      ring
    apply plus_one
    rw [modular_T_smul];simp [add_comm]
  have hb : B₂ (ModularGroup.T • z) = C₂ z := by
    apply UpperHalfPlane.ext
    simp only [B₂,C₂,ht]
  have hc : Δ (C₂ (ModularGroup.T • z)) = Δ (B₂ z) := by
    apply plus_one
    simp only [B₂,C₂,ht]
    ring
  rw [SL_slash_apply,trace₂,ha,hb,hc]
  simp [trace₂,denom,add_right_comm]

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.trace₂_S
#print axioms DotsCurve.Center.Receiver.CM.Tate.trace₂_T