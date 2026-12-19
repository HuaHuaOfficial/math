import ReciprocalSums.PrincipalSeries.Gate

/-! Affine coordinate changes preserve the nonzero relation, with precisely
    the same deleted neighbourhood. No claim about values at poles is made. -/
open Filter Metric
open scoped Topology
noncomputable section
namespace ReciprocalSums.Diophantine.Shield
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

open Polynomial

def linear (A B : ℂ) : Polynomial (Polynomial ℂ) := C (C A) * X + C (C B)

theorem linear_cancel {A : ℂ} (hA : A ≠ 0) (B : ℂ) :
    (linear A B).comp (linear A⁻¹ (-(A⁻¹ * B))) = X := by
  have h : (C (C A) : Polynomial (Polynomial ℂ)) * C (C A⁻¹) = 1 := by
    rw [← C_mul,← C_mul,mul_inv_cancel₀ hA,C_1,C_1]
  unfold linear
  rw [add_comp, mul_comp, C_comp, X_comp, C_comp]
  simp only [C_neg,C_mul]
  linear_combination (X - C (C B)) * h

theorem affine_nonzero {Q : Polynomial (Polynomial ℂ)} (hQ : Q ≠ 0)
    {A : ℂ} (hA : A ≠ 0) (B : ℂ) : Q.comp (linear A B) ≠ 0 := by
  intro h
  have he := congrArg (fun P : Polynomial (Polynomial ℂ) =>
    P.comp (linear A⁻¹ (-(A⁻¹ * B)))) h
  simp only [comp_assoc,linear_cancel hA,comp_X,zero_comp] at he
  exact hQ he

theorem affine_eval (Q : Polynomial (Polynomial ℂ)) {A : ℂ}
    (hA : A ≠ 0) (B x y : ℂ) :
    ((Q.comp (linear A B)).map (evalRingHom x)).eval ((y-B)/A) =
      (Q.map (evalRingHom x)).eval y := by
  have h : A*((y-B)/A)+B=y := by rw [← mul_div_assoc,mul_div_cancel_left₀ _ hA,sub_add_cancel]
  rw [Polynomial.map_comp,eval_comp]
  congr 1
  simpa [linear] using h

def Encoding : Prop :=
  ∀ (d : ℕ) (c : Fin d → Fin d → ℤ), c ≠ 0 →
    ∃ Q : Polynomial (Polynomial ℂ), Q ≠ 0 ∧ ∀ x y : ℂ,
      (Q.map (evalRingHom x)).eval y = ∑ i, ∑ j, (c i j : ℂ)*x^i.val*y^j.val

theorem polynomial_near {U V : ℂ → ℂ} {ζ : ℂ} {a b : ℝ}
    (hU : MeromorphicOn U (ball 0 1)) (hV : MeromorphicOn V (ball 0 1))
    (hU₀ : AnalyticAt ℂ U 0) (hV₀ : AnalyticAt ℂ V 0)
    (hζ : ‖ζ‖ = 1) (ha : 0 < a) (he : Echo U V ζ a b) (haux : Auxiliary U V)
    (hpoly : Encoding) {A : ℂ} (hA : A ≠ 0) (B : ℂ) :
    ∃ Q : Polynomial (Polynomial ℂ), Q ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), (Q.map (evalRingHom (U z/z))).eval ((V z/z^2-B)/A) = 0 := by
  obtain ⟨d,c,hc,hzero⟩ := dependence hU hV hU₀ hV₀ hζ ha he haux
  obtain ⟨Q,hQ,hval⟩ := hpoly d c hc
  refine ⟨Q.comp (linear A B), affine_nonzero hQ hA B, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hzero, self_mem_nhdsWithin] with z hz hne
  have hz0 : z ≠ 0 := hne
  rw [affine_eval Q hA,hval]
  exact (mul_eq_zero.mp ((combo_ratio U V c hz0).symm.trans hz)).resolve_left
    (pow_ne_zero _ hz0)

end ReciprocalSums.Diophantine.Shield
end
