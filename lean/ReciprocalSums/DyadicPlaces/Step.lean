import ReciprocalSums.DyadicPlaces.Near

/-! Chords from a sufficiently distant abscissa at 2 preserve one
fixed dyadic marked neighborhood, uniformly over all its points. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2
variable {A B x y X Y : ℚ}

lemma uniform_step (A B r η : ℚ) (hη : 0 < η) :
    ∃ L : ℚ, 0 < L ∧
      ∀ x y X Y : ℚ, On A B x y → On A B X Y → d₂ x = r → η ≤ r → L < d₂ X →
        ∃ t z, On A B t z ∧ d₂ (x-t) < η ∧
          (t-x)*(X-x)^2 = (3*x^2+2*A*x+B)*(X-x)+2*y^2-2*y*Y ∧
          t*x*X*(X-x)^2 = (x*Y-X*y)^2 := by
  let U := r^2+d₂ A*r+d₂ B
  let V := r^3+d₂ A*r^2+d₂ B*r
  let K := 3*(U^2+V^2+V*1)/η^2
  let L := max (max 1 r) (max K (max (d₂ A) (d₂ B)))
  have h₁ : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨L,by linarith,?_⟩
  intro x y X Y h H hx hr hL
  obtain ⟨hs,hk⟩ := max_lt_iff.mp hL
  obtain ⟨hX,hX'⟩ := max_lt_iff.mp hs
  have large : Large A B X := ⟨hX,max_lt_iff.mp (max_lt_iff.mp hk).2 |>.1,
    max_lt_iff.mp (max_lt_iff.mp hk).2 |>.2⟩
  have hd : d₂ (X-x) = d₂ X := dsub (hx.trans_lt hX')
  have hn : X ≠ x := fun e => hX'.ne' ((congrArg _ e).trans hx)
  obtain ⟨t,z,ht,hc,hc'⟩ := chord h H hn
  refine ⟨t,z,ht,?_,hc',?_⟩
  · let c := d₂ (2*y)
    let u := 3*x^2+2*A*x+B
    let v := 2*y^2
    have hu : d₂ u ≤ U := by
      refine le_trans (padicNorm.triangle_ineq _ _) (add_le_add ?_ le_rfl)
      refine le_trans (padicNorm.triangle_ineq _ _) (add_le_add ?_ ?_)
      · rw [padicNorm.mul,dpow,hx]
        exact mul_le_of_le_one_left (sq_nonneg _) (by
          exact_mod_cast (padicNorm.of_nat (p:=2) 3))
      · rw [padicNorm.mul,padicNorm.mul,dtwo,hx, mul_assoc]
        have hp := padicNorm.nonneg (p:=2) A
        exact mul_le_of_le_one_left (mul_nonneg hp (hη.le.trans hr)) (by norm_num)
    have hyy : d₂ y^2 ≤ V := by
      rw [←dpow,h]
      refine le_trans (padicNorm.triangle_ineq _ _) (add_le_add ?_ ?_)
      · refine le_trans (padicNorm.triangle_ineq _ _) (add_le_add ?_ ?_)
        · rw [dpow,hx]
        · rw [padicNorm.mul,dpow,hx]
      · rw [padicNorm.mul,hx]
    have hc2 : c^2 ≤ V := by
      unfold c
      rw [padicNorm.mul,dtwo,mul_pow]
      exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (by norm_num)) hyy
    have hv : d₂ v ≤ V := by
      unfold v
      rw [padicNorm.mul,dtwo,dpow]
      exact le_trans (mul_le_of_le_one_left (sq_nonneg _) (by norm_num)) hyy
    have ht0 : d₂ (x-t)*(d₂ X)^2 ≤ U*d₂ X + V + c*d₂ Y := by
      have hw := padicNorm.triangle_ineq (p:=2) (u*(X-x)+v) (-(2*y*Y))
      change (t-x)*(X-x)^2 = u*(X-x)+v-2*y*Y at hc'
      rw [←sub_eq_add_neg,←hc',padicNorm.neg,padicNorm.mul,dpow,hd,
        ←padicNorm.neg (p:=2) (t-x),neg_sub,padicNorm.mul] at hw
      refine hw.trans (add_le_add ?_ le_rfl)
      refine le_trans (padicNorm.triangle_ineq _ _) (add_le_add ?_ hv)
      rw [padicNorm.mul,hd]
      exact mul_le_mul_of_nonneg_right hu (padicNorm.nonneg _)
    apply decay hX.le hη (padicNorm.nonneg _) (H:=1) (Z:=d₂ Y) (by rw [one_mul,norm_y H large]) ht0
    apply lt_of_le_of_lt _ (max_lt_iff.mp hk).1
    unfold K
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc2 zero_le_one)) (by norm_num)) (sq_nonneg _)
  · unfold On at h H
    linear_combination x*X*hc - x^2*H - X^2*h
end ReciprocalSums.Diophantine.Dyadic
