import ReciprocalSums.DyadicPlaces.Escape

/-! A local, one-sided perturbation in the real and dyadic topologies. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ReciprocalSums.Diophantine.Dyadic
local notation "d₂" => padicNorm 2

variable {A B x y X Y t : ℚ}

lemma square_sum (u v w : ℚ) :
    (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
  linarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]

lemma decay {a b c H Z D d ε : ℚ}
    (hD : 1 ≤ D) (hε : 0 < ε) (hd : 0 ≤ d)
    (hZ : Z^2 ≤ H*D^3)
    (hh : d*D^2 ≤ a*D+b+c*Z)
    (h : 3*(a^2+b^2+c^2*H)/ε^2 < D) :
    d < ε := by
  have hD0 : 0 < D := by linarith
  have ht := pow_le_pow_left₀ (mul_nonneg hd (sq_nonneg D)) hh 2
  have hD2 : D^2 ≤ D^3 := by rw [pow_succ D 2];exact le_mul_of_one_le_right (sq_nonneg D) hD
  have hD3 : 1 ≤ D^3 := one_le_pow₀ hD
  have ht' : (d*D^2)^2 ≤ 3*(a^2+b^2+c^2*H)*D^3 := by
    linarith [square_sum (a*D) b (c*Z),mul_le_mul_of_nonneg_left hD2 (sq_nonneg a),
      mul_le_mul_of_nonneg_left hD3 (sq_nonneg b),mul_le_mul_of_nonneg_left hZ (sq_nonneg c)]
  rw [div_lt_iff₀ (by positivity)] at h
  by_contra! hεd
  linarith [mul_lt_mul_of_pos_right h (show 0 < D^3 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hεd 2) (show 0 ≤ D^4 by positivity)]

/-- A large positive point yields, by the choice of sign, a point
strictly to the left of x. The perturbation can simultaneously be made
arbitrarily small in the dyadic norm. -/
theorem move_left (ha : 0 ≤ A) (hb : 1 ≤ B)
    (h : On A B x y) (hx : x < 0) (hy : y ≠ 0)
    (big : ∀ M : ℚ, 0 < M → ∃ X Y, On A B X Y ∧ M < X ∧ M < d₂ X)
    {ε η : ℚ} (he : 0 < ε) (hf : 0 < η) :
    ∃ t z, On A B t z ∧ t < x ∧ x-t < ε ∧ d₂ (x-t) < η := by
  let u := 3*x^2+2*A*x+B
  let v := 2*y^2
  let c := 2*y
  let M₁ := ((|u| * (1-x)+v)/|c|)^2
  let M₂ := 3*(|u|^2+v^2+|c|^2*(1+A+B))/ε^2
  let M₃ := 3*((d₂ u)^2+(d₂ v)^2+(d₂ c)^2*1)/η^2
  let M := max (max 1 M₁) (max M₂ M₃)
  let D := max (max (d₂ A) (d₂ B)) (d₂ x)
  have hM : 0 < max M D :=
    lt_of_lt_of_le (by norm_num : (0:ℚ)<1)
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  obtain ⟨X,Z,hZ,hX,hX'⟩ := big _ hM
  have hX₀ : 1 < X := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt
    ((le_max_left _ _).trans_lt hX)
  have hX₁ : M₁ < X := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt
    ((le_max_left _ _).trans_lt hX)
  have hX₂ : M₂ < X := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt
    ((le_max_left _ _).trans_lt hX)
  have hX₃ : M₃ < d₂ X := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt
    ((le_max_left _ _).trans_lt hX')
  have hD : D < d₂ X := (le_max_right _ _).trans_lt hX'
  have hL : Large A B X :=
    ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt ((le_max_left _ _).trans_lt hX'),
      ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hD,
      ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hD⟩
  have hp : 0 < X := by linarith
  have hm : 1 ≤ X-x := by linarith
  have hc : 0 < |c| := abs_pos.mpr (mul_ne_zero (by norm_num) hy)
  have hca : c ≠ 0 := abs_pos.mp hc
  have hv : 0 ≤ v := by unfold v;positivity
  obtain ⟨Y,H,hY⟩ : ∃ Y, On A B X Y ∧ 0 ≤ c*Y := by
    let Y := |c*Z|/c
    have hc0 := abs_pos.mp hc
    refine ⟨Y,?_,?_⟩
    · unfold On at *
      unfold Y
      rw [div_pow,sq_abs,mul_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hc0),hZ]
    · rw [show c*Y = |c*Z| from mul_div_cancel₀ _ hc0]
      exact abs_nonneg _
  obtain ⟨t,z,ht,-,ht'⟩ := chord h H (by linarith)
  change (t-x)*(X-x)^2 = u*(X-x)+v-c*Y at ht'
  have hl : t < x := by
    have hm' : X-x ≤ (1-x)*X := by nlinarith
    have hu : u*(X-x)+v ≤ (|u| * (1-x)+v)*X := by
      linarith [mul_le_mul_of_nonneg_right (le_abs_self u) (show 0 ≤ X-x by linarith),
        mul_le_mul_of_nonneg_left hm' (abs_nonneg u),le_mul_of_one_le_right hv hX₀.le]
    unfold M₁ at hX₁
    rw [div_pow,sq_abs,div_lt_iff₀ (by positivity : 0 < c^2)] at hX₁
    have hY0 : X^3 ≤ Y^2 := by
      rw [H];linarith [mul_nonneg ha (sq_nonneg X),mul_nonneg (show 0 ≤ B by linarith) hp.le]
    have hy' : (|u| * (1-x)+v)*X < c*Y := by
      by_contra! hw
      have hsq := pow_le_pow_left₀ hY hw 2
      linarith [mul_lt_mul_of_pos_right hX₁ (show 0 < X^2 by positivity),
        mul_le_mul_of_nonneg_left hY0 (sq_nonneg c)]
    by_contra! htx
    linarith [mul_nonneg (sub_nonneg.mpr htx) (sq_nonneg (X-x))]
  refine ⟨t,z,ht,hl,?_,?_⟩
  · have hY₀ : |Y|^2 ≤ (1+A+B)*(X-x)^3 := by
      rw [sq_abs,H]
      have hg := pow_le_pow_left₀ hp.le (show X ≤ X-x by linarith) 3
      have hm2 : X ≤ X^2 := by nlinarith
      have hm3 : X^2 ≤ X^3 := by rw [pow_succ _ 2]; exact le_mul_of_one_le_right (sq_nonneg X) hX₀.le
      linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+A+B by linarith),
        mul_le_mul_of_nonneg_left hm3 ha,mul_le_mul_of_nonneg_left (hm2.trans hm3) (show 0 ≤ B by linarith)]
    apply decay hm he (sub_nonneg.mpr hl.le) hY₀ (a:=|u|) (b:=v) (c:=|c|) _
      (lt_trans hX₂ (by linarith))
    rw [←abs_mul]
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs u) (show 0 ≤ X-x by linarith),le_abs_self (c*Y)]
  · have hd := dsub (show d₂ x < d₂ X from (le_max_right _ _).trans_lt hD)
    have hy' : d₂ Y^2 ≤ 1*(d₂ X)^3 := by rw [one_mul,norm_y H hL]
    have he₁ : d₂ (x-t)*(d₂ X)^2 ≤ d₂ u * d₂ X + d₂ v + d₂ c * d₂ Y := by
      have hw := padicNorm.triangle_ineq (p:=2) (u*(X-x)+v) (-(c*Y))
      rw [←sub_eq_add_neg,←ht',padicNorm.neg,padicNorm.mul,dpow,hd,
        ←padicNorm.neg (p:=2) (t-x),neg_sub,padicNorm.mul] at hw
      have hv' := padicNorm.triangle_ineq (p:=2) (u*(X-x)) v
      rw [padicNorm.mul,hd] at hv'
      linarith
    exact decay hL.1.le hf (padicNorm.nonneg _) hy' he₁ hX₃
end ReciprocalSums.Diophantine.Dyadic
