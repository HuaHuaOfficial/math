import ReciprocalSums.DyadicPlaces.Near

/-! Reaching any abscissa of the negative oval.  This first file is
the real gap lemma; it treats the endpoints and the interior together. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.Diophantine.Dyadic
lemma rsquare_sum (u v w : ℝ) :
    (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
  linarith [sq_nonneg (u-v),sq_nonneg (u-w),sq_nonneg (v-w)]

lemma rdecay {a b c H Z D d ε : ℝ}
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
    linarith [rsquare_sum (a*D) b (c*Z),mul_le_mul_of_nonneg_left hD2 (sq_nonneg a),
      mul_le_mul_of_nonneg_left hD3 (sq_nonneg b),mul_le_mul_of_nonneg_left hZ (sq_nonneg c)]
  rw [div_lt_iff₀ (by positivity)] at h
  by_contra! hεd
  linarith [mul_lt_mul_of_pos_right h (show 0 < D^3 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hε.le hεd 2) (show 0 ≤ D^4 by positivity)]


def diff (A B x y X Y : ℝ) : ℝ :=
  (3*x^2+2*A*x+B)*(X-x)+2*y^2-2*y*Y

/-- One chord strictly decreases the squared distance to any other
permitted abscissa. No lower bound for the ordinate is required. -/
theorem improve {A B x y t : ℝ} (ha : 0 ≤ A) (hb : 1 ≤ B) (hx : x < 0)
    (hy : y^2 = x^3+A*x^2+B*x) (ht : t^2+A*t+B ≤ 0) (hn : x ≠ t) :
    ∃ K : ℝ, ∀ X Y : ℝ, K < X → Y^2=X^3+A*X^2+B*X →
      ∃ Z : ℝ, (Z=Y ∨ Z= -Y) ∧
        ((x-t)*(X-x)^2+diff A B x y X Z)^2 < (x-t)^2*(X-x)^4 := by
  let h := t-x
  let u := 3*x^2+2*A*x+B
  let v := 2*y^2
  let c := 2*y
  let w := (h-x)/(-x)
  let b := |w|+2*|h|
  have hr : 0 < |h| := abs_pos.mpr (sub_ne_zero.mpr hn.symm)
  have hh : 0 < h^2 := by rw [←sq_abs];exact pow_pos hr 2
  have hx' : 0 < -x := neg_pos.mpr hx
  have hv : 0 ≤ v := by unfold v;positivity
  have hw : w*y^2 = -(h-x)*(x^2+A*x+B) := by
    unfold w
    rw [hy,show x^3+A*x^2+B*x = (x^2+A*x+B)*x by ring]
    field_simp [hx.ne]
    <;> ring
  have hu : -x*h^2 ≤ h*u+w*y^2 := by
    rw [hw]
    unfold h u
    linarith [mul_nonneg_of_nonpos_of_nonpos hx.le ht]
  let K₁ := (b*|y| *(1-x)/(2*|h|))^2
  let K₂ := 3*(|u|^2+v^2+|c|^2*(1+A+B))/|h|^2
  refine ⟨max 1 (max K₁ K₂),?_⟩
  intro X Y hX hY
  obtain ⟨hX0,hX'⟩ := max_lt_iff.mp hX
  obtain ⟨hX1,hX2⟩ := max_lt_iff.mp hX'
  have hXp : 0 < X := by linarith
  let D := X-x
  have hD : 1 ≤ D := by unfold D;linarith
  have hd : 0 < D := by linarith
  have hXD : X ≤ D := by unfold D;linarith
  have hY1 : X^3 ≤ Y^2 := by
    linarith [mul_nonneg ha (sq_nonneg X),mul_nonneg (show 0 ≤ B by linarith) hXp.le]
  have hY2 : |Y|^2 ≤ (1+A+B)*D^3 := by
    have h0 := pow_le_pow_left₀ hXp.le hXD 3
    have h2 : X ≤ X^2 := by nlinarith
    have h3 : X^2 ≤ X^3 := by rw [pow_succ X 2]; exact le_mul_of_one_le_right (sq_nonneg X) hX0.le
    rw [sq_abs,hY]
    linarith [mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1+A+B by linarith),
      mul_le_mul_of_nonneg_left h3 ha,mul_le_mul_of_nonneg_left (h2.trans h3) (show 0 ≤ B by linarith)]
  have hb0 : 0 ≤ b := by unfold b;positivity
  have hg : b*y^2*D ≤ 2*|h*y*Y| := by
    have h₁ : b*|y| *(1-x)*X ≤ 2*|h| *|Y| := by
      apply le_of_sq_le_sq _ (by positivity)
      unfold K₁ at hX1
      rw [div_pow, div_lt_iff₀ (by positivity)] at hX1
      rw [mul_pow,mul_pow (2*|h|),sq_abs]
      linarith [mul_lt_mul_of_pos_right hX1 (show 0 < X^2 by positivity),
        mul_le_mul_of_nonneg_left hY1 (sq_nonneg (2*|h|))]
    have h₂ : D ≤ (1-x)*X := by unfold D;nlinarith
    rw [abs_mul,abs_mul,←sq_abs y]
    linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ b*|y|^2 by positivity),
      mul_le_mul_of_nonneg_right h₁ (abs_nonneg y)]
  obtain ⟨Z,hZ,hs⟩ : ∃ Z : ℝ, (Z=Y ∨ Z= -Y) ∧ h*y*Z= -|h*y*Y| := by
    rcases le_total 0 (h*y*Y) with h0|h0
    · exact ⟨-Y,.inr rfl,by rw [mul_neg,abs_of_nonneg h0]⟩
    · exact ⟨Y,.inl rfl,by rw [abs_of_nonpos h0,neg_neg]⟩
  let δ := diff A B x y X Z
  have hpos : 0 < h*δ := by
    have hb' : w*D-2*h ≤ b*D := by
      unfold b
      linarith [mul_le_mul_of_nonneg_right (le_abs_self w) hd.le,neg_le_abs h,
        le_mul_of_one_le_right (abs_nonneg h) hD]
    change 0 < h*(u*D+v-c*Z)
    unfold v c
    linarith [mul_le_mul_of_nonneg_right hb' (sq_nonneg y),
      mul_le_mul_of_nonneg_right hu hd.le, mul_pos (mul_pos hx' hh) hd]
  have habs : |δ|/D^2 < |h| := by
    apply rdecay (H:=1+A+B) hD hr (by positivity) hY2 (a:=|u|) (b:=v) (c:=|c|) _
      (hX2.trans_le hXD)
    rw [div_mul_cancel₀ _ (by positivity)]
    change |u*D+v-c*Z| ≤ _
    have hZ' : |Z|=|Y| := by rcases hZ with rfl|rfl <;> simp
    calc
      _ ≤ |u*D+v|+|c*Z| := abs_sub _ _
      _ ≤ |u*D|+|v|+|c*Z| := add_le_add_left (abs_add_le _ _) _
      _ = _ := by rw [abs_of_nonneg hv,abs_mul u D,abs_mul c Z,abs_of_nonneg hd.le,hZ']
  refine ⟨Z,hZ,?_⟩
  rw [div_lt_iff₀ (by positivity)] at habs
  have hδ : 0 < |δ| := abs_pos.mpr (right_ne_zero_of_mul hpos.ne')
  have hsmall := mul_lt_mul_of_pos_left habs hδ
  rw [←pow_two,sq_abs,←mul_assoc,←abs_mul,mul_comm δ,abs_of_pos hpos] at hsmall
  change ((x-t)*D^2+δ)^2 < (x-t)^2*D^4
  rw [show x-t= -h by unfold h;ring]
  linarith [mul_pos hpos (sq_pos_of_pos hd)]

end ReciprocalSums.Diophantine.Dyadic
