import DotsCrossPairs

/-! A single formula at both odd and even close places.  The two small
displacements are chosen before the use of Hensel. -/
namespace DotsLift.CrossPrime.Residue
set_option autoImplicit false
set_option maxHeartbeats 390000

variable {p : ℕ} [Fact p.Prime] {α β x y : ℚ_[p]}

theorem micro (hx : x ≠ 0) (hy : y ≠ 0) (hs : IsSquare x)
    (ha : IsSquare α) (hu : ‖α‖ = 1) (hy' : ‖y‖ < 1)
    (hg : ‖α-β‖ ≤ ‖y‖ * ‖(2:ℚ_[p])‖^4) : SplitChart α β x y := by
  let c := (α-β)/(8*y)
  let z := α+y*(c-2)^2
  have h₈ : (8:ℚ_[p]) ≠ 0 := by norm_num
  have hc : ‖c‖ ≤ ‖(2:ℚ_[p])‖ := by
    rw [show c = (α-β)/(8*y) by rfl,norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero h₈ hy))).mpr
    rw [norm_mul,show (8:ℚ_[p]) = 2^3 by norm_num,norm_pow]
    convert hg using 1
    ring
  have hsmall : ‖c-2‖ ≤ ‖(2:ℚ_[p])‖ := by
    rw [sub_eq_add_neg]
    exact (Padic.nonarchimedean _ _).trans (max_le hc (norm_neg _).le)
  have hz : ‖z-α‖ < Ball.rad p * ‖α‖ := by
    unfold z
    rw [add_sub_cancel_left,norm_mul,norm_pow,hu,mul_one]
    calc
      _ ≤ ‖y‖ * ‖(2:ℚ_[p])‖^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsmall _) (norm_nonneg _)
      _ < _ := mul_lt_of_lt_one_left (Ball.pos p) hy'
  have hs' : IsSquare z := by
    have hq := (Ball.near hz).2.2.mul ha
    rwa [div_mul_cancel₀ _ (nonzero hu)] at hq
  have he : z-β = y*(c+2)^2 := by
    have he0 : 8*y*c = α-β := mul_div_cancel₀ _ (mul_ne_zero h₈ hy)
    unfold z
    linear_combination -he0
  apply SplitChart.at_point (z:=z) hx hy (hs'.div hs)
    (SplitChart.ratio (t:=c-2) hy (by unfold z; ring))
  rw [he]
  convert (IsSquare.sq (c+2)).div hs using 1
  field_simp

theorem at_ramified (h2 : p ≠ 2) (ha : ‖α‖ < 1) (hb : ‖β‖ = 1)
    (hna : α ≠ 0) (hx : ‖x‖ = ‖α‖) (hy : y ≠ 0) (hs : IsSquare (x*y/(-β))) :
    SplitChart α β x y := by
  have hn := nonzero hb
  have hd : α ≠ β := fun he => (ha.trans_eq hb.symm).ne (congrArg norm he)
  let X := x/(α*β)
  let Y := y/(-α)
  have hX : ‖X‖ = 1 := by
    unfold X
    rw [norm_div,norm_mul,hb,mul_one,hx,div_self (norm_ne_zero_iff.mpr hna)]
  have hY := div_ne_zero hy (neg_ne_zero.mpr hna)
  have he : IsSquare (Y/X) := by
    have hi : Y/X = (x*y/(-β))*(β/x)^2 := by
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact norm_ne_zero_iff.mpr hna)
      unfold X Y
      field_simp
    rw [hi]
    exact hs.mul (IsSquare.sq _)
  have h' := (stripe h2 ha hb hX).retag (nonzero hX) (nonzero hX) (nonzero hX) hY
    (by rw [div_self (nonzero hX)]; exact IsSquare.one) he
  have h := SplitChart.mul hna hn hd (mul_ne_zero hna hn) (neg_ne_zero.mpr hna)
    (nonzero hX) hY (SplitChart.at_zero hna hn hd) h'
  change SplitChart α β (α * β * (x / (α * β))) (-α * (y / -α)) at h
  rwa [mul_div_cancel₀ _ (mul_ne_zero hna hn),mul_div_cancel₀ _ (neg_ne_zero.mpr hna)] at h

#print axioms micro
#print axioms at_ramified
end DotsLift.CrossPrime.Residue