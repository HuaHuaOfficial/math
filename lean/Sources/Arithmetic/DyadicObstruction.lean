import AstraSteinberg
import AstraFrobOld

/-! The dyadic Hilbert obstruction and the explicit local splitting of −d. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraLocalTwo
open AstraHilbert

theorem no_two_squares {x y : ℚ_[2]} (h : x^2+y^2= -1) : False := by
  have hm : (-1 : ℚ_[2]) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have he : x^2-(-1)*y^2= -1 := by simpa only [neg_one_mul,sub_neg_eq_add] using h
  have hf := AstraHilbert.norm_zero hm (he.trans_ne hm)
  rw [he,H_two,Htwo,eps_neg_one,omg_neg_one,mul_zero,add_zero,add_zero,mul_one] at hf
  exact one_ne_zero hf

theorem minus_square {d : ℕ} (hm : d%8=7) : ∃ t : ℚ_[2], t^2= -(d:ℚ_[2]) := by
  obtain ⟨a,ha⟩ := show 8∣d+1 by omega
  have he : -(d:ℚ_[2])-1= -(2^3*(a:ℚ_[2])) := by
    have hc : (d:ℚ_[2])+1=8*a := by exact_mod_cast ha
    linear_combination -hc
  have hu : ‖(a:ℚ_[2])‖≤1 := by simpa using Padic.norm_int_le_one (p:=2) (a:ℤ)
  exact FiveTermTwo.square_close (x:= -(d:ℚ_[2])) (by
    rw [he,norm_neg,norm_mul,norm_pow,FiveTermTwo.norm_two]
    linarith)

end G5.AstraLocalTwo
#print axioms G5.AstraLocalTwo.no_two_squares
#print axioms G5.AstraLocalTwo.minus_square
