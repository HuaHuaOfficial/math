import AstraTwistOdd
import AstraTwistGood
import AstraTwistMultiplier

/-! The local contradiction for a lift through the class of 2t. This
uses the two actual coefficient equations over the p-adic field. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTwistLocal

theorem divide_classes {F : Type*} [Field F] {w d z : F} (hd : d≠0) (hw : w≠0)
    (hs : IsSquare w ∨ IsSquare (w/d))
    (ht : IsSquare (w*z) ∨ IsSquare (w*z/d)) : IsSquare z ∨ IsSquare (z/d) := by
  rcases hs with hs|hs <;> rcases ht with ht|ht
  · left
    convert ht.div hs using 1
    field_simp
  · right
    convert ht.div hs using 1
    field_simp
  · right
    convert (ht.div hs).div (IsSquare.sq d) using 1
    field_simp
  · left
    convert ht.div hs using 1
    field_simp

variable {p : ℕ} [hp : Fact p.Prime] {x y m l w r a c : ℚ_[p]}

theorem odd_denominator (hn : ‖x‖=1) : ¬IsSquare (x/(-(p:ℚ_[p]))) := by
  intro hs
  have hd : (p:ℚ_[p])≠0 := by exact_mod_cast hp.out.ne_zero
  have h := hs.mul (IsSquare.sq (-(p:ℚ_[p])))
  apply norm_ne_p_of_square h
  rw [show x/(-(p:ℚ_[p])) * (-(p:ℚ_[p]))^2=x*(-(p:ℚ_[p])) by field_simp,
    norm_mul,hn,one_mul,norm_neg]

theorem component_ne (ht : ‖r‖=1) (hs : IsSquare x) : x-(p:ℚ_[p])*r^2≠0 := by
  intro h
  apply norm_ne_p_of_square hs
  rw [sub_eq_zero.mp h,norm_mul,norm_pow,ht,one_pow,mul_one]

theorem exclude_component (ho : p≠2) (ht : ‖r‖=1) (hs : IsSquare x)
    (hw : IsSquare w ∨ IsSquare (w/(-(p:ℚ_[p])))) (hn : ¬IsSquare (2*r))
    (h : x-(p:ℚ_[p])*r^2=w*(2*r)*a^2) : False := by
  have hd : (-(p:ℚ_[p]))≠0 := neg_ne_zero.mpr (by exact_mod_cast hp.out.ne_zero)
  have h' : x-(p:ℚ_[p])*r^2=(w*a^2)*(2*r) := h.trans (by ring)
  have hn' : w*a^2≠0 := by
    intro e
    apply component_ne ht hs
    rw [h',e,zero_mul]
  have hclass : IsSquare (w*a^2) ∨ IsSquare ((w*a^2)/(-(p:ℚ_[p]))) := by
    rcases hw with hw|hw
    · exact Or.inl (hw.mul (IsSquare.sq a))
    · exact Or.inr (by rw [mul_div_right_comm];exact hw.mul (IsSquare.sq a))
  have hb := square_component ho ht hs
  rw [h'] at hb
  exact (divide_classes hd hn' hclass hb).elim hn
    (odd_denominator (by rw [norm_mul,norm2 ho,ht,mul_one]))

theorem exclude_lift (ho : p≠2) (hm : ‖m‖=1) (hl : ‖l‖=1) (he : l+m=1)
    (hs : IsSquare x) (hr : r^2=m) (hn : ¬IsSquare (2*(1+r)))
    (hw : IsSquare w ∨ IsSquare (w/(-(p:ℚ_[p]))))
    (hb : ∃ a c : ℚ_[p], let A := a^2-l*c^2; let B := 2*a*c+2*c^2
      x+(p:ℚ_[p])*l=w*(-2*l*B) ∧ -2*(p:ℚ_[p])=w*(2*A+4*B)) : False := by
  obtain ⟨a,c,hu,hv⟩ := hb
  apply exclude_component (a:=a+c*(1+r)) ho (unit_root hm hl he hr) hs hw hn
  rw [show l=1-m by linear_combination he,←hr] at hu hv
  linear_combination hu+(1+r)*hv

end G5.AstraTwistLocal
end
#print axioms G5.AstraTwistLocal.divide_classes
#print axioms G5.AstraTwistLocal.exclude_component
#print axioms G5.AstraTwistLocal.exclude_lift

