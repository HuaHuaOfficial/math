import AstraLocalBits

/-!
# The quadratic Hilbert symbol at every finite rational place

The additive value 0 means the multiplicative sign +1. We use the
valuation and unit residue formulas, including the dyadic term.
-/
noncomputable section
namespace AstraHilbert
variable {p : ℕ} [hp : Fact p.Prime]

def Hodd (x y : ℚ_[p]) : ZMod 2 :=
  ord x * ord y * eta (-1:ℚ_[p]) + ord x * eta y + ord y * eta x

def Htwo (u v : ℚ_[2]) : ZMod 2 :=
  eps u * eps v + ord u * omg v + ord v * omg u

def H (x y : ℚ_[p]) : ZMod 2 :=
  if h : p=2 then Htwo (h ▸ x) (h ▸ y) else Hodd x y

variable {x y z : ℚ_[p]}

theorem H_two (u v : ℚ_[2]) : H u v=Htwo u v := by simp [H]

theorem H_odd (h : p≠2) (x y : ℚ_[p]) : H x y=Hodd x y := by simp [H,h]

theorem symm (x y : ℚ_[p]) : H x y=H y x := by
  by_cases h : p=2
  · subst p
    rw [H_two,H_two,Htwo,Htwo]
    ring
  rw [H_odd h,H_odd h,Hodd,Hodd]
  ring

theorem mul_left (hx : x≠0) (hy : y≠0) (z : ℚ_[p]) : H (x*y) z=H x z+H y z := by
  by_cases h : p=2
  · subst p
    rw [H_two,H_two,H_two,Htwo,Htwo,Htwo,ord_mul hx hy,eps_mul hx hy,omg_mul hx hy]
    ring
  rw [H_odd h,H_odd h,H_odd h,Hodd,Hodd,Hodd,ord_mul hx hy,eta_mul hx hy]
  ring

theorem mul_right (x : ℚ_[p]) (hy : y≠0) (hz : z≠0) : H x (y*z)=H x y+H x z := by
  rw [symm,mul_left hy hz,symm y,symm z]

theorem square_left (hx : x≠0) (hs : IsSquare x) (y : ℚ_[p]) : H x y=0 := by
  obtain ⟨u,rfl⟩ := hs
  have hu := (mul_ne_zero_iff.mp hx).1
  rw [mul_left hu hu,twice]

theorem square_right (x : ℚ_[p]) (hy : y≠0) (hs : IsSquare y) : H x y=0 := by
  rw [symm,square_left hy hs]

theorem inv_left (hx : x≠0) (y : ℚ_[p]) : H x⁻¹ y=H x y := by
  have h := mul_left (inv_ne_zero hx) hx y
  rw [inv_mul_cancel₀ hx,square_left one_ne_zero IsSquare.one] at h
  exact (eq_neg_of_add_eq_zero_left h.symm).trans (bit_neg _)

theorem div_left (hx : x≠0) (hy : y≠0) (z : ℚ_[p]) : H (x/y) z=H x z+H y z := by
  rw [div_eq_mul_inv,mul_left hx (inv_ne_zero hy),inv_left hy]

theorem div_right (x : ℚ_[p]) (hy : y≠0) (hz : z≠0) : H x (y/z)=H x y+H x z := by
  rw [symm,div_left hy hz,symm y,symm z]

theorem class_left (hx : x≠0) (hy : y≠0) (hs : IsSquare (x/y)) (z : ℚ_[p]) :
    H x z=H y z := by
  have h := square_left (div_ne_zero hx hy) hs z
  rw [div_left hx hy] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (bit_neg _)

theorem class_right (x : ℚ_[p]) (hy : y≠0) (hz : z≠0) (hs : IsSquare (y/z)) :
    H x y=H x z := by
  rw [symm, class_left hy hz hs,symm]

theorem eps_neg_one : eps (-1)=1 := by rw [eps,digit8_neg_one]; decide
theorem omg_neg_one : omg (-1)=0 := by rw [omg,digit8_neg_one]; decide

theorem self (x : ℚ_[p]) : H x x=H x (-1) := by
  by_cases h : p=2
  · subst p
    rw [H_two,H_two,Htwo,Htwo,eps_neg_one,omg_neg_one,ord_unit (show ‖(-1:ℚ_[2])‖=1 by simp),bit_sq,
      add_assoc,twice,add_zero,mul_one,mul_zero,zero_mul,add_zero,add_zero]
  rw [H_odd h,H_odd h,Hodd,Hodd,ord_unit (show ‖(-1:ℚ_[p])‖=1 by simp),bit_sq,
    add_assoc,twice,add_zero,mul_zero,zero_mul,zero_add,zero_mul,add_zero]

theorem self_neg (hx : x≠0) : H x (-x)=0 := by
  rw [←neg_one_mul x,mul_right x (neg_ne_zero.mpr one_ne_zero) hx,self x,twice]

theorem odd_even (hp' : p≠2) (hx : Even x.valuation) (hy : Even y.valuation) : H x y=0 := by
  rw [H_odd hp',Hodd,ord_even hx,ord_even hy]
  ring

theorem odd_units (hp' : p≠2) (hx : ‖x‖=1) (hy : ‖y‖=1) : H x y=0 := by
  rw [H_odd hp',Hodd,ord_unit hx,ord_unit hy]
  ring

theorem odd_nonsquare (hp' : p≠2) (hx : Odd x.valuation) (hy : ‖y‖=1)
    (hs : ¬IsSquare y) : H x y=1 := by
  rw [H_odd hp',Hodd,ord_odd hx,ord_unit hy,eta_nonsquare hp' hy hs]
  ring

end AstraHilbert
#print axioms AstraHilbert.symm
#print axioms AstraHilbert.mul_left
#print axioms AstraHilbert.self_neg
#print axioms AstraHilbert.odd_nonsquare
