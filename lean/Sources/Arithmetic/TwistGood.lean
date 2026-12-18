import AstraTwistBall

/-! Unramified odd primes away from the twist. All parameters are in
the local field itself, so the twist coefficient can be any unit. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTwistLocal
open FiveTermLocal
variable {p : ℕ} [hp : Fact p.Prime] {x y m l D u v χ : ℚ_[p]}

theorem square_even {z : ℚ_[p]} (hs : IsSquare z) : Even z.valuation := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [hr,Padic.valuation_pow]
  exact ⟨r.valuation,by simp [two_mul]⟩

theorem transport_even (hx : x≠0) (hn : χ≠0) (hs : IsSquare (χ/x))
    (hv : Even x.valuation) : Even χ.valuation := by
  have hh := square_even hs
  rw [div_eq_mul_inv,Padic.valuation_mul hn (inv_ne_zero hx),Padic.valuation_inv] at hh
  simpa using hh.add hv

theorem good_x (ho : p≠2) (hm : ‖m‖=1) (hl : ‖l‖=1) (hd : ‖D‖=1)
    (hx : x≠0) (hy : y^2=x*(x^2-2*D*(1+m)*x+D^2*l^2)) :
    Even x.valuation := by
  have ht : ‖1+m‖≤1 := by
    simpa [hm] using Padic.nonarchimedean (1:ℚ_[p]) m
  apply even_good (a:= -(2*D*(1+m))) (b:=D^2*l^2) _ _ hx (y:=y)
  · rw [hy]
    ring
  · rw [norm_neg,norm_mul,norm_mul,norm2 ho,hd,one_mul,one_mul]
    exact ht
  · rw [norm_mul,norm_pow,norm_pow,hd,hl,one_pow,mul_one]

theorem even_or_small (hx : x≠0) (ht : ‖v‖=1) (hv : Even x.valuation) :
    Even (x+v).valuation ∨ ‖x+v‖<1 := by
  by_cases h : ‖x+v‖<1
  · exact Or.inr h
  left
  rcases (le_of_not_gt h).eq_or_lt with he|he
  · have h0 : x+v ≠0 := norm_ne_zero_iff.mp (by rw [← he];norm_num)
    rw [val_eq h0 one_ne_zero (by rw [norm_one,he]),Padic.valuation_one]
    exact Even.zero
  have hu : x+v≠0 := norm_pos_iff.mp (zero_lt_one.trans he)
  have hn : ‖x‖=‖x+v‖ := Padic.norm_eq_of_norm_sub_lt_right
    (by rw [show x-(x+v)= -v by ring,norm_neg,ht];exact he)
  rw [←val_eq hx hu hn]
  exact hv

theorem small_form (ho : p≠2) (hl : ‖l‖=1) (hv : ‖v‖=1) (hu : ‖u‖<1) :
    IsSquare ((u^2+2*u*v+l*v^2)/(l*v^2)) ∧ u^2+2*u*v+l*v^2 ≠ 0 := by
  have he : ‖l*v^2‖=1 := by rw [norm_mul,hl,norm_pow,hv,one_pow,mul_one]
  have hn : ‖(u^2+2*u*v+l*v^2)-l*v^2‖<‖l*v^2‖ := by
    rw [add_sub_cancel_right,he]
    apply (Padic.nonarchimedean _ _).trans_lt
    rw [norm_pow,norm_mul,norm_mul,norm2 ho,hv,mul_one,one_mul]
    exact max_lt (by nlinarith [norm_nonneg u]) hu
  exact ⟨close_square ho hn,norm_ne_zero_iff.mp (by
    rw [Padic.norm_eq_of_norm_sub_lt_right hn,he];norm_num)⟩

theorem transport_square (hx : x≠0) (hl : l≠0) (hv : v≠0) (hu : u≠0)
    (he : y^2=x*u) (hc : IsSquare (χ/x)) (hs : IsSquare (u/(l*v^2))) :
    IsSquare (l*χ) := by
  have h := ((hc.mul (IsSquare.sq y)).div hs).div (IsSquare.sq v)
  rw [he] at h
  convert h using 1
  field_simp

theorem good_case (ho : p≠2) (hm : ‖m‖=1) (hl : ‖l‖=1) (hd : ‖D‖=1)
    (he : l+m=1) (hx : x≠0) (hn : χ≠0) (hc : IsSquare (χ/x))
    (hy : y^2=x*(x^2-2*D*(1+m)*x+D^2*l^2)) :
    Even χ.valuation ∧ (Even (x+D*l).valuation ∨ IsSquare (l*χ)) := by
  have hg := good_x ho hm hl hd hx hy
  refine ⟨transport_even hx hn hc hg,?_⟩
  have hr : ‖D*l‖=1 := by rw [norm_mul,hd,hl,mul_one]
  rcases even_or_small hx hr hg with hu|hu
  · exact Or.inl hu
  right
  have hv : ‖-2*D‖=1 := by rw [norm_mul,norm_neg,norm2 ho,hd,mul_one]
  obtain ⟨hs,hn'⟩ := small_form ho hl hv hu
  apply transport_square hx (norm_ne_zero_iff.mp (by rw [hl];norm_num))
    (norm_ne_zero_iff.mp (by rw [hv];norm_num)) hn' _ hc hs (y:=y)
  rw [hy,show m=1-l by linear_combination he]
  ring

end G5.AstraTwistLocal
end
#print axioms G5.AstraTwistLocal.good_x
#print axioms G5.AstraTwistLocal.small_form
#print axioms G5.AstraTwistLocal.good_case

