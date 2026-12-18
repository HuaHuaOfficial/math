import AstraTwistBall

/-! Sup norm on coefficients in the quadratic algebra with t² = 2t-l.
The proof treats split and inert primes together and does not use a
choice of a p-adic square root of m. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTwistLocal
variable {p : ℕ} [hp : Fact p.Prime] {x y m l D a c w u v : ℚ_[p]}

theorem sup_shift (a c : ℚ_[p]) :
    max ‖a+c‖ ‖c‖ = max ‖a‖ ‖c‖ := by
  apply le_antisymm (max_le (Padic.nonarchimedean _ _) (le_max_right _ _))
  refine max_le ?_ (le_max_right _ _)
  have h := Padic.nonarchimedean (a+c) (-c)
  rwa [add_neg_cancel_right,norm_neg] at h

theorem sup_scale (a c w : ℚ_[p]) :
    max ‖w*a‖ ‖w*c‖ = ‖w‖ * max ‖a‖ ‖c‖ := by
  rw [norm_mul,norm_mul,mul_max_of_nonneg _ _ (norm_nonneg w)]

theorem sup_times_t (ho : p≠2) (hl : ‖l‖=1) (u v : ℚ_[p]) :
    max ‖-2*l*v‖ ‖2*u+4*v‖ = max ‖u‖ ‖v‖ := by
  have hv : ‖2*v‖=‖v‖ := by rw [norm_mul,norm2 ho,one_mul]
  rw [show 2*u+4*v=2*(u+2*v) by ring, norm_mul,norm_mul,norm_neg,norm2 ho,
    hl,one_mul,one_mul,norm_mul,norm2 ho,one_mul,max_comm]
  simpa only [hv] using sup_shift u (2*v)

theorem sup_square_sqrt (ho : p≠2) (hm : ‖m‖=1) (a c : ℚ_[p]) :
    max ‖a^2+m*c^2‖ ‖2*a*c‖ = (max ‖a‖ ‖c‖)^2 := by
  have hm' : ‖m*c^2‖=‖c‖^2 := by rw [norm_mul,hm,norm_pow,one_mul]
  rw [norm_mul (2*a) c,norm_mul (2:ℚ_[p]) a,norm2 ho,one_mul]
  rcases lt_trichotomy ‖a‖ ‖c‖ with h | h | h
  · have e : ‖a^2+m*c^2‖ = ‖m*c^2‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [add_sub_cancel_right,norm_pow,hm']
      nlinarith [norm_nonneg a]
    rw [e,hm',max_eq_right h.le,max_eq_left]
    nlinarith [norm_nonneg c]
  · have e := Padic.nonarchimedean (a^2) (m*c^2)
    rw [norm_pow,hm',h,max_self] at e
    rw [h,max_self,←pow_two,max_eq_right e]
  · have e : ‖a^2+m*c^2‖=‖a^2‖ := by
      apply Padic.norm_eq_of_norm_sub_lt_right
      rw [add_sub_cancel_left,hm',norm_pow]
      nlinarith [norm_nonneg c]
    rw [e,norm_pow,max_eq_left h.le,max_eq_left]
    nlinarith [norm_nonneg a]

theorem sup_square_t (ho : p≠2) (hm : ‖m‖=1) (he : l+m=1) (a c : ℚ_[p]) :
    max ‖a^2-l*c^2‖ ‖2*a*c+2*c^2‖ = (max ‖a‖ ‖c‖)^2 := by
  rw [←sup_shift (a^2-l*c^2) (2*a*c+2*c^2),
    show a^2-l*c^2+(2*a*c+2*c^2)=(a+c)^2+m*c^2 by linear_combination -c^2*he,
    show 2*a*c+2*c^2=2*(a+c)*c by ring,
    sup_square_sqrt ho hm,sup_shift]

theorem even_norm_factor (hw : w≠0) (hu : u≠0) (he : Even u.valuation)
    (h : ‖u‖=‖w‖*‖v‖^2) : Even w.valuation := by
  have hv : v≠0 := by
    intro e
    rw [e,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at h
    exact hu (norm_eq_zero.mp h)
  have hh := val_eq hu (mul_ne_zero hw (pow_ne_zero 2 hv))
    (show ‖u‖=‖w*v^2‖ by rw [norm_mul,norm_pow,h])
  rw [Padic.valuation_mul hw (pow_ne_zero 2 hv),Padic.valuation_pow] at hh
  obtain ⟨k,hk⟩ := he
  refine ⟨k-v.valuation,?_⟩
  norm_num at hh
  omega

theorem even_sup_factor (hw : w≠0) (hx : Even x.valuation)
    (h : max ‖x‖ 1=‖w‖*(max ‖a‖ ‖c‖)^2) : Even w.valuation := by
  obtain ⟨u,hu,he,hn⟩ : ∃ u : ℚ_[p], u≠0 ∧ Even u.valuation ∧ ‖u‖=max ‖x‖ 1 := by
    rcases le_total ‖x‖ 1 with e|e
    · exact ⟨1,one_ne_zero,by rw [Padic.valuation_one];exact Even.zero,
        by rw [norm_one,max_eq_right e]⟩
    · exact ⟨x,norm_pos_iff.mp (zero_lt_one.trans_le e),hx,(max_eq_left e).symm⟩
  rw [←hn] at h
  rcases le_total ‖a‖ ‖c‖ with h'|h'
  · rw [max_eq_right h'] at h
    exact even_norm_factor hw hu he h
  · rw [max_eq_left h'] at h
    exact even_norm_factor hw hu he h

theorem good_multiplier (ho : p≠2) (hd : ‖D‖=1) (hm : ‖m‖=1) (hl : ‖l‖=1)
    (he : l+m=1) (hx : Even x.valuation) (hw : w≠0)
    (hb : ∃ a c : ℚ_[p], let A := a^2-l*c^2; let B := 2*a*c+2*c^2
      (x+D*l=w*A ∧ -2*D=w*B) ∨ (x+D*l=w*(-2*l*B) ∧ -2*D=w*(2*A+4*B))) :
    Even w.valuation := by
  obtain ⟨a,c,hb⟩ := hb
  refine even_sup_factor (a:=a) (c:=c) hw hx ?_
  have hj : max ‖x‖ 1=max ‖x+D*l‖ ‖-2*D‖ := by
    have hr := sup_shift x (D*l)
    have hu : ‖D*l‖=1 := by rw [norm_mul,hd,hl,mul_one]
    have hv : ‖-2*D‖=1 := by rw [norm_mul,norm_neg,norm2 ho,hd,mul_one]
    rw [hu] at hr
    rw [hv,hr]
  rw [hj]
  rcases hb with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂,sup_scale,sup_square_t ho hm he]
  · rw [h₁,h₂,sup_scale,sup_times_t ho hl,sup_square_t ho hm he]

end G5.AstraTwistLocal
end
#print axioms G5.AstraTwistLocal.sup_square_t
#print axioms G5.AstraTwistLocal.even_sup_factor
#print axioms G5.AstraTwistLocal.good_multiplier

