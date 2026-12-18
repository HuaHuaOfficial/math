import AstraTwistBall

/-! Odd x-valuation forces a collision with one of the two nonzero roots
modulo p. The resulting obstruction is a nonsquare unit in ℚ_p. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTwistLocal
variable {p : ℕ} [hp : Fact p.Prime] {x y r m l u v : ℚ_[p]}

theorem norm_away {X : ℚ_[p]} (hu : ‖u‖=1) (h : 1≤‖X-u^2‖) :
    ‖X-u^2‖=max ‖X‖ 1 := by
  rcases le_or_gt ‖X‖ 1 with hx|hx
  · rw [max_eq_right hx]
    apply le_antisymm _ h
    rw [sub_eq_add_neg]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_neg,norm_pow,hu,one_pow]
    exact max_le hx le_rfl
  · rw [max_eq_left hx.le]
    exact Padic.norm_eq_of_norm_sub_lt_right (by
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_pow,hu,one_pow]
      exact hx)

theorem near_root {X : ℚ_[p]} (hx : Odd x.valuation) (hu : ‖u‖=1) (hv : ‖v‖=1)
    (he : y^2=x*((X-u^2)*(X-v^2))) :
    ‖X-u^2‖<1 ∨ ‖X-v^2‖<1 := by
  by_contra! h
  have hn : x≠0 := by intro e;rw [e,Padic.valuation_zero] at hx;exact (by decide : ¬Odd (0:ℤ)) hx
  have hh := (norm_away hu h.1).trans (norm_away hv h.2).symm
  have hu' : X-u^2≠0 := norm_pos_iff.mp (zero_lt_one.trans_le h.1)
  have hv' : X-v^2≠0 := norm_pos_iff.mp (zero_lt_one.trans_le h.2)
  have hval := congrArg Padic.valuation he
  rw [Padic.valuation_pow,Padic.valuation_mul hn (mul_ne_zero hu' hv'),
    Padic.valuation_mul hu' hv',val_eq hu' hv' hh] at hval
  obtain ⟨k,hk⟩ := hx
  norm_num at hval
  omega

theorem near_nonsquare (ho : p≠2) (hu : ‖u‖=1) (hn : ¬IsSquare u)
    (he : ‖x-u‖<1) : ‖x‖=1 ∧ ¬IsSquare x := by
  have h : ‖x-u‖<‖u‖ := by rw [hu]; exact he
  have hx := (Padic.norm_eq_of_norm_sub_lt_right h).trans hu
  have hx' : x≠0 := norm_ne_zero_iff.mp (by rw [hx];norm_num)
  refine ⟨hx,?_⟩
  intro hs
  have h' : ‖u-x‖<‖x‖ := by rw [hx,norm_sub_rev]; exact he
  exact hn (by simpa only [div_mul_cancel₀ _ hx'] using (close_square ho h').mul hs)

theorem root_conclusion (ho : p≠2) (hm : ‖m‖=1) (hl : ‖l‖=1) (hs : l+m=1)
    (hr : r^2=m) (hn : ¬IsSquare (2*(1+r))) (hc : ‖x-(1+r)^2‖<1) :
    ‖x+l‖=1 ∧ ¬IsSquare (x+l) := by
  have hu : ‖2*(1+r)‖=1 := by rw [norm_mul,norm2 ho,unit_root hm hl hs hr,one_mul]
  exact near_nonsquare ho hu hn (by
    rw [show x+l-2*(1+r)=x-(1+r)^2 by linear_combination hs+hr]
    exact hc)

theorem odd_case (ho : p≠2) (hm : ‖m‖=1) (hl : ‖l‖=1) (hs : l+m=1)
    (hq : IsSquare m) (hn : ∀ r : ℚ_[p], r^2=m → ¬IsSquare (2*(1+r)))
    (he : y^2=x*(x^2-2*(p:ℚ_[p])*(1+m)*x+(p:ℚ_[p])^2*l^2))
    (hx : Odd x.valuation) :
    ‖x/(p:ℚ_[p])+l‖=1 ∧ ¬IsSquare (x/(p:ℚ_[p])+l) := by
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hq
  have hr' : (-r)^2=m := by rw [neg_sq,hr]
  have hd : (p:ℚ_[p])≠0 := by exact_mod_cast hp.out.ne_zero
  have hf : (y/(p:ℚ_[p]))^2=x*((x/(p:ℚ_[p])-(1+r)^2)*(x/(p:ℚ_[p])-(1+ -r)^2)) := by
    rw [div_pow,he,show l=1-m by linear_combination hs,hr]
    field_simp
    ring
  rcases near_root hx (unit_root hm hl hs hr.symm) (unit_root hm hl hs hr') hf with h|h
  · exact root_conclusion ho hm hl hs hr.symm (hn r hr.symm) h
  · exact root_conclusion ho hm hl hs hr' (hn (-r) hr') h

end G5.AstraTwistLocal
end
#print axioms G5.AstraTwistLocal.near_root
#print axioms G5.AstraTwistLocal.root_conclusion
#print axioms G5.AstraTwistLocal.odd_case

