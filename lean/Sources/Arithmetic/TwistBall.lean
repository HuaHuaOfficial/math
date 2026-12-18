import DotsOdd

/-! Local calculation at the new twist prime. This file needs the odd
square ball only. All points are actual p-adic coordinates. -/
set_option autoImplicit false
noncomputable section
namespace G5.AstraTwistLocal
open FiveTermLocal
variable {p : ℕ} [hp : Fact p.Prime] {x y r m l u v : ℚ_[p]}

theorem norm2 (ho : p≠2) : ‖(2:ℚ_[p])‖=1 := by
  have hc := (Nat.coprime_primes hp.out Nat.prime_two).mpr ho
  simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff.mpr hc)

theorem val_eq (hx : x≠0) (hy : y≠0) (h : ‖x‖=‖y‖) :
    x.valuation=y.valuation := by
  have hn : (1:ℝ)<p := by exact_mod_cast hp.out.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hx,Padic.norm_eq_zpow_neg_valuation hy,
    zpow_right_inj₀ (by linarith : (0:ℝ)<p) hn.ne'] at h
  omega

theorem norm_ne_p_of_square (hs : IsSquare x) : ‖x‖≠‖(p:ℚ_[p])‖ := by
  intro he
  have hn : (p:ℚ_[p])≠0 := by exact_mod_cast hp.out.ne_zero
  have hx : x≠0 := norm_ne_zero_iff.mp (he.trans_ne (norm_ne_zero_iff.mpr hn))
  have h := val_eq hx hn he
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hs
  rw [hz,Padic.valuation_pow,Padic.valuation_p] at h
  norm_num at h
  omega

theorem close_square (ho : p≠2) (hn : ‖x-y‖<‖y‖) : IsSquare (x/y) := by
  have hy := (norm_nonneg _).trans_lt hn
  apply odd_square_ball ho
  rw [div_sub_one (norm_pos_iff.mp hy),norm_div]
  exact (div_lt_one hy).mpr hn

theorem unit_root (hm : ‖m‖=1) (hl : ‖l‖=1) (he : l+m=1) (hr : r^2=m) :
    ‖1+r‖=1 := by
  have hn : ‖r‖=1 := by
    rw [←hr,norm_pow] at hm
    nlinarith [norm_nonneg r]
  have hu : ‖1+r‖≤1 := by
    simpa only [norm_one,hn,max_self] using Padic.nonarchimedean (1:ℚ_[p]) r
  have hv : ‖1-r‖≤1 := by
    simpa only [sub_eq_add_neg,norm_neg,norm_one,hn,max_self] using
      Padic.nonarchimedean (1:ℚ_[p]) (-r)
  have hj : ‖1+r‖*‖1-r‖=1 := by
    rw [←norm_mul,show (1+r)*(1-r)=l by linear_combination -hr - he,hl]
  exact le_antisymm hu (by nlinarith [norm_nonneg (1+r)])

theorem square_component (ho : p≠2) (ht : ‖u‖=1) (hs : IsSquare x) :
    IsSquare (x-(p:ℚ_[p])*u^2) ∨
      IsSquare ((x-(p:ℚ_[p])*u^2)/(-(p:ℚ_[p]))) := by
  have hd : (p:ℚ_[p])≠0 := by exact_mod_cast hp.out.ne_zero
  have hu : u≠0 := norm_ne_zero_iff.mp (by rw [ht];norm_num)
  rcases lt_or_gt_of_ne (norm_ne_p_of_square hs) with h|h
  · right
    have e : ‖(x-(p:ℚ_[p])*u^2) - (-(p:ℚ_[p])*u^2)‖ < ‖-(p:ℚ_[p])*u^2‖ := by
      rw [show (x-(p:ℚ_[p])*u^2) - (-(p:ℚ_[p])*u^2)=x by ring,norm_mul,
        norm_neg,norm_pow,ht,one_pow,mul_one]
      exact h

    have h' := (close_square ho e).mul (IsSquare.sq u)
    convert h' using 1
    field_simp
  · left
    have hx : x≠0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
    have e : ‖(x-(p:ℚ_[p])*u^2)-x‖ < ‖x‖ := by
      rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_pow,ht,one_pow,mul_one]
      exact h
    simpa only [div_mul_cancel₀ _ hx] using (close_square ho e).mul hs

theorem square_case (ho : p≠2) (hm : ‖m‖=1) (hl : ‖l‖=1) (he : l+m=1)
    (hs : IsSquare x) (r : ℚ_[p]) (hr : r^2=m) :
    IsSquare (x-(p:ℚ_[p])*(1+r)^2) ∨
      IsSquare ((x-(p:ℚ_[p])*(1+r)^2)/(-(p:ℚ_[p]))) :=
  square_component ho (unit_root hm hl he hr) hs

end G5.AstraTwistLocal
end
#print axioms G5.AstraTwistLocal.square_component
#print axioms G5.AstraTwistLocal.square_case

