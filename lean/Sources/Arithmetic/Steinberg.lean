import AstraSymbol

/-!
# Steinberg and norm identities for the local Hilbert symbol
-/
noncomputable section
namespace AstraHilbert
variable {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]}

theorem near_one (hx : ‖x‖<1) : ‖1-x‖=1 := by
  have h : ‖1-x-1‖ < ‖(1 : ℚ_[p])‖ := by simpa
  exact (Padic.norm_eq_of_norm_sub_lt_right h).trans norm_one

theorem val_pos (hx : x≠0) (h : ‖x‖<1) : 0<x.valuation := by
  have hv := (Padic.norm_le_one_iff_val_nonneg x).mp h.le
  have hn : x.valuation≠0 := by
    intro he
    rw [Padic.norm_eq_zpow_neg_valuation hx,he,neg_zero,zpow_zero] at h
    exact lt_irrefl _ h
  omega

theorem reconstruct (n : ℕ) (hx : x.valuation=n) :
    x=(p:ℚ_[p])^n*(part x:ℚ_[p]) := by
  have hn : (p:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [coe_part,hx,zpow_neg,zpow_natCast]
  field_simp

section Dyadic
variable {u : ℚ_[2]}

theorem digit8_sub (n : ℕ) (hu : ‖u‖<1) (hn : u.valuation=n) :
    digit8 (1-u)=1-2^n*digit8 u := by
  have he : part (1-u)=1-(2:ℤ_[2])^n*part u := by
    apply PadicInt.ext
    rw [part_unit (near_one hu),PadicInt.coe_sub,PadicInt.coe_one,PadicInt.coe_mul,
      PadicInt.coe_pow,show ((2:ℤ_[2]):ℚ_[2])=((2:ℕ):ℚ_[2]) from PadicInt.coe_natCast 2]
    exact congrArg (fun y : ℚ_[2] => 1-y) (reconstruct n hn)
  unfold digit8
  rw [he,map_sub,map_one,map_mul,map_pow,map_ofNat]

theorem dyadic_small (h₀ : u≠0) (hu : ‖u‖<1) : H u (1-u)=0 := by
  let n := u.valuation.toNat
  have hv := val_pos h₀ hu
  have hn : u.valuation=n := (Int.toNat_of_nonneg hv.le).symm
  have hpos : 0<n := by omega
  rw [H_two,Htwo,ord_unit (near_one hu),zero_mul,add_zero,
    eps,eps,omg,digit8_sub n hu hn,ord,hn,Int.cast_natCast]
  rcases (show n=1 ∨ n=2 ∨ 3≤n by omega) with h|h|h
  · rw [h]
    exact (show ∀ a : ZMod 8, IsUnit a →
      e₄ a*e₄ (1-2^1*a)+((1:ℕ):ZMod 2)*e₈ (1-2^1*a)=0 by decide) _ (digit8_unit h₀)
  · rw [h]
    exact (show ∀ a : ZMod 8, IsUnit a →
      e₄ a*e₄ (1-2^2*a)+((2:ℕ):ZMod 2)*e₈ (1-2^2*a)=0 by decide) _ (digit8_unit h₀)
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,pow_add,show (2:ZMod 8)^3=0 by decide,zero_mul,
      zero_mul,sub_zero,show e₄ 1=0 by decide,show e₈ 1=0 by decide,
      mul_zero,mul_zero,zero_add]
end Dyadic

theorem small (hx : x≠0) (h : ‖x‖<1) : H x (1-x)=0 := by
  by_cases h₂ : p=2
  · subst p
    exact dyadic_small hx h
  have hs : IsSquare (1-x) := FiveTermLocal.odd_square_ball h₂ (by simpa)
  exact square_right x (norm_ne_zero_iff.mp ((near_one h).trans_ne one_ne_zero)) hs

theorem steinberg (hx : x≠0) (hy : 1-x≠0) : H x (1-x)=0 := by
  rcases lt_trichotomy ‖x‖ 1 with h|h|h
  · exact small hx h
  · have h₁ (hh : ‖1-x‖<1) : H x (1-x)=0 := by
      have hz := small hy hh
      rwa [sub_sub_cancel,symm] at hz
    by_cases h₂ : p=2
    · subst p
      exact h₁ (by rw [norm_sub_rev];exact FiveTermTwo.unit_sub_one h)
    have hu : ‖1-x‖≤1 := by
      rw [sub_eq_add_neg]
      exact (Padic.nonarchimedean _ _).trans (max_le (norm_one.le) (by rw [norm_neg,h]))
    rcases lt_or_eq_of_le hu with hl|he
    · exact h₁ hl
    exact odd_units h₂ h he
  have hi : ‖x⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have h₁ := small (inv_ne_zero hx) hi
  rw [inv_left hx] at h₁
  have h₂ := norm_ne_zero_iff.mp ((near_one hi).trans_ne one_ne_zero)
  rw [show 1-x= -x*(1-x⁻¹) by field_simp;ring,
    mul_right x (neg_ne_zero.mpr hx) h₂,self_neg hx,h₁,zero_add]

theorem norm_zero {a b d : ℚ_[p]} (hd : d≠0) (hz : a^2-d*b^2≠0) :
    H d (a^2-d*b^2)=0 := by
  by_cases hb : b=0
  · rw [hb] at hz ⊢
    simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,sub_zero] at hz ⊢
    exact square_right d hz (IsSquare.sq _)
  by_cases ha : a=0
  · rw [ha,zero_pow (by decide : (2:ℕ)≠0),zero_sub,←neg_mul,
      mul_right d (neg_ne_zero.mpr hd) (pow_ne_zero 2 hb),self_neg hd,
      square_right _ (pow_ne_zero 2 hb) (IsSquare.sq _),zero_add]
  let t := d*(b/a)^2
  have ht : t≠0 := mul_ne_zero hd (pow_ne_zero 2 (div_ne_zero hb ha))
  have he : a^2-d*b^2=a^2*(1-t) := by unfold t; field_simp
  have ht' : 1-t≠0 := (mul_ne_zero_iff.mp (he ▸ hz : a^2*(1-t)≠0)).2
  have hs := steinberg ht ht'
  have hq := pow_ne_zero 2 (div_ne_zero hb ha)
  rw [show t=d*(b/a)^2 from rfl] at hs
  rw [mul_left hd hq,square_left hq (IsSquare.sq _),add_zero] at hs
  rw [he,mul_right d (pow_ne_zero 2 ha) ht',square_right d (pow_ne_zero 2 ha)
    (IsSquare.sq _),zero_add]
  exact hs

end AstraHilbert
#print axioms AstraHilbert.steinberg
#print axioms AstraHilbert.norm_zero
