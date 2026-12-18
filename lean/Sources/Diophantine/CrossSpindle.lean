import DotsCrossGood
import DotsCrossWeights

/-! Local transfer at a good place, and the zero unramified intersection
at the twisting prime. These statements include affine root points. -/
namespace DotsLift.CrossPrime.Residue
open Ball
set_option autoImplicit false
set_option maxHeartbeats 410000

variable {p : ℕ} [hp : Fact p.Prime] {α β x y d : ℚ_[p]}

theorem unit_rep (hx : x ≠ 0) (he : Even x.valuation) :
    ∃ v : ℚ_[p], v ≠ 0 ∧ ‖x*v^2‖ = 1 := by
  obtain ⟨k,hk⟩ := he
  have hp0 : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let v := (p:ℚ_[p]) ^ (-k)
  have hv : v ≠ 0 := zpow_ne_zero _ hp0
  refine ⟨v,hv,?_⟩
  have he : (x*v^2).valuation = 0 := by
    rw [Padic.valuation_mul hx (pow_ne_zero _ hv),Padic.valuation_pow,hk,Nat.cast_two]
    unfold v
    rw [Padic.valuation_zpow,Padic.valuation_p,mul_one]
    omega
  rw [Padic.norm_eq_zpow_neg_valuation (mul_ne_zero hx (pow_ne_zero _ hv)),he,neg_zero,zpow_zero]

theorem good_even (h2 : p ≠ 2) (ha : ‖α‖ = 1) (hb : ‖β‖ = 1)
    (hg : ‖α-β‖ = 1) (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : Even x.valuation) (ey : Even y.valuation) : SplitChart α β x y := by
  obtain ⟨v,hv,hv'⟩ := unit_rep hx ex
  obtain ⟨w,hw,hw'⟩ := unit_rep hy ey
  have h := (good h2 ha hb hg hv' hw').scale (inv_ne_zero (pow_ne_zero 2 hv))
    (inv_ne_zero (pow_ne_zero 2 hw)) (IsSquare.sq v).inv (IsSquare.sq w).inv
  rwa [mul_inv_cancel_right₀ (pow_ne_zero _ hv),mul_inv_cancel_right₀ (pow_ne_zero _ hw)] at h

theorem good_orders (ha : ‖α‖ = 1) (hb : ‖β‖ = 1) (hg : ‖α-β‖ = 1)
    (h : SplitChart α β x y) : Even x.valuation ∧ Even y.valuation := by
  have hn : ‖-α‖ = 1 := by rw [norm_neg,ha]
  have hd : ‖β-α‖ = 1 := by rw [norm_sub_rev,hg]
  exact ⟨first_even h (nonzero ha) (val0 ha) (ha.trans hb.symm),
    first_even h.shift (nonzero hn) (val0 hn) (hn.trans hd.symm)⟩

theorem twist_good (ha : ‖α‖ = 1) (hb : ‖β‖ = 1) (hg : ‖α-β‖ = 1) (hd : ‖d‖ = 1)
    (h : SplitChart (d*α) (d*β) x y) : Even x.valuation ∧ Even y.valuation :=
  good_orders (α:=d*α) (β:=d*β) (by rw [norm_mul,hd,ha,one_mul]) (by rw [norm_mul,hd,hb,one_mul])
    (by rw [← mul_sub,norm_mul,hd,hg,one_mul]) h

theorem twist_ramified (h2 : p ≠ 2) (ha : α ≠ 0)
    (hodd : ¬ Even α.valuation) (hb : ‖β‖ = ‖α‖)
    (ex : Even x.valuation) (ey : Even y.valuation) (h : SplitChart α β x y) :
    IsSquare x ∧ IsSquare y := by
  rcases h with h|⟨z,i,j,l,hi,hj,hl⟩
  · exact h
  have ht : ‖α‖ < ‖z‖ := by
    rcases lt_trichotomy ‖α‖ ‖z‖ with h|h|h
    · exact h
    · exact False.elim (hodd ((even_eq (i:=i) (x:=x) ha (by rw [← hi,h])).mp ex))
    · exact False.elim (hodd ((even_eq (i:=j) (x:=y) ha
        (by rw [← hj,sub_max h.ne,max_eq_right h.le])).mp ey))
  obtain ⟨h₁,hz,hs⟩ := odd_near (x:=z-α) (y:=z) h2 (by simpa using ht)
  obtain ⟨h₂,_,hu⟩ := odd_near (x:=z-β) (y:=z) h2 (by simpa only [sub_right_comm z β z,
    sub_self,zero_sub,norm_neg,hb] using ht)
  have hv : IsSquare ((z-β)/(z-α)) := by
    simpa only [div_div_div_cancel_right₀ hz] using hu.div hs
  have hx : IsSquare x := by
    rw [hl,hj] at hv
    exact SplitChart.paired_drop (i:=j) (j:=l) (y:=y) (by rwa [← hj]) (by rwa [← hl]) hv
  have hsz : IsSquare z := by rw [hi]; exact hx.mul (IsSquare.sq _)
  exact ⟨hx,SplitChart.drop_square h₁ hj (by simpa only [div_mul_cancel₀ _ hz] using hs.mul hsz)⟩

#print axioms good_even
#print axioms twist_good
#print axioms twist_ramified
end DotsLift.CrossPrime.Residue
