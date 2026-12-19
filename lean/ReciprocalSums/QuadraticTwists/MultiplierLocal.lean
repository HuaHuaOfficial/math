import ReciprocalSums.Arithmetic.TwistedPlaces
import ReciprocalSums.QuadraticTwists.Exclude

/-!
# The rational multiplier away from old places

The good-prime valuation calculation takes place without adjoining any
roots. At the companion prime a single split component then rules out
the branch with the extra factor 2t.
-/
noncomputable section
namespace ReciprocalSums.Arithmetic.Twisted
open ReciprocalSums.TwistLocal

variable {p : ℕ} [hp : Fact p.Prime] {m l D w : ℚ_[p]}

theorem multiplier_good (ho : p≠2) (hm : ‖m‖=1) (hl : ‖l‖=1) (hd : ‖D‖=1)
    (he : l+m=1) (hw : w≠0)
    (h : Local l m D w 0 ∨ Local l m D 0 (2*w)) :
    Even w.valuation := by
  have even_x {x y : ℚ_[p]} (hx : x≠0)
      (hy : y^2=x*(x^2-2*D*(1+m)*x+D^2*l^2)) : Even x.valuation :=
    (good_case ho hm hl hd he hx hx (by rw [div_self hx];exact IsSquare.one) hy).1
  rcases h with ⟨x,y,hx,-,-,hy,a,c,h₁,h₂⟩|⟨x,y,hx,-,-,hy,a,c,h₁,h₂⟩
  · apply good_multiplier ho hd hm hl he (even_x hx hy) hw
    exact ⟨a,c,Or.inl ⟨by simpa [sqU] using h₁,by simpa [sqV] using h₂⟩⟩
  apply good_multiplier ho hd hm hl he (even_x hx hy) hw
  refine ⟨a,c,Or.inr ⟨?_,?_⟩⟩
  · rw [h₁];unfold sqU;ring
  rw [h₂];unfold sqV;ring

theorem multiplier_exclude (ho : p≠2) (hm : ‖m‖=1) (hl : ‖l‖=1) (he : l+m=1)
    (hs : IsSquare m) (ht : IsSquare l)
    (hns : ∀ r : ℚ_[p], r^2=m → ¬IsSquare (2*(1+r))) (hw : w≠0)
    (hc : IsSquare w ∨ IsSquare (w/(-(p:ℚ_[p]))))
    (h : Local l m p 0 (2*w)) : False := by
  obtain ⟨x,y,hx,hy,-,hy',hg⟩ := h
  have h₁ : quadNorm l 0 (2*w) = l*(2*w)^2 := by simp [quadNorm]
  have hn : quadNorm l 0 (2*w)≠0 := h₁.trans_ne
    (mul_ne_zero (norm_ne_zero_iff.mp (hl.trans_ne one_ne_zero))
      (pow_ne_zero 2 (mul_ne_zero (by norm_num) hw)))
  have hq : IsSquare (quadNorm l 0 (2*w)) := by rw [h₁]; exact ht.mul (IsSquare.sq _)
  have hx₂ := hq.div (norm_over_x hn he hy' hy hg)
  rw [div_div_cancel₀ hn] at hx₂
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp hs
  apply exclude_lift ho hm hl he hx₂ hr.symm (hns _ hr.symm) hc
  obtain ⟨a,c,h₁,h₂⟩ := hg
  refine ⟨a,c,?_,?_⟩
  · rw [h₁];unfold sqU;ring
  rw [h₂];unfold sqV;ring

end ReciprocalSums.Arithmetic.Twisted
