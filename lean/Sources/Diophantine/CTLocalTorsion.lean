import DotsCTEight
import AstraTorsion

/-!
# On the actual split Legendre curve over Q₂ the entire 2-primary torsion dies by 4
For a point Q with nonzero 2Q of order 2, the torsion square-class and a
secant computation force |x(Q)-1|₂=1/4.  In particular Q cannot itself be
twice any point over Q₂.  This uses no local or global duality theorem.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace DotsCT.LocalTwo
open DotsCurve FiveTermTwo AstraSelmer WeierstrassCurve
open scoped Classical

local notation "F" => ℚ_[2]

variable {m x y u : F} {K : ℕ} {ε m₀ : ℚ}

theorem quarter_x (h4:(1-m).valuation=4) (hu:u=1 ∨ u=m)
    (hx:x≠u) (he:y^2=x*(x-1)*(x-m))
    (hX:(E m).addX x u ((E m).slope x u y 0) = x) :
    ‖x-1‖=1/4 := by
  have hn := norm_v4 h4
  have hn' : ‖m-1‖=1/16 := (norm_sub_rev _ _).trans hn
  have hm := norm_one_close (show ‖m-1‖<1 by linarith)
  have he' : y^2=x*(x-u)*(x+u-1-m) := by
    rw [he];rcases hu with rfl|rfl <;> ring
  have hd := sub_ne_zero.mpr hx
  have hf : (E m).addX x u ((E m).slope x u y 0) = u+u*(2*u-1-m)/(x-u) := by
    rw [Affine.slope_of_X_ne hx]
    simp only [Affine.addX,E,zero_mul,sub_zero,add_zero]
    field_simp
    linear_combination he'
  have hs : (x-u)^2=u*(2*u-1-m) := by
    rw [hX] at hf
    rw [sq]
    exact (eq_div_iff hd).mp (by linear_combination hf)
  have hr : ‖u*(2*u-1-m)‖=1/16 := by
    rcases hu with hu|hu
    · rw [hu,one_mul,show (2:F)*1-1=1 by ring,hn]
    rw [hu,norm_mul,hm,one_mul,show 2*m-1-m=m-1 by ring,hn']
  have hv : ‖x-u‖=1/4 := by
    rw [←hs,norm_pow] at hr
    nlinarith [norm_nonneg (x-u)]
  rw [←hv]
  apply Padic.norm_eq_of_norm_sub_lt_right
  rw [show x-1-(x-u)=u-1 by ring,hv]
  rcases hu with hu|hu
  · rw [hu,sub_self,norm_zero];norm_num
  rw [hu,hn'];norm_num

theorem quarter_not_double (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    (Q:Points m) (ht:(Q+Q)+(Q+Q)=0) (hne:Q+Q≠0) (hd:Q∈doubled m) : False := by
  have hsq := ((doubled_iff hm hl Q).mp hd).1
  have ht' := ((doubled_iff hm hl (Q+Q)).mp ((mem_doubled _).mpr ⟨Q,rfl⟩)).2
  have aux (T:Points m) (he:Q+Q=T) (ht:T+T=0) (hn:T≠0)
      (hs:IsSquare (pair T).2) : False := by
    have hh : Q+T= -Q := by
      apply eq_neg_iff_add_eq_zero.mpr
      rw [show Q+T+Q=(Q+Q)+T by abel,he,ht]
    cases T with
    | zero => exact hn rfl
    | some u v hu =>
      have hv := nonsingular_y_zero hu ht
      subst v
      have hr : u=0 ∨ u=1 ∨ u=m := by
        simpa [mul_eq_zero,or_assoc,sub_eq_zero] using (equation.mp hu.1).symm
      rcases hr with rfl|hr
      · have he' : IsSquare ((-1:F)/1) := by
          simpa [pair,adjusted] using hs
        have hnear := close_of_square (show ‖(-1:F)‖=1 by simp) (norm_one) he'
        rw [show (-1:F)-1= -2 by ring,norm_neg,norm_two] at hnear
        norm_num at hnear
      cases Q with
      | zero => exact hne (zero_add _)
      | some x y h =>
        have hy : y≠0 := by
          intro h₀
          apply hne
          exact Affine.Point.add_self_of_Y_eq (by rw [neg_y,h₀,neg_zero])
        have hpt := equation.mp h.1
        have hx : x≠u := by
          intro ha
          apply pow_ne_zero 2 hy
          rw [hpt,ha,←equation.mp hu.1];ring
        have hx' : x≠0 := by
          intro h₀
          apply pow_ne_zero 2 hy
          rw [hpt,h₀];ring
        rw [Affine.Point.add_of_X_ne hx,Affine.Point.neg_some,Affine.Point.some.injEq] at hh
        have hq := quarter_x h4 hr hx hpt hh.1
        have hz : IsSquare (x/1) := by simpa [pair,adjusted,hx'] using hsq
        have hg := close_of_square (norm_one_close (show ‖x-1‖<1 by linarith)) norm_one hz
        exact hg.ne hq
  exact aux _ rfl ht hne ht'

theorem no_eight (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    (P:Points m) (hp:(8:ℕ) • P=0) : (4:ℕ) • P=0 := by
  rw [show (8:ℕ)=2*(2*2) by decide,mul_smul,mul_smul,two_smul,two_smul,two_smul] at hp
  rw [show (4:ℕ)=2*2 by decide,mul_smul,two_smul,two_smul]
  by_contra hn
  exact quarter_not_double hm hl h4 (P+P) hp hn ((mem_doubled _).mpr ⟨P,rfl⟩)

theorem bounded (hm:m≠0) (hl:m≠1) (h4:(1-m).valuation=4)
    (n:ℕ) (P:Points m) (hp:(2:ℕ)^n • P=0) : (4:ℕ) • P=0 := by
  induction n generalizing P with
  | zero =>
    rw [pow_zero,one_smul] at hp
    rw [hp,smul_zero]
  | succ n ih =>
    rw [pow_succ,mul_smul] at hp
    have hh := ih _ hp
    rw [←mul_smul,show (4:ℕ)*2=8 by decide] at hh
    exact no_eight hm hl h4 P hh

theorem sample_torsion (s:Sample K ε m₀) (n:ℕ) (P:Points (m₀:F))
    (hp:(2:ℕ)^n • P=0) : (4:ℕ) • P=0 :=
  let h := data s
  bounded h.1 h.2.1 h.2.2 n P hp

end DotsCT.LocalTwo

#print axioms DotsCT.LocalTwo.quarter_x
#print axioms DotsCT.LocalTwo.quarter_not_double
#print axioms DotsCT.LocalTwo.no_eight
#print axioms DotsCT.LocalTwo.sample_torsion
end