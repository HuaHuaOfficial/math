import ReciprocalSums.QuadraticTwists.Chord
import ReciprocalSums.QuadraticTwists.Projection

/-!
# Untwisted D-image of the rational multiplier
-/
namespace ReciprocalSums.Arithmetic.Twisted
variable {k : Type*} [Field k] [CharZero k]
  {l m x y w a c u v p q s X D : k}

theorem D_of_shift (he : l+m=1) (hw : w≠0) (hn : quadNorm l p q≠0)
    (h₁ : w*(p^2-l*q^2)= -4*l)
    (h₂ : w*(2*p*q+2*q^2)=2*(x-l)+8)
    (hX : X=s^2-4+l-x) (hs : (s^2-x)*(x-l)=4*s*l+4*(x+l))
    (hσ : IsSquare X) : ReciprocalSums.Diophantine.Cover.D m w := by
  apply D_of_scalar he hσ
  apply scaled_back hn
  refine ⟨(2*l)/w,(2*s)/w,?_,?_⟩
  · unfold sqU
    rw [mul_zero,zero_mul,sub_zero]
    apply mul_left_cancel₀ hw
    calc
      _ = (2*l)^2-l*(2*s)^2 := by linear_combination (X-l)*h₁ - 2*l*h₂ - 4*l*hX
      _ = _ := by field_simp
  unfold sqV
  rw [zero_mul,mul_zero,zero_mul,add_zero,add_zero]
  apply mul_left_cancel₀ hw
  calc
    _ = 2*(2*l)*(2*s)+2*(2*s)^2 := by
      linear_combination 2*h₁+(X-l+4)*h₂+(2*(x-l)+8)*hX+2*hs
    _ = _ := by field_simp

theorem D_of_lambda (hl : l≠0) (he : l+m=1) (hw : w≠0)
    (h : Local l m (-1) 0 (2*w)) : ReciprocalSums.Diophantine.Cover.D m w := by
  obtain ⟨x,y,hx,hy,hu,h,g⟩ := h
  have hk : 2*w≠0 := mul_ne_zero (by norm_num) hw
  have hN : quadNorm l 0 (2*w)≠0 := by
    simpa [quadNorm] using mul_ne_zero hl (pow_ne_zero 2 hk)
  have hs := (IsSquare.sq (2*w)).div (norm_over_x hN he h hy g)
  rw [show (2*w)^2 / (quadNorm l 0 (2*w)/x)=x/l by
    simp only [quadNorm,zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_add]
    field_simp] at hs
  have hn := norm_nonzero he h hy
  rw [neg_one_mul,←sub_eq_add_neg] at hu
  have heq : y^2=x*((x-l)^2+4*x) := by linear_combination h+2*x^2*he
  obtain ⟨s,X,hX,hc,hσ⟩ := chord_scalar hl hx hu heq hs
  obtain ⟨a,c,h₁,h₂⟩ := g
  have h₀ : quadNorm l a c≠0 := by
    rw [h₁,h₂,sq_norm] at hn
    exact fun h => hn (by rw [h,zero_pow (by decide : 2≠0),mul_zero])
  unfold sqU at h₁
  unfold sqV at h₂
  apply D_of_shift (p:= -2*l*c) (q:=2*a+4*c) he hw _ _ _ hX hc hσ
  · rw [show quadNorm l (-2*l*c) (2*a+4*c)=4*l*quadNorm l a c by
      unfold quadNorm;ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hl) h₀
  · linear_combination 2*l*h₂
  linear_combination -2*h₁-4*h₂

omit [CharZero k] in
theorem scale_local {U V : k} (h : Scaled l U V u v) (g : Local l m D u v) :
    Local l m D U V := by
  obtain ⟨x,y,hx,hy,hu,hp,hb⟩ := g
  exact ⟨x,y,hx,hy,hu,hp,scaled_trans h hb⟩

theorem D_at_old (hl : l≠0) (he : l+m=1) (hD : D≠0) (hw : w≠0)
    (hs : IsSquare (-D)) (h : Scaled l w 0 u v ∨ Scaled l 0 (2*w) u v)
    (g : Local l m D u v) : ReciprocalSums.Diophantine.Cover.D m w := by
  have ht := untwist hD hs g
  rcases h with h|h
  · obtain ⟨x,y,hx,hy,-,hp,hb⟩ := scale_local h ht
    have hn : quadNorm l w 0≠0 := by simpa [quadNorm] using pow_ne_zero 2 hw
    have hc := (IsSquare.sq w).div (norm_over_x hn he hp hy hb)
    rw [show w^2/(quadNorm l w 0/x)=x by simp [quadNorm];field_simp] at hc
    rw [neg_one_mul,←sub_eq_add_neg,neg_mul_neg,mul_one] at hb
    exact D_of_scalar he hc hb
  exact D_of_lambda hl he hw (scale_local h ht)

end ReciprocalSums.Arithmetic.Twisted
