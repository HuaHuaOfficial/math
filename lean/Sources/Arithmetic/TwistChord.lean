import AstraTwistedNorm
import DotsCover

/-!
# Removing the known old point with quadratic-algebra class 2t

The line through (x,y) and (l,-2l) meets the old cubic in a third
point with abscissa X. The chord identities are valid even at X=0
or at a zero of the other quadratic factor.
-/
namespace AstraTwisted
variable {k : Type*} [Field k] [CharZero k]
  {l m x y w a c u v p q : k}

omit [CharZero k] in
theorem scaled_back (hn : quadNorm l a c≠0)
    (h : Scaled l w 0 (sqU l u v a c) (sqV l u v a c)) :
    Scaled l w 0 u v := by
  let N := quadNorm l a c
  have hg : Scaled l (sqU l u v a c) (sqV l u v a c) (u*N^2) (v*N^2) :=
    ⟨a+2*c,-c,by unfold sqU sqV N quadNorm; ring,by unfold sqV sqU N quadNorm; ring⟩
  have ht := scaled_trans (scaled_trans h hg) (scaled_scalar _ _ _ N⁻¹)
  rwa [mul_assoc,mul_assoc,←mul_pow,mul_inv_cancel₀ (show N≠0 from hn),one_pow,
    mul_one,mul_one] at ht

theorem D_of_scalar (he : l+m=1) (hx : IsSquare x)
    (h : Scaled l w 0 (x-l) 2) : DotsCover.D m w := by
  obtain ⟨a,c,hu,hv⟩ := h
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp hx
  unfold sqU at hu
  unfold sqV at hv
  have h₁ : 1=w*c*(a+c) := by linear_combination hv/2
  have hn : a+c≠0 := fun h => one_ne_zero (by rw [h₁,h,mul_zero])
  have h₂ : x=w*a*(a+l*c) := by linear_combination hu+l*h₁
  have h₃ : w*(a+c)^2-1=w*(a+c)*a := by linear_combination -h₁
  have h₄ : w*(a+c)^2-m=w*(a+c)*(a+l*c) := by
    rw [show m=1-l by linear_combination he]
    linear_combination -(1-l)*h₁
  refine ⟨a+c,z*(w*(a+c)^2),hn,?_⟩
  rw [mul_pow,←hz,h₂,h₃,h₄]
  ring

omit [CharZero k] in
theorem chord_scalar (hl : l≠0) (hx : x≠0) (hu : x-l≠0)
    (hy : y^2=x*((x-l)^2+4*x)) (hs : IsSquare (x/l)) :
    ∃ s X : k, X=s^2-4+l-x ∧ (s^2-x)*(x-l)=4*s*l+4*(x+l) ∧ IsSquare X := by
  let s := (y+2*l)/(x-l)
  have he : y=s*(x-l)-2*l := by unfold s;field_simp;ring
  rw [he] at hy
  have h : (s^2-x)*(x-l)=4*s*l+4*(x+l) := by
    apply mul_left_cancel₀ hu
    linear_combination hy
  refine ⟨s,s^2-4+l-x,rfl,h,?_⟩
  have hv : s^2-4+l-x=(s+2)^2/(x/l) := by
    rw [eq_div_iff (div_ne_zero hx hl),←mul_div_assoc,div_eq_iff hl]
    linear_combination h
  rw [hv]
  exact (IsSquare.sq _).div hs

end AstraTwisted
#print axioms AstraTwisted.scaled_back
#print axioms AstraTwisted.D_of_scalar
#print axioms AstraTwisted.chord_scalar
