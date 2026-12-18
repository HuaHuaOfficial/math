import Mathlib

/-!
# Coordinates in the quadratic algebra t² − 2t + l = 0

For l = 1-m these formulas use t = 1+√m.  Defining them over the
ground field also covers the split local algebra and avoids choosing
one of its two roots.
-/
namespace AstraTwisted
variable {k : Type*} [Field k] {l m D u v U V a c : k}

def quadNorm (l u v : k) : k := u^2+2*u*v+l*v^2

def sqU (l u v a c : k) : k :=
  u*(a^2-l*c^2)-l*v*(2*a*c+2*c^2)

def sqV (l u v a c : k) : k :=
  u*(2*a*c+2*c^2)+v*(a^2-l*c^2)+2*v*(2*a*c+2*c^2)

/-- Equality after multiplication by a square in the quadratic algebra. -/
def Scaled (l u v U V : k) : Prop :=
  ∃ a c : k, U=sqU l u v a c ∧ V=sqV l u v a c

theorem scaled_refl (l u v : k) : Scaled l u v u v :=
  ⟨1,0,by simp [sqU],by simp [sqV]⟩

theorem scaled_trans {w z : k} (h : Scaled l u v U V) (g : Scaled l U V w z) :
    Scaled l u v w z := by
  obtain ⟨a,c,rfl,rfl⟩ := h
  obtain ⟨b,d,rfl,rfl⟩ := g
  refine ⟨a*b-l*c*d,a*d+b*c+2*c*d,?_,?_⟩ <;> unfold sqU sqV <;> ring

theorem scaled_scalar (l u v a : k) : Scaled l u v (u*a^2) (v*a^2) :=
  ⟨a,0,by simp [sqU],by simp [sqV]⟩

theorem sq_norm (l u v a c : k) :
    quadNorm l (sqU l u v a c) (sqV l u v a c)=quadNorm l u v*(quadNorm l a c)^2 := by
  unfold quadNorm sqU sqV
  ring

theorem scaled_norm (h : Scaled l u v U V) (h₀ : quadNorm l u v≠0) :
    IsSquare (quadNorm l U V / quadNorm l u v) := by
  obtain ⟨a,c,rfl,rfl⟩ := h
  rw [sq_norm,mul_div_cancel_left₀ _ h₀]
  exact IsSquare.sq _

theorem sqU_norm (l u v a c : k) :
    sqU l u v a c*u=(u*a-l*v*c)^2-l*quadNorm l u v*c^2 := by
  unfold sqU quadNorm
  ring

theorem sqV_norm (l u v a c : k) :
    sqV l u v a c*v=(v*a+(u+2*v)*c)^2-quadNorm l u v*c^2 := by
  unfold sqV quadNorm
  ring

theorem scaled_map {K : Type*} [Field K] (f : k →+* K) (h : Scaled l u v U V) :
    Scaled (f l) (f u) (f v) (f U) (f V) := by
  obtain ⟨a,c,rfl,rfl⟩ := h
  exact ⟨f a,f c,by simp [sqU,map_ofNat],by simp [sqV,map_ofNat]⟩

theorem scaled_eval (h : Scaled l u v U V) {t : k} (ht : t^2=2*t-l) :
    ∃ z : k, U+V*t=(u+v*t)*z^2 := by
  obtain ⟨a,c,rfl,rfl⟩ := h
  refine ⟨a+c*t,?_⟩
  unfold sqU sqV
  linear_combination -(c^2*u+2*a*c*v+c^2*v*(t+2))*ht

/-- The general affine representative of the two-descent on the
quadratic twist of J by -D. -/
def Local (l m D u v : k) : Prop :=
  ∃ x y : k, x≠0 ∧ y≠0 ∧ x+D*l≠0 ∧
    y^2=x*(x^2-2*D*(1+m)*x+D^2*l^2) ∧ Scaled l u v (x+D*l) (-2*D)

theorem norm_at_point (he : l+m=1) {x y : k}
    (h : y^2=x*(x^2-2*D*(1+m)*x+D^2*l^2)) :
    x*quadNorm l (x+D*l) (-2*D)=y^2 := by
  unfold quadNorm
  linear_combination 2*D*x^2*he-h

theorem norm_nonzero (he : l+m=1) {x y : k}
    (h : y^2=x*(x^2-2*D*(1+m)*x+D^2*l^2)) (hy : y≠0) :
    quadNorm l (x+D*l) (-2*D)≠0 :=
  (mul_ne_zero_iff.mp ((norm_at_point he h).trans_ne (pow_ne_zero 2 hy))).2

theorem norm_over_x (h₀ : quadNorm l u v≠0) (he : l+m=1) {x y : k}
    (h : y^2=x*(x^2-2*D*(1+m)*x+D^2*l^2)) (hy : y≠0)
    (hb : Scaled l u v (x+D*l) (-2*D)) : IsSquare (quadNorm l u v/x) := by
  have h₁ := norm_nonzero he h hy
  have ht : IsSquare (x*quadNorm l (x+D*l) (-2*D)) := by
    rw [norm_at_point he h];exact IsSquare.sq y
  have hs := ht.div (scaled_norm hb h₀)
  rw [div_div_eq_mul_div,mul_right_comm,mul_div_cancel_right₀ _ h₁] at hs
  have hx := (mul_ne_zero_iff.mp ((norm_at_point he h).trans_ne (pow_ne_zero 2 hy))).1
  rw [show quadNorm l u v/x=x*quadNorm l u v/x^2 by field_simp]
  exact hs.div (IsSquare.sq _)

end AstraTwisted
#print axioms AstraTwisted.scaled_trans
#print axioms AstraTwisted.scaled_eval
#print axioms AstraTwisted.norm_over_x
