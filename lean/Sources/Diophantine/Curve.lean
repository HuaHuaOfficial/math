import DotsCover

/-! Split Kummer coordinates on the actual Mathlib group of points of
    E_m : y²=x(x−1)(x−m). Values at infinity and every 2-torsion point
    are handled without any division by zero. -/
namespace DotsCurve
open WeierstrassCurve DotsCover
variable {k : Type*} [Field k] {m a b x y z : k}

def E (m : k) : Affine k := ⟨0,-(1+m),0,m,0⟩
abbrev Points (m : k) := (E m).Point

theorem discriminant (m : k) : (E m).Δ=16*m^2*(1-m)^2 := by
  simp only [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring

theorem delta_ne [CharZero k] (hm : m≠0) (hl : m≠1) : (E m).Δ≠0 := by
  rw [discriminant]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hm))
    (pow_ne_zero _ (sub_ne_zero.mpr hl.symm))

theorem elliptic [CharZero k] (hm : m≠0) (hl : m≠1) : (E m).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (delta_ne hm hl)⟩

theorem equation : (E m).Equation x y ↔ y^2=x*(x-1)*(x-m) := by
  rw [Affine.equation_iff]
  simp only [E,zero_mul,add_zero]
  ring_nf

theorem smooth [CharZero k] (hm : m≠0) (hl : m≠1) :
    (E m).Nonsingular x y ↔ y^2=x*(x-1)*(x-m) :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero (delta_ne hm hl)).symm.trans equation

@[simp] theorem neg_y (m x y : k) : (E m).negY x y= -y := by
  simp [Affine.negY,E]

variable [DecidableEq k]

def adjusted (d x : k) := if x=0 then d else x

def pair {m : k} : Points m → k × k
  | .zero => (1,1)
  | .some x _ _ => (adjusted m x, adjusted (1-m) (x-1))

@[simp] theorem pair_zero (m : k) : pair (0 : Points m)=(1,1) := rfl

@[simp] theorem pair_some (h : (E m).Nonsingular x y) :
    pair (.some x y h)=(adjusted m x, adjusted (1-m) (x-1)) := rfl

@[simp] theorem pair_neg (P : Points m) : pair (-P)=pair P := by cases P <;> rfl

theorem pair_ne (hm : m≠0) (hl : m≠1) (P : Points m) :
    (pair P).1≠0 ∧ (pair P).2≠0 := by
  cases P with
  | zero => exact ⟨one_ne_zero,one_ne_zero⟩
  | some x y h =>
    have hl' : 1-m≠0 := sub_ne_zero.mpr hl.symm
    simp only [pair_some,adjusted]
    constructor <;> split <;> assumption

def Represents (P : Points m) (a b : k) : Prop :=
  IsSquare ((pair P).1/a) ∧ IsSquare ((pair P).2/b)

omit [DecidableEq k] in
theorem one_div_square (a : k) : IsSquare (1/a) ↔ IsSquare a := by
  exact ⟨fun h => by simpa using h.inv,fun h => by simpa using h.inv⟩

theorem kummer_of_point (P : Points m) (h : Represents P a b) : Kummer m a b := by
  cases P with
  | zero =>
    simp only [Represents,pair,one_div_square] at h
    exact .inl h
  | some x y hx =>
    by_cases h0 : x=0
    · subst x
      simp [Represents,pair,adjusted] at h
      exact .inr (.inl h)
    by_cases h1 : x=1
    · subst x
      have h' : IsSquare ((1:k)/a) ∧ IsSquare ((1-m)/b) := by
        simpa only [Represents,pair_some,adjusted,sub_self,ite_eq_left,ite_eq_right one_ne_zero] using h
      exact .inr (.inr (.inl ⟨(one_div_square _).mp h'.1,h'.2⟩))
    simp only [Represents,pair_some,adjusted,ite_eq_right h0,ite_eq_right (sub_ne_zero.mpr h1)] at h
    exact .inr (.inr (.inr ⟨x,y,h0,h1,equation.mp hx.1,h⟩))

theorem point_iff [CharZero k] (hm : m≠0) (hl : m≠1) :
    Kummer m a b ↔ ∃ P : Points m, Represents P a b := by
  refine ⟨?_,fun ⟨P,h⟩ => kummer_of_point P h⟩
  rintro (h | h | h | ⟨x,y,hx0,hx1,he,ha,hb⟩)
  · exact ⟨0, (one_div_square _).mpr h.1, (one_div_square _).mpr h.2⟩
  · have hs : (E m).Nonsingular 0 0 := (smooth hm hl).mpr (by ring)
    exact ⟨.some 0 0 hs,by simpa [Represents,pair,adjusted] using h⟩
  · have hs : (E m).Nonsingular 1 0 := (smooth hm hl).mpr (by ring)
    refine ⟨.some 1 0 hs,?_⟩
    simp only [Represents,pair_some,adjusted,sub_self,ite_eq_left,ite_eq_right one_ne_zero,one_div_square]
    exact h
  · refine ⟨.some x y ((smooth hm hl).mpr he),?_⟩
    simp only [Represents,pair_some,adjusted,ite_eq_right hx0,ite_eq_right (sub_ne_zero.mpr hx1)]
    exact ⟨ha,hb⟩

theorem cover_point [CharZero k] (hm : m≠0) (hl : m≠1) (ha : a≠0) (hb : b≠0) :
    Cover m a b ↔ ∃ P : Points m, Represents P a b :=
  (cover_iff_kummer ha hb hm hl).trans (point_iff hm hl)

end DotsCurve
#print axioms DotsCurve.elliptic
#print axioms DotsCurve.point_iff
#print axioms DotsCurve.cover_point
