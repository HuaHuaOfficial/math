import ReciprocalSums.Diophantine.Curve
import ReciprocalSums.SelmerCompanions.JSplit

/-! Explicit geometric quotient from the exact split model E_m
to the nonsplit model ReciprocalSums.SelmerCompanions.J m D. The scale r satisfies r² = -D.
The point at infinity and the branch (0,0) both map to infinity. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Isog
open WeierstrassCurve
open scoped Classical
variable {k : Type} [Field k] {m D r x y : k}

def U (m r x : k) := r^2 * (x - (1+m) + m/x)
def V (m r x y : k) := r^3 * y * (1-m/x^2)

theorem lands (hr : r^2 = -D) (hx : x≠0) (he : y^2 = x*(x-1)*(x-m)) :
    (V m r x y)^2 = U m r x * ((U m r x)^2-2*D*(1+m)*U m r x+D^2*(1-m)^2) := by
  have hh : D = -(r^2) := by rw [hr,neg_neg]
  rw [hh,V,U,mul_pow,mul_pow,he]
  field_simp
  ring

theorem exists_x [IsAlgClosed k] [CharZero k] (hm : m≠0) (hr : r≠0) (X : k) :
    ∃ x : k, x≠0 ∧ U m r x = X := by
  let s := X/r^2+(1+m)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-4*m) (show 0<2 by decide)
  let a := (s+v)/2
  have ha : a^2 - s*a + m = 0 := by unfold a; linear_combination hv/4
  have hn : a ≠ 0 := by intro h;rw [h] at ha;exact hm (by simpa using ha)
  refine ⟨a,hn,?_⟩
  have hh : a + m/a = s := by field_simp;linear_combination ha
  rw [U,show a-(1+m)+m/a = X/r^2 by unfold s at hh;linear_combination hh,
    mul_div_cancel₀ _ (pow_ne_zero _ hr)]

variable [CharZero k]
variable (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -D)

include hm hl hd hr in
theorem image_smooth (h : (E m).Nonsingular x y) (hx : x≠0) :
    (ReciprocalSums.SelmerCompanions.J m D).Nonsingular (U m r x) (V m r x y) :=
  (ReciprocalSums.SelmerCompanions.smooth hm hl hd).mpr (lands hr hx (equation.mp h.1))

variable [DecidableEq k]

def mapPoint (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -D) :
    Points m → ReciprocalSums.SelmerCompanions.Points m D
  | .zero => .zero
  | .some x _ h => if hx : x=0 then .zero else .some _ _ (image_smooth hm hl hd hr h hx)

theorem map_some (h : (E m).Nonsingular x y) (hx : x≠0) :
    mapPoint hm hl hd hr (.some x y h) = .some _ _ (image_smooth hm hl hd hr h hx) :=
  dite_eq_right hx

theorem map_zeroX (h : (E m).Nonsingular 0 y) : mapPoint hm hl hd hr (.some 0 y h) = 0 :=
  dite_eq_left rfl

theorem map_kernel (P : Points m) (h : mapPoint hm hl hd hr P = 0) : P+P=0 := by
  cases P with
  | zero => rfl
  | some x y he =>
    by_cases hx : x = 0
    · subst x
      have hy : y=0 := sq_eq_zero_iff.mp (by rw [equation.mp he.1];ring)
      exact Affine.Point.add_of_Y_eq rfl (by rw [neg_y,hy,neg_zero])
    rw [map_some _ _ _ _ _ hx] at h
    cases h

theorem map_neg (P : Points m) :
    mapPoint hm hl hd hr (-P) = -(mapPoint hm hl hd hr P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [Affine.Point.neg_some]
    by_cases hx : x = 0
    · subst x
      rw [map_zeroX,map_zeroX,neg_zero]
    rw [map_some _ _ _ _ _ hx,map_some _ _ _ _ _ hx,Affine.Point.neg_some,
      Affine.Point.some.injEq,neg_y,ReciprocalSums.SelmerCompanions.neg_y]
    exact ⟨rfl,by unfold V;ring⟩

theorem map_surj [IsAlgClosed k] : Function.Surjective (mapPoint hm hl hd hr) := by
  rintro (_| ⟨X,Y,hP⟩)
  · exact ⟨0,rfl⟩
  have h₀ : r ≠ 0 := fun e => neg_ne_zero.mpr hd (by rw [←hr,e];simp)
  obtain ⟨a,ha,hx⟩ := exists_x hm h₀ X
  subst X
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (a*(a-1)*(a-m)) (show 0<2 by decide)
  have hy : (V m r a b)^2 = Y^2 := (lands hr ha hb).trans (ReciprocalSums.SelmerCompanions.equation.mp hP.1).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with h|h
  · refine ⟨.some _ _ ((smooth hm hl).mpr hb),?_⟩
    rw [map_some _ _ _ _ _ ha,Affine.Point.some.injEq]
    exact ⟨rfl,h⟩
  refine ⟨-(.some _ _ ((smooth hm hl).mpr hb) : Points m),?_⟩
  rw [map_neg,map_some _ _ _ _ _ ha,Affine.Point.neg_some,Affine.Point.some.injEq,
    ReciprocalSums.SelmerCompanions.neg_y,h,neg_neg]
  exact ⟨rfl,rfl⟩

end ReciprocalSums.EllipticCurves.Isog
