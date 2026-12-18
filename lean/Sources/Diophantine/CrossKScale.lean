import DotsCrossKCurve

/-! Scaling a three-root model without normalizing a rational root to 1.
The homomorphism is checked against the actual group law including tangents. -/
noncomputable section
namespace DotsLift.CrossPrime.Triad
open WeierstrassCurve
variable {k : Type} [Field k] {α β A B r : k}

private theorem smooth_rescale (hr : r ≠ 0) (hA : A=r^2*α) (hB : B=r^2*β)
    {x y : k} (h : (E α β).Nonsingular x y) : (E A B).Nonsingular (r^2*x) (r^3*y) := by
  rw [Affine.nonsingular_iff',equation] at h ⊢
  subst A
  subst B
  refine ⟨?_,?_⟩
  · linear_combination r^6*h.1
  rcases h.2 with hx | hy
  · left
    apply ne_of_eq_of_ne _ (mul_ne_zero (pow_ne_zero 4 hr) hx)
    simp only [E]
    ring
  · right
    apply ne_of_eq_of_ne _ (mul_ne_zero (pow_ne_zero 3 hr) hy)
    simp only [E]
    ring

def swivel (hr : r ≠ 0) (hA : A=r^2*α) (hB : B=r^2*β) :
    Points α β → Points A B
  | .zero => .zero
  | .some x y h => .some (r^2*x) (r^3*y) (smooth_rescale hr hA hB h)

variable (hr : r ≠ 0) (hA : A=r^2*α) (hB : B=r^2*β)
@[simp] theorem swivel_zero : swivel hr hA hB 0 = 0 := rfl
@[simp] theorem swivel_some {x y : k} (h : (E α β).Nonsingular x y) :
    swivel hr hA hB (.some x y h) =
      .some (r^2*x) (r^3*y) (smooth_rescale hr hA hB h) := rfl

include hr in
private theorem swivel_iff (x y u v : k) :
    (r^2*x=r^2*u ∧ r^3*y=(E A B).negY (r^2*u) (r^3*v)) ↔
      (x=u ∧ y=(E α β).negY u v) := by
  rw [neg_y,neg_y,←mul_neg]
  exact and_congr ⟨mul_left_cancel₀ (pow_ne_zero _ hr),congrArg (r^2*·)⟩
    ⟨mul_left_cancel₀ (pow_ne_zero _ hr),congrArg (r^3*·)⟩

variable [DecidableEq k]
include hr hA hB
theorem swivel_slope (x y u v : k) :
    (E A B).slope (r^2*x) (r^2*u) (r^3*y) (r^3*v) =
      r * (E α β).slope x u y v := by
  subst A
  subst B
  by_cases hx : x = u
  · have hx' : r^2*x=r^2*u := congrArg _ hx
    by_cases hy : y=(E α β).negY u v
    · have hy' : r^3*y=(E (r^2*α) (r^2*β)).negY (r^2*u) (r^3*v) := by
        rw [hy,neg_y,neg_y,mul_neg]
      rw [Affine.slope_of_Y_eq hx hy,Affine.slope_of_Y_eq hx' hy',mul_zero]
    have hy' : r^3*y ≠ (E (r^2*α) (r^2*β)).negY (r^2*u) (r^3*v) := by
      rw [neg_y,←mul_neg]
      rw [neg_y] at hy
      exact fun h => hy (mul_left_cancel₀ (pow_ne_zero _ hr) h)
    rw [Affine.slope_of_Y_ne hx hy,Affine.slope_of_Y_ne hx' hy',neg_y,neg_y,
      ←mul_neg,←mul_sub (r^3)]
    conv => rhs; rw [←mul_div_assoc,←mul_div_mul_left _ _ (pow_ne_zero 3 hr)]
    simp only [E]
    ring
  have hx' : r^2*x ≠ r^2*u := fun h => hx (mul_left_cancel₀ (pow_ne_zero _ hr) h)
  rw [Affine.slope_of_X_ne hx,Affine.slope_of_X_ne hx',←mul_sub (r^3),←mul_sub (r^2),
    ←mul_div_assoc]
  rw [show r^3*(y-v)=(r^2)*(r*(y-v)) by ring,mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

theorem swivel_add (P Q : Points α β) :
    swivel hr hA hB (P+Q) = swivel hr hA hB P + swivel hr hA hB Q := by
  cases P with
  | zero => rfl
  | some x y hx =>
    cases Q with
    | zero => rfl
    | some u v hu =>
      have he := swivel_iff (α:=α) (β:=β) (A:=A) (B:=B) hr x y u v
      by_cases hz : x=u ∧ y=(E α β).negY u v
      · rw [Affine.Point.add_of_Y_eq hz.1 hz.2,swivel_zero,swivel_some,swivel_some]
        exact (Affine.Point.add_of_Y_eq (he.mpr hz).1 (he.mpr hz).2).symm
      rw [Affine.Point.add_some hz,swivel_some,swivel_some,swivel_some,
        Affine.Point.add_some (mt he.mp hz),Affine.Point.some.injEq,swivel_slope hr hA hB]
      subst A
      subst B
      simp only [Affine.addY,Affine.negY,Affine.negAddY,Affine.addX,E]
      constructor <;> ring

def reframe (hr : r ≠ 0) (hA : A=r^2*α) (hB : B=r^2*β) : Points α β →+ Points A B where
  toFun := swivel hr hA hB
  map_zero' := rfl
  map_add' := swivel_add hr hA hB

theorem reframe_bijective : Function.Bijective (reframe hr hA hB) := by
  have ha' : α = (r⁻¹)^2*A := by rw [hA,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
  have hb' : β = (r⁻¹)^2*B := by rw [hB,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
  let g := swivel (inv_ne_zero hr) ha' hb'
  have hl : Function.LeftInverse g (reframe hr hA hB) := by
    intro P
    cases P with
    | zero => rfl
    | some x y hx =>
      change swivel (inv_ne_zero hr) ha' hb' (swivel hr hA hB (.some x y hx)) = _
      rw [swivel_some,swivel_some,Affine.Point.some.injEq,inv_pow,inv_pow,
        inv_mul_cancel_left₀ (pow_ne_zero _ hr),inv_mul_cancel_left₀ (pow_ne_zero _ hr)]
      exact ⟨rfl,rfl⟩
  have ht : Function.RightInverse g (reframe hr hA hB) := by
    intro P
    cases P with
    | zero => rfl
    | some x y hx =>
      change swivel hr hA hB (swivel (inv_ne_zero hr) ha' hb' (.some x y hx)) = _
      rw [swivel_some,swivel_some,Affine.Point.some.injEq,inv_pow,inv_pow,
        mul_inv_cancel_left₀ (pow_ne_zero _ hr),mul_inv_cancel_left₀ (pow_ne_zero _ hr)]
      exact ⟨rfl,rfl⟩
  exact ⟨hl.injective,ht.surjective⟩

end DotsLift.CrossPrime.Triad
#print axioms DotsLift.CrossPrime.Triad.swivel_slope
#print axioms DotsLift.CrossPrime.Triad.swivel_add
#print axioms DotsLift.CrossPrime.Triad.reframe_bijective
