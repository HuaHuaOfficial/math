import ReciprocalSums.Arithmetic.IsoFormula

/-! Translation by (0,0) fixes the image under the quotient map. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves WeierstrassCurve
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]
  {m x y D : k}

theorem translate (hm : m≠0) (hl : m≠1) (hd : D= -1)
    (h : (E m).Nonsingular x y) (hx : x≠0) (j : (E m).Nonsingular 0 0) :
    phi hm hl hd (Affine.Point.some x y h + Affine.Point.some 0 0 j) =
      phi hm hl hd (.some x y h) := by
  let L := (E m).slope x 0 y 0
  have hs : L=y/x := by unfold L; rw [Affine.slope_of_X_ne hx]; simp
  have hz : (E m).addX x 0 L=m/x := by
    rw [Affine.addX,hs]
    simp only [E]
    field_simp
    linear_combination equation.mp h.1
  have hw : (E m).addY x 0 y L= -m*y/x^2 := by
    rw [Affine.addY,neg_y,Affine.negAddY,hz,hs]
    field_simp
    <;> ring
  have hn : (E m).addX x 0 L≠0 := by rw [hz];exact div_ne_zero hm hx
  rw [Affine.Point.add_of_X_ne hx,at_some hm hl hd _ hn,at_some hm hl hd h hx,
    Affine.Point.some.injEq,hz,hw]
  constructor <;> simp only [X,Y] <;> field_simp <;> ring

end ReciprocalSums.IsogenyArithmetic
