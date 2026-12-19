import ReciprocalSums.Arithmetic.IsoSecant

/-! The group law for pairs with distinct finite quotient coordinates. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves WeierstrassCurve
open ReciprocalSums.SelmerCompanions (J)
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]
  {m x y u v D : k}

theorem generic_add (hm : m≠0) (hl : m≠1) (hd : D= -1)
    (h : (E m).Nonsingular x y) (j : (E m).Nonsingular u v)
    (hx : x≠0) (hu : u≠0) (hne : x≠u) (hmu : x*u≠m) :
    phi hm hl hd (Affine.Point.some x y h + Affine.Point.some u v j) =
    phi hm hl hd (.some x y h) + phi hm hl hd (.some u v j) := by
  let L := (E m).slope x u y v
  let c := y-L*x
  let z := (E m).addX x u L
  let w := (E m).addY x u y L
  have hX := distinct hx hu hne hmu
  have hy : y=L*x+c := by unfold c;ring
  have hv : v=L*u+c := by
    unfold c L
    rw [Affine.slope_of_X_ne hne]
    field_simp
    <;> ring
  have hc := int_nonzero h j hx hu hX hy hv
  have hz : z=L^2+(1+m)-x-u := by simp only [z,Affine.addX,E];ring
  obtain ⟨hs,hp⟩ := vieta h j hne hy hv hz
  have hn : z≠0 := fun e => pow_ne_zero 2 hc (by rw [← hp,e,mul_zero])
  obtain ⟨hzw,he⟩ : ∃ hzw : (E m).Nonsingular z w,
      Affine.Point.some x y h + Affine.Point.some u v j = .some z w hzw := by
    rw [Affine.Point.add_of_X_ne hne]
    exact ⟨_,rfl⟩
  have hw : -w=L*z+c := by
    unfold w z c
    rw [Affine.addY,neg_y,Affine.negAddY]
    ring
  have hj : (E m).Nonsingular z (-w) :=
    (smooth hm hl).mpr ((neg_sq w).trans (equation.mp hzw.1))
  have hw' := line hj hn hc hw
  rw [show Y m z (-w)= -Y m z w by unfold Y; ring] at hw'
  have he₁ := line h hx hc hy
  have he₂ := line j hu hc hv
  have hL : (J m D).slope (X m x) (X m u) (Y m x y) (Y m u v)=slope m L c := by
    rw [Affine.slope_of_X_ne hX,div_eq_iff (sub_ne_zero.mpr hX),he₁,he₂]
    ring
  have hZ : (J m D).addX (X m x) (X m u) (slope m L c) = X m z := by
    rw [horizontal hx hu hn hc hz hs hp,Affine.addX]
    simp only [J,hd]
    ring
  rw [he,at_some hm hl hd hzw hn,at_some hm hl hd h hx,at_some hm hl hd j hu,
    Affine.Point.add_of_X_ne hX,Affine.Point.some.injEq,hL]
  refine ⟨hZ.symm,?_⟩
  rw [Affine.addY,ReciprocalSums.SelmerCompanions.neg_y,Affine.negAddY,hZ,he₁]
  linear_combination -hw'

end ReciprocalSums.IsogenyArithmetic
