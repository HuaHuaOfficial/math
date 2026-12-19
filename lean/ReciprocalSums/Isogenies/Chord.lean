import ReciprocalSums.Isogenies.Secant

/-! Addition along a generic secant. Its complement for a fixed
nonkernel summand excludes only finitely many geometric points. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Isog
open WeierstrassCurve
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [DecidableEq k]
  {m D r x u y v : k}

omit [CharZero k] in
theorem secant_data (h₁ : (E m).Equation x y) (h₂ : (E m).Equation u v) (h : x≠u) :
    let l := (E m).slope x u y v
    let z := (E m).addX x u l
    let b := y-l*x
    x+u+z=1+m+l^2 ∧ x*u+x*z+u*z=m-2*l*b ∧ x*u*z=b^2 ∧ v=l*u+b := by
  have e := Affine.addPolynomial_slope h₁ h₂ (fun a => h a.1)
  rw [Affine.addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at e
  have hs := congrArg Cubic.b e
  have hc := congrArg Cubic.c e
  have hp := congrArg Cubic.d e
  let l := (E m).slope x u y v
  let z := (E m).addX x u l
  let b := y-l*x
  change -l^2-0*l+ -(1+m) = -(x+u+z) at hs
  change 2*x*l^2+(0*x-2*y-0)*l+(-0*y+m) = x*u+x*z+u*z at hc
  change -x^2*l^2+(2*x*y+0*x)*l-(y^2+0*y-0) = -(x*u*z) at hp
  change x+u+z=1+m+l^2 ∧ x*u+x*z+u*z=m-2*l*b ∧ x*u*z=b^2 ∧ v=l*u+b
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination hs
  · unfold b;linear_combination -hc
  · unfold b;linear_combination hp
  have hl : l*(x-u)=y-v := by
    rw [show l = (y-v)/(x-u) from Affine.slope_of_X_ne h,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
  unfold b
  linear_combination hl

theorem map_secant (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2 = -D)
    (h₁ : (E m).Nonsingular x y) (h₂ : (E m).Nonsingular u v)
    (hx : x≠0) (hu : u≠0) (h : x≠u) (ht : x*u≠m) :
    mapPoint hm hl hd hr (.some x y h₁ + .some u v h₂) =
      mapPoint hm hl hd hr (.some x y h₁) + mapPoint hm hl hd hr (.some u v h₂) := by
  let l := (E m).slope x u y v
  let z := (E m).addX x u l
  let w := (E m).addY x u y l
  let b := y-l*x
  have hh : ¬(x=u ∧ y=(E m).negY u v) := fun h' => h h'.1
  obtain ⟨hs,hc,hp,hv⟩ := secant_data h₁.1 h₂.1 h
  have hb : b≠0 := intercept_ne hx hu ht hc hp
  have hz : z≠0 := fun hz => hb (sq_eq_zero_iff.mp (hp.symm.trans (by change x*u*z=0; rw [hz,mul_zero])))
  have h₀ : r≠0 := fun e => neg_ne_zero.mpr hd (by rw [←hr,e];simp)
  have hd' := separated h₀ hx hu h ht
  have hw : w = -(l*z+b) := by
    unfold w z b
    rw [Affine.addY,neg_y,Affine.negAddY]
    ring
  have hy₁ := transport_line (r:=r) hx hb (show y=l*x+b by unfold b;ring) (equation.mp h₁.1)
  have hy₂ := transport_line (r:=r) hu hb hv (equation.mp h₂.1)
  have hz' : w^2=z*(z-1)*(z-m) := equation.mp (Affine.nonsingular_add h₁ h₂ hh).1
  have hy₃ := transport_line (r:=r) hz hb (show -w=l*z+b by rw [hw,neg_neg])
    (by rw [neg_sq];exact hz')
  have hv₃ : V m r z (-w) = -V m r z w := by unfold V;ring
  rw [hv₃] at hy₃
  have ht' : (ReciprocalSums.SelmerCompanions.J m D).slope (U m r x) (U m r u) (V m r x y) (V m r u v) =
      slope m r l b := by
    rw [Affine.slope_of_X_ne hd',div_eq_iff (sub_ne_zero.mpr hd'),hy₁,hy₂]
    ring
  have hx' : (ReciprocalSums.SelmerCompanions.J m D).addX (U m r x) (U m r u) (slope m r l b) = U m r z := by
    change (slope m r l b)^2 + 0 * _ - (-2*D*(1+m)) - _ - _ = _
    have hsum : U m r x + U m r u + U m r z =
        (slope m r l b)^2 - 2*r^2*(1+m) := transport_sum r hx hu hz hb hs hc hp
    linear_combination -hsum + 2*(1+m)*hr
  rw [Affine.Point.add_some hh,map_some _ _ _ _ _ hz,map_some _ _ _ _ _ hx,
    map_some _ _ _ _ _ hu,Affine.Point.add_some (fun h' => hd' h'.1),
    Affine.Point.some.injEq,ht',hx']
  refine ⟨rfl,?_⟩
  change V m r z w = (ReciprocalSums.SelmerCompanions.J m D).addY (U m r x) (U m r u) (V m r x y) (slope m r l b)
  rw [Affine.addY,ReciprocalSums.SelmerCompanions.neg_y,Affine.negAddY,hx']
  change V m r z w = -(slope m r l b * (U m r z - U m r x) + V m r x y)
  linear_combination -hy₃ + hy₁

end ReciprocalSums.EllipticCurves.Isog
