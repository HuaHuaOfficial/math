import ReciprocalSums.Arithmetic.IsoFormula

/-! Surjectivity on geometric points of the genuine quotient map. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves WeierstrassCurve
open ReciprocalSums.SelmerCompanions (J)
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {m D : k}

theorem pre_X (hm : m≠0) (u : k) : ∃ x : k, x≠0 ∧ X m x=u := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq ((u+1+m)^2-4*m) (by decide : 0<2)
  let x := (u+1+m+s)/2
  have he : (x-1)*(x-m)=u*x := by unfold x;linear_combination hs/4
  have hx : x≠0 := by
    intro e
    rw [e] at he
    exact hm (by linear_combination he)
  exact ⟨x,hx,(div_eq_iff hx).mpr he⟩

theorem pre_Y (hm : m≠0) (hl : m≠1) (hd : D= -1)
    {x u v : k} (hx : x≠0) (he : X m x=u) (j : (J m D).Nonsingular u v) :
    ∃ y : k, (E m).Nonsingular x y ∧ Y m x y=v := by
  subst D
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (x*(x-1)*(x-m)) (by decide : 0<2)
  have h := (smooth hm hl).mpr hy
  have hy' : Y m x y ^2=v^2 := by
    rw [new_Y h hx,he,ReciprocalSums.SelmerCompanions.equation.mp j.1]
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy' with h'|h'
  · exact ⟨y,h,h'⟩
  refine ⟨-y,(smooth hm hl).mpr ((neg_sq y).trans hy),?_⟩
  rw [Y,neg_mul,neg_div,← Y,h',neg_neg]

variable [DecidableEq k]

theorem onto (hm : m≠0) (hl : m≠1) (hd : D= -1) :
    Function.Surjective (phi hm hl hd) := by
  intro Q
  cases Q with
  | zero => exact ⟨0,rfl⟩
  | some u v j =>
    obtain ⟨x,hx,he⟩ := pre_X hm u
    obtain ⟨y,h,hy⟩ := pre_Y hm hl hd hx he j
    refine ⟨.some x y h,?_⟩
    rw [at_some hm hl hd h hx,Affine.Point.some.injEq]
    exact ⟨he,hy⟩

end ReciprocalSums.IsogenyArithmetic
