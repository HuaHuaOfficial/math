import ReciprocalSums.SelmerCompanions.JSplit

/-!
# Surjectivity of doubling over an algebraically closed field

The three square roots are taken in the geometric field. The explicit
formula also applies to points of order two.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open WeierstrassCurve
variable {k : Type*} [Field k] [CharZero k] [DecidableEq k]
  {m D r x y u v w : k}

theorem half_formula (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2=m)
    (h : (J m D).Nonsingular x y) (hu : u^2=x)
    (hv : v^2=x-root D r) (hw : w^2=x-root D (-r)) (he : u*v*w= -y) :
    ∃ P : Points m D, P+P = .some x y h := by
  have h₁ : u+v≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hu
    exact root_ne hd hl hr (by linear_combination hv-hu)
  have h₂ : u+w≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hu
    exact root_ne hd hl ((neg_sq r).trans hr) (by linear_combination hw-hu)
  have h₃ : v+w≠0 := by
    intro e
    rw [eq_neg_of_add_eq_zero_left e,neg_sq] at hv
    exact root_diff hm hd hr (by linear_combination hv-hw)
  let X := x+u*v+v*w+u*w
  let Y := -((u+v)*(u+w)*(v+w))
  let L := -(u+v+w)
  have hx : X=(u+v)*(u+w) := by unfold X;linear_combination -hu
  have hxa : X-root D r=(u+v)*(v+w) := by unfold X;linear_combination -hv
  have hxb : X-root D (-r)=(u+w)*(v+w) := by unfold X;linear_combination -hw
  have hY : Y≠0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h₁ h₂) h₃)
  have hP : (J m D).Nonsingular X Y := by
    rw [smooth_split hm hl hd hr,hxa,hxb,hx]
    unfold Y
    ring
  have hn : Y≠(J m D).negY X Y := by
    rw [neg_y]
    exact fun e => hY (by linear_combination e/2)
  have hs : (J m D).slope X X Y Y=L := by
    rw [Affine.slope_of_Y_ne rfl hn,div_eq_iff (sub_ne_zero.mpr hn),neg_y]
    change 3*X^2+2*(-2*D*(1+m))*X+D^2*(1-m)^2-0*Y=L*(Y- -Y)
    rw [show 3*X^2+2*(-2*D*(1+m))*X+D^2*(1-m)^2-0*Y=
        X*(X-root D r)+X*(X-root D (-r))+(X-root D r)*(X-root D (-r)) by
          linear_combination 2*X*(sum_roots D hr)-(prod_roots D hr),hxa,hxb,hx]
    unfold L Y
    ring
  have hX : (J m D).addX X X L=x := by
    change L^2+0*L-(-2*D*(1+m))-X-X=x
    unfold L X
    linear_combination hu+hv+hw-(sum_roots D hr)
  have hY' : (J m D).addY X X Y L=y := by
    rw [Affine.addY,neg_y,Affine.negAddY,hX]
    unfold L X Y
    linear_combination -he
  refine ⟨.some X Y hP,?_⟩
  rw [Affine.Point.add_self_of_Y_ne hn,Affine.Point.some.injEq,hs]
  exact ⟨hX,hY'⟩

theorem geometric_half [IsAlgClosed k] (hm : m≠0) (hl : m≠1) (hd : D≠0)
    (P : Points m D) : ∃ Q : Points m D, Q+Q=P := by
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y h =>
    have hp : 0<2 := by decide
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq m hp
    obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq x hp
    obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (x-root D r) hp
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (x-root D (-r)) hp
    have he : (u*v*w)^2=y^2 := by
      rw [mul_pow,mul_pow,hu,hv,hw,(split_eq hr).mp h.1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he|he
    · exact half_formula hm hl hd hr h ((neg_sq u).trans hu) hv hw
        (by rw [neg_mul,neg_mul,he])
    exact half_formula hm hl hd hr h hu hv hw he

end ReciprocalSums.SelmerCompanions
