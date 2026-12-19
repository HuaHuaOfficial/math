import ReciprocalSums.Diophantine.Curve

/-! Multiplicativity modulo squares, using Mathlib's exact chord/tangent
    cubic, including secants that pass through a branch point. -/
namespace ReciprocalSums.EllipticCurves
open WeierstrassCurve ReciprocalSums.Diophantine.Cover
variable {k : Type*} [Field k] [DecidableEq k] {m d ℓ b x y z : k}

private theorem branch_product (hd : d≠0)
    (hc : x*y+x*z+y*z=d-2*ℓ*b) (hp : x*y*z=b^2) :
    IsSquare (adjusted d x * adjusted d y * adjusted d z) := by
  by_cases hb : b=0
  · subst b
    have he : x*y+x*z+y*z=d := by simpa using hc
    have hz : x=0 ∨ y=0 ∨ z=0 := by
      simpa only [zero_pow (by decide : 2≠0),mul_eq_zero,or_assoc] using hp
    have ht : adjusted d x * adjusted d y * adjusted d z=d*d := by
      rcases hz with h | h | h
      · subst x
        have h' : y*z=d := by simpa using he
        have hn := mul_ne_zero_iff.mp (h'.symm ▸ hd : y*z≠0)
        rw [adjusted,ite_eq_left rfl,adjusted,ite_eq_right hn.1,adjusted,ite_eq_right hn.2,mul_assoc,h']
      · subst y
        have h' : x*z=d := by simpa using he
        have hn := mul_ne_zero_iff.mp (h'.symm ▸ hd : x*z≠0)
        rw [adjusted,ite_eq_right hn.1,adjusted,ite_eq_left rfl,adjusted,ite_eq_right hn.2,mul_comm x d,mul_assoc,h']
      · subst z
        have h' : x*y=d := by simpa using he
        have hn := mul_ne_zero_iff.mp (h'.symm ▸ hd : x*y≠0)
        rw [adjusted,ite_eq_right hn.1,adjusted,ite_eq_right hn.2,adjusted,ite_eq_left rfl,h']
    rw [ht]
    exact IsSquare.mul_self _
  have hn : x*y*z≠0 := hp.symm ▸ pow_ne_zero _ hb
  rw [mul_ne_zero_iff,mul_ne_zero_iff] at hn
  rw [adjusted,ite_eq_right hn.1.1,adjusted,ite_eq_right hn.1.2,adjusted,ite_eq_right hn.2,hp,pow_two]
  exact IsSquare.mul_self _

private theorem both_coordinates {x' y' : k} (hm : m≠0) (hl : m≠1)
    (h₁ : (E m).Equation x y) (h₂ : (E m).Equation x' y')
    (hxy : ¬(x=x' ∧ y=(E m).negY x' y')) :
    let u := (E m).addX x x' ((E m).slope x x' y y')
    IsSquare (adjusted m x * adjusted m x' * adjusted m u) ∧
    IsSquare (adjusted (1-m) (x-1) * adjusted (1-m) (x'-1) * adjusted (1-m) (u-1)) := by
  have h := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [Affine.addPolynomial_eq,neg_inj,Cubic.prod_X_sub_C_eq,Cubic.toPoly_injective] at h
  have hs := congrArg Cubic.b h
  have hc := congrArg Cubic.c h
  have hp := congrArg Cubic.d h
  let l := (E m).slope x x' y y'
  let u := (E m).addX x x' l
  let b := y-l*x
  change IsSquare (adjusted m x * adjusted m x' * adjusted m u) ∧
    IsSquare (adjusted (1-m) (x-1) * adjusted (1-m) (x'-1) * adjusted (1-m) (u-1))
  change -l^2-0*l+ -(1+m) = -(x+x'+u) at hs
  change 2*x*l^2+(0*x-2*y-0)*l+(-0*y+m) = x*x'+x*u+x'*u at hc
  change -x^2*l^2+(2*x*y+0*x)*l-(y^2+0*y-0) = -(x*x'*u) at hp
  constructor
  · apply branch_product (ℓ:=l) (b:=b) hm
    · unfold b
      linear_combination -hc
    · unfold b
      linear_combination hp
  · apply branch_product (ℓ:=l) (b:=b+l) (sub_ne_zero.mpr hl.symm)
    · unfold b
      linear_combination -hc - 2*hs
    · unfold b
      linear_combination hp + hc + hs

theorem law (hm : m≠0) (hl : m≠1) (P Q : Points m) :
    IsSquare ((pair P).1*(pair Q).1*(pair (P+Q)).1) ∧
    IsSquare ((pair P).2*(pair Q).2*(pair (P+Q)).2) := by
  cases P with
  | zero =>
    change IsSquare (1*(pair Q).1*(pair Q).1) ∧ IsSquare (1*(pair Q).2*(pair Q).2)
    simp only [one_mul]
    exact ⟨IsSquare.mul_self _,IsSquare.mul_self _⟩
  | some x y h =>
    cases Q with
    | zero =>
      rw [show (Affine.Point.zero : Points m)=0 by rfl,add_zero,pair_zero]
      simp only [mul_one]
      exact ⟨IsSquare.mul_self _,IsSquare.mul_self _⟩
    | some x' y' h' =>
      by_cases he : x=x' ∧ y=(E m).negY x' y'
      · rw [Affine.Point.add_of_Y_eq he.1 he.2,pair_zero]
        simp only [pair_some,mul_one,he.1]
        exact ⟨IsSquare.mul_self _,IsSquare.mul_self _⟩
      rw [Affine.Point.add_some he]
      exact both_coordinates hm hl h.1 h'.1 he

omit [DecidableEq k] in
theorem square_ratio_iff {s t u : k} (hs : s≠0) (ht : t≠0) (hu : u≠0)
    (h : IsSquare (s*t*u)) : IsSquare (s/t) ↔ IsSquare u := by
  constructor
  · intro hr
    have hx := h.div (hr.mul (IsSquare.mul_self t))
    rwa [show s*t*u/(s/t*(t*t))=u by field_simp] at hx
  intro hr
  have hx := h.div (hr.mul (IsSquare.mul_self t))
  rwa [show s*t*u/(u*(t*t))=s/t by field_simp] at hx

theorem compare_iff (hm : m≠0) (hl : m≠1) (P Q : Points m) :
    Represents P (pair Q).1 (pair Q).2 ↔
      IsSquare (pair (-P+Q)).1 ∧ IsSquare (pair (-P+Q)).2 := by
  have h := law hm hl (-P) Q
  rw [pair_neg] at h
  have hp := pair_ne hm hl P
  have hq := pair_ne hm hl Q
  have hu := pair_ne hm hl (-P+Q)
  exact and_congr (square_ratio_iff hp.1 hq.1 hu.1 h.1)
    (square_ratio_iff hp.2 hq.2 hu.2 h.2)

end ReciprocalSums.EllipticCurves
