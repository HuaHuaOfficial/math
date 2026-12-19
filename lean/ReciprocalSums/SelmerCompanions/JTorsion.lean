import ReciprocalSums.SelmerCompanions.JSplit

/-!
# Two-torsion and the two permuted signs

The sign at a nonzero root is positive on the identity and the
corresponding two-torsion point. The two signs recover the point.
-/
noncomputable section
namespace ReciprocalSums.SelmerCompanions
open WeierstrassCurve
variable {k : Type*} [Field k] [CharZero k] {m D r : k}
  (hm : m≠0) (hl : m≠1) (hd : D≠0) (hr : r^2=m)

def T₀ : Points m D :=
  .some 0 0 ((smooth hm hl hd).mpr (by ring))

def T : Points m D :=
  .some (root D r) 0 ((smooth_split hm hl hd hr).mpr (by ring))

variable [DecidableEq k]

def mark (e : k) : Points m D → ℤˣ
  | .zero => 1
  | .some x _ _ => if x=e then 1 else -1

omit [CharZero k] in
@[simp] theorem mark_zero (e : k) : mark e (0 : Points m D)=1 := rfl
omit [CharZero k] in
@[simp] theorem mark_some {x y : k} (e : k) (h : (J m D).Nonsingular x y) :
    mark e (.some x y h)=if x=e then 1 else -1 := rfl

include hm hl hd hr in
theorem two_cases (P : Points m D) (h : P+P=0) :
    P=0 ∨ P=T₀ hm hl hd ∨ P=T hm hl hd hr ∨ P=T hm hl hd ((neg_sq r).trans hr) := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y hx =>
    have he : y=(J m D).negY x y := by
      by_contra hn
      rw [Affine.Point.add_self_of_Y_ne hn] at h
      cases h
    rw [neg_y] at he
    have hy : y=0 := by linear_combination he/2
    subst y
    have h' := ((split_eq hr).mp hx.1).symm
    simp only [zero_pow (by decide : 2≠0),mul_eq_zero,sub_eq_zero] at h'
    rcases h' with (rfl|rfl)|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    exact Or.inr (Or.inr (Or.inr rfl))

theorem double_T₀ : T₀ hm hl hd + T₀ hm hl hd=0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])

theorem double_T : T hm hl hd hr + T hm hl hd hr=0 :=
  Affine.Point.add_self_of_Y_eq (by rw [neg_y,neg_zero])

theorem add_T₀_T :
    T₀ hm hl hd + T hm hl hd hr=T hm hl hd ((neg_sq r).trans hr) := by
  have hn := (root_ne hd hl hr).symm
  rw [T₀,T,T,Affine.Point.add_of_X_ne hn,Affine.Point.some.injEq,Affine.slope_of_X_ne hn]
  simp only [sub_zero,sub_self,zero_div,Affine.addY,Affine.negY,Affine.negAddY,zero_mul,add_zero,
    Affine.addX,J]
  constructor
  · linear_combination -(sum_roots D hr)
  · ring

theorem mark_T₀ {e : k} (he : e≠0) : mark e (T₀ hm hl hd)= -1 := by
  rw [T₀,mark_some,ite_eq_right he.symm]

theorem mark_T_self : mark (root D r) (T hm hl hd hr)=1 := by
  rw [T,mark_some,ite_eq_left rfl]

theorem mark_T_other :
    mark (root D r) (T hm hl hd ((neg_sq r).trans hr))= -1 := by
  rw [T,mark_some,ite_eq_right (root_diff hm hd hr).symm]

theorem mark_T_swap : mark (root D (-r)) (T hm hl hd hr)= -1 := by
  rw [T,mark_some,ite_eq_right (root_diff hm hd hr)]

include hm hl hd hr in
theorem mark_add (P Q : Points m D) (hP : P+P=0) (hQ : Q+Q=0) :
    mark (root D r) (P+Q)=mark (root D r) P*mark (root D r) Q := by
  have h₀ := mark_T₀ hm hl hd (root_ne hd hl hr)
  have h₁ := mark_T_self hm hl hd hr
  have h₂ := mark_T_other hm hl hd hr
  have h₃ := add_T₀_T hm hl hd hr
  have h₄ : T₀ hm hl hd + T hm hl hd ((neg_sq r).trans hr)=T hm hl hd hr := by
    rw [←h₃,←add_assoc,double_T₀,zero_add]
  have h₅ : T hm hl hd hr + T hm hl hd ((neg_sq r).trans hr)=T₀ hm hl hd := by
    rw [←h₃,←add_assoc,add_comm (T hm hl hd hr),add_assoc,double_T,add_zero]
  rcases two_cases hm hl hd hr P hP with rfl|rfl|rfl|rfl <;>
    rcases two_cases hm hl hd hr Q hQ with rfl|rfl|rfl|rfl <;>
    simp [double_T,double_T₀,h₀,h₁,h₂,h₃,h₄,h₅,
      (add_comm _ _).trans h₃,(add_comm _ _).trans h₄,(add_comm _ _).trans h₅]

end ReciprocalSums.SelmerCompanions
