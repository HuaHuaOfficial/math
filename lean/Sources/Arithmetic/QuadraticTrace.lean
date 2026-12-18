import Mathlib

/-!
# Coordinates and norms in an imaginary quadratic order

The two integral coordinates are computed using traces. The initial
calculation only needs the quadratic rank and an element of square −p.
-/
noncomputable section
namespace AstraQuadraticOrder
open Algebra
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsQuadraticExtension ℤ A]
    {p : ℕ} {r : A}

omit [IsDomain A] [CharZero A] in
theorem char_eq (x : A) :
    x^2=((trace ℤ A x : ℤ) : A)*x-((Algebra.norm ℤ x : ℤ) : A) := by
  simpa [zsmul_eq_mul] using IsQuadraticExtension.sq_eq_trace_smul_sub_norm ℤ x

omit [IsDomain A] [CharZero A] in
theorem norm_int (a : ℤ) : Algebra.norm ℤ (a:A)=a^2 := by
  simpa [IsQuadraticExtension.finrank_eq_two ℤ A] using
    (Algebra.norm_algebraMap (S:=A) a)

omit [IsDomain A] [CharZero A] in
theorem trace_int (a : ℤ) : trace ℤ A (a:A)=2*a := by
  simpa [IsQuadraticExtension.finrank_eq_two ℤ A,two_smul,two_mul] using
    (trace_algebraMap (S:=A) a)

omit [IsDomain A] in
theorem root_invariants (hp : 0<p) (hr : r^2=-(p:A)) :
    Algebra.norm ℤ r=(p:ℤ) ∧ trace ℤ A r=0 := by
  have ht : ((trace ℤ A r : ℤ) : A)*r=((Algebra.norm ℤ r : ℤ) : A)-(p:A) := by
    linear_combination hr - char_eq r
  have h : (trace ℤ A r)^2 * (-(p:ℤ)) = (Algebra.norm ℤ r-(p:ℤ))^2 := by
    apply (Int.cast_injective (α:=A))
    push_cast
    rw [←hr,←mul_pow,ht]
  have hn : 0 < (p:ℤ) := by exact_mod_cast hp
  have hx := mul_nonneg (sq_nonneg (trace ℤ A r)) hn.le
  constructor
  · nlinarith [sq_nonneg (Algebra.norm ℤ r-(p:ℤ))]
  · by_contra ht'
    have hh := mul_pos (sq_pos_of_ne_zero ht') hn
    nlinarith [sq_nonneg (Algebra.norm ℤ r-(p:ℤ))]

theorem coordinate_trace (hp : 0<p) (hr : r^2=-(p:A)) (x : A) :
    2*(p:A)*x=(p:A)*((trace ℤ A x : ℤ) : A)-r*((trace ℤ A (r*x) : ℤ) : A) := by
  by_cases hx : x=0
  · simp [hx]
  have h := char_eq (r*x)
  rw [mul_pow,hr,map_mul (Algebra.norm ℤ),(root_invariants hp hr).1] at h
  push_cast at h
  apply mul_right_cancel₀ hx
  linear_combination -h + (p:A)*(char_eq x)

theorem trace_norm (hp : 0<p) (hr : r^2=-(p:A)) (x : A) :
    (trace ℤ A (r*x))^2+(p:ℤ)*(trace ℤ A x)^2=4*(p:ℤ)*Algebra.norm ℤ x := by
  have h := coordinate_trace hp hr x
  apply (Int.cast_injective (α:=A))
  push_cast
  apply mul_left_cancel₀ (by exact_mod_cast hp.ne' : (p:A)≠0)
  have hh : (r*((trace ℤ A (r*x) : ℤ) : A))^2=
      ((p:A)*((trace ℤ A x : ℤ) : A)-2*(p:A)*x)^2 := by
    congr 1
    linear_combination h
  rw [mul_pow,hr] at hh
  linear_combination -hh - 4*(p:A)^2*(char_eq x)

end AstraQuadraticOrder
#print axioms AstraQuadraticOrder.coordinate_trace
#print axioms AstraQuadraticOrder.trace_norm
