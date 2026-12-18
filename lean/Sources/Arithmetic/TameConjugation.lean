import AstraOrderCoordinates

/-!
# Integral conjugation on the quadratic order

The involution is Tr(x)−x. Its action on the chosen ramified element,
on the principal norm, and on the ideals defined by residue maps is
computed in the order itself.
-/
noncomputable section
namespace AstraTame
open Algebra Ideal AstraQuadraticOrder
variable {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [IsQuadraticExtension ℤ A]

omit [IsDomain A] [CharZero A] in
theorem norm_identity (x : A) :
    x*(((trace ℤ A x:ℤ):A)-x)=((Algebra.norm ℤ x:ℤ):A) := by
  linear_combination -(char_eq x)

def bar (A : Type*) [CommRing A] [IsDomain A] [IsQuadraticExtension ℤ A] : A →+* A where
  toFun x := ((trace ℤ A x:ℤ):A)-x
  map_zero' := by simp
  map_one' := by
    have h := norm_identity (1:A)
    simpa only [one_mul,map_one,Int.cast_one] using h
  map_add' x y := by rw [map_add,Int.cast_add];ring
  map_mul' x y := by
    by_cases h : x*y=0
    · rcases mul_eq_zero.mp h with h|h <;> simp [h]
    apply mul_left_cancel₀ h
    rw [norm_identity,map_mul (Algebra.norm ℤ),Int.cast_mul,
      ←norm_identity x,←norm_identity y]
    ring

omit [CharZero A] in
theorem bar_apply (x : A) : bar A x=((trace ℤ A x:ℤ):A)-x := rfl

omit [CharZero A] in
theorem bar_bar (x : A) : bar A (bar A x)=x := by
  rw [bar_apply,bar_apply,map_sub,trace_int]
  push_cast
  ring

omit [CharZero A] in
theorem norm_bar (x : A) : x*bar A x=((Algebra.norm ℤ x:ℤ):A) := norm_identity x

theorem bar_root {d : ℕ} {δ : A} (hd : d.Prime) (hδ : δ^2=-(d:A)) :
    bar A δ= -δ := by rw [bar_apply,(root_invariants hd.pos hδ).2,Int.cast_zero,zero_sub]

omit [CharZero A] in
theorem bar_ker {B : Type*} [CommRing B] (f : A →+* B) :
    Ideal.map (bar A) (RingHom.ker f)=RingHom.ker (f.comp (bar A)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap,RingHom.mem_ker,RingHom.comp_apply,bar_bar]
    exact hx
  intro x hx
  rw [RingHom.mem_ker,RingHom.comp_apply] at hx
  exact bar_bar x ▸ (Ideal.mem_map_of_mem (bar A) (RingHom.mem_ker.mpr hx))

omit [CharZero A] in
theorem bar_generator {B : Type*} [CommRing B] {f : A →+* B} {n : ℕ} {x : A}
    (h : (RingHom.ker f)^n=span {x}) :
    (RingHom.ker (f.comp (bar A)))^n=span {bar A x} := by
  rw [←bar_ker,←Ideal.map_pow,h,Ideal.map_span,Set.image_singleton]

end AstraTame
#print axioms AstraTame.bar
#print axioms AstraTame.bar_bar
#print axioms AstraTame.bar_generator
