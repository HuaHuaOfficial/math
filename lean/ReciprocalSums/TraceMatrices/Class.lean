import ReciprocalSums.TraceMatrices.Ring

/-! Ordinary ideal product versus the actual Mathlib elliptic group law. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial ReciprocalSums.EllipticCurves WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

open CoordinateRing (XYIdeal')
variable {ι : Type} [DecidableEq k] {x y : ι → k}

omit [DecidableEq k] in
lemma product_as_fractional (s : Finset ι) (h : ∀ i, (E m).Nonsingular (x i) (y i)) :
    ((∏ i ∈ s, XYIdeal' (h i)) :
      (FractionalIdeal (E m).CoordinateRing⁰ (E m).FunctionField)ˣ).val =
    (↑(∏ i ∈ s, pointIdeal m (x i) (y i)) :
      FractionalIdeal (E m).CoordinateRing⁰ (E m).FunctionField) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty,Units.val_one,Ideal.one_eq_top,FractionalIdeal.coeIdeal_top]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,Units.val_mul,
      FractionalIdeal.coeIdeal_mul,ih]
    rfl

theorem product_class (s : Finset ι) (h : ∀ i, (E m).Nonsingular (x i) (y i))
    {a b : (E m).CoordinateRing} (ha : a≠0) (hb : b≠0)
    (he : Ideal.span {a} * (∏ i ∈ s,pointIdeal m (x i) (y i))^2=Ideal.span {b}) :
    (2:ℕ) • (∑ i ∈ s, Point.some (x i) (y i) (h i)) = 0 := by
  apply (Point.toClass_eq_zero _).mp
  rw [map_nsmul,map_sum]
  apply Additive.toMul.injective
  rw [toMul_nsmul,toMul_sum]
  have hw (i : ι) :
      (Point.toClass (Point.some (x i) (y i) (h i))).toMul =
      ClassGroup.mk (E m).FunctionField (XYIdeal' (h i)) := rfl
  simp_rw [hw]
  rw [←map_prod,←map_pow]
  change _ = (1 : ClassGroup (E m).CoordinateRing)
  let w := ∏ i ∈ s, XYIdeal' (h i)
  have h₀ : (↑(w^2) : FractionalIdeal (E m).CoordinateRing⁰ (E m).FunctionField) =
      ↑((∏ i ∈ s,pointIdeal m (x i) (y i))^2) := by
    rw [FractionalIdeal.coeIdeal_pow,pow_two,Units.val_mul,←pow_two]
    exact congrArg (·^2) (product_as_fractional s h)
  rw [←map_one (ClassGroup.mk (R := (E m).CoordinateRing) (E m).FunctionField)]
  apply (ClassGroup.mk_eq_mk_of_coe_ideal h₀ (J':=(⊤ : Ideal (E m).CoordinateRing))
    (by rfl)).mpr
  exact ⟨a,b,ha,hb,by rw [Ideal.mul_top];exact he⟩

end ReciprocalSums.TraceMatrices
