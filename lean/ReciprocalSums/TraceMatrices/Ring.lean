import ReciprocalSums.TraceMatrices.Principal

/-! From the split cubic to its genuine affine coordinate ring. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
namespace ReciprocalSums.TraceMatrices
open Polynomial ReciprocalSums.EllipticCurves WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical nonZeroDivisors
variable {k : Type} [Field k] {m : k} {f B P Q : k[X]} {r : ℕ}

abbrev ringMap (m : k) : k[X] →+* (E m).CoordinateRing :=
  algebraMap _ _

abbrev ordinate (m : k) : (E m).CoordinateRing :=
  CoordinateRing.mk (E m) X

lemma ringMap_inj (m : k) : Function.Injective (ringMap m) := by
  have hn (f : k[X]) (h : ringMap m f = 0) : f = 0 := by
    apply (CoordinateRing.smul_basis_eq_zero (W' := E m) (p:=f) (q:=0) ?_).1
    simp only [zero_smul,add_zero,CoordinateRing.smul,mul_one]
    exact h
  intro f g he
  exact sub_eq_zero.mp (hn _ (by rw [map_sub,he,sub_self]))

lemma ordinate_sq (m : k) : (ordinate m)^2=ringMap m (cubic m) := by
  have h := CoordinateRing.smul_basis_mul_Y (W':=E m) 0 1
  simp only [zero_smul,one_smul,zero_add,one_mul,zero_sub,
    show (E m).a₁ = 0 by rfl,show (E m).a₂ = -(1+m) by rfl,show (E m).a₃ = 0 by rfl,
    show (E m).a₄ = m by rfl,show (E m).a₆ = 0 by rfl,map_zero,zero_mul,add_zero,
    neg_zero,mul_zero] at h
  have he : cubic m = X^3 + C (-(1+m)) * X^2 + C m * X := by
    rw [cubic,map_neg,map_add,map_one]
    ring
  rw [pow_two,he]
  rw [CoordinateRing.smul,mul_one] at h
  exact h

def pointIdeal (m x y : k) : Ideal (E m).CoordinateRing :=
  CoordinateRing.XYIdeal (E m) x (C y)

lemma point_ideal (m x : k) (B : k[X]) :
    hole (ringMap m (X-C x)) (ringMap m B) (ordinate m) =
      pointIdeal m x (B.eval x) := by
  have hd : X-C x ∣ B - C (B.eval x) := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot,eval_sub,eval_C,sub_self]
  have hd' := map_dvd (ringMap m) hd
  rw [map_sub (ringMap m) B] at hd'
  rw [hole_const hd',pointIdeal,CoordinateRing.XYIdeal,CoordinateRing.YClass,map_sub (CoordinateRing.mk (E m))]
  rfl

end ReciprocalSums.TraceMatrices
