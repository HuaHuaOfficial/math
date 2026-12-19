import ReciprocalSums.Diophantine.SystemMap

/-! Comparing rational Selmer Tate modules by genuine maps in both
    directions. No assumption on the dimension of either group. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves.Center
open scoped Classical ReciprocalSums.EllipticCurves.Center.System TensorProduct
variable {D E : ReciprocalSums.EllipticCurves.Center.System}
  (F : Type*) [Field F] [Algebra ℤ_[2] F]

theorem composite_rat (a : D.Map E) (b : E.Map D) (h : ∀ P, b.f (a.f P)=(2:ℕ) • P)
    (x : RationalTate F D.Sel) :
    rationalMap F b.onSel (rationalMap F a.onSel x) = (2:ℕ) • x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]
  | tmul t z =>
    have h' : b.onSel.comp (a.onSel.comp z)=(2:ℕ) • z := by
      apply AddMonoidHom.ext
      intro y
      rw [two_nsmul,AddMonoidHom.add_apply,← two_nsmul]
      exact (a.onSel_comp b (z y)).symm.trans ((a.comp b).multiple h (z y))
    rw [rationalMap_tmul,rationalMap_tmul,h',two_nsmul,TensorProduct.tmul_add,two_nsmul]

def rational_equiv [CharZero F] (a : D.Map E) (b : E.Map D)
    (hab : ∀ P, b.f (a.f P)=(2:ℕ) • P) (hba : ∀ Q, a.f (b.f Q)=(2:ℕ) • Q) :
    RationalTate F D.Sel ≃ₗ[F] RationalTate F E.Sel where
  toLinearMap := rationalMap F a.onSel
  invFun := fun x => (2:F)⁻¹ • rationalMap F b.onSel x
  left_inv := by
    intro x
    change (2:F)⁻¹ • rationalMap F b.onSel (rationalMap F a.onSel x)=x
    rw [composite_rat F a b hab,← Nat.cast_smul_eq_nsmul F,Nat.cast_ofNat,
      inv_smul_smul₀ (by norm_num)]
  right_inv := by
    intro x
    change rationalMap F a.onSel ((2:F)⁻¹ • rationalMap F b.onSel x)=x
    rw [map_smul,composite_rat F b a hba,← Nat.cast_smul_eq_nsmul F,Nat.cast_ofNat,
      inv_smul_smul₀ (by norm_num)]

end ReciprocalSums.IsogenyArithmetic
