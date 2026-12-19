import ReciprocalSums.Arithmetic.IsoSystem
import ReciprocalSums.Arithmetic.IsoEquiv

/-! The actual paired and twisted Selmer Tate spaces of E and J. -/
set_option autoImplicit false
noncomputable section
namespace ReciprocalSums.IsogenyArithmetic
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.Selmer
open scoped Classical ReciprocalSums.EllipticCurves.Center.System TensorProduct
variable {m : ℚ} (hm : m≠0) (hl : m≠1) (χ : Quad ℚ)
  (F : Type*) [Field F] [Algebra ℤ_[2] F] [CharZero F]

def paired_equiv :
    RationalTate F ((nonsplit m (-1)).paired χ).Sel ≃ₗ[F]
    RationalTate F ((ordinary m).paired χ).Sel :=
  rational_equiv F (pairMap χ (systemG hm hl)) (pairMap χ (systemF hm hl))
    (paired_reverse hm hl χ) (paired_composite hm hl χ)

def twisted_equiv :
    RationalTate F ((nonsplit m (-1)).twist χ).Sel ≃ₗ[F]
    RationalTate F ((ordinary m).twist χ).Sel :=
  rational_equiv F (twistMap χ (systemG hm hl)) (twistMap χ (systemF hm hl))
    (twisted_reverse hm hl χ) (twisted_composite hm hl χ)

def ordinary_equiv :
    RationalTate F (nonsplit m (-1)).Sel ≃ₗ[F] RationalTate F (ordinary m).Sel :=
  rational_equiv F (systemG hm hl) (systemF hm hl)
    (fun P => (geo_dual hm hl (rfl : (-1:ℚ)= -1) P).trans (two_nsmul P).symm)
    (fun P => (dual_geo hm hl (rfl : (-1:ℚ)= -1) P).trans (two_nsmul P).symm)

theorem paired_tmul (a : F) (z : Tate ((nonsplit m (-1)).paired χ).Sel) :
    paired_equiv hm hl χ F (a ⊗ₜ[ℤ_[2]] z) =
      a ⊗ₜ[ℤ_[2]] ((pairMap χ (systemG hm hl)).onSel.comp z) := rfl

end ReciprocalSums.IsogenyArithmetic
