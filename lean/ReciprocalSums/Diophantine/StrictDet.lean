import ReciprocalSums.Diophantine.MinimalCenter

/-! Compute the strict bordered determinant even when the finite
differential is singular. The bottom-right entry is unrestricted.
Our bottom row uses −ℓ, up to the conventional sign of the local map. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center
open Matrix
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

def strict (A : Matrix I I R) (u ℓ : I → R) (c : R) : Matrix (I ⊕ Unit) (I ⊕ Unit) R :=
  fromBlocks A (replicateCol Unit u) (-(replicateRow Unit ℓ)) (c • 1)

theorem strict_det {A : Matrix I I R} (u ℓ : I → R) (c : R) (hd : A.det = 0) :
    (strict A u ℓ c).det = (A + vecMulVec u ℓ).det := by
  let B := strict A u ℓ (1:R)
  let C := fromBlocks A (replicateCol Unit u) (0 : Matrix Unit I R)
    ((c-1) • (1 : Matrix Unit Unit R))
  let t : I ⊕ Unit := .inr ()
  have hc : strict A u ℓ c = B.updateRow t (B t + C t) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [t,B,C,strict,Matrix.updateRow_apply]
  have hB : B.updateRow t (B t) = B := Matrix.updateRow_eq_self B t
  have hC : B.updateRow t (C t) = C := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [t,B,C,strict,Matrix.updateRow_apply]
  have hcd : C.det = 0 := by
    dsimp only [C]
    rw [det_fromBlocks_zero₂₁,hd,zero_mul]
  rw [hc, det_updateRow_add, hB, hC, hcd, add_zero]
  dsimp only [B, strict]
  rw [one_smul, det_fromBlocks_one₂₂, Matrix.mul_neg, sub_neg_eq_add, vecMulVec_eq Unit]

end ReciprocalSums.EllipticCurves.Center
