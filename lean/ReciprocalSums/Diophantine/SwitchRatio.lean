import ReciprocalSums.Diophantine.IntegralCenter

/-! Class-functional comparison without a choice of rational
trivializations. The rank-one repaired determinant of a singular
matrix is linear in either entry. Any kernel vector and annihilator
therefore give the same cross-ratio for all tests, even before
choosing a primitive basis or dividing in a fraction field. -/
noncomputable section
namespace ReciprocalSums.EllipticCurves.Switch
open Matrix Center

variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
  {A : Matrix I I R} {g y : I → R}

theorem repair_linear (hd : A.det = 0) (u v ℓ : I → R) (c : R) :
    (A + vecMulVec (u + c • v) ℓ).det =
      (A + vecMulVec u ℓ).det + c * (A + vecMulVec v ℓ).det := by
  let K := strict A 0 ℓ 0
  let j : I ⊕ Unit := .inr ()
  let e (z : I → R) : I ⊕ Unit → R := Sum.elim z (fun _ => 0)
  have he (z : I → R) : strict A z ℓ 0 = K.updateCol j (e z) := by
    ext i k
    rcases i with i|i <;> rcases k with k|k <;>
      simp [K,j,e,strict]
  have ha : e (u + c • v) = e u + c • e v := by
    ext t
    rcases t with t|t <;> simp [e]
  rw [←strict_det _ _ 0 hd,←strict_det _ _ 0 hd,←strict_det _ _ 0 hd,
    he,he,he,ha,det_updateCol_add,det_updateCol_smul]

theorem left_ratio (hd : A.det = 0) (hg : g ᵥ* A = 0) (u v ℓ : I → R) :
    (A + vecMulVec u ℓ).det * (g ⬝ᵥ v) =
      (A + vecMulVec v ℓ).det * (g ⬝ᵥ u) := by
  have he : (1 + vecMulVec v g) * (A + vecMulVec u ℓ) =
      A + vecMulVec (u + (g ⬝ᵥ u) • v) ℓ := by
    rw [Matrix.add_mul,Matrix.one_mul,vecMulVec_mul,vecMul_add,hg,zero_add,vecMul_vecMulVec]
    ext i j
    simp only [Matrix.add_apply,vecMulVec,of_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h := congrArg Matrix.det he
  rw [det_mul,vecMulVec_eq Unit v g,det_one_add_replicateCol_mul_replicateRow,
    repair_linear hd] at h
  linear_combination h

theorem right_ratio (hd : A.det = 0) (hy : A *ᵥ y = 0) (u ℓ k : I → R) :
    (A + vecMulVec u ℓ).det * (k ⬝ᵥ y) =
      (A + vecMulVec u k).det * (ℓ ⬝ᵥ y) := by
  have h := left_ratio (A:=Aᵀ) (g:=y) (by rw [det_transpose,hd])
    (by rw [vecMul_transpose,hy]) ℓ k u
  rw [←transpose_vecMulVec u ℓ,←transpose_vecMulVec u k,←transpose_add,←transpose_add,
    det_transpose,det_transpose,dotProduct_comm y k,dotProduct_comm y ℓ] at h
  exact h

theorem repair_ratio (hd : A.det = 0) (hy : A *ᵥ y = 0) (hg : g ᵥ* A = 0)
    (u v ℓ k : I → R) :
    (A + vecMulVec u ℓ).det * ((g ⬝ᵥ v) * (k ⬝ᵥ y)) =
      (A + vecMulVec v k).det * ((g ⬝ᵥ u) * (ℓ ⬝ᵥ y)) := by
  rw [←mul_assoc,left_ratio hd hg,mul_right_comm,right_ratio hd hy,mul_assoc,mul_comm (ℓ ⬝ᵥ y)]

end ReciprocalSums.EllipticCurves.Switch
