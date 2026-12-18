import DotsRankRepair

/-! CP101: a nonzero integral cycle and a rank-one repair produce
simultaneous integral generators and a factorization of the switched determinant. -/
noncomputable section
namespace DotsCurve.Center
open Matrix Module IsLocalRing
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I] {A : Matrix I I R}

structure Frame (A : Matrix I I R) where
  v : I → R
  w : I → R
  y : I → R
  g : I → R
  unit : IsUnit (A + vecMulVec v w).det
  right : A *ᵥ y = 0
  line : w ⬝ᵥ y = 1
  dual : g ᵥ* (A + vecMulVec v w) = w
  pair : g ⬝ᵥ v = 1

theorem make_frame [IsLocalRing R] [IsDomain R] (z : I → R)
    (hs : finrank (ResidueField R) (fiber A (residue R)).ker ≤ 1)
    (hA : A *ᵥ z = 0) (hz : z ≠ 0) : Nonempty (Frame A) := by
  obtain ⟨v,w,hu⟩ := unit_repair hs
  let C := A + vecMulVec v w
  let y := C⁻¹ *ᵥ v
  let g := w ᵥ* C⁻¹
  have hcz : C *ᵥ z = (w ⬝ᵥ z) • v := by
    rw [show C = A + vecMulVec v w from rfl, add_mulVec, hA, zero_add, outer_apply]
  have hy : z = (w ⬝ᵥ z) • y := by
    have eq := congrArg (fun x => C⁻¹ *ᵥ x) hcz
    rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, mulVec_smul] at eq
    exact eq
  have hn : w ⬝ᵥ z ≠ 0 := by
    intro h0
    exact hz (hy.trans (by rw [h0, zero_smul]))
  have hw : w ⬝ᵥ y = 1 := by
    have eq := congrArg (fun x => w ⬝ᵥ x) hy
    rw [dotProduct_smul,smul_eq_mul] at eq
    exact mul_left_cancel₀ hn (eq.symm.trans (mul_one _).symm)
  have hcy : C *ᵥ y = v := by
    rw [show y = C⁻¹ *ᵥ v from rfl, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  refine ⟨⟨v,w,y,g,hu,?_,hw,?_,?_⟩⟩
  · dsimp only [C] at hcy
    rw [add_mulVec,outer_apply,hw,one_smul] at hcy
    exact add_right_cancel (hcy.trans (zero_add v).symm)
  · change (w ᵥ* C⁻¹) ᵥ* C = w
    rw [vecMul_vecMul, nonsing_inv_mul _ hu, vecMul_one]
  · change (w ᵥ* C⁻¹) ⬝ᵥ v = 1
    rw [← dotProduct_mulVec]
    exact hw

namespace Frame
variable (f : Frame A)

theorem cycle {z : I → R} (hz : A *ᵥ z = 0) : z = (f.w ⬝ᵥ z) • f.y := by
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr f.unit)
  rw [mulVec_smul, add_mulVec, add_mulVec, hz, f.right, outer_apply, outer_apply,
    f.line, one_smul,zero_add,zero_add]

theorem decompose (u : I → R) : ∃ x, u = A *ᵥ x + (f.g ⬝ᵥ u) • f.v := by
  let C := A + vecMulVec f.v f.w
  let x := C⁻¹ *ᵥ u
  have hx : C *ᵥ x = u := by
    rw [show x = C⁻¹ *ᵥ u from rfl, mulVec_mulVec, mul_nonsing_inv _ f.unit, one_mulVec]
  have hh : f.g ⬝ᵥ u = f.w ⬝ᵥ x := by
    rw [← hx,dotProduct_mulVec,show f.g ᵥ* C = f.w from f.dual]
  refine ⟨x,?_⟩
  rw [hh,← outer_apply, ← add_mulVec]
  exact hx.symm

theorem factor (u ℓ : I → R) :
    (A + vecMulVec u ℓ).det =
    (f.g ⬝ᵥ u) * (A + vecMulVec f.v f.w).det * (ℓ ⬝ᵥ f.y) := by
  let C := A + vecMulVec f.v f.w
  let L := 1 + vecMulVec (u-f.v) f.g
  let D := 1 + vecMulVec f.y (ℓ-f.w)
  have hL : (L:Matrix I I R) * C = A + vecMulVec u f.w := by
    dsimp only [L,C]
    rw [Matrix.add_mul,Matrix.one_mul,vecMulVec_mul,f.dual]
    ext i j
    simp only [Matrix.add_apply,vecMulVec,of_apply,Pi.sub_apply]
    ring
  have hD : L * C * D = A + vecMulVec u ℓ := by
    dsimp only [D]
    rw [hL,Matrix.mul_add,Matrix.mul_one,mul_vecMulVec,add_mulVec,outer_apply,f.right,
      f.line,one_smul,zero_add]
    ext i j
    simp only [Matrix.add_apply,vecMulVec,of_apply,Pi.sub_apply]
    ring
  have hl : (L:Matrix I I R).det = f.g ⬝ᵥ u := by
    dsimp only [L]
    rw [vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,dotProduct_sub,f.pair]
    ring
  have hd : (D:Matrix I I R).det = ℓ ⬝ᵥ f.y := by
    dsimp only [D]
    rw [vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,sub_dotProduct,f.line]
    ring
  rw [← hD,det_mul,det_mul,hl,hd]

end Frame
end DotsCurve.Center
#print axioms DotsCurve.Center.make_frame
#print axioms DotsCurve.Center.Frame.cycle
#print axioms DotsCurve.Center.Frame.decompose
#print axioms DotsCurve.Center.Frame.factor
