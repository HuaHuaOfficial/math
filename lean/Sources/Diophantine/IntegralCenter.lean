import DotsCenterFrame
import DotsStrictDet

/-!
CP102: an integral strict/finite specialization criterion. On a cycle y,
the localization ℓ(y) is the evaluation at u of an integral functional
on the cokernel. No perfect pairing is required. The input comparison is
the analytic square versus the strict determinant, NOT the desired
primitivity of the finite cycle. No generic rank assumption remains here.
-/

noncomputable section
namespace DotsCurve.Center
open Matrix Module IsLocalRing
variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
  {A : Matrix I I R} {u ℓ z : I → R} {c : R}

/-- Integral adjunction only along the kernel. -/
def adjointOnCycles (A : Matrix I I R) (u ℓ : I → R) : Prop :=
  ∀ y, A *ᵥ y = 0 → ∃ L : (I → R) →ₗ[R] R,
    (∀ x, L (A *ᵥ x) = 0) ∧ L u = ℓ ⬝ᵥ y

theorem Frame.adjoint_factor (f : Frame A) (ha : adjointOnCycles A u ℓ) :
    ∃ d : R, ℓ ⬝ᵥ f.y = d * (f.g ⬝ᵥ u) := by
  obtain ⟨L,hL,hLu⟩ := ha f.y f.right
  obtain ⟨x,hx⟩ := f.decompose u
  refine ⟨L f.v,?_⟩
  calc
    _ = L u := hLu.symm
    _ = L (A *ᵥ x + (f.g ⬝ᵥ u) • f.v) := congrArg L hx
    _ = _ := by rw [map_add,hL,zero_add,map_smul,smul_eq_mul,mul_comm]

variable [IsDomain R]

theorem singular_of_cycle (hz : A *ᵥ z = 0) (hn : z ≠ 0) : A.det = 0 := by
  by_contra hd
  exact hn (mulVec_injective_of_det_ne_zero hd (hz.trans (mulVec_zero _).symm))

theorem Frame.primitive (f : Frame A) (ha : adjointOnCycles A u ℓ)
    (hz : A *ᵥ z = 0)
    (hne : (strict A u ℓ c).det ≠ 0)
    (hc : ∃ η : R, IsUnit η ∧ (ℓ ⬝ᵥ z)^2 = η * (strict A u ℓ c).det) :
    IsUnit (f.w ⬝ᵥ z) := by
  obtain ⟨η,hη,hcmp⟩ := hc
  have hn : z ≠ 0 := by
    intro he
    apply mul_ne_zero hη.ne_zero hne
    rw [← hcmp,he,dotProduct_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hd := singular_of_cycle hz hn
  rw [strict_det _ _ _ hd, f.factor] at hcmp hne
  obtain ⟨d,hℓ⟩ := f.adjoint_factor ha
  have he : ℓ ⬝ᵥ z = (f.w ⬝ᵥ z) * (ℓ ⬝ᵥ f.y) := by
    calc
      _ = ℓ ⬝ᵥ (f.w ⬝ᵥ z) • f.y := congrArg (fun x => ℓ ⬝ᵥ x) (f.cycle hz)
      _ = _ := by rw [dotProduct_smul, smul_eq_mul]
  have h₁ := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hne).1).1
  have h₂ := (mul_ne_zero_iff.mp hne).2
  have key : (f.w ⬝ᵥ z)^2 * d = η * (A + vecMulVec f.v f.w).det := by
    apply mul_right_cancel₀ (mul_ne_zero h₁ h₂)
    calc
      _ = ((f.w ⬝ᵥ z) * (ℓ ⬝ᵥ f.y)) ^ 2 := by rw [hℓ];ring
      _ = _ := by rw [← he,hcmp];ring
  have hun : IsUnit ((f.w ⬝ᵥ z)^2 * d) := key.symm ▸ (hη.mul f.unit)
  rw [pow_two] at hun
  exact (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hun).1).1

theorem nonzero_center [IsLocalRing R]
    (hs : finrank (ResidueField R) (fiber A (residue R)).ker ≤ 1)
    (ha : adjointOnCycles A u ℓ) (hz : A *ᵥ z = 0)
    (hne : (strict A u ℓ c).det ≠ 0)
    (hc : ∃ η : R, IsUnit η ∧ (ℓ ⬝ᵥ z)^2 = η * (strict A u ℓ c).det) :
    (fun i => residue R (z i)) ≠ 0 := by
  have hn : z ≠ 0 := by
    intro he
    obtain ⟨η,hη,hcmp⟩ := hc
    apply mul_ne_zero hη.ne_zero hne
    rw [← hcmp,he,dotProduct_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  obtain ⟨f⟩ := make_frame z hs hz hn
  have hu := (residue_ne_zero_iff_isUnit _).mpr (f.primitive ha hz hne hc)
  intro h0
  apply hu
  have h (i : I) : residue R (z i) = 0 := congrFun h0 i
  simp [dotProduct,h]

end DotsCurve.Center
#print axioms DotsCurve.Center.Frame.adjoint_factor
#print axioms DotsCurve.Center.Frame.primitive
#print axioms DotsCurve.Center.nonzero_center
