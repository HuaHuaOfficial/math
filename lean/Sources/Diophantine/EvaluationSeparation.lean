import DotsEvaluationPlane

/-! CP177. A quadratic polynomial detects the conjugate summands
without appealing to the semisimplicity of an induced representation.
One unequal determinant suffices, with the direction chosen by the
involution. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix
variable {k G : Type*} [Field k] [Group G]

def separate (A B : M k) := A*A - B.trace • A + B.det • (1 : M k)

theorem separate_self (A : M k) : separate A A = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [separate,Matrix.mul_apply,Fin.sum_univ_two,trace_fin_two,det_fin_two] <;> ring

theorem scalar_equation {A B : M k} (h : separate A B = 0) :
    (A.trace - B.trace) • A = (A.det - B.det) • (1 : M k) := by
  have h' := separate_self A
  unfold separate at h' h
  rw [sub_smul,sub_smul]
  ext i j
  have he := congrArg (fun T : M k => T i j) (h.trans h'.symm)
  simp only [Matrix.add_apply,Matrix.sub_apply] at he ⊢
  linear_combination he

theorem determinant_test {A B : M k} (h₁ : separate A B = 0) (h₂ : separate B A = 0) :
    A.det = B.det := by
  have h := scalar_equation h₁
  by_cases ht : A.trace = B.trace
  · rw [ht,sub_self,zero_smul] at h
    have h' := congrArg (fun C : M k => C 0 0) h
    simpa using (sub_eq_zero.mp (show A.det-B.det=0 by simpa using h'.symm))
  have h' := scalar_equation h₂
  rw [←neg_sub A.trace,←neg_sub A.det,neg_smul,neg_smul,neg_inj] at h'
  exact congrArg Matrix.det (smul_right_injective (M k) (sub_ne_zero.mpr ht) (h.trans h'.symm))

theorem separate_exists (ρ : G →* M k) {σ : G ≃* G} (hs : Function.Involutive σ)
    (hd : ∃ g, (ρ g).det ≠ (ρ (σ g)).det) :
    ∃ g, separate (ρ g) (ρ (σ g)) ≠ 0 := by
  obtain ⟨g,hg⟩ := hd
  by_contra! h
  exact hg (determinant_test (h g) (by simpa only [hs g] using h (σ g)))

theorem action (A B : M k) (x : V k) :
    separate A B *ᵥ x = A *ᵥ (A *ᵥ x) - B.trace • (A *ᵥ x) + B.det • x := by
  rw [separate,add_mulVec,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,mulVec_mulVec]

theorem elimination {A B : M k} {v w x y : V k}
    (h₀ : v ⬝ᵥ x + w ⬝ᵥ y = 0)
    (h₁ : v ⬝ᵥ (A *ᵥ x) + w ⬝ᵥ (B *ᵥ y) = 0)
    (h₂ : v ⬝ᵥ (A *ᵥ (A *ᵥ x)) + w ⬝ᵥ (B *ᵥ (B *ᵥ y)) = 0) :
    v ⬝ᵥ (separate A B *ᵥ x) = 0 := by
  have h : w ⬝ᵥ (separate B B *ᵥ y) = 0 := by rw [separate_self,zero_mulVec,dotProduct_zero]
  rw [action,dotProduct_add,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h ⊢
  linear_combination h₂ - B.trace*h₁ + B.det*h₀ - h

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.separate_exists
#print axioms DotsCurve.Evaluation.elimination