import Mathlib

/-! CP175. An elementary rank-two test on an additive image.
Every nonzero combination has to be detected against every nonzero
linear form, but no simultaneous spanning of a four-space is assumed. -/
noncomputable section
namespace DotsCurve.Evaluation
open Matrix

abbrev V (k : Type*) := Fin 2 → k
abbrev M (k : Type*) := Matrix (Fin 2) (Fin 2) k

variable {k G : Type*} [Field k] [Group G] {H : Subgroup G}

def wedge (x y : V k) : k := x 0 * y 1 - x 1 * y 0
def Detects (H : Subgroup G) (z : G → V k) : Prop :=
  ∀ w : V k, w ≠ 0 → ∃ x ∈ H, w ⬝ᵥ z x ≠ 0

def AdditiveOn (H : Subgroup G) (z : G → V k) : Prop :=
  ∀ g ∈ H, ∀ h ∈ H, z (g*h) = z g + z h

theorem rank_two {x y : G → V k} (hx : AdditiveOn H x) (hy : AdditiveOn H y)
    (ht : ∀ a b : k, a ≠ 0 ∨ b ≠ 0 → Detects H (fun g => a • x g + b • y g)) :
    ∃ g ∈ H, wedge (x g) (y g) ≠ 0 := by
  obtain ⟨h,hh,he⟩ := ht 1 0 (.inl one_ne_zero) ![1,0] (by simp)
  have hn : x h 0 ≠ 0 := by
    simpa [dotProduct,Fin.sum_univ_two] using he
  have hw : ![-x h 1,x h 0] ≠ 0 := fun h0 => hn (congrFun h0 1)
  obtain ⟨g,hg,he'⟩ := ht (-y h 0) (x h 0) (.inr hn) _ hw
  by_contra! h0
  have h₁ := h0 h hh
  have h₂ := h0 g hg
  have h₃ := h0 (h*g) (H.mul_mem hh hg)
  rw [hx h hh g hg,hy h hh g hg] at h₃
  apply he'
  simp only [wedge,Pi.add_apply] at h₁ h₂ h₃
  simp [dotProduct,Fin.sum_univ_two]
  linear_combination x h 0 * (h₃ - h₁ - h₂) - x g 0 * h₁

theorem onto_of_wedge {U : Type*} [AddCommGroup U] [Module k U] (F : U →ₗ[k] V k)
    {x y : U} (h : wedge (F x) (F y) ≠ 0) : Function.Surjective F := by
  intro z
  refine ⟨(wedge z (F y) / wedge (F x) (F y)) • x +
    (wedge (F x) z / wedge (F x) (F y)) • y, ?_⟩
  rw [map_add,map_smul,map_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  fin_cases i <;> simp [wedge] <;> ring

end DotsCurve.Evaluation
#print axioms DotsCurve.Evaluation.rank_two
#print axioms DotsCurve.Evaluation.onto_of_wedge