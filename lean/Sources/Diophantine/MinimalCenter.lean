import Mathlib

/-!
CP98. Two-term minimal complex at the characteristic-zero center.
This is only the linear algebra in the two free central lines of OA1, §9.11.
The special upper bound is sufficient; the special lower bound is deduced here.
No identification of either fiber with a Selmer group is assumed in a definition.
-/

noncomputable section
namespace DotsCurve.Center
open Module IsLocalRing

variable {R : Type*} [CommRing R] [IsLocalRing R]
  {I J : Type*} [Fintype I] [DecidableEq I]

def fiber (A : Matrix J I R) {F : Type*} [Field F] (ρ : R →+* F) :
    (I → F) →ₗ[F] (J → F) :=
  Matrix.toLin' (A.map ρ)

def minimal (A : Matrix J I R) : Prop := ∀ j i, A j i ∈ maximalIdeal R

theorem residue_zero {A : Matrix J I R} (h : minimal A) : fiber A (residue R) = 0 := by
  have hz : A.map (residue R) = 0 := by
    ext j i
    exact (residue_eq_zero_iff _).mpr (h j i)
  rw [fiber, hz, map_zero]

theorem residue_dim {A : Matrix J I R} (h : minimal A) :
    finrank (ResidueField R) (fiber A (residue R)).ker = Fintype.card I := by
  rw [residue_zero h, LinearMap.ker_zero, finrank_top, finrank_pi]

variable (F : Type*) [Field F] [Algebra R F] [IsFractionRing R F]

theorem first_line {A : Matrix J I R} (h : minimal A)
    (hs : finrank (ResidueField R) (fiber A (residue R)).ker ≤ 1)
    (hg : 0 < finrank F (fiber A (algebraMap R F)).ker) :
    A = 0 ∧ Fintype.card I = 1 ∧ finrank (ResidueField R) (fiber A (residue R)).ker = 1 := by
  rw [residue_dim h] at hs ⊢
  have rank := (fiber A (algebraMap R F)).finrank_range_add_finrank_ker
  rw [finrank_pi] at rank
  have hz : finrank F (fiber A (algebraMap R F)).range = 0 := by omega
  have hA := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  refine ⟨?_, by omega, by omega⟩
  apply Matrix.map_injective (IsFractionRing.injective R F)
  change A.map (algebraMap R F) = (0 : Matrix J I R).map (algebraMap R F)
  rw [Matrix.map_zero _ (map_zero _)]
  apply Matrix.toLin'.injective
  rw [map_zero]
  exact hA

theorem two_lines [Fintype J] {A : Matrix J I R} (h : minimal A)
    (hs : finrank (ResidueField R) (fiber A (residue R)).ker ≤ 1)
    (hg : 0 < finrank F (fiber A (algebraMap R F)).ker)
    (hg' : finrank F ((J → F) ⧸ (fiber A (algebraMap R F)).range) = 1) :
    A = 0 ∧ Fintype.card I = 1 ∧ Fintype.card J = 1 ∧
    finrank (ResidueField R) (fiber A (residue R)).ker = 1 ∧
    finrank (ResidueField R) ((J → ResidueField R) ⧸ (fiber A (residue R)).range) = 1 := by
  obtain ⟨hz, hI, hs'⟩ := first_line F h hs hg
  have hJ := (fiber A (algebraMap R F)).range.finrank_quotient_add_finrank
  rw [hg', finrank_pi] at hJ
  have h0 : fiber A (algebraMap R F) = 0 := by
    rw [hz, fiber, Matrix.map_zero _ (map_zero _), map_zero]
  rw [h0, LinearMap.range_zero, finrank_bot, add_zero] at hJ
  refine ⟨hz, hI, hJ.symm, hs', ?_⟩
  have hq := (fiber A (residue R)).range.finrank_quotient_add_finrank
  rw [residue_zero h, LinearMap.range_zero, finrank_bot, add_zero, finrank_pi, ← hJ] at hq
  rw [residue_zero h, LinearMap.range_zero]
  exact hq

end DotsCurve.Center
#print axioms DotsCurve.Center.first_line
#print axioms DotsCurve.Center.two_lines
