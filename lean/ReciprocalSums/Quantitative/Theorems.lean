import ReciprocalSums.Quantitative.RealScales
import ReciprocalSums.Quantitative.LocalOpenSets
import ReciprocalSums.Quantitative.GeneralHypotheses
import ReciprocalSums.Quantitative.SimultaneousValues

/-!
# Simultaneous prime values in a real quadratic field

Theorems 10.1 and 6.1 of *Rational values of two symmetric sums and the
five-variable threshold*. Each congruence coset is represented by the
integer residues at its own precision. The lower bound counts integer
pairs, not generators, ideals, or assignments of prime values.
-/
open ReciprocalSums.CrossPrime
namespace ReciprocalSums.Quantitative
set_option autoImplicit false

/-- Stronger intermediate statement in one CRT class. -/
theorem all_frames : General := by
  intro k D hk _ coords adm
  exact lower_of_mass (ReciprocalSums.CrossKai.arbitrary_mass hk) coords adm

end ReciprocalSums.Quantitative

namespace ReciprocalSums
open ReciprocalSums.Quantitative
set_option autoImplicit false

/-- Any fixed number of lines. The proof does not need additional
resultant or determinant primes once the displayed local tests hold. -/
theorem theorem_10_1 {k : ℕ} {C : Cosets k} (h : TenData C) : C.Count :=
  theorem_10_1_cosets_of_general all_frames h

/-- The original four lines and the indefinite quadratic, with
arbitrary fixed valuations including that of x − y. -/
theorem theorem_6_1 (K : ℤ) (C : Cosets 4) (hk : 32 ≤ K) (h4 : 4 ∣ K)
    (hf : C.forms = four K 1) (hs : 2 ∈ C.S ∧ 3 ∈ C.S ∧ 5 ∈ C.S)
    (h : C.Box) (hy : ∀ p ∈ C.S, ∀ x y : ℤ, C.Stays p x y → ¬ (p:ℤ) ∣ y) :
    C.Count :=
  theorem_6_1_cosets_of_general all_frames K C hk h4 hf hs h hy

/-- The open-set formulation, including the choice of local balls. -/
theorem theorem_6_1_open {K : ℤ} (D : OpenSixData K) : D.Count :=
  theorem_6_1_open_of_general all_frames D

/-- The same estimate holds for every admissible fixed choice of subballs. -/
theorem theorem_6_1_selected {K : ℤ} (D : OpenSixData K) (C : Cosets 4)
    (h : D.Selected C) : C.Count :=
  h.count all_frames

end ReciprocalSums
