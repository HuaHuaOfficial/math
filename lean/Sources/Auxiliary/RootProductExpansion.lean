import RootSieveCoefficients
import RootSieveExpectation

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootProductExpansion

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {κ : J → Type*} [∀ j, Fintype (κ j)]

lemma one_coordinate_product (u e : J → ℝ) (i : J) :
    (∏ j, if j = i then e j else u j) =
      e i * ∏ j ∈ Finset.univ.erase i, u j := by
  rw [← G5.RootBlockBounds.prod_factor Finset.univ
    (fun j => if j = i then e j else u j) i (Finset.mem_univ i)]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [ite_eq_right (Finset.mem_erase.mp hj).1]

theorem sum_one_coordinate (u e : ∀ j, κ j → ℝ) (i : J) :
    (∑ q : ∀ j, κ j, e i (q i) * ∏ j ∈ Finset.univ.erase i, u j (q j)) =
      (∑ x : κ i, e i x) * ∏ j ∈ Finset.univ.erase i, ∑ x : κ j, u j x := by
  have hpoint (q : ∀ j, κ j) :=
    one_coordinate_product (fun j => u j (q j)) (fun j => e j (q j)) i
  simp_rw [← hpoint]
  rw [← Fintype.prod_sum (fun j (x : κ j) => if j = i then e j x else u j x)]
  have hsum (j : J) : (∑ x : κ j, if j = i then e j x else u j x) =
      if j = i then (∑ x : κ j, e j x) else (∑ x : κ j, u j x) := by
    by_cases h : j = i <;> simp [h]
  simp_rw [hsum]
  exact one_coordinate_product (fun j => ∑ x : κ j, u j x)
    (fun j => ∑ x : κ j, e j x) i

def lowerCoefficient (u e : ∀ j, κ j → ℝ) (q : ∀ j, κ j) : ℝ :=
  (∏ j, u j (q j)) -
    ∑ i, e i (q i) * ∏ j ∈ Finset.univ.erase i, u j (q j)

theorem lower_expansion (u e : ∀ j, κ j → ℝ) :
    (∑ q : ∀ j, κ j, lowerCoefficient u e q) =
      (∏ j, ∑ x : κ j, u j x) -
        ∑ i, (∑ x : κ i, e i x) *
          ∏ j ∈ Finset.univ.erase i, ∑ x : κ j, u j x := by
  unfold lowerCoefficient
  rw [Finset.sum_sub_distrib, ← Fintype.prod_sum, Finset.sum_comm]
  simp_rw [sum_one_coordinate]

theorem lowerCoefficient_mul (u e v : ∀ j, κ j → ℝ) (q : ∀ j, κ j) :
    lowerCoefficient (fun j x => u j x * v j x)
      (fun j x => e j x * v j x) q =
      lowerCoefficient u e q * ∏ j, v j (q j) := by
  unfold lowerCoefficient
  simp only [Finset.prod_mul_distrib, sub_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← G5.RootBlockBounds.prod_factor Finset.univ (fun j => v j (q j)) i hi]
  ring

theorem weighted_lower_expansion (u e v : ∀ j, κ j → ℝ) :
    (∑ q : ∀ j, κ j, lowerCoefficient u e q * ∏ j, v j (q j)) =
      (∏ j, ∑ x : κ j, u j x * v j x) -
        ∑ i, (∑ x : κ i, e i x * v i x) *
          ∏ j ∈ Finset.univ.erase i, ∑ x : κ j, u j x * v j x := by
  simp_rw [← lowerCoefficient_mul]
  exact lower_expansion (fun j x => u j x * v j x) (fun j x => e j x * v j x)

end G5.RootProductExpansion

#print axioms G5.RootProductExpansion.lower_expansion
#print axioms G5.RootProductExpansion.weighted_lower_expansion
