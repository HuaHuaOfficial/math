import RootSieveDivisors

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootFiniteSupport
open G5.RootSieveCoefficients G5.RootBlockPolynomial G5.RootSieveDivisors

theorem finite_selected_product_le {n : ℕ} (d : Fin n → Finset ℕ)
    (m : ℕ) (z : ℝ) (hz : 1 ≤ z)
    (hsize : ∀ j, (d j).card ≤ 2 * (m + j.val) + 1)
    (hp : ∀ j p, p ∈ d j → (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j.val)) :
    (∏ j, ∏ p ∈ d j, (p : ℝ)) ≤ z ^ (4 * (m : ℝ) + 6) := by
  let D : ℕ → Finset ℕ := fun j => if h : j < n then d ⟨j,h⟩ else ∅
  have hs : ∀ j ∈ Finset.range n, (D j).card ≤ 2 * (m + j) + 1 := by
    intro j hj
    have hlt := Finset.mem_range.mp hj
    simpa [D,hlt] using hsize ⟨j,hlt⟩
  have hp' : ∀ j ∈ Finset.range n, ∀ p ∈ D j,
      (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j) := by
    intro j hj p hq
    have hlt := Finset.mem_range.mp hj
    exact hp ⟨j,hlt⟩ p (by simpa [D,hlt] using hq)
  have h := G5.RootDivisorSupport.selected_product_le D m n z hz hs hp'
  rw [← Fin.prod_univ_eq_prod_range] at h
  simpa [D] using h

variable {n : ℕ} (B : Fin n → Finset ℕ)

theorem lower_divisor_bound (m : ℕ) (z : ℝ) (hz : 1 ≤ z)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hp : ∀ j p, p ∈ B j → (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j.val))
    (q : ∀ j, Finset (B j)) (hq : lowerLambda (fun j : Fin n => m + j.val) q ≠ 0) :
    (divisor B q : ℝ) ≤ z ^ (4 * (m : ℝ) + 6) := by
  rw [divisor_product B q hB]
  push_cast
  apply finite_selected_product_le (parts B q) m z hz
  · intro j
    exact Finset.card_image_le.trans (lower_support _ q hq j)
  · intro j p hq'
    exact hp j p (parts_subset B q j hq')

theorem upper_support (m : Fin n → ℕ) (q : ∀ j, Finset (B j))
    (hq : upperLambda m q ≠ 0) (j : Fin n) : (q j).card ≤ 2 * m j := by
  by_contra hn
  have hu : upperCoefficient (m j) (q j).card = 0 := by
    unfold upperCoefficient
    rw [ite_eq_right hn]
  exact hq (Finset.prod_eq_zero (Finset.mem_univ j) hu)

theorem upper_divisor_bound (m : ℕ) (z : ℝ) (hz : 1 ≤ z)
    (hB : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hp : ∀ j p, p ∈ B j → (p : ℝ) ≤ z ^ ((1 / 2 : ℝ) ^ j.val))
    (q : ∀ j, Finset (B j)) (hq : upperLambda (fun j : Fin n => m + j.val) q ≠ 0) :
    (divisor B q : ℝ) ≤ z ^ (4 * (m : ℝ) + 6) := by
  rw [divisor_product B q hB]
  push_cast
  apply finite_selected_product_le (parts B q) m z hz
  · intro j
    exact Finset.card_image_le.trans ((upper_support B _ q hq j).trans (by omega))
  · intro j p hq'
    exact hp j p (parts_subset B q j hq')

end G5.RootFiniteSupport

#print axioms G5.RootFiniteSupport.lower_divisor_bound
#print axioms G5.RootFiniteSupport.upper_divisor_bound
