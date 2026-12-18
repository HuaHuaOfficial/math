import RootBlockBounds
set_option autoImplicit false
open scoped BigOperators
namespace G5.RootSieveCoefficients
variable {ι : Type*} [DecidableEq ι]

lemma abs_prod_le_one (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) : |∏ i ∈ s, u i| ≤ 1 := by
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (fun i (_ : i ∈ s) => abs_nonneg (u i)) hu

theorem coefficient_bound (s : Finset ι) (u e : ι → ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) (he : ∀ i ∈ s, |e i| ≤ 1)
    (hd : ∀ i ∈ s, u i ≠ 0 → e i = 0) :
    |(∏ i ∈ s, u i) - ∑ i ∈ s, e i * (∏ j ∈ s.erase i, u j)| ≤ 1 := by
  by_cases hzero : ∃ i ∈ s, u i = 0
  · obtain ⟨i, hi, hui⟩ := hzero
    rw [Finset.prod_eq_zero hi hui]
    have hsum : (∑ j ∈ s, e j * (∏ k ∈ s.erase j, u k)) =
        e i * (∏ k ∈ s.erase i, u k) := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        have hij : i ∈ s.erase j := Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩
        rw [Finset.prod_eq_zero hij hui, mul_zero]
      · intro hnot
        exact False.elim (hnot hi)
    rw [hsum, zero_sub, abs_neg, abs_mul]
    have hp := abs_prod_le_one (s.erase i) u
      (fun j hj => hu j (Finset.mem_of_mem_erase hj))
    calc
      |e i| * |∏ k ∈ s.erase i, u k| ≤ 1 * 1 :=
        mul_le_mul (he i hi) hp (abs_nonneg _) (by norm_num)
      _ = 1 := by ring
  · have he0 : ∀ i ∈ s, e i = 0 := by
      intro i hi
      apply hd i hi
      intro hui
      exact hzero ⟨i, hi, hui⟩
    have hz : (∑ i ∈ s, e i * (∏ j ∈ s.erase i, u j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [he0 i hi, zero_mul]
    rw [hz, sub_zero]
    exact abs_prod_le_one s u hu

def upperCoefficient (m k : ℕ) : ℝ := if k ≤ 2 * m then (-1 : ℝ) ^ k else 0
def extraCoefficient (m k : ℕ) : ℝ := if k = 2 * m + 1 then 1 else 0

theorem actual_coefficient_bound (s : Finset ι) (m k : ι → ℕ) :
    |(∏ i ∈ s, upperCoefficient (m i) (k i)) -
      ∑ i ∈ s, extraCoefficient (m i) (k i) *
        (∏ j ∈ s.erase i, upperCoefficient (m j) (k j))| ≤ 1 := by
  apply coefficient_bound
  · intro i hi
    unfold upperCoefficient
    split_ifs <;> simp
  · intro i hi
    unfold extraCoefficient
    split_ifs <;> norm_num
  · intro i hi hu
    unfold upperCoefficient at hu
    have hk : k i ≤ 2 * m i := by
      by_contra hn
      exact hu (ite_eq_right hn)
    unfold extraCoefficient
    rw [ite_eq_right (by omega)]

theorem choice_sigma_injective {J : Type*} [Fintype J] [DecidableEq J]
    {κ : J → Type*} [∀ j, DecidableEq (κ j)] :
    Function.Injective (fun q : ∀ j, Finset (κ j) => Finset.univ.sigma q) := by
  intro q r h
  funext j
  apply Finset.ext
  intro i
  have he := congrArg (fun s : Finset (Sigma κ) => (Sigma.mk j i) ∈ s) h
  exact Iff.of_eq (by simpa using he)

end G5.RootSieveCoefficients

#print axioms G5.RootSieveCoefficients.actual_coefficient_bound
#print axioms G5.RootSieveCoefficients.choice_sigma_injective
