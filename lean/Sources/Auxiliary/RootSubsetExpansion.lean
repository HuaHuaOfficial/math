import RootProductExpansion

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootSubsetExpansion
open G5.RootSieveCoefficients G5.RootBonferroni G5.RootSieveModel
open G5.RootSieveExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_powersetCard (f : Finset ι → ℝ) (k : ℕ) :
    (∑ D ∈ (Finset.univ : Finset ι).powersetCard k, f D) =
      ∑ D : Finset ι, if D.card = k then f D else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext D
  simp

theorem sum_cardwise (f : Finset ι → ℝ) (a : ℕ → ℝ) (r : ℕ) :
    (∑ D : Finset ι, if D.card ≤ r then a D.card * f D else 0) =
      ∑ k ∈ Finset.range (r + 1), a k *
        ∑ D ∈ (Finset.univ : Finset ι).powersetCard k, f D := by
  classical
  simp_rw [sum_powersetCard, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro D hD
  by_cases h : D.card ≤ r
  · rw [ite_eq_left h]
    symm
    rw [Finset.sum_eq_single D.card]
    · simp
    · intro k hk hne
      simp [Ne.symm hne]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    have hne : D.card ≠ k := by
      have hk' := Finset.mem_range.mp hk
      omega
    simp [hne]

theorem upper_sum (f : Finset ι → ℝ) (m : ℕ) :
    (∑ D : Finset ι, upperCoefficient m D.card * f D) =
      ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k *
        ∑ D ∈ (Finset.univ : Finset ι).powersetCard k, f D := by
  unfold upperCoefficient
  simp only [ite_mul, zero_mul]
  exact sum_cardwise f (fun k => (-1 : ℝ) ^ k) (2 * m)

theorem extra_sum (f : Finset ι → ℝ) (m : ℕ) :
    (∑ D : Finset ι, extraCoefficient m D.card * f D) =
      ∑ D ∈ (Finset.univ : Finset ι).powersetCard (2 * m + 1), f D := by
  unfold extraCoefficient
  simp only [ite_mul, one_mul, zero_mul]
  exact (sum_powersetCard f (2 * m + 1)).symm

theorem upper_model (g : ι → ℝ) (m : ℕ) :
    (∑ D : Finset ι, upperCoefficient m D.card * ∏ i ∈ D, g i) =
      modelTruncation g (2 * m) :=
  upper_sum (fun D => ∏ i ∈ D, g i) m

theorem extra_model (g : ι → ℝ) (m : ℕ) :
    (∑ D : Finset ι, extraCoefficient m D.card * ∏ i ∈ D, g i) =
      modelTruncation g (2 * m) - modelTruncation g (2 * m + 1) := by
  rw [model_gap]
  exact extra_sum (fun D => ∏ i ∈ D, g i) m

noncomputable def event (P : ι → Prop) (D : Finset ι) : ℝ := by
  classical
  exact if (∀ i ∈ D, P i) then 1 else 0

theorem upper_event (P : ι → Prop) (m : ℕ) :
    (∑ D : Finset ι, upperCoefficient m D.card * event P D) =
      subsetTruncation Finset.univ P (2 * m) := by
  classical
  rw [upper_sum]
  unfold subsetTruncation
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro D hD
  unfold event
  split_ifs <;> rfl

theorem extra_event (P : ι → Prop) (m : ℕ) :
    (∑ D : Finset ι, extraCoefficient m D.card * event P D) =
      subsetTruncation Finset.univ P (2 * m) -
        subsetTruncation Finset.univ P (2 * m + 1) := by
  classical
  rw [extra_sum, subsetTruncation_eq, subsetTruncation_eq, upper_sub_lower]
  convert! subset_moment_eq_choose Finset.univ P (2 * m + 1) using 1
  apply Finset.sum_congr rfl
  intro D hD
  unfold event
  split_ifs <;> rfl

end G5.RootSubsetExpansion

#print axioms G5.RootSubsetExpansion.upper_model
#print axioms G5.RootSubsetExpansion.extra_model
#print axioms G5.RootSubsetExpansion.extra_event
