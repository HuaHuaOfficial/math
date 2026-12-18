import RootMomentTransfer

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootSiftedMass
open G5.RootBonferroni G5.RootMomentTransfer

variable {J α : Type*} [Fintype J] [DecidableEq J]
variable {κ : J → Type*} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

theorem avoidance_eq_indicator (P : ∀ j, κ j → Prop) :
    (∏ j, avoidance (hitCount Finset.univ (P j))) =
      (by classical exact if (∀ j i, ¬ P j i) then (1 : ℝ) else 0) := by
  classical
  by_cases h : ∀ j i, ¬ P j i
  · rw [ite_eq_left h]
    apply Finset.prod_eq_one
    intro j hj
    have hz : hitCount Finset.univ (P j) = 0 :=
      (hitCount_eq_zero_iff Finset.univ (P j)).mpr (fun i hi => h j i)
    simp [avoidance, hz]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨j, i, hji⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have hn : hitCount Finset.univ (P j) ≠ 0 := by
      intro hz
      exact ((hitCount_eq_zero_iff Finset.univ (P j)).mp hz i (Finset.mem_univ i)) hji
    simp [avoidance, hn]

theorem avoidanceMass_eq_filtered (Ω : Finset α) (w : α → ℝ)
    (P : ∀ j, κ j → α → Prop) :
    avoidanceMass Ω w P =
      (by classical exact ∑ a ∈ Ω.filter (fun a => ∀ j i, ¬ P j i a), w a) := by
  classical
  unfold avoidanceMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  rw [avoidance_eq_indicator]
  split_ifs <;> simp

end G5.RootSiftedMass

#print axioms G5.RootSiftedMass.avoidanceMass_eq_filtered
