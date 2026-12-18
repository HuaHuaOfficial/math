import PrimeCramerActual

noncomputable section
open Finset
open scoped BigOperators Classical

namespace DotsCramerCutoff
variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem alternating_cube_cancel (V : Finset ι) (hV : V.Nonempty) :
    (∑ S∈V.powerset, (-1:ℝ)^S.card)=0 := by
  have h := prod_one_add (f := fun _ : ι => (-1:ℝ)) V
  obtain ⟨i,hi⟩ := hV
  have hz : (∏ _j∈V, (1+(-1):ℝ)) = 0 := prod_eq_zero hi (by norm_num)
  rw [hz] at h
  simpa using h.symm

/-- The cutoff expansion cancels all common low-prime factors. Every
remaining error, including the finite sieve remainder, can be signed. -/
theorem signed_cutoff_bound (V : Finset ι) (hV : V.Nonempty) (M : Finset ι→ℝ)
    (c η : ℝ) (h : ∀ S∈V.powerset, |M S-c|≤η) :
    |∑ S∈V.powerset,(-1:ℝ)^S.card*M S| ≤ (2:ℝ)^V.card*η := by
  have hz : (∑ S∈V.powerset,(-1:ℝ)^S.card*c)=0 := by
    rw [←sum_mul,alternating_cube_cancel V hV,zero_mul]
  have hsum : (∑ S∈V.powerset,(-1:ℝ)^S.card*(M S-c)) =
      ∑ S∈V.powerset,(-1:ℝ)^S.card*M S := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib,hz,sub_zero]
  rw [←hsum]
  calc
    _ ≤ ∑ S∈V.powerset, |(-1:ℝ)^S.card*(M S-c)| := by
      simpa [Real.norm_eq_abs] using
        norm_sum_le V.powerset (fun S => (-1:ℝ)^S.card*(M S-c))
    _ ≤ ∑ _S∈V.powerset, η := by
      apply sum_le_sum
      intro S hS
      simpa [abs_mul,abs_pow] using h S hS
    _ = _ := by simp [card_powerset,nsmul_eq_mul]

/-- A uniform quantitative tail comparison, combined with cancellation,
reduces the isolated cutoff step to the accuracy of the widened moments. -/
theorem signed_cutoff_tail_with_error (V : Finset ι) (hV : V.Nonempty)
    (M H : Finset ι → ℝ) (c ξ ε : ℝ)
    (hH : ∀ S∈V.powerset, |H S-1|≤ξ)
    (hM : ∀ S∈V.powerset, |M S-c*H S|≤ε) :
    |∑ S∈V.powerset,(-1:ℝ)^S.card*M S| ≤ (2:ℝ)^V.card*(|c| * ξ+ε) := by
  apply signed_cutoff_bound V hV M c
  intro S hS
  have he : M S-c=(M S-c*H S)+c*(H S-1) := by ring
  rw [he]
  calc
    _ ≤ |M S-c*H S|+|c*(H S-1)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul]
      exact (add_le_add (hM S hS) (mul_le_mul_of_nonneg_left (hH S hS) (abs_nonneg _))).trans_eq
        (add_comm _ _)

#print axioms signed_cutoff_bound
#print axioms signed_cutoff_tail_with_error
end DotsCramerCutoff
