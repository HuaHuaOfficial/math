import ReciprocalSums.Arithmetic.Divisor
import ReciprocalSums.Arithmetic.Exceptional

/-! A symmetric integer interval contributes both signs to the divisor moment. -/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace ReciprocalSums.MeanValues

theorem tau_short (X : ℕ) :
    ∑ n ∈ short X, tau n.natAbs ^ 4 ≤ 2*X*(1+Real.log X)^16 := by
  have hm (n : ℤ) (hn : n ∈ short X) : n.natAbs ∈ Icc 0 X := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have ht (m : ℕ) : ((short X).filter fun n => n.natAbs = m).card ≤ 2 := by
    have hs : ((short X).filter fun n => n.natAbs = m) ⊆ {(m:ℤ),-(m:ℤ)} := by
      intro n hn
      have h := (mem_filter.mp hn).2
      simp only [mem_insert,mem_singleton]
      omega
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  rw [← sum_fiberwise_of_maps_to' hm (fun m => tau m ^ 4)]
  calc
    _ ≤ ∑ m ∈ Icc 0 X, 2 * tau m ^ 4 := by
      refine sum_le_sum fun m _ => ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht m) (by positivity)
    _ = 2 * ∑ m ∈ Icc 1 X, tau m ^ 4 := by
      rw [← mul_sum]
      have h : Icc 0 X = insert 0 (Icc 1 X) := by
        ext n
        simp only [mem_insert,mem_Icc]
        omega
      rw [h,sum_insert (by simp)]
      simp [tau]
    _ ≤ _ := by
      rw [mul_assoc (2:ℝ)]
      exact mul_le_mul_of_nonneg_left (tau_fourth X) (by norm_num)

end ReciprocalSums.MeanValues
