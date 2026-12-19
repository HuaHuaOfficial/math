import ReciprocalSums.Analysis.Recurrence.Diff
open Finset Polynomial
open scoped Classical
noncomputable section
namespace ReciprocalSums.ReturnTimes
set_option autoImplicit false
set_option maxHeartbeats 1700000

def window (N : ℕ) := Icc (-(N:ℤ)) N

theorem difference_sum {A : Finset ℤ} {N : ℕ}
    (ha : A ⊆ Icc 1 (N:ℤ)) :
    ∑ h ∈ window N, ((slice A h).card:ℝ) = (A.card:ℝ)^2 := by
  have he (h : ℤ) : ((slice A h).card:ℝ) =
      ∑ n ∈ A, if n+h ∈ A then (1:ℝ) else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  simp_rw [he]
  rw [sum_comm]
  have he' (n : ℤ) (hn : n ∈ A) :
      (∑ h ∈ window N, if n+h ∈ A then (1:ℝ) else 0) = (A.card:ℝ) := by
    rw [←sum_filter]
    have hbij : ∑ _ ∈ (window N).filter (fun h => n+h ∈ A), (1:ℝ) = ∑ _ ∈ A, (1:ℝ) := by
      refine sum_bij (fun h _ => n+h) (fun h hh => (mem_filter.mp hh).2) ?_ ?_ (fun _ _ => rfl)
      · intro i _ j _ hi
        omega
      · intro m hm
        have := mem_Icc.mp (ha hm)
        have := mem_Icc.mp (ha hn)
        exact ⟨m-n,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by simpa using hm⟩,by omega⟩
    rw [hbij]
    simp
  rw [sum_congr rfl he',sum_const,nsmul_eq_mul,sq]

def popular (A : Finset ℤ) (N : ℕ) (σ : ℝ) :=
  (window N).filter fun h => σ*N ≤ ((slice A h).card:ℝ)

theorem many_shifts {A : Finset ℤ} {N : ℕ} {ρ σ : ℝ} (hN : 0 < N)
    (ha : A ⊆ Icc 1 (N:ℤ)) (hρ : 0 < ρ) (hs : 0 ≤ σ)
    (he : 4 * σ = ρ^2) (hd : ρ*N ≤ (A.card:ℝ)) :
    σ*N ≤ ((popular A N σ).card:ℝ) := by
  let D := popular A N σ
  have h0 : 0 < (N:ℝ) := by positivity
  have hw : ((window N).card:ℝ) ≤ 3*N := by
    exact_mod_cast (show (window N).card ≤ 3*N by rw [window,Int.card_Icc]; omega)
  have hsize : A.card ≤ N := (card_le_card ha).trans (by rw [Int.card_Icc];omega)
  have hmass : (A.card:ℝ)^2 ≤ ((window N).card:ℝ) * (σ*N) + (D.card:ℝ)*N := by
    rw [←difference_sum ha]
    calc
      _ ≤ ∑ h ∈ window N, (σ*N + if σ*N ≤ ((slice A h).card:ℝ) then (N:ℝ) else 0) := by
        refine sum_le_sum fun h _ => ?_
        split
        · have hh : ((slice A h).card:ℝ) ≤ N := by
            exact_mod_cast ((card_filter_le A (fun n => n+h ∈ A)).trans hsize)
          exact hh.trans (le_add_of_nonneg_left (by positivity))
        · rename_i hn
          rw [add_zero]
          exact (not_le.mp hn).le
      _ = _ := by rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]; rfl
  apply le_of_mul_le_mul_right _ h0
  calc
    σ*N*N = (ρ*N)^2 - (3*N)*(σ*N) := by rw [mul_pow,←he];ring
    _ ≤ (A.card:ℝ)^2 - ((window N).card:ℝ) * (σ*N) := by gcongr
    _ ≤ _ := by change _ ≤ (D.card:ℝ)*N; linarith only [hmass]
end ReciprocalSums.ReturnTimes
