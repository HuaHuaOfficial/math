import ReciprocalSums.AnalyticNumberTheory.GoldbachLarge
import ReciprocalSums.PrimeDistribution.GreenSawhneyApproximation

namespace ReciprocalSums.PrimeSums.Analytic
noncomputable section
open Finset ReciprocalSums.Diophantine.Literature Conjectures.Goldbach.AnalyticLargeSieve_aux
open scoped Classical

def scale (Y : ℕ) : ℕ := ⌊Real.sqrt (Y:ℝ)⌋₊
def err (Y : ℕ) (n : ℕ) : ℂ :=
  (((symmetricPrime - rawCramer (cutoff Y)) (n:ℤ)) : ℂ)
def farey (q : ℕ) := (range q).filter (fun a => Nat.Coprime a q)
def signal (Y q a : ℕ) :=
  ∑ k ∈ Ico 1 (1+scale Y), err Y k * Ex ((k : ℝ) * ((a : ℝ) / q))
def cost (Y Q : ℕ) :=
  (Real.pi * (scale Y : ℝ) + (Q : ℝ)^2) * ∑ k ∈ Ico 1 (1+scale Y), ‖err Y k‖^2
def highCount (Y Q : ℕ) (L : ℝ) :=
  ∑ q ∈ Icc 1 Q, ((farey q).filter (fun a => L ≤ ‖signal Y q a‖)).card

theorem second (Y Q : ℕ) :
    (∑ q ∈ Icc 1 Q, ∑ a ∈ farey q, ‖signal Y q a‖^2) ≤ cost Y Q :=
  large_sieve 1 (scale Y) Q (err Y)

theorem high (Y Q : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (highCount Y Q L : ℝ) * L^2 ≤ cost Y Q := by
  unfold highCount
  rw [Nat.cast_sum, Finset.sum_mul]
  refine le_trans (sum_le_sum ?_) (second Y Q)
  intro q _
  let s := (farey q).filter (fun a => L ≤ ‖signal Y q a‖)
  calc
    _ = ∑ _a ∈ s, L^2 := by simp only [sum_const, nsmul_eq_mul, s]
    _ ≤ ∑ a ∈ s, ‖signal Y q a‖^2 := by
      refine sum_le_sum (fun a ha => ?_)
      exact pow_le_pow_left₀ hL (mem_filter.mp ha).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)

end
end ReciprocalSums.PrimeSums.Analytic
