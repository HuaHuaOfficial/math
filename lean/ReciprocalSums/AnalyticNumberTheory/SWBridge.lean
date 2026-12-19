import ReciprocalSums.AnalyticNumberTheory.SW
import ReciprocalSums.PrimeDistribution.GreenSawhneyApproximation
import ReciprocalSums.Diophantine.ProfileSavings

noncomputable section
open Finset Filter ReciprocalSums.Diophantine.Literature ReciprocalSums.Diophantine.PrimePower ReciprocalSums.Diophantine.PrimeProfile OAI.LargePrimeGaps
open scoped Classical
namespace ReciprocalSums.AnalyticEstimates

def primeError (N : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  (∑ n ∈ Ioc 0 N, χ (n : ZMod q) * (symmetricPrime n : ℂ)) -
    if χ = 1 then (N : ℂ) else 0

theorem comparison {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖primeCharacterError N χ - primeError N χ‖ ≤
    (((N.sqrt+1)*(Nat.log 2 N+1):ℕ):ℝ)*Real.log N := by
  unfold primeCharacterError primeCharacterPrefix primeError
  rw [Nat.floor_natCast, Complex.ofReal_natCast, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (correction_prefix_bound hN))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := Ioc 0 N)
    (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hn).2))
    (fun _ _ _ => abs_nonneg _))
  apply sum_le_sum
  intro n _
  rw [← mul_sub, norm_mul]
  have he : (ArithmeticFunction.vonMangoldt n : ℂ) - (symmetricPrime n : ℂ) =
      (correction n : ℂ) := by simp [symmetricPrime, correction]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (χ.norm_le_one _)

theorem price (A : ℕ) : ∀ᶠ N : ℕ in atTop,
    (((N.sqrt+1)*(Nat.log 2 N+1):ℕ):ℝ)*Real.log N ≤ N / (Real.log N)^A := by
  filter_upwards [sqrt_log_absorb 1 (2+A) 3, ReciprocalSums.MeanValues.Lattice.log_eventually 1,
    eventually_ge_atTop 1] with N hp hl hn
  have h2 : (2:ℝ)^(Nat.log 2 N) ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hlg := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlg
  have hlog : (Nat.log 2 N:ℝ)+1 ≤ 3 * Real.log N := by
    have ht : (0.5:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 N))]
  have hpos : 0 < Real.log N := by linarith
  rw [le_div_iff₀ (by positivity)]
  push_cast
  calc
    _ ≤ ((N.sqrt:ℝ)+1)*(3*Real.log N)*Real.log N*(Real.log N)^A := by gcongr
    _ = 3 * (Real.log N)^(2+A) * ((N.sqrt:ℝ)+1) := by rw [pow_add]; ring
    _ ≤ _ := hp N (by omega)

theorem primeSW (A : ℕ) (B : ℝ) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (Real.log N)^B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        ‖primeError N χ‖ ≤ N / (Real.log N)^A := by
  obtain ⟨M,hM,x,hx,hs⟩ := siegelWalfisz ((A+1:ℕ):ℝ) B (by positivity) hB
  filter_upwards [price (A+1), ReciprocalSums.MeanValues.Lattice.log_eventually (M+1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x),
    eventually_ge_atTop 1] with N hp hl hn hn1
  intro q hq hlog χ hχ
  have hu := hs N hn q hq hlog χ hχ
  have ht : 0 < Real.log N := by linarith
  rw [Real.rpow_neg ht.le,Real.rpow_natCast,←div_eq_mul_inv] at hu
  have hd := (comparison hn1 χ).trans hp
  rw [norm_sub_rev] at hd
  calc
    _ ≤ ‖primeError N χ - primeCharacterError N χ‖ + ‖primeCharacterError N χ‖ :=
      norm_le_norm_sub_add _ _
    _ ≤ _ := add_le_add hd hu
    _ = (M+1)*N / (Real.log N)^(A+1) := by rw [←add_div]; ring
    _ ≤ Real.log N * N / (Real.log N)^(A+1) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end ReciprocalSums.AnalyticEstimates
