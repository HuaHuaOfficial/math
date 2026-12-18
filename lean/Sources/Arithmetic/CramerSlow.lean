import AstraCramerProduct
import AstraCramerSaving

/-! The normalization of C_(log X)^B is at most log² X eventually, for
every fixed B. The exponent two does not depend on the cutoff exponent.
This keeps the comparison parameters non-circular. -/
open Filter G5.RootPrimeBlock
noncomputable section
namespace AstraCramer

theorem high_reciprocal {u z B : ℕ} {L : ℝ} (hu : 1 < u)
    (hB : 8*((B:ℝ)+1) ≤ Real.log u) (hL : 2 ≤ L) (hz : (z:ℝ) ≤ L^B) :
    2*recip u (z+1) ≤ Real.log L := by
  have hl : 1 ≤ L := by linarith
  have hl0 := Real.log_nonneg hl
  by_cases hc : z+1 ≤ u
  · rw [recip_zero hc,mul_zero]
    exact hl0
  have h1 : (2:ℝ) ≤ u := by exact_mod_cast hu
  have h2 := Real.log_le_log (by norm_num) h1
  have h3 : ((z+1:ℕ):ℝ) ≤ L^(B+1) := by
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    nlinarith only [hz,one_le_pow₀ hl (n:=B),
      mul_le_mul_of_nonneg_left hL (pow_nonneg (zero_le_one.trans hl) B)]
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow,Nat.cast_add B 1,Nat.cast_one] at h4
  have h5 := Real.log_pos (show 1 < (u:ℝ) by linarith)
  refine (mul_le_mul_of_nonneg_left (reciprocal u (z+1) hu (by omega)) (by norm_num :
    (0:ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ h5]
  nlinarith only [h2,h4,mul_le_mul_of_nonneg_right hB hl0]

theorem model_normalization (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, (z:ℝ) ≤ (Real.log X)^B →
      primeProduct z ≤ (Real.log X)^2 := by
  obtain ⟨u,hu,hB⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (log_tends.eventually (eventually_ge_atTop (8*((B:ℝ)+1))))).exists
  filter_upwards [log_tends.eventually (eventually_ge_atTop (u:ℝ)),
    log_tends.eventually (eventually_ge_atTop 2)] with X h hl
  intro z hz
  have he := Real.exp_le_exp.mpr (high_reciprocal (by omega : 1 < u) hB hl hz)
  rw [Real.exp_log (by linarith)] at he
  refine (primeProduct_le z (by omega : 1 < u)).trans ?_
  rw [sq]
  exact mul_le_mul h he (Real.exp_pos _).le (by linarith)

theorem model_bound (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ z : ℕ, z ≤ lower B X → ∀ n : ℤ,
      |model z n| ≤ (Real.log X)^2 := by
  filter_upwards [model_normalization B,log_tends.eventually (eventually_ge_atTop 1)]
    with X hu hl
  intro z hz n
  have h : (z:ℝ) ≤ (Real.log X)^B :=
    (Nat.cast_le.mpr hz).trans (Nat.floor_le (pow_nonneg (zero_le_one.trans hl) _))
  exact (cramer_abs_le z.primesLE (fun _ hp => (Nat.mem_primesLE.mp hp).2) n).trans (hu z h)

end AstraCramer
#check AstraCramer.model_bound
#print axioms AstraCramer.high_reciprocal
#print axioms AstraCramer.model_normalization
#print axioms AstraCramer.model_bound
