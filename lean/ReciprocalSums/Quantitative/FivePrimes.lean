import ReciprocalSums.Quantitative.Conditions
import ReciprocalSums.SimultaneousPrimes.CrossWiden
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.ModEq

/-! # Theorem 6.1 as a specialization of the real quadratic prime-value theorem -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open ReciprocalSums.CrossPrime
namespace ReciprocalSums.Quantitative.Six

/-- Adapted from the consecutive-square argument in RootQuadratic. -/
private theorem nonsquare_between {d a : ℤ} (ha : 0 ≤ a)
    (hlo : a^2 < d) (hhi : d < (a+1)^2) : ¬ IsSquare d := by
  rintro ⟨z,hz⟩
  have hab := abs_nonneg z
  have he : d = |z|^2 := by rwa [sq_abs, pow_two]
  have hl : a < |z| := by nlinarith
  have hh : |z| < a+1 := by nlinarith
  omega

theorem disc_nonsquare {K : ℤ} (hk : 32 ≤ K) (h4 : 4 ∣ K) :
    ¬ IsSquare ((K - 9) * (K - 25)) := by
  by_cases h : 52 ≤ K
  · exact nonsquare_between (a := K - 18) (by omega) (by nlinarith) (by nlinarith)
  have : K = 32 ∨ K = 36 ∨ K = 40 ∨ K = 44 ∨ K = 48 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact nonsquare_between (a := 12) (by decide) (by decide) (by decide)
  · exact nonsquare_between (a := 17) (by decide) (by decide) (by decide)
  · exact nonsquare_between (a := 21) (by decide) (by decide) (by decide)
  · exact nonsquare_between (a := 25) (by decide) (by decide) (by decide)
  · exact nonsquare_between (a := 29) (by decide) (by decide) (by decide)

theorem regular {K : ℤ} (hk : 32 ≤ K) (h4 : 4 ∣ K) :
    Nondegenerate (four K 1) := by
  constructor
  · intro i
    fin_cases i <;> norm_num [four]
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [four] at h <;> norm_num [four] <;> omega
  · rw [four_discriminant, mul_one, mul_one]
    exact mul_pos (by omega) (by omega)
  · rw [four_discriminant, mul_one, mul_one]
    rintro ⟨z,h⟩
    exact disc_nonsquare hk h4 ⟨z, by rwa [← pow_two]⟩

private theorem failed {K : ℤ} {p : ℕ} (hp : 7 ≤ p)
    (bad : ¬ ∃ r s : ℤ, ∀ j, ¬ (p:ℤ) ∣ V (four K 1) r s j)
    (x : ℤ) (hx : 2 ≤ x) (hx' : x ≤ 5) :
    (p:ℤ) ∣ K-x ∨ (p:ℤ) ∣ -x^2 + (K-15)*x - K := by
  by_contra! h
  have small : ∀ t : ℤ, 0 < t → t ≤ 5 → ¬ (p:ℤ) ∣ t := by
    intro t ht le hd
    have := Int.le_of_dvd ht hd
    omega
  apply bad
  refine ⟨x,1,?_⟩
  rintro (_ | i)
  · convert h.2 using 2
    simp [V, four]; ring
  fin_cases i
  · simpa [V, four] using small x (by omega) hx'
  · simpa [V, four] using small 1 (by decide) (by decide)
  · convert small (x-1) (by omega) (by omega) using 2
    simp [V, four]; ring
  · convert h.1 using 2
    simp [V, four]; ring

private theorem shifted_failure {K c : ℤ} {p : ℕ} (hp : 7 ≤ p)
    (bad : ¬ ∃ r s : ℤ, ∀ j, ¬ (p:ℤ) ∣ V (four K 1) r s j)
    (hc : (p:ℤ) ∣ K - c) (x : ℤ) (hx : 2 ≤ x) (hx' : x ≤ 5) :
    (p:ℤ) ∣ c-x ∨ (p:ℤ) ∣ -x^2 + (c-15)*x - c := by
  have h := Int.modEq_iff_dvd.mpr hc
  rcases failed hp bad x hx hx' with l|r
  · exact Or.inl ((h.sub_right x).dvd_iff.mpr l)
  · exact Or.inr (((((h.sub_right 15).mul_right x).add_left (-x^2)).sub h).dvd_iff.mpr r)

private theorem small_gcd {p : ℕ} {a b : ℤ} (hp : 7 ≤ p)
    (ha : (p:ℤ) ∣ a) (hb : (p:ℤ) ∣ b) (hg : 0 < Int.gcd a b ∧ Int.gcd a b < 7) : False :=
  (not_lt_of_ge (Nat.le_of_dvd hg.1 (Int.dvd_gcd ha hb))) (lt_of_lt_of_le hg.2 hp)

/-- Four affine slopes suffice even without a primality assumption on the modulus.
At x=2 the possible bad parameters are 2 and 34. In each case two more
slopes force two divisibilities whose gcd is below 7. -/
theorem outside (K : ℤ) (p : ℕ) (hp : 7 ≤ p) :
    ∃ r s : ℤ, ∀ j, ¬ (p:ℤ) ∣ V (four K 1) r s j := by
  by_contra bad
  rcases failed hp bad 2 (by decide) (by decide) with h|h
  · rcases shifted_failure hp bad h 3 (by decide) (by decide) with a|a <;>
      rcases shifted_failure hp bad h 5 (by decide) (by decide) with b|b <;>
      exact small_gcd hp a b (by decide)
  · rw [show -(2:ℤ)^2 + (K-15)*2 - K = K - 34 by ring] at h
    rcases shifted_failure hp bad h 3 (by decide) (by decide) with a|a <;>
      rcases shifted_failure hp bad h 4 (by decide) (by decide) with b|b <;>
      exact small_gcd hp a b (by decide)

end ReciprocalSums.Quantitative.Six

namespace ReciprocalSums.Quantitative

/-- The data of Theorem 6.1 after choosing the prescribed congruence cosets and combining
them by CRT. Only the three listed primes are needed to establish admissibility
outside the support. The original assumptions on the divisors of K(K-1)Δ
are therefore unnecessary for this specialization of General. -/
structure SixData (K : ℤ) (D : Frame 4) : Prop where
  lower : 32 ≤ K
  four_dvd : 4 ∣ K
  forms : D.forms = four K 1
  small : 2 ∈ D.S ∧ 3 ∈ D.S ∧ 5 ∈ D.S
  widths : D.u₀ < D.u₁ ∧ D.v₀ < D.v₁
  closure : ∀ x y : ℝ, (D.u₀:ℝ) ≤ x → x ≤ (D.u₁:ℝ) → (D.v₀:ℝ) ≤ y → y ≤ (D.v₁:ℝ) →
    ∀ j, 0 < V D.forms x y j
  modulus : 0 < D.modulus
  support : ∀ p : ℕ, p ∈ D.S ↔ p.Prime ∧ p ∣ D.modulus
  unit_y : ∀ p ∈ D.S, ¬ (p:ℤ) ∣ D.s₀
  fixed : ∀ r s : ℤ, InClass D r s →
    ∀ p ∈ D.S, ∀ j, ExactAt p (D.powers p j) (V D.forms r s j)

variable {K : ℤ} {D : Frame 4}

theorem SixData.admissible (h : SixData K D) : Admissible D := by
  refine ⟨h.forms.symm ▸ Six.regular h.lower h.four_dvd, ?_, h.closure, h.modulus,
    h.support, fun p hp hxy => h.unit_y p hp hxy.2, h.fixed, ?_⟩
  · have u : (D.u₀ : ℝ) ≤ D.u₁ := by exact_mod_cast h.widths.1.le
    have v : (D.v₀ : ℝ) ≤ D.v₁ := by exact_mod_cast h.widths.2.le
    have pos := h.closure _ _ le_rfl u le_rfl v
    rw [h.forms] at pos
    have hx : (0:ℝ) < D.u₀ := by simpa [V, four] using pos (some 0)
    have hy : (0:ℝ) < D.v₀ := by simpa [V, four] using pos (some 1)
    exact ⟨by exact_mod_cast hx, h.widths.1, by exact_mod_cast hy, h.widths.2⟩
  · intro p hp hS
    rw [h.forms]
    apply Six.outside
    by_contra! ht
    have hlow := hp.two_le
    interval_cases p <;> first
      | exact hS h.small.1
      | exact hS h.small.2.1
      | exact hS h.small.2.2
      | exact absurd hp (by decide)

theorem SixData.y_factor (h : SixData K D) : G D (some 1) = 1 := by
  apply Finset.prod_eq_one
  intro p hp
  have hc : InClass D D.r₀ D.s₀ := by simp [InClass]
  have hdiv := (h.fixed _ _ hc p hp (some 1)).1
  rw [h.forms] at hdiv
  have hys : (p:ℤ)^(D.powers p (some 1)) ∣ D.s₀ := by simpa [V, four] using hdiv
  have he : D.powers p (some 1) = 0 := by
    by_contra hn
    exact h.unit_y p hp (dvd_trans (dvd_pow_self _ hn) hys)
  rw [he, pow_zero]

/-- The five-prime count for every sufficiently large real scale, not merely a
prime selection at some scale. -/
theorem theorem_6_1_of_general (g : General) (h : SixData K D) : Lower D :=
  g D (by decide) (by rw [h.forms]; norm_num [four]) (by rw [h.forms]; exact four_coordinates _ _)
    h.admissible

end ReciprocalSums.Quantitative
