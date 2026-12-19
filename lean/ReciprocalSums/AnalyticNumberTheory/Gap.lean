import ReciprocalSums.Sieve.RootSieveModel
import ReciprocalSums.GowersNorms.Adjust
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Factorization.Basic

namespace ReciprocalSums.ZeroFreeGap
open Finset G5.RootBonferroni G5.RootSieveModel ReciprocalSums.CramerModel
open ReciprocalSums.Arithmetic.Local (normalizer)
open scoped Classical

theorem count (N : ℕ) (t : Finset ℕ) (hp : ∀ p ∈ t, p.Prime) :
    (∑ n ∈ Ioc 0 N, if ∀ p ∈ t, p ∣ n then (1:ℝ) else 0) ≤
      (N:ℝ) * ∏ p ∈ t, 1 / (p:ℝ) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hc : ((Ioc 0 N).filter fun n => ∀ p ∈ t, p ∣ n).card ≤ N / (∏ p ∈ t, p) := by
    rw [← Nat.card_multiples']
    apply card_le_card
    intro n hn
    obtain ⟨h,hd⟩ := mem_filter.mp hn
    obtain ⟨ha,hb⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hb),ha.ne',
      prod_primes_dvd n (fun p h => (hp p h).prime) hd⟩
  refine (Nat.cast_le.mpr hc).trans (Nat.cast_div_le.trans ?_)
  rw [Nat.cast_prod,prod_div_distrib,prod_const_one,← mul_div_assoc,mul_one]

theorem layer (Q r : ℕ) (hq : 0 < Q) :
    elementary Q.primesLE (fun p => 1/(p:ℝ)) r ≤ (Q:ℝ)^2 / (2:ℝ)^r := by
  have hn (p) (h : p ∈ Q.primesLE) := normalizer_one (Nat.mem_primesLE.mp h).2.two_le
  have hprod : ∏ p ∈ Q.primesLE, normalizer p ≤ (Q:ℝ) := by
    rw [← telescoping Q hq]
    exact prod_le_prod_of_subset_of_one_le₀
      (fun p h => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp h).2.two_le,(Nat.mem_primesLE.mp h).1⟩)
      (fun p h => zero_le_one.trans (hn p h))
      (fun p h _ => normalizer_one (mem_Icc.mp h).1)
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine (elementary_exp_bound _ _ _ (fun _ _ => by positivity)).trans ?_
  rw [two_mul, Real.exp_add, ← sq, Real.exp_sum]
  apply pow_le_pow_left₀ (prod_nonneg fun _ _ => (Real.exp_pos _).le)
  refine le_trans (prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) ?_) hprod
  intro p h
  have hp := (Nat.mem_primesLE.mp h).2
  have h1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [normalizer_eq hp.pos, ← one_div (1-1/(p:ℝ))]
  exact Real.exp_bound_div_one_sub_of_interval (by positivity) ((div_lt_one (by linarith)).mpr h1)

theorem gap (N Q m : ℕ) (hq : 0<Q) :
    (∑ n ∈ Ioc 0 N, |avoidance (hitCount Q.primesLE (fun p => p ∣ n)) -
      subsetTruncation Q.primesLE (fun p => p ∣ n) (2*m)|) ≤
      (N:ℝ)*((Q:ℝ)^2 / (2:ℝ)^(2*m+1)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (layer Q (2*m+1) hq) (by positivity : 0 ≤ (N:ℝ)))
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ t ∈ Q.primesLE.powersetCard (2*m+1),
        if ∀ p ∈ t, p ∣ n then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro n _
      let P := fun p : ℕ => p ∣ n
      have he := subset_moment_eq_choose Q.primesLE P (2*m+1)
      refine le_trans ?_ (le_trans he.ge ?_)
      case refine_2 =>
        apply sum_le_sum
        intro t _
        by_cases ha : ∀ p ∈ t, p ∣ n
        · simp only [P, ite_eq_left ha, le_refl]
        · simp only [P, ite_eq_right ha, le_refl]
      rw [subsetTruncation_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (even_upper _ _)),
        ← upper_sub_lower]
      exact sub_le_sub_left (odd_lower _ _) _
    _ ≤ _ := by
      rw [sum_comm, elementary, mul_sum]
      apply sum_le_sum
      intro t ht
      exact count N t fun p h => (Nat.mem_primesLE.mp ((mem_powersetCard.mp ht).1 h)).2
end ReciprocalSums.ZeroFreeGap


-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
