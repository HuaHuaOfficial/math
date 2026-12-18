import SW
import AstraEmpirical

namespace CP19Periodic
open Finset OAI.LargePrimeGaps

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem shifted_bound (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ n ∈ range M, χ ((n+1 : ℕ) : ZMod q)‖ ≤ (q : ℝ) := by
  let f : ℕ → ℂ := fun n => χ (n : ZMod q)
  have hz : ∑ n ∈ range q, f (n+1) = 0 := by
    have he := sum_range_succ' f q
    rw [sum_range_succ, show ∑ n ∈ range q, f n = 0 from char_sum_range_zero hχ] at he
    have hq : f q = f 0 := by simp [f]
    rw [hq, zero_add] at he
    exact add_right_cancel (he.symm.trans (zero_add _).symm)
  simpa only [mul_one] using periodic_sum_norm_le_mul (NeZero.pos q) (by norm_num : (0:ℝ)≤1)
    (f := fun n => f (n+1)) (by intro n; simp [f]) hz
    (fun n => χ.norm_le_one _) M

theorem dvd_bound (hχ : χ ≠ 1) (N d : ℕ) (hd : 1 ≤ d) :
    ‖∑ n ∈ Ioc 0 N, if d ∣ n then χ (n : ZMod q) else 0‖ ≤ (q : ℝ) := by
  have hd' : 0 < d := hd
  have he : (∑ n ∈ Ioc 0 N, if d ∣ n then χ (n : ZMod q) else 0) =
      χ (d : ZMod q) * ∑ n ∈ range (N / d), χ ((n+1 : ℕ) : ZMod q) := by
    rw [← sum_filter, mul_sum]
    symm
    apply sum_bij (fun n _ => d * (n + 1))
    · intro n hn
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by positivity, ?_⟩, dvd_mul_right _ _⟩
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hd').mp (mem_range.mp hn)
    · intro a _ b _ h
      exact Nat.succ.inj (mul_left_cancel₀ hd'.ne' h)
    · intro n hn
      obtain ⟨hi,m,rfl⟩ := mem_filter.mp hn
      obtain ⟨hp,hu⟩ := mem_Ioc.mp hi
      cases m with
      | zero => simp at hp
      | succ k =>
        refine ⟨k, mem_range.mpr ?_, rfl⟩
        exact (Nat.le_div_iff_mul_le hd').mpr ((mul_comm _ _).le.trans hu)
    · intro n _
      rw [Nat.cast_mul, map_mul]
  rw [he, norm_mul]
  exact (mul_le_mul (χ.norm_le_one _) (shifted_bound hχ _) (norm_nonneg _) zero_le_one).trans
    (one_mul _).le

theorem layer_bound (hχ : χ ≠ 1) (N k : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p) :
    ‖∑ s ∈ P.powersetCard k, ∑ n ∈ Ioc 0 N,
      if (∏ p ∈ s, p) ∣ n then χ (n : ZMod q) else 0‖ ≤ (P.card.choose k : ℝ) * q := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s ∈ P.powersetCard k, (q : ℝ) := by
      refine sum_le_sum fun s hs => dvd_bound hχ N _ ?_
      exact Finset.prod_pos fun p hp => hP p ((mem_powersetCard.mp hs).1 hp)
    _ = _ := by simp [card_powersetCard, nsmul_eq_mul]

theorem signed_bound (hχ : χ ≠ 1) (N : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 0 < p) (I : Finset ℕ) (a : ℕ) :
    ‖∑ k ∈ I, (-1 : ℂ)^(k+a) * ∑ s ∈ P.powersetCard k, ∑ n ∈ Ioc 0 N,
      if (∏ p ∈ s, p) ∣ n then χ (n : ZMod q) else 0‖ ≤
        ∑ k ∈ I, (P.card.choose k : ℝ) * q := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
    (show ‖(-1 : ℂ)^(k+a)‖ * ‖∑ s ∈ P.powersetCard k, ∑ n ∈ Ioc 0 N,
      if (∏ p ∈ s, p) ∣ n then χ (n : ZMod q) else 0‖ ≤ (P.card.choose k : ℝ) * q by
      simpa using layer_bound hχ N k P hP)

omit [NeZero q] in
theorem expansion (χ : DirichletCharacter ℂ q) (N L : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) :
    (∑ n ∈ Ioc 0 N, χ (n : ZMod q) *
      ((G5.RootBonferroni.subsetTruncation P (fun p => p ∣ n) L : ℝ) : ℂ)) =
    ∑ k ∈ range (L+1), (-1 : ℂ)^k * ∑ s ∈ P.powersetCard k, ∑ n ∈ Ioc 0 N,
      if (∏ p ∈ s, p) ∣ n then χ (n : ZMod q) else 0 := by
  classical
  simp only [G5.RootBonferroni.subsetTruncation, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  refine sum_congr rfl fun n _ => ?_
  have hi : (∀ p ∈ s, p ∣ n) ↔ (∏ p ∈ s, p) ∣ n := by
    refine ⟨Finset.prod_primes_dvd n (fun p hp =>
      Nat.prime_iff.mp (hP p ((mem_powersetCard.mp hs).1 hp))), ?_⟩
    intro h p hp
    exact dvd_trans (Finset.dvd_prod_of_mem (fun i => i) hp) h
  by_cases h : (∏ p ∈ s, p) ∣ n
  · rw [ite_eq_left (hi.mpr h), ite_eq_left h, Complex.ofReal_one, mul_one, mul_comm]
  · simp [mt hi.mp h, h]

theorem trunc_bound (hχ : χ ≠ 1) (N Q m : ℕ) :
    ‖∑ n ∈ Ioc 0 N, χ (n : ZMod q) *
      ((G5.RootBonferroni.subsetTruncation Q.primesLE (fun p => p ∣ n) (2*m) : ℝ) : ℂ)‖ ≤
        AstraCramer.truncCost Q (2*m+1) * (q : ℝ) := by
  have hc : Q.primesLE.card ≤ Q := by
    have hs : Q.primesLE ⊆ Ioc 0 Q := fun p hp =>
      mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩
    simpa using card_le_card hs
  rw [expansion χ N (2*m) Q.primesLE (fun _ hp => (Nat.mem_primesLE.mp hp).2)]
  refine (signed_bound hχ N Q.primesLE (fun _ hp => (Nat.mem_primesLE.mp hp).2.pos)
    (range (2*m+1)) 0).trans ?_
  let L := 2*m+1
  let B := ((Q:ℝ)+1)^L * q
  refine le_trans ?_ (show ∑ _k ∈ range L, B ≤ AstraCramer.truncCost Q L * q from ?_)
  · refine sum_le_sum fun k hk => ?_
    have h : Q.primesLE.card.choose k ≤ (Q+1)^L :=
      (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (hc.trans (Nat.le_succ _)) k).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (mem_range.mp hk).le))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg q)
  · rw [sum_const,nsmul_eq_mul,card_range,AstraCramer.truncCost,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith : (L : ℝ) ≤ L + 1)
      (show 0 ≤ B by unfold B; positivity)
end CP19Periodic
#print axioms CP19Periodic.shifted_bound
#print axioms CP19Periodic.dvd_bound
#print axioms CP19Periodic.layer_bound
#print axioms CP19Periodic.signed_bound

#print axioms CP19Periodic.expansion
#print axioms CP19Periodic.trunc_bound



-- Local integration of results from goldbach-proofs. See THIRD_PARTY.md and third_party/goldbach/LICENSE.
