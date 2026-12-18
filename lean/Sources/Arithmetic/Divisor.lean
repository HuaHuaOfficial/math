import Mathlib

/-!
Divisor moments from submultiplicativity and a product-fibre count.
An extra power of the logarithm is harmless throughout the application.
-/
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
namespace AstraMean

def tau (n : ℕ) := (n.divisors.card:ℝ)

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

theorem tau_ge_one {n : ℕ} (hn : n ≠ 0) : 1 ≤ tau n := by
  have h : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hn⟩
  unfold tau
  exact_mod_cast (card_pos.mpr ⟨n,h⟩ : 0 < n.divisors.card)

theorem tau_dvd {m n : ℕ} (hm : m ∣ n) (hn : n ≠ 0) : tau m ≤ tau n := by
  unfold tau
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hm,hn⟩

theorem tau_mul (m n : ℕ) : tau (m*n) ≤ tau m * tau n := by
  unfold tau
  rw [Nat.divisors_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr card_mul_le

def boxPairs (X : ℕ) := Icc 1 X ×ˢ Icc 1 X
def prodValue (p : ℕ × ℕ) := p.1 * p.2

theorem divisor_fibre {n X : ℕ} (hn : n ∈ Icc 1 X) :
    n.divisors.card ≤ ((boxPairs X).filter fun p => prodValue p = n).card := by
  obtain ⟨hn1,hnX⟩ := mem_Icc.mp hn
  refine card_le_card_of_injOn (fun d => (d,n/d)) ?_ (fun _ _ _ _ h => congrArg Prod.fst h)
  intro d hd
  obtain ⟨h,hn0⟩ := Nat.mem_divisors.mp hd
  have h1 := Nat.pos_of_dvd_of_pos h hn1
  have h2 := Nat.le_of_dvd hn1 h
  have ht : 1 ≤ n/d := (Nat.le_div_iff_mul_le h1).mpr (by simpa using h2)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hnX⟩,
    mem_Icc.mpr ⟨ht,(Nat.div_le_self _ _).trans hnX⟩⟩,?_⟩
  exact Nat.mul_div_cancel' h

def reciprocalMoment (k X : ℕ) := ∑ n ∈ Icc 1 X, tau n ^ k / n

theorem reciprocal_succ (k X : ℕ) : reciprocalMoment (k+1) X ≤ reciprocalMoment k X ^ 2 := by
  let F := fun n : ℕ => tau n ^ k / n
  let G := fun p : ℕ × ℕ => F p.1 * F p.2
  have hF (n : ℕ) : 0 ≤ F n := div_nonneg (pow_nonneg (tau_nonneg _) _) (by positivity)
  have hG (p : ℕ × ℕ) : 0 ≤ G p := mul_nonneg (hF _) (hF _)
  have hf (n : ℕ) (hn : n ∈ Icc 1 X) : tau n ^ (k+1) / n ≤
      ∑ p ∈ (boxPairs X).filter (fun p => prodValue p = n), G p := by
    let S := (boxPairs X).filter fun p => prodValue p = n
    calc
      _ = tau n * F n := by rw [pow_succ']; unfold F; ring
      _ ≤ (S.card:ℝ) * F n :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (divisor_fibre hn)) (hF n)
      _ = ∑ _ ∈ S, F n := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨_,h⟩ := mem_filter.mp hp
        change p.1 * p.2 = n at h
        rw [← h]
        unfold G F
        rw [Nat.cast_mul,div_mul_div_comm,← mul_pow]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (tau_nonneg _) (tau_mul _ _) _) (by positivity)
  refine (sum_le_sum hf).trans ?_
  rw [sum_fiberwise_eq_sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hG p)).trans ?_
  unfold boxPairs G
  rw [sum_product]
  simp_rw [← mul_sum]
  rw [← sum_mul,sq]
  exact le_rfl

theorem reciprocal_le (k X : ℕ) :
    reciprocalMoment k X ≤ (1 + Real.log X) ^ (2^k) := by
  induction k with
  | zero =>
    simpa [reciprocalMoment,harmonic_eq_sum_Icc] using harmonic_le_one_add_log X
  | succ k ih =>
    have hp : 0 ≤ reciprocalMoment k X :=
      sum_nonneg fun n _ => div_nonneg (pow_nonneg (tau_nonneg n) _) (by positivity)
    rw [pow_succ (2:ℕ),pow_mul]
    exact (reciprocal_succ k X).trans (pow_le_pow_left₀ hp ih 2)

theorem tau_moment (k X : ℕ) :
    ∑ n ∈ Icc 1 X, tau n ^ k ≤ (X:ℝ) * (1+Real.log X)^(2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reciprocal_le k X) (by positivity))
  unfold reciprocalMoment
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn0,hnX⟩ := mem_Icc.mp hn
  have h : (0:ℝ) < n := by exact_mod_cast hn0
  rw [← mul_div_assoc,le_div_iff₀ h,mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnX) (pow_nonneg (tau_nonneg _) _)

theorem tau_fourth (X : ℕ) :
    ∑ n ∈ Icc 1 X, tau n ^ 4 ≤ (X:ℝ) * (1+Real.log X)^16 := tau_moment 4 X

end AstraMean
#check AstraMean.tau_moment
#print axioms AstraMean.tau_mul
#print axioms AstraMean.reciprocal_succ
#print axioms AstraMean.tau_fourth
