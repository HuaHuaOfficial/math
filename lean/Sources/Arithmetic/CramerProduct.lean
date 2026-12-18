import RootPrimeBlock
import AstraCubeAdjust

/-! A subpower bound for the normalization of the small model. It uses
the elementary Chebyshev interval bound only on primes above a fixed u. -/
open Finset G5.RootPrimeBlock
open AstraLocal (normalizer)
open scoped Classical
noncomputable section
namespace AstraCramer

def primeProduct (z : ℕ) := ∏ p ∈ z.primesLE, normalizer p

theorem norm_factor_exp {p : ℕ} (hp : p.Prime) : normalizer p ≤ Real.exp (2*(1/(p:ℝ))) := by
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  refine le_trans ?_ (Real.add_one_le_exp _)
  unfold normalizer
  field_simp
  linarith

theorem high_product (u z : ℕ) :
    ∏ p ∈ window u z, normalizer p ≤ Real.exp (2*recip u z) := by
  unfold recip
  rw [mul_sum,Real.exp_sum]
  have h (p) (hp : p ∈ window u z) := (mem_window.mp hp).1
  exact prod_le_prod₀
    (fun p hp => zero_le_one.trans (normalizer_one (h p hp).two_le))
    (fun p hp => norm_factor_exp (h p hp))

theorem primeProduct_le (z : ℕ) {u : ℕ} (hu : 1 < u) :
    primeProduct z ≤ (u:ℝ)*Real.exp (2*recip u (z+1)) := by
  unfold primeProduct
  rw [← prod_filter_mul_prod_filter_not z.primesLE (fun p => p < u)]
  have hw : z.primesLE.filter (fun p => ¬ p < u) = window u (z+1) := by
    ext p
    simp only [mem_filter,Nat.mem_primesLE,mem_window,not_lt,Nat.lt_succ_iff]
    tauto
  rw [hw]
  have hn : 0 ≤ ∏ p ∈ window u (z+1), normalizer p := prod_nonneg fun p h =>
    zero_le_one.trans (normalizer_one (mem_window.mp h).1.two_le)
  refine mul_le_mul ?_ (high_product u (z+1)) hn (Nat.cast_nonneg _)
  rw [← telescoping u hu.le]
  exact prod_le_prod_of_subset_of_one_le₀
    (fun p h => mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2.two_le,
      (mem_filter.mp h).2.le⟩)
    (fun p h => zero_le_one.trans
      (normalizer_one (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.two_le))
    (fun p h _ => normalizer_one (mem_Icc.mp h).1)

theorem cramer_abs_le (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n : ℤ) :
    |cramer P n| ≤ ∏ p ∈ P, normalizer p := by
  rw [cramer,abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro p h
  have hn := zero_le_one.trans (normalizer_one (hp p h).two_le)
  unfold oneFactor
  split
  · rw [abs_zero]; exact hn
  · exact (abs_of_nonneg hn).le

end AstraCramer
#check AstraCramer.primeProduct_le
#print axioms AstraCramer.primeProduct_le
#print axioms AstraCramer.cramer_abs_le
