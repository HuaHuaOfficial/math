import RootSieveExpectation
import RootBlockBounds

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootEulerLower
open G5.RootSieveModel G5.RootSieveExpectation G5.RootBlockBounds

lemma exp_neg_div_le_one_sub (g c : ℝ) (hc : 0 < c) (hg : 0 ≤ g)
    (hgc : g ≤ 1 - c) : Real.exp (-g / c) ≤ 1 - g := by
  have hpos : 0 < 1 - g := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hid : (1 - g)⁻¹ - 1 = g / (1 - g) := by
    field_simp
    ring
  rw [hid] at hlog
  have hdiv : g / (1 - g) ≤ g / c := by
    apply div_le_div_of_nonneg_left hg hc
    linarith
  apply (Real.le_log_iff_exp_le hpos).mp
  have h := hlog.trans hdiv
  simpa only [neg_div, neg_neg] using neg_le_neg h

variable {ι : Type*} [DecidableEq ι]

theorem euler_product_lower (s : Finset ι) (g : ι → ℝ) (c C : ℝ)
    (hc : 0 < c) (hg : ∀ i ∈ s, 0 ≤ g i)
    (hgc : ∀ i ∈ s, g i ≤ 1 - c) (hsum : ∑ i ∈ s, g i ≤ C) :
    Real.exp (-C / c) ≤ ∏ i ∈ s, (1 - g i) := by
  calc
    Real.exp (-C / c) ≤ Real.exp (∑ i ∈ s, -g i / c) := by
      apply Real.exp_le_exp.mpr
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
      exact div_le_div_of_nonneg_right (neg_le_neg hsum) hc.le
    _ = ∏ i ∈ s, Real.exp (-g i / c) := Real.exp_sum s _
    _ ≤ ∏ i ∈ s, (1 - g i) := by
      apply Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
      intro i hi
      exact exp_neg_div_le_one_sub (g i) c hc (hg i hi) (hgc i hi)

variable [Fintype ι]

theorem block_relative_error (g : ι → ℝ) (c C : ℝ) (m : ℕ)
    (hc : 0 < c) (hg : ∀ i, 0 ≤ g i) (hgc : ∀ i, g i ≤ 1 - c)
    (hsum : ∑ i, g i ≤ C) :
    modelTruncation g (2 * m) - modelTruncation g (2 * m + 1) ≤
      (Real.exp (2 * C + C / c) / (2 : ℝ) ^ (2 * m + 1)) *
        (∏ i, (1 - g i)) := by
  have hd : 0 < (2 : ℝ) ^ (2 * m + 1) := by positivity
  have hv := euler_product_lower Finset.univ g c C hc (fun i _ => hg i)
    (fun i _ => hgc i) hsum
  have he := model_gap_exp_bound g m hg
  have hsum' : Real.exp (2 * ∑ i, g i) ≤ Real.exp (2 * C) :=
    Real.exp_le_exp.mpr (by linarith)
  have hbound : modelTruncation g (2 * m) - modelTruncation g (2 * m + 1) ≤
      Real.exp (2 * C) / (2 : ℝ) ^ (2 * m + 1) := by
    apply (le_div_iff₀ hd).mpr
    simpa [mul_comm] using he.trans hsum'
  have hcoef : 0 ≤ Real.exp (2 * C + C / c) / (2 : ℝ) ^ (2 * m + 1) := by positivity
  have hid : Real.exp (2 * C) / (2 : ℝ) ^ (2 * m + 1) =
      (Real.exp (2 * C + C / c) / (2 : ℝ) ^ (2 * m + 1)) * Real.exp (-C / c) := by
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    congr 2
    ring
  exact hbound.trans (hid.le.trans (mul_le_mul_of_nonneg_left hv hcoef))

end G5.RootEulerLower

#print axioms G5.RootEulerLower.euler_product_lower
#print axioms G5.RootEulerLower.block_relative_error
