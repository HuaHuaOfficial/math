import RootSieveAssembly

/-! Quantitative combination of all block errors; constants are explicit. -/

set_option autoImplicit false
open scoped BigOperators

namespace G5.RootBlockBounds

open G5.RootSieveAssembly

variable {ι : Type*} [DecidableEq ι]

lemma prod_factor (s : Finset ι) (U : ι → ℝ) (i : ι) (hi : i ∈ s) :
    U i * (∏ j ∈ s.erase i, U j) = ∏ j ∈ s, U j := by
  rw [← Finset.prod_insert (by simp : i ∉ s.erase i), Finset.insert_erase hi]

theorem relative_block_lower (s : Finset ι) (U V L δ : ι → ℝ)
    (hV : ∀ i ∈ s, 0 ≤ V i) (hVU : ∀ i ∈ s, V i ≤ U i)
    (hδ : ∀ i ∈ s, 0 ≤ δ i) (hgap : ∀ i ∈ s, U i - L i ≤ δ i * V i)
    (hsum : ∑ i ∈ s, δ i ≤ 1) :
    (1 - ∑ i ∈ s, δ i) * (∏ i ∈ s, V i) ≤
      (∏ i ∈ s, U i) - blockError s U L := by
  have hU : ∀ i ∈ s, 0 ≤ U i := fun i hi => (hV i hi).trans (hVU i hi)
  have herr : blockError s U L ≤ (∑ i ∈ s, δ i) * (∏ i ∈ s, U i) := by
    unfold blockError
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hp : 0 ≤ ∏ j ∈ s.erase i, U j :=
      Finset.prod_nonneg fun j hj => hU j (Finset.mem_of_mem_erase hj)
    calc
      (U i - L i) * (∏ j ∈ s.erase i, U j) ≤
          (δ i * V i) * (∏ j ∈ s.erase i, U j) :=
        mul_le_mul_of_nonneg_right (hgap i hi) hp
      _ ≤ (δ i * U i) * (∏ j ∈ s.erase i, U j) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hVU i hi) (hδ i hi)) hp
      _ = δ i * (∏ j ∈ s, U j) := by rw [mul_assoc, prod_factor s U i hi]
  have hp := Finset.prod_le_prod₀ hV hVU
  have hpos : 0 ≤ 1 - ∑ i ∈ s, δ i := sub_nonneg.mpr hsum
  have hm := mul_le_mul_of_nonneg_left hp hpos
  nlinarith

theorem relative_block_upper (s : Finset ι) (U V δ : ι → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i) (hV : ∀ i ∈ s, 0 ≤ V i)
    (hδ : ∀ i ∈ s, 0 ≤ δ i) (herror : ∀ i ∈ s, U i - V i ≤ δ i * V i) :
    (∏ i ∈ s, U i) ≤ Real.exp (∑ i ∈ s, δ i) * (∏ i ∈ s, V i) := by
  calc
    (∏ i ∈ s, U i) ≤ ∏ i ∈ s, ((1 + δ i) * V i) := by
      apply Finset.prod_le_prod₀ hU
      intro i hi
      have h := herror i hi
      nlinarith
    _ = (∏ i ∈ s, (1 + δ i)) * (∏ i ∈ s, V i) := Finset.prod_mul_distrib
    _ ≤ Real.exp (∑ i ∈ s, δ i) * (∏ i ∈ s, V i) := by
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg hV)
      calc
        (∏ i ∈ s, (1 + δ i)) ≤ ∏ i ∈ s, Real.exp (δ i) := by
          apply Finset.prod_le_prod₀
          · intro i hi
            have := hδ i hi
            positivity
          · intro i hi
            simpa [add_comm] using Real.add_one_le_exp (δ i)
        _ = Real.exp (∑ i ∈ s, δ i) := (Real.exp_sum s δ).symm

/-- A quarter of total relative error leaves a uniform positive lower proportion. -/
theorem block_model_bounds (s : Finset ι) (U V L δ : ι → ℝ)
    (hV : ∀ i ∈ s, 0 ≤ V i) (hVU : ∀ i ∈ s, V i ≤ U i)
    (hLV : ∀ i ∈ s, L i ≤ V i)
    (hδ : ∀ i ∈ s, 0 ≤ δ i) (hgap : ∀ i ∈ s, U i - L i ≤ δ i * V i)
    (hsum : ∑ i ∈ s, δ i ≤ 1 / 4) :
    (1 / 2 : ℝ) * (∏ i ∈ s, V i) ≤ (∏ i ∈ s, U i) - blockError s U L ∧
    (∏ i ∈ s, U i) ≤ 2 * (∏ i ∈ s, V i) := by
  have hpV := Finset.prod_nonneg hV
  constructor
  · have h := relative_block_lower s U V L δ hV hVU hδ hgap (by linarith)
    have hc : (1 / 2 : ℝ) ≤ 1 - ∑ i ∈ s, δ i := by linarith
    exact (mul_le_mul_of_nonneg_right hc hpV).trans h
  · have h := relative_block_upper s U V δ
      (fun i hi => (hV i hi).trans (hVU i hi)) hV hδ (fun i hi => by
        have h1 := hLV i hi
        have h2 := hgap i hi
        linarith)
    have hquarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have hq := Real.exp_le_two_add_div_two_sub
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 2)
      norm_num at hq
      linarith
    have hE : Real.exp (∑ i ∈ s, δ i) ≤ 2 :=
      (Real.exp_le_exp.mpr hsum).trans hquarter
    exact h.trans (mul_le_mul_of_nonneg_right hE hpV)

end G5.RootBlockBounds

#print axioms G5.RootBlockBounds.relative_block_lower
#print axioms G5.RootBlockBounds.block_model_bounds
