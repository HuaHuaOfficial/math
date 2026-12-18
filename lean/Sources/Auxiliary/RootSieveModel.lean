import RootBonferroni

/-!
# Finite independent sieve model

The model is an explicitly defined weight on all Boolean assignments. Independence
and its intersection moments are proved from the finite distributive law.
-/

set_option autoImplicit false

open scoped BigOperators

namespace G5.RootSieveModel

variable {ι : Type*} [DecidableEq ι]

def elementary (s : Finset ι) (g : ι → ℝ) (r : ℕ) : ℝ :=
  ∑ t ∈ s.powersetCard r, ∏ i ∈ t, g i

lemma elementary_nonneg (s : Finset ι) (g : ι → ℝ) (r : ℕ)
    (hg : ∀ i ∈ s, 0 ≤ g i) : 0 ≤ elementary s g r := by
  apply Finset.sum_nonneg
  intro t ht
  exact Finset.prod_nonneg fun i hi => hg i ((Finset.mem_powersetCard.mp ht).1 hi)

/-- A geometric tail bound suffices for the block sieve; factorial estimates are unnecessary. -/
theorem elementary_exp_bound (s : Finset ι) (g : ι → ℝ) (r : ℕ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (2 : ℝ) ^ r * elementary s g r ≤ Real.exp (2 * ∑ i ∈ s, g i) := by
  have hscale : (2 : ℝ) ^ r * elementary s g r =
      ∑ t ∈ s.powersetCard r, ∏ i ∈ t, (2 * g i) := by
    unfold elementary
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp ht).2]
  rw [hscale]
  calc
    (∑ t ∈ s.powersetCard r, ∏ i ∈ t, (2 * g i)) ≤
        ∑ t ∈ s.powerset, ∏ i ∈ t, (2 * g i) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro t ht
        exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ht).1
      · intro t ht hnot
        exact Finset.prod_nonneg fun i hi => mul_nonneg (by norm_num)
          (hg i (Finset.mem_powerset.mp ht hi))
    _ = ∏ i ∈ s, (1 + 2 * g i) := (Finset.prod_one_add s).symm
    _ ≤ ∏ i ∈ s, Real.exp (2 * g i) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        have := hg i hi
        positivity
      · intro i hi
        simpa [add_comm] using Real.add_one_le_exp (2 * g i)
    _ = Real.exp (2 * ∑ i ∈ s, g i) := by
      rw [← Real.exp_sum, ← Finset.mul_sum]

variable [Fintype ι]

def bernoulliFactor (g : ι → ℝ) (i : ι) (b : Bool) : ℝ :=
  if b then g i else 1 - g i

def probabilityWeight (g : ι → ℝ) (f : ι → Bool) : ℝ :=
  ∏ i, bernoulliFactor g i (f i)

lemma weight_nonneg (g : ι → ℝ) (f : ι → Bool)
    (hg : ∀ i, 0 ≤ g i) (hg1 : ∀ i, g i ≤ 1) : 0 ≤ probabilityWeight g f := by
  apply Finset.prod_nonneg
  intro i hi
  unfold bernoulliFactor
  split_ifs
  · exact hg i
  · exact sub_nonneg.mpr (hg1 i)

theorem weight_total (g : ι → ℝ) : (∑ f : ι → Bool, probabilityWeight g f) = 1 := by
  unfold probabilityWeight
  rw [← Fintype.prod_sum]
  simp [bernoulliFactor, Fintype.sum_bool]

lemma restricted_weight (g : ι → ℝ) (D : Finset ι) (f : ι → Bool) :
    (∏ i, if i ∈ D then (if f i then g i else 0) else bernoulliFactor g i (f i)) =
      probabilityWeight g f * (if (∀ i ∈ D, f i = true) then 1 else 0) := by
  classical
  by_cases h : ∀ i ∈ D, f i = true
  · rw [if_pos h, mul_one]
    unfold probabilityWeight
    apply Finset.prod_congr rfl
    intro i hi
    by_cases hiD : i ∈ D
    · simp [hiD, h i hiD, bernoulliFactor]
    · simp [hiD]
  · rw [if_neg h, mul_zero]
    push Not at h
    obtain ⟨i, hiD, hif⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hiD, hif]

/-- Exact intersection moments, including the empty intersection. -/
theorem model_moment (g : ι → ℝ) (D : Finset ι) :
    (∑ f : ι → Bool, probabilityWeight g f *
      (if (∀ i ∈ D, f i = true) then 1 else 0)) = ∏ i ∈ D, g i := by
  classical
  simp_rw [← restricted_weight]
  rw [← Fintype.prod_sum (fun i (b : Bool) =>
    if i ∈ D then (if b then g i else 0) else bernoulliFactor g i b)]
  have hterm : ∀ i : ι,
      (∑ b : Bool, if i ∈ D then (if b then g i else 0) else bernoulliFactor g i b) =
      (if i ∈ D then g i else 1) := by
    intro i
    by_cases hi : i ∈ D <;> simp [hi, bernoulliFactor, Fintype.sum_bool]
  simp_rw [hterm]
  simp

/-- The mass of avoiding all bad events is exactly the Euler product. -/
theorem model_avoidance (g : ι → ℝ) :
    (∑ f : ι → Bool, probabilityWeight g f *
      G5.RootBonferroni.avoidance
        (G5.RootBonferroni.hitCount Finset.univ (fun i => f i = true))) =
      ∏ i, (1 - g i) := by
  classical
  have hzero (f : ι → Bool) :
      G5.RootBonferroni.hitCount Finset.univ (fun i => f i = true) = 0 ↔
      f = (fun _ => false) := by
    rw [G5.RootBonferroni.hitCount_eq_zero_iff]
    simp only [Finset.mem_univ, forall_const]
    constructor
    · intro h
      funext i
      have := h i
      cases hfi : f i <;> simp_all
    · rintro rfl
      simp
  simp only [G5.RootBonferroni.avoidance, hzero, mul_ite, mul_one, mul_zero]
  simp [probabilityWeight, bernoulliFactor]

end G5.RootSieveModel

#print axioms G5.RootSieveModel.elementary_exp_bound
#print axioms G5.RootSieveModel.model_moment
#print axioms G5.RootSieveModel.model_avoidance
