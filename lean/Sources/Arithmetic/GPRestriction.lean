import AstraPairMixed

/-! Normalization by an ambient cardinal scale, allowing arbitrary sparse
support, including an empty set of retained pairs. -/
open Finset
open scoped Classical NumberField BigOperators
noncomputable section
namespace AstraMean.GP
variable {ι : Type*}

def proportion (T : Finset ι) (R : ℝ) := (T.card:ℝ)/R^2

theorem proportion_nonneg (T : Finset ι) (R : ℝ) : 0 ≤ proportion T R := by
  unfold proportion
  positivity

theorem proportion_le {T : Finset (ι × ι)} {U : Finset ι} (ht : T ⊆ U ×ˢ U)
    {R : ℝ} (hR : 0 < R) (hu : (U.card:ℝ) ≤ R) : proportion T R ≤ 1 := by
  unfold proportion
  rw [div_le_iff₀ (by positivity),one_mul]
  refine (Nat.cast_le (α := ℝ) |>.mpr (card_le_card ht)).trans ?_
  rw [card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) hu 2

theorem weighted_sum (T : Finset ι) (R : ℝ) (F : ι → ℝ) :
    proportion T R * (𝔼 i ∈ T, F i) = (∑ i ∈ T, F i)/R^2 := by
  by_cases ht : T.Nonempty
  · have h0 : (T.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ht).ne'
    rw [proportion,expect_eq_sum_div_card,div_mul_div_comm,mul_comm _ (T.card:ℝ),
      mul_div_mul_left _ _ h0]
  · simp [not_nonempty_iff_eq_empty.mp ht,proportion]

theorem restrict_proportion [DecidableEq ι] {T E : Finset ι} (ht : T ⊆ E)
    (R : ℝ) (F : ι → ℝ) (h : ∀ i ∈ E, F i ≤ 1) :
    proportion E R * (𝔼 i ∈ E, F i) ≤
      proportion T R * (𝔼 i ∈ T, F i) + proportion (E \ T) R := by
  rw [weighted_sum,weighted_sum,proportion,← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [← sum_sdiff ht,add_comm]
  apply add_le_add_right
  simpa using (sum_le_sum (s := E \ T) (fun i hi => h i (mem_sdiff.mp hi).1))

theorem trivial_proportion (E : Finset ι)
    (R : ℝ) (F : ι → ℝ) (h : ∀ i ∈ E, F i ≤ 1) :
    proportion E R * (𝔼 i ∈ E, F i) ≤ proportion E R := by
  simpa [proportion] using (restrict_proportion (empty_subset E) R F h)

theorem weighted_pow {x y σ δ : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1) (hy : 0 ≤ y)
    (hs : 0 ≤ σ) (hu : σ ≤ 1) (hd : 0 ≤ δ) (h : x ≤ σ*y + δ) (d : ℕ) :
    x^(2^d) ≤ σ*(y^(2^d)) + 2^d*δ := by
  refine (pow_two_le_error hx h1 hd h d).trans ?_
  rw [mul_pow]
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (pow_le_of_le_one hs hu (by positivity)) (pow_nonneg hy _)) _

theorem det_factor_nonneg (A L d : ℕ) : 0 ≤ detFactor A L d :=
  (tau_nonneg _).trans (le_max_left _ _)

theorem rows_nonneg (J A L s : ℕ) : 0 ≤ badRows J A L s := by
  unfold badRows
  positivity

theorem shift_nonneg (n m H J s : ℕ) : 0 ≤ totalError n m H J s := by
  have h : 0 ≤ (2:ℝ)^s-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold totalError
  positivity

end AstraMean.GP
#check AstraMean.GP.restrict_proportion
#print axioms AstraMean.GP.weighted_sum
#print axioms AstraMean.GP.restrict_proportion
#print axioms AstraMean.GP.weighted_pow
