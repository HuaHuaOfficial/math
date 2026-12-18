import AstraIdealCount

/-! Harmonic ideal counts on geometric shells. -/
noncomputable section
namespace G5.AstraFrob
open Ideal NumberField Filter
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

theorem mass_nonneg (X : ℝ) : 0 ≤ mass K X :=
  Finset.sum_nonneg fun I _ ↦ weight_nonneg I

theorem mass_shell {X Y : ℝ} (hx : 0 < X) (hle : X ≤ Y) :
    ((ball K Y).card : ℝ) - (ball K X).card ≤ (mass K Y - mass K X) * Y ∧
    (mass K Y - mass K X) * X ≤ (ball K Y).card := by
  let s := ball K Y \ ball K X
  have heq : mass K Y - mass K X = ∑ I ∈ s, weight I := by
    exact (Finset.sum_sdiff_eq_sub (ball_mono K hle)).symm
  have hcard : (s.card : ℝ) = (ball K Y).card - (ball K X).card := by
    unfold s
    rw [Finset.card_sdiff_of_subset (ball_mono K hle),
      Nat.cast_sub (Finset.card_le_card (ball_mono K hle))]
  rw [heq, ← hcard, Finset.sum_mul, Finset.sum_mul]
  have ho : (s.card : ℝ) = ∑ _ ∈ s, (1 : ℝ) := by simp
  constructor
  · rw [ho]
    refine Finset.sum_le_sum ?_
    intro I hi
    obtain ⟨h0, hy⟩ := (mem_ball K).mp (Finset.mem_sdiff.mp hi).1
    rw [weight, inv_mul_eq_div]
    exact (one_le_div (norm_pos h0)).mpr hy
  · apply le_trans _ (show (s.card : ℝ) ≤ (ball K Y).card from
      Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
    rw [ho]
    refine Finset.sum_le_sum ?_
    intro I hi
    obtain ⟨hy, hx'⟩ := Finset.mem_sdiff.mp hi
    have h0 := ((mem_ball K).mp hy).1
    have hlt : X < (absNorm I : ℝ) := lt_of_not_ge fun h ↦
      hx' ((mem_ball K).mpr ⟨h0,h⟩)
    rw [weight, inv_mul_eq_div]
    exact (div_le_one (norm_pos h0)).mpr hlt.le

theorem linear_bounds :
    ∃ a b L : ℝ, 0 < a ∧ 0 < b ∧ 1 ≤ L ∧
      ∀ X ≥ L, a * X ≤ ((ball K X).card : ℝ) ∧ ((ball K X).card : ℝ) ≤ b * X := by
  let d := dedekindZeta_residue K
  have hd : 0 < d := dedekindZeta_residue_pos K
  have hlow := (ball_limit K).eventually (Ioi_mem_nhds (show d / 2 < d by linarith))
  have hhigh := (ball_limit K).eventually (Iio_mem_nhds (show d < d+1 by linarith))
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hlow.and hhigh)
  refine ⟨d / 2, d+1, max 1 L, by linarith, by linarith, le_max_left _ _, ?_⟩
  intro X hx
  have px : 0 < X := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
  obtain ⟨h1,h2⟩ := hL X ((le_max_right _ _).trans hx)
  exact ⟨((lt_div_iff₀ px).mp h1).le, ((div_lt_iff₀ px).mp h2).le⟩

theorem geometric_bounds : ∀ᶠ R : ℝ in atTop, 1 < R ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ,
      (n : ℝ) * a ≤ mass K (R ^ (n+1)) ∧
      mass K (R ^ (n+1)) ≤ (n : ℝ) * b + mass K R := by
  obtain ⟨a,b,L,ha,hb,hL,h⟩ := linear_bounds K
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop L,
    eventually_ge_atTop (2*b/a)] with R hR hRL hr
  have pr : (0:ℝ) < R := zero_lt_one.trans hR
  have hr' := (div_le_iff₀ ha).mp hr
  refine ⟨hR, a/2, b*R, by positivity, by positivity, ?_⟩
  intro n
  induction n with
  | zero => simpa using mass_nonneg K R
  | succ n ih =>
    let X := R ^ (n+1)
    have hx : L ≤ X := hRL.trans (le_self_pow₀ hR.le (Nat.succ_ne_zero _))
    have px : 0 < X := zero_lt_one.trans_le (hL.trans hx)
    have hy : X ≤ X * R := le_mul_of_one_le_right px.le hR.le
    obtain ⟨hlow,hhigh⟩ := mass_shell K px hy
    obtain ⟨hlx,hux⟩ := h X hx
    obtain ⟨hly,huy⟩ := h (X*R) (hx.trans hy)
    have hd : a / 2 ≤ mass K (X*R) - mass K X := by
      apply le_of_mul_le_mul_right _ (mul_pos px pr)
      linarith [mul_le_mul_of_nonneg_right hr' px.le]
    have hu : mass K (X*R) - mass K X ≤ b*R := by
      apply le_of_mul_le_mul_right _ px
      linarith
    rw [pow_succ R (n+1), Nat.cast_succ]
    change (↑n+1) * (a/2) ≤ mass K (X*R) ∧ mass K (X*R) ≤ (↑n+1) * (b*R) + _
    change (n:ℝ) * (a/2) ≤ mass K X ∧ mass K X ≤ (n:ℝ) * (b*R) + _ at ih
    constructor <;> linarith

end G5.AstraFrob
#print axioms G5.AstraFrob.geometric_bounds

