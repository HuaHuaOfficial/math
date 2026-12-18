import AstraIntegerTypeII
import AstraEventualGap

/-! A shell estimate uniform in both supports, all bounded weights, the
nonzero twisting ideal and the choice of forms of bounded height. -/
open Finset Filter
open scoped Classical NumberField
noncomputable section
namespace AstraMean.Lattice
open GP

theorem saving_nonneg (b k L : ℕ) : 0 ≤ savingConstant b k L := by
  unfold savingConstant projectionConstant
  positivity

theorem loss_nonneg (b k L d : ℕ) : 0 ≤ lossConstant b k L d := by
  have hp : 0 ≤ (2:ℝ)^(2*b+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  refine add_nonneg (mul_nonneg (saving_nonneg ..)
    (mul_nonneg (finalScale_nonneg ..) (slopeConstant_nonneg ..))) ?_
  unfold errorConstant rowConstant
  positivity

theorem round_parameter {X : ℕ} (hX : 1 ≤ Real.log X) (m r : ℕ)
    {C L M : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    C * (parameter m X:ℝ)^r * M + L / parameter m X ≤
      (C*2^r) * (Real.log X)^(m*r) * M + L / (Real.log X)^m := by
  have h0 := zero_lt_one.trans_le hX
  apply add_le_add
  · rw [pow_mul,mul_assoc C ((2:ℝ)^r),← mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (parameter_upper hX m) _) hC) hM
  · exact div_le_div_of_nonneg_left hL (by positivity) (parameter_lower m X)

variable {K : Type} [Field K] [NumberField K] (e : ZBasis (𝓞 K))

theorem uniform_typeII (hK : Module.finrank ℚ K = 2) (D : ℕ) {m q k : ℕ}
    (hm : 2 ≤ m) (hq : 0 < q) (hk : 4*q ≤ 2^k) :
    ∀ᶠ X : ℕ in atTop, ∀ (j : ℕ), (Real.log X)^m ≤ j → (j^2)^q*X ≤ X^q →
    ∀ (U V : Finset (Ideal (𝓞 K))) (_hu : ∀ a ∈ U, Shell j a)
    (α β : Ideal (𝓞 K) → ℂ) (_hα : ∀ a ∈ U, ‖α a‖ ≤ 1) (_hβ : ∀ b ∈ V, ‖β b‖ ≤ 1)
    (S : Finset (𝓞 K)) (_hS : ∀ x ∈ S, height (coord e x) ≤ X)
    (p : Plane) (B : List Plane) (_hp : p ≠ 0)
    (_hb : ∀ r ∈ B, det p r ≠ 0) (_hD : ∀ r ∈ p::B, height r ≤ D)
    (w : Plane → ℤ → ℂ) (_hw : ∀ r ∈ B, OneBound (w r))
    (f : ℤ → ℂ) (_hf : OneBound f) (_hs : ∀ x, formWeight e p B w f x ≠ 0 → x ∈ S)
    {c : Ideal (𝓞 K)} (_hc : c ≠ 0),
    (‖∑ a ∈ U, α a * ∑ b ∈ V, β b * targetWeight S (formWeight e p B w f) c (a*b)‖ /
      (volumeConstant e D * (X:ℝ)^2)) ^ (2^typeIIdepth B.length k) ≤
      (savingConstant B.length k (directionSlack e D) * 2^savingPower B.length k) *
        (Real.log X)^(m*savingPower B.length k) *
        profileMoment D X (1+finalSize k (2*B.length+1)) f +
      lossConstant B.length k (directionSlack e D) 1 / (Real.log X)^m := by
  filter_upwards [eventual_gap e D hm hq hk,log_eventually 1] with X h hX
  intro j hj hg U V hu α β hα hβ S hS p B hp hb hD w hw f hf hs c hc
  obtain ⟨hj',hx,hr⟩ := h j hj hg
  exact (integer_typeII e hK U V hu α β hα hβ S hS p B hp hb hD w hw f hf hs hc hj' hx hr).trans
    (round_parameter hX m _ (saving_nonneg ..) (loss_nonneg ..)
      (div_nonneg (integerMoment_nonneg ..) (by positivity)))

end AstraMean.Lattice
#check AstraMean.Lattice.uniform_typeII
#print axioms AstraMean.Lattice.round_parameter
#print axioms AstraMean.Lattice.uniform_typeII
