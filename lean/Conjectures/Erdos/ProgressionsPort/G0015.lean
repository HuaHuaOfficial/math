import Conjectures.Erdos.ProgressionsPort.G0012
import Conjectures.Erdos.ProgressionsPort.G0013

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CyclicCutNeighborhood
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_smoothing_scale {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℕ, 0 < K ∧ K ≤ N ∧ ((K - 1 : ℕ) : ℝ) ≤ δ * N ∧
      (N : ℝ) / K ≤ 2 / δ := by
  let K := max 1 ⌊δ * N⌋₊
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hfloor : (⌊δ * N⌋₊ : ℝ) ≤ δ * N := Nat.floor_le (by positivity)
  have hfloorN : ⌊δ * N⌋₊ ≤ N := by
    exact_mod_cast hfloor.trans (by nlinarith : δ * N ≤ (N : ℝ))
  have hk : 1 ≤ K := le_max_left _ _
  have hkfloor : ⌊δ * N⌋₊ ≤ K := le_max_right _ _
  have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < K := by linarith
  have hfK : (⌊δ * N⌋₊ : ℝ) ≤ K := by exact_mod_cast hkfloor
  have hlt : δ * N < (⌊δ * N⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨K, by omega, max_le (by omega) hfloorN, ?_, ?_⟩
  · have hh : K - 1 ≤ ⌊δ * N⌋₊ := by dsimp [K]; omega
    exact (Nat.cast_le.mpr hh).trans hfloor
  · apply (div_le_div_iff₀ hkpos hδ).mpr
    nlinarith

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

def finiteIndicator (I : Finset H) (x : H) : ℂ := if x ∈ I then 1 else 0

noncomputable def averagingKernel (B : Finset H) (x : H) : ℂ :=
  (Fintype.card H : ℂ) / B.card * finiteIndicator B x

noncomputable def smoothedIndicator (I B : Finset H) (x : H) : ℂ :=
  𝔼 h ∈ B, finiteIndicator I (x - h)

omit [AddCommGroup H] [Fintype H] in
theorem finiteIndicator_norm_le_one (I : Finset H) (x : H) : ‖finiteIndicator I x‖ ≤ 1 := by
  simp only [finiteIndicator]
  split_ifs <;> norm_num

omit [AddCommGroup H] [Fintype H] in
theorem finiteIndicator_sub_norm_le_one (I : Finset H) (x y : H) :
    ‖finiteIndicator I x - finiteIndicator I y‖ ≤ 1 := by
  simp only [finiteIndicator]
  split_ifs <;> norm_num

omit [Fintype H] in
theorem smoothedIndicator_norm_le_one (I : Finset H) {B : Finset H} (hB : B.Nonempty) (x : H) :
    ‖smoothedIndicator I B x‖ ≤ 1 := by
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    ((Finset.expect_le_expect (fun h _ => finiteIndicator_norm_le_one I (x - h))).trans_eq
      (Finset.expect_const hB 1))

omit [Fintype H] in
theorem finiteIndicator_sub_smoothed_norm_le_one (I : Finset H) {B : Finset H}
    (hB : B.Nonempty) (x : H) : ‖finiteIndicator I x - smoothedIndicator I B x‖ ≤ 1 := by
  have he : finiteIndicator I x - smoothedIndicator I B x =
      𝔼 h ∈ B, (finiteIndicator I x - finiteIndicator I (x - h)) := by
    rw [Finset.expect_sub_distrib, Finset.expect_const hB]
    rfl
  rw [he]
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    ((Finset.expect_le_expect (fun h _ => finiteIndicator_sub_norm_le_one I x (x - h))).trans_eq
      (Finset.expect_const hB 1))

theorem smoothedIndicator_eq_convolution (I B : Finset H) (x : H) :
    smoothedIndicator I B x = finiteConvolution (averagingKernel B) (finiteIndicator I) x := by
  have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have he : (fun h => averagingKernel B h * finiteIndicator I (x - h)) =
      (fun h => ((Fintype.card H : ℂ) / B.card) * restrictTo B (fun h => finiteIndicator I (x - h)) h) := by
    funext h
    by_cases hh : h ∈ B <;> simp [averagingKernel, finiteIndicator, restrictTo, hh]
  rw [finiteConvolution, he, ← Finset.mul_expect, expect_restrictTo,
    smoothedIndicator, Finset.expect_eq_sum_div_card]
  by_cases hb : (B.card : ℂ) = 0
  · simp [hb]
  · field_simp

omit [AddCommGroup H] in
theorem mean_indicator_norm_sq (I : Finset H) :
    (𝔼 x, ‖finiteIndicator I x‖ ^ 2) = (I.card : ℝ) / Fintype.card H := by
  have he (x : H) : ‖finiteIndicator I x‖ ^ 2 = if x ∈ I then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ I <;> simp [finiteIndicator, hx]
  simp only [he, Fintype.expect_eq_sum_div_card]
  simp

theorem mean_averagingKernel_norm_sq {B : Finset H} (hB : B.Nonempty) :
    (𝔼 x, ‖averagingKernel B x‖ ^ 2) = (Fintype.card H : ℝ) / B.card := by
  have hn : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
  simp only [averagingKernel, norm_mul, norm_div, Complex.norm_natCast, mul_pow]
  rw [← Finset.mul_expect, mean_indicator_norm_sq]
  field_simp

theorem smoothedIndicator_fourier_mass {B : Finset H} (hB : B.Nonempty) (I : Finset H) :
    (∑ χ : AddChar H ℂ, ‖finiteFourierCoeff (averagingKernel B) χ * finiteFourierCoeff (finiteIndicator I) χ‖) ≤
      (Fintype.card H : ℝ) / B.card := by
  let M := ∑ χ : AddChar H ℂ,
    ‖finiteFourierCoeff (averagingKernel B) χ * finiteFourierCoeff (finiteIndicator I) χ‖
  have hn : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hm : M ^ 2 ≤ (I.card : ℝ) / B.card := by
    have hh := finiteConvolution_fourier_mass_sq (averagingKernel B) (finiteIndicator I)
    rw [mean_averagingKernel_norm_sq hB, mean_indicator_norm_sq] at hh
    calc
      _ ≤ ((Fintype.card H : ℝ) / B.card) * ((I.card : ℝ) / Fintype.card H) := hh
      _ = _ := by field_simp
  have hi : (I.card : ℝ) ≤ Fintype.card H := by exact_mod_cast Finset.card_le_univ I
  have hbr : (B.card : ℝ) ≤ Fintype.card H := by exact_mod_cast Finset.card_le_univ B
  have hR : (1 : ℝ) ≤ (Fintype.card H : ℝ) / B.card := (le_div_iff₀ hb).mpr (by simpa using hbr)
  have hm' := hm.trans (div_le_div_of_nonneg_right hi hb.le)
  change M ≤ _
  nlinarith [sq_nonneg ((Fintype.card H : ℝ) / B.card - 1)]

theorem gowersNorm_mul_smoothedIndicator (j : ℕ) (f : H → ℂ) (I : Finset H)
    {B : Finset H} (hB : B.Nonempty) :
    gowersNorm (j + 2) (fun x => f x * smoothedIndicator I B x) ≤
      ((Fintype.card H : ℝ) / B.card) * gowersNorm (j + 2) f := by
  simp only [smoothedIndicator_eq_convolution]
  exact (gowersNorm_mul_convolution j f _ _).trans
    (mul_le_mul_of_nonneg_right (smoothedIndicator_fourier_mass hB I) (gowersNorm_nonneg (j + 1) f))

end Erdos3

end

section

open scoped BigOperators symmDiff

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

omit [AddCommGroup H] in
theorem mean_finiteIndicator_difference (I J : Finset H) :
    (𝔼 x, ‖finiteIndicator I x - finiteIndicator J x‖) =
      ((I ∆ J).card : ℝ) / Fintype.card H := by
  have he (x : H) : ‖finiteIndicator I x - finiteIndicator J x‖ =
      if x ∈ I ∆ J then (1 : ℝ) else 0 := by
    by_cases hi : x ∈ I <;> by_cases hj : x ∈ J <;>
      simp [finiteIndicator, Finset.mem_symmDiff, hi, hj]
  simp only [he, Fintype.expect_eq_sum_div_card]
  simp

theorem mean_indicator_smoothing_error (I : Finset H) {B : Finset H} (hB : B.Nonempty)
    {ε : ℝ} (hshift : ∀ h ∈ B, (𝔼 x, ‖finiteIndicator I x - finiteIndicator I (x - h)‖) ≤ ε) :
    (𝔼 x, ‖finiteIndicator I x - smoothedIndicator I B x‖) ≤ ε := by
  have hpoint (x : H) : ‖finiteIndicator I x - smoothedIndicator I B x‖ ≤
      𝔼 h ∈ B, ‖finiteIndicator I x - finiteIndicator I (x - h)‖ := by
    have he : finiteIndicator I x - smoothedIndicator I B x =
        𝔼 h ∈ B, (finiteIndicator I x - finiteIndicator I (x - h)) := by
      rw [Finset.expect_sub_distrib, Finset.expect_const hB]
      rfl
    rw [he]
    exact RCLike.norm_expect_le (K := ℂ)
  calc
    _ ≤ 𝔼 x, 𝔼 h ∈ B, ‖finiteIndicator I x - finiteIndicator I (x - h)‖ :=
      Finset.expect_le_expect (fun x _ => hpoint x)
    _ = 𝔼 h ∈ B, 𝔼 x, ‖finiteIndicator I x - finiteIndicator I (x - h)‖ := Finset.expect_comm _ _ _
    _ ≤ 𝔼 _h ∈ B, ε := Finset.expect_le_expect hshift
    _ = ε := Finset.expect_const hB ε

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {H K : Type*} [AddCommGroup H] [Fintype H]
    [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem finiteFourierCoeff_singleton (a : K) (χ : AddChar K ℂ) :
    finiteFourierCoeff (finiteIndicator {a}) χ = star (χ a) / Fintype.card K := by
  unfold finiteFourierCoeff
  rw [Fintype.expect_eq_sum_div_card]
  simp [finiteIndicator]

theorem finiteFourierCoeff_singleton_mass (a : K) :
    (∑ χ : AddChar K ℂ, ‖finiteFourierCoeff (finiteIndicator {a}) χ‖) = 1 := by
  simp only [finiteFourierCoeff_singleton, norm_div, norm_star, AddChar.norm_apply,
    Complex.norm_natCast, Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul]
  exact mul_one_div_cancel (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card K : ℝ) ≠ 0)

omit [DecidableEq K] in
set_option maxHeartbeats 500000 in
theorem gowersNorm_mul_fourier_pullback (j : ℕ) (φ : H →+ K)
    (f : H → ℂ) (c : AddChar K ℂ → ℂ) :
    gowersNorm (j + 2) (fun x => f x * (∑ χ : AddChar K ℂ, c χ * χ (φ x))) ≤
      (∑ χ : AddChar K ℂ, ‖c χ‖) * gowersNorm (j + 2) f := by
  simp only [Finset.mul_sum]
  apply (gowersNorm_sum (j + 1) _).trans_eq
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro χ _
  have he : (fun x => f x * (c χ * χ (φ x))) =
      (fun x => c χ * (χ (φ x) * f x)) := by funext x; ring
  rw [he, gowersNorm_const_mul]
  apply congrArg (fun r : ℝ => ‖c χ‖ * r)
  apply gowersNorm_mul_character
  · intro x y
    rw [map_add, χ.map_add_eq_mul]
  · intro x
    exact χ.norm_apply (φ x)

theorem gowersNorm_mul_fiber (j : ℕ) (φ : H →+ K) (a : K) (f : H → ℂ) :
    gowersNorm (j + 2) (fun x => f x * finiteIndicator {a} (φ x)) ≤
      gowersNorm (j + 2) f := by
  have h := gowersNorm_mul_fourier_pullback j φ f (finiteFourierCoeff (finiteIndicator {a}))
  simpa only [finiteFourier_inversion, finiteFourierCoeff_singleton_mass, one_mul] using h

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

theorem finiteCorrelation_mul_indicator (I : Finset H) (f u : H → ℂ) :
    finiteCorrelation Finset.univ f (fun x => u x * finiteIndicator I x) =
      ((I.card : ℂ) / Fintype.card H) * finiteCorrelation I f u := by
  have he : (fun x => f x * star (u x * finiteIndicator I x)) =
      restrictTo I (fun x => f x * star (u x)) := by
    funext x
    by_cases hx : x ∈ I <;> simp [finiteIndicator, restrictTo, hx]
  unfold finiteCorrelation
  rw [he, expect_restrictTo, Finset.expect_eq_sum_div_card]
  by_cases hI : I.card = 0
  · simp [Finset.card_eq_zero.mp hI]
  · have hi : (I.card : ℂ) ≠ 0 := by exact_mod_cast hI
    have hn : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

theorem norm_finiteCorrelation_mul_indicator (I : Finset H) (f u : H → ℂ) :
    ‖finiteCorrelation Finset.univ f (fun x => u x * finiteIndicator I x)‖ =
      ((I.card : ℝ) / Fintype.card H) * ‖finiteCorrelation I f u‖ := by
  rw [finiteCorrelation_mul_indicator, norm_mul, norm_div]
  simp only [Complex.norm_natCast]

theorem retained_restricted_correlation (I : Finset H) (f u : H → ℂ)
    {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hf : ∀ x ∈ I, ‖f x‖ ≤ 1) (hu : ∀ x ∈ I, ‖u x‖ ≤ B)
    (hc : ρ ≤ ‖finiteCorrelation Finset.univ f (fun x => u x * finiteIndicator I x)‖) :
    I.Nonempty ∧ ρ ≤ ‖finiteCorrelation I f u‖ ∧
      ρ / B ≤ (I.card : ℝ) / Fintype.card H := by
  rw [norm_finiteCorrelation_mul_indicator] at hc
  have hI : I.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he] at hc
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, zero_mul] at hc
    linarith
  have hv0 : 0 ≤ (I.card : ℝ) / Fintype.card H := by positivity
  have hv1 : (I.card : ℝ) / Fintype.card H ≤ 1 := by
    apply (div_le_one (by exact_mod_cast Fintype.card_pos)).mpr
    exact_mod_cast Finset.card_le_univ I
  have hb := norm_finiteCorrelation_le hI f u hf hu
  refine ⟨hI, hc.trans ?_, (div_le_iff₀ hB).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_right hv1 (norm_nonneg _)).trans_eq (one_mul _)
  · exact hc.trans (mul_le_mul_of_nonneg_left hb hv0)

end Erdos3

end

section

open scoped BigOperators symmDiff

namespace Erdos3

variable {N : ℕ}

def cyclicInterval (a : ZMod N) (L : ℕ) : Finset (ZMod N) :=
  (Finset.range L).image (fun k : ℕ => a + (k : ZMod N))

theorem mem_cyclicInterval_shift (a t x : ZMod N) (L : ℕ) :
    x - t ∈ cyclicInterval a L ↔ x ∈ cyclicInterval (a + t) L := by
  simp only [cyclicInterval, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, he⟩
    refine ⟨k, hk, ?_⟩
    calc
      a + t + k = (a + k) + t := by ring
      _ = x := by rw [he]; ring
  · rintro ⟨k, hk, he⟩
    refine ⟨k, hk, ?_⟩
    rw [← he]
    ring

theorem cyclicInterval_sdiff_next (a : ZMod N) (L : ℕ) :
    cyclicInterval a L \ cyclicInterval (a + 1) L ⊆ {a} := by
  intro x hx
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  have hk' := Finset.mem_range.mp hk
  cases k with
  | zero => simp
  | succ k =>
    exfalso
    apply hn
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    push_cast
    ring

theorem cyclicInterval_next_sdiff (a : ZMod N) (L : ℕ) :
    cyclicInterval (a + 1) L \ cyclicInterval a L ⊆ {a + L} := by
  intro x hx
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  have hk' := Finset.mem_range.mp hk
  by_cases hnext : k + 1 < L
  · exfalso
    apply hn
    refine Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr hnext, ?_⟩
    push_cast
    ring
  · have he : L = k + 1 := by omega
    apply Finset.mem_singleton.mpr
    rw [he]
    push_cast
    ring

theorem card_cyclicInterval_symmDiff_next (a : ZMod N) (L : ℕ) :
    (cyclicInterval a L ∆ cyclicInterval (a + 1) L).card ≤ 2 := by
  rw [Finset.symmDiff_def]
  calc
    _ ≤ (cyclicInterval a L \ cyclicInterval (a + 1) L).card +
        (cyclicInterval (a + 1) L \ cyclicInterval a L).card := Finset.card_union_le _ _
    _ ≤ ({a} : Finset (ZMod N)).card + ({a + L} : Finset (ZMod N)).card :=
      Nat.add_le_add (Finset.card_le_card (cyclicInterval_sdiff_next a L))
        (Finset.card_le_card (cyclicInterval_next_sdiff a L))
    _ = 2 := by simp

theorem cyclicInterval_unit_shift_error [NeZero N] (a : ZMod N) (L : ℕ) :
    (𝔼 x, ‖finiteIndicator (cyclicInterval a L) x - finiteIndicator (cyclicInterval a L) (x - 1)‖) ≤
      2 / (N : ℝ) := by
  have he (x : ZMod N) : finiteIndicator (cyclicInterval a L) (x - 1) =
      finiteIndicator (cyclicInterval (a + 1) L) x := by
    simp only [finiteIndicator, mem_cyclicInterval_shift]
  simp only [he]
  rw [mean_finiteIndicator_difference, ZMod.card]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_cyclicInterval_symmDiff_next a L) (Nat.cast_nonneg N)

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem cyclicInterval_card (a : ZMod N) {L : ℕ} (hL : L ≤ N) :
    (cyclicInterval a L).card = L := by
  unfold cyclicInterval
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  have hiN : i < N := (Finset.mem_range.mp hi).trans_le hL
  have hjN : j < N := (Finset.mem_range.mp hj).trans_le hL
  have hc : (i : ZMod N) = (j : ZMod N) := add_left_cancel he
  have hv := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast_of_lt hiN, ZMod.val_natCast_of_lt hjN] using hv

omit [NeZero N] in
theorem cyclicInterval_nonempty (a : ZMod N) {L : ℕ} (hL : 0 < L) :
    (cyclicInterval a L).Nonempty := by
  refine ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, ?_⟩⟩
  simp

theorem cyclicInterval_nat_shift_error (a : ZMod N) (L h : ℕ) :
    (𝔼 x, ‖finiteIndicator (cyclicInterval a L) x - finiteIndicator (cyclicInterval a L) (x - h)‖) ≤
      2 * (h : ℝ) / N := by
  let u := finiteIndicator (cyclicInterval a L)
  induction h with
  | zero => simp
  | succ h ih =>
    have he (x : ZMod N) : x - ((h + 1 : ℕ) : ZMod N) = (x - h) - 1 := by
      push_cast
      ring
    have ht : (𝔼 x, ‖u (x - h) - u ((x - h) - 1)‖) = 𝔼 x, ‖u x - u (x - 1)‖ := by
      simpa only [sub_eq_add_neg] using
        (Fintype.expect_equiv (Equiv.addRight (-(h : ZMod N)))
          (fun x => ‖u (x + -(h : ZMod N)) - u ((x + -(h : ZMod N)) - 1)‖)
          (fun x => ‖u x - u (x - 1)‖) (fun _ => rfl))
    change (𝔼 x, ‖u x - u (x - ((h + 1 : ℕ) : ZMod N))‖) ≤ _
    calc
      _ ≤ (𝔼 x, ‖u x - u (x - h)‖) + (𝔼 x, ‖u (x - h) - u ((x - h) - 1)‖) := by
        rw [← Finset.expect_add_distrib]
        apply Finset.expect_le_expect
        intro x _
        rw [he]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * (h : ℝ) / N + 2 / N := by
        rw [ht]
        exact add_le_add ih (cyclicInterval_unit_shift_error a L)
      _ = _ := by push_cast; ring

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {N : ℕ} [NeZero N]

theorem exists_cyclic_interval_smoothing (a : ZMod N) (L : ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ v : ZMod N → ℂ,
      (∀ x, ‖finiteIndicator (cyclicInterval a L) x - v x‖ ≤ 1) ∧
      (𝔼 x, ‖finiteIndicator (cyclicInterval a L) x - v x‖) ≤ 2 * δ ∧
      ∀ (j : ℕ) (f : ZMod N → ℂ),
        gowersNorm (j + 2) (fun x => f x * v x) ≤ (2 / δ) * gowersNorm (j + 2) f := by
  obtain ⟨K, hK, hKN, hsmall, hratio⟩ := exists_smoothing_scale (NeZero.pos N) hδ hδ1
  let I := cyclicInterval a L
  let B := cyclicInterval (0 : ZMod N) K
  have hB : B.Nonempty := cyclicInterval_nonempty 0 hK
  have hcard : B.card = K := cyclicInterval_card 0 hKN
  refine ⟨smoothedIndicator I B, finiteIndicator_sub_smoothed_norm_le_one I hB, ?_, ?_⟩
  · apply mean_indicator_smoothing_error I hB
    intro h hh
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hh
    have hmK : m ≤ K - 1 := by have := Finset.mem_range.mp hm; omega
    have hmreal : (m : ℝ) ≤ δ * N := (Nat.cast_le.mpr hmK).trans hsmall
    have hmean := cyclicInterval_nat_shift_error a L m
    have hhcast : (m : ZMod N) = h := by simpa using he
    rw [hhcast] at hmean
    apply hmean.trans
    apply (div_le_iff₀ (by exact_mod_cast NeZero.pos N : (0 : ℝ) < N)).mpr
    nlinarith
  · intro j f
    have hm := gowersNorm_mul_smoothedIndicator j f I hB
    rw [ZMod.card, hcard] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hratio (gowersNorm_nonneg (j + 1) f))

theorem gowersNorm_cyclicInterval_cutoff (j : ℕ) (f : ZMod N → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (a : ZMod N) (L : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    gowersNorm (j + 2) (fun x => f x * finiteIndicator (cyclicInterval a L) x) ≤
      (4 / ε ^ (2 ^ (j + 2))) * gowersNorm (j + 2) f + ε := by
  let δ := ε ^ (2 ^ (j + 2)) / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hpower : ε ^ (2 ^ (j + 2)) ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hε.le hε1 (2 ^ (j + 2))
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  obtain ⟨v, hv, herr, hmult⟩ := exists_cyclic_interval_smoothing a L hδ hδ1
  apply gowersNorm_mul_approximation j f (finiteIndicator (cyclicInterval a L)) v hε.le hf hv
  · convert herr using 1
    dsimp [δ]
    ring
  · have he : 2 / δ = 4 / ε ^ (2 ^ (j + 2)) := by dsimp [δ]; ring
    simpa only [he] using hmult j f

end Erdos3

end

section

namespace Erdos3

variable {N : ℕ} [NeZero N]

theorem mem_cyclicInterval_representatives (a b : ℕ) (hab : a ≤ b) (hbN : b ≤ N) (x : ZMod N) :
    x ∈ cyclicInterval (a : ZMod N) (b - a) ↔ a ≤ x.val ∧ x.val < b := by
  constructor
  · intro hx
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp hx
    have hk' := Finset.mem_range.mp hk
    have hak : a + k < b := by omega
    have he' : ((a + k : ℕ) : ZMod N) = x := by simpa only [Nat.cast_add] using he
    rw [← he', ZMod.val_natCast_of_lt (hak.trans_le hbN)]
    omega
  · intro hx
    refine Finset.mem_image.mpr ⟨x.val - a, Finset.mem_range.mpr (by omega), ?_⟩
    have he : a + (x.val - a) = x.val := Nat.add_sub_of_le hx.1
    calc
      (a : ZMod N) + (x.val - a : ℕ) = ((a + (x.val - a) : ℕ) : ZMod N) := by push_cast; rfl
      _ = x := by rw [he, ZMod.natCast_zmod_val]

end Erdos3

end

section

namespace Erdos3

variable {N : ℕ} [NeZero N]

theorem gowersNorm_lower_bound_of_cyclicInterval (j : ℕ) (f : ZMod N → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (a : ZMod N) (L : ℕ)
    {η ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcut : η ≤ gowersNorm (j + 2) (fun x => f x * finiteIndicator (cyclicInterval a L) x)) :
    (η - ε) * ε ^ (2 ^ (j + 2)) / 4 ≤ gowersNorm (j + 2) f := by
  have hb := hcut.trans (gowersNorm_cyclicInterval_cutoff j f hf a L hε hε1)
  have he : ε ^ (2 ^ (j + 2)) ≠ 0 := pow_ne_zero _ hε.ne'
  have hd : η - ε ≤ 4 / ε ^ (2 ^ (j + 2)) * gowersNorm (j + 2) f := by linarith
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
  calc
    _ ≤ (4 / ε ^ (2 ^ (j + 2)) * gowersNorm (j + 2) f) * ε ^ (2 ^ (j + 2)) :=
      mul_le_mul_of_nonneg_right hd (pow_nonneg hε.le _)
    _ = _ := by field_simp

theorem gowersNorm_transfer_cyclicInterval (j : ℕ) (f : ZMod N → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (a : ZMod N) (L : ℕ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hcut : η ≤ gowersNorm (j + 2) (fun x => f x * finiteIndicator (cyclicInterval a L) x)) :
    (η / 2) ^ (2 ^ (j + 2) + 1) / 4 ≤ gowersNorm (j + 2) f := by
  have hb := gowersNorm_lower_bound_of_cyclicInterval j f hf a L
    (ε := η / 2) (by linarith) (by linarith) hcut
  have he : η - η / 2 = η / 2 := by ring
  rw [he, ← pow_succ'] at hb
  exact hb

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem expect_pi_coordinate {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, Nonempty (X i)] (i : I) (f : X i → ℝ) :
    (𝔼 x : ∀ j, X j, f (x i)) = 𝔼 x, f x := by
  calc
    _ = 𝔼 x : X i × (∀ j : {j // j ≠ i}, X j), f x.1 :=
      Fintype.expect_equiv (Equiv.piSplitAt i X) _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp

theorem product_indicator_difference {X : I → Type*} [∀ i, DecidableEq (X i)]
    (A : ∀ i, Finset (X i)) (x y : ∀ i, X i) :
    ‖finiteIndicator (Fintype.piFinset A) x - finiteIndicator (Fintype.piFinset A) y‖ ≤
      ∑ i, ‖finiteIndicator (A i) (x i) - finiteIndicator (A i) (y i)‖ := by
  have hn : 0 ≤ ∑ i, ‖finiteIndicator (A i) (x i) - finiteIndicator (A i) (y i)‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases hx : x ∈ Fintype.piFinset A <;> by_cases hy : y ∈ Fintype.piFinset A
  · simpa only [finiteIndicator, ite_eq_left hx, ite_eq_left hy, sub_self, norm_zero] using hn
  · obtain ⟨i, hi⟩ : ∃ i, y i ∉ A i := by simpa using hy
    have hxi : x i ∈ A i := (Fintype.mem_piFinset.mp hx) i
    have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      norm_nonneg (finiteIndicator (A j) (x j) - finiteIndicator (A j) (y j)))
      (Finset.mem_univ i)
    simpa only [finiteIndicator, ite_eq_left hx, ite_eq_right hy, ite_eq_left hxi, ite_eq_right hi,
      sub_zero, norm_one] using h
  · obtain ⟨i, hi⟩ : ∃ i, x i ∉ A i := by simpa using hx
    have hyi : y i ∈ A i := (Fintype.mem_piFinset.mp hy) i
    have h := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
      norm_nonneg (finiteIndicator (A j) (x j) - finiteIndicator (A j) (y j)))
      (Finset.mem_univ i)
    simpa only [finiteIndicator, ite_eq_right hx, ite_eq_left hy, ite_eq_right hi, ite_eq_left hyi,
      zero_sub, norm_neg, norm_one] using h
  · simpa only [finiteIndicator, ite_eq_right hx, ite_eq_right hy, sub_self, norm_zero] using hn

variable (N : I → ℕ) [∀ i, NeZero (N i)]

noncomputable def cyclicProductBox (a : ∀ i, ZMod (N i)) (L : I → ℕ) :
    Finset (∀ i, ZMod (N i)) := Fintype.piFinset (fun i => cyclicInterval (a i) (L i))

theorem cyclicProductBox_nat_shift_error (a : ∀ i, ZMod (N i)) (L h : I → ℕ) :
    (𝔼 x, ‖finiteIndicator (cyclicProductBox N a L) x -
      finiteIndicator (cyclicProductBox N a L) (x - fun i => (h i : ZMod (N i)))‖) ≤
        ∑ i, 2 * (h i : ℝ) / N i := by
  calc
    _ ≤ 𝔼 x : ∀ i, ZMod (N i), ∑ i,
        ‖finiteIndicator (cyclicInterval (a i) (L i)) (x i) -
          finiteIndicator (cyclicInterval (a i) (L i)) (x i - h i)‖ :=
      Finset.expect_le_expect (fun x _ => product_indicator_difference _ _ _)
    _ = ∑ i, 𝔼 x : ZMod (N i),
        ‖finiteIndicator (cyclicInterval (a i) (L i)) x -
          finiteIndicator (cyclicInterval (a i) (L i)) (x - h i)‖ := by
      rw [Finset.expect_sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      exact expect_pi_coordinate (X := fun i => ZMod (N i)) i
        (fun x => ‖finiteIndicator (cyclicInterval (a i) (L i)) x -
          finiteIndicator (cyclicInterval (a i) (L i)) (x - h i)‖)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => cyclicInterval_nat_shift_error (a i) (L i) (h i))

theorem exists_cyclic_product_smoothing (a : ∀ i, ZMod (N i)) (L : I → ℕ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ v : (∀ i, ZMod (N i)) → ℂ,
      (∀ x, ‖finiteIndicator (cyclicProductBox N a L) x - v x‖ ≤ 1) ∧
      (𝔼 x, ‖finiteIndicator (cyclicProductBox N a L) x - v x‖) ≤
        2 * Fintype.card I * δ ∧
      ∀ (j : ℕ) (f : (∀ i, ZMod (N i)) → ℂ),
        gowersNorm (j + 2) (fun x => f x * v x) ≤
          (2 / δ) ^ Fintype.card I * gowersNorm (j + 2) f := by
  choose K hK hKN hsmall hratio using fun i => exists_smoothing_scale (NeZero.pos (N i)) hδ hδ1
  let A := cyclicProductBox N a L
  let B := cyclicProductBox N 0 K
  have hB : B.Nonempty := by
    exact Fintype.piFinset_nonempty.mpr (fun i => cyclicInterval_nonempty 0 (hK i))
  have hcard : B.card = ∏ i, K i := by
    simp only [B, cyclicProductBox, Fintype.card_piFinset, Pi.zero_apply]
    exact Finset.prod_congr rfl (fun i _ => cyclicInterval_card 0 (hKN i))
  refine ⟨smoothedIndicator A B, finiteIndicator_sub_smoothed_norm_le_one A hB, ?_, ?_⟩
  · apply mean_indicator_smoothing_error A hB
    intro h hh
    have hh' : ∀ i, h i ∈ cyclicInterval (0 : ZMod (N i)) (K i) :=
      Fintype.mem_piFinset.mp hh
    choose t ht he using fun i => Finset.mem_image.mp (hh' i)
    have heq : (fun i => (t i : ZMod (N i))) = h := by
      funext i
      simpa using he i
    have hs := cyclicProductBox_nat_shift_error N a L t
    rw [heq] at hs
    apply hs.trans
    calc
      _ ≤ ∑ _i : I, 2 * δ := by
        apply Finset.sum_le_sum
        intro i _
        have htK : t i ≤ K i - 1 := by have := Finset.mem_range.mp (ht i); omega
        have htR := (Nat.cast_le.mpr htK).trans (hsmall i)
        apply (div_le_iff₀ (by exact_mod_cast NeZero.pos (N i) : (0 : ℝ) < N i)).mpr
        nlinarith
      _ = _ := by simp; ring
  · intro j f
    have hm := gowersNorm_mul_smoothedIndicator j f A hB
    apply hm.trans
    apply mul_le_mul_of_nonneg_right _ (gowersNorm_nonneg (j + 1) f)
    rw [Fintype.card_pi, hcard, Nat.cast_prod, Nat.cast_prod]
    simp only [ZMod.card]
    rw [← Finset.prod_div_distrib]
    calc
      _ ≤ ∏ _i : I, 2 / δ := Finset.prod_le_prod₀ (fun i _ => by positivity)
        (fun i _ => hratio i)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

def quarterLower (N : ℕ) (i : Fin 4) : ℕ := i.val * N / 4

def quarterUpper (N : ℕ) (i : Fin 4) : ℕ := (i.val + 1) * N / 4

def cyclicQuarter (N : ℕ) (i : Fin 4) : Finset (ZMod N) :=
  cyclicInterval (quarterLower N i : ZMod N) (quarterUpper N i - quarterLower N i)

theorem quarter_bounds (N : ℕ) (i : Fin 4) :
    quarterLower N i ≤ quarterUpper N i ∧ quarterUpper N i ≤ N := by
  fin_cases i <;> simp only [quarterLower, quarterUpper] <;> omega

theorem quarter_short (N : ℕ) (hN : 0 < N) (i : Fin 4) :
    2 * ((quarterUpper N i : ℤ) - quarterLower N i - 1) < N := by
  fin_cases i <;> simp only [quarterLower, quarterUpper] <;> omega

theorem quarter_diameter_lt_third (N : ℕ) (hN : 0 < N) (i : Fin 4) :
    3 * ((quarterUpper N i : ℤ) - quarterLower N i - 1) < N := by
  fin_cases i <;> simp only [quarterLower, quarterUpper] <;> omega

theorem mem_cyclicQuarter {N : ℕ} [NeZero N] (i : Fin 4) (x : ZMod N) :
    x ∈ cyclicQuarter N i ↔ quarterLower N i ≤ x.val ∧ x.val < quarterUpper N i :=
  mem_cyclicInterval_representatives _ _ (quarter_bounds N i).1 (quarter_bounds N i).2 x

theorem sum_cyclicQuarter_indicator {N : ℕ} [NeZero N] (x : ZMod N) :
    (∑ i : Fin 4, finiteIndicator (cyclicQuarter N i) x) = 1 := by
  have hx := x.val_lt
  simp only [finiteIndicator, mem_cyclicQuarter, Fin.sum_univ_succ, Fin.sum_univ_zero,
    quarterLower, quarterUpper, Fin.val_zero, Fin.val_succ, add_zero]
  split_ifs <;> norm_num at * <;> omega

end Erdos3

end

section

namespace Erdos3

def cyclicTranslationOffset {N : ℕ} (h : ZMod N) (a : ℕ) : ℤ :=
  (h.val : ℤ) - if N - h.val ≤ a then (N : ℤ) else 0

theorem cyclic_representative_add {N : ℕ} [NeZero N] (h x : ZMod N) :
    ((h + x).val : ℤ) = (x.val : ℤ) + h.val -
      if N - h.val ≤ x.val then (N : ℤ) else 0 := by
  have hh := h.val_lt
  by_cases hw : N - h.val ≤ x.val
  · have he := ZMod.val_add_val_of_le (a := h) (b := x) (by omega)
    rw [ite_eq_left hw]
    omega
  · have he := ZMod.val_add_of_lt (a := h) (b := x) (by omega)
    rw [ite_eq_right hw]
    omega

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (N : I → ℕ) [∀ i, NeZero (N i)]

theorem gowersNorm_cyclicProductBox_cutoff (j : ℕ)
    (f : (∀ i, ZMod (N i)) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (a : ∀ i, ZMod (N i)) (L : I → ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    gowersNorm (j + 2) (fun x => f x * finiteIndicator (cyclicProductBox N a L) x) ≤
      (4 * (Fintype.card I + 1) / ε ^ (2 ^ (j + 2))) ^ Fintype.card I *
        gowersNorm (j + 2) f + ε := by
  let δ := ε ^ (2 ^ (j + 2)) / (2 * (Fintype.card I + 1))
  have hd : (0 : ℝ) < 2 * (Fintype.card I + 1) := by positivity
  have hδ : 0 < δ := div_pos (pow_pos hε _) hd
  have hp : ε ^ (2 ^ (j + 2)) ≤ 1 := by
    simpa using pow_le_pow_left₀ hε.le hε1 (2 ^ (j + 2))
  have hδ1 : δ ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    exact hp.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)])
  obtain ⟨v, hv, herr, hmult⟩ := exists_cyclic_product_smoothing N a L hδ hδ1
  apply gowersNorm_mul_approximation j f _ v hε.le hf hv
  · apply herr.trans
    change 2 * (Fintype.card I : ℝ) *
      (ε ^ (2 ^ (j + 2)) / (2 * (Fintype.card I + 1))) ≤ ε ^ (2 ^ (j + 2))
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    nlinarith [pow_nonneg hε.le (2 ^ (j + 2))]
  · have he : 2 / δ = 4 * (Fintype.card I + 1) / ε ^ (2 ^ (j + 2)) := by
      dsimp only [δ]
      field_simp
      ring
    simpa only [he] using hmult j f

theorem gowersNorm_transfer_cyclicProductBox (j : ℕ)
    (f : (∀ i, ZMod (N i)) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (a : ∀ i, ZMod (N i)) (L : I → ℕ)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hcut : η ≤ gowersNorm (j + 2)
      (fun x => f x * finiteIndicator (cyclicProductBox N a L) x)) :
    (η / 2) ^ (2 ^ (j + 2) * Fintype.card I + 1) /
      (4 * (Fintype.card I + 1)) ^ Fintype.card I ≤ gowersNorm (j + 2) f := by
  have he : 0 < η / 2 := half_pos hη
  have h := hcut.trans (gowersNorm_cyclicProductBox_cutoff N j f hf a L he (by linarith))
  have hd : (0 : ℝ) < (4 * (Fintype.card I + 1)) ^ Fintype.card I := by positivity
  have hp : 0 < (η / 2) ^ (2 ^ (j + 2) * Fintype.card I) := pow_pos he _
  have hh : η / 2 ≤ (4 * (Fintype.card I + 1) / (η / 2) ^ (2 ^ (j + 2))) ^
      Fintype.card I * gowersNorm (j + 2) f := by linarith
  rw [div_pow, ← pow_mul, div_mul_eq_mul_div] at hh
  have hh' := (le_div_iff₀ hp).mp hh
  apply (div_le_iff₀ hd).mpr
  rw [pow_succ]
  nlinarith

theorem gowersNorm_cyclicProductBox_fiber_cutoff
    {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (j : ℕ) (φ : (∀ i, ZMod (N i)) →+ K) (r : K)
    (f : (∀ i, ZMod (N i)) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (a : ∀ i, ZMod (N i)) (L : I → ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    gowersNorm (j + 2) (fun x => f x * finiteIndicator {r} (φ x) *
      finiteIndicator (cyclicProductBox N a L) x) ≤
      (4 * (Fintype.card I + 1) / ε ^ (2 ^ (j + 2))) ^ Fintype.card I *
        gowersNorm (j + 2) f + ε := by
  have hu (x) : ‖f x * finiteIndicator {r} (φ x)‖ ≤ 1 := by
    simpa only [norm_mul, one_mul] using
      mul_le_mul (hf x) (finiteIndicator_norm_le_one {r} (φ x))
        (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  exact (gowersNorm_cyclicProductBox_cutoff N j _ hu a L hε hε1).trans
    (add_le_add (mul_le_mul_of_nonneg_left (gowersNorm_mul_fiber j φ r f)
      (show (0 : ℝ) ≤ (4 * (Fintype.card I + 1) / ε ^ (2 ^ (j + 2))) ^ Fintype.card I by positivity)) le_rfl)

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

theorem exists_correlating_cyclicQuarter {N : ℕ} [NeZero N]
    (f u : ZMod N → ℂ) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ B)
    (hc : ρ ≤ ‖finiteCorrelation Finset.univ f u‖) :
    ∃ i : Fin 4, (cyclicQuarter N i).Nonempty ∧
      ρ / 8 ≤ ‖finiteCorrelation (cyclicQuarter N i) f u‖ ∧
      ρ / (8 * B) ≤ ((cyclicQuarter N i).card : ℝ) / N := by
  have hsum (x : ZMod N) : (∑ i : Fin 4, u x * finiteIndicator (cyclicQuarter N i) x) = u x := by
    rw [← Finset.mul_sum, sum_cyclicQuarter_indicator, mul_one]
  obtain ⟨i, hi⟩ := exists_correlating_summand Finset.univ_nonempty f u
    (fun i x => u x * finiteIndicator (cyclicQuarter N i) x)
    hρ (by norm_num : (0 : ℝ) < 4) (by norm_num)
    (fun x _ => hf x) (fun x _ => by rw [hsum, sub_self, norm_zero]; positivity) hc
  have hh := retained_restricted_correlation (cyclicQuarter N i) f u
    (ρ := ρ / 8) (by positivity) hB (fun x _ => hf x) (fun x _ => hu x)
    (by norm_num at hi ⊢; exact hi)
  refine ⟨i, hh.1, hh.2.1, ?_⟩
  simpa only [div_div, ZMod.card] using hh.2.2

end Erdos3

end

section

namespace Erdos3

noncomputable def cyclicCutNeighborhood (N : ℕ) [NeZero N] (a : ℤ) (δ : ℝ) : Finset (ZMod N) := by
  classical
  exact Finset.univ.filter (fun x => |(x.val : ℝ) - a| ≤ δ)

theorem mem_cyclicCutNeighborhood (N : ℕ) [NeZero N] (a : ℤ) (δ : ℝ) (x : ZMod N) :
    x ∈ cyclicCutNeighborhood N a δ ↔ |(x.val : ℝ) - a| ≤ δ := by
  classical
  simp only [cyclicCutNeighborhood, Finset.mem_filter, Finset.mem_univ, true_and]

theorem cyclicCutNeighborhood_card_le (N : ℕ) [NeZero N] (a : ℤ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((cyclicCutNeighborhood N a δ).card : ℝ) ≤ 2 * δ + 1 := by
  have hcard : (cyclicCutNeighborhood N a δ).card ≤ (integerAbsInterval δ).card := by
    apply Finset.card_le_card_of_injOn (fun x : ZMod N => (x.val : ℤ) - a)
    · intro x hx
      change (x.val : ℤ) - a ∈ integerAbsInterval δ
      rw [mem_integerAbsInterval]
      simpa only [Int.cast_sub, Int.cast_natCast] using (mem_cyclicCutNeighborhood N a δ x).mp hx
    · intro x _ y _ hxy
      apply ZMod.val_injective N
      have hv : (x.val : ℤ) = (y.val : ℤ) := by dsimp only at hxy; omega
      exact_mod_cast hv
  exact (Nat.cast_le.mpr hcard).trans (integerAbsInterval_card_le δ hδ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedOverlapCorrelation
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

theorem sum_overlaps {M : Type*} [AddCommMonoid M]
    (Q : Finset A) (F : A → A → M) :
    (∑ h ∈ cubeDifferenceSupport Q, ∑ x ∈ derivativeSupport Q h, F x (x + h)) =
      ∑ x ∈ Q, ∑ y ∈ Q, F x y := by
  calc
    _ = ∑ p ∈ (cubeDifferenceSupport Q ×ˢ Q).filter (fun p => p.2 + p.1 ∈ Q),
        F p.2 (p.2 + p.1) := by
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro h _
      simp only [derivativeSupport, Finset.sum_filter]
    _ = ∑ p ∈ Q ×ˢ Q, F p.1 p.2 := by
      apply Finset.sum_bij (fun p _ => (p.2, p.2 + p.1))
      · intro p hp
        obtain ⟨hp, hsum⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2, hsum⟩
      · intro p hp q hq he
        have hx := congrArg Prod.fst he
        have hh := congrArg Prod.snd he
        simp only at hx hh
        apply Prod.ext
        · apply add_left_cancel (a := p.2)
          exact hh.trans (congrArg (fun x => x + q.1) hx).symm
        · exact hx
      · intro p hp
        obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
        refine ⟨(p.2 - p.1, p.1), ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_product.mpr ⟨?_, hx⟩, ?_⟩
          · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
          · simpa only [add_sub_cancel] using hy
        · simp only [add_sub_cancel, Prod.eta]
      · intro p hp
        rfl
    _ = _ := Finset.sum_product Q Q (fun p => F p.1 p.2)

theorem sum_overlap_card (Q : Finset A) :
    (∑ h ∈ cubeDifferenceSupport Q, (derivativeSupport Q h).card) = Q.card ^ 2 := by
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, pow_two] using
    sum_overlaps Q (fun _ _ => (1 : ℕ))

theorem sum_overlap_weights {Q : Finset A} (hQ : Q.Nonempty) :
    (∑ h ∈ cubeDifferenceSupport Q, ((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_overlap_card, Nat.cast_pow]
  exact div_self (pow_ne_zero _ (by exact_mod_cast hQ.card_pos.ne'))

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

theorem correlation_sq_mul_card (Q : Finset A) (f u : A → ℂ) :
    (Q.card : ℝ) ^ 2 * ‖finiteCorrelation Q f u‖ ^ 2 =
      ∑ h ∈ cubeDifferenceSupport Q, ((derivativeSupport Q h).card : ℝ) *
        (finiteCorrelation (derivativeSupport Q h)
          (multiplicativeDerivative f h) (multiplicativeDerivative u h)).re := by
  let g := fun x => f x * star (u x)
  have hp : (∑ h ∈ cubeDifferenceSupport Q, ∑ x ∈ derivativeSupport Q h, g x * star (g (x + h))) =
      (∑ x ∈ Q, g x) * star (∑ x ∈ Q, g x) := by
    rw [sum_overlaps Q (fun x y => g x * star (g y))]
    simp only [Finset.sum_mul, Finset.mul_sum, star_sum]
    rw [Finset.sum_comm]
  have hinner (h : A) : (∑ x ∈ derivativeSupport Q h, g x * star (g (x + h))) =
      ((derivativeSupport Q h).card : ℂ) * finiteCorrelation (derivativeSupport Q h)
        (multiplicativeDerivative f h) (multiplicativeDerivative u h) := by
    rw [finiteCorrelation, Finset.card_mul_expect]
    apply Finset.sum_congr rfl
    intro x _
    simp only [g, multiplicativeDerivative, star_mul, star_star]
    ring
  have hnorm : ‖∑ x ∈ Q, g x‖ ^ 2 = (Q.card : ℝ) ^ 2 * ‖finiteCorrelation Q f u‖ ^ 2 := by
    rw [← Finset.card_mul_expect Q g, norm_mul, Complex.norm_natCast, mul_pow]
    rfl
  have hreal := congrArg Complex.re hp
  simp_rw [hinner] at hreal
  rw [mul_star_re_eq_norm_sq, hnorm] at hreal
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero] using hreal.symm

theorem correlation_sq_eq_sum_overlap {Q : Finset A} (hQ : Q.Nonempty) (f u : A → ℂ) :
    ‖finiteCorrelation Q f u‖ ^ 2 =
      ∑ h ∈ cubeDifferenceSupport Q, (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) *
        (finiteCorrelation (derivativeSupport Q h)
          (multiplicativeDerivative f h) (multiplicativeDerivative u h)).re := by
  have hcard : (Q.card : ℝ) ≠ 0 := by exact_mod_cast hQ.card_pos.ne'
  calc
    _ = ((Q.card : ℝ) ^ 2 * ‖finiteCorrelation Q f u‖ ^ 2) / (Q.card : ℝ) ^ 2 := by
      field_simp
    _ = _ := by
      rw [correlation_sq_mul_card, Finset.sum_div]
      simp only [div_mul_eq_mul_div]

theorem correlation_sq_le_sum_overlap_norm {Q : Finset A} (hQ : Q.Nonempty) (f u : A → ℂ) :
    ‖finiteCorrelation Q f u‖ ^ 2 ≤
      ∑ h ∈ cubeDifferenceSupport Q, (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) *
        ‖finiteCorrelation (derivativeSupport Q h)
          (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖ := by
  rw [correlation_sq_eq_sum_overlap hQ]
  apply Finset.sum_le_sum
  intro h _
  exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity)

theorem norm_overlapCorrelation_le {Q : Finset A} (f u : A → ℂ) {B : ℝ}
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (hu : ∀ x ∈ Q, ‖u x‖ ≤ B)
    {h : A} (hh : h ∈ cubeDifferenceSupport Q) :
    ‖finiteCorrelation (derivativeSupport Q h)
      (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖ ≤ B ^ 2 := by
  apply norm_finiteCorrelation_le ((mem_cubeDifferenceSupport Q h).mp hh)
  · intro x hx
    obtain ⟨hx, hxh⟩ := Finset.mem_filter.mp hx
    simpa only [multiplicativeDerivative, norm_mul, norm_star, one_mul] using
      mul_le_mul (hf x hx) (hf (x + h) hxh) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  · intro x hx
    obtain ⟨hx, hxh⟩ := Finset.mem_filter.mp hx
    have hB : 0 ≤ B := (norm_nonneg (u x)).trans (hu x hx)
    simpa only [multiplicativeDerivative, norm_mul, norm_star, pow_two] using
      mul_le_mul (hu x hx) (hu (x + h) hxh) (norm_nonneg _) hB

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

theorem weight_large_values_of_sum {ι : Type*} (I : Finset ι) (w a : ι → ℝ)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 < B)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hsum : ∑ i ∈ I, w i = 1)
    (ha : ∀ i ∈ I, a i ≤ B) (hmean : r ≤ ∑ i ∈ I, w i * a i) :
    r / (2 * B) ≤ ∑ i ∈ I, w i * (if r / 2 ≤ a i then (1 : ℝ) else 0) := by
  classical
  have hp (i : ι) (hi : i ∈ I) : a i ≤ r / 2 + B * (if r / 2 ≤ a i then (1 : ℝ) else 0) := by
    split_ifs with h
    · simp only [mul_one]
      linarith [ha i hi]
    · simp only [mul_zero, add_zero]
      exact (lt_of_not_ge h).le
  have hbound := Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hp i hi) (hw i hi))
  have he : (∑ i ∈ I, w i * (r / 2 + B * (if r / 2 ≤ a i then (1 : ℝ) else 0))) =
      r / 2 * (∑ i ∈ I, w i) + B * (∑ i ∈ I, w i * (if r / 2 ≤ a i then (1 : ℝ) else 0)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, hsum, mul_one] at hbound
  apply (div_le_iff₀ (by positivity : 0 < 2 * B)).mpr
  nlinarith

variable {A : Type*} [AddCommGroup A] [DecidableEq A]

theorem weight_correlating_overlaps {Q : Finset A} (hQ : Q.Nonempty)
    (f u : A → ℂ) {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : 0 < B)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (hu : ∀ x ∈ Q, ‖u x‖ ≤ B)
    (hcorr : ρ ≤ ‖finiteCorrelation Q f u‖) :
    ρ ^ 2 / (2 * B ^ 2) ≤ ∑ h ∈ cubeDifferenceSupport Q,
      (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) *
        (if ρ ^ 2 / 2 ≤ ‖finiteCorrelation (derivativeSupport Q h)
          (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖ then (1 : ℝ) else 0) := by
  apply weight_large_values_of_sum _ _ _ (sq_nonneg ρ) (sq_pos_of_pos hB)
    (fun _ _ => by positivity) (sum_overlap_weights hQ)
    (fun _ hh => norm_overlapCorrelation_le f u hf hu hh)
  exact (pow_le_pow_left₀ hρ hcorr 2).trans (correlation_sq_le_sum_overlap_norm hQ f u)

theorem weight_small_overlaps {Q : Finset A} (hQ : Q.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∑ h ∈ (cubeDifferenceSupport Q).filter
      (fun h => ((derivativeSupport Q h).card : ℝ) ≤ δ * Q.card),
      ((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) ≤
        δ * (cubeDifferenceSupport Q).card / Q.card := by
  classical
  have hq : (0 : ℝ) < Q.card := by exact_mod_cast hQ.card_pos
  let I := (cubeDifferenceSupport Q).filter
    (fun h => ((derivativeSupport Q h).card : ℝ) ≤ δ * Q.card)
  have hp (h : A) (hh : h ∈ I) :
      ((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2 ≤ δ / Q.card := by
    have hsmall := (Finset.mem_filter.mp hh).2
    apply (div_le_div_iff₀ (sq_pos_of_pos hq) hq).mpr
    nlinarith
  calc
    _ ≤ ∑ _h ∈ I, δ / (Q.card : ℝ) := Finset.sum_le_sum hp
    _ = (I.card : ℝ) * (δ / Q.card) := by simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((cubeDifferenceSupport Q).card : ℝ) * (δ / Q.card) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (div_nonneg hδ hq.le)
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarCubeDomain
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators ContDiff NNReal

def positiveInequalityDomain {I E : Type*} (d : I → E → ℝ) : Set E :=
  {x | ∀ i, 0 < d i x}

theorem positiveInequalityDomain_isOpen {I E : Type*} [Fintype I] [TopologicalSpace E]
    (d : I → E → ℝ) (hd : ∀ i, Continuous (d i)) : IsOpen (positiveInequalityDomain d) := by
  have heq : positiveInequalityDomain d = ⋂ i, {x | 0 < d i x} := by
    ext x
    simp [positiveInequalityDomain]
  rw [heq]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (hd i))

noncomputable def inequalityBoundaryCutoff {I E : Type*} [Fintype I]
    (r : I → ℝ) (d : I → E → ℝ) (x : E) : ℝ :=
  ∏ i, halfspaceCutoff (r i) (d i) x

theorem inequalityBoundaryCutoff_range {I E : Type*} [Fintype I]
    (r : I → ℝ) (d : I → E → ℝ) (x : E) :
    inequalityBoundaryCutoff r d x ∈ Set.Icc (0 : ℝ) 1 :=
  product_cutoff_range _ (fun i => halfspaceCutoff_range (r i) (d i) x)

theorem inequalityBoundaryCutoff_smooth {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (r : I → ℝ) (d : I → E → ℝ)
    (hd : ∀ i, ContDiff ℝ ∞ (d i)) : ContDiff ℝ ∞ (inequalityBoundaryCutoff r d) :=
  contDiff_prod (fun i _ => contDiff_halfspaceCutoff (r i) (d i) (hd i))

theorem inequalityBoundaryCutoff_tsupport_subset {I E : Type*} [Fintype I]
    [TopologicalSpace E] (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (d : I → E → ℝ) (hd : ∀ i, Continuous (d i)) :
    tsupport (inequalityBoundaryCutoff r d) ⊆ {x | ∀ i, r i ≤ d i x} := by
  intro x hx i
  exact halfspaceCutoff_tsupport_subset (hr i) (d i) (hd i)
    (product_cutoff_tsupport_subset (fun j => halfspaceCutoff (r j) (d j)) i hx)

theorem inequalityBoundaryCutoff_tsupport_domain {I E : Type*} [Fintype I]
    [TopologicalSpace E] (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (d : I → E → ℝ) (hd : ∀ i, Continuous (d i)) :
    tsupport (inequalityBoundaryCutoff r d) ⊆ positiveInequalityDomain d := by
  intro x hx i
  exact (hr i).trans_le (inequalityBoundaryCutoff_tsupport_subset r hr d hd hx i)

theorem inequalityBoundaryCutoff_compact {I E : Type*} [Fintype I]
    [MetricSpace E] [ProperSpace E] (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (d : I → E → ℝ) (hd : ∀ i, Continuous (d i))
    (hbounded : Bornology.IsBounded (positiveInequalityDomain d)) :
    HasCompactSupport (inequalityBoundaryCutoff r d) := by
  apply Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
  exact hbounded.subset (inequalityBoundaryCutoff_tsupport_domain r hr d hd)

theorem inequalityBoundaryCutoff_eq_one {I E : Type*} [Fintype I]
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (d : I → E → ℝ) {x : E}
    (hx : ∀ i, 2 * r i ≤ d i x) : inequalityBoundaryCutoff r d x = 1 :=
  Finset.prod_eq_one (fun i _ => halfspaceCutoff_eq_one (hr i) (d i) (hx i))

theorem inequalityBoundaryCutoff_fderiv_norm_le {I E : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ≥0) (hLip : LipschitzWith A Real.smoothTransition)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (d : I → E → ℝ) (hd : ∀ i, ContDiff ℝ ∞ (d i)) (x : E) :
    ‖fderiv ℝ (inequalityBoundaryCutoff r d) x‖ ≤
      ∑ i, ((A : ℝ) / r i) * ‖fderiv ℝ (d i) x‖ := by
  apply (product_cutoff_fderiv_norm_le (fun i => halfspaceCutoff (r i) (d i)) x
    (fun i => ((contDiff_halfspaceCutoff (r i) (d i) (hd i)).differentiable (by norm_num)).differentiableAt)
    (fun i => halfspaceCutoff_range (r i) (d i) x)).trans
  exact Finset.sum_le_sum (fun i _ => halfspaceCutoff_fderiv_norm_le A hLip (hr i) (d i)
    (((hd i).differentiable (by norm_num)).differentiableAt))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem halfspaceCutoff_measurable {E : Type*} [MeasurableSpace E]
    (r : ℝ) (d : E → ℝ) (hd : Measurable d) : Measurable (halfspaceCutoff r d) :=
  Real.smoothTransition.continuous.measurable.comp ((hd.div_const r).sub_const 1)

theorem halfspaceCutoff_integral_loss_le {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 < r)
    (d : E → ℝ) (hd : Measurable d) :
    (∫ x, 1 - halfspaceCutoff r d x ∂μ) ≤ μ.real {x | d x < 2 * r} := by
  let s := {x | d x < 2 * r}
  have hs : MeasurableSet s := measurableSet_lt hd measurable_const
  have hfi := cutoff_integrable μ _ (halfspaceCutoff_measurable r d hd) (halfspaceCutoff_range r d)
  calc
    _ ≤ ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂μ := by
      apply integral_mono ((integrable_const (1 : ℝ)).sub hfi)
        ((integrable_const (1 : ℝ)).indicator hs)
      intro x
      change 1 - halfspaceCutoff r d x ≤ s.indicator (fun _ => (1 : ℝ)) x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        linarith [(halfspaceCutoff_range r d x).1]
      · rw [Set.indicator_of_notMem hx, halfspaceCutoff_eq_one hr d (le_of_not_gt hx)]
        norm_num
    _ = _ := integral_indicator_one hs

theorem inequalityBoundaryCutoff_integral_loss_le {I E : Type*} [Fintype I] [MeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] (r : I → ℝ) (hr : ∀ i, 0 < r i)
    (d : I → E → ℝ) (hd : ∀ i, Measurable (d i)) :
    (∫ x, 1 - inequalityBoundaryCutoff r d x ∂μ) ≤ ∑ i, μ.real {x | d i x < 2 * r i} := by
  apply (product_cutoff_integral_loss_le μ (fun i => halfspaceCutoff (r i) (d i))
    (fun i => halfspaceCutoff_measurable (r i) (d i) (hd i))
    (fun i => halfspaceCutoff_range (r i) (d i))).trans
  exact Finset.sum_le_sum (fun i _ => halfspaceCutoff_integral_loss_le μ (hr i) (d i) (hd i))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators ContDiff

noncomputable def scalarCubeValue {α : Type*} [Fintype α] [DecidableEq α]
    (a : Option α → ℝ) (t : Finset α) : ℝ :=
  ∑ r : Option α, (booleanFeature r t : ℝ) * a r

theorem scalarCubeValue_empty {α : Type*} [Fintype α] [DecidableEq α]
    (a : Option α → ℝ) : scalarCubeValue a ∅ = a none := by
  simp [scalarCubeValue, Fintype.sum_option, booleanFeature]

theorem scalarCubeValue_singleton {α : Type*} [Fintype α] [DecidableEq α]
    (a : Option α → ℝ) (i : α) : scalarCubeValue a {i} = a none + a (some i) := by
  simp [scalarCubeValue, Fintype.sum_option, booleanFeature]

theorem scalarCubeValue_contDiff {α : Type*} [Fintype α] [DecidableEq α] (t : Finset α) :
    ContDiff ℝ ∞ (fun a : Option α → ℝ => scalarCubeValue a t) := by
  unfold scalarCubeValue
  apply ContDiff.sum
  intro r _
  exact contDiff_const.mul (ContinuousLinearMap.proj r : (Option α → ℝ) →L[ℝ] ℝ).contDiff

def scalarCubeDomain (α : Type*) [Fintype α] [DecidableEq α] : Set (Option α → ℝ) :=
  {a | ∀ t : Finset α, scalarCubeValue a t ∈ Set.Ioo (0 : ℝ) 1}

noncomputable def scalarCubeFace {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) (a : Option α → ℝ) : ℝ :=
  if i.1 then 1 - scalarCubeValue a i.2 else scalarCubeValue a i.2

theorem scalarCubeFace_contDiff {α : Type*} [Fintype α] [DecidableEq α] (i : Bool × Finset α) :
    ContDiff ℝ ∞ (scalarCubeFace i) := by
  rcases i with ⟨b, t⟩
  cases b with
  | false => exact scalarCubeValue_contDiff t
  | true => exact contDiff_const.sub (scalarCubeValue_contDiff t)

theorem positiveInequalityDomain_scalarCubeFace (α : Type*) [Fintype α] [DecidableEq α] :
    positiveInequalityDomain (@scalarCubeFace α _ _) = scalarCubeDomain α := by
  ext a
  constructor
  · intro ha t
    have hlo : 0 < scalarCubeValue a t := ha (false, t)
    have hhi : 0 < 1 - scalarCubeValue a t := ha (true, t)
    exact ⟨hlo, by linarith⟩
  · intro ha i
    rcases i with ⟨b, t⟩
    cases b with
    | false => exact (ha t).1
    | true => exact sub_pos.mpr (ha t).2

theorem scalarCubeDomain_isOpen (α : Type*) [Fintype α] [DecidableEq α] :
    IsOpen (scalarCubeDomain α) := by
  rw [← positiveInequalityDomain_scalarCubeFace α]
  exact positiveInequalityDomain_isOpen _ (fun i => (scalarCubeFace_contDiff i).continuous)

theorem scalarCubeDomain_coordinate_abs_lt_one {α : Type*} [Fintype α] [DecidableEq α]
    {a : Option α → ℝ} (ha : a ∈ scalarCubeDomain α) (r : Option α) : |a r| < 1 := by
  have hzero := ha ∅
  rw [scalarCubeValue_empty] at hzero
  cases r with
  | none => exact abs_lt.mpr ⟨by linarith [hzero.1], hzero.2⟩
  | some i =>
    have hi := ha {i}
    rw [scalarCubeValue_singleton] at hi
    exact abs_lt.mpr ⟨by linarith [hzero.1, hzero.2, hi.1], by linarith [hzero.1, hi.2]⟩

theorem scalarCubeDomain_isBounded (α : Type*) [Fintype α] [DecidableEq α] :
    Bornology.IsBounded (scalarCubeDomain α) := by
  apply (Metric.isBounded_closedBall (x := (0 : Option α → ℝ)) (r := 1)).subset
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro r
  simpa only [Real.norm_eq_abs] using (scalarCubeDomain_coordinate_abs_lt_one ha r).le

noncomputable def scalarCubeCenter (α : Type*) : Option α → ℝ
  | none => 1 / 2
  | some _ => 0

theorem scalarCubeValue_center {α : Type*} [Fintype α] [DecidableEq α] (t : Finset α) :
    scalarCubeValue (scalarCubeCenter α) t = 1 / 2 := by
  simp [scalarCubeValue, Fintype.sum_option, scalarCubeCenter, booleanFeature]

theorem scalarCubeDomain_nonempty (α : Type*) [Fintype α] [DecidableEq α] :
    (scalarCubeDomain α).Nonempty := by
  refine ⟨scalarCubeCenter α, ?_⟩
  intro t
  rw [scalarCubeValue_center]
  norm_num

theorem scalarCubeFace_card (α : Type*) [Fintype α] :
    Fintype.card (Bool × Finset α) = 2 * 2 ^ Fintype.card α := by simp

theorem booleanAffinePolynomial_eval_scalarCubeValue {B F α : Type*}
    [Fintype α] [DecidableEq α] (a : BlockParameter B F α → ℝ) (b : B) (v : F) (t : Finset α) :
    MvPolynomial.eval a (booleanAffinePolynomial b v t) = scalarCubeValue (fun r => a (b, v, r)) t :=
  booleanAffinePolynomial_eval a b v t

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BooleanPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem booleanCoefficient_mass_le {I α : Type*} [DecidableEq α]
    (p : Finset α → MvPolynomial I ℝ) (s : Finset α) {M : ℝ}
    (hp : ∀ t ∈ s.powerset, realPolynomialMass (p t) ≤ M) :
    realPolynomialMass (booleanCoefficient p s) ≤ (2 : ℝ) ^ s.card * M := by
  classical
  unfold booleanCoefficient
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ s.powerset, M := by
      apply Finset.sum_le_sum
      intro t ht
      have he : (-1 : MvPolynomial I ℝ) ^ (s \ t).card =
          MvPolynomial.C ((-1 : ℝ) ^ (s \ t).card) := by simp
      rw [he]
      exact (realPolynomialMass_C_mul_le _ _).trans (by simpa using hp t ht)
    _ = _ := by simp

theorem booleanCoefficient_totalDegree_le {I α : Type*} [DecidableEq α]
    (p : Finset α → MvPolynomial I ℝ) (s : Finset α) {d : ℕ}
    (hp : ∀ t ∈ s.powerset, (p t).totalDegree ≤ d) :
    (booleanCoefficient p s).totalDegree ≤ d := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t ht
  have he : (-1 : MvPolynomial I ℝ) ^ (s \ t).card =
      MvPolynomial.C ((-1 : ℝ) ^ (s \ t).card) := by simp
  rw [he]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa only [MvPolynomial.totalDegree_C, zero_add] using hp t ht)

theorem booleanAffinePolynomial_mass_le {B F α : Type*} [Fintype α] [DecidableEq α]
    (b : B) (v : F) (t : Finset α) :
    realPolynomialMass (booleanAffinePolynomial b v t) ≤ (Fintype.card α : ℝ) + 1 := by
  classical
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _r : Option α, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro r _
      exact (realPolynomialMass_C_mul_le _ _).trans (by
        simpa only [realPolynomialMass_X, mul_one] using booleanFeature_abs_le_one r t)
    _ = _ := by simp

theorem booleanAffinePolynomial_totalDegree_le {B F α : Type*} [Fintype α] [DecidableEq α]
    (b : B) (v : F) (t : Finset α) : (booleanAffinePolynomial b v t).totalDegree ≤ 1 := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro r _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem booleanBlockPolynomial_mass_le {B F α : Type*} [Fintype F] [Fintype α] [DecidableEq α]
    (b : B) (t : Finset α) :
    realPolynomialMass (booleanBlockPolynomial (F := F) b t) ≤
      ((Fintype.card α : ℝ) + 1) ^ Fintype.card F := by
  classical
  apply (realPolynomialMass_prod_le _ _).trans
  calc
    _ ≤ ∏ _v : F, ((Fintype.card α : ℝ) + 1) :=
      Finset.prod_le_prod₀ (fun _ _ => realPolynomialMass_nonneg _)
        (fun v _ => booleanAffinePolynomial_mass_le b v t)
    _ = _ := by simp

theorem booleanBlockPolynomial_totalDegree_le {B F α : Type*} [Fintype F] [Fintype α] [DecidableEq α]
    (b : B) (t : Finset α) : (booleanBlockPolynomial (F := F) b t).totalDegree ≤ Fintype.card F := by
  classical
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _v : F, 1 := Finset.sum_le_sum (fun v _ => booleanAffinePolynomial_totalDegree_le b v t)
    _ = _ := by simp

theorem booleanSamplerPolynomial_mass_le {B F α : Type*}
    [Fintype B] [Fintype F] [Fintype α] [DecidableEq α] (c : B → ℝ) (s : Finset α) :
    realPolynomialMass (booleanSamplerPolynomial (F := F) c s) ≤
      (2 : ℝ) ^ s.card * ((∑ b, |c b|) * ((Fintype.card α : ℝ) + 1) ^ Fintype.card F) := by
  classical
  apply booleanCoefficient_mass_le
  intro t _
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ b, |c b| * ((Fintype.card α : ℝ) + 1) ^ Fintype.card F := by
      apply Finset.sum_le_sum
      intro b _
      exact (realPolynomialMass_C_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (booleanBlockPolynomial_mass_le b t) (abs_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem booleanSamplerPolynomial_totalDegree_le {B F α : Type*}
    [Fintype B] [Fintype F] [Fintype α] [DecidableEq α] (c : B → ℝ) (s : Finset α) :
    (booleanSamplerPolynomial (F := F) c s).totalDegree ≤ Fintype.card F := by
  classical
  apply booleanCoefficient_totalDegree_le
  intro t _
  apply MvPolynomial.totalDegree_finsetSum_le
  intro b _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa only [MvPolynomial.totalDegree_C, zero_add] using booleanBlockPolynomial_totalDegree_le b t)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PhysicalSubboxResidueSlice
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def integerBox (T : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun i ↦ Finset.Ico (0 : ℤ) (T i))

@[simp] theorem mem_integerBox (T : ι → ℕ) (x : ι → ℤ) :
    x ∈ integerBox T ↔ ∀ i, 0 ≤ x i ∧ x i < T i := by
  simp [integerBox, Fintype.mem_piFinset]

abbrev BoxAmbient (T : ι → ℕ) := ∀ i, ZMod (4 * T i)

def boxReduction (T : ι → ℕ) : (ι → ℤ) →+ BoxAmbient T where
  toFun x i := x i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem boxReduction_apply (T : ι → ℕ) (x : ι → ℤ) (i : ι) :
    boxReduction T x i = (x i : ZMod (4 * T i)) := rfl

omit [Fintype ι] [DecidableEq ι] in
theorem int_eq_of_zmod_eq_of_bounds {m : ℕ} {a b : ℤ}
    (ha : 0 ≤ a ∧ a < m) (hb : 0 ≤ b ∧ b < m) (he : (a : ZMod m) = (b : ZMod m)) :
    a = b := by
  have hm := (ZMod.intCast_eq_intCast_iff' a b m).mp he
  simpa only [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] using hm

theorem boxReduction_reflectsPairSums (T : ι → ℕ) :
    ReflectsPairSums (boxReduction T) (integerBox T : Set (ι → ℤ)) := by
  intro a ha b hb c hc d hd he
  have ha' := (mem_integerBox T a).mp ha
  have hb' := (mem_integerBox T b).mp hb
  have hc' := (mem_integerBox T c).mp hc
  have hd' := (mem_integerBox T d).mp hd
  funext i
  change a i + b i = c i + d i
  apply int_eq_of_zmod_eq_of_bounds (m := 4 * T i)
  · have h1 := ha' i
    have h2 := hb' i
    constructor <;> push_cast <;> omega
  · have h1 := hc' i
    have h2 := hd' i
    constructor <;> push_cast <;> omega
  · have hi := congrFun he i
    simpa only [Pi.add_apply, boxReduction_apply, Int.cast_add] using hi

theorem boxReduction_injOn (T : ι → ℕ) :
    Set.InjOn (boxReduction T) (integerBox T : Set (ι → ℤ)) :=
  (boxReduction_reflectsPairSums T).injOn

noncomputable def integerBoxCubeEquiv (T : ι → ℕ) (j : ℕ) :
    SupportedCube j (integerBox T : Set (ι → ℤ)) ≃
      SupportedCube j (boxReduction T '' (integerBox T : Set (ι → ℤ))) :=
  supportedCubeEquiv (boxReduction_reflectsPairSums T) j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem integerBox_expect_eq_zmod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) [NeZero N] (f : (ι → ℤ) → ℂ) :
    (𝔼 x ∈ integerBox (fun _ : ι => N), f x) =
      𝔼 t : ι → ZMod N, f (fun i => ((t i).val : ℤ)) := by
  symm
  apply Finset.expect_bij (fun t _ i => ((t i).val : ℤ))
  · intro t _
    rw [mem_integerBox]
    exact fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (t i).val_lt⟩
  · intro t _
    rfl
  · intro t _ u _ h
    funext i
    apply ZMod.val_injective N
    exact_mod_cast congrFun h i
  · intro x hx
    have hx' := (mem_integerBox (fun _ : ι => N) x).mp hx
    refine ⟨(fun i => (x i : ZMod N)), Finset.mem_univ _, ?_⟩
    funext i
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (hx' i).1 (hx' i).2]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem integerBox_subtype_mean_eq_fin {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (F : (X → ℤ) → ℝ) :
    (𝔼 u : ↥(integerBox N), F u.val) =
      (𝔼 u : (∀ i, Fin (N i)), F (fun i => ((u i).val : ℤ))) := by
  classical
  symm
  let lift : (∀ i, Fin (N i)) → ↥(integerBox N) := fun u =>
    ⟨(fun i => ((u i).val : ℤ)), (mem_integerBox N _).mpr (fun i =>
      ⟨by positivity, by exact_mod_cast (u i).isLt⟩)⟩
  apply Finset.expect_nbij lift
  · intro u _
    exact Finset.mem_univ _
  · intro u _
    rfl
  · intro u _ v _ huv
    funext i
    apply Fin.ext
    have h := congrFun (congrArg Subtype.val huv) i
    change ((u i).val : ℤ) = ((v i).val : ℤ) at h
    exact_mod_cast h
  · intro u _
    have hu := (mem_integerBox N u.val).mp u.property
    let v : ∀ i, Fin (N i) := fun i => ⟨(u.val i).toNat, by
      have hi := hu i
      omega⟩
    refine ⟨v, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    funext i
    exact Int.toNat_of_nonneg (hu i).1

end Erdos3

end

section

namespace Erdos3

def integerCyclicMap (N : ℕ) : ℤ →+ ZMod N := Int.castAddHom (ZMod N)

theorem integerInterval_reflectsPairSums (N : ℕ) (a b : ℤ)
    (hdiam : 2 * (b - a - 1) < (N : ℤ)) :
    ReflectsPairSums (integerCyclicMap N) (Finset.Ico a b : Set ℤ) := by
  intro x hx y hy z hz t ht he
  have hx' := Finset.mem_Ico.mp hx
  have hy' := Finset.mem_Ico.mp hy
  have hz' := Finset.mem_Ico.mp hz
  have ht' := Finset.mem_Ico.mp ht
  have hxy : 0 ≤ x + y - 2 * a ∧ x + y - 2 * a < N := by omega
  have hzt : 0 ≤ z + t - 2 * a ∧ z + t - 2 * a < N := by omega
  have he' : ((x + y - 2 * a : ℤ) : ZMod N) = ((z + t - 2 * a : ℤ) : ZMod N) := by
    change (x : ZMod N) + y = (z : ZMod N) + t at he
    push_cast
    exact congrArg (fun v : ZMod N => v - 2 * (a : ZMod N)) he
  have hh := int_eq_of_zmod_eq_of_bounds hxy hzt he'
  omega

theorem integerInterval_image_cyclicInterval (N : ℕ) (a : ℤ) (L : ℕ) :
    (Finset.Ico a (a + L)).image (integerCyclicMap N) = cyclicInterval (a : ZMod N) L := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := Finset.mem_Ico.mp hy
    refine Finset.mem_image.mpr ⟨(y - a).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · omega
    · change (a : ZMod N) + ((y - a).toNat : ZMod N) = (y : ZMod N)
      have he : (((y - a).toNat : ℕ) : ℤ) = y - a := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, he]
      push_cast
      ring
  · intro hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨a + k, Finset.mem_Ico.mpr ?_, ?_⟩
    · have hk' := Finset.mem_range.mp hk
      omega
    · change ((a + k : ℤ) : ZMod N) = (a : ZMod N) + k
      push_cast
      rfl

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def integerBoxCubeCount (T : ι → ℕ) (j : ℕ) : ℕ :=
  Nat.card (SupportedCube j (integerBox T : Set (ι → ℤ)))

noncomputable def integerBoxGowersNorm (T : ι → ℕ) (j : ℕ) (f : (ι → ℤ) → ℂ) : ℝ :=
  finiteSupportGowersNorm j (integerBox T) f

variable (T : ι → ℕ) [∀ i, NeZero (T i)]

theorem integerBox_nonempty : (integerBox T).Nonempty := by
  refine ⟨0, (mem_integerBox T 0).mpr ?_⟩
  intro i
  change 0 ≤ (0 : ℤ) ∧ (0 : ℤ) < T i
  exact ⟨le_rfl, by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (T i))⟩

theorem integerBoxCubeCount_eq_groupCubeCount (j : ℕ) :
    integerBoxCubeCount T j = groupCubeCount j ((integerBox T).image (boxReduction T)) :=
  card_supportedCube_image (boxReduction_reflectsPairSums T) j

theorem integerBoxCubeCount_pos (j : ℕ) : 0 < integerBoxCubeCount T j := by
  rw [integerBoxCubeCount_eq_groupCubeCount]
  exact groupCubeCount_pos j ((integerBox_nonempty T).image (boxReduction T))

theorem integerBoxGowersNorm_one (j : ℕ) :
    integerBoxGowersNorm T j (fun _ ↦ 1) = 1 :=
  finiteSupportGowersNorm_one j (integerBox_nonempty T)

theorem integerBoxGowersNorm_eq_restricted (j : ℕ) (f : (ι → ℤ) → ℂ) :
    integerBoxGowersNorm T (j + 1) f =
      restrictedGowersNorm (j + 1) ((integerBox T).image (boxReduction T))
        (imageExtension (boxReduction T) (integerBox T) f) :=
  finiteSupportGowersNorm_eq_restricted (boxReduction_reflectsPairSums T) j f

theorem integerBoxGowersNorm_ambient_comparison (j : ℕ) (f : (ι → ℤ) → ℂ) :
    gowersNorm (j + 1) (imageExtension (boxReduction T) (integerBox T) f) ^ (2 ^ (j + 1)) =
      ((integerBoxCubeCount T (j + 1) : ℝ) / (Fintype.card (BoxAmbient T) : ℝ) ^ (j + 2)) *
        integerBoxGowersNorm T (j + 1) f ^ (2 ^ (j + 1)) :=
  finiteSupportGowersNorm_ambient_comparison (boxReduction_reflectsPairSums T) j f

theorem integerBoxGowersNorm_add (j : ℕ) (f g : (ι → ℤ) → ℂ) :
    integerBoxGowersNorm T (j + 1) (fun x ↦ f x + g x) ≤
      integerBoxGowersNorm T (j + 1) f + integerBoxGowersNorm T (j + 1) g :=
  finiteSupportGowersNorm_add_of_embedding (boxReduction_reflectsPairSums T) j f g

theorem integerBoxGowersNorm_degree_one (f : (ι → ℤ) → ℂ) :
    integerBoxGowersNorm T 1 f = ‖𝔼 x ∈ integerBox T, f x‖ :=
  finiteSupportGowersNorm_degree_one_of_embedding (boxReduction_reflectsPairSums T)
    (integerBox_nonempty T) f

theorem integerBoxGowersNorm_pow_tsum (j : ℕ) (f : (ι → ℤ) → ℂ) :
    integerBoxGowersNorm T (j + 1) f ^ (2 ^ (j + 1)) =
      (∑' p : (Fin (j + 1) → (ι → ℤ)) × (ι → ℤ),
        mixedCubeProduct (fun _ ↦ restrictTo (integerBox T) f) p.1 p.2).re /
          integerBoxCubeCount T (j + 1) := by
  rw [integerBoxGowersNorm_eq_restricted,
    restrictedGowersNorm_imageExtension_pow (boxReduction_reflectsPairSums T),
    supportedCubeSum_eq_tsum]
  rfl

theorem integerBox_mixed_cauchy_schwarz (j : ℕ)
    (F : (Fin (j + 1) → Bool) → (ι → ℤ) → ℂ) :
    ‖supportedCubeSum (j + 1) (integerBox T : Set (ι → ℤ)) F‖ /
        integerBoxCubeCount T (j + 1) ≤
      ∏ ω, integerBoxGowersNorm T (j + 1) (F ω) :=
  norm_supportedCubeSum_le_of_embedding (boxReduction_reflectsPairSums T) j F

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_integerBox (T : ι → ℕ) : (integerBox T).card = ∏ i, T i := by
  simp [integerBox]

def smallCubeSide (T : ι → ℕ) (j : ℕ) (i : ι) : ℕ := (T i - 1) / (j + 1) + 1

variable (T : ι → ℕ) [∀ i, NeZero (T i)]

theorem small_increments_supported (j : ℕ) (x : ι → ℤ)
    (hx : x ∈ integerBox (smallCubeSide T j)) (ds : Fin j → (ι → ℤ))
    (hds : ∀ k, ds k ∈ integerBox (smallCubeSide T j)) (ω : Fin j → Bool) :
    x + cubeShift ds ω ∈ integerBox T := by
  apply (mem_integerBox T _).mpr
  intro i
  let m := (T i - 1) / (j + 1)
  have hxi : 0 ≤ x i ∧ x i ≤ (m : ℤ) := by
    have h := (mem_integerBox _ _).mp hx i
    change 0 ≤ x i ∧ x i < ((m + 1 : ℕ) : ℤ) at h
    push_cast at h
    omega
  have hdi (k : Fin j) : 0 ≤ ds k i ∧ ds k i ≤ (m : ℤ) := by
    have h := (mem_integerBox _ _).mp (hds k) i
    change 0 ≤ ds k i ∧ ds k i < ((m + 1 : ℕ) : ℤ) at h
    push_cast at h
    omega
  have hlo : 0 ≤ ∑ k, if ω k then ds k i else (0 : ℤ) := by
    apply Finset.sum_nonneg
    intro k hk
    split_ifs
    · exact (hdi k).1
    · exact le_rfl
  have hhi : (∑ k, if ω k then ds k i else (0 : ℤ)) ≤ (j : ℤ) * m := by
    calc
      _ ≤ ∑ _k : Fin j, (m : ℤ) := by
        apply Finset.sum_le_sum
        intro k hk
        split_ifs
        · exact (hdi k).2
        · exact Int.natCast_nonneg _
      _ = _ := by simp
  have hm : ((j : ℤ) + 1) * (m : ℤ) < T i := by
    have hmul := Nat.mul_div_le (T i - 1) (j + 1)
    have hT := Nat.pos_of_ne_zero (NeZero.ne (T i))
    have hlt : (j + 1) * m < T i := hmul.trans_lt (Nat.sub_lt hT (by omega))
    exact_mod_cast hlt
  simp only [Pi.add_apply, cubeShift, Finset.sum_apply, ite_apply, Pi.zero_apply]
  constructor <;> nlinarith [hxi.1, hxi.2]

noncomputable def smallBoxCubeMap (j : ℕ) :
    ((Fin j → integerBox (smallCubeSide T j)) × integerBox (smallCubeSide T j)) →
      SupportedCube j (integerBox T : Set (ι → ℤ)) :=
  fun p ↦ ⟨(fun k ↦ (p.1 k).val, p.2.val),
    small_increments_supported T j p.2.val p.2.property
      (fun k ↦ (p.1 k).val) (fun k ↦ (p.1 k).property)⟩

theorem smallBoxCubeMap_injective (j : ℕ) : Function.Injective (smallBoxCubeMap T j) := by
  intro p q he
  apply Prod.ext
  · funext k
    apply Subtype.ext
    exact congrArg (fun r ↦ r.val.1 k) he
  · apply Subtype.ext
    exact congrArg (fun r ↦ r.val.2) he

theorem small_box_card_pow_le_cubeCount (j : ℕ) :
    (integerBox (smallCubeSide T j)).card ^ (j + 1) ≤ integerBoxCubeCount T j := by
  have h := Nat.card_le_card_of_injective (smallBoxCubeMap T j) (smallBoxCubeMap_injective T j)
  change Nat.card ((Fin j → integerBox (smallCubeSide T j)) × integerBox (smallCubeSide T j)) ≤
    integerBoxCubeCount T j at h
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, Fintype.card_fin, pow_succ] using h

theorem card_integerBox_le_small_box (j : ℕ) :
    (integerBox T).card ≤ (j + 1) ^ Fintype.card ι * (integerBox (smallCubeSide T j)).card := by
  have hi (i : ι) : T i ≤ (j + 1) * smallCubeSide T j i := by
    have h := Nat.lt_mul_div_succ (T i - 1) (Nat.succ_pos j)
    change T i - 1 < (j + 1) * ((T i - 1) / (j + 1) + 1) at h
    have hT := Nat.pos_of_ne_zero (NeZero.ne (T i))
    change T i ≤ (j + 1) * ((T i - 1) / (j + 1) + 1)
    omega
  calc
    _ = ∏ i, T i := card_integerBox T
    _ ≤ ∏ i, (j + 1) * smallCubeSide T j i :=
      Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) (fun i _ ↦ hi i)
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]; simp [card_integerBox]

theorem integerBoxCubeCount_lower (j : ℕ) :
    (integerBox T).card ^ (j + 1) ≤
      (j + 1) ^ (Fintype.card ι * (j + 1)) * integerBoxCubeCount T j := by
  have h := Nat.pow_le_pow_left (card_integerBox_le_small_box T j) (j + 1)
  rw [mul_pow, ← pow_mul] at h
  exact h.trans (Nat.mul_le_mul_left _ (small_box_card_pow_le_cubeCount T j))

omit [∀ i, NeZero (T i)] in
theorem integerBoxCubeCount_upper (j : ℕ) :
    integerBoxCubeCount T j ≤ (integerBox T).card ^ (j + 1) :=
  card_supportedCube_le j (integerBox T)

theorem integerBoxCubeCount_bounds (j : ℕ) :
    ((1 : ℝ) / ((j : ℝ) + 1) ^ (j + 1)) ^ Fintype.card ι *
        ((integerBox T).card : ℝ) ^ (j + 1) ≤ integerBoxCubeCount T j ∧
      (integerBoxCubeCount T j : ℝ) ≤ ((integerBox T).card : ℝ) ^ (j + 1) := by
  constructor
  · have h : ((integerBox T).card : ℝ) ^ (j + 1) ≤
        (((j + 1 : ℕ) : ℝ) ^ (Fintype.card ι * (j + 1))) * integerBoxCubeCount T j := by
      exact_mod_cast integerBoxCubeCount_lower T j
    have he : ((1 : ℝ) / ((j : ℝ) + 1) ^ (j + 1)) ^ Fintype.card ι *
        ((integerBox T).card : ℝ) ^ (j + 1) =
        ((integerBox T).card : ℝ) ^ (j + 1) /
          ((j : ℝ) + 1) ^ (Fintype.card ι * (j + 1)) := by
      rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm (j + 1) (Fintype.card ι)]
      ring
    rw [he]
    apply (div_le_iff₀ (pow_pos (by positivity : 0 < (j : ℝ) + 1) _)).mpr
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using h
  · exact_mod_cast integerBoxCubeCount_upper T j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def integerBoxTestExtension {X : Type*} (N : X → ℕ)
    (test : (X → ℝ) → ℂ) (y : X → ℝ) : ℂ :=
  if ∀ x, 0 ≤ y x ∧ y x < (N x : ℝ) then test y else 0

theorem integerBoxTestExtension_integer {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (test : (X → ℝ) → ℂ) (u : X → ℤ) :
    integerBoxTestExtension N test (fun x => (u x : ℝ)) =
      if u ∈ integerBox N then test (fun x => (u x : ℝ)) else 0 := by
  have hc : (∀ x, 0 ≤ (u x : ℝ) ∧ (u x : ℝ) < (N x : ℝ)) ↔ u ∈ integerBox N := by
    rw [mem_integerBox]
    constructor
    · intro h x
      exact_mod_cast h x
    · intro h x
      exact_mod_cast h x
  simp only [integerBoxTestExtension, hc]

theorem integerBoxTestExtension_norm_le_one {X : Type*} (N : X → ℕ)
    (test : (X → ℝ) → ℂ) (htest : ∀ y, ‖test y‖ ≤ 1) (y : X → ℝ) :
    ‖integerBoxTestExtension N test y‖ ≤ 1 := by
  unfold integerBoxTestExtension
  split_ifs
  · exact htest y
  · simp

theorem integerBoxTestExtension_of_mem {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (test : (X → ℝ) → ℂ) (u : X → ℤ) (hu : u ∈ integerBox N) :
    integerBoxTestExtension N test (fun x => (u x : ℝ)) = test (fun x => (u x : ℝ)) := by
  rw [integerBoxTestExtension_integer, ite_eq_left hu]

theorem integerBoxTestExtension_of_not_mem {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (test : (X → ℝ) → ℂ) (u : X → ℤ) (hu : u ∉ integerBox N) :
    integerBoxTestExtension N test (fun x => (u x : ℝ)) = 0 := by
  rw [integerBoxTestExtension_integer, ite_eq_right hu]

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def translatedIntegerBox (a : ι → ℤ) (T : ι → ℕ) : Finset (ι → ℤ) :=
  translateSupport a (integerBox T)

theorem mem_translatedIntegerBox (a : ι → ℤ) (T : ι → ℕ) (x : ι → ℤ) :
    x ∈ translatedIntegerBox a T ↔ ∀ i, a i ≤ x i ∧ x i < a i + T i := by
  rw [translatedIntegerBox, mem_translateSupport, mem_integerBox]
  apply forall_congr'
  intro i
  change (0 ≤ x i - a i ∧ x i - a i < T i) ↔ _
  omega

variable (T : ι → ℕ) [∀ i, NeZero (T i)]

theorem translatedIntegerBox_nonempty (a : ι → ℤ) : (translatedIntegerBox a T).Nonempty :=
  (integerBox_nonempty T).image (fun x ↦ a + x)

omit [∀ i, NeZero (T i)] in
theorem translatedIntegerBox_reflectsPairSums (a : ι → ℤ) :
    ReflectsPairSums (boxReduction T) (translatedIntegerBox a T : Set (ι → ℤ)) :=
  (boxReduction_reflectsPairSums T).translate a

omit [∀ i, NeZero (T i)] in
theorem translatedIntegerBox_norm_eq (a : ι → ℤ) (j : ℕ) (f : (ι → ℤ) → ℂ) :
    finiteSupportGowersNorm j (translatedIntegerBox a T) f =
      integerBoxGowersNorm T j (fun x ↦ f (a + x)) :=
  finiteSupportGowersNorm_translate j (integerBox T) a f

theorem translatedIntegerBox_norm_degree_one (a : ι → ℤ) (f : (ι → ℤ) → ℂ) :
    finiteSupportGowersNorm 1 (translatedIntegerBox a T) f =
      ‖𝔼 x ∈ translatedIntegerBox a T, f x‖ :=
  finiteSupportGowersNorm_degree_one_of_embedding (translatedIntegerBox_reflectsPairSums T a)
    (translatedIntegerBox_nonempty T a) f

theorem translatedIntegerBox_cubeCount_bounds (a : ι → ℤ) (j : ℕ) :
    ((1 : ℝ) / ((j : ℝ) + 1) ^ (j + 1)) ^ Fintype.card ι *
        ((translatedIntegerBox a T).card : ℝ) ^ (j + 1) ≤
          Nat.card (SupportedCube j (translatedIntegerBox a T : Set (ι → ℤ))) ∧
      (Nat.card (SupportedCube j (translatedIntegerBox a T : Set (ι → ℤ))) : ℝ) ≤
        ((translatedIntegerBox a T).card : ℝ) ^ (j + 1) := by
  simpa only [translatedIntegerBox, card_translateSupport, card_supportedCube_translate,
    integerBoxCubeCount] using integerBoxCubeCount_bounds T j

theorem integerBox_weighted_derivative (a : ι → ℤ) (j : ℕ) (f : (ι → ℤ) → ℂ) :
    (Nat.card (SupportedCube (j + 2) (translatedIntegerBox a T : Set (ι → ℤ))) : ℝ) *
        finiteSupportGowersNorm (j + 2) (translatedIntegerBox a T) f ^ (2 ^ (j + 2)) =
      ∑ h ∈ cubeDifferenceSupport (translatedIntegerBox a T),
        (Nat.card (SupportedCube (j + 1)
          (derivativeSupport (translatedIntegerBox a T) h : Set (ι → ℤ))) : ℝ) *
          finiteSupportGowersNorm (j + 1) (derivativeSupport (translatedIntegerBox a T) h)
            (multiplicativeDerivative f h) ^ (2 ^ (j + 1)) :=
  finiteSupportGowersNorm_derivative_mul_count (translatedIntegerBox_reflectsPairSums T a)
    (translatedIntegerBox_nonempty T a) j f

theorem integerBox_sum_derivative_weights (a : ι → ℤ) (j : ℕ) :
    (∑ h ∈ cubeDifferenceSupport (translatedIntegerBox a T),
      (Nat.card (SupportedCube j (derivativeSupport (translatedIntegerBox a T) h : Set (ι → ℤ))) : ℝ) /
        Nat.card (SupportedCube (j + 1) (translatedIntegerBox a T : Set (ι → ℤ)))) = 1 :=
  sum_supportedCube_weights j (translatedIntegerBox_nonempty T a)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def trimmedIntegerBox (N R : I → ℕ) : Finset (I → ℤ) :=
  (integerBox (fun i => N i - 2 * R i)).image (fun x => (fun i => (R i : ℤ)) + x)

theorem card_trimmedIntegerBox (N R : I → ℕ) :
    (trimmedIntegerBox N R).card = ∏ i, (N i - 2 * R i) := by
  rw [trimmedIntegerBox, Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h),
    card_integerBox]

theorem trimmedIntegerBox_nonempty (N R : I → ℕ) (hR : ∀ i, 2 * R i < N i) :
    (trimmedIntegerBox N R).Nonempty := by
  apply Finset.Nonempty.image
  refine ⟨0, (mem_integerBox _ _).mpr ?_⟩
  intro i
  have h : 0 < N i - 2 * R i := Nat.sub_pos_of_lt (hR i)
  simpa using h

theorem trimmedIntegerBox_add_mem (N R : I → ℕ) (hR : ∀ i, 2 * R i ≤ N i)
    {x : I → ℤ} (hx : x ∈ trimmedIntegerBox N R) (y : I → ℤ)
    (hy : ∀ i, |y i| ≤ (R i : ℤ)) : x + y ∈ integerBox N := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  apply (mem_integerBox N _).mpr
  intro i
  have hi := (mem_integerBox _ _).mp ha i
  have hyi := abs_le.mp (hy i)
  have hRi := hR i
  simp only [Pi.add_apply]
  omega

theorem trimmedIntegerBox_card_deficit (N R : I → ℕ)
    (hN : ∀ i, 0 < N i) (hR : ∀ i, 2 * R i ≤ N i) :
    1 - ((trimmedIntegerBox N R).card : ℝ) / (integerBox N).card ≤
      ∑ i, 2 * (R i : ℝ) / N i := by
  have hNR (i : I) : 0 < (N i : ℝ) := by exact_mod_cast hN i
  have he (i : I) : 2 * (R i : ℝ) / N i ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one (hNR i)).mpr
      exact_mod_cast hR i
  have hi (i : I) : 1 - 2 * (R i : ℝ) / N i = ((N i - 2 * R i : ℕ) : ℝ) / N i := by
    rw [Nat.cast_sub (hR i)]
    push_cast
    field_simp [ne_of_gt (hNR i)]
  have hp := one_sub_sum_le_positive_prod Finset.univ
    (fun i => ((N i - 2 * R i : ℕ) : ℝ) / N i) (fun i => 2 * (R i : ℝ) / N i)
    (fun i _ => by positivity) (fun i _ => he i) (fun i _ => (hi i).le)
  rw [card_trimmedIntegerBox, card_integerBox, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  linarith

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem derivativeSupport_translatedIntegerBox (a : ι → ℤ) (T : ι → ℕ) (h : ι → ℤ) :
    derivativeSupport (translatedIntegerBox a T) h =
      translatedIntegerBox (fun i => a i + max 0 (-h i)) (fun i => ((T i : ℤ) - |h i|).toNat) := by
  ext x
  simp only [derivativeSupport, Finset.mem_filter, mem_translatedIntegerBox, Pi.add_apply,
    ← forall_and]
  apply forall_congr'
  intro i
  by_cases hi : 0 ≤ h i
  · rw [abs_of_nonneg hi, max_eq_left (by omega : -h i ≤ 0)]
    omega
  · rw [abs_of_neg (by omega : h i < 0), max_eq_right (by omega : 0 ≤ -h i)]
    omega

theorem box_overlap_length_pos (a : ι → ℤ) (T : ι → ℕ) {h : ι → ℤ}
    (hh : h ∈ cubeDifferenceSupport (translatedIntegerBox a T)) (i : ι) :
    0 < ((T i : ℤ) - |h i|).toNat := by
  obtain ⟨x, hx⟩ := (mem_cubeDifferenceSupport _ h).mp hh
  obtain ⟨hx, hxh⟩ := Finset.mem_filter.mp hx
  have hx' := (mem_translatedIntegerBox a T x).mp hx i
  have hxh' := (mem_translatedIntegerBox a T (x + h)).mp hxh i
  simp only [Pi.add_apply] at hxh'
  by_cases hi : 0 ≤ h i
  · rw [abs_of_nonneg hi]
    omega
  · rw [abs_of_neg (by omega : h i < 0)]
    omega

theorem box_differenceSupport_subset (a : ι → ℤ) (T : ι → ℕ) :
    cubeDifferenceSupport (translatedIntegerBox a T) ⊆
      translatedIntegerBox (fun i => -(T i : ℤ)) (fun i => 2 * T i) := by
  intro h hh
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
  apply (mem_translatedIntegerBox _ _ _).mpr
  intro i
  have hx' := (mem_translatedIntegerBox a T p.1).mp hx i
  have hy' := (mem_translatedIntegerBox a T p.2).mp hy i
  simp only [Pi.sub_apply, Nat.cast_mul, Nat.cast_ofNat]
  omega

theorem card_box_differenceSupport_le (a : ι → ℤ) (T : ι → ℕ) :
    (cubeDifferenceSupport (translatedIntegerBox a T)).card ≤
      2 ^ Fintype.card ι * (translatedIntegerBox a T).card := by
  apply (Finset.card_le_card (box_differenceSupport_subset a T)).trans_eq
  simp only [translatedIntegerBox, card_translateSupport, card_integerBox,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def translatedIntegerBoxEquivPi {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) :
    ↥(translatedIntegerBox a N) ≃ ∀ i, ↥(Finset.Ico (a i) (a i + N i)) := by
  let e : ↥(translatedIntegerBox a N) ≃
      {x : I → ℤ // ∀ i, x i ∈ Finset.Ico (a i) (a i + N i)} :=
    Equiv.subtypeEquivRight (fun x => by simp only [mem_translatedIntegerBox, Finset.mem_Ico])
  exact e.trans Equiv.subtypePiEquivPi

@[simp] theorem translatedIntegerBoxEquivPi_val {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℤ) (N : I → ℕ) (x : ↥(translatedIntegerBox a N)) (i : I) :
    ((translatedIntegerBoxEquivPi a N x) i).val = x.val i := rfl

noncomputable def integerResidueBoxEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (a b r v : I → ℤ) (hr : ∀ i, 0 < r i) :
    ↥(translatedIntegerBox (fun i => residueIndexLower (a i) (r i) (v i))
      (fun i => residueIndexLength (a i) (b i) (r i) (v i))) ≃ IntegerResidueBox a b r v :=
  (translatedIntegerBoxEquivPi _ _).trans
    (Equiv.piCongrRight fun i => residueIntervalEquiv (a i) (b i) (r i) (v i) (hr i))

@[simp] theorem integerResidueBoxEquiv_val {I : Type*} [Fintype I] [DecidableEq I]
    (a b r v : I → ℤ) (hr : ∀ i, 0 < r i)
    (x : ↥(translatedIntegerBox (fun i => residueIndexLower (a i) (r i) (v i))
      (fun i => residueIndexLength (a i) (b i) (r i) (v i)))) (i : I) :
    ((integerResidueBoxEquiv a b r v hr x) i).val = v i + r i * x.val i := rfl

theorem integerResidueBox_expect {I : Type*} [Fintype I] [DecidableEq I]
    (a b r v : I → ℤ) (hr : ∀ i, 0 < r i) (f : (I → ℤ) → ℂ) :
    (𝔼 x : IntegerResidueBox a b r v, f (fun i => (x i).val)) =
      𝔼 x ∈ translatedIntegerBox (fun i => residueIndexLower (a i) (r i) (v i))
        (fun i => residueIndexLength (a i) (b i) (r i) (v i)), f (fun i => v i + r i * x i) := by
  let B := translatedIntegerBox (fun i => residueIndexLower (a i) (r i) (v i))
    (fun i => residueIndexLength (a i) (b i) (r i) (v i))
  have h := Fintype.expect_equiv (integerResidueBoxEquiv a b r v hr)
    (fun x => f (fun i => v i + r i * x.val i))
    (fun x => f (fun i => (x i).val)) (fun _ => rfl)
  let g : (I → ℤ) → ℂ := fun x => f (fun i => v i + r i * x i)
  have hcoe : (𝔼 x : ↥B, g x.val) = 𝔼 x ∈ B, g x := by
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe,
      Finset.sum_coe_sort]
  exact h.symm.trans hcoe

theorem integerResidueBox_lengths_pos {I : Type*} (a b r v : I → ℤ)
    (hr : ∀ i, 0 < r i) (hbox : Nonempty (IntegerResidueBox a b r v)) :
    ∀ i, 0 < residueIndexLength (a i) (b i) (r i) (v i) := by
  obtain ⟨x⟩ := hbox
  intro i
  rw [residueIndexLength_eq_card (a i) (b i) (r i) (v i) (hr i)]
  exact Finset.card_pos.mpr ⟨(x i).val, (x i).property⟩

end Erdos3

end

section

namespace Erdos3

private noncomputable def physicalResidueCoordinateEquiv
    (lo hi a : ℤ) (M : ℕ) (hM : 0 < M) :
    Fin (residueIndexLength lo hi M a) ≃
      ↥(Finset.filter (fun x => x ≡ a [ZMOD (M : ℤ)]) (Finset.Ico lo hi)) :=
  (integerIntervalEquivFin (residueIndexLower lo M a)
    (residueIndexLength lo hi M a)).symm.trans
      (residueIntervalEquiv lo hi M a (Nat.cast_pos.mpr hM))

private theorem physicalResidueCoordinateEquiv_val
    (lo hi a : ℤ) (M : ℕ) (hM : 0 < M)
    (j : Fin (residueIndexLength lo hi M a)) :
    (physicalResidueCoordinateEquiv lo hi a M hM j).val =
      a + M * (residueIndexLower lo M a + j.val) := rfl

namespace ResidueBoxSlice

variable {X : Type*} (N H : X → ℕ) (lo a : X → ℤ) (M : ℕ)
    (hM : 0 < M) (hbox : PhysicalSubbox (fun _ => 0) N lo H)
    (hne : ∀ i, 0 < residueIndexLength (lo i) (lo i + H i) M (a i))

include hM hbox hne in
private theorem physicalResidue_start_nonneg (i : X) :
    0 ≤ a i + M * residueIndexLower (lo i) M (a i) := by
  have hx := (physicalResidueCoordinateEquiv (lo i) (lo i + H i) (a i) M hM
    ⟨0, hne i⟩).property
  have hlow := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
  rw [physicalResidueCoordinateEquiv_val] at hlow
  have hboxlow := (hbox i).1
  simpa only [Nat.cast_zero, add_zero] using hboxlow.trans hlow

noncomputable def ofPhysicalResidue : ResidueBoxSlice N M where
  start i := (a i + M * residueIndexLower (lo i) M (a i)).toNat
  length i := residueIndexLength (lo i) (lo i + H i) M (a i)
  inside i j hj := by
    have hx := (physicalResidueCoordinateEquiv (lo i) (lo i + H i) (a i) M hM
      ⟨j, hj⟩).property
    have hhigh := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
    rw [physicalResidueCoordinateEquiv_val] at hhigh
    have hboxhigh := (hbox i).2
    have hstart := physicalResidue_start_nonneg N H lo a M hM hbox hne i
    have hlt : ((a i + M * residueIndexLower (lo i) M (a i)).toNat : ℤ) +
        (M : ℤ) * j < N i := by
      rw [Int.toNat_of_nonneg hstart]
      nlinarith
    exact_mod_cast hlt

@[simp] theorem ofPhysicalResidue_length (i : X) :
    (ofPhysicalResidue N H lo a M hM hbox hne).length i =
      residueIndexLength (lo i) (lo i + H i) M (a i) := rfl

@[simp] theorem ofPhysicalResidue_start (i : X) :
    (ofPhysicalResidue N H lo a M hM hbox hne).start i =
      (a i + M * residueIndexLower (lo i) M (a i)).toNat := rfl

theorem ofPhysicalResidue_length_pos (i : X) :
    0 < (ofPhysicalResidue N H lo a M hM hbox hne).length i := hne i

theorem ofPhysicalResidue_point_int
    (j : ∀ i, Fin ((ofPhysicalResidue N H lo a M hM hbox hne).length i)) (i : X) :
    (((ofPhysicalResidue N H lo a M hM hbox hne).point j i).val : ℤ) =
      a i + M * (residueIndexLower (lo i) M (a i) + (j i).val) := by
  change (((a i + M * residueIndexLower (lo i) M (a i)).toNat + M * (j i).val : ℕ) : ℤ) = _
  rw [Nat.cast_add, Nat.cast_mul,
    Int.toNat_of_nonneg (physicalResidue_start_nonneg N H lo a M hM hbox hne i)]
  ring

noncomputable def ofPhysicalResidueEquiv :
    (∀ i, Fin ((ofPhysicalResidue N H lo a M hM hbox hne).length i)) ≃
      IntegerResidueBox lo (fun i => lo i + H i) (fun _ => (M : ℤ)) a :=
  Equiv.piCongrRight fun i =>
    physicalResidueCoordinateEquiv (lo i) (lo i + H i) (a i) M hM

@[simp] theorem ofPhysicalResidueEquiv_val
    (j : ∀ i, Fin ((ofPhysicalResidue N H lo a M hM hbox hne).length i)) (i : X) :
    ((ofPhysicalResidueEquiv N H lo a M hM hbox hne j) i).val =
      (((ofPhysicalResidue N H lo a M hM hbox hne).point j i).val : ℤ) := by
  rw [ofPhysicalResidue_point_int]
  rfl

end ResidueBoxSlice
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerFiberUniformBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def normalizedIntegerColumns (B : Matrix I J ℤ) (T : J → ℝ) (P : I → ℝ) :
    Matrix I J ℝ :=
  Matrix.diagonal (fun i => (P i)⁻¹) * B.map (Int.castRingHom ℝ) * Matrix.diagonal T

theorem normalizedIntegerColumns_mulVec (B : Matrix I J ℤ) (T : J → ℝ) (P : I → ℝ)
    (hT : ∀ j, T j ≠ 0) (y : J → ℤ) :
    normalizedIntegerColumns B T P *ᵥ (fun j => (y j : ℝ) / T j) =
      fun i => ((B *ᵥ y) i : ℝ) / P i := by
  have hc : Matrix.diagonal T *ᵥ (fun j => (y j : ℝ) / T j) = fun j => (y j : ℝ) := by
    funext j
    simp only [Matrix.mulVec_diagonal]
    field_simp [hT j]
  unfold normalizedIntegerColumns
  rw [← Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec]
  funext i
  simp only [Matrix.mulVec_diagonal]
  have hcast : ((B *ᵥ y) i : ℝ) = (B.map (Int.castRingHom ℝ) *ᵥ fun j => (y j : ℝ)) i :=
    (Int.castRingHom ℝ).map_mulVec B y i
  rw [← hcast, div_eq_mul_inv]
  ring

noncomputable def normalizedPivotEquiv (A : Matrix I I ℤ) (hA : A.det ≠ 0)
    (S P : I → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) :
    (I → ℝ) ≃L[ℝ] (I → ℝ) :=
  (matrixSupCLM_inverse_spec (normalizedIntegerPivot A S P)
    (normalizedIntegerPivot_det_ne_zero A hA S P hS hP)).1.choose

theorem normalizedPivotEquiv_coe (A : Matrix I I ℤ) (hA : A.det ≠ 0)
    (S P : I → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) :
    (normalizedPivotEquiv A hA S P hS hP).toContinuousLinearMap =
      matrixSupCLM (normalizedIntegerPivot A S P) :=
  (matrixSupCLM_inverse_spec (normalizedIntegerPivot A S P)
    (normalizedIntegerPivot_det_ne_zero A hA S P hS hP)).1.choose_spec

theorem normalizedPivotEquiv_inverseJacobian (A : Matrix I I ℤ) (hA : A.det ≠ 0)
    (S P : I → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) :
    inverseJacobian (normalizedPivotEquiv A hA S P hS hP) =
      |(normalizedIntegerPivot A S P).det|⁻¹ := by
  rw [inverseJacobian_eq]
  have he := congrArg ContinuousLinearMap.toLinearMap (normalizedPivotEquiv_coe A hA S P hS hP)
  change (normalizedPivotEquiv A hA S P hS hP).toLinearEquiv.toLinearMap =
    (normalizedIntegerPivot A S P).mulVecLin at he
  rw [he, ← Matrix.toLin'_apply', LinearMap.det_toLin']

theorem scaledIntegerFiber_graph (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    (hT : ∀ j, 0 < T j) {x : I → ℤ} {y : J → ℤ} {v : I → ℤ}
    (hxy : A *ᵥ x + B *ᵥ y = v) :
    (fun i => (x i : ℝ) / S i) = (normalizedPivotEquiv A hA S P hS hP).symm
      ((fun i => (v i : ℝ) / P i) -
        matrixSupCLM (normalizedIntegerColumns B T P) (fun j => (y j : ℝ) / T j)) := by
  apply (normalizedPivotEquiv A hA S P hS hP).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (normalizedPivotEquiv A hA S P hS hP).toContinuousLinearMap _ = _
  rw [normalizedPivotEquiv_coe, matrixSupCLM_apply, matrixSupCLM_apply]
  change normalizedIntegerColumns A S P *ᵥ _ = _
  rw [normalizedIntegerColumns_mulVec A S P (fun i => (hS i).ne') x,
    normalizedIntegerColumns_mulVec B T P (fun j => (hT j).ne') y]
  funext i
  have hi := congrFun hxy i
  have hi' : ((A *ᵥ x) i : ℝ) + ((B *ᵥ y) i : ℝ) = v i := by exact_mod_cast hi
  change ((A *ᵥ x) i : ℝ) / P i = (v i : ℝ) / P i - ((B *ᵥ y) i : ℝ) / P i
  rw [← sub_div, ← hi']
  congr 1
  ring

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def scaledIntegerWeight (f : (J → ℝ) × (I → ℝ) → ℝ)
    (S : I → ℝ) (T : J → ℝ) (p : (I → ℤ) × (J → ℤ)) : ℝ :=
  f ((fun j => (p.2 j : ℝ) / T j), (fun i => (p.1 i : ℝ) / S i))

theorem scaledIntegerWeight_eq_slice (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    (hT : ∀ j, 0 < T j) (f : (J → ℝ) × (I → ℝ) → ℝ)
    {p : (I → ℤ) × (J → ℤ)} {v : I → ℤ} (hp : A *ᵥ p.1 + B *ᵥ p.2 = v) :
    scaledIntegerWeight f S T p =
      pivotSliceProfile (normalizedPivotEquiv A hA S P hS hP)
        (matrixSupCLM (normalizedIntegerColumns B T P)) f (fun i => (v i : ℝ) / P i)
        (fun j => (p.2 j : ℝ) / T j) := by
  unfold scaledIntegerWeight pivotSliceProfile
  rw [scaledIntegerFiber_graph A hA B S P T hS hP hT hp]

omit [DecidableEq J] in
theorem integerFiber_free_injective (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) :
    Function.Injective (fun p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v} => p.val.2) := by
  intro p q hpq
  change p.val.2 = q.val.2 at hpq
  apply Subtype.ext
  apply Prod.ext
  · apply Matrix.mulVec_injective_of_det_ne_zero hA
    have he := p.property.trans q.property.symm
    rw [hpq] at he
    exact add_right_cancel he
  · exact hpq

theorem scaledIntegerWeight_fiber_summable (A : Matrix I I ℤ) (hA : A.det ≠ 0)
    (B : Matrix I J ℤ) (v : I → ℤ) (S P : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) {R : ℝ} (hsupport : ∀ p, R < ‖p‖ → f p = 0) :
    Summable (fun p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v} =>
      scaledIntegerWeight f S T p.val) := by
  let g := pivotSliceProfile (normalizedPivotEquiv A hA S P hS hP)
    (matrixSupCLM (normalizedIntegerColumns B T P)) f (fun i => (v i : ℝ) / P i)
  have hg : ∀ y, R < ‖y‖ → g y = 0 :=
    pivotSliceProfile_zero_outside _ _ hsupport _
  have hs : Summable (fun y : J → ℤ => g (fun j => (y j : ℝ) / T j)) := by
    simpa only [zero_add, one_mul] using
      scaledRectangularWeight_summable g (fun _ => 0) T (m := 1) zero_lt_one hT hg
  apply (hs.comp_injective (integerFiber_free_injective A hA B v)).congr
  intro p
  exact (scaledIntegerWeight_eq_slice A hA B S P T hS hP hT f p.property).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Matrix BigOperators NNReal

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

noncomputable def scaledIntegerFiberOutputMass (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (f : (J → ℝ) × (I → ℝ) → ℝ) (v : I → ℤ) : ℝ :=
  ((∏ i, P i) / ((∏ i, S i) * (∏ j, T j))) *
    ∑' p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v}, scaledIntegerWeight f S T p.val

noncomputable def normalizedFiberDensity (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    (f : (J → ℝ) × (I → ℝ) → ℝ) : (I → ℝ) → ℝ :=
  pivotOutputDensity (normalizedPivotEquiv A hA S P hS hP)
    (matrixSupCLM (normalizedIntegerColumns B T P)) f

theorem integerFiber_grid_error (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) (y₀ : J → ℤ) (hy₀ : pivotFreeAdmissible A B v y₀)
    {m : ℤ} (hm : 0 < m) (hdiv : A.det ∣ m)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, (m : ℝ) / T j ≤ δ)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0)
    (r : integerLatticeResidue (pivotFreeLattice A B) m) :
    let e := normalizedPivotEquiv A hA S P hS hP
    let b := matrixSupCLM (normalizedIntegerColumns B T P)
    |((m.natAbs : ℝ) ^ Fintype.card J / (∏ j, T j)) *
      (∑' z : J → ℤ, scaledIntegerWeight f S T
        ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm.ne' hdiv).symm (r, z)).val) -
      ∫ y, pivotSliceProfile e b f (fun i => (v i : ℝ) / P i) y| ≤
      (2 * R + 2) ^ Fintype.card J * ((K * pivotGraphLipschitz e b : ℝ≥0) : ℝ) * δ := by
  let e := normalizedPivotEquiv A hA S P hS hP
  let b := matrixSupCLM (normalizedIntegerColumns B T P)
  let g := pivotSliceProfile e b f (fun i => (v i : ℝ) / P i)
  let c : J → ℝ := fun j => ((y₀ j + r.out.val j : ℤ) : ℝ)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have heq (z : J → ℤ) : scaledIntegerWeight f S T
      ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm.ne' hdiv).symm (r, z)).val =
      g (fun j => (c j + (m : ℝ) * z j) / T j) := by
    rw [scaledIntegerWeight_eq_slice A hA B S P T hS hP hT f
      ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm.ne' hdiv).symm (r, z)).property]
    change g _ = g _
    congr 1
    rw [pivotFiberGridEquiv_free]
    funext j
    simp only [c, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
  have hq := scaledRectangular_quadrature g (pivotSliceProfile_lipschitz e b hf _)
    c T hmR hT hR hδ hδ1 hmesh (pivotSliceProfile_zero_outside e b hsupport _)
  have habs : (m.natAbs : ℝ) = m := by
    rw [Nat.cast_natAbs, abs_of_pos hm]
  simp_rw [heq, habs]
  exact hq

theorem integerFiber_quadrature (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) (hv : v ∈ pivotFullImage A B)
    {m : ℤ} (hm : 0 < m) (hdiv : A.det ∣ m)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, (m : ℝ) / T j ≤ δ)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) :
    let e := normalizedPivotEquiv A hA S P hS hP
    let b := matrixSupCLM (normalizedIntegerColumns B T P)
    |scaledIntegerFiberOutputMass A B S P T f v -
        ((pivotFullImage A B).toAddSubgroup.index : ℝ) *
          normalizedFiberDensity A hA B S P T hS hP f (fun i => (v i : ℝ) / P i)| ≤
      (((pivotFullImage A B).toAddSubgroup.index : ℝ) / |(normalizedIntegerPivot A S P).det|) *
        ((2 * R + 2) ^ Fintype.card J * ((K * pivotGraphLipschitz e b : ℝ≥0) : ℝ) * δ) := by
  obtain ⟨x₀, y₀, hxy⟩ := (pivotFullImage_iff A B v).mp hv
  have hy₀ := (pivotFreeAdmissible_iff A B v y₀).mpr ⟨x₀, hxy⟩
  have ht := pivotFiber_error_of_grid_errors A hA B v y₀ hy₀ hm.ne' hdiv S P T hS hP hT
    (scaledIntegerWeight f S T) (scaledIntegerWeight_fiber_summable A hA B v S P T hS hP hT f hsupport)
    (integerFiber_grid_error A hA B v y₀ hy₀ hm hdiv S P T hS hP hT f hf hR hδ hδ1 hmesh hsupport)
  dsimp only
  unfold scaledIntegerFiberOutputMass normalizedFiberDensity
  rw [pivotOutputDensity_slice_formula, normalizedPivotEquiv_inverseJacobian]
  simpa only [div_eq_mul_inv, mul_assoc] using ht

omit [DecidableEq I] [DecidableEq J] in
theorem scaledIntegerFiberOutputMass_zero_off_image (A : Matrix I I ℤ) (B : Matrix I J ℤ)
    (S P : I → ℝ) (T : J → ℝ) (f : (J → ℝ) × (I → ℝ) → ℝ) (v : I → ℤ)
    (hv : v ∉ pivotFullImage A B) : scaledIntegerFiberOutputMass A B S P T f v = 0 := by
  have hempty : IsEmpty {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v} :=
    ⟨fun p => hv ((pivotFullImage_iff A B v).mpr ⟨p.val.1, p.val.2, p.property⟩)⟩
  simp only [scaledIntegerFiberOutputMass, tsum_empty, mul_zero]

end Erdos3

end

section

namespace Erdos3

open scoped Matrix NNReal

noncomputable def integerFiberErrorConstant (j d : ℕ) (G U V R : ℝ) (K : ℝ≥0) : ℝ :=
  G * (j.factorial * U ^ j) * (2 * R + 2) ^ d * K * max 1 (U * V)

theorem integerFiberErrorConstant_nonneg (j d : ℕ) {G U V R : ℝ} (K : ℝ≥0)
    (hG : 0 ≤ G) (hU : 0 ≤ U) (hR : 0 ≤ R) :
    0 ≤ integerFiberErrorConstant j d G U V R K := by
  unfold integerFiberErrorConstant
  positivity

theorem integerFiber_uniform_quadrature {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (v : I → ℤ) (hv : v ∈ pivotFullImage A B)
    {m : ℤ} (hm : 0 < m) (hdiv : A.det ∣ m)
    (S P : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 < T j)
    (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0} (hf : LipschitzWith K f)
    {R δ G U V : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, (m : ℝ) / T j ≤ δ) (hsupport : ∀ p, R < ‖p‖ → f p = 0)
    (hindex : ((pivotFullImage A B).toAddSubgroup.index : ℝ) ≤ G)
    (hinv : ‖(normalizedPivotEquiv A hA S P hS hP).symm.toContinuousLinearMap‖ ≤ U)
    (hcol : ‖matrixSupCLM (normalizedIntegerColumns B T P)‖ ≤ V) :
    |scaledIntegerFiberOutputMass A B S P T f v -
        ((pivotFullImage A B).toAddSubgroup.index : ℝ) *
          normalizedFiberDensity A hA B S P T hS hP f (fun i => (v i : ℝ) / P i)| ≤
      integerFiberErrorConstant (Fintype.card I) (Fintype.card J) G U V R K * δ := by
  let e := normalizedPivotEquiv A hA S P hS hP
  let b := matrixSupCLM (normalizedIntegerColumns B T P)
  have hU : 0 ≤ U := (norm_nonneg _).trans hinv
  have hG : 0 ≤ G := (Nat.cast_nonneg _).trans hindex
  have hJ := inverseJacobian_le_norm_bound e hinv
  have hgraph := pivotGraphLipschitz_le_norm_bounds e b hinv hcol
  have hJac : |(normalizedIntegerPivot A S P).det|⁻¹ = inverseJacobian e :=
    (normalizedPivotEquiv_inverseJacobian A hA S P hS hP).symm
  have ht := integerFiber_quadrature A hA B v hv hm hdiv S P T hS hP hT f hf
    hR hδ hδ1 hmesh hsupport
  dsimp only at ht
  rw [div_eq_mul_inv, hJac] at ht
  have houter : ((pivotFullImage A B).toAddSubgroup.index : ℝ) * inverseJacobian e ≤
      G * ((Fintype.card I).factorial * U ^ Fintype.card I) :=
    mul_le_mul hindex hJ (inverseJacobian_pos e).le hG
  have hinner : (2 * R + 2) ^ Fintype.card J * ((K * pivotGraphLipschitz e b : ℝ≥0) : ℝ) * δ ≤
      (2 * R + 2) ^ Fintype.card J * ((K : ℝ) * max 1 (U * V)) * δ := by
    apply mul_le_mul_of_nonneg_right _ hδ
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_left hgraph K.coe_nonneg
  calc
    _ ≤ _ := ht
    _ ≤ (G * ((Fintype.card I).factorial * U ^ Fintype.card I)) *
        ((2 * R + 2) ^ Fintype.card J * ((K : ℝ) * max 1 (U * V)) * δ) :=
      mul_le_mul houter hinner (by positivity) (by positivity)
    _ = _ := by unfold integerFiberErrorConstant; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ScalarCubeDomainDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem scalarCubeDomain_volume_pos (α : Type*) [Fintype α] [DecidableEq α] :
    0 < volume (scalarCubeDomain α) :=
  (scalarCubeDomain_isOpen α).measure_pos volume (scalarCubeDomain_nonempty α)

theorem scalarCubeDomain_volume_lt_top (α : Type*) [Fintype α] [DecidableEq α] :
    volume (scalarCubeDomain α) < ⊤ :=
  (measure_mono subset_closure).trans_lt (scalarCubeDomain_isBounded α).isCompact_closure.measure_lt_top

theorem scalarCubeDomain_volumeReal_pos (α : Type*) [Fintype α] [DecidableEq α] :
    0 < volume.real (scalarCubeDomain α) :=
  ENNReal.toReal_pos (scalarCubeDomain_volume_pos α).ne' (scalarCubeDomain_volume_lt_top α).ne

noncomputable def scalarCubeDomainDensity (α : Type*) [Fintype α] [DecidableEq α] : ℝ :=
  (volume.real (scalarCubeDomain α))⁻¹

theorem scalarCubeDomainDensity_pos (α : Type*) [Fintype α] [DecidableEq α] :
    0 < scalarCubeDomainDensity α := inv_pos.mpr (scalarCubeDomain_volumeReal_pos α)

theorem scalarCubeDomainDensity_integrable (α : Type*) [Fintype α] [DecidableEq α] :
    IntegrableOn (fun _ : Option α → ℝ => scalarCubeDomainDensity α) (scalarCubeDomain α) :=
  integrableOn_const (scalarCubeDomain_volume_lt_top α).ne

theorem scalarCubeDomainDensity_mass (α : Type*) [Fintype α] [DecidableEq α] :
    (∫ _ in scalarCubeDomain α, scalarCubeDomainDensity α) = 1 := by
  rw [setIntegral_const, smul_eq_mul, scalarCubeDomainDensity]
  exact mul_inv_cancel₀ (scalarCubeDomain_volumeReal_pos α).ne'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.BooleanAffineInput
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def booleanAffineInput {I α : Type*} [Fintype α] [DecidableEq α]
    (a : Option α → MvPolynomial I ℝ) (t : Finset α) : MvPolynomial I ℝ :=
  ∑ r, MvPolynomial.C (booleanFeature r t : ℝ) * a r

theorem booleanAffineInput_eval {I α : Type*} [Fintype α] [DecidableEq α]
    (a : Option α → MvPolynomial I ℝ) (t : Finset α) (x : I → ℝ) :
    MvPolynomial.eval x (booleanAffineInput a t) =
      ∑ r, (booleanFeature r t : ℝ) * MvPolynomial.eval x (a r) := by
  simp only [booleanAffineInput, map_sum, map_mul, MvPolynomial.eval_C]

theorem booleanAffineInput_mass_le {I α : Type*} [Fintype α] [DecidableEq α]
    (a : Option α → MvPolynomial I ℝ) (t : Finset α) {A : ℝ}
    (ha : ∀ r, realPolynomialMass (a r) ≤ A) :
    realPolynomialMass (booleanAffineInput a t) ≤ ((Fintype.card α : ℝ) + 1) * A := by
  classical
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _r : Option α, A := by
      apply Finset.sum_le_sum
      intro r _
      apply (realPolynomialMass_C_mul_le _ _).trans
      simpa only [one_mul] using mul_le_mul (booleanFeature_abs_le_one r t)
        (ha r) (realPolynomialMass_nonneg _) zero_le_one
    _ = _ := by simp

theorem booleanAffineInput_totalDegree_le {I α : Type*} [Fintype α] [DecidableEq α]
    (a : Option α → MvPolynomial I ℝ) (t : Finset α) {e : ℕ}
    (ha : ∀ r, (a r).totalDegree ≤ e) : (booleanAffineInput a t).totalDegree ≤ e := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro r _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa only [MvPolynomial.totalDegree_C, zero_add] using ha r)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AffinePhaseBias
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem expect_pi_product {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
    (f : ∀ i, κ i → ℂ) :
    (𝔼 x : ∀ i, κ i, ∏ i, f i (x i)) = ∏ i, 𝔼 y : κ i, f i y := by
  classical
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod]

namespace CircleFourier

noncomputable def geometricCharacterMean (N : ℕ) (x : Circle) : ℂ :=
  𝔼 n : Fin N, character ((n : ℕ) • x)

theorem geometricCharacterMean_eq (N : ℕ) (x : Circle) :
    geometricCharacterMean N x = geometricCharacterSum N x / N := by
  rw [geometricCharacterMean, Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    geometricCharacterSum_eq_sum_fin]

theorem norm_geometricCharacterMean_le_one (N : ℕ) (hN : 0 < N) (x : Circle) :
    ‖geometricCharacterMean N x‖ ≤ 1 := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  calc
    ‖geometricCharacterMean N x‖ ≤ 𝔼 n : Fin N, ‖character ((n : ℕ) • x)‖ := RCLike.norm_expect_le (K := ℂ)
    _ = 1 := by simp

theorem integerDistance_le_of_geometric_mean {N : ℕ} (hN : 0 < N) (x : Circle)
    {δ : ℝ} (hδ : 0 < δ) (hbias : δ ≤ ‖geometricCharacterMean N x‖) :
    integerDistance x ≤ 1 / (2 * N * δ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hnorm : ‖geometricCharacterMean N x‖ = ‖geometricCharacterSum N x‖ / N := by
    rw [geometricCharacterMean_eq, norm_div]
    simp
  have hprod := two_mul_integerDistance_mul_norm_geometricCharacterSum_le_one N x
  have hsmall : (N : ℝ) * δ ≤ ‖geometricCharacterSum N x‖ := by
    rw [hnorm, le_div_iff₀ hN'] at hbias
    simpa only [mul_comm] using hbias
  have h := (mul_le_mul_of_nonneg_left hsmall
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (integerDistance_nonneg x))).trans hprod
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N * δ)).mpr
  nlinarith only [h]

noncomputable def linearPhaseMean {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ℕ) (a : ι → Circle) : ℂ :=
  𝔼 t : ∀ i, Fin (T i), character (∑ i, ((t i : ℕ) • a i))

theorem linearPhaseMean_eq_product {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ι → ℕ) (a : ι → Circle) :
    linearPhaseMean T a = ∏ i, geometricCharacterMean (T i) (a i) := by
  simp only [linearPhaseMean, character_fintype_sum, geometricCharacterMean]
  exact expect_pi_product (fun i (n : Fin (T i)) => character ((n : ℕ) • a i))

theorem geometric_mean_norm_ge_of_linear_bias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℕ) (hT : ∀ i, 0 < T i) (a : ι → Circle) {δ : ℝ}
    (hbias : δ ≤ ‖linearPhaseMean T a‖) (i : ι) :
    δ ≤ ‖geometricCharacterMean (T i) (a i)‖ := by
  classical
  rw [linearPhaseMean_eq_product, norm_prod] at hbias
  apply hbias.trans
  have h := Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
    (fun j _ => norm_nonneg (geometricCharacterMean (T j) (a j)))
    (fun j _ _ => norm_geometricCharacterMean_le_one (T j) (hT j) (a j))
  simpa only [Finset.prod_singleton] using h

theorem linear_phase_near_integers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℕ) (hT : ∀ i, 0 < T i) (a : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hbias : δ ≤ ‖linearPhaseMean T (fun i => (a i : Circle))‖) :
    ∀ i, |a i - round (a i)| ≤ 1 / (2 * T i * δ) := by
  intro i
  rw [← integerDistance_coe]
  exact integerDistance_le_of_geometric_mean (hT i) _ hδ
    (geometric_mean_norm_ge_of_linear_bias T hT _ hbias i)

end CircleFourier
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem integerBox_expect_eq_fin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℕ) (f : (ι → ℤ) → ℂ) :
    (𝔼 x ∈ integerBox T, f x) = 𝔼 t : ∀ i, Fin (T i), f (fun i => ((t i : ℕ) : ℤ)) := by
  symm
  apply Finset.expect_bij (fun t _ i => ((t i : ℕ) : ℤ))
  · intro t _
    rw [mem_integerBox]
    exact fun i => ⟨Int.natCast_nonneg _, by exact_mod_cast (t i).isLt⟩
  · intro t _
    rfl
  · intro t _ u _ h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun h i
  · intro x hx
    have hx' := (mem_integerBox T x).mp hx
    let t : ∀ i, Fin (T i) := fun i => ⟨(x i).toNat, by have := hx' i; omega⟩
    refine ⟨t, Finset.mem_univ _, ?_⟩
    funext i
    change ((x i).toNat : ℤ) = x i
    exact Int.toNat_of_nonneg (hx' i).1

namespace CircleFourier

theorem affinePhaseMean_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℕ) (c : ℂ) (a₀ : Circle) (a : ι → Circle) :
    (𝔼 t : ∀ i, Fin (T i), c * character (a₀ + ∑ i, (t i : ℕ) • a i)) =
      c * character a₀ * linearPhaseMean T a := by
  simp only [character_add, ← mul_assoc]
  rw [← Finset.mul_expect]
  rfl

theorem linearPhaseMean_norm_ge_of_affine_bias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℕ) (c : ℂ) (a₀ : Circle) (a : ι → Circle)
    {M δ : ℝ} (hM : 0 < M) (hc : ‖c‖ ≤ M)
    (hbias : δ ≤ ‖𝔼 t : ∀ i, Fin (T i), c * character (a₀ + ∑ i, (t i : ℕ) • a i)‖) :
    δ / M ≤ ‖linearPhaseMean T a‖ := by
  rw [affinePhaseMean_eq, norm_mul, norm_mul, norm_character, mul_one] at hbias
  apply (div_le_iff₀ hM).mpr
  exact hbias.trans ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_eq (mul_comm _ _))

theorem affine_phase_near_integers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℕ) (hT : ∀ i, 0 < T i) (c : ℂ) (a₀ : Circle) (a : ι → ℝ)
    {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) (hc : ‖c‖ ≤ M)
    (hbias : δ ≤ ‖𝔼 t : ∀ i, Fin (T i), c * character (a₀ + ∑ i, (t i : ℕ) • (a i : Circle))‖) :
    ∀ i, |a i - round (a i)| ≤ M / (2 * T i * δ) := by
  have h := linear_phase_near_integers T hT a (div_pos hδ hM)
    (linearPhaseMean_norm_ge_of_affine_bias T c a₀ _ hM hc hbias)
  intro i
  apply (h i).trans_eq
  field_simp

end CircleFourier
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedImageDerivative
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff

theorem integral_unit_test_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

theorem integral_test_difference_le_l1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ∫ x, ‖f x - g x‖ ∂μ := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

theorem bounded_test_comparison_of_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ}
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → (∀ x, ‖g x‖ ≤ 1) →
      |(∫ x, g x ∂μ) - ∫ x, g x ∂ν| ≤ C)
    (f : E → ℝ) (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ C := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, hgc, hgs, hgb, _, herr⟩ := exists_smooth_unit_test_l1 (μ + ν) f hf hbound hε
  have hfμ := integral_unit_test_integrable μ f hf hbound
  have hfν := integral_unit_test_integrable ν f hf hbound
  have hgμ := integral_unit_test_integrable μ g hgc.continuous.measurable hgb
  have hgν := integral_unit_test_integrable ν g hgc.continuous.measurable hgb
  have hμ := integral_test_difference_le_l1 μ f g hfμ hgμ
  have hν := integral_test_difference_le_l1 ν f g hfν hgν
  have hdiffμ : Integrable (fun x => ‖f x - g x‖) μ := (hfμ.sub hgμ).norm
  have hdiffν : Integrable (fun x => ‖f x - g x‖) ν := (hfν.sub hgν).norm
  rw [integral_add_measure hdiffμ hdiffν] at herr
  have hg := h g hgc hgs hgb
  have htri := abs_sub_le (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, f x ∂ν)
  have htri' := abs_sub_le (∫ x, g x ∂μ) (∫ x, g x ∂ν) (∫ x, f x ∂ν)
  rw [abs_sub_comm (∫ x, g x ∂ν) (∫ x, f x ∂ν)] at htri'
  linarith

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem smooth_translated_integral_hasDerivAt (μ : Measure E) [IsFiniteMeasure μ]
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    (hbound : ∀ x, ‖φ x‖ ≤ 1) (z : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ x, φ (x + t • z) ∂μ)
      (∫ x, fderiv ℝ φ (x + t • z) z ∂μ) t := by
  have hdc := hφ.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hdc
  have hline (x : E) (s : ℝ) : HasDerivAt (fun t : ℝ => φ (x + t • z))
      (fderiv ℝ φ (x + s • z) z) s := by
    have hz : HasDerivAt (fun t : ℝ => x + t • z) z s := by
      have h := ((hasDerivAt_id s).smul_const z).const_add x
      simp only [one_smul, id_eq] at h
      exact h
    exact ((hφ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s hz
  have hmeas (s : ℝ) : Measurable (fun x : E => φ (x + s • z)) :=
    hφ.continuous.measurable.comp (measurable_id.add_const _)
  have hderivMeas : AEStronglyMeasurable (fun x : E => fderiv ℝ φ (x + t • z) z) μ :=
    ((hdc.comp (continuous_id.add continuous_const)).clm_apply continuous_const).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (s := Set.univ) (bound := fun _ : E => K * ‖z‖) Filter.univ_mem
    (Filter.Eventually.of_forall (fun s => (hmeas s).aestronglyMeasurable))
    (integral_unit_test_integrable μ _ (hmeas t) (fun x => hbound _)) hderivMeas
    (Filter.Eventually.of_forall (fun x s _ =>
      ((fderiv ℝ φ (x + s • z)).le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg z))))
    (integrable_const _) (Filter.Eventually.of_forall (fun x s _ => hline x s))).2

theorem smooth_translation_bound_of_weak_derivative (μ : Measure E) [IsFiniteMeasure μ]
    (z : E) (D : ℝ)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      |∫ x, fderiv ℝ ψ x z ∂μ| ≤ D)
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, φ (x + z) ∂μ) - ∫ x, φ x ∂μ| ≤ D := by
  have hd (t : ℝ) := smooth_translated_integral_hasDerivAt μ φ hφ hs hbound z t
  have hb (t : ℝ) : ‖∫ x, fderiv ℝ φ (x + t • z) z ∂μ‖ ≤ D := by
    have hc : ContDiff ℝ ∞ (fun x : E => φ (x + t • z)) :=
      hφ.comp (contDiff_id.add contDiff_const)
    have hsupport : HasCompactSupport (fun x : E => φ (x + t • z)) :=
      hs.comp_homeomorph (Homeomorph.addRight (t • z))
    have h := hweak _ hc hsupport (fun x => hbound _)
    simp only [fderiv_comp_add_right] at h
    exact h
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Set.univ) (f := fun t : ℝ => ∫ x, φ (x + t • z) ∂μ)
    (f' := fun t : ℝ => ∫ x, fderiv ℝ φ (x + t • z) z ∂μ)
    (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t) convex_univ
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
  simpa only [one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] using h

theorem translation_bound_of_weak_derivative [FiniteDimensional ℝ E] (μ : Measure E) [IsFiniteMeasure μ]
    (z : E) (D : ℝ)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      |∫ x, fderiv ℝ ψ x z ∂μ| ≤ D)
    (φ : E → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, φ (x + z) ∂μ) - ∫ x, φ x ∂μ| ≤ D := by
  have hm : Measurable (fun x : E => x + z) := measurable_id.add_const z
  have h := bounded_test_comparison_of_smooth (Measure.map (fun x => x + z) μ) μ (C := D)
    (fun ψ hc hs hb => by
      rw [integral_map hm.aemeasurable hc.continuous.aestronglyMeasurable]
      exact smooth_translation_bound_of_weak_derivative μ z D hweak ψ hc hs hb) φ hφ hbound
  rw [integral_map hm.aemeasurable hφ.aestronglyMeasurable] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal

theorem imageTranslationBound_of_smooth_derivative {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → (ι → ℝ)) (hU : Measurable U) (H : ℝ≥0)
    (hweak : ∀ (ψ : (ι → ℝ) → ℝ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, ‖ψ x‖ ≤ 1) → ∀ z,
      |∫ a, fderiv ℝ ψ (U a) z ∂μ| ≤ H * dist z 0) : ImageTranslationBound μ U H := by
  intro φ hφ hbound z
  have h := translation_bound_of_weak_derivative (Measure.map U μ) z ((H : ℝ) * dist z 0)
    (fun ψ hc hs hb => by
      have hm : Measurable (fun x => fderiv ℝ ψ x z) :=
        ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
      rw [integral_map hU.aemeasurable hm.aestronglyMeasurable]
      exact hweak ψ hc hs hb z) φ hφ hbound
  have hm : Measurable (fun x : ι → ℝ => φ (x + z)) :=
    hφ.comp (measurable_id.add_const z)
  rw [integral_map hU.aemeasurable hm.aestronglyMeasurable,
    integral_map hU.aemeasurable hφ.aestronglyMeasurable] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

theorem weighted_image_derivative_identity
    (U : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 1 U) (w : (κ → ℝ) → ℝ)
    (Q : κ → (κ → ℝ) → ℝ) (hQ : ∀ j, ContDiff ℝ 1 (Q j))
    (hs : ∀ j, HasCompactSupport (Q j)) (z : ι → ℝ)
    (hcolumn : ∀ x, fderiv ℝ U x (fun j => Q j x) = w x • z)
    (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ x, w x * fderiv ℝ φ (U x) z) = -∫ x, coordinateDivergence Q x * φ (U x) := by
  have hpoint (x : κ → ℝ) : fderiv ℝ (fun x => φ (U x)) x (fun j => Q j x) =
      w x * fderiv ℝ φ (U x) z := by
    change fderiv ℝ (φ ∘ U) x (fun j => Q j x) = _
    rw [fderiv_comp x (hφ.differentiable (by norm_num) _) (hU.differentiable (by norm_num) _),
      ContinuousLinearMap.comp_apply, hcolumn, map_smul, smul_eq_mul]
  have h := coordinate_vectorField_integration_by_parts Q hQ hs (fun x => φ (U x)) (hφ.comp hU)
  simpa only [hpoint] using h

theorem weighted_image_derivative_bound
    (U : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 1 U)
    (w : (κ → ℝ) → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (Q : κ → (κ → ℝ) → ℝ) (hQ : ∀ j, ContDiff ℝ 1 (Q j))
    (hs : ∀ j, HasCompactSupport (Q j)) (z : ι → ℝ)
    (hcolumn : ∀ x, fderiv ℝ U x (fun j => Q j x) = w x • z)
    {B : ℝ} (hdiv : (∫ x, |coordinateDivergence Q x|) ≤ B)
    (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |∫ x, fderiv ℝ φ (U x) z ∂realDensityMeasure volume w| ≤ B := by
  rw [realDensityMeasure_integral volume w hw hw0,
    weighted_image_derivative_identity U hU w Q hQ hs z hcolumn φ hφ, abs_neg]
  have hi : Integrable (fun x => |coordinateDivergence Q x|) := by
    have hint : Integrable (coordinateDivergence Q) volume :=
      (coordinateDivergence_continuous Q hQ).integrable_of_hasCompactSupport
        (coordinateDivergence_hasCompactSupport Q hs)
    have h := hint.norm
    simp only [Real.norm_eq_abs] at h
    exact h
  have hp (x : κ → ℝ) : ‖coordinateDivergence Q x * φ (U x)‖ ≤ |coordinateDivergence Q x| := by
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)).trans_eq (mul_one _)
  have h := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hp)
  rw [Real.norm_eq_abs] at h
  exact h.trans hdiv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SplitSmoothProductProfile
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def splitInputProfile (f : (J → ℝ) × (I → ℝ) → ℝ) (x : J ⊕ I → ℝ) : ℝ :=
  f ((fun j => x (.inl j)), (fun i => x (.inr i)))

theorem splitCoordinates_norm (x : J ⊕ I → ℝ) :
    ‖((fun j => x (.inl j)), (fun i => x (.inr i)))‖ = ‖x‖ := by
  apply le_antisymm
  · change max ‖fun j => x (.inl j)‖ ‖fun i => x (.inr i)‖ ≤ ‖x‖
    apply max_le
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j => norm_le_pi_norm x (.inl j)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x (.inr i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro k
    cases k with
    | inl j =>
      exact (norm_le_pi_norm (fun j => x (.inl j)) j).trans
        (norm_fst_le ((fun j => x (.inl j)), (fun i => x (.inr i))))
    | inr i =>
      exact (norm_le_pi_norm (fun i => x (.inr i)) i).trans
        (norm_snd_le ((fun j => x (.inl j)), (fun i => x (.inr i))))

theorem splitInputProfile_lipschitz {f : (J → ℝ) × (I → ℝ) → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) : LipschitzWith K (splitInputProfile f) := by
  have hs : LipschitzWith 1 (fun x : J ⊕ I → ℝ =>
      ((fun j => x (.inl j)), (fun i => x (.inr i)))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact (splitCoordinates_norm (x - y)).le
  unfold splitInputProfile
  simpa only [mul_one, Function.comp_def] using hf.comp hs

theorem splitInputProfile_zero_outside {f : (J → ℝ) × (I → ℝ) → ℝ} {R : ℝ}
    (hf : ∀ p, R < ‖p‖ → f p = 0) (x : J ⊕ I → ℝ) (hx : R < ‖x‖) :
    splitInputProfile f x = 0 :=
  hf _ (by rwa [splitCoordinates_norm])

theorem splitInputProfile_integral (f : (J → ℝ) × (I → ℝ) → ℝ) :
    (∫ x, splitInputProfile f x) = ∫ p, f p :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : J ⊕ I => ℝ)).integral_comp
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ I => ℝ)).measurableEmbedding f

omit [Fintype I] [Fintype J] in
theorem splitInputProfile_sample_sum (f : (J → ℝ) × (I → ℝ) → ℝ) (S : I → ℝ) (T : J → ℝ) :
    (∑' z : J ⊕ I → ℤ, splitInputProfile f (fun k => (z k : ℝ) / Sum.elim T S k)) =
      ∑' p : (I → ℤ) × (J → ℤ), scaledIntegerWeight f S T p := by
  let e : (J ⊕ I → ℤ) ≃ (I → ℤ) × (J → ℤ) :=
    (Equiv.sumPiEquivProdPi (fun _ : J ⊕ I => ℤ)).trans (Equiv.prodComm _ _)
  exact e.tsum_eq (scaledIntegerWeight f S T)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

def tensorCutoffWeight {ι : Type*} {E : ι → Type*} [Fintype ι] (w : ∀ i, E i → ℝ) (x : ∀ i, E i) : ℝ :=
  ∏ i, w i (x i)

theorem tensorCutoffWeight_nonneg {ι : Type*} {E : ι → Type*} [Fintype ι]
    (w : ∀ i, E i → ℝ) (hw : ∀ i x, 0 ≤ w i x) (x : ∀ i, E i) :
    0 ≤ tensorCutoffWeight w x := Finset.prod_nonneg (fun i _ => hw i (x i))

theorem tensorCutoffWeight_tsupport {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, TopologicalSpace (E i)]
    (w : ∀ i, E i → ℝ) :
    tsupport (tensorCutoffWeight w) ⊆ {x | ∀ i, x i ∈ tsupport (w i)} := by
  have hc : IsClosed {x : ∀ i, E i | ∀ i, x i ∈ tsupport (w i)} := by
    have he : {x : ∀ i, E i | ∀ i, x i ∈ tsupport (w i)} =
        ⋂ i, (fun x : ∀ i, E i => x i) ⁻¹' tsupport (w i) := by ext; simp
    rw [he]
    exact isClosed_iInter (fun i => (isClosed_tsupport _).preimage (continuous_apply i))
  apply closure_minimal _ hc
  intro x hx i
  apply subset_closure
  change w i (x i) ≠ 0
  intro hz
  exact hx (Finset.prod_eq_zero (Finset.mem_univ i) hz)

theorem tensorCutoffWeight_compact {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, TopologicalSpace (E i)]
    (w : ∀ i, E i → ℝ) (hw : ∀ i, HasCompactSupport (w i)) :
    HasCompactSupport (tensorCutoffWeight w) :=
  (isCompact_pi_infinite hw).of_isClosed_subset (isClosed_tsupport _)
    (tensorCutoffWeight_tsupport w)

theorem tensorCutoffWeight_contDiff {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (w : ∀ i, E i → ℝ) (hw : ∀ i, ContDiff ℝ 1 (w i)) :
    ContDiff ℝ 1 (tensorCutoffWeight w) :=
  contDiff_prod (fun i _ => (hw i).comp
    (ContinuousLinearMap.proj i : (∀ j, E j) →L[ℝ] E i).contDiff)

theorem tensorCutoffWeight_integral {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, MeasureSpace (E i)]
    [∀ i, SigmaFinite (volume : Measure (E i))] (w : ∀ i, E i → ℝ) :
    (∫ x, tensorCutoffWeight w x) = ∏ i, ∫ y, w i y :=
  integral_fintype_prod_volume_eq_prod w

theorem tensorCutoffWeight_abs_mass {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, MeasureSpace (E i)]
    [∀ i, SigmaFinite (volume : Measure (E i))] (w : ∀ i, E i → ℝ) :
    (∫ x, |tensorCutoffWeight w x|) = ∏ i, ∫ y, |w i y| := by
  simp only [tensorCutoffWeight, Finset.abs_prod]
  exact integral_fintype_prod_volume_eq_prod (fun i y => |w i y|)

theorem tensorCutoffWeight_abs_mass_le_one {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, MeasureSpace (E i)]
    [∀ i, SigmaFinite (volume : Measure (E i))] (w : ∀ i, E i → ℝ)
    (hw : ∀ i, (∫ y, |w i y|) ≤ 1) : (∫ x, |tensorCutoffWeight w x|) ≤ 1 := by
  rw [tensorCutoffWeight_abs_mass]
  exact Finset.prod_le_one₀ (fun i _ => integral_nonneg (fun y => abs_nonneg _)) (fun i _ => hw i)

theorem tensorCutoffWeight_mass_loss {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ i, MeasureSpace (E i)]
    [∀ i, SigmaFinite (volume : Measure (E i))] (w : ∀ i, E i → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hm : ∀ i, (∫ y, w i y) ≤ 1)
    (e : ι → ℝ) (he : ∀ i, 1 - e i ≤ ∫ y, w i y) :
    1 - ∑ i, e i ≤ ∫ x, tensorCutoffWeight w x := by
  rw [tensorCutoffWeight_integral]
  have h := product_cutoff_loss_le (fun i => ∫ y, w i y)
    (fun i => ⟨integral_nonneg (hw i), hm i⟩)
  have hs : (∑ i, (1 - ∫ y, w i y)) ≤ ∑ i, e i :=
    Finset.sum_le_sum (fun i _ => by linarith [he i])
  linarith

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def scaledInputWeightSum (f : (J → ℝ) × (I → ℝ) → ℝ)
    (S : I → ℝ) (T : J → ℝ) : ℝ := ∑' p : (I → ℤ) × (J → ℤ), scaledIntegerWeight f S T p

noncomputable def scaledInputMass (f : (J → ℝ) × (I → ℝ) → ℝ)
    (S : I → ℝ) (T : J → ℝ) : ℝ := scaledInputWeightSum f S T / ((∏ i, S i) * (∏ j, T j))

theorem scaledIntegerWeight_summable (f : (J → ℝ) × (I → ℝ) → ℝ) (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) {R : ℝ}
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) : Summable (scaledIntegerWeight f S T) := by
  let e : (J ⊕ I → ℤ) ≃ (I → ℤ) × (J → ℤ) :=
    (Equiv.sumPiEquivProdPi (fun _ : J ⊕ I => ℤ)).trans (Equiv.prodComm _ _)
  have hscale : ∀ k, 0 < Sum.elim T S k := by intro k; cases k <;> simp [hS, hT]
  have h := scaledRectangularWeight_summable (splitInputProfile f) (fun _ => 0)
    (Sum.elim T S) (m := 1) zero_lt_one hscale (splitInputProfile_zero_outside hsupport)
  have heq (z : J ⊕ I → ℤ) : scaledIntegerWeight f S T (e z) =
      splitInputProfile f (fun k => (z k : ℝ) / Sum.elim T S k) := rfl
  have hs : Summable (fun z => scaledIntegerWeight f S T (e z)) := by
    simpa only [heq, zero_add, one_mul] using h
  exact e.summable_iff.mp hs

theorem scaledInputMass_error (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmeshS : ∀ i, 1 / S i ≤ δ) (hmeshT : ∀ j, 1 / T j ≤ δ)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) :
    |scaledInputMass f S T - ∫ p, f p| ≤ (2 * R + 2) ^ (Fintype.card I + Fintype.card J) * K * δ := by
  have hscale : ∀ k, 0 < Sum.elim T S k := by intro k; cases k <;> simp [hS, hT]
  have hmesh : ∀ k, 1 / Sum.elim T S k ≤ δ := by
    intro k
    cases k with
    | inl j => exact hmeshT j
    | inr i => exact hmeshS i
  have h := rectangularLattice_quadrature (splitInputProfile f) (splitInputProfile_lipschitz hf)
    (fun _ => 0) (Sum.elim T S) hscale hR hδ hδ1 hmesh (splitInputProfile_zero_outside hsupport)
  unfold rectangularLatticePoint at h
  simp only [sub_zero, splitInputProfile_sample_sum, splitInputProfile_integral,
    Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.card_sum] at h
  simpa only [scaledInputMass, scaledInputWeightSum, mul_comm (∏ j, T j) (∏ i, S i),
    add_comm (Fintype.card J) (Fintype.card I)] using h

theorem scaledInputMass_nonneg (f : (J → ℝ) × (I → ℝ) → ℝ) (hf : ∀ p, 0 ≤ f p)
    (S : I → ℝ) (T : J → ℝ) (hS : ∀ i, 0 ≤ S i) (hT : ∀ j, 0 ≤ T j) :
    0 ≤ scaledInputMass f S T :=
  div_nonneg (tsum_nonneg (fun _ => hf _))
    (mul_nonneg (Finset.prod_nonneg fun i _ => hS i) (Finset.prod_nonneg fun j _ => hT j))

theorem scaledInputMass_bounds (f : (J → ℝ) × (I → ℝ) → ℝ) {K : ℝ≥0}
    (hf : LipschitzWith K f) (S : I → ℝ) (T : J → ℝ)
    (hS : ∀ i, 0 < S i) (hT : ∀ j, 0 < T j) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmeshS : ∀ i, 1 / S i ≤ δ) (hmeshT : ∀ j, 1 / T j ≤ δ)
    (hsupport : ∀ p, R < ‖p‖ → f p = 0) (hmass : (∫ p, f p) = 1)
    (hsmall : (2 * R + 2) ^ (Fintype.card I + Fintype.card J) * K * δ ≤ 1 / 2) :
    1 / 2 ≤ scaledInputMass f S T ∧ scaledInputMass f S T ≤ 3 / 2 := by
  have h := scaledInputMass_error f hf S T hS hT hR hδ hδ1 hmeshS hmeshT hsupport
  rw [hmass, abs_le] at h
  constructor <;> linarith [h.1, h.2]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {D : Type*} [Fintype D] {I : D → Type*} [∀ d, Fintype (I d)]

noncomputable def sigmaAxisWeight (w : ∀ d, (I d → ℝ) → ℝ) (x : (Σ d, I d) → ℝ) : ℝ :=
  tensorCutoffWeight w (sigmaAxisCoordinates I x)

theorem sigmaAxisWeight_contDiff (w : ∀ d, (I d → ℝ) → ℝ)
    (hw : ∀ d, ContDiff ℝ 1 (w d)) : ContDiff ℝ 1 (sigmaAxisWeight w) :=
  (tensorCutoffWeight_contDiff w hw).comp (sigmaAxisCoordinates I).contDiff

omit [∀ d, Fintype (I d)] in
theorem sigmaAxisWeight_compact (w : ∀ d, (I d → ℝ) → ℝ)
    (hw : ∀ d, HasCompactSupport (w d)) : HasCompactSupport (sigmaAxisWeight w) :=
  (tensorCutoffWeight_compact w hw).comp_homeomorph (sigmaAxisCoordinates I).toHomeomorph

omit [∀ d, Fintype (I d)] in
theorem sigmaAxisWeight_tsupport (w : ∀ d, (I d → ℝ) → ℝ)
    {x : (Σ d, I d) → ℝ} (hx : x ∈ tsupport (sigmaAxisWeight w)) (d : D) :
    sigmaAxisProjection I d x ∈ tsupport (w d) := by
  have he : tsupport (sigmaAxisWeight w) =
      (sigmaAxisCoordinates I) ⁻¹' tsupport (tensorCutoffWeight w) :=
    tsupport_comp_eq_preimage _ (sigmaAxisCoordinates I).toHomeomorph
  rw [he] at hx
  exact tensorCutoffWeight_tsupport w hx d

omit [∀ d, Fintype (I d)] in
theorem sigmaAxisWeight_nonneg (w : ∀ d, (I d → ℝ) → ℝ)
    (hw : ∀ d y, 0 ≤ w d y) (x : (Σ d, I d) → ℝ) : 0 ≤ sigmaAxisWeight w x :=
  tensorCutoffWeight_nonneg w hw _

theorem sigmaAxisWeight_integral (w : ∀ d, (I d → ℝ) → ℝ) :
    (∫ x, sigmaAxisWeight w x) = ∏ d, ∫ y, w d y := by
  calc
    _ = ∫ x, tensorCutoffWeight w x :=
      (sigmaAxisCoordinates_measurePreserving I).integral_comp
        (sigmaAxisCoordinates I).toHomeomorph.toMeasurableEquiv.measurableEmbedding _
    _ = _ := tensorCutoffWeight_integral w

theorem sigmaAxisWeight_abs_mass (w : ∀ d, (I d → ℝ) → ℝ) :
    (∫ x, |sigmaAxisWeight w x|) = ∏ d, ∫ y, |w d y| := by
  have he (x : (Σ d, I d) → ℝ) : |sigmaAxisWeight w x| =
      sigmaAxisWeight (fun d y => |w d y|) x := by
    simp only [sigmaAxisWeight, tensorCutoffWeight, Finset.abs_prod]
  simp_rw [he]
  exact sigmaAxisWeight_integral _

theorem sigmaAxisWeight_abs_mass_le_one (w : ∀ d, (I d → ℝ) → ℝ)
    (hm : ∀ d, (∫ y, |w d y|) ≤ 1) : (∫ x, |sigmaAxisWeight w x|) ≤ 1 := by
  rw [sigmaAxisWeight_abs_mass]
  exact Finset.prod_le_one₀ (fun d _ => integral_nonneg (fun _ => abs_nonneg _)) (fun d _ => hm d)

theorem sigmaAxisWeight_mass_loss (w : ∀ d, (I d → ℝ) → ℝ)
    (hw : ∀ d y, 0 ≤ w d y) (hm : ∀ d, (∫ y, w d y) ≤ 1)
    (e : D → ℝ) (he : ∀ d, 1 - e d ≤ ∫ y, w d y) :
    1 - ∑ d, e d ≤ ∫ x, sigmaAxisWeight w x := by
  rw [sigmaAxisWeight_integral, ← tensorCutoffWeight_integral w]
  exact tensorCutoffWeight_mass_loss w hw hm e he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

noncomputable def smoothProductProfile (I : Type*) [Fintype I] (x : I → ℝ) : ℝ :=
  ∏ i, smoothProbabilityProfile (x i)

theorem smoothProductProfile_eq_cutoff (I : Type*) [Fintype I] :
    smoothProductProfile I = coordinateBoxCutoff smoothProbabilityProfile 1 := by
  funext x
  simp [smoothProductProfile, coordinateBoxCutoff]

theorem smoothProductProfile_contDiff (I : Type*) [Fintype I] :
    ContDiff ℝ ∞ (smoothProductProfile I) := by
  rw [smoothProductProfile_eq_cutoff]
  exact contDiff_coordinateBoxCutoff _ smoothProbabilityProfile_contDiff 1

theorem smoothProductProfile_compact (I : Type*) [Fintype I] :
    HasCompactSupport (smoothProductProfile I) := by
  rw [smoothProductProfile_eq_cutoff]
  exact hasCompactSupport_coordinateBoxCutoff _ smoothProbabilityProfile_zero zero_lt_one

theorem smoothProductProfile_range (I : Type*) [Fintype I] (x : I → ℝ) :
    0 ≤ smoothProductProfile I x ∧ smoothProductProfile I x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (smoothProbabilityProfile_range (x i)).1),
    Finset.prod_le_one₀ (fun i _ => (smoothProbabilityProfile_range (x i)).1)
      (fun i _ => (smoothProbabilityProfile_range (x i)).2)⟩

theorem smoothProductProfile_norm_le (I : Type*) [Fintype I] (x : I → ℝ) :
    ‖smoothProductProfile I x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (smoothProductProfile_range I x).1]
  exact (smoothProductProfile_range I x).2

theorem smoothProductProfile_zero_outside (I : Type*) [Fintype I]
    (x : I → ℝ) (hx : 1 < ‖x‖) : smoothProductProfile I x = 0 := by
  classical
  by_contra hn
  apply (not_le_of_gt hx)
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  by_contra! hi
  exact hn (Finset.prod_eq_zero (Finset.mem_univ i)
    (smoothProbabilityProfile_zero_outside (x i) hi))

theorem smoothProductProfile_integral (I : Type*) [Fintype I] :
    (∫ x, smoothProductProfile I x) = 1 := by
  change (∫ x, tensorCutoffWeight (fun _ : I => smoothProbabilityProfile) x) = 1
  rw [tensorCutoffWeight_integral]
  simp only [smoothProbabilityProfile_integral, Finset.prod_const_one]

theorem smoothProductProfile_lipschitz (I : Type*) [Fintype I] :
    LipschitzWith (Fintype.card I * probabilityProfileLipschitz) (smoothProductProfile I) := by
  rw [smoothProductProfile_eq_cutoff]
  simpa only [div_one, NNReal.coe_one] using
    lipschitz_coordinateBoxCutoff smoothProbabilityProfile probabilityProfileLipschitz 1
      zero_lt_one smoothProbabilityProfile_range smoothProbabilityProfile_lipschitz

theorem smoothProductProfile_equiv {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (x : J → ℝ) : smoothProductProfile I (x ∘ e) = smoothProductProfile J x := by
  exact Equiv.prod_comp e (fun j => smoothProbabilityProfile (x j))

theorem smoothProductProfile_sum (I J : Type*) [Fintype I] [Fintype J]
    (x : I → ℝ) (y : J → ℝ) :
    smoothProductProfile (I ⊕ J) (Sum.elim x y) =
      smoothProductProfile I x * smoothProductProfile J y := by
  simp [smoothProductProfile, Fintype.prod_sum_type]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem tensorCutoffWeight_update {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    (w : ∀ i, E i → ℝ) (i : ι) (g : E i → ℝ) (x : ∀ i, E i) :
    tensorCutoffWeight (Function.update w i g) x =
      g (x i) * ∏ j ∈ Finset.univ.erase i, w j (x j) := by
  unfold tensorCutoffWeight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem tensorCutoffWeight_fderiv_single {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (w : ∀ i, E i → ℝ) (hw : ∀ j, ContDiff ℝ 1 (w j)) (x : ∀ i, E i) (i : ι) (v : E i) :
    fderiv ℝ (tensorCutoffWeight w) x (Pi.single i v) =
      (∏ j ∈ Finset.univ.erase i, w j (x j)) * fderiv ℝ (w i) (x i) v := by
  have hd (j : ι) : HasFDerivAt (fun y : ∀ i, E i => w j (y j))
      ((fderiv ℝ (w j) (x j)).comp (ContinuousLinearMap.proj j)) x :=
    ((hw j).differentiable one_ne_zero (x j)).hasFDerivAt.comp x (hasFDerivAt_apply j x)
  have h := HasFDerivAt.finsetProd (u := Finset.univ) (fun j _ => hd j)
  change fderiv ℝ (fun y : ∀ i, E i => ∏ j, w j (y j)) x (Pi.single i v) = _
  rw [h.fderiv, sum_apply]
  rw [Finset.sum_eq_single i]
  · simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, smul_eq_mul]
  · intro j _ hji
    simp [smul_apply, ContinuousLinearMap.comp_apply, hji]
  · simp

theorem tensorCutoffWeight_derivative_integral {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasureSpace (E i)]
    [∀ i, SigmaFinite (volume : Measure (E i))]
    (w : ∀ i, E i → ℝ) (hw : ∀ j, ContDiff ℝ 1 (w j)) (i : ι) (v : E i) :
    (∫ x, |fderiv ℝ (tensorCutoffWeight w) x (Pi.single i v)|) =
      (∫ y, |fderiv ℝ (w i) y v|) * ∏ j ∈ Finset.univ.erase i, ∫ y, |w j y| := by
  let a : ∀ i, E i → ℝ := fun j y => |w j y|
  let g : E i → ℝ := fun y => |fderiv ℝ (w i) y v|
  have he (x : ∀ i, E i) :
      |fderiv ℝ (tensorCutoffWeight w) x (Pi.single i v)| =
        tensorCutoffWeight (Function.update a i g) x := by
    rw [tensorCutoffWeight_fderiv_single w hw, tensorCutoffWeight_update,
      abs_mul, Finset.abs_prod]
    exact mul_comm _ _
  simp_rw [he]
  rw [tensorCutoffWeight_integral, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem tensorCutoffWeight_derivative_le {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasureSpace (E i)]
    [∀ i, SigmaFinite (volume : Measure (E i))]
    (w : ∀ i, E i → ℝ) (hw : ∀ j, ContDiff ℝ 1 (w j))
    (hm : ∀ j, (∫ y, |w j y|) ≤ 1) (i : ι) (v : E i) :
    (∫ x, |fderiv ℝ (tensorCutoffWeight w) x (Pi.single i v)|) ≤
      ∫ y, |fderiv ℝ (w i) y v| := by
  rw [tensorCutoffWeight_derivative_integral w hw]
  exact mul_le_of_le_one_right (integral_nonneg (fun _ => abs_nonneg _))
    (Finset.prod_le_one₀ (fun j _ => integral_nonneg (fun y => abs_nonneg _)) (fun j _ => hm j))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

noncomputable def splitSmoothProductProfile (J I : Type*) [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) : ℝ :=
  smoothProductProfile J p.1 * smoothProductProfile I p.2

theorem splitSmoothProductProfile_range (J I : Type*) [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) :
    0 ≤ splitSmoothProductProfile J I p ∧ splitSmoothProductProfile J I p ≤ 1 := by
  have hJ := smoothProductProfile_range J p.1
  have hI := smoothProductProfile_range I p.2
  exact ⟨mul_nonneg hJ.1 hI.1, (mul_le_mul hJ.2 hI.2 hI.1 zero_le_one).trans_eq (one_mul 1)⟩

theorem splitSmoothProductProfile_integrable (J I : Type*) [Fintype J] [Fintype I] :
    Integrable (splitSmoothProductProfile J I) :=
  binaryDensity_integrable
    ((smoothProductProfile_contDiff J).continuous.integrable_of_hasCompactSupport (smoothProductProfile_compact J))
    ((smoothProductProfile_contDiff I).continuous.integrable_of_hasCompactSupport (smoothProductProfile_compact I))

theorem splitSmoothProductProfile_integral (J I : Type*) [Fintype J] [Fintype I] :
    (∫ p, splitSmoothProductProfile J I p) = 1 := by
  change (∫ p, binaryDensity (smoothProductProfile J) (smoothProductProfile I) p ∂volume.prod volume) = 1
  rw [binaryDensity_mass, smoothProductProfile_integral, smoothProductProfile_integral, one_mul]

theorem splitSmoothProductProfile_lipschitz (J I : Type*) [Fintype J] [Fintype I] :
    LipschitzWith (((Fintype.card J + Fintype.card I : ℕ) : ℝ≥0) * probabilityProfileLipschitz)
      (splitSmoothProductProfile J I) := by
  have h := binaryDensity_lipschitz (smoothProductProfile J) (smoothProductProfile I) 1 1
    (Fintype.card J * probabilityProfileLipschitz) (Fintype.card I * probabilityProfileLipschitz)
    (smoothProductProfile_range J) (smoothProductProfile_range I)
    (smoothProductProfile_lipschitz J) (smoothProductProfile_lipschitz I)
  have he : binaryDensity (smoothProductProfile J) (smoothProductProfile I) =
      splitSmoothProductProfile J I := by funext p; rfl
  rw [← he]
  simpa only [one_mul, Nat.cast_add, add_mul] using h

theorem splitSmoothProductProfile_zero_outside (J I : Type*) [Fintype J] [Fintype I]
    (p : (J → ℝ) × (I → ℝ)) (hp : 1 < ‖p‖) : splitSmoothProductProfile J I p = 0 := by
  change 1 < max ‖p.1‖ ‖p.2‖ at hp
  rcases lt_max_iff.mp hp with h | h
  · exact mul_eq_zero_of_left (smoothProductProfile_zero_outside J p.1 h) _
  · exact mul_eq_zero_of_right _ (smoothProductProfile_zero_outside I p.2 h)

theorem splitSmoothProductProfile_join (J I : Type*) [Fintype J] [Fintype I] :
    splitInputProfile (splitSmoothProductProfile J I) = smoothProductProfile (J ⊕ I) := by
  funext x
  simp [splitInputProfile, splitSmoothProductProfile, smoothProductProfile, Fintype.prod_sum_type]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ScalarCubeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def scalarCubeJoin {α : Type*} (z : (α → ℝ) × ℝ) : Option α → ℝ :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option α => ℝ)).symm z

theorem scalarCubeJoin_none {α : Type*} (z : (α → ℝ) × ℝ) : scalarCubeJoin z none = z.2 := rfl

theorem scalarCubeJoin_some {α : Type*} (z : (α → ℝ) × ℝ) (i : α) :
    scalarCubeJoin z (some i) = z.1 i := rfl

theorem scalarCubeJoin_measurable (α : Type*) : Measurable (@scalarCubeJoin α) :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option α => ℝ)).symm.measurable

theorem scalarCubeJoin_measurePreserving (α : Type*) [Fintype α] :
    MeasurePreserving (@scalarCubeJoin α) volume volume := by
  refine ⟨scalarCubeJoin_measurable α, ?_⟩
  exact Measure.pi_map_piOptionEquivProd (fun _ : Option α => (volume : Measure ℝ))

theorem scalarCubeJoin_value {α : Type*} [Fintype α] [DecidableEq α]
    (z : (α → ℝ) × ℝ) (t : Finset α) :
    scalarCubeValue (scalarCubeJoin z) t = z.2 + ∑ i ∈ t, z.1 i := by
  simp [scalarCubeValue, Fintype.sum_option, booleanFeature, scalarCubeJoin_none,
    scalarCubeJoin_some, ite_mul]

theorem scalarCubeJoin_face {α : Type*} [Fintype α] [DecidableEq α]
    (z : (α → ℝ) × ℝ) (i : Bool × Finset α) :
    scalarCubeFace i (scalarCubeJoin z) =
      if i.1 then 1 - (z.2 + ∑ k ∈ i.2, z.1 k) else z.2 + ∑ k ∈ i.2, z.1 k := by
  simp only [scalarCubeFace, scalarCubeJoin_value]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def booleanCoefficientTail {T K I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (coefficient : T → MvPolynomial I ℝ)
    (exponent : T → K →₀ ℕ) (input : K → Option α → MvPolynomial I ℝ)
    (s : Finset α) : MvPolynomial I ℝ :=
  booleanCoefficient (fun t => ∑ n ∈ terms,
    coefficient n * polynomialMonomial (fun k => booleanAffineInput (input k) t) (exponent n)) s

theorem booleanCoefficientTail_eval {T K I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (coefficient : T → MvPolynomial I ℝ)
    (exponent : T → K →₀ ℕ) (input : K → Option α → MvPolynomial I ℝ)
    (s : Finset α) (x : I → ℝ) :
    MvPolynomial.eval x (booleanCoefficientTail terms coefficient exponent input s) =
      booleanCoefficient (fun t => ∑ n ∈ terms, MvPolynomial.eval x (coefficient n) *
        ∏ k ∈ (exponent n).support,
          (∑ r, (booleanFeature r t : ℝ) * MvPolynomial.eval x (input k r)) ^ exponent n k) s := by
  simp only [booleanCoefficientTail, booleanCoefficient_map, map_sum, map_mul,
    polynomialMonomial_eval, booleanAffineInput_eval]

theorem booleanCoefficientTail_mass_le {T K I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (coefficient : T → MvPolynomial I ℝ)
    (exponent : T → K →₀ ℕ) (input : K → Option α → MvPolynomial I ℝ)
    (s : Finset α) {h : ℕ} (hdegree : ∀ n ∈ terms, (exponent n).sum (fun _ d => d) ≤ h)
    {A : ℝ} (hbase : 1 ≤ ((Fintype.card α : ℝ) + 1) * A)
    (hinput : ∀ k r, realPolynomialMass (input k r) ≤ A) :
    realPolynomialMass (booleanCoefficientTail terms coefficient exponent input s) ≤
      (2 : ℝ) ^ s.card * ((∑ n ∈ terms, realPolynomialMass (coefficient n)) *
        (((Fintype.card α : ℝ) + 1) * A) ^ h) := by
  classical
  apply booleanCoefficient_mass_le
  intro t _
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ terms, realPolynomialMass (coefficient n) *
        (((Fintype.card α : ℝ) + 1) * A) ^ h := by
      apply Finset.sum_le_sum
      intro n hn
      apply (realPolynomialMass_mul_le _ _).trans
      apply mul_le_mul_of_nonneg_left _ (realPolynomialMass_nonneg _)
      exact (polynomialMonomial_mass_le _ _
        (fun k _ => booleanAffineInput_mass_le _ _ (hinput k))).trans
          (pow_le_pow_right₀ hbase (hdegree n hn))
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem booleanCoefficientTail_totalDegree_le {T K I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (coefficient : T → MvPolynomial I ℝ)
    (exponent : T → K →₀ ℕ) (input : K → Option α → MvPolynomial I ℝ)
    (s : Finset α) {h e δ : ℕ}
    (hdegree : ∀ n ∈ terms, (exponent n).sum (fun _ d => d) ≤ h)
    (hcoefficient : ∀ n ∈ terms, (coefficient n).totalDegree ≤ δ)
    (hinput : ∀ k r, (input k r).totalDegree ≤ e) :
    (booleanCoefficientTail terms coefficient exponent input s).totalDegree ≤ δ + h * e := by
  classical
  apply booleanCoefficient_totalDegree_le
  intro t _
  apply MvPolynomial.totalDegree_finsetSum_le
  intro n hn
  apply (MvPolynomial.totalDegree_mul _ _).trans
  apply Nat.add_le_add (hcoefficient n hn)
  exact (polynomialMonomial_totalDegree_le _ _
    (fun k _ => booleanAffineInput_totalDegree_le _ _ (hinput k))).trans
      (Nat.mul_le_mul_right _ (hdegree n hn))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def booleanJetColumnPolynomial {K P α : Type*} [Fintype α] [DecidableEq α]
    (e : K →₀ ℕ) (input : K → Option α → MvPolynomial P ℝ) (s : Finset α) : MvPolynomial P ℝ :=
  booleanCoefficient (fun t => polynomialMonomial (fun k => booleanAffineInput (input k) t) e) s

theorem booleanJetColumnPolynomial_eval {K P α : Type*} [Fintype α] [DecidableEq α]
    (e : K →₀ ℕ) (input : K → Option α → MvPolynomial P ℝ) (s : Finset α) (x : P → ℝ) :
    MvPolynomial.eval x (booleanJetColumnPolynomial e input s) =
      booleanCoefficient (fun t => ∏ k ∈ e.support,
        (∑ r, (booleanFeature r t : ℝ) * MvPolynomial.eval x (input k r)) ^ e k) s := by
  simp only [booleanJetColumnPolynomial, booleanCoefficient_map, polynomialMonomial_eval, booleanAffineInput_eval]

theorem booleanJetColumnPolynomial_mass_le {K P α : Type*} [Fintype α] [DecidableEq α]
    (e : K →₀ ℕ) (input : K → Option α → MvPolynomial P ℝ) (s : Finset α)
    {d : ℕ} (hd : e.sum (fun _ n => n) ≤ d) {A : ℝ}
    (hA : 1 ≤ ((Fintype.card α : ℝ)+1)*A) (hi : ∀ k r, realPolynomialMass (input k r) ≤ A) :
    realPolynomialMass (booleanJetColumnPolynomial e input s) ≤
      2^s.card * (((Fintype.card α : ℝ)+1)*A)^d := by
  apply booleanCoefficient_mass_le
  intro t _
  exact (polynomialMonomial_mass_le _ _ (fun k _ => booleanAffineInput_mass_le _ _ (hi k))).trans
    (pow_le_pow_right₀ hA hd)

theorem booleanJetColumnPolynomial_degree_le {K P α : Type*} [Fintype α] [DecidableEq α]
    (e : K →₀ ℕ) (input : K → Option α → MvPolynomial P ℝ) (s : Finset α)
    {d a : ℕ} (hd : e.sum (fun _ n => n) ≤ d) (hi : ∀ k r, (input k r).totalDegree ≤ a) :
    (booleanJetColumnPolynomial e input s).totalDegree ≤ d*a := by
  apply booleanCoefficient_totalDegree_le
  intro t _
  exact (polynomialMonomial_totalDegree_le _ _ (fun k _ => booleanAffineInput_totalDegree_le _ _ (hi k))).trans
    (Nat.mul_le_mul_right a hd)

theorem booleanJetColumns_apply_coefficients {K P α O J : Type*} [Fintype α] [DecidableEq α]
    [Fintype O] [Fintype J] (e : J → K →₀ ℕ) (input : K → Option α → MvPolynomial P ℝ)
    (rows : O → Finset α) (x : P → ℝ) (c : J → ℝ) (o : O) :
    polynomialColumns (fun o j => booleanJetColumnPolynomial (e j) input (rows o)) x c o =
      booleanCoefficient (fun t => ∑ j, c j * ∏ k ∈ (e j).support,
        (∑ r, (booleanFeature r t : ℝ) * MvPolynomial.eval x (input k r)) ^ e j k) (rows o) := by
  simp only [booleanCoefficient_sum, booleanCoefficient_const_mul]
  change (∑ j, MvPolynomial.eval x (booleanJetColumnPolynomial (e j) input (rows o)) * c j) = _
  apply Finset.sum_congr rfl
  intro j _
  rw [booleanJetColumnPolynomial_eval, mul_comm]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem polynomialParameterPoint_some {Z I : Type*} (t : ℝ) (z : Z → ℝ) (x : I → ℝ)
    (j : Z ⊕ I) : polynomialParameterPoint t z x (some j) = Sum.elim z x j := by
  cases j <;> rfl

noncomputable def normalizedCoefficientTail {T K Z I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (weight : T → ℝ) (exponent : T → K →₀ ℕ)
    (coefficientIndex : T → Z) (inputIndex : K → Option α → Z ⊕ I) (s : Finset α) :
    MvPolynomial (PolynomialParameter Z I) ℝ :=
  booleanCoefficientTail terms
    (fun n => MvPolynomial.C (weight n) * MvPolynomial.X (some (.inl (coefficientIndex n))))
    exponent (fun k r => MvPolynomial.X (some (inputIndex k r))) s

noncomputable def normalizedCoefficientTailValue {T K Z I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (weight : T → ℝ) (exponent : T → K →₀ ℕ)
    (coefficientIndex : T → Z) (inputIndex : K → Option α → Z ⊕ I)
    (z : Z → ℝ) (x : I → ℝ) (s : Finset α) : ℝ :=
  booleanCoefficient (fun t => ∑ n ∈ terms, (weight n * z (coefficientIndex n)) *
    ∏ k ∈ (exponent n).support,
      (∑ r, (booleanFeature r t : ℝ) * Sum.elim z x (inputIndex k r)) ^ exponent n k) s

theorem normalizedCoefficientTail_eval {T K Z I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (weight : T → ℝ) (exponent : T → K →₀ ℕ)
    (coefficientIndex : T → Z) (inputIndex : K → Option α → Z ⊕ I)
    (t : ℝ) (z : Z → ℝ) (x : I → ℝ) (s : Finset α) :
    MvPolynomial.eval (polynomialParameterPoint t z x)
        (normalizedCoefficientTail terms weight exponent coefficientIndex inputIndex s) =
      normalizedCoefficientTailValue terms weight exponent coefficientIndex inputIndex z x s := by
  simp only [normalizedCoefficientTail, normalizedCoefficientTailValue, booleanCoefficientTail_eval,
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, polynomialParameterPoint_some, Sum.elim_inl]

theorem normalizedCoefficientTail_mass_le {T K Z I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (weight : T → ℝ) (exponent : T → K →₀ ℕ)
    (coefficientIndex : T → Z) (inputIndex : K → Option α → Z ⊕ I) (s : Finset α)
    {h : ℕ} (hdegree : ∀ n ∈ terms, (exponent n).sum (fun _ d => d) ≤ h) :
    realPolynomialMass (normalizedCoefficientTail terms weight exponent coefficientIndex inputIndex s) ≤
      (2 : ℝ) ^ s.card * ((∑ n ∈ terms, |weight n|) * ((Fintype.card α : ℝ) + 1) ^ h) := by
  classical
  have he := booleanCoefficientTail_mass_le terms
    (fun n => MvPolynomial.C (weight n) * MvPolynomial.X (some (.inl (coefficientIndex n))))
    exponent (fun k r => MvPolynomial.X (some (inputIndex k r))) s hdegree
    (A := 1) (by simp) (fun k r => (realPolynomialMass_X _).le)
  simp only [mul_one] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro n _
  simpa only [realPolynomialMass_X, mul_one] using realPolynomialMass_C_mul_le (weight n)
    (MvPolynomial.X (some (.inl (coefficientIndex n))) : MvPolynomial (PolynomialParameter Z I) ℝ)

theorem normalizedCoefficientTail_totalDegree_le {T K Z I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (weight : T → ℝ) (exponent : T → K →₀ ℕ)
    (coefficientIndex : T → Z) (inputIndex : K → Option α → Z ⊕ I) (s : Finset α)
    {h : ℕ} (hdegree : ∀ n ∈ terms, (exponent n).sum (fun _ d => d) ≤ h) :
    (normalizedCoefficientTail terms weight exponent coefficientIndex inputIndex s).totalDegree ≤ h + 1 := by
  have he := booleanCoefficientTail_totalDegree_le terms
    (fun n => MvPolynomial.C (weight n) * MvPolynomial.X (some (.inl (coefficientIndex n))))
    exponent (fun k r => MvPolynomial.X (some (inputIndex k r))) s hdegree
    (δ := 1) (e := 1)
    (fun n _ => (MvPolynomial.totalDegree_mul _ _).trans (by simp)) (fun k r => by simp)
  simpa only [normalizedCoefficientTail, Nat.mul_one, Nat.add_comm] using he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem normalizedMonomialTerm {K : Type*} (m : K →₀ ℕ) (scale value : K → ℝ)
    (Q b : ℝ) (hQ : Q ≠ 0) (hscale : ∀ k, scale k ≠ 0) :
    ((Q * b / (∏ k ∈ m.support, scale k ^ m k)) *
      (∏ k ∈ m.support, (scale k * value k) ^ m k)) / Q =
        b * ∏ k ∈ m.support, value k ^ m k := by
  classical
  have hs : (∏ k ∈ m.support, scale k ^ m k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _ => pow_ne_zero _ (hscale k))
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  field_simp

theorem normalizedProductTerm {F : Type*} [Fintype F] (scale value : F → ℝ)
    (Q b : ℝ) (hQ : Q ≠ 0) (hscale : ∀ k, scale k ≠ 0) :
    ((Q * b / (∏ k, scale k)) * (∏ k, scale k * value k)) / Q = b * ∏ k, value k := by
  classical
  have hs : (∏ k, scale k) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun k _ => hscale k)
  rw [Finset.prod_mul_distrib]
  field_simp

theorem booleanMonomialArray_rescaling {T K α : Type*} [DecidableEq α]
    (terms : Finset T) (coefficient : T → ℝ) (exponent : T → K →₀ ℕ)
    (scale : K → ℝ) (value : Finset α → K → ℝ) (Q : ℝ) (hQ : Q ≠ 0)
    (hscale : ∀ k, scale k ≠ 0) (s : Finset α) :
    booleanCoefficient (fun t => (∑ n ∈ terms,
      (Q * coefficient n / (∏ k ∈ (exponent n).support, scale k ^ exponent n k)) *
        ∏ k ∈ (exponent n).support, (scale k * value t k) ^ exponent n k) / Q) s =
      booleanCoefficient (fun t => ∑ n ∈ terms,
        coefficient n * ∏ k ∈ (exponent n).support, value t k ^ exponent n k) s := by
  classical
  congr 1
  funext t
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl (fun n _ => normalizedMonomialTerm (exponent n) scale (value t) Q _ hQ hscale)

theorem normalizedSmallCoefficientArray {T K Z I α : Type*} [Fintype α] [DecidableEq α]
    (terms : Finset T) (weight : T → ℝ) (exponent : T → K →₀ ℕ)
    (coefficientIndex : T → Z) (inputIndex : K → Option α → Z ⊕ I)
    (scale : K → ℝ) (Q t : ℝ) (hQ : Q ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (z : Z → ℝ) (x : I → ℝ) (s : Finset α) :
    booleanCoefficient (fun vertex => (∑ n ∈ terms,
      (Q * (t * (weight n * z (coefficientIndex n))) /
        (∏ k ∈ (exponent n).support, scale k ^ exponent n k)) *
        ∏ k ∈ (exponent n).support,
          (scale k * (∑ r, (booleanFeature r vertex : ℝ) * Sum.elim z x (inputIndex k r))) ^
            exponent n k) / Q) s =
      t * normalizedCoefficientTailValue terms weight exponent coefficientIndex inputIndex z x s := by
  rw [booleanMonomialArray_rescaling terms _ exponent scale _ Q hQ hscale]
  unfold normalizedCoefficientTailValue
  rw [← booleanCoefficient_const_mul]
  congr 1
  funext vertex
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NearIntegerMultiples
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def NearInteger (ε x : ℝ) : Prop := ∃ m : ℤ, |x-m| ≤ ε

noncomputable def nearIntegerDensity {X : Type*} [Fintype X] (a : X → ℝ) (ε : ℝ) : ℝ :=
  𝔼 x, if NearInteger ε (a x) then (1 : ℝ) else 0

theorem nearIntegerDensity_eq_card {X : Type*} [Fintype X] (a : X → ℝ) (ε : ℝ) :
    nearIntegerDensity a ε =
      ((Finset.univ.filter (fun x => NearInteger ε (a x))).card : ℝ)/Fintype.card X := by
  simp [nearIntegerDensity, Fintype.expect_eq_sum_div_card]

theorem nearIntegerDensity_le_one {X : Type*} [Fintype X] [Nonempty X]
    (a : X → ℝ) (ε : ℝ) : nearIntegerDensity a ε ≤ 1 := by
  rw [nearIntegerDensity_eq_card]
  apply (div_le_one (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card X)).mpr
  exact_mod_cast (Finset.card_filter_le Finset.univ (fun x => NearInteger ε (a x)))

theorem card_div_le_nearIntegerDensity {X : Type*} [Fintype X]
    (a : X → ℝ) (ε : ℝ) (S : Finset X) (hS : ∀ x ∈ S, NearInteger ε (a x)) :
    (S.card : ℝ)/Fintype.card X ≤ nearIntegerDensity a ε := by
  rw [nearIntegerDensity_eq_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (Finset.card_le_card (show S ⊆ Finset.univ.filter (fun x => NearInteger ε (a x)) from
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hS x hx⟩))

theorem exists_constant_denominator_fiber {X : Type*} (S : Finset X) (q : X → ℕ)
    {K : ℕ} (hK : 0 < K) (hq : ∀ x ∈ S, 0 < q x ∧ q x ≤ K)
    {μ : ℝ} (hsize : (K : ℝ)*μ ≤ S.card) :
    ∃ q₀ : ℕ, 0 < q₀ ∧ q₀ ≤ K ∧ ∃ E : Finset X,
      E ⊆ S ∧ μ ≤ E.card ∧ ∀ x ∈ E, q x = q₀ := by
  have hmap : ∀ x ∈ S, q x ∈ Finset.Icc 1 K := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨(hq x hx).1, (hq x hx).2⟩
  obtain ⟨q₀, hq₀, hlarge⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    hmap (show (Finset.Icc 1 K).Nonempty from ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩)
    (by simpa only [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using hsize)
  refine ⟨q₀, (Finset.mem_Icc.mp hq₀).1, (Finset.mem_Icc.mp hq₀).2,
    S.filter (fun x => q x = q₀), Finset.filter_subset _ _, hlarge, ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem nearIntegerDensity_product {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → ℝ) (ε : ℝ) :
    nearIntegerDensity (fun p : X × Y => f p.1 p.2) ε =
      𝔼 x, nearIntegerDensity (f x) ε := by
  unfold nearIntegerDensity
  exact Finset.expect_product' _ _ (fun x y => if NearInteger ε (f x y) then (1 : ℝ) else 0)

theorem nearIntegerDensity_of_geometric_mean {X : Type*} [Fintype X] [Nonempty X]
    (f : X → ℝ) {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 0 < a)
    (hbias : a ≤ 𝔼 x, ‖geometricCharacterMean M (f x : CircleFourier.Circle)‖) :
    a/2 ≤ nearIntegerDensity f (1/((M : ℝ)*a)) := by
  obtain ⟨S, hS, hgood⟩ := exists_dense_level_set
    (fun x => ‖geometricCharacterMean M (f x : CircleFourier.Circle)‖) ha.le
    (fun x => norm_geometricCharacterMean_le_one M hM _) hbias
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  apply ((le_div_iff₀ hX).mpr hS).trans
  apply card_div_le_nearIntegerDensity _ _ S
  intro x hx
  have hnear := integerDistance_le_of_geometric_mean hM (f x : CircleFourier.Circle)
    (by linarith : 0 < a/2) (hgood x hx)
  refine ⟨round (f x), ?_⟩
  rw [← integerDistance_coe]
  apply hnear.trans_eq
  congr 1
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem nearIntegerDensity_comp_injective {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (a : Y → ℝ) (ε : ℝ) (f : X → Y) (hf : Function.Injective f) :
    (Fintype.card X : ℝ)*nearIntegerDensity (fun x => a (f x)) ε ≤
      (Fintype.card Y : ℝ)*nearIntegerDensity a ε := by
  let S := Finset.univ.filter (fun x => NearInteger ε (a (f x)))
  let T := Finset.univ.filter (fun y => NearInteger ε (a y))
  have hST : S.image f ⊆ T := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hcard : (S.card : ℝ) ≤ T.card := by
    exact_mod_cast (Finset.card_image_of_injective S hf ▸ Finset.card_le_card hST)
  have hX : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [nearIntegerDensity_eq_card, S, T, mul_div_cancel₀ _ hX,
    mul_div_cancel₀ _ hY] using hcard

theorem nearIntegerDensity_fiber_injections {X Y Z : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z]
    (a : Y → ℝ) (ε : ℝ) (f : Z → X → Y) (hf : ∀ z, Function.Injective (f z))
    {η : ℝ} (hdensity : η ≤ 𝔼 z, nearIntegerDensity (fun x => a (f z x)) ε) :
    η * Fintype.card X / Fintype.card Y ≤ nearIntegerDensity a ε := by
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hY).mpr
  have hp := Finset.expect_le_expect (fun z (_ : z ∈ (Finset.univ : Finset Z)) =>
    nearIntegerDensity_comp_injective a ε (f z) (hf z))
  rw [← Finset.mul_expect, Fintype.expect_const] at hp
  have hm := mul_le_mul_of_nonneg_left hdensity (Nat.cast_nonneg (Fintype.card X))
  nlinarith only [hm, hp]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem nearInteger_multiples {X : Type*} [Fintype X] [Nonempty X]
    (v : X → ℤ) (hv : Function.Injective v) (A H : ℕ) (hA : 1 ≤ A)
    (hH : 4*A ≤ H) (hcard : H ≤ Fintype.card X) (hbound : ∀ x, |v x| ≤ (H : ℤ))
    {θ ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/(64*(A : ℝ)^2))
    (hdensity : 1/(A : ℝ) ≤ nearIntegerDensity (fun x => (v x : ℝ)*θ) ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 4*A ∧ NearInteger (96*(A : ℝ)^2*ε/H) ((q : ℝ)*θ) := by
  have hAp : (0 : ℝ) < A := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hA)
  have hHp : 0 < H := by omega
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hHp
  let S := Finset.univ.filter (fun x => NearInteger ε ((v x : ℝ)*θ))
  let D := S.image v
  have hDcard : D.card = S.card := Finset.card_image_of_injective S hv
  have hs : (1/(A : ℝ))*H ≤ (D.card : ℝ) := by
    have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
    have hden : 1/(A : ℝ) ≤ (S.card : ℝ)/Fintype.card X := by
      simpa only [nearIntegerDensity_eq_card] using hdensity
    rw [hDcard]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)).trans
      ((le_div_iff₀ hX).mp hden)
  have hnear : ∀ n ∈ D, NearInteger ε ((n : ℝ)*θ) := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    exact (Finset.mem_filter.mp hx).2
  let p : ℤ → ℤ := fun n => if hn : NearInteger ε ((n : ℝ)*θ) then hn.choose else 0
  have hp : ∀ n ∈ D, |(n : ℝ)*θ-p n| ≤ ε := by
    intro n hn
    dsimp only [p]
    rw [dite_eq_left (hnear n hn)]
    exact (hnear n hn).choose_spec
  have hρQ : (4 : ℝ) ≤ (1/(A : ℝ))*(4*A : ℕ) := by
    push_cast
    field_simp
    norm_num
  have hρH : (4 : ℝ) ≤ (1/(A : ℝ))*H := by
    calc
      _ ≤ (1/(A : ℝ))*(4*A : ℕ) := hρQ
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (by positivity)
  have hsmall' : 16*((4*A : ℕ) : ℝ)*ε ≤ 1/(A : ℝ) := by
    calc
      _ ≤ 16*((4*A : ℕ) : ℝ)*(1/(64*(A : ℝ)^2)) := by gcongr
      _ = _ := by push_cast; field_simp; ring
  have hsmall'' : 16*(((4*A : ℕ) : ℝ)*ε) ≤ 1/(A : ℝ) := by linarith [hsmall']
  have hρone : 1/(A : ℝ) ≤ 1 := (div_le_one hAp).mpr (by exact_mod_cast hA)
  have hcap : ((4*A : ℕ) : ℝ)*ε ≤ 1 := by
    have hz : 0 ≤ ((4*A : ℕ) : ℝ)*ε := by positivity
    linarith
  obtain ⟨q, hq, hqA, m, hm⟩ := many_multiples_rational_approximation D p hHp (by omega)
    (by positivity : 0 < 1/(A : ℝ)) hε hρQ hρH hsmall'' hcap hs
    (fun n hn => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn; exact hbound x) hp
  refine ⟨q, hq, hqA, m, hm.trans_eq ?_⟩
  push_cast
  field_simp
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CutoffBoxImageComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

theorem cutoff_box_image_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → ℝ) (hw : Measurable w) (hw01 : ∀ a, w a ∈ Set.Icc (0 : ℝ) 1)
    (U V : Ω → (ι → ℝ)) (hU : Measurable U) (hV : Measurable V)
    (H_U H_V : ℝ≥0) (hTU : ImageTranslationBound (realDensityMeasure μ w) U H_U)
    (hTV : ImageTranslationBound (realDensityMeasure μ w) V H_V)
    {ε η : ℝ} (hε : 0 ≤ ε) (hcut : (∫ a, 1 - w a ∂μ) ≤ η)
    (hclose : ∀ᵐ a ∂realDensityMeasure μ w, dist (U a) (V a) ≤ ε)
    (δ : ℝ) (hδ : 0 < δ) (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |mappedTest μ U φ - mappedTest μ V φ| ≤
      2 * η + ((H_U : ℝ) + H_V) * δ + 2 * (Fintype.card ι : ℝ) * ε / δ := by
  let : IsFiniteMeasure (realDensityMeasure μ w) :=
    realDensityMeasure_finite μ w (cutoff_integrable μ w hw hw01) (fun a => (hw01 a).1)
  have hsmall := box_image_comparison (realDensityMeasure μ w) (cutoffMeasure_mass_le_one μ w hw hw01)
    U V hU hV H_U H_V hTU hTV hε hclose δ hδ φ hφ hbound
  have hu := (mappedTest_cutoff_error μ w hw hw01 U hU φ hφ hbound).trans hcut
  have hv := (mappedTest_cutoff_error μ w hw hw01 V hV φ hφ hbound).trans hcut
  have hv' : |mappedTest (realDensityMeasure μ w) V φ - mappedTest μ V φ| ≤ η := by
    rw [abs_sub_comm]
    exact hv
  calc
    |mappedTest μ U φ - mappedTest μ V φ| ≤
        |mappedTest μ U φ - mappedTest (realDensityMeasure μ w) U φ| +
          |mappedTest (realDensityMeasure μ w) U φ - mappedTest μ V φ| := abs_sub_le _ _ _
    _ ≤ |mappedTest μ U φ - mappedTest (realDensityMeasure μ w) U φ| +
        (|mappedTest (realDensityMeasure μ w) U φ - mappedTest (realDensityMeasure μ w) V φ| +
          |mappedTest (realDensityMeasure μ w) V φ - mappedTest μ V φ|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ η + ((((H_U : ℝ) + H_V) * δ + 2 * (Fintype.card ι : ℝ) * ε / δ) + η) :=
      add_le_add hu (add_le_add hsmall hv')
    _ = 2 * η + ((H_U : ℝ) + H_V) * δ + 2 * (Fintype.card ι : ℝ) * ε / δ := by ring

theorem sqrt_smoothing_balance {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    b * Real.sqrt (ε / b) + ε / Real.sqrt (ε / b) = 2 * Real.sqrt (b * ε) := by
  let d := Real.sqrt (ε / b)
  have hd : 0 < d := Real.sqrt_pos.mpr (div_pos hε hb)
  have hsq : d ^ 2 = ε / b := Real.sq_sqrt (div_nonneg hε.le hb.le)
  have hbd : b * d ^ 2 = ε := by
    rw [hsq]
    field_simp
  have hdiv : ε / d = b * d := (div_eq_iff hd.ne').mpr (by nlinarith [hbd])
  have hprod : (b * d) ^ 2 = b * ε := by
    calc
      (b * d) ^ 2 = b * (b * d ^ 2) := by ring
      _ = b * ε := by rw [hbd]
  have hroot : b * d = Real.sqrt (b * ε) := by
    nlinarith [Real.sq_sqrt (mul_pos hb hε).le, Real.sqrt_nonneg (b * ε), mul_pos hb hd]
  change b * d + ε / d = _
  rw [hdiv, hroot]
  ring

theorem cutoff_box_image_comparison_sqrt (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → ℝ) (hw : Measurable w) (hw01 : ∀ a, w a ∈ Set.Icc (0 : ℝ) 1)
    (U V : Ω → (ι → ℝ)) (hU : Measurable U) (hV : Measurable V)
    (B : ℝ≥0) (hB : 0 < (B : ℝ))
    (hTU : ImageTranslationBound (realDensityMeasure μ w) U ((Fintype.card ι : ℝ≥0) * B))
    (hTV : ImageTranslationBound (realDensityMeasure μ w) V ((Fintype.card ι : ℝ≥0) * B))
    {ε η : ℝ} (hε : 0 < ε) (hcut : (∫ a, 1 - w a ∂μ) ≤ η)
    (hclose : ∀ᵐ a ∂realDensityMeasure μ w, dist (U a) (V a) ≤ ε)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |mappedTest μ U φ - mappedTest μ V φ| ≤
      2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by
  have h := cutoff_box_image_comparison μ w hw hw01 U V hU hV _ _ hTU hTV hε.le hcut hclose
    (Real.sqrt (ε / (B : ℝ))) (Real.sqrt_pos.mpr (div_pos hε hB)) φ hφ hbound
  apply h.trans_eq
  have hbal := sqrt_smoothing_balance hB hε
  push_cast
  calc
    2 * η + ((Fintype.card ι : ℝ) * B + (Fintype.card ι : ℝ) * B) * Real.sqrt (ε / (B : ℝ)) +
        2 * (Fintype.card ι : ℝ) * ε / Real.sqrt (ε / (B : ℝ)) =
      2 * η + 2 * (Fintype.card ι : ℝ) *
        ((B : ℝ) * Real.sqrt (ε / (B : ℝ)) + ε / Real.sqrt (ε / (B : ℝ))) := by ring
    _ = 2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by rw [hbal]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ImageCoordinateDerivative
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

theorem smooth_image_derivative_integrable (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → (ι → ℝ)) (hU : Measurable U)
    (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (z : ι → ℝ) :
    Integrable (fun a => fderiv ℝ φ (U a) z) μ := by
  have hc := hφ.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (hs.fderiv ℝ).exists_bound_of_continuous hc
  apply (integrable_const (K * ‖z‖)).mono'
    (((hc.clm_apply continuous_const).measurable.comp hU).aestronglyMeasurable)
  filter_upwards [] with a
  exact ((fderiv ℝ φ (U a)).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))

theorem imageTranslationBound_of_coordinate_derivatives [DecidableEq ι]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → (ι → ℝ)) (hU : Measurable U) (B : ι → ℝ≥0)
    (hweak : ∀ (φ : (ι → ℝ) → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ x, ‖φ x‖ ≤ 1) → ∀ i,
      |∫ a, fderiv ℝ φ (U a) (Pi.single i 1) ∂μ| ≤ B i) :
    ImageTranslationBound μ U (∑ i, B i) := by
  apply imageTranslationBound_of_smooth_derivative μ U hU
  intro φ hc hs hb z
  have hi (i : ι) := smooth_image_derivative_integrable μ U hU φ hc hs (Pi.single i 1)
  have heq : (∫ a, fderiv ℝ φ (U a) z ∂μ) =
      ∑ i, z i * ∫ a, fderiv ℝ φ (U a) (Pi.single i 1) ∂μ := by
    calc
      (∫ a, fderiv ℝ φ (U a) z ∂μ) =
          ∫ a, ∑ i, z i * fderiv ℝ φ (U a) (Pi.single i 1) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with a
        exact continuousLinearMap_coordinate_sum _ _
      _ = ∑ i, z i * ∫ a, fderiv ℝ φ (U a) (Pi.single i 1) ∂μ := by
        rw [integral_finsetSum _ (fun i _ => (hi i).const_mul (z i))]
        simp only [integral_const_mul]
  rw [heq, ← Real.norm_eq_abs]
  apply (norm_sum_le _ _).trans
  rw [NNReal.coe_sum, Finset.sum_mul, dist_eq_norm, sub_zero]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  have hbi : ‖∫ a, fderiv ℝ φ (U a) (Pi.single i 1) ∂μ‖ ≤ (B i : ℝ) := hweak φ hc hs hb i
  calc
    ‖z i‖ * ‖∫ a, fderiv ℝ φ (U a) (Pi.single i 1) ∂μ‖ ≤ ‖z i‖ * (B i : ℝ) :=
      mul_le_mul_of_nonneg_left hbi (norm_nonneg _)
    _ ≤ (B i : ℝ) * ‖z‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z i) (B i).coe_nonneg

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DensityMixtureAELaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def scalarDensityConvolution (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t, f (x - t) * g t

theorem scalarDensityConvolution_lipschitz (f g : ℝ → ℝ) (C D : ℝ≥0)
    (hf : Integrable f) (hg : Measurable g) (hcap : ∀ t, ‖g t‖ ≤ C)
    (hmove : ∀ a b, (∫ u, |f (u + a) - f (u + b)|) ≤ D * |a - b|) :
    LipschitzWith (C * D) (scalarDensityConvolution f g) := by
  apply kernelAverage_lipschitz volume (fun x t => f (x - t)) g C D
    (fun x => hf.comp_sub_left x) hg.aestronglyMeasurable hcap
  intro x y
  rw [← integral_neg_eq_self (fun t => |f (x - t) - f (y - t)|) volume]
  simpa only [sub_neg_eq_add, add_comm, Real.dist_eq] using hmove x y

theorem scalarDensityConvolution_cap (f g : ℝ → ℝ) (hf : Integrable f)
    (hf0 : ∀ t, 0 ≤ f t) (hfmass : (∫ t, f t) = 1) (hg : Measurable g)
    {C : ℝ} (hcap : ∀ t, g t ∈ Set.Icc (0 : ℝ) C) (x : ℝ) :
    scalarDensityConvolution f g x ∈ Set.Icc (0 : ℝ) C := by
  refine ⟨integral_nonneg (fun t => mul_nonneg (hf0 _) (hcap t).1), ?_⟩
  apply kernelAverage_cap volume (fun x t => f (x - t)) g (fun x => hf.comp_sub_left x)
    (fun x t => hf0 (x - t)) _ hg.aestronglyMeasurable hcap x
  intro y
  rw [integral_sub_left_eq_self f volume y, hfmass]

theorem scalarDensityConvolution_joint_integrable (f g : ℝ → ℝ)
    (hfm : Measurable f) (hgm : Measurable g) (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun p : ℝ × ℝ => f (p.1 - p.2) * g p.2) (volume.prod volume) := by
  have hm := (hfm.comp (measurable_fst.sub measurable_snd)).mul (hgm.comp measurable_snd)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall (fun t => (hf.comp_sub_right t).mul_const (g t)), ?_⟩
  have heq (t : ℝ) : (∫ x, ‖f (x - t) * g t‖) = (∫ x, ‖f x‖) * ‖g t‖ := by
    simp only [norm_mul, integral_mul_const]
    rw [integral_sub_right_eq_self (fun x => ‖f x‖) t]
  change Integrable (fun t => ∫ x, ‖f (x - t) * g t‖)
  simp_rw [heq]
  exact hg.norm.const_mul _

theorem scalarDensityConvolution_integrable (f g : ℝ → ℝ)
    (hfm : Measurable f) (hgm : Measurable g) (hf : Integrable f) (hg : Integrable g) :
    Integrable (scalarDensityConvolution f g) :=
  (scalarDensityConvolution_joint_integrable f g hfm hgm hf hg).integral_prod_left

theorem scalarDensityConvolution_mass (f g : ℝ → ℝ)
    (hfm : Measurable f) (hgm : Measurable g) (hf : Integrable f) (hg : Integrable g) :
    (∫ x, scalarDensityConvolution f g x) = (∫ x, f x) * ∫ x, g x := by
  have hi : Integrable (Function.uncurry (fun x t => f (x - t) * g t)) (volume.prod volume) :=
    scalarDensityConvolution_joint_integrable f g hfm hgm hf hg
  unfold scalarDensityConvolution
  rw [integral_integral_swap hi]
  simp_rw [integral_mul_const, integral_sub_right_eq_self f]
  exact integral_const_mul _ _

theorem scalarDensityConvolution_test_integral (f g φ : ℝ → ℝ)
    (hfm : Measurable f) (hgm : Measurable g) (hf : Integrable f) (hg : Integrable g)
    (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, scalarDensityConvolution f g x * φ x) =
      ∫ t, g t * ∫ u, f u * φ (u + t) := by
  have hi : Integrable (Function.uncurry (fun x t => (f (x - t) * g t) * φ x))
      (volume.prod volume) :=
    (scalarDensityConvolution_joint_integrable f g hfm hgm hf hg).mul_bdd
      (hφ.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound p.1))
  calc
    (∫ x, scalarDensityConvolution f g x * φ x) =
        ∫ x, ∫ t, (f (x - t) * g t) * φ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_mul_const (φ x) _).symm
    _ = ∫ t, ∫ x, (f (x - t) * g t) * φ x := integral_integral_swap hi
    _ = ∫ t, g t * ∫ u, f u * φ (u + t) := by
      apply integral_congr_ae
      filter_upwards [] with t
      have h := integral_add_right_eq_self (μ := volume) (fun x => (f (x - t) * g t) * φ x) t
      simp only [add_sub_cancel_right] at h
      rw [← h]
      simp only [mul_comm (f _), mul_assoc, integral_const_mul]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem realDensityMeasure_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (f : X → ℝ) :
    Measure.map e (realDensityMeasure μ f) =
      realDensityMeasure (Measure.map e μ) (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, realDensityMeasure, realDensityMeasure,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    e.restrict_map, e.measurableEmbedding.lintegral_map]
  simp only [e.symm_apply_apply]

theorem realDensityMeasure_pi {D : Type*} [Fintype D] {E : D → Type*}
    [∀ d, MeasurableSpace (E d)] (μ : ∀ d, Measure (E d)) [∀ d, SigmaFinite (μ d)]
    (f : ∀ d, E d → ℝ) (hf : ∀ d, Integrable (f d) (μ d)) (hf0 : ∀ d x, 0 ≤ f d x) :
    Measure.pi (fun d => realDensityMeasure (μ d) (f d)) =
      realDensityMeasure (Measure.pi μ) (tensorCutoffWeight f) := by
  let : ∀ d, IsFiniteMeasure (realDensityMeasure (μ d) (f d)) :=
    fun d => realDensityMeasure_finite (μ d) (f d) (hf d) (hf0 d)
  apply Measure.pi_eq
  intro s hs
  have hfi : Integrable (tensorCutoffWeight f) (Measure.pi μ) := Integrable.fintype_prod_dep hf
  rw [realDensityMeasure_apply _ (tensorCutoffWeight f) hfi
    (tensorCutoffWeight_nonneg f hf0) (MeasurableSet.univ_pi hs)]
  have hi : (∫ x in Set.univ.pi s, tensorCutoffWeight f x ∂Measure.pi μ) =
      ∏ d, ∫ y in s d, f d y ∂μ d := by
    rw [Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod f
  rw [hi, ENNReal.ofReal_prod_of_nonneg (fun d _ => integral_nonneg (hf0 d))]
  apply Finset.prod_congr rfl
  intro d _
  exact (realDensityMeasure_apply (μ d) (f d) (hf d) (hf0 d) (hs d)).symm

theorem finiteMeasure_eq_of_integrals {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : X → ℝ, Measurable f → (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  ext s hs
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hi := h (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs)
  simpa only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] using hi

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem imageLaw_eq_density_of_bounded_tests
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure X)
    (U : Ω → X) (hU : Measurable U)
    (f : X → ℝ) (hf : Measurable f) (hfi : Integrable f ν) (hf0 : ∀ x, 0 ≤ f x)
    (htest : ∀ φ : X → ℝ, Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      (∫ a, φ (U a) ∂μ) = ∫ x, f x * φ x ∂ν) :
    μ.map U = realDensityMeasure ν f := by
  let : IsProbabilityMeasure (μ.map U) := inferInstance
  let : IsFiniteMeasure (realDensityMeasure ν f) := realDensityMeasure_finite ν f hfi hf0
  ext s hs
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hb : ∀ x, ‖s.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  have ht := htest (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs) hb
  rw [← integral_map hU.aemeasurable (measurable_const.indicator hs).aestronglyMeasurable,
    ← realDensityMeasure_integral ν f hf hf0] at ht
  simpa only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] using ht

theorem scalarDensityConvolution_image_law (f g : ℝ → ℝ)
    (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfmass : (∫ x, f x) = 1) (hgmass : (∫ x, g x) = 1) :
    ((realDensityMeasure volume g).prod (realDensityMeasure volume f)).map
      (fun p : ℝ × ℝ => p.2 + p.1) =
        realDensityMeasure volume (scalarDensityConvolution f g) := by
  let : IsProbabilityMeasure (realDensityMeasure volume f) :=
    realDensityMeasure_probability volume f hf hf0 hfmass
  let : IsProbabilityMeasure (realDensityMeasure volume g) :=
    realDensityMeasure_probability volume g hg hg0 hgmass
  have hm : Measurable (scalarDensityConvolution f g) :=
    ((hfm.comp (measurable_fst.sub measurable_snd)).mul
      (hgm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  apply imageLaw_eq_density_of_bounded_tests _ volume _ (measurable_snd.add measurable_fst)
    _ hm (scalarDensityConvolution_integrable f g hfm hgm hf hg)
    (fun x => integral_nonneg (fun t => mul_nonneg (hf0 _) (hg0 _)))
  intro φ hφ hb
  have hi : Integrable (fun p : ℝ × ℝ => φ (p.2 + p.1))
      ((realDensityMeasure volume g).prod (realDensityMeasure volume f)) :=
    (integrable_const (1 : ℝ)).mono'
      (hφ.comp (measurable_snd.add measurable_fst)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hb _))
  change (∫ p : ℝ × ℝ, φ (p.2 + p.1)
    ∂(realDensityMeasure volume g).prod (realDensityMeasure volume f)) = _
  rw [integral_prod _ hi]
  simp_rw [realDensityMeasure_integral volume f hfm hf0]
  rw [realDensityMeasure_integral volume g hgm hg0]
  exact (scalarDensityConvolution_test_integral f g φ hfm hgm hf hg hφ hb).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem densityMixture_mappedTest {T Ω X : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure Ω) (ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite ξ]
    (U : T × Ω → X) (hU : Measurable U) (D : T → X → ℝ)
    (hD : Measurable (Function.uncurry D))
    (hprob : ∀ t, (∀ x, 0 ≤ D t x) ∧ Integrable (D t) ξ ∧ (∫ x, D t x ∂ξ) = 1)
    (hlaw : ∀ t, ν.map (fun a => U (t, a)) = realDensityMeasure ξ (D t))
    (φ : X → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    mappedTest (μ.prod ν) U φ = ∫ x, densityMixture μ D x*φ x ∂ξ := by
  have hi : Integrable (fun p => φ (U p)) (μ.prod ν) :=
    (integrable_const C).mono' (hφ.comp hU).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound (U p)))
  change (∫ p, φ (U p) ∂μ.prod ν) = _
  rw [integral_prod _ hi, densityMixture_test_integral μ ξ D
    (densityMixture_joint_integrable μ ξ D hD (Filter.Eventually.of_forall hprob)) φ hφ hbound]
  apply integral_congr_ae
  filter_upwards [] with t
  exact mappedTest_eq_density ν ξ (fun a => U (t, a))
    (hU.comp (measurable_const.prodMk measurable_id)) (D t)
    (hD.comp (measurable_const.prodMk measurable_id)) (hprob t).1 (hlaw t) φ hφ

theorem densityMixture_image_law {T Ω X : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure Ω) (ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite ξ]
    (U : T × Ω → X) (hU : Measurable U) (D : T → X → ℝ)
    (hD : Measurable (Function.uncurry D))
    (hprob : ∀ t, (∀ x, 0 ≤ D t x) ∧ Integrable (D t) ξ ∧ (∫ x, D t x ∂ξ) = 1)
    (hlaw : ∀ t, ν.map (fun a => U (t, a)) = realDensityMeasure ξ (D t)) :
    (μ.prod ν).map U = realDensityMeasure ξ (densityMixture μ D) := by
  have hp := densityMixture_probability_density μ ξ D hD (Filter.Eventually.of_forall hprob)
  have hm : Measurable (densityMixture μ D) :=
    hD.stronglyMeasurable.integral_prod_left'.measurable
  let : IsProbabilityMeasure ((μ.prod ν).map U) := inferInstance
  let : IsFiniteMeasure (realDensityMeasure ξ (densityMixture μ D)) :=
    realDensityMeasure_finite ξ _ hp.2.1 hp.1
  ext s hs
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hb : ∀ x, ‖s.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  have ht := densityMixture_mappedTest μ ν ξ U hU D hD hprob hlaw
    (s.indicator (fun _ => (1 : ℝ))) (measurable_const.indicator hs) hb
  have himage : mappedTest (μ.prod ν) U (s.indicator (fun _ => (1 : ℝ))) =
      ∫ x, s.indicator (fun _ => (1 : ℝ)) x ∂(μ.prod ν).map U :=
    (integral_map hU.aemeasurable (measurable_const.indicator hs).aestronglyMeasurable).symm
  rw [himage, ← realDensityMeasure_integral ξ _ hm hp.1] at ht
  simpa only [integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one] using ht

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem pmf_support_ae {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) : ∀ᵐ x ∂p.toMeasure, x ∈ p.support := by
  rw [ae_iff]
  change p.toMeasure p.supportᶜ = 0
  rw [p.toMeasure_apply_eq_zero_iff p.support_countable.measurableSet.compl]
  exact disjoint_compl_right

theorem pmf_real_mass {X : Type*} (p : PMF X) : (∑' x, (p x).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (p.apply_ne_top), p.tsum_coe, ENNReal.toReal_one]

theorem pmf_real_integrable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) : Integrable (fun x => (p x).toReal) Measure.count := by
  apply integrable_count_iff.mpr
  simpa only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using
    ENNReal.summable_toReal p.tsum_coe_ne_top

theorem pmf_realDensity_count {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : PMF X) : p.toMeasure = realDensityMeasure Measure.count (fun x => (p x).toReal) := by
  ext s hs
  rw [p.toMeasure_apply hs, realDensityMeasure, withDensity_apply _ hs]
  simp_rw [ENNReal.ofReal_toReal (p.apply_ne_top _)]
  rw [← lintegral_indicator (μ := Measure.count) hs p, lintegral_count]

theorem independentIntegerLaw_density {J : Type*} [Fintype J] (p : J → PMF ℤ) :
    Measure.pi (fun j => (p j).toMeasure) =
      realDensityMeasure (Measure.pi (fun _ : J => (Measure.count : Measure ℤ)))
        (fun z => ∏ j, (p j (z j)).toReal) := by
  simp_rw [pmf_realDensity_count]
  exact realDensityMeasure_pi (fun _ => Measure.count) (fun j z => (p j z).toReal)
    (fun j => pmf_real_integrable (p j)) (fun _ _ => ENNReal.toReal_nonneg)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Function Set

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem realDensityMeasure_map_embedding (e : X → Y) (he : MeasurableEmbedding e)
    (μ : Measure X) (f : X → ℝ) :
    Measure.map e (realDensityMeasure μ f) =
      realDensityMeasure (Measure.map e μ) (Function.extend e f (fun _ => 0)) := by
  ext S hS
  rw [Measure.map_apply he.measurable hS, realDensityMeasure, realDensityMeasure,
    withDensity_apply _ (hS.preimage he.measurable), withDensity_apply _ hS,
    he.restrict_map, he.lintegral_map]
  simp only [he.injective.extend_apply]

theorem realDensityMeasure_restrict_support (ν : Measure Y) (f : Y → ℝ)
    {S : Set Y} (hS : MeasurableSet S) (hf : ∀ y ∉ S, f y = 0) :
    realDensityMeasure (ν.restrict S) f = realDensityMeasure ν f := by
  unfold realDensityMeasure
  rw [← withDensity_indicator hS]
  congr 1
  ext y
  by_cases hy : y ∈ S
  · simp only [Set.indicator_of_mem hy]
  · simp only [Set.indicator_of_notMem hy, hf y hy, ENNReal.ofReal_zero]

theorem realDensityMeasure_smul_real (ν : Measure Y) (f : Y → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    realDensityMeasure (ENNReal.ofReal c • ν) f = realDensityMeasure ν (fun y => c * f y) := by
  unfold realDensityMeasure
  rw [withDensity_smul_measure]
  have he : (fun y => ENNReal.ofReal (c * f y)) =
      ENNReal.ofReal c • (fun y => ENNReal.ofReal (f y)) := by
    funext y
    exact ENNReal.ofReal_mul hc
  rw [he, withDensity_smul' _ _ ENNReal.ofReal_ne_top]

noncomputable def embeddingDensity (e : X → Y) (c : ℝ) (f : X → ℝ) (y : Y) : ℝ :=
  c * Function.extend e f (fun _ => 0) y

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem embeddingDensity_apply (e : X → Y) (he : Function.Injective e)
    (c : ℝ) (f : X → ℝ) (x : X) : embeddingDensity e c f (e x) = c * f x := by
  simp only [embeddingDensity, he.extend_apply]

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem embeddingDensity_zero (e : X → Y) (c : ℝ) (f : X → ℝ) (y : Y)
    (hy : y ∉ Set.range e) : embeddingDensity e c f y = 0 := by
  simp only [embeddingDensity, Function.extend_apply' f (fun _ => 0) y hy, mul_zero]

theorem embeddingDensity_measurable (e : X → Y) (he : MeasurableEmbedding e)
    (c : ℝ) (f : X → ℝ) (hf : Measurable f) : Measurable (embeddingDensity e c f) :=
  measurable_const.mul (he.measurable_extend hf measurable_const)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem embeddingDensity_nonneg (e : X → Y) (he : Function.Injective e)
    {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Y) :
    0 ≤ embeddingDensity e c f y := by
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [embeddingDensity_apply e he]
    exact mul_nonneg hc (hf x)
  · rw [embeddingDensity_zero e c f y hy]

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem embeddingDensity_bound (e : X → Y) (he : Function.Injective e)
    {c B : ℝ} (hB : 0 ≤ B) (f : X → ℝ) (hf : ∀ x, c * f x ≤ B) (y : Y) :
    embeddingDensity e c f y ≤ B := by
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    rw [embeddingDensity_apply e he]
    exact hf x
  · rw [embeddingDensity_zero e c f y hy]
    exact hB

theorem embeddingDensity_law (e : X → Y) (he : MeasurableEmbedding e)
    (μ : Measure X) (ν : Measure Y) {c : ℝ} (hc : 0 ≤ c)
    (hmap : Measure.map e μ = ENNReal.ofReal c • ν.restrict (Set.range e)) (f : X → ℝ) :
    Measure.map e (realDensityMeasure μ f) = realDensityMeasure ν (embeddingDensity e c f) := by
  rw [realDensityMeasure_map_embedding e he, hmap, realDensityMeasure_smul_real _ _ hc]
  apply realDensityMeasure_restrict_support ν _ he.measurableSet_range
  exact embeddingDensity_zero e c f

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem measurePreserving_realDensity_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (π : X → Y) (hπ : MeasurePreserving π μ ν)
    (f : Y → ℝ) (hf : Measurable f) (hfi : Integrable f ν) (hf0 : ∀ y, 0 ≤ f y) :
    (realDensityMeasure μ (fun x => f (π x))).map π = realDensityMeasure ν f := by
  have hi := hπ.integrable_comp_of_integrable hfi
  let _ := realDensityMeasure_finite μ (fun x => f (π x)) hi (fun x => hf0 _)
  let _ := realDensityMeasure_finite ν f hfi hf0
  apply finiteMeasure_eq_of_integrals
  intro φ hφ
  rw [integral_map hπ.measurable.aemeasurable hφ.aestronglyMeasurable,
    realDensityMeasure_integral μ (fun x => f (π x)) (hf.comp hπ.measurable)
      (fun x => hf0 _) (fun x => φ (π x)),
    realDensityMeasure_integral ν f hf hf0 φ]
  have he := integral_map (μ := μ) hπ.measurable.aemeasurable (hf.mul hφ).aestronglyMeasurable
  simpa only [hπ.map_eq, Pi.mul_apply] using he.symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem productDensity_pushforward {J : Type*} [Fintype J] {X Y : J → Type*}
    [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSpace (Y j)]
    (μ : ∀ j, Measure (X j)) (ν : ∀ j, Measure (Y j)) [∀ j, SigmaFinite (ν j)]
    (q : ∀ j, X j → Y j) (hq : ∀ j, Measurable (q j)) (f : ∀ j, Y j → ℝ)
    (hfi : ∀ j, Integrable (f j) (ν j)) (hf0 : ∀ j y, 0 ≤ f j y)
    (hlaw : ∀ j, Measure.map (q j) (μ j) = realDensityMeasure (ν j) (f j)) :
    Measure.map (fun x j => q j (x j)) (Measure.pi μ) =
      realDensityMeasure (Measure.pi ν) (tensorCutoffWeight f) := by
  have houtput : ∀ j, SigmaFinite (Measure.map (q j) (μ j)) := by
    intro j
    rw [hlaw j]
    let : IsFiniteMeasure (realDensityMeasure (ν j) (f j)) :=
      realDensityMeasure_finite (ν j) (f j) (hfi j) (hf0 j)
    exact IsFiniteMeasure.toSigmaFinite _
  rw [Measure.pi_map_pi (μ := μ) (f := q) (hμ := houtput) (fun j => (hq j).aemeasurable)]
  simp_rw [hlaw]
  exact realDensityMeasure_pi ν f hfi hf0

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem densityMixture_mappedTest_of_ae {T Ω X : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure Ω) (ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite ξ]
    (U : T × Ω → X) (hU : Measurable U) (D : T → X → ℝ)
    (hD : Measurable (Function.uncurry D))
    (hprob : ∀ᵐ t ∂μ, (∀ x, 0 ≤ D t x) ∧ Integrable (D t) ξ ∧ (∫ x, D t x ∂ξ) = 1)
    (hlaw : ∀ᵐ t ∂μ, ν.map (fun a => U (t, a)) = realDensityMeasure ξ (D t))
    (φ : X → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    mappedTest (μ.prod ν) U φ = ∫ x, densityMixture μ D x * φ x ∂ξ := by
  have hi : Integrable (fun p => φ (U p)) (μ.prod ν) :=
    (integrable_const C).mono' (hφ.comp hU).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound (U p)))
  change (∫ p, φ (U p) ∂μ.prod ν) = _
  rw [integral_prod _ hi, densityMixture_test_integral μ ξ D
    (densityMixture_joint_integrable μ ξ D hD hprob) φ hφ hbound]
  apply integral_congr_ae
  filter_upwards [hprob, hlaw] with t hp hl
  exact mappedTest_eq_density ν ξ (fun a => U (t, a))
    (hU.comp (measurable_const.prodMk measurable_id)) (D t)
    (hD.comp (measurable_const.prodMk measurable_id)) hp.1 hl φ hφ

theorem densityMixture_image_law_of_ae {T Ω X : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure Ω) (ξ : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [SFinite ξ]
    (U : T × Ω → X) (hU : Measurable U) (D : T → X → ℝ)
    (hD : Measurable (Function.uncurry D))
    (hprob : ∀ᵐ t ∂μ, (∀ x, 0 ≤ D t x) ∧ Integrable (D t) ξ ∧ (∫ x, D t x ∂ξ) = 1)
    (hlaw : ∀ᵐ t ∂μ, ν.map (fun a => U (t, a)) = realDensityMeasure ξ (D t)) :
    (μ.prod ν).map U = realDensityMeasure ξ (densityMixture μ D) := by
  have hp := densityMixture_probability_density μ ξ D hD hprob
  have hm : Measurable (densityMixture μ D) := hD.stronglyMeasurable.integral_prod_left'.measurable
  apply imageLaw_eq_density_of_bounded_tests (μ.prod ν) ξ U hU _ hm hp.2.1 hp.1
  intro φ hφ hb
  exact densityMixture_mappedTest_of_ae μ ν ξ U hU D hD hprob hlaw φ hφ hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarCubeBoundaryCost
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def scalarCubeLinearMap {α : Type*} [Fintype α] [DecidableEq α] (t : Finset α) :
    (Option α → ℝ) →L[ℝ] ℝ :=
  ∑ r : Option α, (booleanFeature r t : ℝ) • ContinuousLinearMap.proj r

theorem scalarCubeLinearMap_apply {α : Type*} [Fintype α] [DecidableEq α]
    (t : Finset α) (a : Option α → ℝ) : scalarCubeLinearMap t a = scalarCubeValue a t := by
  simp only [scalarCubeLinearMap, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, scalarCubeValue]

theorem scalarCubeLinearMap_single {α : Type*} [Fintype α] [DecidableEq α]
    (t : Finset α) (r : Option α) :
    scalarCubeLinearMap t (Pi.single r 1) = (booleanFeature r t : ℝ) := by
  rw [scalarCubeLinearMap_apply]
  simp [scalarCubeValue, Pi.single_apply, mul_ite]

theorem scalarCubeLinearMap_norm_le {α : Type*} [Fintype α] [DecidableEq α] (t : Finset α) :
    ‖scalarCubeLinearMap t‖ ≤ (Fintype.card α : ℝ) + 1 := by
  have h := clm_norm_le_card_mul_of_basis (scalarCubeLinearMap t) zero_le_one (fun r => by
    rw [scalarCubeLinearMap_single, Real.norm_eq_abs]
    exact booleanFeature_abs_le_one r t)
  simpa only [Fintype.card_option, Nat.cast_add, Nat.cast_one, mul_one] using h

theorem scalarCubeValue_fderiv_norm_le {α : Type*} [Fintype α] [DecidableEq α]
    (t : Finset α) (a : Option α → ℝ) :
    ‖fderiv ℝ (fun x => scalarCubeValue x t) a‖ ≤ (Fintype.card α : ℝ) + 1 := by
  have heq : (fun x => scalarCubeValue x t) = scalarCubeLinearMap t :=
    funext (fun x => (scalarCubeLinearMap_apply t x).symm)
  rw [heq, ContinuousLinearMap.fderiv]
  exact scalarCubeLinearMap_norm_le t

theorem scalarCubeFace_fderiv_norm_le {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) (a : Option α → ℝ) :
    ‖fderiv ℝ (scalarCubeFace i) a‖ ≤ (Fintype.card α : ℝ) + 1 := by
  rcases i with ⟨b, t⟩
  cases b with
  | false => exact scalarCubeValue_fderiv_norm_le t a
  | true =>
    change ‖fderiv ℝ (fun x => 1 - scalarCubeValue x t) a‖ ≤ _
    rw [fderiv_const_sub, norm_neg]
    exact scalarCubeValue_fderiv_norm_le t a

theorem scalarCubeBoundaryCutoff_compact (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (inequalityBoundaryCutoff (fun _ : Bool × Finset α => r) scalarCubeFace) := by
  apply inequalityBoundaryCutoff_compact _ (fun _ => hr) _ (fun i => (scalarCubeFace_contDiff i).continuous)
  rw [positiveInequalityDomain_scalarCubeFace]
  exact scalarCubeDomain_isBounded α

theorem scalarCubeBoundaryCutoff_fderiv_norm_le {α : Type*} [Fintype α] [DecidableEq α]
    (A : ℝ≥0) (hLip : LipschitzWith A Real.smoothTransition) {r : ℝ} (hr : 0 < r)
    (a : Option α → ℝ) :
    ‖fderiv ℝ (inequalityBoundaryCutoff (fun _ : Bool × Finset α => r) scalarCubeFace) a‖ ≤
      ((2 * 2 ^ Fintype.card α : ℕ) : ℝ) * ((A : ℝ) / r * ((Fintype.card α : ℝ) + 1)) := by
  apply (inequalityBoundaryCutoff_fderiv_norm_le A hLip _ (fun _ => hr)
    scalarCubeFace scalarCubeFace_contDiff a).trans
  calc
    _ ≤ ∑ _i : Bool × Finset α, (A : ℝ) / r * ((Fintype.card α : ℝ) + 1) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (scalarCubeFace_fderiv_norm_le i a)
        (div_nonneg A.coe_nonneg hr.le))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, scalarCubeFace_card, nsmul_eq_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarCubeBoundaryVolume
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

def scalarCubeFaceStrip {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) (u : ℝ) : Set (Option α → ℝ) :=
  scalarCubeDomain α ∩ {a | scalarCubeFace i a < u}

theorem scalarCubeFaceStrip_measurable {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) (u : ℝ) : MeasurableSet (scalarCubeFaceStrip i u) :=
  (scalarCubeDomain_isOpen α).measurableSet.inter
    (measurableSet_lt (scalarCubeFace_contDiff i).continuous.measurable measurable_const)

theorem scalarCubeFaceStrip_volume_lt_top {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) (u : ℝ) : volume (scalarCubeFaceStrip i u) < ⊤ :=
  (measure_mono Set.inter_subset_left).trans_lt (scalarCubeDomain_volume_lt_top α)

theorem scalarCubeFaceStrip_fiber_interval {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) (u : ℝ) (b : α → ℝ) :
    ∃ lo : ℝ, {y | scalarCubeJoin (b, y) ∈ scalarCubeFaceStrip i u} ⊆ Set.Ioo lo (lo + u) := by
  rcases i with ⟨side, t⟩
  cases side with
  | false =>
    refine ⟨-(∑ k ∈ t, b k), ?_⟩
    intro y hy
    have hpos := (hy.1 t).1
    have hupper := hy.2
    change scalarCubeValue (scalarCubeJoin (b, y)) t < u at hupper
    rw [scalarCubeJoin_value] at hpos hupper
    exact ⟨by linarith, by linarith⟩
  | true =>
    refine ⟨1 - (∑ k ∈ t, b k) - u, ?_⟩
    intro y hy
    have hpos := (hy.1 t).2
    have hlower := hy.2
    change 1 - scalarCubeValue (scalarCubeJoin (b, y)) t < u at hlower
    rw [scalarCubeJoin_value] at hpos hlower
    exact ⟨by linarith, by linarith⟩

theorem scalarCubeFaceStrip_fiber_volume_le {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) {u : ℝ} (hu : 0 ≤ u) (b : α → ℝ) :
    volume.real {y | scalarCubeJoin (b, y) ∈ scalarCubeFaceStrip i u} ≤ u := by
  obtain ⟨lo, hsub⟩ := scalarCubeFaceStrip_fiber_interval i u b
  have hlen : volume.real (Set.Ioo lo (lo + u)) = u := by
    rw [Real.volume_real_Ioo]
    simpa only [add_sub_cancel_left] using max_eq_left hu
  exact (measureReal_mono (μ := volume) hsub (by simp [Real.volume_Ioo])).trans_eq hlen

theorem scalarCubeFaceStrip_base_bound {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) (u : ℝ) {z : (α → ℝ) × ℝ}
    (hz : scalarCubeJoin z ∈ scalarCubeFaceStrip i u) : z.1 ∈ Metric.closedBall (0 : α → ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro k
  have h := (scalarCubeDomain_coordinate_abs_lt_one hz.1 (some k)).le
  simpa only [scalarCubeJoin_some, Real.norm_eq_abs] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem scalarCubeFaceStrip_volume_le {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (scalarCubeFaceStrip i u) ≤ (2 : ℝ) ^ Fintype.card α * u := by
  let s : Set ((α → ℝ) × ℝ) := scalarCubeJoin ⁻¹' scalarCubeFaceStrip i u
  have hs : MeasurableSet s := (scalarCubeFaceStrip_measurable i u).preimage (scalarCubeJoin_measurable α)
  have hpres := scalarCubeJoin_measurePreserving α
  have hmass : volume s = volume (scalarCubeFaceStrip i u) :=
    hpres.measure_preimage (scalarCubeFaceStrip_measurable i u).nullMeasurableSet
  have hreal : volume.real s = volume.real (scalarCubeFaceStrip i u) :=
    hpres.measureReal_preimage (scalarCubeFaceStrip_measurable i u).nullMeasurableSet
  have hsfin : (volume : Measure ((α → ℝ) × ℝ)) s ≠ ⊤ := by
    rw [hmass]
    exact (scalarCubeFaceStrip_volume_lt_top i u).ne
  have h := product_measureReal_le_of_fiber_bound
    (volume : Measure (α → ℝ)) (volume : Measure ℝ) s hs hsfin
    (Metric.closedBall (0 : α → ℝ) 1) measurableSet_closedBall
    (isCompact_closedBall _ _).measure_ne_top
    (fun z hz => scalarCubeFaceStrip_base_bound i u hz)
    (scalarCubeFaceStrip_fiber_volume_le i hu)
  change volume.real s ≤ _ at h
  rw [hreal] at h
  have hbase : volume.real (Metric.closedBall (0 : α → ℝ) 1) = (2 : ℝ) ^ Fintype.card α := by
    rw [measureReal_def, Real.volume_pi_closedBall _ (by norm_num)]
    simp
  rw [hbase] at h
  exact h

theorem scalarCubeFaceStrip_weighted_volume_le {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) {u : ℝ} (hu : 0 ≤ u) :
    (∫ _ in scalarCubeFaceStrip i u, scalarCubeDomainDensity α) ≤
      scalarCubeDomainDensity α * (2 : ℝ) ^ Fintype.card α * u := by
  rw [setIntegral_const, smul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (scalarCubeFaceStrip_volume_le i hu)
    (scalarCubeDomainDensity_pos α).le
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MonomialArrayJet
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def monomialArrayPolynomial {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (a : J → ℝ) : MvPolynomial K ℝ :=
  ∑ j, MvPolynomial.monomial (e j) (a j)

theorem monomialArrayPolynomial_eval {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (a : J → ℝ) (x : K → ℝ) :
    MvPolynomial.eval x (monomialArrayPolynomial e a) =
      ∑ j, a j*∏ k ∈ (e j).support, x k^e j k := by
  simp only [monomialArrayPolynomial, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]

theorem monomialArrayPolynomial_coeff {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (he : Function.Injective e) (a : J → ℝ) (j : J) :
    (monomialArrayPolynomial e a).coeff (e j) = a j := by
  classical
  simp only [monomialArrayPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    he.eq_iff]
  simp

theorem monomialArrayPolynomial_coeff_zero_of_not_mem {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (a : J → ℝ) (m : K →₀ ℕ) (hm : ∀ j, e j ≠ m) :
    (monomialArrayPolynomial e a).coeff m = 0 := by
  classical
  simp only [monomialArrayPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  exact Finset.sum_eq_zero (fun j _ => ite_eq_right (hm j))

theorem realJetMatrix_monomialArray {α K O J : Type*} [DecidableEq α] [Fintype J]
    (e : J → K →₀ ℕ) (vertices : Finset α → K → ℝ) (rows : O → Finset α)
    (a : J → ℝ) (o : O) :
    (realJetMatrix (fun j => MvPolynomial.monomial (e j) 1) vertices rows *ᵥ a) o =
      booleanCoefficient (fun t => MvPolynomial.eval (vertices t) (monomialArrayPolynomial e a)) (rows o) := by
  rw [realJetMatrix_apply_coefficients]
  simp only [MvPolynomial.C_mul_monomial, mul_one, monomialArrayPolynomial]

theorem monomialArrayPolynomial_rescale {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (a : J → ℝ) (scale x : K → ℝ) (H : ℝ)
    (hH : H ≠ 0) (hscale : ∀ k, scale k ≠ 0) :
    MvPolynomial.eval (fun k => scale k*x k)
      (monomialArrayPolynomial e (fun j => H*a j/monomialScale scale (e j)))/H =
      MvPolynomial.eval x (monomialArrayPolynomial e a) := by
  rw [monomialArrayPolynomial_eval, monomialArrayPolynomial_eval, Finset.sum_div]
  exact Finset.sum_congr rfl (fun j _ => normalizedMonomialTerm (e j) scale x H (a j) hH hscale)

theorem monomialArrayPolynomial_jet_rescale {J K α : Type*} [Fintype J] [DecidableEq α]
    (e : J → K →₀ ℕ) (a : J → ℝ) (scale : K → ℝ) (vertices : Finset α → K → ℝ)
    (H : ℝ) (hH : H ≠ 0) (hscale : ∀ k, scale k ≠ 0) (s : Finset α) :
    booleanCoefficient (fun t => MvPolynomial.eval (fun k => scale k*vertices t k)
      (monomialArrayPolynomial e (fun j => H*a j/monomialScale scale (e j)))) s/H =
      booleanCoefficient (fun t => MvPolynomial.eval (vertices t) (monomialArrayPolynomial e a)) s := by
  rw [← booleanCoefficient_div]
  simp_rw [monomialArrayPolynomial_rescale e a scale _ H hH hscale]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.DenseProductPowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def denseProductBudget : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, B => 512*B^2*(denseProductBudget n (16*B^2)+1)

theorem denseProductBudget_pos (n B : ℕ) (hB : 1 ≤ B) : 0 < denseProductBudget n B := by
  have hBp : 0 < B := by omega
  cases n <;> simp only [denseProductBudget] <;> positivity

theorem denseProductBudget_step_bounds (n B : ℕ) (hB : 1 ≤ B) :
    8*B ≤ denseProductBudget (n+1) B ∧
    denseProductBudget n (16*B^2) ≤ denseProductBudget (n+1) B ∧
    256*B^2 ≤ denseProductBudget (n+1) B ∧
    384*B^2*denseProductBudget n (16*B^2) ≤ denseProductBudget (n+1) B ∧
    8*B*denseProductBudget n (16*B^2) ≤ denseProductBudget (n+1) B := by
  let C := denseProductBudget n (16*B^2)
  have hC : 1 ≤ C := denseProductBudget_pos n (16*B^2) (by nlinarith)
  have hsq : B ≤ B^2 := by nlinarith
  have hs1 : 1 ≤ B^2 := by nlinarith
  have hBC : B*C ≤ B^2*C := Nat.mul_le_mul_right C hsq
  have hBC' : B ≤ B^2*C := hsq.trans (le_mul_of_one_le_right (Nat.zero_le _) hC)
  have hCC : C ≤ B^2*C := le_mul_of_one_le_left (Nat.zero_le C) hs1
  have hsqC : B^2 ≤ B^2*C := le_mul_of_one_le_right (Nat.zero_le _) hC
  have hlarge : 384*B^2*C ≤ 512*B^2*(C+1) := by nlinarith [Nat.zero_le (B^2*C)]
  change 8*B ≤ 512*B^2*(C+1) ∧ C ≤ 512*B^2*(C+1) ∧
    256*B^2 ≤ 512*B^2*(C+1) ∧ 384*B^2*C ≤ 512*B^2*(C+1) ∧
    8*B*C ≤ 512*B^2*(C+1)
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  exact ⟨hlarge, by nlinarith⟩

def denseProductExponent : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*denseProductExponent n+2

def denseProductConstant : ℕ → ℕ
  | 0 => 1
  | n+1 => 512*(denseProductConstant n*16^denseProductExponent n+1)

theorem denseProductConstant_pos (n : ℕ) : 0 < denseProductConstant n := by
  cases n <;> simp only [denseProductConstant] <;> positivity

theorem denseProductBudget_le_power (n B : ℕ) (hB : 1 ≤ B) :
    denseProductBudget n B ≤ denseProductConstant n*B^denseProductExponent n := by
  induction n generalizing B with
  | zero => simp [denseProductBudget, denseProductConstant, denseProductExponent]
  | succ n ih =>
    have hB' : 1 ≤ 16*B^2 := by nlinarith
    have hp : 1 ≤ B^(2*denseProductExponent n) := by
      have := pow_pos (show 0 < B by omega) (2*denseProductExponent n)
      omega
    calc
      _ ≤ 512*B^2*(denseProductConstant n*(16*B^2)^denseProductExponent n+1) := by
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (ih (16*B^2) hB') 1)
      _ = 512*B^2*(denseProductConstant n*16^denseProductExponent n*B^(2*denseProductExponent n)+1) := by
        rw [mul_pow, ← pow_mul]
        ring
      _ ≤ 512*B^2*(denseProductConstant n*16^denseProductExponent n*B^(2*denseProductExponent n)+
          B^(2*denseProductExponent n)) := by gcongr
      _ = denseProductConstant (n+1)*B^denseProductExponent (n+1) := by
        simp only [denseProductConstant, denseProductExponent, pow_add, pow_two]
        ring

end Erdos3

end

section

namespace Erdos3

def denseProductDensityConstant (e : ℕ) : ℕ :=
  denseProductConstant e * 2^denseProductExponent e

noncomputable def denseProductDensityBudget (e : ℕ) (η : ℝ) : ℝ :=
  (denseProductDensityConstant e : ℝ)/η^denseProductExponent e

theorem denseProductExponent_add_two (e : ℕ) :
    denseProductExponent e + 2 = 2^(e+1) := by
  induction e with
  | zero => norm_num [denseProductExponent]
  | succ e ih =>
    simp only [denseProductExponent, pow_succ] at *
    omega

theorem denseProductDensityBudget_pos (e : ℕ) {η : ℝ} (hη : 0 < η) :
    0 < denseProductDensityBudget e η := by
  have hc : 0 < denseProductConstant e := denseProductConstant_pos e
  unfold denseProductDensityBudget denseProductDensityConstant
  positivity

theorem reciprocal_density_ceil {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    1 ≤ ⌈1/η⌉₊ ∧ 1/(⌈1/η⌉₊ : ℝ) ≤ η ∧ (⌈1/η⌉₊ : ℝ) ≤ 2/η := by
  have hpos : 1 ≤ ⌈1/η⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hceilpos : (0 : ℝ) < ⌈1/η⌉₊ := by exact_mod_cast hpos
  have hle := Nat.le_ceil (1/η)
  have hnear := (Nat.ceil_lt_add_one (show 0 ≤ 1/η by positivity)).le
  refine ⟨hpos, ?_, ?_⟩
  · apply (div_le_iff₀ hceilpos).mpr
    nlinarith [(div_le_iff₀ hη).mp hle]
  · have hone : 1 ≤ 1/η := (le_div_iff₀ hη).mpr (by simpa using hη1)
    calc
      _ ≤ 1/η+1 := hnear
      _ ≤ 1/η+1/η := add_le_add le_rfl hone
      _ = 2/η := by ring

theorem denseProductBudget_ceil_le (e : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    (denseProductBudget e ⌈1/η⌉₊ : ℝ) ≤ denseProductDensityBudget e η := by
  obtain ⟨hB, _, hceil⟩ := reciprocal_density_ceil hη hη1
  calc
    (denseProductBudget e ⌈1/η⌉₊ : ℝ) ≤
        (denseProductConstant e : ℝ)*(⌈1/η⌉₊ : ℝ)^denseProductExponent e := by
      exact_mod_cast denseProductBudget_le_power e ⌈1/η⌉₊ hB
    _ ≤ (denseProductConstant e : ℝ)*(2/η)^denseProductExponent e := by gcongr
    _ = denseProductDensityBudget e η := by
      simp only [denseProductDensityBudget, denseProductDensityConstant, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_ofNat, div_pow]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BooleanSelectedDerivativeBound
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem imageTranslationBound_of_weighted_fields
    (U : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 1 U)
    (w : (κ → ℝ) → ℝ) (hw : Measurable w) (hwi : Integrable w) (hw0 : ∀ x, 0 ≤ w x)
    (Q : ι → κ → (κ → ℝ) → ℝ) (hQ : ∀ i j, ContDiff ℝ 1 (Q i j))
    (hs : ∀ i j, HasCompactSupport (Q i j))
    (hcolumn : ∀ i x, fderiv ℝ U x (fun j => Q i j x) = w x • Pi.single i 1)
    (B : ι → ℝ≥0) (hdiv : ∀ i, (∫ x, |coordinateDivergence (Q i) x|) ≤ B i) :
    ImageTranslationBound (realDensityMeasure volume w) U (∑ i, B i) := by
  let : IsFiniteMeasure (realDensityMeasure volume w) := realDensityMeasure_finite volume w hwi hw0
  apply imageTranslationBound_of_coordinate_derivatives _ U hU.continuous.measurable B
  intro φ hc _ hb i
  exact weighted_image_derivative_bound U hU w hw hw0 (Q i) (hQ i) (hs i)
    (Pi.single i 1) (hcolumn i) (hdiv i) φ (hc.of_le (by simp)) hb

theorem imageTranslationBound_of_right_inverse_fields
    (U : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 1 U)
    (w : (κ → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (hws : HasCompactSupport w) (hw0 : ∀ x, 0 ≤ w x)
    (V : ι → κ → (κ → ℝ) → ℝ) (hV : ∀ i j, ContDiff ℝ 1 (V i j))
    (hcolumn : ∀ i x, w x ≠ 0 → fderiv ℝ U x (fun j => V i j x) = Pi.single i 1)
    (B : ι → ℝ≥0)
    (hdiv : ∀ i, (∫ x, |coordinateDivergence (fun j x => w x * V i j x) x|) ≤ B i) :
    ImageTranslationBound (realDensityMeasure volume w) U (∑ i, B i) := by
  apply imageTranslationBound_of_weighted_fields U hU w hw.continuous.measurable
    (hw.continuous.integrable_of_hasCompactSupport hws) hw0
    (fun i j x => w x * V i j x) (fun i j => hw.mul (hV i j)) (fun _ _ => hws.mul_right)
    _ B hdiv
  intro i x
  change fderiv ℝ U x (w x • (fun j => V i j x)) = _
  rw [map_smul]
  by_cases hx : w x = 0
  · simp only [hx, zero_smul]
  · rw [hcolumn i x hx]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem divergence_image_comparison
    (ρ χ : (κ → ℝ) → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρmass : (∫ x, ρ x) = 1)
    (hχ : Measurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (F : Fin 2 → (κ → ℝ) → (ι → ℝ)) (hF : ∀ t, ContDiff ℝ 1 (F t))
    (Q : Fin 2 → ι → κ → (κ → ℝ) → ℝ)
    (hQ : ∀ t i j, ContDiff ℝ 1 (Q t i j)) (hs : ∀ t i j, HasCompactSupport (Q t i j))
    (hcolumn : ∀ t i x, fderiv ℝ (F t) x (fun j => Q t i j x) = (ρ x * χ x) • Pi.single i 1)
    (B : ℝ≥0) (hdiv : ∀ t i, (∫ x, |coordinateDivergence (Q t i) x|) ≤ B)
    {ε η : ℝ} (hε : 0 ≤ ε) (hcut : (∫ x, ρ x * (1 - χ x)) ≤ η)
    (hclose : ∀ x, ρ x * χ x ≠ 0 → dist (F 0 x) (F 1 x) ≤ ε)
    (δ : ℝ) (hδ : 0 < δ) (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, ρ x * φ (F 0 x)) - ∫ x, ρ x * φ (F 1 x)| ≤
      2 * η + 2 * (Fintype.card ι : ℝ) * B * δ + 2 * (Fintype.card ι : ℝ) * ε / δ := by
  let μ := realDensityMeasure volume ρ
  let : IsProbabilityMeasure μ := realDensityMeasure_probability volume ρ hρi hρ0 hρmass
  have hwi : Integrable (fun x => ρ x * χ x) := hρi.mul_bdd hχ.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (hχ01 x).1]
      exact (hχ01 x).2))
  have hT (t : Fin 2) : ImageTranslationBound (realDensityMeasure μ χ) (F t)
      ((Fintype.card ι : ℝ≥0) * B) := by
    rw [realDensityMeasure_mul volume ρ χ hρ hχ hρ0]
    have h := imageTranslationBound_of_weighted_fields (F t) (hF t) (fun x => ρ x * χ x)
      (hρ.mul hχ) hwi (fun x => mul_nonneg (hρ0 x) (hχ01 x).1) (Q t) (hQ t) (hs t)
      (hcolumn t) (fun _ => B) (hdiv t)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have hcut' : (∫ x, 1 - χ x ∂μ) ≤ η := by
    rw [realDensityMeasure_integral volume ρ hρ hρ0]
    exact hcut
  have hclose' : ∀ᵐ x ∂realDensityMeasure μ χ, dist (F 0 x) (F 1 x) ≤ ε := by
    rw [realDensityMeasure_mul volume ρ χ hρ hχ hρ0]
    exact ae_realDensityMeasure_of_forall_nonzero volume _ (hρ.mul hχ) _ hclose
  have h := cutoff_box_image_comparison μ χ hχ hχ01 (F 0) (F 1)
    (hF 0).continuous.measurable (hF 1).continuous.measurable _ _ (hT 0) (hT 1)
    hε hcut' hclose' δ hδ φ hφ hbound
  unfold mappedTest at h
  rw [realDensityMeasure_integral volume ρ hρ hρ0, realDensityMeasure_integral volume ρ hρ hρ0] at h
  apply h.trans_eq
  push_cast
  ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators ContDiff

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]

theorem local_weighted_image_derivative_identity
    (U : (κ → ℝ) → (ι → ℝ)) (w : (κ → ℝ) → ℝ)
    (hU : ∀ x ∈ tsupport w, ContDiffAt ℝ 1 U x)
    (Q : κ → (κ → ℝ) → ℝ) (hQ : ∀ j, ContDiff ℝ 1 (Q j))
    (hs : ∀ j, HasCompactSupport (Q j)) (hQs : ∀ j, tsupport (Q j) ⊆ tsupport w)
    (z : ι → ℝ) (hcolumn : ∀ x, fderiv ℝ U x (fun j => Q j x) = w x • z)
    (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ x, w x * fderiv ℝ φ (U x) z) = -∫ x, coordinateDivergence Q x * φ (U x) := by
  have hpoint (x : κ → ℝ) : fderiv ℝ (fun x => φ (U x)) x (fun j => Q j x) =
      w x * fderiv ℝ φ (U x) z := by
    by_cases hx : x ∈ tsupport w
    · change fderiv ℝ (φ ∘ U) x (fun j => Q j x) = _
      rw [fderiv_comp x (hφ.differentiable (by norm_num) _) ((hU x hx).differentiableAt (by norm_num)),
        ContinuousLinearMap.comp_apply, hcolumn, map_smul, smul_eq_mul]
    · have hw0 : w x = 0 := image_eq_zero_of_notMem_tsupport hx
      have hQ0 : (fun j => Q j x) = 0 := funext fun j =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (hQs j h))
      rw [hQ0, map_zero, hw0, zero_mul]
  have h := local_coordinate_vectorField_integration_by_parts Q hQ hs (fun x => φ (U x))
    (fun j x hx => hφ.contDiffAt.comp x (hU x (hQs j hx)))
  simpa only [hpoint] using h

theorem local_weighted_image_derivative_bound
    (U : (κ → ℝ) → (ι → ℝ)) (w : (κ → ℝ) → ℝ)
    (hU : ∀ x ∈ tsupport w, ContDiffAt ℝ 1 U x) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (Q : κ → (κ → ℝ) → ℝ) (hQ : ∀ j, ContDiff ℝ 1 (Q j))
    (hs : ∀ j, HasCompactSupport (Q j)) (hQs : ∀ j, tsupport (Q j) ⊆ tsupport w)
    (z : ι → ℝ) (hcolumn : ∀ x, fderiv ℝ U x (fun j => Q j x) = w x • z)
    {B : ℝ} (hdiv : (∫ x, |coordinateDivergence Q x|) ≤ B)
    (φ : (ι → ℝ) → ℝ) (hφ : ContDiff ℝ 1 φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |∫ x, fderiv ℝ φ (U x) z ∂realDensityMeasure volume w| ≤ B := by
  rw [realDensityMeasure_integral volume w hw hw0,
    local_weighted_image_derivative_identity U w hU Q hQ hs hQs z hcolumn φ hφ, abs_neg]
  have hi : Integrable (coordinateDivergence Q) volume :=
    (coordinateDivergence_continuous Q hQ).integrable_of_hasCompactSupport
      (coordinateDivergence_hasCompactSupport Q hs)
  have hnorm : Integrable (fun x => |coordinateDivergence Q x|) := by
    simpa only [Real.norm_eq_abs] using hi.norm
  have hp (x : κ → ℝ) : ‖coordinateDivergence Q x * φ (U x)‖ ≤ |coordinateDivergence Q x| := by
    rw [norm_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hbound _) (abs_nonneg _)).trans_eq (mul_one _)
  have h := norm_integral_le_of_norm_le hnorm (Filter.Eventually.of_forall hp)
  rw [Real.norm_eq_abs] at h
  exact h.trans hdiv

theorem imageTranslationBound_of_local_weighted_fields [DecidableEq ι]
    (U : (κ → ℝ) → (ι → ℝ)) (hm : Measurable U) (w : (κ → ℝ) → ℝ)
    (hU : ∀ x ∈ tsupport w, ContDiffAt ℝ 1 U x)
    (hw : Measurable w) (hwi : Integrable w) (hw0 : ∀ x, 0 ≤ w x)
    (Q : ι → κ → (κ → ℝ) → ℝ) (hQ : ∀ i j, ContDiff ℝ 1 (Q i j))
    (hs : ∀ i j, HasCompactSupport (Q i j)) (hQs : ∀ i j, tsupport (Q i j) ⊆ tsupport w)
    (hcolumn : ∀ i x, fderiv ℝ U x (fun j => Q i j x) = w x • Pi.single i 1)
    (B : ι → ℝ≥0) (hdiv : ∀ i, (∫ x, |coordinateDivergence (Q i) x|) ≤ B i) :
    ImageTranslationBound (realDensityMeasure volume w) U (∑ i, B i) := by
  let : IsFiniteMeasure (realDensityMeasure volume w) := realDensityMeasure_finite volume w hwi hw0
  apply imageTranslationBound_of_coordinate_derivatives _ U hm B
  intro φ hc _ hb i
  exact local_weighted_image_derivative_bound U w hU hw hw0 (Q i) (hQ i) (hs i) (hQs i)
    (Pi.single i 1) (hcolumn i) (hdiv i) φ (hc.of_le (by simp)) hb

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Topology NNReal BigOperators

theorem contDiff_mul_of_local_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ∀ x ∈ tsupport f, ContDiffAt ℝ 1 g x) : ContDiff ℝ 1 (fun x => f x * g x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.contDiffAt.mul (hg x hx)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hx
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

noncomputable def selectedDerivative (U : (κ → ℝ) → (ι → ℝ))
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (x : κ → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (fderiv ℝ U x).comp J

noncomputable def selectedInverseField (U : (κ → ℝ) → (ι → ℝ))
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (i : ι) (j : κ) (x : κ → ℝ) : ℝ :=
  J ((selectedDerivative U J x).inverse (Pi.single i 1)) j

theorem selectedInverseField_contDiffAt (U : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 2 U)
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) {x : κ → ℝ}
    (hx : (selectedDerivative U J x).IsInvertible) (i : ι) (j : κ) :
    ContDiffAt ℝ 1 (selectedInverseField U J i j) x := by
  have hA : ContDiff ℝ 1 (selectedDerivative U J) :=
    (hU.fderiv_right (by norm_num)).clm_comp contDiff_const
  have hi : ContDiffAt ℝ 1 (fun y => (selectedDerivative U J y).inverse) x :=
    hx.contDiffAt_map_inverse.comp x hA.contDiffAt
  have hv : ContDiffAt ℝ 1 (fun y => J ((selectedDerivative U J y).inverse (Pi.single i 1))) x :=
    J.contDiff.contDiffAt.comp x (hi.clm_apply contDiffAt_const)
  exact (contDiffAt_apply ℝ (fun _ => ℝ) j _).comp x hv

omit [Fintype κ] [Fintype ι] in
theorem selectedInverseField_column (U : (κ → ℝ) → (ι → ℝ))
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) {x : κ → ℝ}
    (hx : (selectedDerivative U J x).IsInvertible) (i : ι) :
    fderiv ℝ U x (fun j => selectedInverseField U J i j x) = Pi.single i 1 := by
  change selectedDerivative U J x ((selectedDerivative U J x).inverse (Pi.single i 1)) = _
  exact hx.self_apply_inverse _

theorem selectedWeightedField_spec (U : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 2 U)
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (w : (κ → ℝ) → ℝ) (hw : ContDiff ℝ 1 w)
    (hws : HasCompactSupport w)
    (hinv : ∀ x ∈ tsupport w, (selectedDerivative U J x).IsInvertible) :
    (∀ i j, ContDiff ℝ 1 (fun x => w x * selectedInverseField U J i j x)) ∧
      (∀ i j, HasCompactSupport (fun x => w x * selectedInverseField U J i j x)) ∧
      (∀ i x, fderiv ℝ U x (fun j => w x * selectedInverseField U J i j x) = w x • Pi.single i 1) := by
  refine ⟨fun i j => contDiff_mul_of_local_right hw (fun x hx =>
      selectedInverseField_contDiffAt U hU J (hinv x hx) i j),
    fun _ _ => hws.mul_right, ?_⟩
  intro i x
  change fderiv ℝ U x (w x • (fun j => selectedInverseField U J i j x)) = _
  rw [map_smul]
  by_cases hx : w x = 0
  · simp only [hx, zero_smul]
  · rw [selectedInverseField_column U J (hinv x (subset_tsupport w hx))]

theorem imageTranslationBound_of_selected_inverse [DecidableEq κ]
    (U : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 2 U)
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (w : (κ → ℝ) → ℝ) (hw : ContDiff ℝ 1 w)
    (hws : HasCompactSupport w) (hw0 : ∀ x, 0 ≤ w x)
    (hinv : ∀ x ∈ tsupport w, (selectedDerivative U J x).IsInvertible) (B : ι → ℝ≥0)
    (hdiv : ∀ i, (∫ x, |coordinateDivergence (fun j x => w x * selectedInverseField U J i j x) x|) ≤ B i) :
    ImageTranslationBound (realDensityMeasure volume w) U (∑ i, B i) := by
  obtain ⟨hc, hs, hcolumn⟩ := selectedWeightedField_spec U hU J w hw hws hinv
  exact imageTranslationBound_of_weighted_fields U (hU.of_le (by norm_num)) w
    hw.continuous.measurable (hw.continuous.integrable_of_hasCompactSupport hws) hw0
    (fun i j x => w x * selectedInverseField U J i j x) hc hs hcolumn B hdiv

end Erdos3

end

section

namespace Erdos3

noncomputable def booleanSelectedInjection {B O F α : Type*}
    [Fintype O] [DecidableEq B] [DecidableEq F] [DecidableEq α]
    (block : O → B) (v : F) (r : O → Option α) :
    (O → ℝ) →L[ℝ] (BlockParameter B F α → ℝ) :=
  coordinateInjection (fun col => (block col, v, r col))

theorem booleanSelectedInjection_norm_le {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq F] [DecidableEq α]
    (block : O → B) (hblock : Function.Injective block) (v : F) (r : O → Option α) :
    ‖booleanSelectedInjection block v r‖ ≤ 1 := by
  apply coordinateInjection_norm_le
  intro i j hij
  exact hblock (congrArg Prod.fst hij)

theorem booleanSelectedDerivative_eq {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α)
    (a : BlockParameter B F α → ℝ) :
    selectedDerivative (booleanSamplerMap (F := F) c sets) (booleanSelectedInjection block v r) a =
      matrixSupCLM ((booleanSelectedMinor c sets block v r).map (MvPolynomial.eval a)) := by
  unfold selectedDerivative booleanSelectedInjection
  rw [clm_coordinateInjection_matrix]
  apply congrArg matrixSupCLM
  funext row col
  exact booleanSelectedMinor_fderiv c sets block v r a row col

noncomputable def productMinorInverseBound (j q h : ℕ) (C R κ : ℝ) : ℝ :=
  j * (j.factorial * (productMinorEntryBound q h C R) ^ (j - 1) / κ)

theorem productMinorInverseBound_nonneg (j q h : ℕ) {C R κ : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hκ : 0 ≤ κ) :
    0 ≤ productMinorInverseBound j q h C R κ := by
  have hH := productMinorEntryBound_nonneg q h hC hR
  unfold productMinorInverseBound
  positivity

theorem boolean_selected_inverse_bound {B O α : Type*}
    [Fintype B] [Fintype O] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) {h : ℕ}
    (v : Fin h) (r : O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    (a : BlockParameter B (Fin h) α → ℝ) {C R κ : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hc : ∀ o, |c (block o)| ≤ C) (ha : ∀ j, |a j| ≤ R)
    (hκ : 0 < κ)
    (hdet : κ ≤ |((booleanSelectedMinor c sets block v r).map (MvPolynomial.eval a)).det|) :
    (selectedDerivative (booleanSamplerMap c sets) (booleanSelectedInjection block v r) a).IsInvertible ∧
      ‖(selectedDerivative (booleanSamplerMap c sets) (booleanSelectedInjection block v r) a).inverse‖ ≤
        productMinorInverseBound (Fintype.card O) (Fintype.card α) h C R κ := by
  rw [booleanSelectedDerivative_eq]
  exact matrixSupCLM_inverse_norm_le _ (productMinorEntryBound_nonneg _ _ hC hR)
    (booleanSelectedMinor_entry_bound c sets block v r hcard a hC hR hc ha) hκ hdet

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

theorem selectedInverseField_contDiffAt_of_local
    (U : (κ → ℝ) → (ι → ℝ)) (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) {x : κ → ℝ}
    (hU : ContDiffAt ℝ 2 U x) (hx : (selectedDerivative U J x).IsInvertible) (i : ι) (j : κ) :
    ContDiffAt ℝ 1 (selectedInverseField U J i j) x := by
  have hA : ContDiffAt ℝ 1 (selectedDerivative U J) x :=
    (hU.fderiv_right (by norm_num)).clm_comp contDiffAt_const
  have hi : ContDiffAt ℝ 1 (fun y => (selectedDerivative U J y).inverse) x :=
    hx.contDiffAt_map_inverse.comp x hA
  have hv : ContDiffAt ℝ 1 (fun y => J ((selectedDerivative U J y).inverse (Pi.single i 1))) x :=
    J.contDiff.contDiffAt.comp x (hi.clm_apply contDiffAt_const)
  exact (contDiffAt_apply ℝ (fun _ => ℝ) j _).comp x hv

theorem local_selectedWeightedField_spec
    (U : (κ → ℝ) → (ι → ℝ)) (J : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (w : (κ → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (hws : HasCompactSupport w)
    (hU : ∀ x ∈ tsupport w, ContDiffAt ℝ 2 U x)
    (hinv : ∀ x ∈ tsupport w, (selectedDerivative U J x).IsInvertible) :
    (∀ i j, ContDiff ℝ 1 (fun x => w x * selectedInverseField U J i j x)) ∧
      (∀ i j, HasCompactSupport (fun x => w x * selectedInverseField U J i j x)) ∧
      (∀ i j, tsupport (fun x => w x * selectedInverseField U J i j x) ⊆ tsupport w) ∧
      (∀ i x, fderiv ℝ U x (fun j => w x * selectedInverseField U J i j x) = w x • Pi.single i 1) := by
  refine ⟨fun i j => contDiff_mul_of_local_right hw (fun x hx =>
      selectedInverseField_contDiffAt_of_local U J (hU x hx) (hinv x hx) i j),
    fun _ _ => hws.mul_right, ?_, ?_⟩
  · intro i j
    exact tsupport_smul_subset_left w (selectedInverseField U J i j)
  · intro i x
    change fderiv ℝ U x (w x • (fun j => selectedInverseField U J i j x)) = _
    rw [map_smul]
    by_cases hx : w x = 0
    · simp only [hx, zero_smul]
    · rw [selectedInverseField_column U J (hinv x (subset_tsupport w hx))]

theorem imageTranslationBound_of_local_selected_inverse [DecidableEq κ]
    (U : (κ → ℝ) → (ι → ℝ)) (hm : Measurable U) (J : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (w : (κ → ℝ) → ℝ) (hw : ContDiff ℝ 1 w) (hws : HasCompactSupport w) (hw0 : ∀ x, 0 ≤ w x)
    (hU : ∀ x ∈ tsupport w, ContDiffAt ℝ 2 U x)
    (hinv : ∀ x ∈ tsupport w, (selectedDerivative U J x).IsInvertible) (B : ι → ℝ≥0)
    (hdiv : ∀ i, (∫ x, |coordinateDivergence (fun j x => w x * selectedInverseField U J i j x) x|) ≤ B i) :
    ImageTranslationBound (realDensityMeasure volume w) U (∑ i, B i) := by
  obtain ⟨hc, hs, hQs, hcolumn⟩ := local_selectedWeightedField_spec U J w hw hws hU hinv
  exact imageTranslationBound_of_local_weighted_fields U hm w
    (fun x hx => (hU x hx).of_le (by norm_num)) hw.continuous.measurable
    (hw.continuous.integrable_of_hasCompactSupport hws) hw0
    (fun i j x => w x * selectedInverseField U J i j x) hc hs hQs hcolumn B hdiv

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem selected_inverse_image_comparison_sqrt
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (ρ χ : (κ → ℝ) → ℝ) (hρ : Measurable ρ) (hρi : Integrable ρ)
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρmass : (∫ x, ρ x) = 1)
    (hχ : Measurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hw : ContDiff ℝ 1 (fun x => ρ x * χ x)) (hws : HasCompactSupport (fun x => ρ x * χ x))
    (F : Fin 2 → (κ → ℝ) → (ι → ℝ)) (hF : ∀ t, ContDiff ℝ 2 (F t))
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (hinv : ∀ t x, x ∈ tsupport (fun x => ρ x * χ x) → (selectedDerivative (F t) J x).IsInvertible)
    (B : ℝ≥0) (hB : 0 < (B : ℝ))
    (hdiv : ∀ t i, (∫ x, |coordinateDivergence
      (fun j x => (ρ x * χ x) * selectedInverseField (F t) J i j x) x|) ≤ B)
    {ε η : ℝ} (hε : 0 < ε) (hcut : (∫ x, ρ x * (1 - χ x)) ≤ η)
    (hclose : ∀ x, ρ x * χ x ≠ 0 → dist (F 0 x) (F 1 x) ≤ ε)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |(∫ x, ρ x * φ (F 0 x)) - ∫ x, ρ x * φ (F 1 x)| ≤
      2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by
  have hfields (t : Fin 2) := selectedWeightedField_spec (F t) (hF t) J
    (fun x => ρ x * χ x) hw hws (hinv t)
  have h := divergence_image_comparison ρ χ hρ hρi hρ0 hρmass hχ hχ01 F
    (fun t => (hF t).of_le (by norm_num))
    (fun t i j x => (ρ x * χ x) * selectedInverseField (F t) J i j x)
    (fun t => (hfields t).1) (fun t => (hfields t).2.1) (fun t => (hfields t).2.2)
    B hdiv hε.le hcut hclose (Real.sqrt (ε / (B : ℝ)))
    (Real.sqrt_pos.mpr (div_pos hε hB)) φ hφ hbound
  apply h.trans_eq
  have hbal := sqrt_smoothing_balance hB hε
  calc
    2 * η + 2 * (Fintype.card ι : ℝ) * B * Real.sqrt (ε / (B : ℝ)) +
        2 * (Fintype.card ι : ℝ) * ε / Real.sqrt (ε / (B : ℝ)) =
      2 * η + 2 * (Fintype.card ι : ℝ) *
        ((B : ℝ) * Real.sqrt (ε / (B : ℝ)) + ε / Real.sqrt (ε / (B : ℝ))) := by ring
    _ = 2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt ((B : ℝ) * ε) := by rw [hbal]; ring

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem selectedDerivative_sub_norm_le
    (U V : (κ → ℝ) → (ι → ℝ)) (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (x : κ → ℝ) :
    ‖selectedDerivative V J x - selectedDerivative U J x‖ ≤
      ‖fderiv ℝ V x - fderiv ℝ U x‖ * ‖J‖ := by
  unfold selectedDerivative
  rw [← ContinuousLinearMap.sub_comp]
  exact (fderiv ℝ V x - fderiv ℝ U x).opNorm_comp_le J

theorem selected_inverse_perturbation
    (U V : (κ → ℝ) → (ι → ℝ)) (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (x : κ → ℝ)
    (hinv : (selectedDerivative U J x).IsInvertible) (K : ℝ≥0)
    (hK : ‖(selectedDerivative U J x).inverse‖ ≤ K)
    (hsmall : (K : ℝ) * (‖fderiv ℝ V x - fderiv ℝ U x‖ * ‖J‖) ≤ 1 / 2) :
    (selectedDerivative V J x).IsInvertible ∧
      ‖(selectedDerivative V J x).inverse‖ ≤ 2 * (K : ℝ) := by
  apply inverse_perturbation_bound (selectedDerivative U J x) (selectedDerivative V J x) hinv K hK
  exact (mul_le_mul_of_nonneg_left (selectedDerivative_sub_norm_le U V J x) K.coe_nonneg).trans hsmall

end Erdos3

end

section

namespace Erdos3

open scoped ContDiff

theorem booleanSelectedInjection_single {B O F α : Type*}
    [Fintype O] [DecidableEq O] [DecidableEq B] [DecidableEq F] [DecidableEq α]
    (block : O → B) (v : F) (r : O → Option α) (col : O) :
    booleanSelectedInjection block v r (Pi.single col 1) = Pi.single (block col, v, r col) 1 :=
  coordinateInjection_single _ col

theorem booleanSelectedDerivative_entry {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α)
    (a : BlockParameter B F α → ℝ) (row col : O) :
    selectedDerivative (booleanSamplerMap c sets) (booleanSelectedInjection block v r) a
      (Pi.single col 1) row = MvPolynomial.eval a (booleanSelectedMinor c sets block v r row col) := by
  change fderiv ℝ (booleanSamplerMap c sets) a
    (booleanSelectedInjection block v r (Pi.single col 1)) row = _
  rw [booleanSelectedInjection_single]
  exact booleanSelectedMinor_fderiv c sets block v r a row col

theorem booleanSelectedDerivative_contDiff {B O F α : Type*}
    [Fintype B] [Fintype O] [Fintype F] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq F] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) (v : F) (r : O → Option α) :
    ContDiff ℝ 1 (selectedDerivative (booleanSamplerMap c sets) (booleanSelectedInjection block v r)) := by
  have hU : ContDiff ℝ 2 (booleanSamplerMap (F := F) c sets) :=
    (booleanSamplerMap_contDiff c sets).of_le (by norm_num)
  exact (hU.fderiv_right (by norm_num)).clm_comp contDiff_const

def productMinorDerivativeBound (n j q h : ℕ) (C R : ℝ) : ℝ :=
  n * (j * productMinorPartialBound q h C R)

theorem productMinorDerivativeBound_nonneg (n j q h : ℕ) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) : 0 ≤ productMinorDerivativeBound n j q h C R := by
  have hM := productMinorPartialBound_nonneg q h hC hR
  unfold productMinorDerivativeBound
  positivity

theorem boolean_selected_derivative_bound {B O α : Type*}
    [Fintype B] [Fintype O] [Fintype α]
    [DecidableEq B] [DecidableEq O] [DecidableEq α]
    (c : B → ℝ) (sets : O → Finset α) (block : O → B) {h : ℕ}
    (v : Fin h) (r : O → Option α) (hcard : ∀ o, (sets o).card ≤ h)
    (a : BlockParameter B (Fin h) α → ℝ) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hc : ∀ o, |c (block o)| ≤ C) (ha : ∀ j, |a j| ≤ R) :
    ‖fderiv ℝ (selectedDerivative (booleanSamplerMap c sets) (booleanSelectedInjection block v r)) a‖ ≤
      productMinorDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
        (Fintype.card O) (Fintype.card α) h C R := by
  have hA := (booleanSelectedDerivative_contDiff c sets block v r).differentiable (by norm_num)
  exact polynomialOperator_fderiv_norm_le
    (selectedDerivative (booleanSamplerMap c sets) (booleanSelectedInjection block v r))
    (booleanSelectedMinor c sets block v r) (booleanSelectedDerivative_entry c sets block v r)
    a (hA a) (productMinorPartialBound_nonneg _ _ hC (zero_le_one.trans hR))
    (booleanSelectedMinor_partial_bound c sets block v r hcard a hC hR hc ha)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FourProductSmoothing
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem normalizedIntervalWindow_add_arg (ℓ s x a : ℝ) :
    normalizedIntervalWindow ℓ s (x + a) = normalizedIntervalWindow ℓ (s - a) x := by
  calc
    normalizedIntervalWindow ℓ s (x + a) = normalizedIntervalWindow ℓ 0 (x + a - s) :=
      normalizedIntervalWindow_translate _ _ _
    _ = normalizedIntervalWindow ℓ 0 (x - (s - a)) := by congr 1; ring
    _ = normalizedIntervalWindow ℓ (s - a) x := (normalizedIntervalWindow_translate _ _ _).symm

theorem randomIntervalDensity_add_arg {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (ℓ s : T → ℝ) (x a : ℝ) :
    randomIntervalDensity μ ℓ s (x + a) =
      randomIntervalDensity μ ℓ (fun t => s t - a) x := by
  apply integral_congr_ae
  filter_upwards [] with t
  exact normalizedIntervalWindow_add_arg _ _ _ _

theorem randomIntervalDensity_translation_l1 {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (ℓ s : T → ℝ)
    (hℓ : Measurable ℓ) (hs : Measurable s) (hpos : ∀ᵐ t ∂μ, 0 < ℓ t)
    (hi : Integrable (fun t => (ℓ t)⁻¹) μ) (a b : ℝ) :
    (∫ x, |randomIntervalDensity μ ℓ s (x + a) - randomIntervalDensity μ ℓ s (x + b)|) ≤
      2 * (∫ t, (ℓ t)⁻¹ ∂μ) * |a - b| := by
  have hj (c : ℝ) : Integrable (Function.uncurry
      (fun t x => normalizedIntervalWindow (ℓ t) (s t - c) x)) (μ.prod volume) := by
    apply densityMixture_joint_integrable μ volume _
    · exact measurable_normalizedIntervalWindow _ _ _ (hℓ.comp measurable_fst)
        ((hs.sub_const c).comp measurable_fst) measurable_snd
    · filter_upwards [hpos] with t ht
      exact ⟨normalizedIntervalWindow_nonneg ht _, normalizedIntervalWindow_integrable _ _,
        normalizedIntervalWindow_mass ht _⟩
  have hd : Integrable (Function.uncurry (fun t x =>
      normalizedIntervalWindow (ℓ t) (s t - a) x -
      normalizedIntervalWindow (ℓ t) (s t - b) x)) (μ.prod volume) := (hj a).sub (hj b)
  have h := densityMixture_l1_le μ volume _ _ (hj a) (hj b)
  simp only [Real.norm_eq_abs] at h
  simp_rw [randomIntervalDensity_add_arg]
  apply h.trans
  have hb : ∀ᵐ t ∂μ, (∫ x, |normalizedIntervalWindow (ℓ t) (s t - a) x -
      normalizedIntervalWindow (ℓ t) (s t - b) x|) ≤ 2 * (ℓ t)⁻¹ * |a - b| := by
    filter_upwards [hpos] with t ht
    have hbound := normalizedIntervalWindow_translation_le ht (s t - a) (s t - b)
    rwa [show s t - a - (s t - b) = -(a - b) by ring, abs_neg, div_eq_mul_inv] at hbound
  have hmono := integral_mono_ae hd.integral_norm_prod_left
    ((hi.const_mul 2).mul_const |a - b|) (by
      filter_upwards [hb] with t ht
      exact ht)
  rw [integral_mul_const, integral_const_mul] at hmono
  exact hmono

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

theorem pairedProductDensity_translation_l1 (a b : ℝ) :
    (∫ x, |pairedProductDensity ι (x + a) - pairedProductDensity ι (x + b)|) ≤
      (2 * 4 ^ Fintype.card ι) * |a - b| := by
  have h := randomIntervalDensity_translation_l1 (pairedProductParameterMeasure ι)
    pairedProductWidth pairedProductShift pairedProductWidth_measurable
    pairedProductShift_measurable pairedProductWidth_pos pairedProductWidth_inverse_integrable a b
  apply h.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pairedProductWidth_inverse_integral_le (by norm_num)) (abs_nonneg _)

noncomputable def fourProductSumDensity (ι : Type*) [Fintype ι] : ℝ → ℝ :=
  scalarDensityConvolution (pairedProductDensity ι) (pairedProductDensity ι)

theorem fourProductSumDensity_cap (x : ℝ) :
    fourProductSumDensity ι x ∈ Set.Icc (0 : ℝ) (4 ^ Fintype.card ι) :=
  scalarDensityConvolution_cap _ _ pairedProductDensity_probability_density.2.1
    pairedProductDensity_probability_density.1 pairedProductDensity_probability_density.2.2
    pairedProductDensity_measurable pairedProductDensity_cap x

theorem fourProductSumDensity_lipschitz :
    LipschitzWith ((4 : ℝ≥0) ^ Fintype.card ι * (2 * (4 : ℝ≥0) ^ Fintype.card ι))
      (fourProductSumDensity ι) := by
  apply scalarDensityConvolution_lipschitz _ _ _ _ pairedProductDensity_probability_density.2.1
    pairedProductDensity_measurable
  · intro t
    rw [Real.norm_of_nonneg (pairedProductDensity_cap (ι := ι) t).1]
    exact (pairedProductDensity_cap (ι := ι) t).2
  · intro a b
    exact pairedProductDensity_translation_l1 a b

theorem fourProductSumDensity_probability_density :
    (∀ x, 0 ≤ fourProductSumDensity ι x) ∧ Integrable (fourProductSumDensity ι) ∧
      (∫ x, fourProductSumDensity ι x) = 1 := by
  have h := pairedProductDensity_probability_density (ι := ι)
  refine ⟨fun x => (fourProductSumDensity_cap x).1,
    scalarDensityConvolution_integrable _ _ pairedProductDensity_measurable
      pairedProductDensity_measurable h.2.1 h.2.1, ?_⟩
  unfold fourProductSumDensity
  rw [scalarDensityConvolution_mass _ _ pairedProductDensity_measurable
    pairedProductDensity_measurable h.2.1 h.2.1, h.2.2, one_mul]

theorem fourProductSumDensity_test_integral (φ : ℝ → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, fourProductSumDensity ι x * φ x) =
      ∫ t, pairedProductDensity ι t * ∫ u, pairedProductDensity ι u * φ (u + t) :=
  scalarDensityConvolution_test_integral _ _ φ pairedProductDensity_measurable
    pairedProductDensity_measurable pairedProductDensity_probability_density.2.1
    pairedProductDensity_probability_density.2.1 hφ hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ScalarCubeBoundaryMass
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def scalarCubeMeasure (α : Type*) [Fintype α] [DecidableEq α] :
    Measure (Option α → ℝ) :=
  (volume (scalarCubeDomain α))⁻¹ • volume.restrict (scalarCubeDomain α)

instance scalarCubeMeasure_probability (α : Type*) [Fintype α] [DecidableEq α] :
    IsProbabilityMeasure (scalarCubeMeasure α) := by
  constructor
  simp only [scalarCubeMeasure, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (scalarCubeDomain_volume_pos α).ne' (scalarCubeDomain_volume_lt_top α).ne

theorem scalarCubeMeasure_real_apply {α : Type*} [Fintype α] [DecidableEq α]
    (s : Set (Option α → ℝ)) (hs : MeasurableSet s) :
    (scalarCubeMeasure α).real s = scalarCubeDomainDensity α * volume.real (scalarCubeDomain α ∩ s) := by
  rw [scalarCubeMeasure, measureReal_ennreal_smul_apply, measureReal_restrict_apply hs,
    ENNReal.toReal_inv, Set.inter_comm]
  rfl

theorem scalarCubeMeasure_integral {α : Type*} [Fintype α] [DecidableEq α]
    (f : (Option α → ℝ) → ℝ) :
    (∫ a, f a ∂scalarCubeMeasure α) = scalarCubeDomainDensity α * ∫ a in scalarCubeDomain α, f a := by
  rw [scalarCubeMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

theorem scalarCubeMeasure_ae_domain (α : Type*) [Fintype α] [DecidableEq α] :
    ∀ᵐ a ∂scalarCubeMeasure α, a ∈ scalarCubeDomain α := by
  apply ae_iff.mpr
  change scalarCubeMeasure α (scalarCubeDomain α)ᶜ = 0
  simp [scalarCubeMeasure, Measure.smul_apply,
    Measure.restrict_apply (scalarCubeDomain_isOpen α).measurableSet.compl]

theorem scalarCubeMeasure_face_bound {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) {u : ℝ} (hu : 0 ≤ u) :
    (scalarCubeMeasure α).real {a | scalarCubeFace i a < u} ≤
      scalarCubeDomainDensity α * (2 : ℝ) ^ Fintype.card α * u := by
  rw [scalarCubeMeasure_real_apply _ (measurableSet_lt
    (scalarCubeFace_contDiff i).continuous.measurable measurable_const)]
  have h := mul_le_mul_of_nonneg_left (scalarCubeFaceStrip_volume_le i hu) (scalarCubeDomainDensity_pos α).le
  exact h.trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def oneCubeEndpointEquiv : (Option (Fin 1) → ℝ) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin 1) => ℝ)).trans
    (((MeasurableEquiv.funUnique (Fin 1) ℝ).prodCongr (MeasurableEquiv.refl ℝ)).trans
      ((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).trans (MeasurableEquiv.shearAddRight ℝ)))

@[simp] theorem oneCubeEndpointEquiv_apply (a : Option (Fin 1) → ℝ) :
    oneCubeEndpointEquiv a = (a none, a none + a (some 0)) := rfl

theorem oneCubeEndpointEquiv_volume :
    MeasurePreserving oneCubeEndpointEquiv volume (volume.prod volume) := by
  have hopt : MeasurePreserving
      (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin 1) => ℝ))
      volume (volume.prod volume) := by
    have hsymm : MeasurePreserving
        (MeasurableEquiv.piOptionEquivProd (fun _ : Option (Fin 1) => ℝ)).symm
        (volume.prod volume) volume :=
      ⟨MeasurableEquiv.measurable _, Measure.pi_map_piOptionEquivProd (fun _ => volume)⟩
    exact hsymm.symm _
  exact (measurePreserving_prod_add volume volume).comp
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
      (((volume_preserving_funUnique (Fin 1) ℝ).prod (MeasurePreserving.id volume)).comp hopt))

theorem scalarCubeDomain_one :
    scalarCubeDomain (Fin 1) =
      oneCubeEndpointEquiv ⁻¹' ((Set.Ioo (0 : ℝ) 1) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  ext a
  simp only [Set.mem_preimage, oneCubeEndpointEquiv_apply, Set.mem_prod]
  constructor
  · intro ha
    exact ⟨by simpa only [scalarCubeValue_empty] using ha ∅,
      by simpa only [scalarCubeValue_singleton] using ha {0}⟩
  · rintro ⟨h0, h1⟩ t
    have ht : t = ∅ ∨ t = {0} := by
      apply Finset.subset_singleton_iff.mp
      intro i hi
      have hi0 : i = 0 := Subsingleton.elim _ _
      simpa only [Finset.mem_singleton] using hi0
    rcases ht with rfl | rfl
    · simpa only [scalarCubeValue_empty] using h0
    · simpa only [scalarCubeValue_singleton] using h1

theorem scalarCubeDomain_one_volume : volume (scalarCubeDomain (Fin 1)) = 1 := by
  rw [scalarCubeDomain_one]
  rw [oneCubeEndpointEquiv_volume.measure_preimage
    ((measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet)]
  simp

theorem scalarCubeMeasure_one_endpoints :
    (scalarCubeMeasure (Fin 1)).map oneCubeEndpointEquiv =
      unitScalarMeasure.prod unitScalarMeasure := by
  rw [scalarCubeMeasure, scalarCubeDomain_one_volume, inv_one, one_smul,
    scalarCubeDomain_one]
  rw [(oneCubeEndpointEquiv_volume.restrict_preimage
    (measurableSet_Ioo.prod measurableSet_Ioo)).map_eq]
  rw [← Measure.prod_restrict]
  simp only [unitScalarMeasure, restrict_Ioo_eq_restrict_Ioc]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def scalarCubeBoundaryConstant (α : Type*) [Fintype α] [DecidableEq α] : ℝ :=
  4 * scalarCubeDomainDensity α * ((2 : ℝ) ^ Fintype.card α) ^ 2

theorem scalarCubeBoundaryConstant_pos (α : Type*) [Fintype α] [DecidableEq α] :
    0 < scalarCubeBoundaryConstant α := by
  have h := scalarCubeDomainDensity_pos α
  unfold scalarCubeBoundaryConstant
  positivity

theorem scalarCubeBoundaryCutoff_mass_loss (α : Type*) [Fintype α] [DecidableEq α]
    {r : ℝ} (hr : 0 < r) :
    (∫ a, 1 - inequalityBoundaryCutoff (fun _ : Bool × Finset α => r) scalarCubeFace a
      ∂scalarCubeMeasure α) ≤ scalarCubeBoundaryConstant α * r := by
  apply (inequalityBoundaryCutoff_integral_loss_le (scalarCubeMeasure α) _ (fun _ => hr)
    scalarCubeFace (fun i => (scalarCubeFace_contDiff i).continuous.measurable)).trans
  calc
    _ ≤ ∑ _i : Bool × Finset α,
        scalarCubeDomainDensity α * (2 : ℝ) ^ Fintype.card α * (2 * r) :=
      Finset.sum_le_sum (fun i _ => scalarCubeMeasure_face_bound i (by positivity))
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, scalarCubeFace_card, nsmul_eq_mul]
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, scalarCubeBoundaryConstant]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DenseProductApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem nearInteger_mono {ε δ x : ℝ} (h : NearInteger ε x) (hle : ε ≤ δ) :
    NearInteger δ x := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm.trans hle⟩

theorem nearInteger_of_pos_density_const {X : Type*} [Fintype X] {ε x : ℝ}
    (h : 0 < nearIntegerDensity (fun _ : X => x) ε) : NearInteger ε x := by
  by_contra hn
  simp [nearIntegerDensity, hn] at h

theorem expect_dependent_fin_cons {n : ℕ} {X : Fin (n+1) → Type*}
    [∀ i, Fintype (X i)] {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (F : (∀ i, X i) → M) :
    (𝔼 x, F x) = 𝔼 a : X 0, 𝔼 y : ∀ i : Fin n, X i.succ, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : X 0 × (∀ i : Fin n, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset (X 0))
        (Finset.univ : Finset (∀ i : Fin n, X i.succ)) (fun a y => F (Fin.cons a y)))

theorem nearIntegerDensity_product_cons {n : ℕ} {X : Fin (n+1) → Type*}
    [∀ i, Fintype (X i)] (v : ∀ i, X i → ℤ) (θ ε : ℝ) :
    nearIntegerDensity (fun x : ∀ i, X i => θ * ∏ i, (v i (x i) : ℝ)) ε =
      𝔼 y : ∀ i : Fin n, X i.succ,
        nearIntegerDensity (fun a : X 0 =>
          (v 0 a : ℝ) * (θ * ∏ i : Fin n, (v i.succ (y i) : ℝ))) ε := by
  unfold nearIntegerDensity
  rw [expect_dependent_fin_cons, Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro a _
  congr 2
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

end Erdos3

end

section

namespace Erdos3

theorem dense_product_step_tolerance {B C H K ε : ℝ}
    (hC : 0 < C) (hH : 1 ≤ H) (hK : 0 < K)
    (hcoef : 384*B^2*C ≤ K) (hε : 0 ≤ ε) (hsmall : ε ≤ 1/K) :
    384*B^2*ε/H ≤ 1/C := by
  have hεK : K*ε ≤ 1 := by nlinarith [(le_div_iff₀ hK).mp hsmall]
  calc
    384*B^2*ε/H ≤ 384*B^2*ε := div_le_self (by positivity) hH
    _ ≤ (K/C)*ε := mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mpr hcoef) hε
    _ = K*ε/C := by ring
    _ ≤ 1/C := div_le_div_of_nonneg_right hεK hC.le

theorem dense_product_error_composition {B C H K P ε : ℝ}
    (hH : 0 < H) (hP : 0 < P) (hcoef : 384*B^2*C ≤ K) (hε : 0 ≤ ε) :
    C*(384*B^2*ε/H)/P ≤ K*ε/(H*P) := by
  calc
    C*(384*B^2*ε/H)/P = (384*B^2*C)*ε/(H*P) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hε)
      (mul_pos hH hP).le

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_common_rational_approximations {I : Type*} [Fintype I] [DecidableEq I]
    (θ : I → ℝ) {Q E : ℝ}
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q ∧ ∃ m : ℤ, |θ i-(m : ℝ)/q| ≤ E) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Q^Fintype.card I ∧
      ∃ a : I → ℤ, ∀ i, |θ i-(a i : ℝ)/D| ≤ E := by
  choose q hq hqQ m hm using h
  let D := ∏ i, q i
  let rest := fun i => ∏ j ∈ Finset.univ.erase i, q j
  have hrest (i : I) : 0 < rest i := Finset.prod_pos (fun j _ => hq j)
  have hD (i : I) : q i * rest i = D :=
    Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
  have hDp : 0 < D := Finset.prod_pos (fun i _ => hq i)
  refine ⟨D,hDp,?_,(fun i => (rest i : ℤ)*m i),?_⟩
  · calc
      (D : ℝ) = ∏ i, (q i : ℝ) := by simp [D]
      _ ≤ ∏ _i : I, Q := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hqQ i)
      _ = Q^Fintype.card I := by simp
  · intro i
    have hqr : (0 : ℝ) < q i := by exact_mod_cast hq i
    have hrr : (0 : ℝ) < rest i := by exact_mod_cast hrest i
    have hd : (D : ℝ) = (q i : ℝ)*rest i := by exact_mod_cast (hD i).symm
    have he : (((rest i : ℤ)*m i : ℤ) : ℝ)/(D : ℝ) = (m i : ℝ)/q i := by
      push_cast
      rw [hd]
      field_simp
    rw [he]
    exact hm i

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem sum_dependent_fin_cons {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, Fintype (X i)] {M : Type*} [AddCommMonoid M]
    (F : (∀ i, X i) → M) :
    (∑ x, F x) = ∑ a : X 0, ∑ y : ∀ i : Fin n, X i.succ, F (Fin.cons a y) := by
  calc
    _ = ∑ p : X 0 × (∀ i : Fin n, X i.succ), F (Fin.cons p.1 p.2) := by
      apply Fintype.sum_equiv (Fin.consEquiv X).symm
      intro x
      congr 1
      simp
    _ = _ := Fintype.sum_prod_type _

theorem dependent_fin_cons_map {n : ℕ} {X E : Fin (n + 1) → Type*}
    (a : ∀ i, X i → E i) (x : X 0) (y : ∀ i : Fin n, X i.succ) :
    (fun i => a i (Fin.cons x y i)) = Fin.cons (a 0 x) (fun i => a i.succ (y i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

namespace FiniteProbabilityWeights

theorem complexMean_const {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X) (z : ℂ) :
    p.complexMean (fun _ => z) = z := by
  unfold complexMean
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, p.total, Complex.ofReal_one, one_mul]

theorem complexMean_pi_fin_cons {n : ℕ} {X : Fin (n + 1) → Type*}
    [∀ i, Fintype (X i)] (p : ∀ i, FiniteProbabilityWeights (X i))
    (F : (∀ i, X i) → ℂ) :
    (pi p).complexMean F = (p 0).complexMean (fun a =>
      (pi (fun i : Fin n => p i.succ)).complexMean (fun y => F (Fin.cons a y))) := by
  change (∑ x, ((∏ i, (p i).weight (x i) : ℝ) : ℂ) * F x) =
    ∑ a, ((p 0).weight a : ℂ) *
      (∑ y, ((∏ i : Fin n, (p i.succ).weight (y i) : ℝ) : ℂ) * F (Fin.cons a y))
  rw [sum_dependent_fin_cons]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Complex.ofReal_mul,
    Finset.mul_sum, mul_assoc]

theorem complexMean_empty_tuple {X : Fin 0 → Type*} [∀ i, Fintype (X i)]
    (p : FiniteProbabilityWeights (∀ i, X i)) (F : (∀ i, X i) → ℂ) :
    p.complexMean F = F (fun i => Fin.elim0 i) := by
  have hF : F = fun _ => F (fun i => Fin.elim0 i) := by
    funext x
    exact congrArg F (Subsingleton.elim _ _)
  rw [hF, p.complexMean_const]

end FiniteProbabilityWeights

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem dense_product_fiber {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (v : X → ℤ) (hv : Function.Injective v) (a : Y → ℝ) (B H : ℕ) (hB : 1 ≤ B)
    (hH : 8*B ≤ H) (hcard : H ≤ Fintype.card X) (hbound : ∀ x, |v x| ≤ (H : ℤ))
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/(256*(B : ℝ)^2))
    (hdensity : 1/(B : ℝ) ≤ 𝔼 y, nearIntegerDensity (fun x => (v x : ℝ)*a y) ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 8*B ∧
      1/(16*(B : ℝ)^2) ≤ nearIntegerDensity (fun y => (q : ℝ)*a y) (384*(B : ℝ)^2*ε/H) := by
  have hBp : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
  obtain ⟨S, hS, hfibers⟩ := exists_dense_level_set
    (fun y => nearIntegerDensity (fun x => (v x : ℝ)*a y) ε)
    (show 0 ≤ 1/(B : ℝ) by positivity) (fun y => nearIntegerDensity_le_one _ _) hdensity
  have hchoice : ∀ y : Y, ∃ q : ℕ, 0 < q ∧ q ≤ 8*B ∧
      (y ∈ S → NearInteger (384*(B : ℝ)^2*ε/H) ((q : ℝ)*a y)) := by
    intro y
    by_cases hy : y ∈ S
    · have hsmall' : ε ≤ 1/(64*((2*B : ℕ) : ℝ)^2) := by
        convert hsmall using 1
        push_cast
        ring
      have hd : 1/((2*B : ℕ) : ℝ) ≤ nearIntegerDensity (fun x => (v x : ℝ)*a y) ε := by
        have he : 1/((2*B : ℕ) : ℝ) = (1/(B : ℝ))/2 := by push_cast; field_simp
        rw [he]
        exact hfibers y hy
      obtain ⟨q, hq, hqB, hnear⟩ := nearInteger_multiples v hv (2*B) H (by omega)
        (by omega) hcard hbound hε hsmall' hd
      refine ⟨q, hq, by omega, fun _ => ?_⟩
      have he : 96*((2*B : ℕ) : ℝ)^2*ε/H = 384*(B : ℝ)^2*ε/H := by push_cast; ring
      rwa [he] at hnear
    · exact ⟨1, by omega, by omega, fun hy' => (hy hy').elim⟩
  choose q hq hqB hnear using hchoice
  have hpigeon : ((8*B : ℕ) : ℝ)*((1/(16*(B : ℝ)^2))*Fintype.card Y) ≤ S.card := by
    have he : ((8*B : ℕ) : ℝ)*((1/(16*(B : ℝ)^2))*Fintype.card Y) =
        (1/(B : ℝ))/2*Fintype.card Y := by push_cast; field_simp; ring
    rw [he]
    exact hS
  obtain ⟨q₀, hq₀, hq₀B, E, hES, hE, hconst⟩ :=
    exists_constant_denominator_fiber S q (by omega : 0 < 8*B)
      (fun y _ => ⟨hq y, hqB y⟩) hpigeon
  refine ⟨q₀, hq₀, hq₀B, ?_⟩
  have hY : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  apply ((le_div_iff₀ hY).mpr hE).trans
  apply card_div_le_nearIntegerDensity _ _ E
  intro y hy
  rw [← hconst y hy]
  exact hnear y (hES hy)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem independent_rational_frequencies {D : Type*} [Fintype D] [DecidableEq D]
    {J : D → Type*} (θ : ∀ d, J d → ℝ) (K : D → ℕ) (B E : D → ℝ)
    (h : ∀ d, ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B d ∧
      ∃ (a : J d → ℤ) (ξ : J d → ℝ), (∀ j, |ξ j| ≤ E d) ∧
        ∀ j, θ d j = (a j : ℝ) / m + ξ j / K d) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ ∏ d, B d ∧
      ∃ (a : ∀ d, J d → ℤ) (ξ : ∀ d, J d → ℝ),
        (∀ d j, |ξ d j| ≤ E d) ∧ ∀ d j, θ d j = (a d j : ℝ) / M + ξ d j / K d := by
  choose m hm hB a ξ hξ hθ using h
  let M := ∏ d, m d
  let rest := fun d => ∏ e ∈ Finset.univ.erase d, m e
  have hrest (d) : 0 < rest d := Finset.prod_pos (fun e _ => hm e)
  have hM (d) : m d * rest d = M := Finset.mul_prod_erase Finset.univ m (Finset.mem_univ d)
  refine ⟨M, Finset.prod_pos (fun d _ => hm d), ?_,
    (fun d j => (rest d : ℤ) * a d j), ξ, hξ, ?_⟩
  · change ((∏ d, m d : ℕ) : ℝ) ≤ _
    rw [Nat.cast_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hB d)
  · intro d j
    have hmR : (0 : ℝ) < m d := by exact_mod_cast hm d
    have hrR : (0 : ℝ) < rest d := by exact_mod_cast hrest d
    have hMR : (M : ℝ) = (m d : ℝ) * rest d := by exact_mod_cast (hM d).symm
    have he : (((rest d : ℤ) * a d j : ℤ) : ℝ) / M = (a d j : ℝ) / m d := by
      push_cast
      rw [hMR]
      field_simp
    rw [he]
    exact hθ d j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_common_rational_approximations_varying {I : Type*} [Fintype I] [DecidableEq I]
    (θ Q E : I → ℝ)
    (h : ∀ i, ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Q i ∧ ∃ m : ℤ, |θ i - (m : ℝ) / q| ≤ E i) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ ∏ i, Q i ∧
      ∃ a : I → ℤ, ∀ i, |θ i - (a i : ℝ) / D| ≤ E i := by
  choose q hq hqQ m hm using h
  let D := ∏ i, q i
  let rest := fun i => ∏ j ∈ Finset.univ.erase i, q j
  have hrest (i : I) : 0 < rest i := Finset.prod_pos (fun j _ => hq j)
  have hD (i : I) : q i * rest i = D :=
    Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)
  have hDp : 0 < D := Finset.prod_pos (fun i _ => hq i)
  refine ⟨D, hDp, ?_, (fun i => (rest i : ℤ) * m i), ?_⟩
  · calc
      (D : ℝ) = ∏ i, (q i : ℝ) := by simp [D]
      _ ≤ ∏ i, Q i := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hqQ i)
  · intro i
    have hqr : (0 : ℝ) < q i := by exact_mod_cast hq i
    have hrr : (0 : ℝ) < rest i := by exact_mod_cast hrest i
    have hd : (D : ℝ) = (q i : ℝ) * rest i := by exact_mod_cast (hD i).symm
    have he : (((rest i : ℤ) * m i : ℤ) : ℝ) / (D : ℝ) = (m i : ℝ) / q i := by
      push_cast
      rw [hd]
      field_simp
    rw [he]
    exact hm i

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem dense_product_approximation (e B : ℕ) (hB : 1 ≤ B)
    {X : Fin e → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (v : ∀ i, X i → ℤ) (hv : ∀ i, Function.Injective (v i)) (N : Fin e → ℕ)
    (hN : ∀ i, denseProductBudget e B ≤ N i)
    (hcard : ∀ i, N i ≤ Fintype.card (X i))
    (hbound : ∀ i x, |v i x| ≤ (N i : ℤ))
    {θ ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1/(denseProductBudget e B : ℝ))
    (hdensity : 1/(B : ℝ) ≤
      nearIntegerDensity (fun x : ∀ i, X i => θ * ∏ i, (v i (x i) : ℝ)) ε) :
    ∃ q : ℕ, 0 < q ∧ q ≤ denseProductBudget e B ∧
      NearInteger ((denseProductBudget e B : ℝ)*ε / ∏ i, (N i : ℝ)) ((q : ℝ)*θ) := by
  induction e generalizing B θ ε with
  | zero =>
    have hBp : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
    have hd : 0 < nearIntegerDensity (fun _ : ∀ i, X i => θ) ε := by
      simpa only [Fin.prod_univ_zero, mul_one] using
        (lt_of_lt_of_le (one_div_pos.mpr hBp) hdensity)
    refine ⟨1, by omega, le_rfl, ?_⟩
    simpa only [denseProductBudget, Nat.cast_one, one_mul, Fin.prod_univ_zero, div_one]
      using nearInteger_of_pos_density_const hd
  | succ e ih =>
    let C := denseProductBudget e (16*B^2)
    let K := denseProductBudget (e+1) B
    obtain ⟨h8, hCK, h256, h384, h8C⟩ := denseProductBudget_step_bounds e B hB
    have hB' : 1 ≤ 16*B^2 := by nlinarith
    have hCp : (0 : ℝ) < C := by exact_mod_cast denseProductBudget_pos e (16*B^2) hB'
    have hKp : (0 : ℝ) < K := by exact_mod_cast denseProductBudget_pos (e+1) B hB
    have hNp : ∀ i, (0 : ℝ) < N i := by
      intro i
      exact_mod_cast (lt_of_lt_of_le (denseProductBudget_pos (e+1) B hB) (hN i))
    have hN1 : (1 : ℝ) ≤ N 0 := by
      exact_mod_cast (lt_of_lt_of_le (denseProductBudget_pos (e+1) B hB) (hN 0))
    have hcoef : 384*(B : ℝ)^2*C ≤ K := by exact_mod_cast h384
    have hsmall' : ε ≤ 1/(256*(B : ℝ)^2) := by
      apply hsmall.trans
      apply one_div_le_one_div_of_le
      · have hBp : (0 : ℝ) < B := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hB)
        positivity
      · exact_mod_cast h256
    obtain ⟨q₀, hq₀, hq₀B, hd⟩ := dense_product_fiber (v 0) (hv 0)
      (fun y : ∀ i : Fin e, X i.succ => θ * ∏ i, (v i.succ (y i) : ℝ)) B (N 0) hB
      (h8.trans (hN 0)) (hcard 0) (hbound 0) hε hsmall'
      (by rwa [nearIntegerDensity_product_cons] at hdensity)
    let δ := 384*(B : ℝ)^2*ε/N 0
    have hδ : 0 ≤ δ := by dsimp [δ]; positivity
    have hδsmall : δ ≤ 1/(denseProductBudget e (16*B^2) : ℝ) :=
      dense_product_step_tolerance hCp hN1 hKp hcoef hε hsmall
    have hd' : 1/((16*B^2 : ℕ) : ℝ) ≤ nearIntegerDensity
        (fun y : ∀ i : Fin e, X i.succ => ((q₀ : ℝ)*θ) * ∏ i, (v i.succ (y i) : ℝ)) δ := by
      simpa only [δ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hd
    obtain ⟨q₁, hq₁, hq₁C, hnear⟩ := ih (16*B^2) hB'
      (fun i => v i.succ) (fun i => hv i.succ) (fun i => N i.succ)
      (fun i => hCK.trans (hN i.succ)) (fun i => hcard i.succ)
      (fun i => hbound i.succ) hδ hδsmall hd'
    refine ⟨q₁*q₀, Nat.mul_pos hq₁ hq₀, ?_, ?_⟩
    · calc
        q₁*q₀ ≤ C*(8*B) := Nat.mul_le_mul hq₁C hq₀B
        _ = 8*B*C := by ring
        _ ≤ K := h8C
    · have hP : 0 < ∏ i : Fin e, (N i.succ : ℝ) :=
        Finset.prod_pos (fun i _ => hNp i.succ)
      have herror := dense_product_error_composition (hNp 0) hP hcoef hε
      have hresult := nearInteger_mono hnear herror
      simpa only [Nat.cast_mul, Fin.prod_univ_succ, mul_assoc] using hresult

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CanonicalSamplerTuple
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ContDiff NNReal

variable {D : Type*} [Fintype D] {I O : D → Type*}
  [∀ d, Fintype (I d)] [∀ d, Fintype (O d)]

noncomputable def sigmaAxisSampler (U : ∀ d, (I d → ℝ) → (O d → ℝ))
    (x : (Σ d, I d) → ℝ) (s : Σ d, O d) : ℝ :=
  U s.1 (sigmaAxisProjection I s.1 x) s.2

theorem sigmaAxisSampler_contDiff (U : ∀ d, (I d → ℝ) → (O d → ℝ))
    (hU : ∀ d, ContDiff ℝ ∞ (U d)) : ContDiff ℝ ∞ (sigmaAxisSampler U) :=
  contDiff_pi.mpr (fun s => ((contDiff_apply ℝ (fun _ => ℝ) s.2).comp (hU s.1)).comp
    (sigmaAxisProjection I s.1).contDiff)

theorem sigmaAxisSampler_hasFDerivAt (U : ∀ d, (I d → ℝ) → (O d → ℝ))
    (x : (Σ d, I d) → ℝ)
    (hU : ∀ d, DifferentiableAt ℝ (U d) (sigmaAxisProjection I d x)) :
    HasFDerivAt (sigmaAxisSampler U)
      (sigmaAxisOperator (fun d => fderiv ℝ (U d) (sigmaAxisProjection I d x))) x := by
  apply hasFDerivAt_pi.mpr
  intro s
  exact (hasFDerivAt_apply s.2 _).comp x
    ((hU s.1).hasFDerivAt.comp x (sigmaAxisProjection I s.1).hasFDerivAt)

theorem sigmaAxisSampler_fderiv (U : ∀ d, (I d → ℝ) → (O d → ℝ))
    (x : (Σ d, I d) → ℝ)
    (hU : ∀ d, DifferentiableAt ℝ (U d) (sigmaAxisProjection I d x)) :
    fderiv ℝ (sigmaAxisSampler U) x =
      sigmaAxisOperator (fun d => fderiv ℝ (U d) (sigmaAxisProjection I d x)) :=
  (sigmaAxisSampler_hasFDerivAt U x hU).fderiv

theorem sigmaAxisSampler_selectedDerivative (U : ∀ d, (I d → ℝ) → (O d → ℝ))
    (J : ∀ d, (O d → ℝ) →L[ℝ] (I d → ℝ)) (x : (Σ d, I d) → ℝ)
    (hU : ∀ d, DifferentiableAt ℝ (U d) (sigmaAxisProjection I d x)) :
    selectedDerivative (sigmaAxisSampler U) (sigmaAxisOperator J) x =
      sigmaAxisOperator (fun d => selectedDerivative (U d) (J d) (sigmaAxisProjection I d x)) := by
  unfold selectedDerivative
  rw [sigmaAxisSampler_fderiv U x hU, sigmaAxisOperator_comp]

theorem sigmaAxisSampler_inverse_bound (U : ∀ d, (I d → ℝ) → (O d → ℝ))
    (J : ∀ d, (O d → ℝ) →L[ℝ] (I d → ℝ)) (x : (Σ d, I d) → ℝ)
    (hU : ∀ d, DifferentiableAt ℝ (U d) (sigmaAxisProjection I d x))
    (hinv : ∀ d, (selectedDerivative (U d) (J d) (sigmaAxisProjection I d x)).IsInvertible)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ d, ‖(selectedDerivative (U d) (J d) (sigmaAxisProjection I d x)).inverse‖ ≤ K) :
    (selectedDerivative (sigmaAxisSampler U) (sigmaAxisOperator J) x).IsInvertible ∧
      ‖(selectedDerivative (sigmaAxisSampler U) (sigmaAxisOperator J) x).inverse‖ ≤ K := by
  rw [sigmaAxisSampler_selectedDerivative U J x hU]
  exact sigmaAxisOperator_inverse_norm_le _ hinv hK hbound

theorem sigmaAxisSampler_perturbed_inverse_bound
    (U : ∀ d, (I d → ℝ) → (O d → ℝ)) (J : ∀ d, (O d → ℝ) →L[ℝ] (I d → ℝ))
    (V : ((Σ d, I d) → ℝ) → ((Σ d, O d) → ℝ)) (x : (Σ d, I d) → ℝ)
    (hU : ∀ d, DifferentiableAt ℝ (U d) (sigmaAxisProjection I d x))
    (hinv : ∀ d, (selectedDerivative (U d) (J d) (sigmaAxisProjection I d x)).IsInvertible)
    (K : ℝ≥0)
    (hbound : ∀ d, ‖(selectedDerivative (U d) (J d) (sigmaAxisProjection I d x)).inverse‖ ≤ K)
    (hJ : ∀ d, ‖J d‖ ≤ 1)
    (hsmall : (K : ℝ) * ‖fderiv ℝ V x - fderiv ℝ (sigmaAxisSampler U) x‖ ≤ 1 / 2) :
    (selectedDerivative V (sigmaAxisOperator J) x).IsInvertible ∧
      ‖(selectedDerivative V (sigmaAxisOperator J) x).inverse‖ ≤ 2 * K := by
  obtain ⟨hi, hb⟩ := sigmaAxisSampler_inverse_bound U J x hU hinv K.coe_nonneg hbound
  apply selected_inverse_perturbation (sigmaAxisSampler U) V (sigmaAxisOperator J) x hi K hb
  have hJn := sigmaAxisOperator_norm_le J zero_le_one hJ
  have hprod := mul_le_mul_of_nonneg_left hJn (norm_nonneg (fderiv ℝ V x - fderiv ℝ (sigmaAxisSampler U) x))
  rw [mul_one] at hprod
  exact (mul_le_mul_of_nonneg_left hprod K.coe_nonneg).trans hsmall

end Erdos3

end

section

namespace Erdos3

open scoped ContDiff

abbrev JointBlockParameter {D : Type*} (B : D → Type*) (h : D → ℕ) (α : Type*) :=
  Σ d, BlockParameter (B d) (Fin (h d)) α

variable {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

noncomputable def jointBooleanSampler (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) :
    (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ) :=
  sigmaAxisSampler (fun d => booleanSamplerMap (F := Fin (h d)) (c d) (sets d))

noncomputable def jointBooleanInjection {h : D → ℕ}
    (block : ∀ d, O d → B d) (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) :
    ((Σ d, O d) → ℝ) →L[ℝ] (JointBlockParameter B h α → ℝ) :=
  sigmaAxisOperator (fun d => booleanSelectedInjection (block d) (v d) (sel d))

omit [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] in
theorem jointBooleanSampler_contDiff (h : D → ℕ) (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) : ContDiff ℝ ∞ (jointBooleanSampler h c sets) :=
  sigmaAxisSampler_contDiff _ (fun d => booleanSamplerMap_contDiff (c d) (sets d))

omit [∀ d, DecidableEq (O d)] in
theorem jointBooleanInjection_norm_le {h : D → ℕ}
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) :
    ‖jointBooleanInjection block v sel‖ ≤ 1 :=
  sigmaAxisOperator_norm_le _ zero_le_one
    (fun d => booleanSelectedInjection_norm_le (block d) (hblock d) (v d) (sel d))

theorem jointBoolean_selectedDerivative_eq {h : D → ℕ} (c : ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (block : ∀ d, O d → B d)
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (x : JointBlockParameter B h α → ℝ) :
    selectedDerivative (jointBooleanSampler h c sets) (jointBooleanInjection block v sel) x =
      sigmaAxisOperator (fun d => matrixSupCLM
        ((booleanSelectedMinor (c d) (sets d) (block d) (v d) (sel d)).map
          (MvPolynomial.eval (sigmaAxisProjection (fun d => BlockParameter (B d) (Fin (h d)) α) d x)))) := by
  change selectedDerivative (sigmaAxisSampler _) (sigmaAxisOperator _) x = _
  rw [sigmaAxisSampler_selectedDerivative _ _ x
    (fun d => (booleanSamplerMap_contDiff (c d) (sets d)).differentiable (by norm_num) _)]
  congr 1
  funext d
  exact booleanSelectedDerivative_eq (c d) (sets d) (block d) (v d) (sel d) _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem monomialArrayPolynomial_coeff_abs_le {J K : Type*} [Fintype J]
    (e : J → K →₀ ℕ) (a : J → ℝ) (m : K →₀ ℕ) :
    |(monomialArrayPolynomial e a).coeff m| ≤ ∑ j, |a j| := by
  apply (realPolynomialMass_coeff_le _ m).trans
  exact (realPolynomialMass_sum_le Finset.univ (fun j => MvPolynomial.monomial (e j) (a j))).trans
    (Finset.sum_le_sum (fun j _ => (realPolynomialMass_monomial (e j) (a j)).le))

theorem jointBooleanSampler_coordinate_abs_le {D α : Type*} [Fintype D] [Fintype α]
    [DecidableEq α] {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (x : JointBlockParameter B h α → ℝ) (hx : ‖x‖ ≤ 1) (o : Σ d, O d) :
    |jointBooleanSampler h c sets x o| ≤
      (2 : ℝ)^(sets o.1 o.2).card*((∑ b, |c o.1 b|)*((Fintype.card α : ℝ)+1)^h o.1) := by
  apply (mvPolynomial_eval_abs_le_sum_coeff _ _ ?_).trans
  · simpa only [Fintype.card_fin, realPolynomialMass] using
      booleanSamplerPolynomial_mass_le (F := Fin (h o.1)) (c o.1) (sets o.1 o.2)
  · intro j
    change |x ⟨o.1, j⟩| ≤ 1
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x _).trans hx)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev PrincipalTupleIndex {D : Type*} (B : D → Type*) (h : D → ℕ) :=
  Σ d, B d × Fin (h d)

abbrev SamplerTupleIndex {D : Type*} (G : Type*) (B : D → Type*) (h : D → ℕ) :=
  G ⊕ PrincipalTupleIndex B h

def canonicalTupleInput {D G Z α : Type*} {B : D → Type*} {h : D → ℕ}
    (extra : G → Option α → Z) : SamplerTupleIndex G B h → Option α → Z ⊕ JointBlockParameter B h α
  | .inl g, r => .inl (extra g r)
  | .inr ⟨d, b, v⟩, r => .inr ⟨d, b, v, r⟩

theorem canonicalTupleInput_principal {D G Z α : Type*} {B : D → Type*} {h : D → ℕ}
    (extra : G → Option α → Z) (d : D) (b : B d) (v : Fin (h d)) (r : Option α) :
    canonicalTupleInput extra (.inr ⟨d, b, v⟩) r = .inr ⟨d, b, v, r⟩ := rfl

theorem samplerTupleIndex_card {D G : Type*} [Fintype D] [Fintype G]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) :
    Fintype.card (SamplerTupleIndex G B h) = Fintype.card G + ∑ d, Fintype.card (B d) * h d := by
  simp only [SamplerTupleIndex, PrincipalTupleIndex, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_fin]

noncomputable def normalizedCubeTuple {K Z I α : Type*} [Fintype α] [DecidableEq α]
    (input : K → Option α → Z ⊕ I) (z : Z → ℝ) (x : I → ℝ) (vertex : Finset α) (k : K) : ℝ :=
  ∑ r : Option α, (booleanFeature r vertex : ℝ) * Sum.elim z x (input k r)

theorem normalizedCubeTuple_principal {D G Z α : Type*} [Fintype α] [DecidableEq α]
    {B : D → Type*} {h : D → ℕ} (extra : G → Option α → Z)
    (z : Z → ℝ) (x : JointBlockParameter B h α → ℝ) (vertex : Finset α)
    (d : D) (b : B d) (v : Fin (h d)) :
    normalizedCubeTuple (canonicalTupleInput extra) z x vertex (.inr ⟨d, b, v⟩) =
      ∑ r : Option α, (booleanFeature r vertex : ℝ) * x ⟨d, b, v, r⟩ := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RandomAffinePair
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem unitScalarMeasure_reflection (f : ℝ → ℝ) :
    (∫ u, f (1 - u) ∂unitScalarMeasure) = ∫ u, f u ∂unitScalarMeasure := by
  change (∫ u in Set.Ioc (0 : ℝ) 1, f (1 - u)) = ∫ u in Set.Ioc (0 : ℝ) 1, f u
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_sub_left f 1]
  norm_num

theorem uniform_signed_slope_normalize (a : ℝ) (f : ℝ → ℝ) :
    (∫ u, f (a * u) ∂unitScalarMeasure) =
      ∫ u, f (min 0 a + |a| * u) ∂unitScalarMeasure := by
  by_cases ha : 0 ≤ a
  · simp only [min_eq_left ha, abs_of_nonneg ha, zero_add]
  · have ha' : a < 0 := lt_of_not_ge ha
    calc
      (∫ u, f (a * u) ∂unitScalarMeasure) =
          ∫ u, f (a * (1 - u)) ∂unitScalarMeasure := (unitScalarMeasure_reflection _).symm
      _ = ∫ u, f (min 0 a + |a| * u) ∂unitScalarMeasure := by
        apply integral_congr_ae
        filter_upwards [] with u
        congr 1
        rw [min_eq_right ha'.le, abs_of_neg ha']
        ring

theorem uniform_two_affine_normalize (a b c : ℝ) (φ : ℝ → ℝ) :
    (∫ u, ∫ v, φ (c + a * u + b * v) ∂unitScalarMeasure ∂unitScalarMeasure) =
      ∫ u, ∫ v, φ (c + min 0 a + min 0 b + (|a| * u + |b| * v))
        ∂unitScalarMeasure ∂unitScalarMeasure := by
  have ha := uniform_signed_slope_normalize a
    (fun x => ∫ v, φ (c + x + b * v) ∂unitScalarMeasure)
  apply ha.trans
  apply integral_congr_ae
  filter_upwards [] with u
  have hb := uniform_signed_slope_normalize b (fun y => φ (c + (min 0 a + |a| * u) + y))
  apply hb.trans
  apply integral_congr_ae
  filter_upwards [] with v
  congr 1
  ring

theorem uniform_two_affine_sort (a b c : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ u, ∫ v, φ (c + min 0 a + min 0 b + min |a| |b| * u + max |a| |b| * v)
      ∂unitScalarMeasure ∂unitScalarMeasure) =
      ∫ u, ∫ v, φ (c + a * u + b * v) ∂unitScalarMeasure ∂unitScalarMeasure := by
  have h := uniform_two_term_sum_sort |a| |b|
    (fun z => φ (c + min 0 a + min 0 b + z))
    (hφ.comp (measurable_const.add measurable_id)) (fun z => hbound _)
  have hn := uniform_two_affine_normalize a b c φ
  simpa only [add_assoc] using h.trans hn.symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {T : Type*} [MeasurableSpace T]

noncomputable def affinePairWidth (a b : T → ℝ) (p : T × ℝ) : ℝ := max |a p.1| |b p.1|

noncomputable def affinePairShift (a b c : T → ℝ) (p : T × ℝ) : ℝ :=
  c p.1 + min 0 (a p.1) + min 0 (b p.1) + min |a p.1| |b p.1| * p.2

theorem affinePairWidth_measurable {a b : T → ℝ} (ha : Measurable a) (hb : Measurable b) :
    Measurable (affinePairWidth a b) := (ha.abs.max hb.abs).comp measurable_fst

theorem affinePairShift_measurable {a b c : T → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (affinePairShift a b c) := by
  unfold affinePairShift
  fun_prop

noncomputable def affinePairDensity (μ : Measure T) (a b c : T → ℝ) : ℝ → ℝ :=
  randomIntervalDensity (μ.prod unitScalarMeasure) (affinePairWidth a b) (affinePairShift a b c)

theorem affinePairDensity_measurable (μ : Measure T) [SFinite μ] {a b c : T → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (affinePairDensity μ a b c) :=
  randomIntervalDensity_measurable _ _ _ (affinePairWidth_measurable ha hb)
    (affinePairShift_measurable ha hb hc)

theorem affinePairWidth_inverse_integral (μ : Measure T) [SFinite μ] (a b : T → ℝ) :
    (∫ p, (affinePairWidth a b p)⁻¹ ∂μ.prod unitScalarMeasure) =
      ∫ t, (max |a t| |b t|)⁻¹ ∂μ := by
  unfold affinePairWidth
  rw [integral_fun_fst (fun t => (max |a t| |b t|)⁻¹), probReal_univ, one_smul]

theorem affinePairDensity_cap (μ : Measure T) [IsProbabilityMeasure μ] {a b c : T → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hpos : ∀ᵐ t ∂μ, 0 < max |a t| |b t|)
    (hi : Integrable (fun t => (max |a t| |b t|)⁻¹) μ) (x : ℝ) :
    affinePairDensity μ a b c x ∈ Set.Icc (0 : ℝ) (∫ t, (max |a t| |b t|)⁻¹ ∂μ) := by
  have h := randomIntervalDensity_cap (μ.prod unitScalarMeasure) _ _
    (affinePairWidth_measurable ha hb) (affinePairShift_measurable ha hb hc)
    (Measure.quasiMeasurePreserving_fst.ae hpos) (hi.comp_fst unitScalarMeasure) x
  rw [affinePairWidth_inverse_integral] at h
  exact h

theorem affinePairDensity_probability_density (μ : Measure T) [IsProbabilityMeasure μ]
    {a b c : T → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hpos : ∀ᵐ t ∂μ, 0 < max |a t| |b t|) :
    (∀ x, 0 ≤ affinePairDensity μ a b c x) ∧ Integrable (affinePairDensity μ a b c) ∧
      (∫ x, affinePairDensity μ a b c x) = 1 :=
  randomIntervalDensity_probability_density _ _ _ (affinePairWidth_measurable ha hb)
    (affinePairShift_measurable ha hb hc) (Measure.quasiMeasurePreserving_fst.ae hpos)

theorem affinePairDensity_translation_l1 (μ : Measure T) [IsProbabilityMeasure μ]
    {a b c : T → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hpos : ∀ᵐ t ∂μ, 0 < max |a t| |b t|)
    (hi : Integrable (fun t => (max |a t| |b t|)⁻¹) μ) (x y : ℝ) :
    (∫ u, |affinePairDensity μ a b c (u + x) - affinePairDensity μ a b c (u + y)|) ≤
      2 * (∫ t, (max |a t| |b t|)⁻¹ ∂μ) * |x - y| := by
  have h := randomIntervalDensity_translation_l1 (μ.prod unitScalarMeasure) _ _
    (affinePairWidth_measurable ha hb) (affinePairShift_measurable ha hb hc)
    (Measure.quasiMeasurePreserving_fst.ae hpos) (hi.comp_fst unitScalarMeasure) x y
  rw [affinePairWidth_inverse_integral] at h
  exact h

theorem affinePairDensity_test_integral (μ : Measure T) [IsProbabilityMeasure μ]
    {a b c : T → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hpos : ∀ᵐ t ∂μ, 0 < max |a t| |b t|) (φ : ℝ → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, affinePairDensity μ a b c x * φ x) =
      ∫ t, ∫ u, ∫ v, φ (c t + a t * u + b t * v)
        ∂unitScalarMeasure ∂unitScalarMeasure ∂μ := by
  have h := randomIntervalDensity_test_integral (μ.prod unitScalarMeasure) _ _
    (affinePairWidth_measurable ha hb) (affinePairShift_measurable ha hb hc)
    (Measure.quasiMeasurePreserving_fst.ae hpos) φ hφ hbound
  apply h.trans
  have hm : Measurable (fun p : (T × ℝ) × ℝ =>
      φ (affinePairShift a b c p.1 + affinePairWidth a b p.1 * p.2)) :=
    hφ.comp (((affinePairShift_measurable ha hb hc).comp measurable_fst).add
      (((affinePairWidth_measurable ha hb).comp measurable_fst).mul measurable_snd))
  have hi : Integrable (fun p : (T × ℝ) × ℝ =>
      φ (affinePairShift a b c p.1 + affinePairWidth a b p.1 * p.2))
      ((μ.prod unitScalarMeasure).prod unitScalarMeasure) :=
    (integrable_const C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound _))
  rw [integral_prod _ hi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [] with t
  exact uniform_two_affine_sort (a t) (b t) (c t) φ hφ hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScalarCubeFaceSlab
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

def closedScalarCubeDomain (α : Type*) [Fintype α] [DecidableEq α] : Set (Option α → ℝ) :=
  {a | ∀ t : Finset α, scalarCubeValue a t ∈ Set.Icc (0 : ℝ) 1}

theorem scalarCubeDomain_subset_closed (α : Type*) [Fintype α] [DecidableEq α] :
    scalarCubeDomain α ⊆ closedScalarCubeDomain α :=
  fun _ ha t => ⟨(ha t).1.le, (ha t).2.le⟩

theorem closedScalarCubeDomain_isClosed (α : Type*) [Fintype α] [DecidableEq α] :
    IsClosed (closedScalarCubeDomain α) := by
  have heq : closedScalarCubeDomain α = ⋂ t : Finset α, {a | scalarCubeValue a t ∈ Set.Icc (0 : ℝ) 1} := by
    ext a
    simp [closedScalarCubeDomain]
  rw [heq]
  exact isClosed_iInter (fun t => isClosed_Icc.preimage (scalarCubeValue_contDiff t).continuous)

theorem closedScalarCubeDomain_iff_faces {α : Type*} [Fintype α] [DecidableEq α]
    (a : Option α → ℝ) : a ∈ closedScalarCubeDomain α ↔ ∀ i, 0 ≤ scalarCubeFace i a := by
  constructor
  · intro ha i
    rcases i with ⟨side, t⟩
    cases side with
    | false => exact (ha t).1
    | true => exact sub_nonneg.mpr (ha t).2
  · intro ha t
    have hlo : 0 ≤ scalarCubeValue a t := ha (false, t)
    have hhi : 0 ≤ 1 - scalarCubeValue a t := ha (true, t)
    exact ⟨hlo, by linarith⟩

theorem closedScalarCubeDomain_coordinate_abs_le_one {α : Type*} [Fintype α] [DecidableEq α]
    {a : Option α → ℝ} (ha : a ∈ closedScalarCubeDomain α) (r : Option α) : |a r| ≤ 1 := by
  have hzero := ha ∅
  rw [scalarCubeValue_empty] at hzero
  cases r with
  | none => exact abs_le.mpr ⟨by linarith [hzero.1], hzero.2⟩
  | some i =>
    have hi := ha {i}
    rw [scalarCubeValue_singleton] at hi
    exact abs_le.mpr ⟨by linarith [hzero.2, hi.1], by linarith [hzero.1, hi.2]⟩

theorem closedScalarCubeDomain_compact (α : Type*) [Fintype α] [DecidableEq α] :
    IsCompact (closedScalarCubeDomain α) := by
  apply Metric.isCompact_of_isClosed_isBounded (closedScalarCubeDomain_isClosed α)
  apply (Metric.isBounded_closedBall (x := (0 : Option α → ℝ)) (r := 1)).subset
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro r
  simpa only [Real.norm_eq_abs] using closedScalarCubeDomain_coordinate_abs_le_one ha r

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem closedScalarCubeFace_zero_volume {α : Type*} [Fintype α] [DecidableEq α]
    (i : Bool × Finset α) :
    volume (closedScalarCubeDomain α ∩ {a | scalarCubeFace i a = 0}) = 0 := by
  let Z := closedScalarCubeDomain α ∩ {a | scalarCubeFace i a = 0}
  have hZm : MeasurableSet Z := (closedScalarCubeDomain_isClosed α).measurableSet.inter
    (measurableSet_eq_fun (scalarCubeFace_contDiff i).continuous.measurable measurable_const)
  have hZfin : volume Z ≠ ⊤ := ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt
    (closedScalarCubeDomain_compact α).measure_lt_top)
  let s : Set ((α → ℝ) × ℝ) := scalarCubeJoin ⁻¹' Z
  have hs : MeasurableSet s := hZm.preimage (scalarCubeJoin_measurable α)
  have hm := (scalarCubeJoin_measurePreserving α).measure_preimage hZm.nullMeasurableSet
  have hmr := (scalarCubeJoin_measurePreserving α).measureReal_preimage hZm.nullMeasurableSet
  have hsfin : (volume : Measure ((α → ℝ) × ℝ)) s ≠ ⊤ := by
    change volume (scalarCubeJoin ⁻¹' Z) ≠ ⊤
    rw [hm]
    exact hZfin
  have hbase : ∀ z ∈ s, z.1 ∈ Metric.closedBall (0 : α → ℝ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    have h := closedScalarCubeDomain_coordinate_abs_le_one hz.1 (some k)
    simpa only [Real.norm_eq_abs, scalarCubeJoin_some] using h
  have hbound : ∀ b : α → ℝ, volume.real {y | (b, y) ∈ s} ≤ 0 := by
    intro b
    let c : ℝ := if i.1 then 1 - ∑ k ∈ i.2, b k else -(∑ k ∈ i.2, b k)
    have hsub : {y | (b, y) ∈ s} ⊆ {c} := by
      intro y hy
      have heq : scalarCubeFace i (scalarCubeJoin (b, y)) = 0 := hy.2
      rw [scalarCubeJoin_face] at heq
      apply Set.mem_singleton_iff.mpr
      dsimp [c]
      split_ifs at heq ⊢ <;> linarith
    have h := measureReal_mono (μ := volume) hsub (by simp)
    simpa [measureReal_def] using h
  have h := product_measureReal_le_of_fiber_bound
    (volume : Measure (α → ℝ)) (volume : Measure ℝ) s hs hsfin
    (Metric.closedBall (0 : α → ℝ) 1) measurableSet_closedBall
    (isCompact_closedBall _ _).measure_ne_top hbase hbound
  change volume.real s ≤ _ at h
  rw [hmr, mul_zero] at h
  exact (measureReal_eq_zero_iff hZfin).mp (le_antisymm h measureReal_nonneg)

theorem closedScalarCubeDomain_boundary_null (α : Type*) [Fintype α] [DecidableEq α] :
    volume (closedScalarCubeDomain α \ scalarCubeDomain α) = 0 := by
  have hsub : closedScalarCubeDomain α \ scalarCubeDomain α ⊆
      ⋃ i : Bool × Finset α, closedScalarCubeDomain α ∩ {a | scalarCubeFace i a = 0} := by
    intro a ha
    have hn : ¬ ∀ i, 0 < scalarCubeFace i a := by
      intro hp
      apply ha.2
      rw [← positiveInequalityDomain_scalarCubeFace α]
      exact hp
    obtain ⟨i, hi⟩ := not_forall.mp hn
    have hz : scalarCubeFace i a = 0 := le_antisymm (le_of_not_gt hi)
      ((closedScalarCubeDomain_iff_faces a).mp ha.1 i)
    exact Set.mem_iUnion.mpr ⟨i, ha.1, hz⟩
  exact measure_mono_null hsub (measure_iUnion_null closedScalarCubeFace_zero_volume)

theorem scalarCubeDomain_ae_closed (α : Type*) [Fintype α] [DecidableEq α] :
    scalarCubeDomain α =ᵐ[volume] closedScalarCubeDomain α := by
  apply ae_eq_set.mpr
  constructor
  · have he : scalarCubeDomain α \ closedScalarCubeDomain α = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact ha.2 (scalarCubeDomain_subset_closed α ha.1)
    rw [he, measure_empty]
  · exact closedScalarCubeDomain_boundary_null α

noncomputable def closedScalarCubeMeasure (α : Type*) [Fintype α] [DecidableEq α] :
    Measure (Option α → ℝ) :=
  (volume (closedScalarCubeDomain α))⁻¹ • volume.restrict (closedScalarCubeDomain α)

theorem closedScalarCubeMeasure_eq (α : Type*) [Fintype α] [DecidableEq α] :
    closedScalarCubeMeasure α = scalarCubeMeasure α := by
  have hvol := measure_congr (scalarCubeDomain_ae_closed α)
  have hrestrict := Measure.restrict_congr_set (scalarCubeDomain_ae_closed α)
  simp only [closedScalarCubeMeasure, scalarCubeMeasure, ← hvol, ← hrestrict]

instance closedScalarCubeMeasure_probability (α : Type*) [Fintype α] [DecidableEq α] :
    IsProbabilityMeasure (closedScalarCubeMeasure α) := by
  rw [closedScalarCubeMeasure_eq]
  infer_instance

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Classical

def halfOpenScalarCubeDomain (I : Type*) [Fintype I] [DecidableEq I] : Set (Option I → ℝ) :=
  {x | ∀ t : Finset I, scalarCubeValue x t ∈ Set.Ico (0 : ℝ) 1}

theorem halfOpenScalarCubeDomain_measurable (I : Type*) [Fintype I] [DecidableEq I] :
    MeasurableSet (halfOpenScalarCubeDomain I) := by
  have he : halfOpenScalarCubeDomain I = ⋂ t : Finset I,
      (fun x => scalarCubeValue x t) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext x
    simp only [halfOpenScalarCubeDomain, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [he]
  exact MeasurableSet.iInter (fun (t : Finset I) =>
    measurableSet_Ico.preimage (scalarCubeValue_contDiff t).continuous.measurable)

theorem scalarCubeDomain_subset_halfOpen (I : Type*) [Fintype I] [DecidableEq I] :
    scalarCubeDomain I ⊆ halfOpenScalarCubeDomain I :=
  fun _ hx t => ⟨(hx t).1.le, (hx t).2⟩

theorem halfOpenScalarCubeDomain_subset_closed (I : Type*) [Fintype I] [DecidableEq I] :
    halfOpenScalarCubeDomain I ⊆ closedScalarCubeDomain I :=
  fun _ hx t => ⟨(hx t).1, (hx t).2.le⟩

theorem halfOpenScalarCubeDomain_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    {x : Option I → ℝ} (hx : x ∈ halfOpenScalarCubeDomain I) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  exact closedScalarCubeDomain_coordinate_abs_le_one (halfOpenScalarCubeDomain_subset_closed I hx) i

theorem halfOpenScalarCubeDomain_ae (I : Type*) [Fintype I] [DecidableEq I] :
    halfOpenScalarCubeDomain I =ᵐ[volume] scalarCubeDomain I := by
  filter_upwards [scalarCubeDomain_ae_closed I] with x hx
  have hx' : x ∈ scalarCubeDomain I ↔ x ∈ closedScalarCubeDomain I := hx
  constructor
  · intro h
    exact hx'.mpr (halfOpenScalarCubeDomain_subset_closed I h)
  · exact fun h => scalarCubeDomain_subset_halfOpen I h

noncomputable def scalarCubeIndicator (I : Type*) [Fintype I] [DecidableEq I]
    (x : Option I → ℝ) : ℝ := if x ∈ halfOpenScalarCubeDomain I then 1 else 0

theorem scalarCubeIndicator_range (I : Type*) [Fintype I] [DecidableEq I]
    (x : Option I → ℝ) : 0 ≤ scalarCubeIndicator I x ∧ scalarCubeIndicator I x ≤ 1 := by
  unfold scalarCubeIndicator
  split_ifs <;> norm_num

theorem scalarCubeIndicator_zero_outside (I : Type*) [Fintype I] [DecidableEq I]
    (x : Option I → ℝ) (hx : 1 < ‖x‖) : scalarCubeIndicator I x = 0 := by
  apply ite_eq_right
  exact fun h => (not_lt_of_ge (halfOpenScalarCubeDomain_norm_le h)) hx

theorem scalarCubeIndicator_integrable (I : Type*) [Fintype I] [DecidableEq I] :
    Integrable (scalarCubeIndicator I) := by
  change Integrable ((halfOpenScalarCubeDomain I).indicator (fun _ => (1 : ℝ)))
  exact (integrableOn_const ((measure_mono (halfOpenScalarCubeDomain_subset_closed I)).trans_lt
    (closedScalarCubeDomain_compact I).measure_lt_top).ne).integrable_indicator
    (halfOpenScalarCubeDomain_measurable I)

theorem scalarCubeIndicator_integral (I : Type*) [Fintype I] [DecidableEq I] :
    (∫ x, scalarCubeIndicator I x) = volume.real (scalarCubeDomain I) := by
  have he : scalarCubeIndicator I =ᵐ[volume] (scalarCubeDomain I).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [halfOpenScalarCubeDomain_ae I] with x hx
    have hx' : (x ∈ halfOpenScalarCubeDomain I) = (x ∈ scalarCubeDomain I) := propext hx
    change (if x ∈ halfOpenScalarCubeDomain I then 1 else 0) =
      if x ∈ scalarCubeDomain I then 1 else 0
    rw [hx']
  rw [integral_congr_ae he]
  exact integral_indicator_one (scalarCubeDomain_isOpen I).measurableSet

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem scalarCubeValue_smul {α : Type*} [Fintype α] [DecidableEq α]
    (T : ℝ) (a : Option α → ℝ) (vertex : Finset α) :
    scalarCubeValue (T • a) vertex = T * scalarCubeValue a vertex := by
  simp only [scalarCubeValue, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

def scaledScalarCubeDomain (α : Type*) [Fintype α] [DecidableEq α] (T : ℝ) :
    Set (Option α → ℝ) :=
  {a | ∀ vertex : Finset α, scalarCubeValue a vertex ∈ Set.Ioo (0 : ℝ) T}

theorem scaledScalarCubeDomain_smul_iff {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) (a : Option α → ℝ) :
    T • a ∈ scaledScalarCubeDomain α T ↔ a ∈ scalarCubeDomain α := by
  change (∀ vertex, 0 < scalarCubeValue (T • a) vertex ∧ scalarCubeValue (T • a) vertex < T) ↔ _
  simp only [scalarCubeValue_smul, mul_pos_iff_of_pos_left hT,
    mul_lt_iff_lt_one_right hT]
  rfl

theorem scaledScalarCubeDomain_eq_image {α : Type*} [Fintype α] [DecidableEq α]
    {T : ℝ} (hT : 0 < T) :
    scaledScalarCubeDomain α T = (T • ·) '' scalarCubeDomain α := by
  ext a
  constructor
  · intro ha
    refine ⟨T⁻¹ • a, ?_, smul_inv_smul₀ hT.ne' a⟩
    apply (scaledScalarCubeDomain_smul_iff hT _).mp
    simpa only [smul_inv_smul₀ hT.ne'] using ha
  · rintro ⟨a, ha, rfl⟩
    exact (scaledScalarCubeDomain_smul_iff hT a).mpr ha

theorem scaledScalarCubeDomain_isOpen (α : Type*) [Fintype α] [DecidableEq α]
    (T : ℝ) : IsOpen (scaledScalarCubeDomain α T) := by
  have he : scaledScalarCubeDomain α T =
      ⋂ vertex : Finset α, (scalarCubeValue · vertex) ⁻¹' Set.Ioo (0 : ℝ) T := by
    ext a
    simp [scaledScalarCubeDomain]
  rw [he]
  exact isOpen_iInter_of_finite (fun vertex =>
    isOpen_Ioo.preimage (scalarCubeValue_contDiff vertex).continuous)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

def scalarCubeFaceSlab {I : Type*} [Fintype I] [DecidableEq I]
    (i : Bool × Finset I) (u : ℝ) : Set (Option I → ℝ) :=
  Metric.closedBall 0 2 ∩ {x | |scalarCubeFace i x| ≤ u}

theorem scalarCubeFaceSlab_measurable {I : Type*} [Fintype I] [DecidableEq I]
    (i : Bool × Finset I) (u : ℝ) : MeasurableSet (scalarCubeFaceSlab i u) :=
  measurableSet_closedBall.inter (measurableSet_le
    (scalarCubeFace_contDiff i).continuous.abs.measurable measurable_const)

theorem scalarCubeFaceSlab_finite {I : Type*} [Fintype I] [DecidableEq I]
    (i : Bool × Finset I) (u : ℝ) : volume (scalarCubeFaceSlab i u) ≠ ⊤ :=
  ne_of_lt ((measure_mono Set.inter_subset_left).trans_lt (isCompact_closedBall _ _).measure_lt_top)

theorem scalarCubeFaceSlab_fiber_bound {I : Type*} [Fintype I] [DecidableEq I]
    (i : Bool × Finset I) {u : ℝ} (hu : 0 ≤ u) (b : I → ℝ) :
    volume.real {y | scalarCubeJoin (b, y) ∈ scalarCubeFaceSlab i u} ≤ 2*u := by
  let c : ℝ := if i.1 then 1 - ∑ k ∈ i.2, b k else -(∑ k ∈ i.2, b k)
  have hsub : {y | scalarCubeJoin (b, y) ∈ scalarCubeFaceSlab i u} ⊆ Set.Icc (c-u) (c+u) := by
    intro y hy
    have hraw : |scalarCubeFace i (scalarCubeJoin (b,y))| ≤ u := hy.2
    have h := abs_le.mp hraw
    rw [scalarCubeJoin_face] at h
    dsimp only [c]
    split_ifs at h ⊢ <;> constructor <;> linarith
  have hv : volume.real (Set.Icc (c-u) (c+u)) = 2*u := by
    rw [Real.volume_real_Icc]
    simp only [show c+u-(c-u) = 2*u by ring, max_eq_left (by positivity : 0 ≤ 2*u)]
  exact (measureReal_mono (μ := volume) hsub (by simp [Real.volume_Icc])).trans_eq hv

theorem scalarCubeFaceSlab_volume_le {I : Type*} [Fintype I] [DecidableEq I]
    (i : Bool × Finset I) {u : ℝ} (hu : 0 ≤ u) :
    volume.real (scalarCubeFaceSlab i u) ≤ (4 : ℝ)^Fintype.card I * (2*u) := by
  let s := scalarCubeJoin ⁻¹' scalarCubeFaceSlab i u
  have hs : MeasurableSet s := (scalarCubeFaceSlab_measurable i u).preimage (scalarCubeJoin_measurable I)
  have hm := (scalarCubeJoin_measurePreserving I).measure_preimage (scalarCubeFaceSlab_measurable i u).nullMeasurableSet
  have hmr := (scalarCubeJoin_measurePreserving I).measureReal_preimage (scalarCubeFaceSlab_measurable i u).nullMeasurableSet
  have hfin : (volume : Measure ((I → ℝ) × ℝ)) s ≠ ⊤ := by
    change volume (scalarCubeJoin ⁻¹' scalarCubeFaceSlab i u) ≠ ⊤
    rw [hm]
    exact scalarCubeFaceSlab_finite i u
  have hb : ∀ z ∈ s, z.1 ∈ Metric.closedBall (0 : I → ℝ) 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro k
    have hh : ‖scalarCubeJoin z‖ ≤ 2 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.1
    exact (norm_le_pi_norm (scalarCubeJoin z) (some k)).trans hh
  have h := product_measureReal_le_of_fiber_bound
    (volume : Measure (I → ℝ)) (volume : Measure ℝ) s hs hfin
    (Metric.closedBall (0 : I → ℝ) 2) measurableSet_closedBall (isCompact_closedBall _ _).measure_ne_top
    hb (scalarCubeFaceSlab_fiber_bound i hu)
  change volume.real s ≤ _ at h
  rw [hmr] at h
  have hbase : volume.real (Metric.closedBall (0 : I → ℝ) 2) = (4 : ℝ)^Fintype.card I := by
    rw [measureReal_def, Real.volume_pi_closedBall _ (by norm_num)]
    norm_num
  rwa [hbase] at h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.BooleanJetMassBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def booleanJetMassBudget (q h : ℕ) (W : ℝ) : ℝ :=
  (2 : ℝ) ^ q * (W * ((q : ℝ) + 1) ^ h)

theorem booleanJetMassBudget_nonneg (q h : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    0 ≤ booleanJetMassBudget q h W := by unfold booleanJetMassBudget; positivity

theorem booleanJetMassBudget_bound {α : Type*} [Fintype α] (s : Finset α)
    {h H : ℕ} (hh : h ≤ H) {w W : ℝ} (hw : 0 ≤ w) (hW : w ≤ W) :
    (2 : ℝ) ^ s.card * (w * ((Fintype.card α : ℝ) + 1) ^ h) ≤
      booleanJetMassBudget (Fintype.card α) H W := by
  have hb : (1 : ℝ) ≤ (Fintype.card α : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  apply mul_le_mul
  · exact pow_le_pow_right₀ (by norm_num) (Finset.card_le_univ s)
  · exact mul_le_mul hW (pow_le_pow_right₀ hb hh) (by positivity) (hw.trans hW)
  · positivity
  · positivity

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SlicedPairDensity
noncomputable section
namespace OAI

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory

variable {ι : Type*} [Fintype ι]

noncomputable def pairDensity (A B : SlicedProductBlock ι) : ℝ → ℝ :=
  affinePairDensity ((unitBoxMeasure ι).prod (unitBoxMeasure ι))
    (fun p => A.slope p.1) (fun p => B.slope p.2) (fun p => A.base p.1 + B.base p.2)

theorem pairDensity_measurable (A B : SlicedProductBlock ι) : Measurable (pairDensity A B) :=
  affinePairDensity_measurable _ (A.slope_continuous.measurable.comp measurable_fst)
    (B.slope_continuous.measurable.comp measurable_snd)
    ((A.base_continuous.measurable.comp measurable_fst).add
      (B.base_continuous.measurable.comp measurable_snd))

theorem pairDensity_cap {A B : SlicedProductBlock ι} (hA : A.Admissible) (hB : B.Admissible)
    (x : ℝ) : pairDensity A B x ∈ Set.Icc (0 : ℝ) (pairCap A B) := by
  have h := affinePairDensity_cap ((unitBoxMeasure ι).prod (unitBoxMeasure ι))
    (A.slope_continuous.measurable.comp measurable_fst)
    (B.slope_continuous.measurable.comp measurable_snd)
    ((A.base_continuous.measurable.comp measurable_fst).add
      (B.base_continuous.measurable.comp measurable_snd))
    (pairWidth_pos hA hB) (pairWidth_inverse_integrable hA hB) x
  exact ⟨h.1, h.2.trans (pairWidth_inverse_integral_le hA hB)⟩

theorem pairDensity_probability_density {A B : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) :
    (∀ x, 0 ≤ pairDensity A B x) ∧ Integrable (pairDensity A B) ∧
      (∫ x, pairDensity A B x) = 1 :=
  affinePairDensity_probability_density ((unitBoxMeasure ι).prod (unitBoxMeasure ι))
    (A.slope_continuous.measurable.comp measurable_fst)
    (B.slope_continuous.measurable.comp measurable_snd)
    ((A.base_continuous.measurable.comp measurable_fst).add
      (B.base_continuous.measurable.comp measurable_snd)) (pairWidth_pos hA hB)

theorem pairDensity_translation_l1 {A B : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (x y : ℝ) :
    (∫ u, |pairDensity A B (u + x) - pairDensity A B (u + y)|) ≤
      2 * pairCap A B * |x - y| := by
  have h := affinePairDensity_translation_l1 ((unitBoxMeasure ι).prod (unitBoxMeasure ι))
    (A.slope_continuous.measurable.comp measurable_fst)
    (B.slope_continuous.measurable.comp measurable_snd)
    ((A.base_continuous.measurable.comp measurable_fst).add
      (B.base_continuous.measurable.comp measurable_snd))
    (pairWidth_pos hA hB) (pairWidth_inverse_integrable hA hB) x y
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pairWidth_inverse_integral_le hA hB) (by norm_num)) (abs_nonneg _))

theorem pairDensity_test_integral {A B : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) (φ : ℝ → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, pairDensity A B x * φ x) =
      ∫ p : (ι → ℝ) × (ι → ℝ), ∫ u, ∫ v, φ (A.value p.1 u + B.value p.2 v)
        ∂unitScalarMeasure ∂unitScalarMeasure ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι) := by
  have h := affinePairDensity_test_integral ((unitBoxMeasure ι).prod (unitBoxMeasure ι))
    (A.slope_continuous.measurable.comp measurable_fst)
    (B.slope_continuous.measurable.comp measurable_snd)
    ((A.base_continuous.measurable.comp measurable_fst).add
      (B.base_continuous.measurable.comp measurable_snd)) (pairWidth_pos hA hB) φ hφ hbound
  apply h.trans
  apply integral_congr_ae
  filter_upwards [] with p
  apply integral_congr_ae
  filter_upwards [] with u
  apply integral_congr_ae
  filter_upwards [] with v
  rw [value_eq, value_eq]
  congr 1
  simp only [Function.comp_def, Pi.add_apply]
  ring

end Erdos3.SlicedProductBlock

end

end OAI
end

