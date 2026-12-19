import Mathlib

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.BinaryDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def binaryDensity {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (p : X × Y) : ℝ :=
  f p.1 * g p.2

theorem binaryDensity_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (binaryDensity f g) := (hf.comp measurable_fst).mul (hg.comp measurable_snd)

theorem binaryDensity_integrable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f : X → ℝ} {g : Y → ℝ}
    (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (binaryDensity f g) (μ.prod ν) := hf.mul_prod hg

theorem binaryDensity_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (f : X → ℝ) (g : Y → ℝ) :
    (∫ p, binaryDensity f g p ∂μ.prod ν) = (∫ x, f x ∂μ) * ∫ y, g y ∂ν := integral_prod_mul f g

theorem binaryDensity_cap {X Y : Type*} (f : X → ℝ) (g : Y → ℝ) (C D : ℝ≥0)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) D) (p : X × Y) :
    binaryDensity f g p ∈ Set.Icc (0 : ℝ) (C * D) :=
  ⟨mul_nonneg (hf _).1 (hg _).1, mul_le_mul (hf _).2 (hg _).2 (hg _).1 C.coe_nonneg⟩

theorem binaryDensity_lipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℝ) (g : Y → ℝ) (C D L M : ℝ≥0)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (hg : ∀ y, g y ∈ Set.Icc (0 : ℝ) D)
    (hL : LipschitzWith L f) (hM : LipschitzWith M g) :
    LipschitzWith (D * L + C * M) (binaryDensity f g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hdx : dist x.1 y.1 ≤ dist x y := le_max_left _ _
  have hdy : dist x.2 y.2 ≤ dist x y := le_max_right _ _
  have hleft : |f x.1 - f y.1| ≤ (L : ℝ) * dist x y := by
    have h := hL.dist_le_mul x.1 y.1
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdx L.coe_nonneg)
  have hright : |g x.2 - g y.2| ≤ (M : ℝ) * dist x y := by
    have h := hM.dist_le_mul x.2 y.2
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy M.coe_nonneg)
  rw [Real.dist_eq]
  change |f x.1 * g x.2 - f y.1 * g y.2| ≤ _
  calc
    |f x.1 * g x.2 - f y.1 * g y.2| =
        |(f x.1 - f y.1) * g x.2 + f y.1 * (g x.2 - g y.2)| := by congr 1; ring
    _ ≤ |(f x.1 - f y.1) * g x.2| + |f y.1 * (g x.2 - g y.2)| := abs_add_le _ _
    _ = |f x.1 - f y.1| * g x.2 + f y.1 * |g x.2 - g y.2| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hg _).1, abs_of_nonneg (hf _).1]
    _ ≤ ((L : ℝ) * dist x y) * D + C * ((M : ℝ) * dist x y) :=
      add_le_add (mul_le_mul hleft (hg _).2 (hg _).1 (mul_nonneg L.coe_nonneg dist_nonneg))
        (mul_le_mul (hf _).2 hright (abs_nonneg _) C.coe_nonneg)
    _ = (D * L + C * M : ℝ≥0) * dist x y := by push_cast; ring

theorem binaryDensity_test_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f φ : X → ℝ) (g ψ : Y → ℝ) :
    (∫ p, binaryDensity f g p * (φ p.1 * ψ p.2) ∂μ.prod ν) =
      (∫ x, f x * φ x ∂μ) * ∫ y, g y * ψ y ∂ν := by
  calc
    (∫ p, binaryDensity f g p * (φ p.1 * ψ p.2) ∂μ.prod ν) =
        ∫ p, (f p.1 * φ p.1) * (g p.2 * ψ p.2) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [] with p
      unfold binaryDensity
      ring
    _ = _ := integral_prod_mul (fun x => f x * φ x) (fun y => g y * ψ y)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerAbsInterval
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def integerAbsInterval (B : ℝ) : Finset ℤ :=
  Finset.Icc (-⌊B⌋) ⌊B⌋

theorem mem_integerAbsInterval (B : ℝ) (z : ℤ) :
    z ∈ integerAbsInterval B ↔ |(z : ℝ)| ≤ B := by
  rw [integerAbsInterval, Finset.mem_Icc, abs_le]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hn : -z ≤ ⌊B⌋ := by omega
    have hn' := Int.le_floor.mp hn
    have hp := Int.le_floor.mp hhi
    push_cast at hn'
    exact ⟨by linarith, hp⟩
  · rintro ⟨hlo, hhi⟩
    have hn : (-z : ℤ) ≤ ⌊B⌋ := Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr hhi⟩

theorem integerAbsInterval_card_le (B : ℝ) (hB : 0 ≤ B) :
    ((integerAbsInterval B).card : ℝ) ≤ 2 * B + 1 := by
  have hf : (0 : ℤ) ≤ ⌊B⌋ := Int.floor_nonneg.mpr hB
  have hc : ((integerAbsInterval B).card : ℤ) = 2 * ⌊B⌋ + 1 := by
    rw [integerAbsInterval, Int.card_Icc]
    omega
  have hc' : ((integerAbsInterval B).card : ℝ) = 2 * (⌊B⌋ : ℝ) + 1 := by
    exact_mod_cast hc
  rw [hc']
  linarith [Int.floor_le B]

theorem integerAbsInterval_card_le_three (B : ℝ) (hB : 1 ≤ B) :
    ((integerAbsInterval B).card : ℝ) ≤ 3 * B :=
  (integerAbsInterval_card_le B (by linarith)).trans (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedIntervalWindow
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Set

noncomputable def intervalWindow (a b : ℝ) : ℝ → ℝ :=
  (Ioc a b).indicator (fun _ => 1)

theorem intervalWindow_mem_Icc (a b t : ℝ) : intervalWindow a b t ∈ Icc (0 : ℝ) 1 := by
  by_cases ht : t ∈ Ioc a b <;> simp [intervalWindow, ht]

theorem intervalWindow_measurable (a b : ℝ) : Measurable (intervalWindow a b) :=
  measurable_const.indicator measurableSet_Ioc

theorem intervalWindow_integrable (a b : ℝ) : Integrable (intervalWindow a b) := by
  exact (integrableOn_const (s := Ioc a b) (μ := volume) (C := (1 : ℝ))
    (by simp only [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioc

theorem integral_intervalWindow (a b : ℝ) :
    (∫ t, intervalWindow a b t) = max (b - a) 0 := by
  rw [intervalWindow, integral_indicator_const (1 : ℝ) measurableSet_Ioc, smul_eq_mul, mul_one,
    Real.volume_real_Ioc]

private theorem interval_separation {a b c d t : ℝ} (hs : t ∈ Ioc a b) (ht : t ∉ Ioc c d) :
    t ∈ Ioc (min a c) (max a c) ∨ t ∈ Ioc (min b d) (max b d) := by
  by_cases hct : c < t
  · have hdt : d < t := by
      by_contra h
      exact ht ⟨hct, le_of_not_gt h⟩
    exact Or.inr ⟨(min_le_right b d).trans_lt hdt, hs.2.trans (le_max_left b d)⟩
  · exact Or.inl ⟨(min_le_left a c).trans_lt hs.1, (le_of_not_gt hct).trans (le_max_right a c)⟩

theorem intervalWindow_difference_le (a b c d t : ℝ) :
    |intervalWindow a b t - intervalWindow c d t| ≤
      intervalWindow (min a c) (max a c) t + intervalWindow (min b d) (max b d) t := by
  have h₁ := (intervalWindow_mem_Icc (min a c) (max a c) t).1
  have h₂ := (intervalWindow_mem_Icc (min b d) (max b d) t).1
  by_cases hs : t ∈ Ioc a b <;> by_cases ht : t ∈ Ioc c d
  · simpa [intervalWindow, hs, ht] using add_nonneg h₁ h₂
  · have h := interval_separation hs ht
    simp only [intervalWindow, indicator_of_mem hs, indicator_of_notMem ht, sub_zero, abs_one]
    rcases h with h | h
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_right h₂
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_left h₁
  · have h := interval_separation ht hs
    rw [min_comm c a, max_comm c a, min_comm d b, max_comm d b] at h
    simp only [intervalWindow, indicator_of_notMem hs, indicator_of_mem ht, zero_sub, abs_neg, abs_one]
    rcases h with h | h
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_right h₂
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_left h₁
  · simpa [intervalWindow, hs, ht] using add_nonneg h₁ h₂

theorem intervalWindow_integral_difference_le (a b c d : ℝ) :
    (∫ t, |intervalWindow a b t - intervalWindow c d t|) ≤ |c - a| + |d - b| := by
  have hf : Integrable (fun t => |intervalWindow a b t - intervalWindow c d t|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      ((intervalWindow_integrable a b).sub (intervalWindow_integrable c d)).norm
  have hg : Integrable (fun t => intervalWindow (min a c) (max a c) t +
      intervalWindow (min b d) (max b d) t) := by
    exact (intervalWindow_integrable (min a c) (max a c)).add
      (intervalWindow_integrable (min b d) (max b d))
  have h := integral_mono hf hg
    (fun t => intervalWindow_difference_le a b c d t)
  rw [integral_add (intervalWindow_integrable _ _) (intervalWindow_integrable _ _),
    integral_intervalWindow, integral_intervalWindow,
    max_sub_min_eq_abs, max_sub_min_eq_abs,
    max_eq_left (abs_nonneg _), max_eq_left (abs_nonneg _)] at h
  simpa only [abs_sub_comm] using h

theorem intervalWindow_translation_le (a b x y : ℝ) :
    (∫ t, |intervalWindow (x + a) (x + b) t - intervalWindow (y + a) (y + b) t|) ≤ 2 * |x - y| := by
  have h := intervalWindow_integral_difference_le (x + a) (x + b) (y + a) (y + b)
  simpa only [add_sub_add_right_eq_sub, abs_sub_comm, two_mul] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def normalizedIntervalWindow (ℓ x t : ℝ) : ℝ :=
  intervalWindow x (x + ℓ) t / ℓ

theorem normalizedIntervalWindow_nonneg {ℓ : ℝ} (hℓ : 0 < ℓ) (x t : ℝ) :
    0 ≤ normalizedIntervalWindow ℓ x t := div_nonneg (intervalWindow_mem_Icc _ _ _).1 hℓ.le

theorem normalizedIntervalWindow_le {ℓ : ℝ} (hℓ : 0 < ℓ) (x t : ℝ) :
    normalizedIntervalWindow ℓ x t ≤ 1 / ℓ :=
  div_le_div_of_nonneg_right (intervalWindow_mem_Icc _ _ _).2 hℓ.le

theorem normalizedIntervalWindow_integrable (ℓ x : ℝ) :
    Integrable (normalizedIntervalWindow ℓ x) := (intervalWindow_integrable _ _).div_const ℓ

theorem normalizedIntervalWindow_measurable (ℓ x : ℝ) :
    Measurable (normalizedIntervalWindow ℓ x) := (intervalWindow_measurable _ _).div_const ℓ

theorem normalizedIntervalWindow_mass {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    (∫ t, normalizedIntervalWindow ℓ x t) = 1 := by
  unfold normalizedIntervalWindow
  rw [integral_div, integral_intervalWindow]
  simp only [add_sub_cancel_left, max_eq_left hℓ.le, div_self hℓ.ne']

theorem normalizedIntervalWindow_translation_le {ℓ : ℝ} (hℓ : 0 < ℓ) (x y : ℝ) :
    (∫ t, |normalizedIntervalWindow ℓ x t - normalizedIntervalWindow ℓ y t|) ≤
      2 / ℓ * |x - y| := by
  have heq (t : ℝ) : |normalizedIntervalWindow ℓ x t - normalizedIntervalWindow ℓ y t| =
      |intervalWindow x (x + ℓ) t - intervalWindow y (y + ℓ) t| / ℓ := by
    rw [normalizedIntervalWindow, normalizedIntervalWindow, ← sub_div, abs_div, abs_of_pos hℓ]
  simp_rw [heq]
  rw [integral_div]
  have h := div_le_div_of_nonneg_right (intervalWindow_translation_le 0 ℓ x y) hℓ.le
  simpa only [add_zero, div_mul_eq_mul_div] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelMixtureControl
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def kernelAverage {X T : Type*} [MeasurableSpace T]
    (μ : Measure T) (K : X → T → ℝ) (g : T → ℝ) (x : X) : ℝ := ∫ t, K x t * g t ∂μ

theorem kernelAverage_lipschitz {X T : Type*} [PseudoMetricSpace X] [MeasurableSpace T]
    (μ : Measure T) (K : X → T → ℝ) (g : T → ℝ) (C D : ℝ≥0)
    (hK : ∀ x, Integrable (K x) μ) (hg : AEStronglyMeasurable g μ)
    (hgC : ∀ t, ‖g t‖ ≤ C)
    (hmove : ∀ x y, (∫ t, |K x t - K y t| ∂μ) ≤ D * dist x y) :
    LipschitzWith (C * D) (kernelAverage μ K g) := by
  have hint (x) : Integrable (fun t => K x t * g t) μ :=
    (hK x).mul_bdd hg (Filter.Eventually.of_forall hgC)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |(∫ t, K x t * g t ∂μ) - ∫ t, K y t * g t ∂μ| ≤ _
  rw [← integral_sub (hint x) (hint y)]
  have hd : Integrable (fun t => |K x t - K y t|) μ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hK x).sub (hK y)).norm
  have hpoint (t) : ‖K x t * g t - K y t * g t‖ ≤ (C : ℝ) * |K x t - K y t| := by
    rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hgC t) (abs_nonneg (K x t - K y t))
  have h := norm_integral_le_of_norm_le (hd.const_mul (C : ℝ)) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at h
  rw [Real.norm_eq_abs] at h
  apply h.trans
  have hbound := mul_le_mul_of_nonneg_left (hmove x y) C.coe_nonneg
  simpa only [NNReal.coe_mul, mul_assoc] using hbound

theorem kernelAverage_nonneg {X T : Type*} [MeasurableSpace T]
    (μ : Measure T) (K : X → T → ℝ) (g : T → ℝ)
    (hK : ∀ x t, 0 ≤ K x t) (hg : ∀ t, 0 ≤ g t) (x : X) :
    0 ≤ kernelAverage μ K g x := integral_nonneg (fun t => mul_nonneg (hK x t) (hg t))

theorem kernelAverage_cap {X T : Type*} [MeasurableSpace T]
    (μ : Measure T) (K : X → T → ℝ) (g : T → ℝ) {C : ℝ}
    (hK : ∀ x, Integrable (K x) μ) (hK0 : ∀ x t, 0 ≤ K x t)
    (hmass : ∀ x, (∫ t, K x t ∂μ) = 1) (hg : AEStronglyMeasurable g μ)
    (hgC : ∀ t, g t ∈ Set.Icc (0 : ℝ) C) (x : X) :
    kernelAverage μ K g x ≤ C := by
  have hnorm (t) : ‖g t‖ ≤ C := by simpa only [Real.norm_of_nonneg (hgC t).1] using (hgC t).2
  have hint : Integrable (fun t => K x t * g t) μ := (hK x).mul_bdd hg (Filter.Eventually.of_forall hnorm)
  have h := integral_mono hint ((hK x).mul_const C)
    (fun t => mul_le_mul_of_nonneg_left (hgC t).2 (hK0 x t))
  simpa only [kernelAverage, integral_mul_const, hmass, one_mul] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem fixedKernelMixture_lipschitz {X T : Type*} [PseudoMetricSpace X] [MeasurableSpace T]
    (μ : Measure T) (K : T → ℝ) (g : X → T → ℝ) (L : ℝ≥0)
    (hK : Integrable K μ) (hK0 : ∀ t, 0 ≤ K t) (hKmass : (∫ t, K t ∂μ) = 1)
    (hint : ∀ x, Integrable (fun t => K t * g x t) μ)
    (hLip : ∀ t, LipschitzWith L (fun x => g x t)) :
    LipschitzWith L (fun x => ∫ t, K t * g x t ∂μ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← integral_sub (hint x) (hint y)]
  have hpoint (t) : ‖K t * g x t - K t * g y t‖ ≤ K t * ((L : ℝ) * dist x y) := by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hK0 t)]
    apply mul_le_mul_of_nonneg_left _ (hK0 t)
    simpa only [Real.dist_eq, Real.norm_eq_abs] using (hLip t).dist_le_mul x y
  have h := norm_integral_le_of_norm_le (hK.mul_const ((L : ℝ) * dist x y))
    (Filter.Eventually.of_forall hpoint)
  simpa only [Real.norm_eq_abs, integral_mul_const, hKmass, one_mul] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem fixedKernelMixture_difference_le {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (g f h : T → ℝ) (hg : Integrable g μ) (hg0 : ∀ t, 0 ≤ g t)
    (hgmass : (∫ t, g t ∂μ) = 1)
    (hf : Integrable (fun t => g t * f t) μ) (hh : Integrable (fun t => g t * h t) μ)
    {E : ℝ} (he : ∀ t, g t ≠ 0 → |f t-h t| ≤ E) :
    |(∫ t, g t * f t ∂μ) - ∫ t, g t * h t ∂μ| ≤ E := by
  rw [← integral_sub hf hh]
  have hb (t) : ‖g t * f t-g t * h t‖ ≤ g t * E := by
    by_cases ht : g t = 0
    · simp only [ht, zero_mul, sub_self, norm_zero, le_refl]
    · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hg0 t), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (he t ht) (hg0 t)
  have hi := norm_integral_le_of_norm_le (hg.mul_const E) (Filter.Eventually.of_forall hb)
  simpa only [Real.norm_eq_abs, integral_mul_const, hgmass, one_mul] using hi

theorem fixedKernelMixture_abs_le {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (g f : T → ℝ) (hg : Integrable g μ) (hg0 : ∀ t, 0 ≤ g t)
    (hgmass : (∫ t, g t ∂μ) = 1) {H : ℝ}
    (hb : ∀ t, g t ≠ 0 → |f t| ≤ H) : |∫ t, g t * f t ∂μ| ≤ H := by
  have hpoint (t) : ‖g t * f t‖ ≤ g t * H := by
    by_cases ht : g t = 0
    · simp only [ht, zero_mul, norm_zero, le_refl]
    · rw [norm_mul, Real.norm_of_nonneg (hg0 t), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb t ht) (hg0 t)
  have hi := norm_integral_le_of_norm_le (hg.mul_const H) (Filter.Eventually.of_forall hpoint)
  simpa only [Real.norm_eq_abs, integral_mul_const, hgmass, one_mul] using hi

theorem fixedKernelMixture_lipschitzOn {X T : Type*} [PseudoMetricSpace X] [MeasurableSpace T]
    (μ : Measure T) (g : T → ℝ) (F : X → T → ℝ) (S : Set X) (L : ℝ≥0)
    (hg : Integrable g μ) (hg0 : ∀ t, 0 ≤ g t) (hgmass : (∫ t, g t ∂μ) = 1)
    (hint : ∀ x ∈ S, Integrable (fun t => g t * F x t) μ)
    (hLip : ∀ t, g t ≠ 0 → LipschitzOnWith L (fun x => F x t) S) :
    LipschitzOnWith L (fun x => ∫ t, g t * F x t ∂μ) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq]
  exact fixedKernelMixture_difference_le μ g (F x) (F y) hg hg0 hgmass (hint x hx) (hint y hy)
    (fun t ht => (hLip t ht).dist_le_mul x hx y hy)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProperSubspaceCount
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι : Type*} [Fintype ι]

theorem exists_coordinate_injective_of_ne_top
    (U : Submodule ℝ (ι → ℝ)) (hU : U ≠ ⊤) :
    ∃ j : ι, ∀ x ∈ U, ∀ y ∈ U, (∀ i, i ≠ j → x i = y i) → x = y := by
  classical
  obtain ⟨f, hf, hzero⟩ := U.exists_dual_map_eq_bot_of_lt_top hU.lt_top inferInstance
  have hfzero : ∀ x ∈ U, f x = 0 := by
    intro x hx
    have hm : f x ∈ U.map f := ⟨x, hx, rfl⟩
    simpa only [hzero, Submodule.mem_bot] using hm
  have hcoord : ∃ j : ι, f (fun i => if j = i then 1 else 0) ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    apply LinearMap.ext
    intro x
    change f x = 0
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [h, smul_zero, Finset.sum_const_zero]
  obtain ⟨j, hj⟩ := hcoord
  refine ⟨j, ?_⟩
  intro x hx y hy hxy
  have he : f (x - y) = (x j - y j) * f (fun i => if j = i then 1 else 0) := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    apply Finset.sum_eq_single j
    · intro i _ hij
      simp only [Pi.sub_apply, hxy i hij, sub_self, zero_smul]
    · simp
  have hjxy : x j = y j := by
    rw [map_sub, hfzero x hx, hfzero y hy, sub_self] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right hj)
  funext i
  by_cases hij : i = j
  · simpa only [hij] using hjxy
  · exact hxy i hij

theorem integer_points_card_le_of_proper_subspace [DecidableEq ι]
    (U : Submodule ℝ (ι → ℝ)) (hU : U ≠ ⊤)
    (H : Finset (ι → ℤ)) (S : ι → Finset ℤ)
    (hmem : ∀ h ∈ H, (fun i => (h i : ℝ)) ∈ U)
    (hbound : ∀ h ∈ H, ∀ i, h i ∈ S i) :
    ∃ j : ι, H.card ≤ ∏ i : {i : ι // i ≠ j}, (S i.val).card := by
  classical
  obtain ⟨j, hj⟩ := exists_coordinate_injective_of_ne_top U hU
  refine ⟨j, ?_⟩
  let restrict : (ι → ℤ) → ({i : ι // i ≠ j} → ℤ) := fun h i => h i.val
  have hcard : H.card ≤ (Fintype.piFinset (fun i : {i : ι // i ≠ j} => S i.val)).card := by
    apply Finset.card_le_card_of_injOn restrict
    · intro h hh
      exact Fintype.mem_piFinset.mpr (fun i => hbound h hh i.val)
    · intro h hh k hk heq
      have he : (fun i => (h i : ℝ)) = (fun i => (k i : ℝ)) := by
        apply hj _ (hmem h hh) _ (hmem k hk)
        intro i hi
        exact_mod_cast congrFun heq ⟨i, hi⟩
      funext i
      exact_mod_cast congrFun he i
  simpa only [Fintype.card_piFinset] using hcard

theorem integer_points_span_eq_top_of_card [DecidableEq ι]
    (H : Finset (ι → ℤ)) (S : ι → Finset ℤ)
    (hbound : ∀ h ∈ H, ∀ i, h i ∈ S i)
    (hcard : ∀ j : ι, (∏ i : {i : ι // i ≠ j}, (S i.val).card) < H.card) :
    Submodule.span ℝ {x : ι → ℝ | ∃ h ∈ H, x = fun i => (h i : ℝ)} = ⊤ := by
  by_contra h
  obtain ⟨j, hj⟩ := integer_points_card_le_of_proper_subspace _ h H S
    (fun h hh => Submodule.subset_span ⟨h, hh, rfl⟩) hbound
  exact (hcard j).not_ge hj

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EuclideanBisectorNull
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem linear_levelset_measure_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (f : E →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) : μ {x : E | f x = c} = 0 := by
  let S : AffineSubspace ℝ E := (affineSpan ℝ ({c} : Set ℝ)).comap f.toAffineMap
  have hS : (S : Set E) = {x : E | f x = c} := by
    ext x
    simp [S]
  have hproper : S ≠ ⊤ := by
    intro he
    have hall : ∀ x : E, f x = c := by
      intro x
      have hx : x ∈ S := by rw [he]; trivial
      change x ∈ (S : Set E) at hx
      simpa only [hS, Set.mem_ofPred_eq] using hx
    have hc : c = 0 := by simpa using (hall 0).symm
    apply hf
    ext x
    simpa only [hc, LinearMap.zero_apply] using hall x
  rw [← hS]
  exact μ.addHaar_affineSubspace S hproper

theorem euclidean_bisector_measure_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (a b : E) (hab : a ≠ b) :
    μ {x : E | ‖x - a‖ = ‖x - b‖} = 0 := by
  let f : E →ₗ[ℝ] ℝ := (innerSL ℝ (b - a)).toLinearMap
  have hf : f ≠ 0 := by
    intro he
    have hz : inner ℝ (b - a) (b - a) = 0 := by
      simpa only [f, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        LinearMap.zero_apply] using LinearMap.congr_fun he (b - a)
    exact hab (sub_eq_zero.mp ((inner_self_eq_zero).mp hz)).symm
  apply measure_mono_null (t := {x : E | f x = (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2})
  · intro x hx
    change inner ℝ (b - a) x = (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2
    rw [inner_sub_left, real_inner_comm x b, real_inner_comm x a]
    have he : ‖x - a‖ ^ 2 = ‖x - b‖ ^ 2 := congrArg (fun t : ℝ => t ^ 2) hx
    rw [norm_sub_sq_real, norm_sub_sq_real] at he
    linarith
  · exact linear_levelset_measure_zero μ f hf _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SpanSubsetBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem exists_basis_of_span_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (S : Set E) :
    ∃ d : ℕ, ∃ b : Basis (Fin d) ℝ (Submodule.span ℝ S),
      d = finrank ℝ (Submodule.span ℝ S) ∧ ∀ i, (b i).val ∈ S := by
  classical
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℝ S
  let : Fintype s := hli.setFinite.fintype
  have he : Submodule.span ℝ (Set.range ((↑) : s → E)) = Submodule.span ℝ S := by
    simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using hspan
  let b₀ : Basis s ℝ (Submodule.span ℝ S) := (Basis.span hli).map (LinearEquiv.ofEq _ _ he)
  let b := b₀.reindex (Fintype.equivFin s)
  refine ⟨Fintype.card s, b, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using (finrank_eq_card_basis b).symm
  intro i
  have hb : (b i).val = ((Fintype.equivFin s).symm i).val := by
    simp only [b, Basis.reindex_apply, b₀, Basis.map_apply]
    exact Basis.coe_span_apply hli _
  rw [hb]
  exact hs ((Fintype.equivFin s).symm i).property

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ZSpanRounding
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem exists_zspan_near_of_basis_bound {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis ι ℝ E) (R : ℝ) (hb : ∀ i, ‖b i‖ ≤ R) (x : E) :
    ∃ z ∈ Submodule.span ℤ (Set.range b), ‖x - z‖ ≤ (Fintype.card ι : ℝ) * R / 2 := by
  classical
  let a : ι → ℤ := fun i => round (b.repr x i)
  let z : E := ∑ i, (a i : ℝ) • b i
  have hz : z ∈ Submodule.span ℤ (Set.range b) := by
    apply Submodule.sum_mem
    intro i _
    rw [Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have he : x - z = ∑ i, (b.repr x i - (a i : ℝ)) • b i := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [b.sum_repr]
  refine ⟨z, hz, ?_⟩
  rw [he]
  calc
    _ ≤ ∑ i, ‖(b.repr x i - (a i : ℝ)) • b i‖ := norm_sum_le _ _
    _ = ∑ i, |b.repr x i - (a i : ℝ)| * ‖b i‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _i : ι, (1 / 2 : ℝ) * R := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (abs_sub_round (b.repr x i)) (hb i) (norm_nonneg _) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDensityBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem natPolynomial_eval_nonneg (P : Polynomial ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ P.eval₂ (Nat.castRingHom ℝ) p := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))

theorem exists_natPolynomial_eval_budget (P : Polynomial ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ p : ℝ, 0 ≤ p →
      P.eval₂ (Nat.castRingHom ℝ) p ≤ (p + N) ^ N := by
  let N := P.eval 1 + P.natDegree + 2
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  intro p hp
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by dsimp [N]; omega)
  have ht : 1 ≤ p + N := by linarith
  have hcoeff : ((P.eval 1 : ℕ) : ℝ) ≤ p + N := by
    have h : P.eval 1 ≤ N := by dsimp [N]; omega
    exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_left hp)
  have hsum : (∑ n ∈ P.support, (P.coeff n : ℝ)) = ((P.eval 1 : ℕ) : ℝ) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp only [one_pow, mul_one, Nat.cast_sum]
  calc
    P.eval₂ (Nat.castRingHom ℝ) p = ∑ n ∈ P.support, (P.coeff n : ℝ) * p ^ n := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      rfl
    _ ≤ ∑ n ∈ P.support, (P.coeff n : ℝ) * (p + N) ^ P.natDegree := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (pow_le_pow_left₀ hp (le_add_of_nonneg_right (Nat.cast_nonneg N)) n).trans
      exact pow_le_pow_right₀ ht (Polynomial.le_natDegree_of_mem_supp n hn)
    _ = ((P.eval 1 : ℕ) : ℝ) * (p + N) ^ P.natDegree := by rw [← Finset.sum_mul, hsum]
    _ ≤ (p + N) * (p + N) ^ P.natDegree :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by linarith) _)
    _ = (p + N) ^ (P.natDegree + 1) := (pow_succ' _ _).symm
    _ ≤ (p + N) ^ N := pow_le_pow_right₀ ht (by dsimp [N]; omega)

end Erdos3

end

section

namespace Erdos3

theorem exists_majorPhaseDetectedDecomposition_budget (a b c m d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let E := (p + a) ^ a
      let Q := E + p + 1
      let P := (Q + b) ^ b + Q
      let D := (P + c) ^ c
      let B := (p + C) ^ C
      E ≤ B ∧ E + D ≤ B ∧ (m : ℝ) * p + D ≤ B ∧
        (m : ℝ) * E + D ≤ B ∧ (d : ℝ) * E + D ≤ B ∧
        (d : ℝ) * p + D ≤ B ∧ D ≤ B := by
  let E : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let Q : Polynomial ℕ := E + Polynomial.X + 1
  let P : Polynomial ℕ := (Q + Polynomial.C b) ^ b + Q
  let D : Polynomial ℕ := (P + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (E + D + Polynomial.C (m + d + 1) * (Polynomial.X + E) + 1)
  refine ⟨C, hC, ?_⟩
  intro p hp
  dsimp only
  let e : ℝ := (p + a) ^ a
  let q : ℝ := e + p + 1
  let r : ℝ := (q + b) ^ b + q
  let δ : ℝ := (r + c) ^ c
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have htotal : e + δ + ((m : ℝ) + d + 1) * (p + e) + 1 ≤ (p + C) ^ C := by
    simpa [E, Q, P, D, e, q, r, δ, Polynomial.eval₂_pow, Nat.cast_add] using hbudget p hp
  change e ≤ _ ∧ e + δ ≤ _ ∧ (m : ℝ) * p + δ ≤ _ ∧
    (m : ℝ) * e + δ ≤ _ ∧ (d : ℝ) * e + δ ≤ _ ∧
    (d : ℝ) * p + δ ≤ _ ∧ δ ≤ _
  have hmp : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  have hme : 0 ≤ (m : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he
  have hdp : 0 ≤ (d : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  have hde : 0 ≤ (d : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem pow_mul_exp_le_exp_of_le_budget {q p D B : ℝ} {h m : ℕ}
    (hq0 : 0 ≤ q) (hq : q ≤ Real.exp p) (hp : 0 ≤ p)
    (hh : h ≤ m) (hbudget : (m : ℝ) * p + D ≤ B) :
    q ^ h * Real.exp D ≤ Real.exp B := by
  calc
    q ^ h * Real.exp D ≤ (Real.exp p) ^ h * Real.exp D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq0 hq h) (Real.exp_nonneg D)
    _ = Real.exp ((h : ℝ) * p + D) := by rw [← Real.exp_nat_mul, Real.exp_add]
    _ ≤ Real.exp B := by
      apply Real.exp_le_exp.mpr
      have hmul : (h : ℝ) * p ≤ (m : ℝ) * p :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hp
      linarith

theorem nat_pow_mul_le_exp_of_le_budget {q l d : ℕ} {p D B : ℝ}
    (hq : (q : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp D)
    (hbudget : (d : ℝ) * p + D ≤ B) :
    ((q ^ d * l : ℕ) : ℝ) ≤ Real.exp B := by
  calc
    ((q ^ d * l : ℕ) : ℝ) = (q : ℝ) ^ d * (l : ℝ) := by norm_cast
    _ ≤ (Real.exp p) ^ d * Real.exp D :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg q) hq d) hl
        (Nat.cast_nonneg l) (pow_nonneg (Real.exp_nonneg p) d)
    _ = Real.exp ((d : ℝ) * p + D) := by rw [← Real.exp_nat_mul, Real.exp_add]
    _ ≤ Real.exp B := Real.exp_le_exp.mpr hbudget

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

def polynomialDensityBudget (e : ℕ) (P : ℝ) : ℝ :=
  (P+e)^e + (P+1)*P + P + 1

theorem polynomialDensityBudget_nonneg (e : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ polynomialDensityBudget e P := by
  unfold polynomialDensityBudget
  positivity

theorem polynomialDensityBudget_dominates (e : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    P ≤ polynomialDensityBudget e P ∧
      (P+e)^e ≤ polynomialDensityBudget e P ∧
      (P+1)*P ≤ polynomialDensityBudget e P := by
  have he : 0 ≤ (P+e)^e := by positivity
  have hp : 0 ≤ (P+1)*P := by positivity
  unfold polynomialDensityBudget
  constructor
  · linarith
  constructor <;> linarith

theorem coefficientSampleDomain_card_le_budget {I K : Type*} [Fintype I] [Fintype K]
    (e : ℕ) {P : ℝ} (hP : 0 ≤ P) (hI : (Fintype.card I : ℝ) ≤ P)
    (hK : (Fintype.card K : ℝ) ≤ P) :
    (Fintype.card (Option K × I) : ℝ) ≤ polynomialDensityBudget e P := by
  calc
    _ = ((Fintype.card K : ℝ)+1)*(Fintype.card I : ℝ) := by simp
    _ ≤ (P+1)*P := by gcongr
    _ ≤ _ := (polynomialDensityBudget_dominates e hP).2.2

theorem exists_polynomial_density_threshold (e A₀ : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ P : ℝ, 0 ≤ P →
      (polynomialDensityBudget e P + A₀)^A₀ ≤ (P+A)^A := by
  let t : Polynomial ℕ := (Polynomial.X+Polynomial.C e)^e +
    (Polynomial.X+1)*Polynomial.X + Polynomial.X + 1
  obtain ⟨A, hA, hb⟩ := exists_natPolynomial_eval_budget ((t+Polynomial.C A₀)^A₀)
  refine ⟨A, hA, ?_⟩
  intro P hP
  simpa [t, polynomialDensityBudget, Polynomial.eval₂_pow] using hb P hP

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.DenseIntegerSpan
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bounded_integer_points_card_le_of_proper_subspace
    (U : Submodule ℝ (ι → ℝ)) (hU : U ≠ ⊤)
    (H : Finset (ι → ℤ)) (T : ι → ℝ) (R : ℝ)
    (hT : ∀ i, 1 ≤ T i) (hR : 1 ≤ R)
    (hmem : ∀ h ∈ H, (fun i => (h i : ℝ)) ∈ U)
    (hbound : ∀ h ∈ H, ∀ i, |(h i : ℝ)| ≤ R * T i) :
    ∃ j : ι, (H.card : ℝ) ≤
      (3 * R) ^ (Fintype.card ι - 1) * ∏ i : {i : ι // i ≠ j}, T i.val := by
  classical
  obtain ⟨j, hj⟩ := integer_points_card_le_of_proper_subspace U hU H
    (fun i => integerAbsInterval (R * T i)) hmem
    (fun h hh i => (mem_integerAbsInterval _ _).mpr (hbound h hh i))
  refine ⟨j, ?_⟩
  have hnum : Fintype.card {i : ι // i ≠ j} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  calc
    (H.card : ℝ) ≤ ∏ i : {i : ι // i ≠ j}, ((integerAbsInterval (R * T i.val)).card : ℝ) := by
      exact_mod_cast hj
    _ ≤ ∏ i : {i : ι // i ≠ j}, (3 * R) * T i.val := by
      apply Finset.prod_le_prod₀
      · intro i _
        positivity
      · intro i _
        have hRT : 1 ≤ R * T i.val := by
          simpa only [mul_one] using mul_le_mul hR (hT i.val)
            (show (0 : ℝ) ≤ 1 by norm_num) (show 0 ≤ R by linarith)
        simpa only [mul_assoc] using integerAbsInterval_card_le_three (R * T i.val)
          hRT
    _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const,
        Finset.card_univ, hnum]

theorem integer_points_span_eq_top_of_density
    (H : Finset (ι → ℤ)) (T : ι → ℝ) (R δ : ℝ)
    (hT : ∀ i, 1 ≤ T i) (hR : 1 ≤ R)
    (hbound : ∀ h ∈ H, ∀ i, |(h i : ℝ)| ≤ R * T i)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hlarge : ∀ i, (3 * R) ^ (Fintype.card ι - 1) < δ * T i) :
    Submodule.span ℝ {x : ι → ℝ | ∃ h ∈ H, x = fun i => (h i : ℝ)} = ⊤ := by
  classical
  by_contra hspan
  obtain ⟨j, hj⟩ := bounded_integer_points_card_le_of_proper_subspace _ hspan H T R hT hR
    (fun h hh => Submodule.subset_span ⟨h, hh, rfl⟩) hbound
  have hp : 0 < ∏ i : {i : ι // i ≠ j}, T i.val :=
    Finset.prod_pos (fun i _ => lt_of_lt_of_le zero_lt_one (hT i.val))
  have hprod : T j * (∏ i : {i : ι // i ≠ j}, T i.val) = ∏ i, T i := by
    have he : (∏ i ∈ Finset.univ.erase j, T i) = ∏ i : {i : ι // i ≠ j}, T i.val :=
      Finset.prod_subtype _ (by simp) T
    rw [← he]
    exact Finset.mul_prod_erase Finset.univ T (Finset.mem_univ j)
  have hstrict := mul_lt_mul_of_pos_right (hlarge j) hp
  have hidentity : δ * T j * (∏ i : {i : ι // i ≠ j}, T i.val) = δ * ∏ i, T i := by
    rw [mul_assoc, hprod]
  rw [hidentity] at hstrict
  exact (hstrict.trans_le hdense).not_ge hj

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeVoronoiPacking
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (Λ : Submodule ℤ E)

def latticeVoronoi : Set E := {x : E | ∀ z : Λ, ‖x‖ ≤ ‖x - z.val‖}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeVoronoi_closed : IsClosed (latticeVoronoi Λ) := by
  change IsClosed {x : E | ∀ z : Λ, ‖x‖ ≤ ‖x - z.val‖}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter (fun z => isClosed_le continuous_norm ((continuous_id.sub continuous_const).norm))

theorem exists_sub_mem_latticeVoronoi [DiscreteTopology Λ] (x : E) :
    ∃ z : Λ, x - z.val ∈ latticeVoronoi Λ := by
  have hclosed : IsClosed (Λ : Set E) :=
    (AddSubgroup.isClosed_of_discreteTopology : IsClosed (Λ.toAddSubgroup : Set E))
  obtain ⟨z, hz, he⟩ := hclosed.exists_infDist_eq_dist ⟨0, Λ.zero_mem⟩ x
  refine ⟨⟨z, hz⟩, ?_⟩
  intro w
  have hnear := Metric.infDist_le_dist_of_mem (x := x) (Λ.add_mem hz w.property)
  rw [he, dist_eq_norm, dist_eq_norm] at hnear
  simpa only [sub_add_eq_sub_sub] using hnear

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeVoronoi_subset_closedBall (B : ℝ)
    (hcover : ∀ x : E, ∃ z : Λ, ‖x - z.val‖ ≤ B) :
    latticeVoronoi Λ ⊆ Metric.closedBall 0 B := by
  intro x hx
  obtain ⟨z, hz⟩ := hcover x
  exact mem_closedBall_zero_iff.mpr ((hx z).trans hz)

theorem latticeVoronoi_isAddFundamentalDomain [DiscreteTopology Λ]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    IsAddFundamentalDomain Λ (latticeVoronoi Λ) μ where
  nullMeasurableSet := (latticeVoronoi_closed Λ).measurableSet.nullMeasurableSet
  ae_covers := Filter.Eventually.of_forall fun x => by
    obtain ⟨z, hz⟩ := exists_sub_mem_latticeVoronoi Λ x
    refine ⟨-z, ?_⟩
    simpa only [Submodule.vadd_def, vadd_eq_add, Submodule.coe_neg, neg_add_eq_sub] using hz
  aedisjoint := by
    intro a b hab
    apply measure_mono_null (t := {x : E | ‖x - a.val‖ = ‖x - b.val‖})
    · intro x hx
      obtain ⟨y, hy, hya⟩ := hx.1
      obtain ⟨z, hz, hzb⟩ := hx.2
      have hay : a.val + y = x := hya
      have hbz : b.val + z = x := hzb
      have hyx : y = x - a.val := by rw [← hay]; abel
      have hzx : z = x - b.val := by rw [← hbz]; abel
      have h₁ := hy (b - a)
      have h₂ := hz (a - b)
      change ‖y‖ ≤ ‖y - (b.val - a.val)‖ at h₁
      change ‖z‖ ≤ ‖z - (a.val - b.val)‖ at h₂
      rw [hyx] at h₁
      rw [hzx] at h₂
      have hsub₁ : x - a.val - (b.val - a.val) = x - b.val := by abel
      have hsub₂ : x - b.val - (a.val - b.val) = x - a.val := by abel
      rw [hsub₁] at h₁
      rw [hsub₂] at h₂
      exact le_antisymm h₁ h₂
    · exact euclidean_bisector_measure_zero μ a.val b.val (fun he => hab (Subtype.ext he))

end Erdos3

end

section

namespace Erdos3

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] (Λ : Submodule ℤ E) (R : ℝ)

def shortVectorSpan : Submodule ℝ E :=
  Submodule.span ℝ {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}

noncomputable def shortVectorLattice : Submodule ℤ (shortVectorSpan Λ R) :=
  ZLattice.comap ℝ Λ (shortVectorSpan Λ R).subtype

omit [FiniteDimensional ℝ E] in
theorem mem_shortVectorSpan {x : E} (hx : x ∈ Λ) (hR : ‖x‖ ≤ R) :
    x ∈ shortVectorSpan Λ R := Submodule.subset_span ⟨hx, hR⟩

theorem exists_shortVectorSpan_basis :
    ∃ d : ℕ, ∃ b : Basis (Fin d) ℝ (shortVectorSpan Λ R),
      d = finrank ℝ (shortVectorSpan Λ R) ∧
      ∀ i, b i ∈ shortVectorLattice Λ R ∧ ‖b i‖ ≤ R := by
  obtain ⟨d, b, hd, hb⟩ := exists_basis_of_span_subset {x : E | x ∈ Λ ∧ ‖x‖ ≤ R}
  exact ⟨d, b, hd, hb⟩

instance shortVectorLattice_discrete [DiscreteTopology Λ] :
    DiscreteTopology (shortVectorLattice Λ R) :=
  ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective

instance shortVectorLattice_full [DiscreteTopology Λ] : IsZLattice ℝ (shortVectorLattice Λ R) := by
  obtain ⟨d, b, _, hb⟩ := exists_shortVectorSpan_basis Λ R
  constructor
  apply top_unique
  calc
    ⊤ = Submodule.span ℝ (Set.range b) := b.span_eq.symm
    _ ≤ Submodule.span ℝ (shortVectorLattice Λ R : Set (shortVectorSpan Λ R)) := by
      apply Submodule.span_mono
      rintro x ⟨i, rfl⟩
      exact (hb i).1

theorem shortVectorLattice_covering (x : shortVectorSpan Λ R) :
    ∃ z : shortVectorLattice Λ R,
      ‖x - z.val‖ ≤ (finrank ℝ (shortVectorSpan Λ R) : ℝ) * R / 2 := by
  obtain ⟨d, b, hd, hb⟩ := exists_shortVectorSpan_basis Λ R
  obtain ⟨z, hz, hnear⟩ := exists_zspan_near_of_basis_bound b R (fun i => (hb i).2) x
  have hsub : Submodule.span ℤ (Set.range b) ≤ shortVectorLattice Λ R := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact (hb i).1
  refine ⟨⟨z, hsub hz⟩, ?_⟩
  simpa only [Fintype.card_fin, hd] using hnear

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module
open scoped Pointwise

theorem lattice_points_mul_covolume_le_closedBall
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (B R : ℝ) (hcover : ∀ x : E, ∃ z : Λ, ‖x - z.val‖ ≤ B)
    (P : Finset Λ) (hP : ∀ p ∈ P, ‖(p : E)‖ ≤ R) :
    (P.card : ℝ) * ZLattice.covolume Λ μ ≤ μ.real (Metric.closedBall 0 (R + B)) := by
  have : MeasurableVAdd Λ E := (inferInstance : MeasurableVAdd Λ.toAddSubgroup E)
  have : VAddInvariantMeasure Λ E μ := (inferInstance : VAddInvariantMeasure Λ.toAddSubgroup E μ)
  let F := latticeVoronoi Λ
  have hfd := latticeVoronoi_isAddFundamentalDomain Λ μ
  have hF : F ⊆ Metric.closedBall 0 B := latticeVoronoi_subset_closedBall Λ B hcover
  have hfinite : μ F ≠ ⊤ := measure_ne_top_of_subset hF measure_closedBall_lt_top.ne
  have hbound : (⋃ p ∈ P, p +ᵥ F) ⊆ Metric.closedBall 0 (R + B) := by
    intro x hx
    obtain ⟨p, hpUnion⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hpmem, hxTranslate⟩ := Set.mem_iUnion.mp hpUnion
    obtain ⟨y, hy, rfl⟩ := hxTranslate
    apply mem_closedBall_zero_iff.mpr
    change ‖(p : E) + y‖ ≤ R + B
    exact (norm_add_le _ _).trans
      (add_le_add (hP p hpmem) (mem_closedBall_zero_iff.mp (hF hy)))
  have hvol : μ.real (⋃ p ∈ P, p +ᵥ F) = (P.card : ℝ) * μ.real F := by
    rw [measureReal_biUnion_finset₀
      (fun p _ q _ hpq => hfd.aedisjoint hpq)
      (fun p _ => hfd.nullMeasurableSet.vadd p)
      (fun p _ => by rw [measure_vadd]; exact hfinite)]
    simp only [F, measureReal_def, measure_vadd, Finset.sum_const, nsmul_eq_mul]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ μ hfd, ← hvol]
  exact measureReal_mono hbound measure_closedBall_lt_top.ne

theorem shortVectorLattice_covolume_packing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (R : ℝ)
    (P : Finset (shortVectorLattice Λ R))
    (hP : ∀ p ∈ P, ‖(p : shortVectorSpan Λ R)‖ ≤ R) :
    (P.card : ℝ) * ZLattice.covolume (shortVectorLattice Λ R) ≤
      volume.real (Metric.closedBall (0 : shortVectorSpan Λ R)
        (R + (finrank ℝ (shortVectorSpan Λ R) : ℝ) * R / 2)) := by
  exact lattice_points_mul_covolume_le_closedBall (shortVectorLattice Λ R) volume
    ((finrank ℝ (shortVectorSpan Λ R) : ℝ) * R / 2) R
    (shortVectorLattice_covering Λ R) P hP

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicShortShiftSet
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_exponential_constant_fiber {α β : Type*}
    (S : Finset α) (hS : S.Nonempty) (f : α → β) (A : Set β) (hA : A.Finite)
    (hf : ∀ x ∈ S, f x ∈ A) {C : ℝ} (hcount : (A.ncard : ℝ) ≤ Real.exp C) :
    ∃ y ∈ A, ∃ T : Finset α, T ⊆ S ∧ T.Nonempty ∧ (∀ x ∈ T, f x = y) ∧
      Real.exp (-C) * S.card ≤ (T.card : ℝ) := by
  classical
  have hf' : ∀ x ∈ S, f x ∈ hA.toFinset := fun x hx => hA.mem_toFinset.mpr (hf x hx)
  have hAne : hA.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨f x, hf' x hx⟩
  have hn : hA.toFinset.card • (Real.exp (-C) * S.card) ≤ (S.card : ℝ) := by
    rw [nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A hA]
    calc
      (A.ncard : ℝ) * (Real.exp (-C) * S.card) ≤
          Real.exp C * (Real.exp (-C) * S.card) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = (S.card : ℝ) := by rw [← mul_assoc, ← Real.exp_add]; simp
  obtain ⟨y, hy, hlarge⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := S) (t := hA.toFinset) (f := f) hf' hAne hn
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have htpos : 0 < (S.filter (fun x => f x = y)).card := by
    exact_mod_cast (mul_pos (Real.exp_pos (-C)) hpos).trans_le hlarge
  exact ⟨y, hA.mem_toFinset.mp hy, S.filter (fun x => f x = y), Finset.filter_subset _ _,
    Finset.card_pos.mp htpos, fun x hx => (Finset.mem_filter.mp hx).2, hlarge⟩

end Erdos3

end

section

namespace Erdos3

def CyclicShortShiftSet {N : ℕ} (H : Finset (ZMod N)) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, 2 * |(x.val : ℤ) - y.val| < (N : ℤ)

theorem exists_cyclicShortShiftSet {N : ℕ} [NeZero N]
    (H : Finset (ZMod N)) (hH : H.Nonempty) :
    ∃ S : Finset (ZMod N), S ⊆ H ∧ S.Nonempty ∧
      (H.card : ℝ) / 2 ≤ (S.card : ℝ) ∧ CyclicShortShiftSet S := by
  classical
  let label (x : ZMod N) : Bool := decide (2 * x.val < N)
  have hcount : (Finset.univ : Finset Bool).card • ((H.card : ℝ) / 2) ≤ (H.card : ℝ) := by
    norm_num
    linarith
  obtain ⟨b, _, hb⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := H) (t := (Finset.univ : Finset Bool)) (f := label)
    (fun _ _ => Finset.mem_univ _) Finset.univ_nonempty hcount
  let S := H.filter (fun x => label x = b)
  have hpos : (0 : ℝ) < H.card := by exact_mod_cast hH.card_pos
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (half_pos hpos).trans_le hb
  refine ⟨S, Finset.filter_subset _ _, hS, hb, ?_⟩
  intro x hx y hy
  have hx' := (Finset.mem_filter.mp hx).2
  have hy' := (Finset.mem_filter.mp hy).2
  have hxN := x.val_lt
  have hyN := y.val_lt
  cases b <;> simp only [label, decide_eq_false_iff_not, decide_eq_true_eq] at hx' hy'
  · by_cases hxy : (y.val : ℤ) ≤ x.val
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  · by_cases hxy : (y.val : ℤ) ≤ x.val
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega

theorem CyclicShortShiftSet.integer_relation {N : ℕ} [NeZero N]
    {H : Finset (ZMod N)} (hH : CyclicShortShiftSet H)
    {x₁ x₂ x₃ x₄ : ZMod N} (h₁ : x₁ ∈ H) (h₂ : x₂ ∈ H)
    (h₃ : x₃ ∈ H) (h₄ : x₄ ∈ H) (hrel : x₁ - x₂ = x₃ - x₄) :
    (x₁.val : ℤ) - x₂.val = (x₃.val : ℤ) - x₄.val := by
  let d₁ : ℤ := (x₁.val : ℤ) - x₂.val
  let d₂ : ℤ := (x₃.val : ℤ) - x₄.val
  have hd₁ : 2 * |d₁| < (N : ℤ) := hH x₁ h₁ x₂ h₂
  have hd₂ : 2 * |d₂| < (N : ℤ) := hH x₃ h₃ x₄ h₄
  have hcast : (d₁ : ZMod N) = (d₂ : ZMod N) := by
    simpa only [d₁, d₂, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using hrel
  have hdvd : (N : ℤ) ∣ d₂ - d₁ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub d₁ d₂ N).mp hcast
  have habs : |d₂ - d₁| < (N : ℤ) :=
    (abs_sub d₂ d₁).trans_lt (by omega)
  have hsmall : (d₂ - d₁).natAbs < (N : ℤ).natAbs := by
    apply Int.ofNat_lt.mp
    simpa only [Int.natCast_natAbs, abs_of_nonneg (Int.natCast_nonneg N)] using habs
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hsmall
  change d₁ = d₂
  omega

theorem CyclicShortShiftSet.quadruple_relation {N : ℕ} [NeZero N]
    {H : Finset (ZMod N)} (hH : CyclicShortShiftSet H) (a h k : ZMod N)
    (h₁ : h ∈ H) (h₂ : h - a ∈ H) (h₃ : k ∈ H) (h₄ : k - a ∈ H) :
    -(h.val : ℤ) + (h - a).val + k.val - (k - a).val = 0 := by
  have heq := hH.integer_relation h₁ h₂ h₃ h₄ (by abel : h - (h - a) = k - (k - a))
  omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProductEuclideanCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

theorem euclidean_norm_le_sum_abs {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ ∑ i, |x i| := by
  have hsq := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun i => ‖x i‖) (fun i _ => norm_nonneg (x i))
  have he := PiLp.norm_sq_eq_of_L2 (fun _ : ι => ℝ) x
  have hn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => norm_nonneg (x i))
  have h : ‖x‖ ≤ ∑ i, ‖x i‖ := by nlinarith [norm_nonneg x]
  simpa only [Real.norm_eq_abs] using h

variable {σ κ : Type*} [Fintype σ] [Fintype κ]

noncomputable def productEuclideanEquiv :
    ((σ → ℝ) × (κ → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (σ ⊕ κ) :=
  (LinearEquiv.sumArrowLequivProdArrow σ κ ℝ ℝ).symm.trans
    (EuclideanSpace.equiv (σ ⊕ κ) ℝ).symm.toLinearEquiv

omit [Fintype σ] [Fintype κ] in
@[simp] theorem productEuclideanEquiv_apply_inl (x : (σ → ℝ) × (κ → ℝ)) (i : σ) :
    productEuclideanEquiv x (Sum.inl i) = x.1 i := rfl

omit [Fintype σ] [Fintype κ] in
@[simp] theorem productEuclideanEquiv_apply_inr (x : (σ → ℝ) × (κ → ℝ)) (j : κ) :
    productEuclideanEquiv x (Sum.inr j) = x.2 j := rfl

theorem productEuclideanEquiv_norm_le (x : (σ → ℝ) × (κ → ℝ)) :
    ‖productEuclideanEquiv x‖ ≤ ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * ‖x‖ := by
  calc
    _ ≤ ∑ i : σ ⊕ κ, |productEuclideanEquiv x i| := euclidean_norm_le_sum_abs _
    _ ≤ ∑ _i : σ ⊕ κ, ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      cases i with
      | inl i =>
        simpa only [productEuclideanEquiv_apply_inl, ← Real.norm_eq_abs] using
          (norm_le_pi_norm x.1 i).trans (norm_fst_le x)
      | inr j =>
        simpa only [productEuclideanEquiv_apply_inr, ← Real.norm_eq_abs] using
          (norm_le_pi_norm x.2 j).trans (norm_snd_le x)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, nsmul_eq_mul]

theorem norm_le_productEuclideanEquiv (x : (σ → ℝ) × (κ → ℝ)) :
    ‖x‖ ≤ ‖productEuclideanEquiv x‖ := by
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    exact PiLp.norm_apply_le (productEuclideanEquiv x) (Sum.inl i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    exact PiLp.norm_apply_le (productEuclideanEquiv x) (Sum.inr j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxDetectionExponents
noncomputable section
namespace OAI

section

namespace Erdos3

def boxModeBudget (a : ℕ) (p : ℝ) : ℝ := p + (p + 1 + a) ^ a + 2

def boxInductionInputBudget (a b : ℕ) (p : ℝ) : ℝ :=
  (p + 1 + b) ^ b + 2 * boxModeBudget a p + 2 * p + 3

def boxRetainedBudget (a : ℕ) (p : ℝ) : ℝ := 2 * boxModeBudget a p + 2 * p + 6

def boxDetectionStepBudget (s a b c : ℕ) (p : ℝ) : ℝ :=
  ((s + 2) ^ (s + 2) : ℕ) * p + (s + 1 : ℕ) * (boxRetainedBudget a p + p) +
    (2 ^ (s + 1) : ℕ) * (boxInductionInputBudget a b p + c) ^ c + boxRetainedBudget a p

theorem boxModeBudget_nonneg (a : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ boxModeBudget a p := by
  unfold boxModeBudget
  positivity

theorem le_boxModeBudget (a : ℕ) {p : ℝ} (hp : 0 ≤ p) : p + 1 ≤ boxModeBudget a p := by
  have h : 0 ≤ (p + 1 + a) ^ a := by positivity
  unfold boxModeBudget
  linarith

theorem boxInductionInputBudget_bounds (a b : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (p + 1 + b) ^ b ≤ boxInductionInputBudget a b p ∧
    2 * boxModeBudget a p + 1 ≤ boxInductionInputBudget a b p ∧
    p ≤ boxInductionInputBudget a b p := by
  have hmode := boxModeBudget_nonneg a hp
  have hpow : 0 ≤ (p + 1 + b) ^ b := by positivity
  unfold boxInductionInputBudget
  constructor
  · linarith
  constructor <;> linarith

theorem boxDetectionStepBudget_nonneg (s a b c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ boxDetectionStepBudget s a b c p := by
  unfold boxDetectionStepBudget boxRetainedBudget boxInductionInputBudget boxModeBudget
  positivity

theorem exists_boxDetectionStepBudget_bound (s a b c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → boxDetectionStepBudget s a b c p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 1 + Polynomial.C a) ^ a + 2
  let K := (X + 1 + Polynomial.C b) ^ b + 2 * R + 2 * X + 3
  let V := 2 * R + 2 * X + 6
  let P := Polynomial.C ((s + 2) ^ (s + 2)) * X + Polynomial.C (s + 1) * (V + X) +
    Polynomial.C (2 ^ (s + 1)) * (K + Polynomial.C c) ^ c + V
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, V, K, R, X, Polynomial.eval₂_pow, boxDetectionStepBudget,
    boxRetainedBudget, boxInductionInputBudget, boxModeBudget] using hbound p hp

end Erdos3

end

section

namespace Erdos3

theorem exp_sub_one_le_half_exp (x : ℝ) : Real.exp (x - 1) ≤ Real.exp x / 2 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  calc
    _ ≤ Real.exp (x - 1) * Real.exp 1 := mul_le_mul_of_nonneg_left htwo (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem two_pow_le_exp_of_le (d : ℕ) {p : ℝ} (hd : (d : ℝ) ≤ p) :
    (2 : ℝ) ^ d ≤ Real.exp p := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ (Real.exp 1) ^ d := pow_le_pow_left₀ (by norm_num) htwo d
    _ = Real.exp d := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ _ := Real.exp_le_exp.mpr hd

theorem exp_neg_nat_mul_le_inverse_pow (N d : ℕ) (hN : 0 < N) {p : ℝ} (hd : (d : ℝ) ≤ p) :
    Real.exp (-(N : ℝ) * p) ≤ ((1 : ℝ) / N) ^ d := by
  have hbase : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hpow : (N : ℝ) ^ d ≤ Real.exp ((N : ℝ) * p) := by
    calc
      _ ≤ (Real.exp N) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg N) hbase d
      _ = Real.exp ((d : ℝ) * N) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi := one_div_le_one_div_of_le (pow_pos hn d) hpow
  simpa only [div_pow, one_pow, neg_mul, Real.exp_neg, one_div, inv_pow] using hi

theorem retained_exponential_weight (d : ℕ) {p r : ℝ} (hd : (d : ℝ) ≤ p) :
    let L := 2 * r + 2 * p + 6
    Real.exp (-L) ≤ Real.exp (-r) ^ 2 / (2 * Real.exp (p + 1) ^ 2) -
      (2 : ℝ) ^ d * Real.exp (-(L + p)) := by
  let L := 2 * r + 2 * p + 6
  have hloss : (2 : ℝ) ^ d * Real.exp (-(L + p)) ≤ Real.exp (-L) := by
    calc
      _ ≤ Real.exp p * Real.exp (-(L + p)) :=
        mul_le_mul_of_nonneg_right (two_pow_le_exp_of_le d hd) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have he : Real.exp (-r) ^ 2 / (2 * Real.exp (p + 1) ^ 2) =
      Real.exp 4 / 2 * Real.exp (-L) := by
    calc
      _ = (Real.exp (-r) ^ 2 / Real.exp (p + 1) ^ 2) / 2 := by ring
      _ = Real.exp (2 * (-r) - 2 * (p + 1)) / 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
        norm_num
      _ = (Real.exp 4 * Real.exp (-L)) / 2 := by
        rw [← Real.exp_add]
        congr 2
        dsimp [L]
        ring
      _ = _ := by ring
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  change Real.exp (-L) ≤ _
  rw [he]
  nlinarith [Real.exp_pos (-L)]

theorem exp_neg_le_of_pow {x P : ℝ} {n : ℕ} (hx : 0 ≤ x) (hP : 0 ≤ P) (hn : n ≠ 0)
    (h : Real.exp (-P) ≤ x ^ n) : Real.exp (-P) ≤ x := by
  have ht : Real.exp (-P) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp : ∀ k : ℕ, Real.exp (-P) ^ (k + 1) ≤ Real.exp (-P) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      exact (mul_le_mul ih ht (Real.exp_nonneg _) (Real.exp_nonneg _)).trans_eq (mul_one _)
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ k => exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) hx ((hp k).trans h)

theorem box_detection_exponential_product (s a b c d : ℕ) {p : ℝ} (hd : (d : ℝ) ≤ p) :
    Real.exp (-boxDetectionStepBudget s a b c p) ≤
      ((1 : ℝ) / ((s : ℝ) + 2) ^ (s + 2)) ^ d *
        Real.exp (-(boxRetainedBudget a p + p)) ^ (s + 1) *
        Real.exp (-((boxInductionInputBudget a b p + c) ^ c)) ^ (2 ^ (s + 1)) *
        Real.exp (-boxRetainedBudget a p) := by
  have hc : Real.exp (-(((s + 2) ^ (s + 2) : ℕ) : ℝ) * p) ≤
      ((1 : ℝ) / ((s : ℝ) + 2) ^ (s + 2)) ^ d := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
      exp_neg_nat_mul_le_inverse_pow ((s + 2) ^ (s + 2)) d (by positivity) hd
  calc
    _ = Real.exp (-(((s + 2) ^ (s + 2) : ℕ) : ℝ) * p) *
        Real.exp (-(boxRetainedBudget a p + p)) ^ (s + 1) *
        Real.exp (-((boxInductionInputBudget a b p + c) ^ c)) ^ (2 ^ (s + 1)) *
        Real.exp (-boxRetainedBudget a p) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold boxDetectionStepBudget
      ring
    _ ≤ _ := by gcongr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ShortVectorProjection
noncomputable section
namespace OAI

section

namespace Erdos3

theorem shortVectorSpan_map_eq_top_of_spanning_integer_images
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : Submodule ℤ E) (π : E →ₗ[ℝ] (ι → ℝ)) (H : Finset (ι → ℤ)) (R : ℝ)
    (hspan : Submodule.span ℝ {x : ι → ℝ | ∃ h ∈ H, x = fun i => (h i : ℝ)} = ⊤)
    (hlift : ∀ h ∈ H, ∃ v ∈ Λ, ‖v‖ ≤ R ∧ π v = fun i => (h i : ℝ)) :
    (shortVectorSpan Λ R).map π = ⊤ := by
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro x ⟨h, hh, rfl⟩
  obtain ⟨v, hv, hnorm, hπ⟩ := hlift h hh
  exact ⟨v, mem_shortVectorSpan Λ R hv hnorm, hπ⟩

theorem shortVectorSpan_map_eq_top_of_dense_integer_images
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι]
    (Λ : Submodule ℤ E) (π : E →ₗ[ℝ] (ι → ℝ))
    (H : Finset (ι → ℤ)) (T : ι → ℝ) (R δ : ℝ)
    (hT : ∀ i, 1 ≤ T i) (hR : 1 ≤ R)
    (hbound : ∀ h ∈ H, ∀ i, |(h i : ℝ)| ≤ R * T i)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hlarge : ∀ i, (3 * R) ^ (Fintype.card ι - 1) < δ * T i)
    (hlift : ∀ h ∈ H, ∃ v ∈ Λ, ‖v‖ ≤ R ∧ π v = fun i => (h i : ℝ)) :
    (shortVectorSpan Λ R).map π = ⊤ := by
  have hspan := integer_points_span_eq_top_of_density H T R δ hT hR hbound hdense hlarge
  exact shortVectorSpan_map_eq_top_of_spanning_integer_images Λ π H R hspan hlift

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BalancedDualBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_complex_unit_phase (z : ℂ) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ a * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · subst z
    exact ⟨1, by simp, by simp⟩
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨star z / (‖z‖ : ℂ), ?_, ?_⟩
  · simp [hn]
  · calc
      _ = (star z * z) / (‖z‖ : ℂ) := by ring
      _ = ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by
        rw [mul_comm (star z) z]
        change z * (starRingEnd ℂ) z / (‖z‖ : ℂ) = _
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = _ := by
        rw [Complex.ofReal_pow]
        field_simp

theorem norm_lt_of_re_lt_on_balanced {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : E →ₗ[ℂ] ℂ) {S : Set E} (hS : Balanced ℂ S) {c : ℝ}
    (hf : ∀ x ∈ S, (f x).re < c) : ∀ x ∈ S, ‖f x‖ < c := by
  intro x hx
  obtain ⟨a, ha, hphase⟩ := exists_complex_unit_phase (f x)
  have h := hf (a • x) (hS.smul_mem ha.le hx)
  simpa only [map_smul, smul_eq_mul, hphase, Complex.ofReal_re] using h

theorem seminorm_dual_bound_of_ball {E : Type*} [AddCommGroup E] [Module ℂ E]
    (X : Seminorm ℂ E) (f : E →ₗ[ℂ] ℂ) {tau : ℝ} (htau : 0 < tau)
    (hball : ∀ v, X v ≤ tau → ‖f v‖ < 1) : ∀ v, tau * ‖f v‖ ≤ X v := by
  intro v
  by_contra h
  have hv : X v < tau * ‖f v‖ := lt_of_not_ge h
  have hnorm : 0 < ‖f v‖ := by nlinarith [apply_nonneg X v, norm_nonneg (f v)]
  let a : ℂ := (‖f v‖⁻¹ : ℝ)
  have ha : ‖a‖ = ‖f v‖⁻¹ := by
    simp [a]
  have hX : X (a • v) ≤ tau := by
    rw [map_smul_eq_mul, ha, inv_mul_eq_div]
    exact ((div_lt_iff₀ hnorm).mpr (by simpa only [mul_comm] using hv)).le
  have hbad := hball (a • v) hX
  have hbad' : (1 : ℝ) < 1 := by
    simpa only [map_smul, norm_smul, ha, inv_mul_cancel₀ hnorm.ne'] using hbad
  exact (lt_irrefl 1) hbad'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SeparatedInterpolationBound
noncomputable section
namespace OAI

section

namespace Erdos3

open Polynomial
open scoped BigOperators

theorem coeff_X_sub_C_mul_abs_le (p : ℝ[X]) {M y : ℝ} (hM : 0 ≤ M)
    (hp : ∀ n, |p.coeff n| ≤ M) (hy : |y| ≤ 1) (n : ℕ) :
    |((X - C y) * p).coeff n| ≤ 2 * M := by
  cases n with
  | zero =>
    simp only [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, neg_mul, abs_neg,
      abs_mul]
    calc
      |y| * |p.coeff 0| ≤ 1 * M := mul_le_mul hy (hp 0) (abs_nonneg _) zero_le_one
      _ ≤ 2 * M := by linarith
  | succ n =>
    rw [coeff_X_sub_C_mul]
    calc
      |p.coeff n - y * p.coeff (n + 1)| ≤ |p.coeff n| + |y * p.coeff (n + 1)| := abs_sub _ _
      _ = |p.coeff n| + |y| * |p.coeff (n + 1)| := by rw [abs_mul]
      _ ≤ M + 1 * M := add_le_add (hp n) (mul_le_mul hy (hp (n + 1)) (abs_nonneg _) zero_le_one)
      _ = 2 * M := by ring

theorem coeff_prod_X_sub_C_abs_le {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i ∈ s, |v i| ≤ 1) (n : ℕ) :
    |(∏ i ∈ s, (X - C (v i))).coeff n| ≤ (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hp (k : ℕ) : |(∏ j ∈ s, (X - C (v j))).coeff k| ≤ (2 : ℝ) ^ s.card := by
      exact ih (fun j hj => hv j (Finset.mem_insert_of_mem hj)) k
    simpa only [mul_comm] using coeff_X_sub_C_mul_abs_le (∏ j ∈ s, (X - C (v j)))
      (by positivity : 0 ≤ (2 : ℝ) ^ s.card) hp (hv i (Finset.mem_insert_self i s)) n

theorem lagrange_basis_coeff_abs_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (v : ι → ℝ) (i : ι) {r : ℝ} (hr : 0 < r)
    (hv : ∀ j ∈ s, |v j| ≤ 1)
    (hsep : ∀ j ∈ s.erase i, r ≤ |v i - v j|) (n : ℕ) :
    |(Lagrange.basis s v i).coeff n| ≤ (2 / r) ^ (s.erase i).card := by
  have heq : Lagrange.basis s v i =
      C (∏ j ∈ s.erase i, (v i - v j)⁻¹) * ∏ j ∈ s.erase i, (X - C (v j)) := by
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, map_prod]
  have hprod : (∏ j ∈ s.erase i, |(v i - v j)⁻¹|) ≤ (r⁻¹) ^ (s.erase i).card := by
    apply (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j hj => ?_)).trans_eq
      (Finset.prod_const _)
    rw [abs_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hr (hsep j hj)
  rw [heq, coeff_C_mul, abs_mul, Finset.abs_prod]
  calc
    _ ≤ (r⁻¹) ^ (s.erase i).card * (2 : ℝ) ^ (s.erase i).card :=
      mul_le_mul hprod (coeff_prod_X_sub_C_abs_le (s.erase i) v
        (fun j hj => hv j (Finset.mem_of_mem_erase hj)) n) (abs_nonneg _) (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open Polynomial
open scoped BigOperators

theorem polynomial_coeff_le_of_separated_samples (p : ℝ[X]) (t : Finset ℝ)
    {r u : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hdeg : p.degree < t.card)
    (ht : ∀ x ∈ t, |x| ≤ 1) (hval : ∀ x ∈ t, |p.eval x| ≤ u)
    (hsep : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → r ≤ |x - y|) (n : ℕ) :
    |p.coeff n| ≤ (t.card : ℝ) * u * (2 / r) ^ (t.card - 1) := by
  classical
  have heq : p = Lagrange.interpolate t id (fun x => p.eval x) :=
    Lagrange.eq_interpolate (fun _ _ _ _ h => h) hdeg
  have hterm (x : ℝ) (hx : x ∈ t) :
      |(C (p.eval x) * Lagrange.basis t id x).coeff n| ≤ u * (2 / r) ^ (t.card - 1) := by
    rw [coeff_C_mul, abs_mul]
    apply mul_le_mul (hval x hx) _ (abs_nonneg _) hu
    have h := lagrange_basis_coeff_abs_le t id x hr ht
      (fun y hy => hsep x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm) n
    simpa only [Finset.card_erase_of_mem hx] using h
  calc
    |p.coeff n| = |(∑ x ∈ t, C (p.eval x) * Lagrange.basis t id x).coeff n| :=
      congrArg (fun q : ℝ[X] => |q.coeff n|) heq
    _ = |∑ x ∈ t, (C (p.eval x) * Lagrange.basis t id x).coeff n| := by rw [finsetSum_coeff]
    _ ≤ ∑ x ∈ t, |(C (p.eval x) * Lagrange.basis t id x).coeff n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ t, u * (2 / r) ^ (t.card - 1) := Finset.sum_le_sum hterm
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SeparatedRealSamples
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem real_interval_cover_measure_le (t : Finset ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (⋃ y ∈ t, Set.Ioo (y - r) (y + r)) ≤ 2 * (t.card : ℝ) * r := by
  apply (measureReal_biUnion_finset_le t (fun y => Set.Ioo (y - r) (y + r))).trans
  have hlen (y : ℝ) : volume.real (Set.Ioo (y - r) (y + r)) = 2 * r := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  simp only [hlen, Finset.sum_const, nsmul_eq_mul]
  ring_nf
  exact le_rfl

theorem exists_separated_real_samples (s : Set ℝ) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hlarge : 2 * (n : ℝ) * r < volume.real s) :
    ∃ t : Finset ℝ, t.card = n ∧ (↑t : Set ℝ) ⊆ s ∧
      ∀ x ∈ t, ∀ y ∈ t, x ≠ y → r ≤ |x - y| := by
  classical
  induction n with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ n ih =>
    have hsmall : 2 * (n : ℝ) * r < volume.real s := by
      push_cast at hlarge
      nlinarith
    obtain ⟨t, hcard, hts, hsep⟩ := ih hsmall
    let cover := ⋃ y ∈ t, Set.Ioo (y - r) (y + r)
    have hfinite : volume cover ≠ ⊤ := by
      apply measure_biUnion_ne_top t.finite_toSet
      intro y _
      simp only [Real.volume_Ioo, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true]
    have hnot : ¬s ⊆ cover := by
      intro hsub
      have h := (measureReal_mono hsub hfinite).trans (real_interval_cover_measure_le t hr.le)
      rw [hcard] at h
      linarith
    obtain ⟨x, hxs, hxc⟩ := Set.not_subset.mp hnot
    have hfar (y : ℝ) (hy : y ∈ t) : r ≤ |x - y| := by
      by_contra! h
      have hxy := abs_lt.mp h
      apply hxc
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, ⟨by linarith, by linarith⟩⟩⟩
    have hxt : x ∉ t := by
      intro hx
      have h := hfar x hx
      simp only [sub_self, abs_zero] at h
      linarith
    refine ⟨insert x t, by rw [Finset.card_insert_of_notMem hxt, hcard], ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxs
      · exact hts hy
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hax | hat
      · subst a
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact False.elim (hab rfl)
        · exact hfar b hbt
      · rcases Finset.mem_insert.mp hb with hbx | hbt
        · subst b
          simpa only [abs_sub_comm] using hfar a hat
        · exact hsep a hat b hbt hab

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BooleanCubeModeWitness
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def booleanCoefficient {α R : Type*} [DecidableEq α] [CommRing R]
    (f : Finset α → R) (s : Finset α) : R :=
  ∑ t ∈ s.powerset, (-1 : R) ^ (s \ t).card * f t

theorem sum_powerset_neg_one_pow_card_ring {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) : (∑ t ∈ s.powerset, (-1 : R) ^ t.card) = if s = ∅ then 1 else 0 := by
  have h := congrArg (Int.castRingHom R) (Finset.sum_powerset_neg_one_pow_card (x := s))
  simpa only [map_sum, map_pow, map_neg, map_one, map_zero, apply_ite] using h

theorem boolean_interval_alternating_sum {α R : Type*} [DecidableEq α] [CommRing R]
    (s r : Finset α) (hrs : r ⊆ s) :
    (∑ t ∈ s.powerset with r ⊆ t, (-1 : R) ^ (s \ t).card) = if s = r then 1 else 0 := by
  classical
  have hsum : (∑ t ∈ s.powerset with r ⊆ t, (-1 : R) ^ (s \ t).card) =
      ∑ u ∈ (s \ r).powerset, (-1 : R) ^ u.card := by
    refine Finset.sum_bij (fun t _ => s \ t) ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨hts, hrt⟩
      rw [Finset.mem_powerset]
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨has, hat⟩
      exact Finset.mem_sdiff.mpr ⟨has, fun har => hat (hrt har)⟩
    · intro t ht u hu heq
      have ht' := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
      have hu' := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
      have h := congrArg (fun v => s \ v) heq
      simpa only [Finset.sdiff_sdiff_eq_self ht', Finset.sdiff_sdiff_eq_self hu'] using h
    · intro u hu
      have hu' := Finset.mem_powerset.mp hu
      refine ⟨s \ u, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr Finset.sdiff_subset, ?_⟩
        intro a har
        apply Finset.mem_sdiff.mpr
        refine ⟨hrs har, ?_⟩
        intro hau
        exact (Finset.mem_sdiff.mp (hu' hau)).2 har
      · exact Finset.sdiff_sdiff_eq_self (hu'.trans Finset.sdiff_subset)
    · intro t _
      rfl
  rw [hsum, sum_powerset_neg_one_pow_card_ring]
  by_cases h : s = r
  · subst s
    simp
  · have hne : s \ r ≠ ∅ := by
      intro hempty
      exact h ((Finset.sdiff_eq_empty_iff_subset.mp hempty).antisymm hrs)
    simp only [hne, h, ite_false]

theorem booleanCoefficient_monomial {α R : Type*} [DecidableEq α] [CommRing R]
    (r s : Finset α) :
    booleanCoefficient (fun t => if r ⊆ t then (1 : R) else 0) s = if s = r then 1 else 0 := by
  classical
  unfold booleanCoefficient
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  by_cases hrs : r ⊆ s
  · exact boolean_interval_alternating_sum (R := R) s r hrs
  · have hfilter : {t ∈ s.powerset | r ⊆ t} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      rcases Finset.mem_filter.mp ht with ⟨hts, hrt⟩
      exact hrs (hrt.trans (Finset.mem_powerset.mp hts))
    have hne : s ≠ r := fun h => hrs (h.symm ▸ Finset.Subset.refl r)
    simp only [hfilter, Finset.sum_empty, hne, ite_false]

theorem booleanCoefficient_sum {α R B : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (b : Finset B) (f : B → Finset α → R) :
    booleanCoefficient (fun t => ∑ i ∈ b, f i t) s =
      ∑ i ∈ b, booleanCoefficient (f i) s := by
  simp only [booleanCoefficient, Finset.mul_sum]
  exact Finset.sum_comm

theorem booleanCoefficient_const_mul {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (c : R) (f : Finset α → R) :
    booleanCoefficient (fun t => c * f t) s = c * booleanCoefficient f s := by
  simp only [booleanCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem booleanCoefficient_map {α R S : Type*} [DecidableEq α] [CommRing R] [CommRing S]
    (φ : R →+* S) (f : Finset α → R) (s : Finset α) :
    φ (booleanCoefficient f s) = booleanCoefficient (fun t => φ (f t)) s := by
  simp only [booleanCoefficient, map_sum, map_mul, map_pow, map_neg, map_one]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem booleanCoefficient_add {α R : Type*} [DecidableEq α] [CommRing R]
    (f g : Finset α → R) (s : Finset α) :
    booleanCoefficient (fun t => f t + g t) s = booleanCoefficient f s + booleanCoefficient g s := by
  simp only [booleanCoefficient, mul_add, Finset.sum_add_distrib]

theorem booleanCoefficient_const {α R : Type*} [DecidableEq α] [CommRing R]
    (c : R) (s : Finset α) : booleanCoefficient (fun _ => c) s = if s = ∅ then c else 0 := by
  have h1 := booleanCoefficient_monomial (R := R) ∅ s
  simp only [Finset.empty_subset, ite_true] at h1
  have hc := booleanCoefficient_const_mul s c (fun _ => (1 : R))
  simpa only [mul_one, h1, mul_ite, mul_zero] using hc

theorem booleanCoefficient_div {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (s : Finset α) (a : ℝ) :
    booleanCoefficient (fun t => f t / a) s = booleanCoefficient f s / a := by
  simp only [booleanCoefficient, ← mul_div_assoc, Finset.sum_div]

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators

abbrev Variable (α β : Type*) := Option (α ⊕ β)

inductive Form (α β : Type*) where
  | coordinate : Variable α β → Form α β
  | difference : α → Form α β

noncomputable def site {α β R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) : Variable α β → R
  | none => 1
  | some (.inl i) => if i ∈ s then 1 else 0
  | some (.inr _) => 0

noncomputable def formPolynomial {α β R : Type*} [CommRing R] :
    Form α β → MvPolynomial (Variable α β) R
  | .coordinate v => X v
  | .difference i => X (some (.inl i)) - X none

noncomputable def formProduct {α β R : Type*} [CommRing R]
    (l : List (Form α β)) : MvPolynomial (Variable α β) R :=
  (l.map formPolynomial).prod

theorem formProduct_nil {α β R : Type*} [CommRing R] :
    formProduct (R := R) ([] : List (Form α β)) = 1 := rfl

theorem formProduct_cons {α β R : Type*} [CommRing R]
    (f : Form α β) (l : List (Form α β)) :
    formProduct (R := R) (f :: l) = formPolynomial f * formProduct l := rfl

theorem formPolynomial_homogeneous {α β R : Type*} [CommRing R] (f : Form α β) :
    (formPolynomial (R := R) f).IsHomogeneous 1 := by
  cases f with
  | coordinate v => exact isHomogeneous_X R v
  | difference i => exact (isHomogeneous_X R _).sub (isHomogeneous_X R _)

theorem formProduct_homogeneous {α β R : Type*} [CommRing R] (l : List (Form α β)) :
    (formProduct (R := R) l).IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one (Variable α β) R
  | cons f l ih =>
    simpa only [formProduct_cons, List.length_cons, Nat.add_comm] using
      (formPolynomial_homogeneous f).mul ih

noncomputable def vanishingSpan {α β R : Type*} [DecidableEq α] [CommRing R]
    (h : ℕ) : Submodule R (MvPolynomial (Variable α β) R) :=
  Submodule.span R {P | ∃ l : List (Form α β), l.length = h ∧
    (∀ s : Finset α, eval (site s) (formProduct (R := R) l) = 0) ∧ P = formProduct l}

theorem formProduct_mem_vanishingSpan {α β R : Type*} [DecidableEq α] [CommRing R]
    (l : List (Form α β)) (hz : ∀ s : Finset α, eval (site s) (formProduct (R := R) l) = 0) :
    formProduct (R := R) l ∈ vanishingSpan l.length :=
  Submodule.subset_span ⟨l, rfl, hz, rfl⟩

theorem vanishingSpan_eval_zero {α β R : Type*} [DecidableEq α] [CommRing R]
    {h : ℕ} {P : MvPolynomial (Variable α β) R} (hP : P ∈ vanishingSpan h) (s : Finset α) :
    eval (site s) P = 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP => obtain ⟨l, _, hz, rfl⟩ := hP; exact hz s
  | zero => simp
  | add P Q _ _ hP hQ => simp only [map_add, hP, hQ, add_zero]
  | smul a P _ hP => simp only [smul_eq_C_mul, map_mul, eval_C, hP, mul_zero]

theorem vanishingSpan_mul_form {α β R : Type*} [DecidableEq α] [CommRing R]
    {h : ℕ} {P : MvPolynomial (Variable α β) R} (hP : P ∈ vanishingSpan h) (f : Form α β) :
    formPolynomial f * P ∈ vanishingSpan (h + 1) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l, hl, hz, rfl⟩ := hP
    have he : (f :: l).length = h + 1 := by simp [hl]
    rw [← formProduct_cons, ← he]
    apply formProduct_mem_vanishingSpan
    intro s
    rw [formProduct_cons, map_mul, hz, mul_zero]
  | zero => simpa only [mul_zero] using (vanishingSpan (h + 1)).zero_mem
  | add P Q _ _ hP hQ =>
    simpa only [mul_add] using (vanishingSpan (h + 1)).add_mem hP hQ
  | smul a P _ hP =>
    simpa only [mul_smul_comm] using (vanishingSpan (h + 1)).smul_mem a hP

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem booleanCoefficient_sub_bound {α : Type*} [DecidableEq α]
    (f g : Finset α → ℝ) (s : Finset α) {H : ℝ}
    (h : ∀ t ∈ s.powerset, |f t-g t| ≤ H) :
    |booleanCoefficient f s-booleanCoefficient g s| ≤ (2 : ℝ)^s.card*H := by
  unfold booleanCoefficient
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ s.powerset, |(-1 : ℝ)^(s\t).card*f t-(-1 : ℝ)^(s\t).card*g t| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t ∈ s.powerset, |f t-g t| := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← mul_sub, abs_mul, abs_pow]
      norm_num
    _ ≤ ∑ _t ∈ s.powerset, H := Finset.sum_le_sum h
    _ = _ := by simp

noncomputable def booleanSiteJets {D α : Type*} [DecidableEq α]
    {O : D → Type*} (sets : ∀ d, O d → Finset α) (x : Finset α → D → ℝ) : (Σ d, O d) → ℝ :=
  fun o => booleanCoefficient (fun s => x s o.1) (sets o.1 o.2)

theorem booleanSiteJets_lipschitz {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {O : D → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α) :
    LipschitzWith ((2 : ℝ≥0)^Fintype.card α) (booleanSiteJets sets) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro o
  change |booleanCoefficient (fun s => x s o.1) (sets o.1 o.2)-
    booleanCoefficient (fun s => y s o.1) (sets o.1 o.2)| ≤ _
  apply (booleanCoefficient_sub_bound _ _ _ (H := dist x y) ?_).trans
  · simp only [NNReal.coe_pow, NNReal.coe_ofNat]
    gcongr
    · norm_num
    · exact Finset.card_le_univ _
  · intro s _
    exact (show |x s o.1-y s o.1| ≤ dist (x s) (y s) from dist_le_pi_dist (x s) (y s) o.1).trans
      (dist_le_pi_dist x y s)

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators Classical

variable {α β R : Type*} [DecidableEq α] [CommRing R]

noncomputable def normalMonomial (h : ℕ) (s : Finset α) : MvPolynomial (Variable α β) R :=
  X none ^ (h - s.card) * ∏ i ∈ s, X (some (.inl i))

noncomputable def normalWord (h : ℕ) (s : Finset α) : List (Form α β) :=
  List.replicate (h - s.card) (.coordinate none) ++ s.toList.map (fun i => .coordinate (some (.inl i)))

omit [DecidableEq α] in
theorem normalWord_length (h : ℕ) (s : Finset α) (hs : s.card ≤ h) :
    (normalWord (β := β) h s).length = h := by
  simp only [normalWord, List.length_append, List.length_replicate, List.length_map,
    Finset.length_toList, Nat.sub_add_cancel hs]

omit [DecidableEq α] in
theorem normalWord_product (h : ℕ) (s : Finset α) :
    formProduct (R := R) (normalWord (β := β) h s) = normalMonomial h s := by
  simp only [normalWord, formProduct, List.map_append, List.prod_append,
    List.map_replicate, List.prod_replicate, List.map_map]
  rw [Finset.prod_map_toList]
  rfl

theorem normalMonomial_eval (h : ℕ) (s t : Finset α) :
    eval (site (β := β) t) (normalMonomial (R := R) h s) = if s ⊆ t then 1 else 0 := by
  simp only [normalMonomial, map_mul, map_pow, eval_X, site, one_pow, one_mul, map_prod]
  by_cases hst : s ⊆ t
  · rw [ite_eq_left hst]
    exact Finset.prod_eq_one (fun i hi => by simp [hst hi])
  · rw [ite_eq_right hst]
    obtain ⟨i, his, hit⟩ := Finset.not_subset.mp hst
    exact Finset.prod_eq_zero his (by simp [hit])

theorem normalMonomial_jet (h : ℕ) (s t : Finset α) :
    booleanCoefficient (fun u => eval (site (β := β) u) (normalMonomial (R := R) h s)) t =
      if t = s then 1 else 0 := by
  simp_rw [normalMonomial_eval]
  exact booleanCoefficient_monomial s t

omit [DecidableEq α] in
theorem normalMonomial_homogeneous (h : ℕ) (s : Finset α) (hs : s.card ≤ h) :
    (normalMonomial (β := β) (R := R) h s).IsHomogeneous h := by
  have hp := formProduct_homogeneous (R := R) (normalWord (β := β) h s)
  simpa only [normalWord_product, normalWord_length h s hs] using hp

noncomputable def normalSpan (h : ℕ) : Submodule R (MvPolynomial (Variable α β) R) :=
  Submodule.span R {P | ∃ s : Finset α, s.card ≤ h ∧ P = normalMonomial h s}

omit [DecidableEq α] in
theorem normalMonomial_mem (h : ℕ) (s : Finset α) (hs : s.card ≤ h) :
    normalMonomial (β := β) (R := R) h s ∈ normalSpan h :=
  Submodule.subset_span ⟨s, hs, rfl⟩

omit [DecidableEq α] in
theorem normalMonomial_mul_root (h : ℕ) (s : Finset α) (hs : s.card ≤ h) :
    X none * normalMonomial (β := β) (R := R) h s = normalMonomial (h + 1) s := by
  have he : h + 1 - s.card = (h - s.card) + 1 := by omega
  simp only [normalMonomial, he, pow_succ]
  ring

theorem normalMonomial_mul_new (h : ℕ) (s : Finset α) (i : α) (hi : i ∉ s) :
    X (some (.inl i)) * normalMonomial (β := β) (R := R) h s =
      normalMonomial (h + 1) (insert i s) := by
  simp only [normalMonomial, Finset.card_insert_of_notMem hi, Nat.add_sub_add_right,
    Finset.prod_insert hi]
  ring

theorem normalMonomial_mul_coordinate (h : ℕ) (s : Finset α) (hs : s.card ≤ h)
    (v : Variable α β) :
    X v * normalMonomial (R := R) h s ∈ vanishingSpan (h + 1) ⊔ normalSpan (h + 1) := by
  cases v with
  | none =>
    rw [normalMonomial_mul_root h s hs]
    exact Submodule.mem_sup_right (normalMonomial_mem _ _ (by omega))
  | some v =>
    cases v with
    | inl i =>
      by_cases hi : i ∈ s
      · have hz : (X (some (.inl i)) - X none) * normalMonomial (β := β) (R := R) h s ∈
            vanishingSpan (h + 1) := by
          have he : (Form.difference i :: normalWord (β := β) h s).length = h + 1 := by
            simp only [List.length_cons, normalWord_length h s hs]
          rw [← he, ← normalWord_product h s]
          change formProduct (R := R) (Form.difference i :: normalWord h s) ∈ _
          apply formProduct_mem_vanishingSpan
          intro t
          rw [formProduct_cons, normalWord_product, map_mul, normalMonomial_eval]
          by_cases hst : s ⊆ t
          · simp [formPolynomial, site, hst, hst hi]
          · simp [hst]
        have hn := normalMonomial_mem (β := β) (R := R) (h + 1) s (by omega)
        rw [← normalMonomial_mul_root h s hs] at hn
        have he : X (some (.inl i)) * normalMonomial (β := β) (R := R) h s =
            (X (some (.inl i)) - X none) * normalMonomial h s +
              X none * normalMonomial h s := by ring
        rw [he]
        exact Submodule.add_mem_sup hz hn
      · rw [normalMonomial_mul_new h s i hi]
        exact Submodule.mem_sup_right (normalMonomial_mem _ _ (by
          rw [Finset.card_insert_of_notMem hi]; omega))
    | inr j =>
      apply Submodule.mem_sup_left
      have he : (Form.coordinate (some (.inr j)) :: normalWord (β := β) h s).length = h + 1 := by
        simp only [List.length_cons, normalWord_length h s hs]
      rw [← he, ← normalWord_product h s]
      change formProduct (R := R) (Form.coordinate (some (.inr j)) :: normalWord h s) ∈ _
      apply formProduct_mem_vanishingSpan
      intro t
      simp only [formProduct_cons, map_mul, formPolynomial, eval_X, site, zero_mul]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

noncomputable def polynomialLinearRow {σ R : Type*} [CommRing R]
    (P : MvPolynomial σ R) (i : σ) : R := P.coeff (Finsupp.single i 1)

noncomputable def rowPolynomial {σ R : Type*} [Fintype σ] [CommRing R]
    (a : σ → R) : MvPolynomial σ R := ∑ i, C (a i) * X i

theorem homogeneous_eq_rowPolynomial {σ R : Type*} [Fintype σ] [CommRing R]
    (P : MvPolynomial σ R) (hP : P.IsHomogeneous 1) :
    P = rowPolynomial (polynomialLinearRow P) := by
  have hp : P ∈ Submodule.span R (Set.range (X : σ → MvPolynomial σ R)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hP
  clear hP
  induction hp using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨v, rfl⟩ := hp
    have hs (i : σ) : (Finsupp.single v 1 : σ →₀ ℕ) = Finsupp.single i 1 ↔ v = i :=
      (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)).eq_iff
    simp only [rowPolynomial, polynomialLinearRow, coeff_X, hs, apply_ite, map_one,
      map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  | zero => simp [rowPolynomial, polynomialLinearRow]
  | add P Q _ _ hP hQ =>
    simpa only [rowPolynomial, polynomialLinearRow, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, map_add, add_mul,
      Finset.sum_add_distrib] using congrArg₂ (fun a b => a + b) hP hQ
  | smul a P _ hP =>
    simpa only [rowPolynomial, polynomialLinearRow, coeff_smul, coeff_C_mul, smul_eq_mul, map_mul,
      smul_eq_C_mul, Finset.mul_sum, mul_assoc] using congrArg (fun Q => a • Q) hP

theorem rowPolynomial_eval {σ R : Type*} [Fintype σ] [CommRing R] (a x : σ → R) :
    eval x (rowPolynomial a) = ∑ i, a i * x i := by
  simp only [rowPolynomial, map_sum, map_mul, eval_C, eval_X]

theorem homogeneous_eval_eq_row {σ R : Type*} [Fintype σ] [CommRing R]
    (P : MvPolynomial σ R) (hP : P.IsHomogeneous 1) (x : σ → R) :
    eval x P = ∑ i, polynomialLinearRow P i * x i := by
  conv_lhs => rw [homogeneous_eq_rowPolynomial P hP]
  rw [rowPolynomial_eval]

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped Classical

variable {α β R : Type*} [DecidableEq α] [CommRing R]

theorem normalSpan_mul_coordinate {h : ℕ} {P : MvPolynomial (Variable α β) R}
    (hP : P ∈ normalSpan h) (v : Variable α β) :
    X v * P ∈ vanishingSpan (h + 1) ⊔ normalSpan (h + 1) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨s, hs, rfl⟩ := hP
    exact normalMonomial_mul_coordinate h s hs v
  | zero => simp only [mul_zero]; exact Submodule.zero_mem _
  | add P Q _ _ hP hQ =>
    rw [mul_add]
    exact Submodule.add_mem _ hP hQ
  | smul a P _ hP =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hP

theorem reductionSpace_mul_coordinate {h : ℕ} {P : MvPolynomial (Variable α β) R}
    (hP : P ∈ vanishingSpan h ⊔ normalSpan h) (v : Variable α β) :
    X v * P ∈ vanishingSpan (h + 1) ⊔ normalSpan (h + 1) := by
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.mp hP
  rw [mul_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (vanishingSpan_mul_form hA (.coordinate v)))
    (normalSpan_mul_coordinate hB v)

theorem reductionSpace_mul_linear {h : ℕ} {P L : MvPolynomial (Variable α β) R}
    (hP : P ∈ vanishingSpan h ⊔ normalSpan h) (hL : L.IsHomogeneous 1) :
    L * P ∈ vanishingSpan (h + 1) ⊔ normalSpan (h + 1) := by
  have hL' : L ∈ Submodule.span R (Set.range (X : Variable α β → MvPolynomial _ R)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hL
  clear hL
  induction hL' using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨v, rfl⟩ := hL
    exact reductionSpace_mul_coordinate hP v
  | zero => simp only [zero_mul]; exact Submodule.zero_mem _
  | add A B _ _ hA hB =>
    rw [add_mul]
    exact Submodule.add_mem _ hA hB
  | smul a L _ hL =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a hL

theorem homogeneous_mem_reductionSpace {h : ℕ} {P : MvPolynomial (Variable α β) R}
    (hP : P.IsHomogeneous h) : P ∈ vanishingSpan h ⊔ normalSpan h := by
  induction h generalizing P with
  | zero =>
    have hp : P ∈ (1 : Submodule R (MvPolynomial (Variable α β) R)) := by
      rw [← homogeneousSubmodule_zero]
      exact hP
    obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hp
    apply Submodule.mem_sup_right
    have hone := normalMonomial_mem (β := β) (R := R) 0 (∅ : Finset α) (by simp)
    have hc := (normalSpan (α := α) (β := β) (R := R) 0).smul_mem a hone
    simpa only [normalMonomial, Finset.card_empty, Nat.sub_self, pow_zero, Finset.prod_empty,
      mul_one, smul_eq_C_mul, algebraMap_eq] using hc
  | succ h ih =>
    have hp : P ∈ homogeneousSubmodule (Variable α β) R 1 *
        homogeneousSubmodule (Variable α β) R h := by
      rw [← homogeneousSubmodule_one_pow (σ := Variable α β) R h, ← pow_succ',
        homogeneousSubmodule_one_pow (σ := Variable α β) R (h + 1)]
      exact hP
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro L hL Q hQ
      exact reductionSpace_mul_linear (ih hQ) hL
    · intro A B hA hB
      exact Submodule.add_mem _ hA hB

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators Classical

variable {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

noncomputable def siteEvaluation :
    MvPolynomial (Variable α β) R →ₗ[R] (Finset α → R) where
  toFun P s := eval (site s) P
  map_add' P Q := by ext s; exact map_add _ _ _
  map_smul' a P := by ext s; exact smul_eval _ _ _

noncomputable def coefficientLinear (s : Finset α) : (Finset α → R) →ₗ[R] R where
  toFun f := booleanCoefficient f s
  map_add' f g := booleanCoefficient_add f g s
  map_smul' a f := booleanCoefficient_const_mul s a f

noncomputable def interpolation (h : ℕ) : (Finset α → R) →ₗ[R] MvPolynomial (Variable α β) R :=
  ∑ s : Finset α, if s.card ≤ h then (coefficientLinear s).smulRight (normalMonomial h s) else 0

theorem interpolation_apply (h : ℕ) (f : Finset α → R) :
    interpolation (β := β) h f =
      ∑ s : Finset α, if s.card ≤ h then booleanCoefficient f s • normalMonomial h s else 0 := by
  simp only [interpolation, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.card ≤ h
  · simp only [hs, ite_true, LinearMap.smulRight_apply]
    rfl
  · simp only [hs, ite_false, LinearMap.zero_apply]

theorem interpolation_normalMonomial (h : ℕ) (s : Finset α) (hs : s.card ≤ h) :
    interpolation (β := β) h (siteEvaluation (normalMonomial (β := β) (R := R) h s)) =
      normalMonomial h s := by
  rw [interpolation_apply]
  change (∑ t : Finset α, if t.card ≤ h then
    booleanCoefficient (fun u => eval (site u) (normalMonomial (β := β) (R := R) h s)) t •
      normalMonomial h t else 0) = _
  simp_rw [normalMonomial_jet]
  rw [Finset.sum_eq_single s]
  · simp only [hs, ite_true, one_smul]
  · intro t _ ht
    simp only [ht, ite_false, zero_smul, ite_self]
  · simp

theorem interpolation_eq_of_mem_normalSpan {h : ℕ} {P : MvPolynomial (Variable α β) R}
    (hP : P ∈ normalSpan h) : interpolation h (siteEvaluation P) = P := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨s, hs, rfl⟩ := hP
    exact interpolation_normalMonomial h s hs
  | zero => simp only [map_zero]
  | add P Q _ _ hP hQ => simp only [map_add, hP, hQ]
  | smul a P _ hP => simp only [map_smul, hP]

theorem normalSpan_eq_zero_of_eval_zero {h : ℕ} {P : MvPolynomial (Variable α β) R}
    (hP : P ∈ normalSpan h) (hz : ∀ s : Finset α, eval (site s) P = 0) : P = 0 := by
  have he : siteEvaluation P = 0 := by ext s; exact hz s
  rw [← interpolation_eq_of_mem_normalSpan hP, he, map_zero]

theorem homogeneous_vanishing_mem_span {h : ℕ} {P : MvPolynomial (Variable α β) R}
    (hP : P.IsHomogeneous h) (hz : ∀ s : Finset α, eval (site s) P = 0) :
    P ∈ vanishingSpan h := by
  obtain ⟨A, hA, B, hB, he⟩ := Submodule.mem_sup.mp (homogeneous_mem_reductionSpace hP)
  have hb : B = 0 := normalSpan_eq_zero_of_eval_zero hB (by
    intro s
    have hp := hz s
    rw [← he, map_add, vanishingSpan_eval_zero hA s, zero_add] at hp
    exact hp)
  rw [hb, add_zero] at he
  exact he ▸ hA

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped Classical

variable {α β R V : Type*} [Fintype α] [DecidableEq α] [CommRing R]
  [AddCommGroup V] [Module R V]

theorem remainder_mem_vanishingSpan {h : ℕ} {P : MvPolynomial (Variable α β) R}
    (hP : P.IsHomogeneous h) : P - interpolation h (siteEvaluation P) ∈ vanishingSpan h := by
  obtain ⟨A, hA, B, hB, he⟩ := Submodule.mem_sup.mp (homogeneous_mem_reductionSpace hP)
  have hEA : siteEvaluation A = 0 := by ext s; exact vanishingSpan_eval_zero hA s
  rw [← he, map_add, hEA, zero_add, interpolation_eq_of_mem_normalSpan hB, add_sub_cancel_right]
  exact hA

omit [Fintype α] in
theorem map_vanishingSpan_eq_zero (Λ : MvPolynomial (Variable α β) R →ₗ[R] V) {h : ℕ}
    (hkill : ∀ l : List (Form α β), l.length = h →
      (∀ s : Finset α, eval (site s) (formProduct (R := R) l) = 0) → Λ (formProduct l) = 0)
    {P : MvPolynomial (Variable α β) R} (hP : P ∈ vanishingSpan h) : Λ P = 0 := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨l, hl, hz, rfl⟩ := hP
    exact hkill l hl hz
  | zero => exact map_zero Λ
  | add P Q _ _ hP hQ => simp only [map_add, hP, hQ, add_zero]
  | smul a P _ hP => simp only [map_smul, hP, smul_zero]

theorem factor_through_sites_of_kills_products
    (Λ : MvPolynomial (Variable α β) R →ₗ[R] V) (h : ℕ)
    (hkill : ∀ l : List (Form α β), l.length = h →
      (∀ s : Finset α, eval (site s) (formProduct (R := R) l) = 0) → Λ (formProduct l) = 0)
    {P : MvPolynomial (Variable α β) R} (hP : P.IsHomogeneous h) :
    Λ P = (Λ.comp (interpolation h)) (siteEvaluation P) := by
  have hz := map_vanishingSpan_eq_zero Λ hkill (remainder_mem_vanishingSpan hP)
  rw [map_sub, sub_eq_zero] at hz
  exact hz

theorem exists_vanishing_product_of_nonfactor
    (Λ : MvPolynomial (Variable α β) R →ₗ[R] V) (h : ℕ)
    (hnonfactor : ¬ ∃ L : (Finset α → R) →ₗ[R] V,
      ∀ P, P.IsHomogeneous h → Λ P = L (siteEvaluation P)) :
    ∃ l : List (Form α β), l.length = h ∧
      (∀ s : Finset α, eval (site s) (formProduct (R := R) l) = 0) ∧ Λ (formProduct l) ≠ 0 := by
  by_contra hnone
  apply hnonfactor
  refine ⟨Λ.comp (interpolation h), fun P hP => factor_through_sites_of_kills_products Λ h ?_ hP⟩
  intro l hl hz
  by_contra hne
  exact hnone ⟨l, hl, hz, hne⟩

theorem exists_vector_vanishing_product {W : Type*} [AddCommGroup W] [Module R W]
    (Λ : MvPolynomial (Variable α β) R →ₗ[R] (W →ₗ[R] R)) (h : ℕ)
    (hnonfactor : ¬ ∃ L : (Finset α → R) →ₗ[R] (W →ₗ[R] R),
      ∀ P, P.IsHomogeneous h → Λ P = L (siteEvaluation P)) :
    ∃ l : List (Form α β), l.length = h ∧
      (∀ s : Finset α, eval (site s) (formProduct (R := R) l) = 0) ∧
      ∃ w : W, Λ (formProduct l) w ≠ 0 := by
  obtain ⟨l, hl, hz, hΛ⟩ := exists_vanishing_product_of_nonfactor Λ h hnonfactor
  refine ⟨l, hl, hz, ?_⟩
  by_contra hnone
  apply hΛ
  ext w
  by_contra hw
  exact hnone ⟨w, hw⟩

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteFiberVolumeBound
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

theorem integral_indicator_fiber (ν : Measure B) (s : Set (A × B)) (hs : MeasurableSet s) (x : A) :
    (∫ y, s.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν) = ν.real {y | (x, y) ∈ s} := by
  have ht : MeasurableSet {y | (x, y) ∈ s} := hs.preimage (measurable_const.prodMk measurable_id)
  have heq : (fun y => s.indicator (fun _ => (1 : ℝ)) (x, y)) =
      {y | (x, y) ∈ s}.indicator (fun _ => (1 : ℝ)) := by
    funext y
    rfl
  rw [heq]
  exact integral_indicator_one ht

theorem product_measureReal_eq_integral_fiber
    (μ : Measure A) (ν : Measure B) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : Set (A × B)) (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ x, ν.real {y | (x, y) ∈ s} ∂μ := by
  rw [← integral_indicator_one hs]
  change (∫ z, s.indicator (fun _ => (1 : ℝ)) z ∂μ.prod ν) = _
  rw [integral_prod _ ((integrable_const (1 : ℝ)).indicator hs)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact integral_indicator_fiber ν s hs x

theorem product_probability_le_bad_set_add
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : Set (A × B)) (hs : MeasurableSet s) (bad : Set A) (hbad : MeasurableSet bad)
    {b : ℝ} (hb : 0 ≤ b) (hgood : ∀ x, x ∉ bad → ν.real {y | (x, y) ∈ s} ≤ b) :
    (μ.prod ν).real s ≤ μ.real bad + b := by
  have hi : Integrable (s.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [← integral_indicator_one hs]
  change (∫ z, s.indicator (fun _ => (1 : ℝ)) z ∂μ.prod ν) ≤ _
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ x, bad.indicator (fun _ => (1 : ℝ)) x + b ∂μ := by
      apply integral_mono hi.integral_prod_left
        (((integrable_const (1 : ℝ)).indicator hbad).add (integrable_const b))
      intro x
      change (∫ y, s.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν) ≤
        bad.indicator (fun _ => (1 : ℝ)) x + b
      rw [integral_indicator_fiber ν s hs x]
      by_cases hx : x ∈ bad
      · rw [Set.indicator_of_mem hx]
        have hle : ν.real {y | (x, y) ∈ s} ≤ 1 := by
          have h := measureReal_mono (μ := ν) (Set.subset_univ {y | (x, y) ∈ s})
          simp only [probReal_univ] at h
          exact h
        linarith
      · rw [Set.indicator_of_notMem hx, zero_add]
        exact hgood x hx
    _ = _ := by
      rw [integral_add ((integrable_const (1 : ℝ)).indicator hbad) (integrable_const b),
        integral_indicator_const (1 : ℝ) hbad, integral_const]
      simp

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem product_measureReal_eq_integral_fiber_of_finite {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (s : Set (A × B)) (hs : MeasurableSet s) (hfin : (μ.prod ν) s ≠ ⊤) :
    (μ.prod ν).real s = ∫ x, ν.real {y | (x, y) ∈ s} ∂μ := by
  have hi : Integrable (s.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
    (integrableOn_const hfin).integrable_indicator hs
  rw [← integral_indicator_one hs]
  change (∫ z, s.indicator (fun _ => (1 : ℝ)) z ∂μ.prod ν) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [] with x
  exact integral_indicator_fiber ν s hs x

theorem product_measureReal_le_of_fiber_bound {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [SFinite μ] [SFinite ν]
    (s : Set (A × B)) (hs : MeasurableSet s) (hsfin : (μ.prod ν) s ≠ ⊤)
    (T : Set A) (hT : MeasurableSet T) (hTfin : μ T ≠ ⊤)
    (hbase : ∀ z ∈ s, z.1 ∈ T) {b : ℝ}
    (hbound : ∀ x, ν.real {y | (x, y) ∈ s} ≤ b) :
    (μ.prod ν).real s ≤ μ.real T * b := by
  have hi : Integrable (s.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
    (integrableOn_const hsfin).integrable_indicator hs
  have hmajor : Integrable (T.indicator (fun _ => b)) μ :=
    (integrableOn_const hTfin).integrable_indicator hT
  rw [← integral_indicator_one hs]
  change (∫ z, s.indicator (fun _ => (1 : ℝ)) z ∂μ.prod ν) ≤ _
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ x, T.indicator (fun _ => b) x ∂μ := by
      apply integral_mono hi.integral_prod_left hmajor
      intro x
      change (∫ y, s.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν) ≤ T.indicator (fun _ => b) x
      rw [integral_indicator_fiber ν s hs]
      by_cases hx : x ∈ T
      · rw [Set.indicator_of_mem hx]
        exact hbound x
      · have hempty : {y | (x, y) ∈ s} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro y hy
          exact hx (hbase (x, y) hy)
        rw [hempty, measureReal_empty, Set.indicator_of_notMem hx]
    _ = _ := by rw [integral_indicator_const _ hT, smul_eq_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.UnivariatePolynomialSublevel
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Polynomial
open scoped BigOperators

def unitPolynomialSublevel (p : ℝ[X]) (u : ℝ) : Set ℝ :=
  {x | |x| ≤ 1 ∧ |p.eval x| ≤ u}

theorem unitPolynomialSublevel_measurable (p : ℝ[X]) (u : ℝ) :
    MeasurableSet (unitPolynomialSublevel p u) :=
  ((isClosed_le continuous_abs continuous_const).inter
    (isClosed_le p.continuous.abs continuous_const)).measurableSet

theorem unitPolynomialSublevel_volume_ne_top (p : ℝ[X]) (u : ℝ) :
    volume (unitPolynomialSublevel p u) ≠ ⊤ := by
  apply measure_ne_top_of_subset (s := Set.Icc (-1 : ℝ) 1) _ (by simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true])
  intro x hx
  exact abs_le.mp hx.1

theorem unitPolynomialSublevel_power_bound (p : ℝ[X]) {d : ℕ} (hd : 0 < d)
    (hdeg : p.natDegree ≤ d) {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    |p.coeff k| * (volume.real (unitPolynomialSublevel p u)) ^ d ≤
      (d + 1 : ℝ) * (8 * (d + 1 : ℝ)) ^ d * u := by
  let mass := volume.real (unitPolynomialSublevel p u)
  change |p.coeff k| * mass ^ d ≤ _
  have hmass0 : 0 ≤ mass := measureReal_nonneg
  by_cases hz : mass = 0
  · rw [hz, zero_pow (Nat.ne_of_gt hd), mul_zero]
    positivity
  have hmass : 0 < mass := lt_of_le_of_ne hmass0 (Ne.symm hz)
  let r := mass / (4 * (d + 1 : ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hscale : 2 * (d + 1 : ℝ) * r = mass / 2 := by
    dsimp [r]
    field_simp
    ring
  have hlarge : 2 * ((d + 1 : ℕ) : ℝ) * r < volume.real (unitPolynomialSublevel p u) := by
    push_cast
    rw [hscale]
    change mass / 2 < mass
    linarith
  obtain ⟨t, htcard, hts, htsep⟩ := exists_separated_real_samples (unitPolynomialSublevel p u) hr (d + 1) hlarge
  have hdegree : p.degree < t.card := by
    rw [htcard]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hdeg)
  have hcoeff := polynomial_coeff_le_of_separated_samples p t hr hu hdegree
    (fun x hx => (hts hx).1) (fun x hx => (hts hx).2) htsep k
  rw [htcard, Nat.add_sub_cancel] at hcoeff
  push_cast at hcoeff
  have hcancel : (2 / r) * mass = 8 * (d + 1 : ℝ) := by
    dsimp [r]
    field_simp
    ring
  calc
    |p.coeff k| * mass ^ d ≤ ((d + 1 : ℝ) * u * (2 / r) ^ d) * mass ^ d :=
      mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hmass0 d)
    _ = (d + 1 : ℝ) * u * ((2 / r) * mass) ^ d := by rw [mul_pow]; ring
    _ = _ := by rw [hcancel]; ring

noncomputable def univariateSublevelConstant (d : ℕ) : ℝ :=
  ((d + 1 : ℝ) * (8 * (d + 1 : ℝ)) ^ d) ^ ((d : ℝ)⁻¹)

theorem univariateSublevelConstant_pos (d : ℕ) : 0 < univariateSublevelConstant d := by
  unfold univariateSublevelConstant
  positivity

theorem unitPolynomialSublevel_rpow_bound (p : ℝ[X]) {d : ℕ} (hd : 0 < d)
    (hdeg : p.natDegree ≤ d) {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c)
    (k : ℕ) (hk : c ≤ |p.coeff k|) :
    volume.real (unitPolynomialSublevel p u) ≤
      univariateSublevelConstant d * (u / c) ^ ((d : ℝ)⁻¹) := by
  unfold univariateSublevelConstant
  rw [← Real.mul_rpow (by positivity : 0 ≤ (d + 1 : ℝ) * (8 * (d + 1 : ℝ)) ^ d)
    (div_nonneg hu hc.le)]
  apply (Real.le_rpow_inv_iff_of_pos measureReal_nonneg (by positivity)
    (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  rw [Real.rpow_natCast, ← mul_div_assoc]
  apply (le_div_iff₀ hc).mpr
  calc
    (volume.real (unitPolynomialSublevel p u)) ^ d * c ≤
        |p.coeff k| * (volume.real (unitPolynomialSublevel p u)) ^ d := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hk (pow_nonneg measureReal_nonneg d)
    _ ≤ _ := unitPolynomialSublevel_power_bound p hd hdeg hu k

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.FiniteSpectrumCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def spectrumTail {K : Type*} [Fintype K] [DecidableEq K]
    (S : Finset K) (f : K → ℝ) : ℝ := ∑ k, if k ∈ S then 0 else f k

theorem spectrumTail_le_card {K : Type*} [Fintype K] [DecidableEq K]
    (S : Finset K) (f : K → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ k, k ∉ S → f k ≤ w) : spectrumTail S f ≤ Fintype.card K * w := by
  calc
    _ ≤ ∑ _k : K, w := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : k ∈ S <;> simp only [hk, ite_true, ite_false]
      · exact hw
      · exact h k hk
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem spectrumTail_step {K : Type*} [Fintype K] [DecidableEq K]
    (S T : Finset K) (f : K → ℝ) (hf : ∀ k, 0 ≤ f k) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ k, k ∉ S → f k ≤ w) :
    spectrumTail S f ≤ T.card * w + spectrumTail T f := by
  have hp (k : K) : (if k ∈ S then 0 else f k) ≤
      (if k ∈ T then w else 0) + (if k ∈ T then 0 else f k) := by
    by_cases hs : k ∈ S <;> by_cases ht : k ∈ T <;>
      simp only [hs, ht, ite_true, ite_false, zero_add, add_zero]
    · exact hw
    · exact hf k
    · exact h k hs
    · exact le_rfl
  calc
    _ ≤ ∑ k, ((if k ∈ T then w else 0) + (if k ∈ T then 0 else f k)) :=
      Finset.sum_le_sum (fun k _ => hp k)
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, spectrumTail]

theorem spectrumTail_levels {K : Type*} [Fintype K] [DecidableEq K]
    (S : ℕ → Finset K) (f : K → ℝ) (hf : ∀ k, 0 ≤ f k)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∀ i k, k ∉ S i → f k ≤ w i) (n : ℕ) :
    spectrumTail (S 0) f ≤ (∑ i ∈ Finset.range n, (S (i + 1)).card * w i) +
      Fintype.card K * w n := by
  induction n generalizing S w with
  | zero => simpa only [Finset.range_zero, Finset.sum_empty, zero_add] using
      spectrumTail_le_card (S 0) f (hw 0) (h 0)
  | succ n ih =>
      have hstep := spectrumTail_step (S 0) (S 1) f hf (hw 0) (h 0)
      have htail := ih (fun i => S (i + 1)) (fun i => w (i + 1))
        (fun i => hw (i + 1)) (fun i => h (i + 1))
      calc
        _ ≤ (S 1).card * w 0 + ((∑ i ∈ Finset.range n, (S (i + 1 + 1)).card * w (i + 1)) +
            Fintype.card K * w (n + 1)) := hstep.trans (add_le_add le_rfl htail)
        _ = _ := by rw [Finset.sum_range_succ']; ring

theorem spectrumTail_geometric {K : Type*} [Fintype K] [DecidableEq K]
    (S : ℕ → Finset K) (f : K → ℝ) (hf : ∀ k, 0 ≤ f k)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (h : ∀ i k, k ∉ S i → f k ≤ w i)
    {C : ℝ} (hC : 0 ≤ C) (hlevel : ∀ i, (S (i + 1)).card * w i ≤ C * (1 / 2 : ℝ) ^ i)
    (n : ℕ) : spectrumTail (S 0) f ≤ 2 * C + Fintype.card K * w n := by
  apply (spectrumTail_levels S f hf w hw h n).trans
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ i ∈ Finset.range n, C * (1 / 2 : ℝ) ^ i := Finset.sum_le_sum (fun i _ => hlevel i)
    _ = C * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hC
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finite_series_truncation_le {K : Type*} [Fintype K] [DecidableEq K]
    (S : Finset K) (c ψ : K → ℂ) (hψ : ∀ k, ‖ψ k‖ ≤ 1) :
    ‖(∑ k, c k * ψ k) - ∑ k ∈ S, c k * ψ k‖ ≤ spectrumTail S (fun k => ‖c k‖) := by
  have hid : (∑ k, c k * ψ k) - ∑ k ∈ S, c k * ψ k =
      ∑ k, if k ∈ S then 0 else c k * ψ k := by
    calc
      _ = ∑ k, (c k * ψ k - if k ∈ S then c k * ψ k else 0) := by
        rw [Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_mem, Finset.univ_inter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hk : k ∈ S <;> simp only [hk, ite_true, ite_false, sub_self, sub_zero]
  rw [hid]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k ∈ S
  · simp only [hk, ite_true, norm_zero, le_refl]
  · simp only [hk, ite_false, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hψ k)

theorem finite_series_norm_le {K : Type*} [Fintype K] (c ψ : K → ℂ)
    (hψ : ∀ k, ‖ψ k‖ ≤ 1) : ‖∑ k, c k * ψ k‖ ≤ ∑ k, ‖c k‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hψ k)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem spectrumTail_finite_levels {K : Type*} [Fintype K] [DecidableEq K]
    (S : ℕ → Finset K) (f : K → ℝ) (hf : ∀ k, 0 ≤ f k) (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i ≤ n, 0 ≤ w i) (h : ∀ i ≤ n, ∀ k, k ∉ S i → f k ≤ w i) :
    spectrumTail (S 0) f ≤ (∑ i ∈ Finset.range n, (S (i + 1)).card * w i) +
      Fintype.card K * w n := by
  have hs := spectrumTail_levels (fun i => S (min i n)) f hf (fun i => w (min i n))
    (fun i => hw _ (Nat.min_le_right i n)) (fun i => h _ (Nat.min_le_right i n)) n
  simp only [Nat.zero_min, Nat.min_self] at hs
  have heq : (∑ i ∈ Finset.range n, (S (min (i + 1) n)).card * w (min i n)) =
      ∑ i ∈ Finset.range n, (S (i + 1)).card * w i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [Nat.min_eq_left (by omega : i + 1 ≤ n), Nat.min_eq_left (by omega : i ≤ n)]
  rwa [heq] at hs

theorem spectrumTail_finite_geometric {K : Type*} [Fintype K] [DecidableEq K]
    (S : ℕ → Finset K) (f : K → ℝ) (hf : ∀ k, 0 ≤ f k) (w : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i ≤ n, 0 ≤ w i) (h : ∀ i ≤ n, ∀ k, k ∉ S i → f k ≤ w i)
    {C : ℝ} (hC : 0 ≤ C)
    (hlevel : ∀ i < n, (S (i + 1)).card * w i ≤ C * (1 / 2 : ℝ) ^ i) :
    spectrumTail (S 0) f ≤ 2 * C + Fintype.card K * w n := by
  apply (spectrumTail_finite_levels S f hf w n hw h).trans
  refine add_le_add ?_ le_rfl
  calc
    _ ≤ ∑ i ∈ Finset.range n, C * (1 / 2 : ℝ) ^ i :=
      Finset.sum_le_sum (fun i hi => hlevel i (Finset.mem_range.mp hi))
    _ = C * ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le n) hC
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.RationalLiftCharacterTwist
noncomputable section
namespace OAI

section

namespace Erdos3

theorem real_fourierChar_norm_sub_le (a b : ℝ) :
    ‖(Real.fourierChar a : ℂ) - (Real.fourierChar b : ℂ)‖ ≤
      2 * Real.pi * |a - b| := by
  have hmul : (Real.fourierChar a : ℂ) =
      (Real.fourierChar (a - b) : ℂ) * (Real.fourierChar b : ℂ) := by
    rw [← Circle.coe_mul, ← Real.fourierChar.map_add_eq_mul, sub_add_cancel]
  calc
    ‖(Real.fourierChar a : ℂ) - (Real.fourierChar b : ℂ)‖ =
        ‖((Real.fourierChar (a - b) : ℂ) - 1) * (Real.fourierChar b : ℂ)‖ := by
      rw [sub_mul, one_mul, ← hmul]
    _ = ‖(Real.fourierChar (a - b) : ℂ) - 1‖ := by
      rw [norm_mul, Circle.norm_coe, mul_one]
    _ ≤ ‖2 * Real.pi * (a - b)‖ := by
      rw [Real.fourierChar_apply, mul_comm _ Complex.I]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |a - b| := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]

theorem real_fourierChar_norm_sub_le_four_mul (a b : ℝ) :
    ‖(Real.fourierChar a : ℂ) - (Real.fourierChar b : ℂ)‖ ≤
      4 * Real.pi * |a - b| := by
  refine (real_fourierChar_norm_sub_le a b).trans ?_
  exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (abs_nonneg _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

variable {m : ℕ}

noncomputable def rationalLiftCharacterTwist (M : ℕ) (a : Fin m → ℤ) (c : Fin m → ℝ)
    (y : Fin m → ℝ) (r : Fin m → ZMod M) : ℂ :=
  Real.fourierChar ((∑ i, (a i : ℝ) * (y i + (r i).val + c i)) / (M : ℝ))

noncomputable def rationalLiftCharacterTwistLip (M : ℕ) (a : Fin m → ℤ) : ℝ≥0 :=
  ⟨2 * Real.pi * (∑ i, |(a i : ℝ)|) / (M : ℝ), by positivity⟩

theorem rationalLiftCharacterTwist_norm (M : ℕ) (a : Fin m → ℤ) (c y : Fin m → ℝ)
    (r : Fin m → ZMod M) : ‖rationalLiftCharacterTwist M a c y r‖ = 1 :=
  Circle.norm_coe _

theorem rationalLiftCharacterTwist_lipschitz (M : ℕ) (a : Fin m → ℤ) (c : Fin m → ℝ)
    (r : Fin m → ZMod M) :
    LipschitzWith (rationalLiftCharacterTwistLip M a) (fun y => rationalLiftCharacterTwist M a c y r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have hdiff : |(∑ i, (a i : ℝ) * (x i + (r i).val + c i)) / (M : ℝ) -
      (∑ i, (a i : ℝ) * (y i + (r i).val + c i)) / (M : ℝ)| ≤
      (∑ i, |(a i : ℝ)|) / (M : ℝ) * dist x y := by
    rw [← sub_div, ← Finset.sum_sub_distrib]
    have heq : (∑ i, ((a i : ℝ) * (x i + (r i).val + c i) -
        (a i : ℝ) * (y i + (r i).val + c i))) =
        ∑ i, (a i : ℝ) * (x i - y i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq, abs_div, abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    calc
      _ ≤ (∑ i, |(a i : ℝ) * (x i - y i)|) / (M : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg M)
      _ ≤ (∑ i, |(a i : ℝ)| * dist x y) / (M : ℝ) := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (abs_nonneg _)
      _ = _ := by rw [← Finset.sum_mul]; ring
  change ‖(Real.fourierChar _ : ℂ) - (Real.fourierChar _ : ℂ)‖ ≤ _
  apply (real_fourierChar_norm_sub_le _ _).trans
  apply (mul_le_mul_of_nonneg_left hdiff (by positivity : 0 ≤ 2 * Real.pi)).trans_eq
  change 2 * Real.pi * ((∑ i, |(a i : ℝ)|) / (M : ℝ) * dist x y) =
    (2 * Real.pi * (∑ i, |(a i : ℝ)|) / (M : ℝ)) * dist x y
  ring

theorem rationalLiftCharacterTwistLip_le (M : ℕ) (hM : 0 < M) (a : Fin m → ℤ)
    (A : ℝ) (ha : ∀ i, |(a i : ℝ)| ≤ A) :
    (rationalLiftCharacterTwistLip M a : ℝ) ≤ 2 * Real.pi * m * A := by
  have hs : (∑ i, |(a i : ℝ)|) ≤ (m : ℝ) * A := by
    calc
      _ ≤ ∑ _i : Fin m, A := Finset.sum_le_sum (fun i _ => ha i)
      _ = _ := by simp
  change 2 * Real.pi * (∑ i, |(a i : ℝ)|) / (M : ℝ) ≤ _
  apply (div_le_self (by positivity)
    (show (1 : ℝ) ≤ M by exact_mod_cast Nat.succ_le_of_lt hM)).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs
    (by positivity : 0 ≤ 2 * Real.pi)

theorem rationalLiftCharacterTwist_residual (M : ℕ) (hM : 0 < M)
    (a : Fin m → ℤ) (c x : Fin m → ℝ) (β : Fin m → ℤ) :
    rationalLiftCharacterTwist M a c (fun i => x i - (β i : ℝ))
      (fun i => (β i : ZMod M)) =
        (Real.fourierChar ((∑ i, (a i : ℝ) * (x i + c i)) / (M : ℝ)) : ℂ) := by
  let : NeZero M := ⟨hM.ne'⟩
  have hzexists (i : Fin m) : ∃ z : ℤ,
      β i = ((β i : ZMod M).val : ℤ) + (M : ℤ) * z :=
    (ZMod.intCast_eq_iff M (β i) (β i : ZMod M)).mp rfl
  choose z hz using hzexists
  have hβ (i : Fin m) : (β i : ℝ) = ((β i : ZMod M).val : ℝ) + (M : ℝ) * (z i : ℝ) := by
    exact_mod_cast hz i
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hphase : (∑ i, (a i : ℝ) * (x i - (β i : ℝ) + (β i : ZMod M).val + c i)) / (M : ℝ) =
      (∑ i, (a i : ℝ) * (x i + c i)) / (M : ℝ) - ((∑ i, a i * z i : ℤ) : ℝ) := by
    calc
      _ = ∑ i, ((a i : ℝ) * (x i + c i) / (M : ℝ) - ((a i * z i : ℤ) : ℝ)) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [hβ i, Int.cast_mul]
        field_simp
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Int.cast_sum]
        simp only [div_eq_mul_inv, Finset.sum_mul]
  have hzchar : Real.fourierChar (((∑ i, a i * z i : ℤ) : ℝ)) = 1 := by
    apply Subtype.ext
    change (Circle.exp (2 * Real.pi * (((∑ i, a i * z i : ℤ) : ℝ))) : ℂ) = 1
    rw [mul_comm (2 * Real.pi), Circle.exp_intCast_mul]
    simp
  unfold rationalLiftCharacterTwist
  rw [hphase, Real.fourierChar.map_sub_eq_div, hzchar, div_one]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BoundedRealPolynomialBasis
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def paddedExponentWord {K : Type*} (m : K →₀ ℕ) (h : ℕ)
    (hm : m.sum (fun _ n => n) ≤ h) : List.Vector (Option K) h :=
  ⟨(m.toMultiset.map some + Multiset.replicate (h - m.sum (fun _ n => n)) none).toList, by
    rw [Multiset.length_toList, Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      Finsupp.card_toMultiset]
    exact Nat.add_sub_of_le hm⟩

theorem paddedExponentWord_count {K : Type*} [DecidableEq K] (m : K →₀ ℕ) (h : ℕ)
    (hm : m.sum (fun _ n => n) ≤ h) (k : K) :
    ((paddedExponentWord m h hm).val : Multiset (Option K)).count (some k) = m k := by
  change Multiset.count (some k)
    ((m.toMultiset.map some + Multiset.replicate (h - m.sum (fun _ n => n)) none).toList :
      Multiset (Option K)) = m k
  rw [Multiset.coe_toList, Multiset.count_add,
    Multiset.count_map_eq_count' _ _ (Option.some_injective _)]
  simp [Multiset.mem_replicate]

theorem boundedExponentSet_card_le {K : Type*} [Fintype K] (s : Finset (K →₀ ℕ)) (h : ℕ)
    (hs : ∀ m ∈ s, m.sum (fun _ n => n) ≤ h) : s.card ≤ (Fintype.card K + 1) ^ h := by
  classical
  let f : s → List.Vector (Option K) h := fun m => paddedExponentWord m.val h (hs m.val m.property)
  have hf : Function.Injective f := by
    intro m n he
    apply Subtype.ext
    apply Finsupp.ext
    intro k
    have hc := congrArg (fun v : List.Vector (Option K) h => (v.val : Multiset (Option K)).count (some k)) he
    simpa only [f, paddedExponentWord_count] using hc
  have hc := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, card_vector, Fintype.card_option] using hc

theorem monomialArray_card_le {K T : Type*} [Fintype K] (s : Finset T)
    (exponent : T → K →₀ ℕ) (hinj : Set.InjOn exponent s) (h : ℕ)
    (hs : ∀ t ∈ s, (exponent t).sum (fun _ n => n) ≤ h) : s.card ≤ (Fintype.card K + 1) ^ h := by
  classical
  rw [← Finset.card_image_of_injOn hinj]
  apply boundedExponentSet_card_le
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨t, ht, rfl⟩
  exact hs t ht

theorem mvPolynomial_support_card_le_totalDegree {K : Type*} [Fintype K]
    (p : MvPolynomial K ℝ) {h : ℕ} (hp : p.totalDegree ≤ h) :
    p.support.card ≤ (Fintype.card K + 1) ^ h :=
  boundedExponentSet_card_le p.support h (fun _ hm => (MvPolynomial.le_totalDegree hm).trans hp)

open scoped BigOperators

theorem monomialArray_abs_sum_le {K T : Type*} [Fintype K] (s : Finset T)
    (exponent : T → K →₀ ℕ) (hinj : Set.InjOn exponent s) (h : ℕ)
    (hs : ∀ t ∈ s, (exponent t).sum (fun _ n => n) ≤ h)
    (weight : T → ℝ) {M : ℝ} (hM : 0 ≤ M) (hw : ∀ t ∈ s, |weight t| ≤ M) :
    (∑ t ∈ s, |weight t|) ≤ ((Fintype.card K : ℝ) + 1) ^ h * M := by
  have hc : (s.card : ℝ) ≤ ((Fintype.card K : ℝ) + 1) ^ h := by
    exact_mod_cast monomialArray_card_le s exponent hinj h hs
  calc
    _ ≤ ∑ _t ∈ s, M := Finset.sum_le_sum hw
    _ = (s.card : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hM

theorem coefficientArray_slot_count {D K : Type*} [Fintype D] [Fintype K]
    {T : D → Type*} (terms : ∀ d, Finset (T d)) (exponent : ∀ d, T d → K →₀ ℕ)
    (hinj : ∀ d, Set.InjOn (exponent d) (terms d)) (h : ℕ)
    (hs : ∀ d t, t ∈ terms d → (exponent d t).sum (fun _ n => n) ≤ h) :
    Fintype.card (Σ d, {t // t ∈ terms d}) ≤ Fintype.card D * (Fintype.card K + 1) ^ h := by
  classical
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _d : D, (Fintype.card K + 1) ^ h := by
      apply Finset.sum_le_sum
      intro d _
      simpa only [Fintype.card_coe] using monomialArray_card_le (terms d) (exponent d) (hinj d) h (hs d)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev BoundedIntegerExponent (K : Type*) (h : ℕ) :=
  {e : K →₀ ℕ // e.sum (fun _ n => n) ≤ h}

noncomputable instance boundedIntegerExponentFintype (K : Type*) [Fintype K] (h : ℕ) :
    Fintype (BoundedIntegerExponent K h) := by
  classical
  let f : BoundedIntegerExponent K h → List.Vector (Option K) h :=
    fun e => paddedExponentWord e.val h e.property
  apply Fintype.ofInjective f
  intro e d hed
  apply Subtype.ext
  apply Finsupp.ext
  intro k
  have hc := congrArg (fun v : List.Vector (Option K) h =>
    (v.val : Multiset (Option K)).count (some k)) hed
  simpa only [f, paddedExponentWord_count] using hc

theorem boundedIntegerPolynomial_expansion {K : Type*} [Fintype K]
    (p : MvPolynomial K ℤ) (h : ℕ) (hp : p.totalDegree ≤ h) :
    (∑ e : BoundedIntegerExponent K h,
      MvPolynomial.C (p.coeff e.val) * MvPolynomial.monomial e.val 1) = p := by
  classical
  simp only [MvPolynomial.C_mul_monomial, mul_one]
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m.sum (fun _ n => n) ≤ h
  · let e : BoundedIntegerExponent K h := ⟨m, hm⟩
    rw [Finset.sum_eq_single e]
    · simp [e, MvPolynomial.coeff_monomial]
    · intro d _ hde
      have hdm : d.val ≠ m := fun heq => hde (Subtype.ext heq)
      simp [MvPolynomial.coeff_monomial, hdm]
    · simp
  · have hzero : p.coeff m = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      exact hm ((MvPolynomial.le_totalDegree hmem).trans hp)
    rw [hzero]
    apply Finset.sum_eq_zero
    intro e _
    have hem : e.val ≠ m := fun heq => hm (heq ▸ e.property)
    simp [MvPolynomial.coeff_monomial, hem]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

instance boundedIntegerExponentInhabited (K : Type*) (h : ℕ) :
    Inhabited (BoundedIntegerExponent K h) := ⟨⟨0, by simp⟩⟩

theorem boundedRealPolynomial_expansion {K : Type*} [Fintype K]
    (p : MvPolynomial K ℝ) (h : ℕ) (hp : p.totalDegree ≤ h) :
    (∑ e : BoundedIntegerExponent K h,
      MvPolynomial.C (p.coeff e.val) * MvPolynomial.monomial e.val 1) = p := by
  classical
  simp only [MvPolynomial.C_mul_monomial, mul_one]
  ext m
  rw [MvPolynomial.coeff_sum]
  by_cases hm : m.sum (fun _ n => n) ≤ h
  · let e : BoundedIntegerExponent K h := ⟨m, hm⟩
    rw [Finset.sum_eq_single e]
    · simp [e, MvPolynomial.coeff_monomial]
    · intro d _ hde
      have hdm : d.val ≠ m := fun heq => hde (Subtype.ext heq)
      simp [MvPolynomial.coeff_monomial, hdm]
    · simp
  · have hzero : p.coeff m = 0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro hmem
      exact hm ((MvPolynomial.le_totalDegree hmem).trans hp)
    rw [hzero]
    apply Finset.sum_eq_zero
    intro e _
    have hem : e.val ≠ m := fun heq => hm (heq ▸ e.property)
    simp [MvPolynomial.coeff_monomial, hem]

theorem boundedIntegerExponent_card_le (K : Type*) [Fintype K] (h : ℕ) :
    Fintype.card (BoundedIntegerExponent K h) ≤ (Fintype.card K + 1) ^ h := by
  classical
  let f : BoundedIntegerExponent K h → List.Vector (Option K) h :=
    fun e => paddedExponentWord e.val h e.property
  have hf : Function.Injective f := by
    intro e d hed
    apply Subtype.ext
    apply Finsupp.ext
    intro k
    have hc := congrArg (fun v : List.Vector (Option K) h =>
      (v.val : Multiset (Option K)).count (some k)) hed
    simpa only [f, paddedExponentWord_count] using hc
  simpa using Fintype.card_le_of_injective f hf

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RealPolynomialEvaluationMass
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def realPolynomialMass {I : Type*} (p : MvPolynomial I ℝ) : ℝ :=
  ∑ m ∈ p.support, |p.coeff m|

theorem realPolynomialMass_nonneg {I : Type*} (p : MvPolynomial I ℝ) : 0 ≤ realPolynomialMass p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem realPolynomialMass_zero {I : Type*} : realPolynomialMass (0 : MvPolynomial I ℝ) = 0 := by
  simp [realPolynomialMass]

theorem realPolynomialMass_monomial {I : Type*} (m : I →₀ ℕ) (c : ℝ) :
    realPolynomialMass (MvPolynomial.monomial m c) = |c| := by
  classical
  by_cases hc : c = 0 <;> simp [realPolynomialMass, MvPolynomial.support_monomial, hc]

theorem realPolynomialMass_C {I : Type*} (c : ℝ) :
    realPolynomialMass (MvPolynomial.C c : MvPolynomial I ℝ) = |c| :=
  realPolynomialMass_monomial 0 c

theorem realPolynomialMass_X {I : Type*} (i : I) :
    realPolynomialMass (MvPolynomial.X i : MvPolynomial I ℝ) = 1 := by
  simpa only [MvPolynomial.X, abs_one] using realPolynomialMass_monomial (Finsupp.single i 1) 1

theorem realPolynomialMass_one {I : Type*} : realPolynomialMass (1 : MvPolynomial I ℝ) = 1 := by
  simpa only [map_one, abs_one] using (realPolynomialMass_C (I := I) 1)

theorem realPolynomialMass_eq_sum_of_support_subset {I : Type*}
    (p : MvPolynomial I ℝ) (s : Finset (I →₀ ℕ)) (hs : p.support ⊆ s) :
    realPolynomialMass p = ∑ m ∈ s, |p.coeff m| := by
  classical
  apply Finset.sum_subset hs
  intro m _ hm
  rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]

theorem realPolynomialMass_coeff_le {I : Type*} (p : MvPolynomial I ℝ) (m : I →₀ ℕ) :
    |p.coeff m| ≤ realPolynomialMass p := by
  classical
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (fun n _ => abs_nonneg (p.coeff n)) hm
  · rw [MvPolynomial.notMem_support_iff.mp hm, abs_zero]
    exact realPolynomialMass_nonneg p

theorem realPolynomialMass_add_le {I : Type*} (p q : MvPolynomial I ℝ) :
    realPolynomialMass (p + q) ≤ realPolynomialMass p + realPolynomialMass q := by
  classical
  rw [realPolynomialMass_eq_sum_of_support_subset (p + q) (p.support ∪ q.support)
    (MvPolynomial.support_add),
    realPolynomialMass_eq_sum_of_support_subset p (p.support ∪ q.support) Finset.subset_union_left,
    realPolynomialMass_eq_sum_of_support_subset q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun monomial _ => by
    simpa only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] using
      abs_add_le (p.coeff monomial) (q.coeff monomial))

theorem realPolynomialMass_sum_le {I J : Type*} (s : Finset J) (p : J → MvPolynomial I ℝ) :
    realPolynomialMass (∑ j ∈ s, p j) ≤ ∑ j ∈ s, realPolynomialMass (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, realPolynomialMass_zero, le_refl]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (realPolynomialMass_add_le _ _).trans (add_le_add le_rfl ih)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem realPolynomialMass_mul_le {I : Type*} (p q : MvPolynomial I ℝ) :
    realPolynomialMass (p * q) ≤ realPolynomialMass p * realPolynomialMass q := by
  classical
  have he : p * q = ∑ m ∈ p.support, ∑ n ∈ q.support,
      MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, MvPolynomial.monomial_mul_monomial]
    exact Finset.sum_comm
  rw [he]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ m ∈ p.support, ∑ n ∈ q.support,
        realPolynomialMass (MvPolynomial.monomial (m + n) (p.coeff m * q.coeff n)) :=
      Finset.sum_le_sum (fun _ _ => realPolynomialMass_sum_le _ _)
    _ = realPolynomialMass p * realPolynomialMass q := by
      simp_rw [realPolynomialMass_monomial]
      simp only [abs_mul, realPolynomialMass,
        Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

theorem realPolynomialMass_prod_le {I J : Type*} (s : Finset J) (p : J → MvPolynomial I ℝ) :
    realPolynomialMass (∏ j ∈ s, p j) ≤ ∏ j ∈ s, realPolynomialMass (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, realPolynomialMass_one, le_refl]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (realPolynomialMass_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (realPolynomialMass_nonneg _))

theorem realPolynomialMass_pow_le {I : Type*} (p : MvPolynomial I ℝ) (n : ℕ) :
    realPolynomialMass (p ^ n) ≤ realPolynomialMass p ^ n := by
  induction n with
  | zero => simp only [pow_zero, realPolynomialMass_one, le_refl]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (realPolynomialMass_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (realPolynomialMass_nonneg _))

theorem realPolynomialMass_C_mul_le {I : Type*} (c : ℝ) (p : MvPolynomial I ℝ) :
    realPolynomialMass (MvPolynomial.C c * p) ≤ |c| * realPolynomialMass p := by
  simpa only [realPolynomialMass_C] using realPolynomialMass_mul_le (MvPolynomial.C c) p

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem polynomialFunctional_expansion {σ R : Type*} [CommRing R]
    (L : MvPolynomial σ R →ₗ[R] R) (P : MvPolynomial σ R) :
    L P = ∑ d ∈ P.support, P.coeff d * L (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro d _
  have he : monomial d (P.coeff d) = P.coeff d • monomial d (1 : R) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul]

theorem polynomialFunctional_map_expansion {σ R S : Type*} [CommRing R] [CommRing S]
    (ρ : R →+* S) (L : MvPolynomial σ S →ₗ[S] S) (P : MvPolynomial σ R) :
    L (map ρ P) = ∑ d ∈ P.support, ρ (P.coeff d) * L (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  simp only [map_sum, map_monomial]
  apply Finset.sum_congr rfl
  intro d _
  have he : monomial d (ρ (P.coeff d)) = ρ (P.coeff d) • monomial d (1 : S) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [he, map_smul, smul_eq_mul]

theorem polynomialFunctional_le_mass {σ : Type*}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (P : MvPolynomial σ ℝ) {C : ℝ}
    (hL : ∀ d ∈ P.support, |L (monomial d 1)| ≤ C) :
    |L P| ≤ C * realPolynomialMass P := by
  rw [polynomialFunctional_expansion]
  calc
    _ ≤ ∑ d ∈ P.support, |P.coeff d * L (monomial d 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ P.support, C * |P.coeff d| := by
      apply Finset.sum_le_sum
      intro d hd
      rw [abs_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (hL d hd) (abs_nonneg _)
    _ = C * realPolynomialMass P := by rw [realPolynomialMass, Finset.mul_sum]

theorem polynomialFunctional_homogeneous_le_mass {σ : Type*}
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) {P : MvPolynomial σ ℝ} {h : ℕ}
    (hP : P.IsHomogeneous h) {C : ℝ}
    (hL : ∀ d : σ →₀ ℕ, d.degree = h → |L (monomial d 1)| ≤ C) :
    |L P| ≤ C * realPolynomialMass P :=
  polynomialFunctional_le_mass L P (fun d hd => hL d
    (by simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hP (mem_support_iff.mp hd)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem realPolynomialMass_substitution_le {I J : Type*}
    (p : MvPolynomial I ℝ) (f : I → MvPolynomial J ℝ) {M : ℝ} (hM : 1 ≤ M)
    (hf : ∀ i, realPolynomialMass (f i) ≤ M) {d : ℕ} (hd : p.totalDegree ≤ d) :
    realPolynomialMass (MvPolynomial.eval₂Hom MvPolynomial.C f p) ≤
      realPolynomialMass p * M ^ d := by
  classical
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  calc
    _ ≤ ∑ m ∈ p.support, realPolynomialMass
        (MvPolynomial.C (p.coeff m) * ∏ i ∈ m.support, f i ^ m i) :=
      realPolynomialMass_sum_le _ _
    _ ≤ ∑ m ∈ p.support, |p.coeff m| * M ^ d := by
      apply Finset.sum_le_sum
      intro m hm
      apply (realPolynomialMass_C_mul_le _ _).trans
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ ≤ ∏ i ∈ m.support, realPolynomialMass (f i ^ m i) := realPolynomialMass_prod_le _ _
        _ ≤ ∏ i ∈ m.support, M ^ m i := by
          apply Finset.prod_le_prod₀ (fun _ _ => realPolynomialMass_nonneg _)
          intro i _
          exact (realPolynomialMass_pow_le _ _).trans
            (pow_le_pow_left₀ (realPolynomialMass_nonneg _) (hf i) _)
        _ = M ^ (m.sum fun _ n => n) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
        _ ≤ M ^ d := pow_le_pow_right₀ hM ((MvPolynomial.le_totalDegree hm).trans hd)
    _ = realPolynomialMass p * M ^ d := by rw [← Finset.sum_mul]; rfl

theorem polynomial_substitution_totalDegree_le {I J : Type*}
    (p : MvPolynomial I ℝ) (f : I → MvPolynomial J ℝ) {e d : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ e) (hd : p.totalDegree ≤ d) :
    (MvPolynomial.eval₂Hom MvPolynomial.C f p).totalDegree ≤ d * e := by
  classical
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ m.support, (f i ^ m i).totalDegree := MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ m.support, m i * e := Finset.sum_le_sum (fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i)))
    _ = (m.sum fun _ n => n) * e := by rw [← Finset.sum_mul]; rfl
    _ ≤ d * e := Nat.mul_le_mul_right _ ((MvPolynomial.le_totalDegree hm).trans hd)

theorem realPolynomialMass_rename_le {I J : Type*} (p : MvPolynomial I ℝ) (f : I → J) :
    realPolynomialMass (MvPolynomial.rename f p) ≤ realPolynomialMass p := by
  have he : (MvPolynomial.rename f : MvPolynomial I ℝ →ₐ[ℝ] MvPolynomial J ℝ).toRingHom =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X (f i)) := by ext <;> simp
  change realPolynomialMass ((MvPolynomial.rename f).toRingHom p) ≤ _
  rw [he]
  have h := realPolynomialMass_substitution_le p (fun i => MvPolynomial.X (f i))
    (M := 1) le_rfl (fun i => (realPolynomialMass_X (f i)).le) le_rfl
  simpa only [one_pow, mul_one] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def polynomialMonomial {K I : Type*}
    (a : K → MvPolynomial I ℝ) (m : K →₀ ℕ) : MvPolynomial I ℝ :=
  ∏ k ∈ m.support, a k ^ m k

theorem polynomialMonomial_eval {K I : Type*}
    (a : K → MvPolynomial I ℝ) (m : K →₀ ℕ) (x : I → ℝ) :
    MvPolynomial.eval x (polynomialMonomial a m) =
      ∏ k ∈ m.support, MvPolynomial.eval x (a k) ^ m k := by
  simp only [polynomialMonomial, map_prod, map_pow]

theorem polynomialMonomial_mass_le {K I : Type*}
    (a : K → MvPolynomial I ℝ) (m : K →₀ ℕ) {M : ℝ}
    (ha : ∀ k ∈ m.support, realPolynomialMass (a k) ≤ M) :
    realPolynomialMass (polynomialMonomial a m) ≤ M ^ (m.sum fun _ n => n) := by
  classical
  apply (realPolynomialMass_prod_le _ _).trans
  calc
    _ ≤ ∏ k ∈ m.support, M ^ m k := by
      apply Finset.prod_le_prod₀ (fun _ _ => realPolynomialMass_nonneg _)
      intro k hk
      exact (realPolynomialMass_pow_le _ _).trans
        (pow_le_pow_left₀ (realPolynomialMass_nonneg _) (ha k hk) _)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; rfl

theorem polynomialMonomial_totalDegree_le {K I : Type*}
    (a : K → MvPolynomial I ℝ) (m : K →₀ ℕ) {e : ℕ}
    (ha : ∀ k ∈ m.support, (a k).totalDegree ≤ e) :
    (polynomialMonomial a m).totalDegree ≤ (m.sum fun _ n => n) * e := by
  classical
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ k ∈ m.support, m k * e := Finset.sum_le_sum (fun k hk =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (ha k hk)))
    _ = _ := by rw [← Finset.sum_mul]; rfl

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

theorem realPolynomialMass_smul (c : ℝ) (P : MvPolynomial σ ℝ) :
    realPolynomialMass (c • P) = |c| * realPolynomialMass P := by
  classical
  by_cases hc : c = 0
  · simp [hc, realPolynomialMass_zero]
  · simp only [realPolynomialMass, support_smul_eq hc, coeff_smul,
      smul_eq_mul, abs_mul, Finset.mul_sum]

theorem realPolynomialMass_pderiv (i : σ) (P : MvPolynomial σ ℝ)
    {s : ℕ} (hP : P.totalDegree ≤ s) :
    realPolynomialMass (pderiv i P) ≤ s * realPolynomialMass P := by
  classical
  conv_lhs => rw [← P.support_sum_monomial_coeff, map_sum]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ a ∈ P.support, s * |P.coeff a| := by
      apply Finset.sum_le_sum
      intro a ha
      rw [pderiv_monomial, realPolynomialMass_monomial, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (a i : ℝ) from Nat.cast_nonneg _)]
      have h : (a i : ℝ) ≤ s := by
        exact_mod_cast (monomial_le_degreeOf i ha).trans ((degreeOf_le_totalDegree P i).trans hP)
      nlinarith [abs_nonneg (P.coeff a)]
    _ = _ := by rw [realPolynomialMass, Finset.mul_sum]

theorem polynomialDerivation_eq_sum [Fintype σ]
    (D : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ)) :
    D = ∑ i, D (X i) • pderiv i := by
  classical
  apply MvPolynomial.derivation_ext
  intro j
  change D (X j) = (Derivation.coeFnAddMonoidHom (∑ i, D (X i) • pderiv i)) (X j)
  rw [map_sum]
  simp [Derivation.coeFnAddMonoidHom_apply, pderiv_X, smul_eq_mul, Pi.single_apply]

theorem realPolynomialMass_derivation [Fintype σ]
    (D : Derivation ℝ (MvPolynomial σ ℝ) (MvPolynomial σ ℝ))
    {M : ℝ} (hM : 0 ≤ M) (hD : ∀ i, realPolynomialMass (D (X i)) ≤ M)
    {P : MvPolynomial σ ℝ} {s : ℕ} (hP : P.totalDegree ≤ s) :
    realPolynomialMass (D P) ≤ (Fintype.card σ * M * s) * realPolynomialMass P := by
  classical
  have he : D P = ∑ i, D (X i) * pderiv i P := by
    conv_lhs => rw [polynomialDerivation_eq_sum D]
    change (Derivation.coeFnAddMonoidHom (∑ i, D (X i) • pderiv i)) P = _
    rw [map_sum]
    simp [Derivation.coeFnAddMonoidHom_apply, smul_eq_mul]
  rw [he]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : σ, M * (s * realPolynomialMass P) := by
      apply Finset.sum_le_sum
      intro i _
      exact (realPolynomialMass_mul_le _ _).trans
        (mul_le_mul (hD i) (realPolynomialMass_pderiv i P hP)
          (realPolynomialMass_nonneg _) hM)
    _ = _ := by simp; ring

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem abs_aeval_le_mass_box {σ : Type*} (P : MvPolynomial σ ℝ) (x : σ → ℝ)
    {B : ℝ} {n : ℕ} (hB : 1 ≤ B) (hx : ∀ i, |x i| ≤ B) (hP : P.totalDegree ≤ n) :
    |aeval x P| ≤ realPolynomialMass P * B ^ n := by
  classical
  change |P.eval₂ (RingHom.id ℝ) x| ≤ _
  rw [eval₂_eq]
  calc
    _ ≤ ∑ a ∈ P.support, |P.coeff a * ∏ i ∈ a.support, x i ^ a i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ P.support, |P.coeff a| * B ^ n := by
      apply Finset.sum_le_sum
      intro a ha
      rw [abs_mul, Finset.abs_prod]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc
        _ = ∏ i ∈ a.support, |x i| ^ a i := by simp only [abs_pow]
        _ ≤ ∏ i ∈ a.support, B ^ a i :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hx i) _)
        _ = B ^ (a.sum fun _ m => m) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
        _ ≤ B ^ n := pow_le_pow_right₀ hB ((le_totalDegree ha).trans hP)
    _ = _ := by rw [← Finset.sum_mul]; rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PaddedBooleanFeatures
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def booleanFeature {α R : Type*} [DecidableEq α] [Zero R] [One R]
    (a : Option α) (t : Finset α) : R :=
  match a with
  | none => 1
  | some i => if i ∈ t then 1 else 0

theorem exists_padded_boolean_labels {α : Type*} [DecidableEq α]
    (s : Finset α) (h : ℕ) (hs : s.card ≤ h) :
    ∃ label : Fin h → Option α, ∀ a, (∃ i, label i = some a) ↔ a ∈ s := by
  classical
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let label : Fin h → Option α := fun i =>
    if hi : i.val < s.card then some (e.symm ⟨i.val, hi⟩).val else none
  refine ⟨label, ?_⟩
  intro a
  constructor
  · rintro ⟨i, hi⟩
    dsimp [label] at hi
    split_ifs at hi with hc
    · have ha := Option.some.inj hi
      exact ha ▸ (e.symm ⟨i.val, hc⟩).property
  · intro ha
    let j := e ⟨a, ha⟩
    let i : Fin h := ⟨j.val, lt_of_lt_of_le j.isLt hs⟩
    refine ⟨i, ?_⟩
    dsimp [label, i]
    rw [ite_eq_left j.isLt]
    change some (e.symm (e ⟨a, ha⟩)).val = some a
    simp

theorem booleanFeature_product {α ι R : Type*} [DecidableEq α] [Fintype ι] [CommMonoidWithZero R]
    (label : ι → Option α) (s : Finset α)
    (hlabel : ∀ a, (∃ i, label i = some a) ↔ a ∈ s) (t : Finset α) :
    (∏ i, (booleanFeature (label i) t : R)) = if s ⊆ t then 1 else 0 := by
  classical
  by_cases hst : s ⊆ t
  · rw [ite_eq_left hst]
    apply Finset.prod_eq_one
    intro i _
    cases hi : label i with
    | none => rfl
    | some a =>
      have ha := hst ((hlabel a).mp ⟨i, hi⟩)
      simp only [booleanFeature, ha, ite_true]
  · rw [ite_eq_right hst]
    obtain ⟨a, has, hat⟩ := Finset.not_subset.mp hst
    obtain ⟨i, hi⟩ := (hlabel a).mpr has
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [hi, booleanFeature, hat, ite_false]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.OperatorCoordinateBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem clm_norm_le_card_mul_of_basis {I E : Type*} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (A : (I → ℝ) →L[ℝ] E)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i, ‖A (Pi.single i 1)‖ ≤ M) :
    ‖A‖ ≤ Fintype.card I * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hsum : A x = ∑ i, (x i) • A (Pi.single i 1) := by
    calc
      A x = A (∑ i, Pi.single i (x i)) :=
        congrArg A (LinearMap.sum_single_apply (fun _ : I => ℝ) x).symm
      _ = ∑ i, A (Pi.single i (x i)) := map_sum A _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        have hs : Pi.single i (x i) = (x i) • (Pi.single i (1 : ℝ) : I → ℝ) := by
          rw [← Pi.single_smul]
          simp
        rw [hs, map_smul]
  rw [hsum]
  calc
    _ ≤ ∑ i, ‖(x i) • A (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, ‖x‖ * M := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm x i) (hA i) (norm_nonneg _) (norm_nonneg x)
    _ = _ := by simp [mul_comm, mul_left_comm, mul_assoc]

theorem clm_norm_le_card_mul_of_entries {I O : Type*}
    [Fintype I] [DecidableEq I] [Fintype O]
    (A : (I → ℝ) →L[ℝ] (O → ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i o, |A (Pi.single i 1) o| ≤ M) : ‖A‖ ≤ Fintype.card I * M := by
  apply clm_norm_le_card_mul_of_basis A hM
  intro i
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro o
  simpa only [Real.norm_eq_abs] using hA i o

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialAnalyticDerivative
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ContDiff

theorem mvPolynomial_contDiff_eval {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) : ContDiff ℝ ∞ (fun a : ι → ℝ => MvPolynomial.eval a p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using (contDiff_const (c := r))
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff
    simp only [ContinuousLinearMap.proj_apply] at h
    simp only [map_mul, MvPolynomial.eval_X]
    exact h

theorem mvPolynomial_hasDerivAt_update {ι : Type*} [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (j : ι) (a : ι → ℝ) :
    HasDerivAt (fun t => MvPolynomial.eval (Function.update a j t) p)
      (MvPolynomial.eval a (MvPolynomial.pderiv j p)) (a j) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero] using hasDerivAt_const (a j) r
  | add p q hp hq =>
    have h := HasDerivAt.add hp hq
    simp only [map_add]
    exact h
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      have h := hp.mul (hasDerivAt_id (a j))
      simp only [id_eq, Function.update_eq_self, mul_one] at h
      simp only [map_mul, MvPolynomial.eval_X, Function.update_self, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_self, map_add, mul_one]
      exact h
    · have h := hp.mul (hasDerivAt_const (a j) (a i))
      simp only [Function.update_eq_self, mul_zero, add_zero] at h
      simp only [map_mul, MvPolynomial.eval_X, Function.update_of_ne hi, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X_of_ne hi, mul_zero,
        add_zero]
      exact h

theorem mvPolynomial_fderiv_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : MvPolynomial ι ℝ) (a : ι → ℝ) (j : ι) :
    fderiv ℝ (fun x : ι → ℝ => MvPolynomial.eval x p) a (Pi.single j 1) =
      MvPolynomial.eval a (MvPolynomial.pderiv j p) := by
  have hupdate : HasDerivAt (fun t => Function.update a j t) (Pi.single j 1) (a j) := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = j
    · subst i
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id (a j)
    · simpa [Function.update_of_ne hi, Pi.single_eq_of_ne hi] using hasDerivAt_const (a j) (a i)
  have hp := (mvPolynomial_contDiff_eval p).differentiable (by norm_num)
  have hf : HasFDerivAt (fun x : ι → ℝ => MvPolynomial.eval x p)
      (fderiv ℝ (fun x : ι → ℝ => MvPolynomial.eval x p) a) (Function.update a j (a j)) := by
    rw [Function.update_eq_self]
    exact (hp a).hasFDerivAt
  have h := hf.comp_hasDerivAt (a j) hupdate
  simp only [Function.comp_def] at h
  exact h.unique (mvPolynomial_hasDerivAt_update p j a)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialCoordinateSlice
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def polynomialCoordinateSlice {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) : Polynomial ℝ :=
  (MvPolynomial.finSuccEquiv ℝ n p).map (MvPolynomial.eval x)

theorem polynomialCoordinateSlice_eval {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (y : ℝ) :
    (polynomialCoordinateSlice p x).eval y = MvPolynomial.eval (Fin.cons y x) p :=
  (MvPolynomial.eval_eq_eval_mv_eval' x y p).symm

theorem polynomialCoordinateSlice_coeff {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (x : Fin n → ℝ) (k : ℕ) :
    (polynomialCoordinateSlice p x).coeff k =
      MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ n p).coeff k) := by
  simp only [polynomialCoordinateSlice, Polynomial.coeff_map]

theorem polynomialCoordinateSlice_degree_le {n d : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hp : p.degreeOf 0 ≤ d) (x : Fin n → ℝ) :
    (polynomialCoordinateSlice p x).natDegree ≤ d := by
  apply (Polynomial.natDegree_map_le).trans
  exact (MvPolynomial.natDegree_finSuccEquiv p).le.trans hp

theorem polynomialCoordinateSlice_coefficient_degrees {n d : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hp : ∀ j, p.degreeOf j ≤ d) (k : ℕ) (j : Fin n) :
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff k).degreeOf j ≤ d :=
  (MvPolynomial.degreeOf_coeff_finSuccEquiv p j k).trans (hp j.succ)

theorem polynomialCoordinateSlice_selected_coefficient {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (m : Fin (n + 1) →₀ ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff (m 0)).coeff m.tail =
      p.coeff m := by
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]

theorem polynomialCoordinateSlice_measurable_eval {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    Measurable (fun z : (Fin n → ℝ) × ℝ => (polynomialCoordinateSlice p z.1).eval z.2) := by
  have hcons : Continuous (fun z : (Fin n → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ)) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_snd
    · exact (continuous_apply j).comp continuous_fst
  have h := (p.continuous_eval.comp hcons).measurable
  simp only [Function.comp_def] at h
  simpa only [polynomialCoordinateSlice_eval] using h

theorem polynomialCoordinateSlice_measurable_coeff {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (k : ℕ) :
    Measurable (fun x => (polynomialCoordinateSlice p x).coeff k) := by
  simpa only [polynomialCoordinateSlice_coeff] using
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff k).continuous_eval.measurable

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymmetricScalarSublevel
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Polynomial
open scoped ENNReal

noncomputable def symmetricScalarMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

instance symmetricScalarMeasure_probability : IsProbabilityMeasure symmetricScalarMeasure := by
  constructor
  norm_num [symmetricScalarMeasure, Measure.smul_apply, ENNReal.smul_def, Real.volume_Icc]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem symmetricScalarMeasure_sublevel (p : ℝ[X]) (u : ℝ) :
    symmetricScalarMeasure.real {x | |p.eval x| ≤ u} =
      (1 / 2 : ℝ) * volume.real (unitPolynomialSublevel p u) := by
  have hs : MeasurableSet {x | |p.eval x| ≤ u} := (isClosed_le p.continuous.abs continuous_const).measurableSet
  have heq : {x | |p.eval x| ≤ u} ∩ Set.Icc (-1 : ℝ) 1 = unitPolynomialSublevel p u := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, unitPolynomialSublevel, abs_le]
    tauto
  rw [symmetricScalarMeasure, measureReal_ennreal_smul_apply, measureReal_restrict_apply hs, heq]
  norm_num

theorem symmetricScalarMeasure_sublevel_bound (p : ℝ[X]) {d : ℕ} (hd : 0 < d)
    (hdeg : p.natDegree ≤ d) {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c)
    (k : ℕ) (hk : c ≤ |p.coeff k|) :
    symmetricScalarMeasure.real {x | |p.eval x| ≤ u} ≤
      univariateSublevelConstant d * (u / c) ^ ((d : ℝ)⁻¹) := by
  rw [symmetricScalarMeasure_sublevel]
  apply le_trans _ (unitPolynomialSublevel_rpow_bound p hd hdeg hu hc k hk)
  nlinarith [measureReal_nonneg (μ := volume) (s := unitPolynomialSublevel p u)]

theorem polynomial_family_sublevel_step {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (p : T → ℝ[X]) {d : ℕ} (hd : 0 < d)
    (hdeg : ∀ x, (p x).natDegree ≤ d)
    (hval : Measurable (fun z : T × ℝ => (p z.1).eval z.2))
    (k : ℕ) (hcoeff : Measurable (fun x => (p x).coeff k))
    {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 < τ) :
    (μ.prod symmetricScalarMeasure).real {z | |(p z.1).eval z.2| ≤ u} ≤
      μ.real {x | |(p x).coeff k| ≤ τ} +
        univariateSublevelConstant d * (u / τ) ^ ((d : ℝ)⁻¹) := by
  apply product_probability_le_bad_set_add μ symmetricScalarMeasure _
    (measurableSet_le (continuous_abs.measurable.comp hval) measurable_const) _
    (measurableSet_le (continuous_abs.measurable.comp hcoeff) measurable_const)
    (mul_nonneg (univariateSublevelConstant_pos d).le (Real.rpow_nonneg (div_nonneg hu hτ.le) _))
  intro x hx
  have hk : τ ≤ |(p x).coeff k| := (lt_of_not_ge hx).le
  exact symmetricScalarMeasure_sublevel_bound (p x) hd (hdeg x) hu hτ k hk

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.VectorPolynomialReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

abbrev VectorPolynomial (σ R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] :=
  MvPolynomial σ R ⊗[R] V

namespace VectorPolynomial

variable {σ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

noncomputable def coefficients : VectorPolynomial σ R V ≃ₗ[R] (σ →₀ ℕ) →₀ V := by
  classical
  exact TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials σ R)

noncomputable def monomial (α : σ →₀ ℕ) (v : V) : VectorPolynomial σ R V :=
  MvPolynomial.monomial α (1 : R) ⊗ₜ[R] v

@[simp] theorem coefficients_tmul (p : MvPolynomial σ R) (v : V) (α : σ →₀ ℕ) :
    coefficients (p ⊗ₜ[R] v) α = p.coeff α • v := by
  classical
  exact TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply _ _ _ _

@[simp] theorem coefficients_monomial (α : σ →₀ ℕ) (v : V) :
    coefficients (monomial (R := R) α v) = Finsupp.single α v := by
  classical
  ext β
  by_cases h : α = β
  · subst β
    simp [monomial]
  · simp [monomial, h, Ne.symm h]

@[simp] theorem coefficients_symm_single (α : σ →₀ ℕ) (v : V) :
    (coefficients (R := R)).symm (Finsupp.single α v) = monomial α v := by
  apply coefficients.injective
  simp

theorem sum_monomial_coefficients (p : VectorPolynomial σ R V) :
    (coefficients p).sum (fun α v => monomial (R := R) α v) = p := by
  classical
  exact (TensorProduct.equivFinsuppOfBasisLeft_symm_apply
    (MvPolynomial.basisMonomials σ R) (coefficients p)).symm.trans
      (coefficients.symm_apply_apply p)

noncomputable def map (f : V →ₗ[R] W) : VectorPolynomial σ R V →ₗ[R] VectorPolynomial σ R W :=
  f.lTensor (MvPolynomial σ R)

@[simp] theorem map_monomial (f : V →ₗ[R] W) (α : σ →₀ ℕ) (v : V) :
    map f (monomial α v) = monomial α (f v) := rfl

@[simp] theorem coefficients_map (f : V →ₗ[R] W) (p : VectorPolynomial σ R V)
    (α : σ →₀ ℕ) : coefficients (map f p) α = f (coefficients p α) := by
  induction p using TensorProduct.inductionOn with
  | tmul q v => simp [map]
  | add p q hp hq => simp [hp, hq]

def DegreeLE (w : σ → ℕ) (d : ℕ) (p : VectorPolynomial σ R V) : Prop :=
  ∀ α, d < Finsupp.weight w α → coefficients p α = 0

theorem degreeLE_iff (w : σ → ℕ) (d : ℕ) (p : VectorPolynomial σ R V) :
    DegreeLE w d p ↔ ∀ α ∈ (coefficients p).support, Finsupp.weight w α ≤ d := by
  classical
  simp only [DegreeLE, Finsupp.mem_support_iff]
  exact ⟨fun h α hα => le_of_not_gt (fun hd => hα (h α hd)),
    fun h α hd => Classical.byContradiction (fun hα => (not_le_of_gt hd) (h α hα))⟩

theorem DegreeLE.map {w : σ → ℕ} {d : ℕ} {p : VectorPolynomial σ R V}
    (hp : DegreeLE w d p) (f : V →ₗ[R] W) : DegreeLE w d (map f p) := by
  intro α hα
  rw [coefficients_map, hp α hα, f.map_zero]

theorem degreeLE_map_iff (w : σ → ℕ) (d : ℕ) (f : V →ₗ[R] W)
    (hf : Function.Injective f) (p : VectorPolynomial σ R V) :
    DegreeLE w d (map f p) ↔ DegreeLE w d p := by
  refine ⟨fun h α hα => hf ?_, fun h => h.map f⟩
  simpa only [coefficients_map, f.map_zero] using h α hα

noncomputable def eval (x : σ → R) : VectorPolynomial σ R V →ₗ[R] V :=
  (TensorProduct.lid R V).toLinearMap.comp
    ((MvPolynomial.aeval x).toLinearMap.rTensor V)

@[simp] theorem eval_tmul (x : σ → R) (q : MvPolynomial σ R) (v : V) :
    eval x (q ⊗ₜ[R] v) = MvPolynomial.aeval x q • v := rfl

@[simp] theorem eval_monomial (x : σ → R) (α : σ →₀ ℕ) (v : V) :
    eval x (monomial α v) = (α.prod fun i n => x i ^ n) • v := by
  simp [monomial, MvPolynomial.eval_monomial]

@[simp] theorem eval_map (x : σ → R) (f : V →ₗ[R] W) (p : VectorPolynomial σ R V) :
    eval x (map f p) = f (eval x p) := by
  induction p using TensorProduct.inductionOn with
  | tmul q v => simp [map]
  | add p q hp hq => simp [hp, hq]

end VectorPolynomial
end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

noncomputable def monomialScale {σ : Type*} (T : σ → ℝ) (α : σ →₀ ℕ) : ℝ :=
  α.prod (fun i n => T i ^ n)

@[simp] theorem monomialScale_zero {σ : Type*} (T : σ → ℝ) : monomialScale T 0 = 1 := by
  simp [monomialScale]

theorem monomialScale_pos {σ : Type*} (T : σ → ℝ) (hT : ∀ i, 0 < T i) (α : σ →₀ ℕ) :
    0 < monomialScale T α := by
  classical
  exact Finset.prod_pos (fun i _ => pow_pos (hT i) _)

theorem one_le_monomialScale {σ : Type*} (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i) (α : σ →₀ ℕ) :
    1 ≤ monomialScale T α := by
  classical
  exact Finset.one_le_prod₀ (fun index _ => one_le_pow₀ (hT index))

theorem le_monomialScale_of_ne_zero {σ : Type*} (T : σ → ℝ) {R : ℝ}
    (hR : 1 ≤ R) (hT : ∀ i, R ≤ T i) {α : σ →₀ ℕ} (hα : α ≠ 0) :
    R ≤ monomialScale T α := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra hn
    push Not at hn
    apply hα
    ext i
    exact hn i
  have hTi : 1 ≤ T i := hR.trans (hT i)
  have hp : T i ≤ T i ^ α i := by
    simpa only [pow_one] using pow_le_pow_right₀ hTi (Nat.one_le_iff_ne_zero.mpr hi)
  have hs : ({i} : Finset σ) ⊆ α.support :=
    Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hi)
  have hprod := Finset.prod_le_prod_of_subset_of_one_le₀ hs
    (fun index _ => pow_nonneg (zero_le_one.trans (hR.trans (hT index))) (α index))
    (fun index _ _ => one_le_pow₀ (hR.trans (hT index)))
  exact (hT i).trans (hp.trans (by
    simpa only [Finset.prod_singleton, monomialScale, Finsupp.prod] using hprod))

theorem monomialScale_add {σ : Type*} (T : σ → ℝ) (α β : σ →₀ ℕ) :
    monomialScale T (α + β) = monomialScale T α * monomialScale T β := by
  classical
  exact Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct BigOperators

variable {σ V : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def multiplyVariable (i : σ) :
    VectorPolynomial σ ℚ V →ₗ[ℚ] VectorPolynomial σ ℚ V :=
  (LinearMap.mulLeft ℚ (MvPolynomial.X i : MvPolynomial σ ℚ)).rTensor V

@[simp] theorem multiplyVariable_tmul (i : σ) (P : MvPolynomial σ ℚ) (v : V) :
    multiplyVariable i (P ⊗ₜ[ℚ] v) = (MvPolynomial.X i * P) ⊗ₜ[ℚ] v := rfl

theorem coefficients_multiplyVariable [DecidableEq σ] (i : σ)
    (P : VectorPolynomial σ ℚ V) (β : σ →₀ ℕ) :
    coefficients (multiplyVariable i P) β =
      if i ∈ β.support then coefficients P (β - Finsupp.single i 1) else 0 := by
  induction P using TensorProduct.inductionOn with
  | tmul p v =>
    rw [multiplyVariable_tmul, coefficients_tmul, MvPolynomial.coeff_X_mul', coefficients_tmul]
    split_ifs <;> simp
  | add P Q hP hQ =>
    simp only [map_add, Finsupp.add_apply, hP, hQ]
    split_ifs <;> simp

noncomputable def eulerSum [Fintype σ] :
    VectorPolynomial σ ℚ V →ₗ[ℚ] VectorPolynomial σ ℚ V :=
  ∑ i, (multiplyVariable i).comp ((MvPolynomial.pderiv i).toLinearMap.rTensor V)

theorem eulerSum_monomial [Fintype σ] (β : σ →₀ ℕ) (v : V) :
    eulerSum (monomial (R := ℚ) β v) =
      (Finsupp.weight (fun _ : σ => (1 : ℕ)) β : ℚ) • monomial β v := by
  have hdegree : β.degree = Finsupp.weight (fun _ : σ => (1 : ℕ)) β :=
    DFunLike.congr_fun Finsupp.degree_eq_weight_one β
  have h := (MvPolynomial.isHomogeneous_monomial (1 : ℚ) hdegree).sum_X_mul_pderiv
  simp only [eulerSum, LinearMap.sum_apply, LinearMap.comp_apply, monomial,
    LinearMap.rTensor_tmul, multiplyVariable_tmul]
  change (∑ i, (MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial β (1 : ℚ))) ⊗ₜ[ℚ] v) = _
  rw [← TensorProduct.sum_tmul, h]
  simp only [Nat.cast_smul_eq_nsmul, TensorProduct.smul_tmul']

theorem eulerSum_eq_degree_smul [Fintype σ] (d : ℕ) (P : VectorPolynomial σ ℚ V)
    (hP : ∀ β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d → coefficients P β = 0) :
    eulerSum P = (d : ℚ) • P := by
  classical
  conv_lhs => rw [← sum_monomial_coefficients P]
  conv_rhs => rw [← sum_monomial_coefficients P]
  simp only [Finsupp.sum, map_sum, eulerSum_monomial, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro β hβ
  have he : Finsupp.weight (fun _ : σ => (1 : ℕ)) β = d := by
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hβ) (hP β hn)
  rw [he]

noncomputable def reconstructDerivatives [Fintype σ] (d : ℕ) :
    (σ → VectorPolynomial σ ℚ V) →ₗ[ℚ] VectorPolynomial σ ℚ V :=
  (d : ℚ)⁻¹ • ∑ i, (multiplyVariable i).comp (LinearMap.proj i)

theorem reconstructDerivatives_apply [Fintype σ] (d : ℕ)
    (P : σ → VectorPolynomial σ ℚ V) :
    reconstructDerivatives d P = (d : ℚ)⁻¹ • ∑ i, multiplyVariable i (P i) := by
  simp only [reconstructDerivatives, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

theorem reconstructDerivatives_partial [Fintype σ] {d : ℕ} (hd : 0 < d)
    (P : VectorPolynomial σ ℚ V)
    (hP : ∀ β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d → coefficients P β = 0) :
    reconstructDerivatives d (fun i => (MvPolynomial.pderiv i).toLinearMap.rTensor V P) = P := by
  rw [reconstructDerivatives_apply]
  have he := eulerSum_eq_degree_smul d P hP
  simp only [eulerSum, LinearMap.sum_apply, LinearMap.comp_apply] at he
  rw [he, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_smul]

theorem coefficients_reconstructDerivatives [Fintype σ] [DecidableEq σ] (d : ℕ)
    (P : σ → VectorPolynomial σ ℚ V) (β : σ →₀ ℕ) :
    coefficients (reconstructDerivatives d P) β =
      (d : ℚ)⁻¹ • ∑ i, if i ∈ β.support then coefficients (P i) (β - Finsupp.single i 1) else 0 := by
  rw [reconstructDerivatives_apply]
  simp only [map_smul, Finsupp.smul_apply, map_sum, Finsupp.finsetSum_apply,
    coefficients_multiplyVariable]

theorem reconstructDerivatives_mem [Fintype σ] (W : Submodule ℚ V) (d : ℕ)
    (P : σ → VectorPolynomial σ ℚ V)
    (hP : ∀ i β, coefficients (P i) β ∈ W) :
    ∀ β, coefficients (reconstructDerivatives d P) β ∈ W := by
  classical
  intro β
  rw [coefficients_reconstructDerivatives]
  apply W.smul_mem
  apply W.sum_mem
  intro i _
  split_ifs
  · exact hP i _
  · exact W.zero_mem

theorem reconstructDerivatives_homogeneous [Fintype σ] {d : ℕ} (hd : 0 < d)
    (P : σ → VectorPolynomial σ ℚ V)
    (hP : ∀ i β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d - 1 → coefficients (P i) β = 0) :
    ∀ β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d →
      coefficients (reconstructDerivatives d P) β = 0 := by
  classical
  intro β hβ
  rw [coefficients_reconstructDerivatives]
  suffices (∑ i, if i ∈ β.support then coefficients (P i) (β - Finsupp.single i 1) else 0) = 0 by
    rw [this, smul_zero]
  apply Finset.sum_eq_zero
  intro i _
  split_ifs with hi
  · apply hP
    have hw := Finsupp.weight_sub_single_add (w := fun _ : σ => (1 : ℕ))
      (Finsupp.mem_support_iff.mp hi)
    omega
  · rfl

theorem homogeneous_derivative_split_mod [Fintype σ] (W : Submodule ℚ V)
    {d : ℕ} (hd : 0 < d) (P : VectorPolynomial σ ℚ V)
    (hP : ∀ β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d → coefficients P β = 0)
    (S R : σ → VectorPolynomial σ ℚ V)
    (hsplit : ∀ i β, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor V P - S i - R i) β ∈ W) :
    ∀ β, coefficients (P - reconstructDerivatives d S - reconstructDerivatives d R) β ∈ W := by
  let D : σ → VectorPolynomial σ ℚ V := fun i => (MvPolynomial.pderiv i).toLinearMap.rTensor V P
  have he : reconstructDerivatives d (D - S - R) =
      P - reconstructDerivatives d S - reconstructDerivatives d R := by
    rw [map_sub, map_sub, reconstructDerivatives_partial hd P hP]
  rw [← he]
  exact reconstructDerivatives_mem W d (D - S - R) hsplit

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped TensorProduct

variable {σ ι R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

noncomputable def coefficientTensorBasis (b : Basis ι R V) :
    Basis ((σ →₀ ℕ) × ι) R (VectorPolynomial σ R V) :=
  (MvPolynomial.basisMonomials σ R).tensorProduct b

@[simp] theorem coefficientTensorBasis_apply (b : Basis ι R V) (α : σ →₀ ℕ) (i : ι) :
    coefficientTensorBasis b (α, i) = monomial α (b i) := by
  simp [coefficientTensorBasis, monomial]

theorem coefficientTensorBasis_repr (b : Basis ι R V) (p : VectorPolynomial σ R V)
    (α : σ →₀ ℕ) (i : ι) :
    (coefficientTensorBasis b).repr p (α, i) = b.repr (coefficients p α) i := by
  induction p using TensorProduct.inductionOn with
  | tmul q v =>
      simp only [coefficientTensorBasis, Basis.tensorProduct_repr_tmul_apply, coefficients_tmul,
        map_smul, Finsupp.smul_apply, smul_eq_mul]
      change b.repr v i * q.coeff α = q.coeff α * b.repr v i
      exact mul_comm _ _
  | add p q hp hq =>
      simp only [map_add, Finsupp.add_apply, hp, hq]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {σ ι R S V : Type*} [CommRing R] [CommRing S] [AddCommGroup V] [Module R V]

noncomputable def coordinate (f : V →+ S) (p : VectorPolynomial σ R V) : MvPolynomial σ S :=
  (MvPolynomial.basisMonomials σ S).repr.symm ((coefficients p).mapRange f f.map_zero)

@[simp] theorem coeff_coordinate (f : V →+ S) (p : VectorPolynomial σ R V) (α : σ →₀ ℕ) :
    (coordinate f p).coeff α = f (coefficients p α) := by
  change ((MvPolynomial.basisMonomials σ S).repr
    ((MvPolynomial.basisMonomials σ S).repr.symm _)) α = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem coordinate_monomial (f : V →+ S) (α : σ →₀ ℕ) (v : V) :
    coordinate f (monomial (R := R) α v) = MvPolynomial.monomial α (f v) := by
  classical
  ext β
  by_cases h : α = β
  · subst β
    simp
  · simp [h, Ne.symm h]

@[simp] theorem coordinate_sum {κ : Type*} (f : V →+ S) (u : Finset κ)
    (p : κ → VectorPolynomial σ R V) :
    coordinate f (∑ i ∈ u, p i) = ∑ i ∈ u, coordinate f (p i) := by
  ext α
  simp only [coeff_coordinate, map_sum, Finsupp.finsetSum_apply, MvPolynomial.coeff_sum]

theorem scalar_weightedDegree_le_iff (w : σ → ℕ) (d : ℕ) (p : MvPolynomial σ S) :
    p.weightedTotalDegree w ≤ d ↔
      ∀ α, d < Finsupp.weight w α → p.coeff α = 0 := by
  classical
  simp only [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff,
    MvPolynomial.mem_support_iff]
  exact ⟨fun h α hd => Classical.byContradiction (fun hα => (not_le_of_gt hd) (h α hα)),
    fun h α hα => le_of_not_gt (fun hd => hα (h α hd))⟩

theorem degreeLE_iff_coordinates (w : σ → ℕ) (d : ℕ)
    (f : ι → V →+ S) (hsep : ∀ v, (∀ i, f i v = 0) → v = 0)
    (p : VectorPolynomial σ R V) :
    DegreeLE w d p ↔ ∀ i, (coordinate (f i) p).weightedTotalDegree w ≤ d := by
  simp only [scalar_weightedDegree_le_iff, coeff_coordinate]
  constructor
  · intro hp i α hα
    rw [hp α hα, map_zero]
  · intro hp α hα
    exact hsep _ (fun i => hp i α hα)

theorem degreeLE_iff_basis_coordinates [Module S V]
    (e : Module.Basis ι S V) (w : σ → ℕ) (d : ℕ) (p : VectorPolynomial σ R V) :
    DegreeLE w d p ↔
      ∀ i, (coordinate (e.coord i).toAddMonoidHom p).weightedTotalDegree w ≤ d := by
  apply degreeLE_iff_coordinates
  intro v hv
  apply e.repr.injective
  ext i
  have hi : (e.coord i) v = 0 := hv i
  simpa only [map_zero, Finsupp.zero_apply, Module.Basis.coord_apply] using hi

theorem degreeLE_one_iff_basis_totalDegree [Module S V]
    (e : Module.Basis ι S V) (d : ℕ) (p : VectorPolynomial σ R V) :
    DegreeLE (1 : σ → ℕ) d p ↔
      ∀ i, (coordinate (e.coord i).toAddMonoidHom p).totalDegree ≤ d := by
  simpa only [MvPolynomial.weightedTotalDegree_one] using
    degreeLE_iff_basis_coordinates e (1 : σ → ℕ) d p

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

variable {σ R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

noncomputable def pair (p : VectorPolynomial σ R V) (q : VectorPolynomial σ R W) :
    VectorPolynomial σ R (V × W) :=
  map (LinearMap.inl R V W) p + map (LinearMap.inr R V W) q

@[simp] theorem coefficients_pair (p : VectorPolynomial σ R V) (q : VectorPolynomial σ R W)
    (α : σ →₀ ℕ) : coefficients (pair p q) α = (coefficients p α, coefficients q α) := by
  simp [pair]

@[simp] theorem eval_pair (p : VectorPolynomial σ R V) (q : VectorPolynomial σ R W) (x : σ → R) :
    eval x (pair p q) = (eval x p, eval x q) := by
  simp [pair]

noncomputable def restrictCoefficients (P : Submodule R V) (p : VectorPolynomial σ R V)
    (hp : ∀ α, coefficients p α ∈ P) : VectorPolynomial σ R P :=
  coefficients.symm
    { support := (coefficients p).support
      toFun α := ⟨coefficients p α, hp α⟩
      mem_support_toFun := by intro α; simp }

@[simp] theorem coefficients_restrictCoefficients (P : Submodule R V) (p : VectorPolynomial σ R V)
    (hp : ∀ α, coefficients p α ∈ P) (α : σ →₀ ℕ) :
    (coefficients (restrictCoefficients P p hp) α : V) = coefficients p α := by
  simp only [restrictCoefficients, LinearEquiv.apply_symm_apply]
  rfl

@[simp] theorem map_restrictCoefficients (P : Submodule R V) (p : VectorPolynomial σ R V)
    (hp : ∀ α, coefficients p α ∈ P) : map P.subtype (restrictCoefficients P p hp) = p := by
  apply coefficients.injective
  ext α
  rw [coefficients_map]
  exact coefficients_restrictCoefficients P p hp α

theorem eval_restrictCoefficients (P : Submodule R V) (p : VectorPolynomial σ R V)
    (hp : ∀ α, coefficients p α ∈ P) (x : σ → R) :
    (eval (V := P) x (restrictCoefficients P p hp) : V) = eval x p := by
  change P.subtype (eval x (restrictCoefficients P p hp)) = _
  rw [← eval_map, map_restrictCoefficients]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {σ R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def coefficientSupport (S : Set (σ →₀ ℕ)) : Submodule R (VectorPolynomial σ R V) where
  carrier := {p | ∀ a, a ∉ S → coefficients p a = 0}
  zero_mem' := by simp
  add_mem' hp hq := by
    intro a ha
    simp only [map_add, Finsupp.add_apply, hp a ha, hq a ha, add_zero]
  smul_mem' c p hp := by
    intro a ha
    simp only [map_smul, Finsupp.smul_apply, hp a ha, smul_zero]

@[simp] theorem mem_coefficientSupport (S : Set (σ →₀ ℕ)) (p : VectorPolynomial σ R V) :
    p ∈ coefficientSupport S ↔ ∀ a, a ∉ S → coefficients p a = 0 := Iff.rfl

theorem coefficientSupport_mono {S T : Set (σ →₀ ℕ)} (hST : S ⊆ T) :
    coefficientSupport (R := R) (V := V) S ≤ coefficientSupport T := by
  intro p hp a ha
  exact hp a (fun h => ha (hST h))

theorem monomial_mem_coefficientSupport {S : Set (σ →₀ ℕ)} {a : σ →₀ ℕ}
    (ha : a ∈ S) (v : V) : monomial (R := R) a v ∈ coefficientSupport S := by
  classical
  intro b hb
  have hab : a ≠ b := by rintro rfl; exact hb ha
  simp [hab]

theorem coefficientSupport_inf (S T : Set (σ →₀ ℕ)) :
    coefficientSupport (R := R) (V := V) (S ∩ T) =
      coefficientSupport S ⊓ coefficientSupport T := by
  ext p
  constructor
  · intro hp
    exact ⟨coefficientSupport_mono Set.inter_subset_left hp,
      coefficientSupport_mono Set.inter_subset_right hp⟩
  · rintro ⟨hS, hT⟩ a ha
    by_cases h : a ∈ S
    · exact hT a (fun h' => ha ⟨h, h'⟩)
    · exact hS a h

@[simp] theorem coefficientSupport_empty :
    coefficientSupport (R := R) (V := V) (∅ : Set (σ →₀ ℕ)) = ⊥ := by
  apply bot_unique
  intro p hp
  apply coefficients.injective
  ext a
  exact hp a (Set.notMem_empty a)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {σ ι R S V : Type*} [CommRing R] [CommRing S]
  [AddCommGroup V] [Module R V]

noncomputable def ofScalar (f : S →+ V) (p : MvPolynomial σ S) : VectorPolynomial σ R V :=
  coefficients.symm (((MvPolynomial.basisMonomials σ S).repr p).mapRange f f.map_zero)

@[simp] theorem coefficients_ofScalar (f : S →+ V) (p : MvPolynomial σ S) (α : σ →₀ ℕ) :
    coefficients (ofScalar (R := R) f p) α = f (p.coeff α) := by
  simp only [ofScalar, LinearEquiv.apply_symm_apply, Finsupp.mapRange_apply]
  rfl

variable [Fintype ι] [Module S V]

noncomputable def ofCoordinates (e : Module.Basis ι S V) (p : ι → MvPolynomial σ S) :
    VectorPolynomial σ R V :=
  ∑ i, ofScalar ((LinearMap.id : S →ₗ[S] S).smulRight (e i)).toAddHom (p i)

theorem coefficients_ofCoordinates (e : Module.Basis ι S V)
    (p : ι → MvPolynomial σ S) (α : σ →₀ ℕ) :
    coefficients (ofCoordinates (R := R) e p) α = ∑ index, (p index).coeff α • e index := by
  simp [ofCoordinates]

@[simp] theorem coordinate_ofCoordinates (e : Module.Basis ι S V)
    (p : ι → MvPolynomial σ S) (i : ι) :
    coordinate (e.coord i).toAddMonoidHom (ofCoordinates (R := R) e p) = p i := by
  classical
  ext α
  rw [coeff_coordinate, coefficients_ofCoordinates]
  change e.coord i (∑ index, (p index).coeff α • e index) = _
  simp [Module.Basis.coord_apply, Finsupp.single_apply, mul_ite]

@[simp] theorem ofCoordinates_coordinate (e : Module.Basis ι S V)
    (p : VectorPolynomial σ R V) :
    ofCoordinates e (fun i => coordinate (e.coord i).toAddMonoidHom p) = p := by
  apply coefficients.injective
  ext α
  rw [coefficients_ofCoordinates]
  simp only [coeff_coordinate]
  change (∑ i, e.repr (coefficients p α) i • e i) = coefficients p α
  exact e.sum_repr _

noncomputable def coordinatesEquiv (e : Module.Basis ι S V) :
    VectorPolynomial σ R V ≃ (ι → MvPolynomial σ S) where
  toFun p i := coordinate (e.coord i).toAddMonoidHom p
  invFun := ofCoordinates e
  left_inv := ofCoordinates_coordinate e
  right_inv p := funext (coordinate_ofCoordinates e p)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MatrixSupInverse
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_det_abs_le_row_bounds (A : Matrix ι ι ℝ) (H : ι → ℝ)
    (hA : ∀ i j, |A i j| ≤ H i) :
    |A.det| ≤ (Fintype.card ι).factorial * ∏ i, H i := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ i, H i := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rw [← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one]
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      calc
        _ ≤ ∏ i, H (σ i) :=
          Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hA (σ i) i)
        _ = ∏ i, H i := Equiv.prod_comp σ H
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem matrix_det_abs_le_uniform_bound (A : Matrix ι ι ℝ) {H : ℝ}
    (hA : ∀ i j, |A i j| ≤ H) :
    |A.det| ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  simpa only [Finset.prod_const, Finset.card_univ] using
    matrix_det_abs_le_row_bounds A (fun _ => H) hA

theorem matrix_adjugate_entry_abs_le (A : Matrix ι ι ℝ) {H : ℝ}
    (hA : ∀ i j, |A i j| ≤ H) (i j : ι) :
    |A.adjugate i j| ≤ (Fintype.card ι).factorial * H ^ (Fintype.card ι - 1) := by
  rw [Matrix.adjugate_apply]
  let K : ι → ℝ := fun k => if k = j then 1 else H
  have hentry : ∀ k l, |(A.updateRow j (Pi.single i 1)) k l| ≤ K k := by
    intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self, K, ite_true, Pi.single_apply]
      split_ifs <;> norm_num
    · simpa only [Matrix.updateRow_ne hk, K, hk, ite_false] using hA k l
  have hprod : (∏ k, K k) = H ^ (Fintype.card ι - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ K (Finset.mem_univ j)]
    have hj : K j = 1 := by simp [K]
    rw [hj, one_mul]
    calc
      (∏ k ∈ Finset.univ.erase j, K k) = ∏ _k ∈ Finset.univ.erase j, H := by
        apply Finset.prod_congr rfl
        intro k hk
        simp only [K, Finset.ne_of_mem_erase hk, ite_false]
      _ = _ := by simp
  simpa only [hprod] using matrix_det_abs_le_row_bounds _ K hentry

theorem matrix_inverse_entry_abs_le (A : Matrix ι ι ℝ) {H κ : ℝ}
    (hA : ∀ i j, |A i j| ≤ H) (hκ : 0 < κ) (hdet : κ ≤ |A.det|)
    (i j : ι) :
    |A⁻¹ i j| ≤ ((Fintype.card ι).factorial * H ^ (Fintype.card ι - 1)) / κ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv]
  have hcof := matrix_adjugate_entry_abs_le A hA i j
  have hinv : |A.det|⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ hdet
  calc
    _ ≤ κ⁻¹ * ((Fintype.card ι).factorial * H ^ (Fintype.card ι - 1)) :=
      mul_le_mul hinv hcof (abs_nonneg _) (inv_nonneg.mpr hκ.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def matrixSupCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : (κ → ℝ) →L[ℝ] (ι → ℝ) :=
  A.mulVecLin.toContinuousLinearMap

theorem matrixSupCLM_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : κ → ℝ) : matrixSupCLM A x = A.mulVec x := rfl

theorem matrixSupCLM_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {H : ℝ} (hH : 0 ≤ H) (hA : ∀ i j, |A i j| ≤ H) :
    ‖matrixSupCLM A‖ ≤ Fintype.card κ * H := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, A i j * x j‖ ≤ _
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ, H * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hx : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
      exact mul_le_mul (hA i j) hx (abs_nonneg _) hH
    _ = _ := by simp [mul_assoc]

theorem matrixSupCLM_mul {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ) :
    matrixSupCLM (A * B) = (matrixSupCLM A).comp (matrixSupCLM B) := by
  ext x i
  change ((A * B).mulVec x) i = (A.mulVec (B.mulVec x)) i
  rw [Matrix.mulVec_mulVec]

theorem matrixSupCLM_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixSupCLM (1 : Matrix ι ι ℝ) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
  ext x i
  change ((1 : Matrix ι ι ℝ).mulVec x) i = x i
  simp

theorem matrixSupCLM_inverse_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) :
    (matrixSupCLM A).IsInvertible ∧ (matrixSupCLM A).inverse = matrixSupCLM A⁻¹ := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hright : (matrixSupCLM A).comp (matrixSupCLM A⁻¹) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
    rw [← matrixSupCLM_mul, A.mul_nonsing_inv hunit, matrixSupCLM_one]
  have hleft : (matrixSupCLM A⁻¹).comp (matrixSupCLM A) = ContinuousLinearMap.id ℝ (ι → ℝ) := by
    rw [← matrixSupCLM_mul, A.nonsing_inv_mul hunit, matrixSupCLM_one]
  exact ⟨ContinuousLinearMap.IsInvertible.of_inverse hright hleft,
    ContinuousLinearMap.inverse_eq hright hleft⟩

theorem matrixSupCLM_inverse_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {H κ : ℝ} (hH : 0 ≤ H) (hA : ∀ i j, |A i j| ≤ H)
    (hκ : 0 < κ) (hdet : κ ≤ |A.det|) :
    (matrixSupCLM A).IsInvertible ∧
      ‖(matrixSupCLM A).inverse‖ ≤
        Fintype.card ι * (((Fintype.card ι).factorial * H ^ (Fintype.card ι - 1)) / κ) := by
  have hne : A.det ≠ 0 := abs_pos.mp (hκ.trans_le hdet)
  obtain ⟨hinv, heq⟩ := matrixSupCLM_inverse_spec A hne
  refine ⟨hinv, ?_⟩
  rw [heq]
  exact matrixSupCLM_norm_le A⁻¹ (by positivity) (matrix_inverse_entry_abs_le A hA hκ hdet)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SublevelThresholdBalance
noncomputable section
namespace OAI

section

namespace Erdos3

theorem sublevel_threshold_balance (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    ∃ τ : ℝ, 0 < τ ∧
      (τ / c) ^ (((n * d : ℕ) : ℝ)⁻¹) =
        (u / c) ^ ((((n + 1) * d : ℕ) : ℝ)⁻¹) ∧
      (u / τ) ^ ((d : ℝ)⁻¹) =
        (u / c) ^ ((((n + 1) * d : ℕ) : ℝ)⁻¹) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let x : ℝ := u / c
  let a : ℝ := (n : ℝ) / (n + 1)
  have hx : 0 < x := div_pos hu hc
  let τ : ℝ := c * x ^ a
  have hτ : 0 < τ := mul_pos hc (Real.rpow_pos_of_pos hx _)
  have hratio : τ / c = x ^ a := by dsimp [τ]; field_simp
  have hexp : a * (((n * d : ℕ) : ℝ)⁻¹) = ((((n + 1) * d : ℕ) : ℝ)⁻¹) := by
    dsimp [a]
    push_cast
    field_simp
  have hexp' : (1 - a) * (d : ℝ)⁻¹ = ((((n + 1) * d : ℕ) : ℝ)⁻¹) := by
    dsimp [a]
    push_cast
    field_simp
    ring
  have hquot : u / τ = x ^ (1 - a) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    dsimp [τ, x]
    field_simp
  refine ⟨τ, hτ, ?_, ?_⟩
  · rw [hratio, ← Real.rpow_mul hx.le, hexp]
  · rw [hquot, ← Real.rpow_mul hx.le, hexp']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDeterminantDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem polynomial_det_degreeOf_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial κ ℝ)) (j : κ) (e : ℕ)
    (hM : ∀ a b, (M a b).degreeOf j ≤ e) :
    M.det.degreeOf j ≤ Fintype.card ι * e := by
  classical
  rw [Matrix.det_apply']
  apply (MvPolynomial.degreeOf_sum_le j Finset.univ _).trans
  apply Finset.sup_le
  intro σ _
  have hsign : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial κ ℝ)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
  rw [hsign]
  apply (MvPolynomial.degreeOf_C_mul_le _ j _).trans
  apply (MvPolynomial.degreeOf_prod_le j Finset.univ _).trans
  calc
    _ ≤ ∑ _a : ι, e := Finset.sum_le_sum (fun a _ => hM (σ a) a)
    _ = _ := by simp

theorem polynomial_det_value_abs_lower {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial κ ℝ)) (x : κ → ℝ) (a : ι → ℝ)
    (hdiag : M.map (MvPolynomial.eval x) = Matrix.diagonal a)
    {c : ℝ} (hc : 0 ≤ c) (ha : ∀ i, c ≤ |a i|) :
    c ^ Fintype.card ι ≤ |MvPolynomial.eval x M.det| := by
  rw [(MvPolynomial.eval x).map_det]
  change c ^ Fintype.card ι ≤ |(M.map (MvPolynomial.eval x)).det|
  rw [hdiag, Matrix.det_diagonal, Finset.abs_prod]
  calc
    c ^ Fintype.card ι = ∏ _i : ι, c := by simp
    _ ≤ ∏ i : ι, |a i| := Finset.prod_le_prod₀ (fun _ _ => hc) (fun index _ => ha index)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDeterminantDerivativeBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem pderiv_prod_zero {α ι : Type*} (j : α) (s : Finset ι)
    (p : ι → MvPolynomial α ℝ) (hp : ∀ i ∈ s, MvPolynomial.pderiv j (p i) = 0) :
    MvPolynomial.pderiv j (∏ i ∈ s, p i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, hp i (Finset.mem_insert_self i s),
      ih (fun k hk => hp k (Finset.mem_insert_of_mem hk))]
    simp

theorem pderiv_prod_one_active {α ι : Type*} [DecidableEq ι] (j : α) (s : Finset ι)
    (p : ι → MvPolynomial α ℝ) (i : ι) (hi : i ∈ s)
    (hp : ∀ k ∈ s.erase i, MvPolynomial.pderiv j (p k) = 0) :
    MvPolynomial.pderiv j (∏ k ∈ s, p k) =
      MvPolynomial.pderiv j (p i) * ∏ k ∈ s.erase i, p k := by
  rw [← Finset.mul_prod_erase s p hi, MvPolynomial.pderiv_mul, pderiv_prod_zero j _ p hp]
  simp

theorem pderiv_booleanCoefficient {α ι : Type*} [DecidableEq α]
    (j : ι) (f : Finset α → MvPolynomial ι ℝ) (s : Finset α) :
    MvPolynomial.pderiv j (booleanCoefficient f s) =
      booleanCoefficient (fun t => MvPolynomial.pderiv j (f t)) s := by
  classical
  unfold booleanCoefficient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hc : (-1 : MvPolynomial ι ℝ) ^ (s \ t).card =
      MvPolynomial.C ((-1 : ℝ) ^ (s \ t).card) := by simp
  rw [hc, MvPolynomial.pderiv_C_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev BlockParameter (B F α : Type*) := B × F × Option α

noncomputable def booleanAffinePolynomial {B F α : Type*} [Fintype α] [DecidableEq α]
    (b : B) (v : F) (t : Finset α) : MvPolynomial (BlockParameter B F α) ℝ :=
  ∑ r : Option α, MvPolynomial.C (booleanFeature r t : ℝ) * MvPolynomial.X (b, v, r)

def blockSpecialization {B F α : Type*} [DecidableEq α]
    (label : B → F → Option α) (z : BlockParameter B F α) : ℝ :=
  if z.2.2 = label z.1 z.2.1 then 1 else 0

theorem booleanAffinePolynomial_eval {B F α : Type*} [Fintype α] [DecidableEq α]
    (a : BlockParameter B F α → ℝ) (b : B) (v : F) (t : Finset α) :
    MvPolynomial.eval a (booleanAffinePolynomial b v t) =
      ∑ r : Option α, (booleanFeature r t : ℝ) * a (b, v, r) := by
  simp only [booleanAffinePolynomial, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

theorem blockSpecialization_abs_le_one {B F α : Type*} [DecidableEq α]
    (label : B → F → Option α) (z : BlockParameter B F α) : |blockSpecialization label z| ≤ 1 := by
  unfold blockSpecialization
  split_ifs <;> norm_num

theorem booleanAffinePolynomial_specialization {B F α : Type*} [Fintype α] [DecidableEq α]
    (label : B → F → Option α) (b : B) (v : F) (t : Finset α) :
    MvPolynomial.eval (blockSpecialization label) (booleanAffinePolynomial b v t) =
      (booleanFeature (label b v) t : ℝ) := by
  classical
  simp only [booleanAffinePolynomial, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    blockSpecialization, mul_ite, mul_one, mul_zero]
  simp

theorem booleanAffinePolynomial_pderiv {B F α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq B] [DecidableEq F]
    (b b₀ : B) (v v₀ : F) (r : Option α) (t : Finset α) :
    MvPolynomial.pderiv (b₀, v₀, r) (booleanAffinePolynomial b v t) =
      if b = b₀ ∧ v = v₀ then MvPolynomial.C (booleanFeature r t : ℝ) else 0 := by
  classical
  simp only [booleanAffinePolynomial, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X,
    Pi.single_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero]
  by_cases hb : b = b₀ <;> by_cases hv : v = v₀
  · subst b
    subst v
    simp
  · simp [hb, hv]
  · simp [hb, hv]
  · simp [hb, hv]

theorem booleanAffinePolynomial_degreeOf_le {B F α : Type*} [Fintype α] [DecidableEq α]
    (b : B) (v : F) (t : Finset α) (j : BlockParameter B F α) :
    (booleanAffinePolynomial b v t).degreeOf j ≤ 1 := by
  classical
  unfold booleanAffinePolynomial
  apply (MvPolynomial.degreeOf_sum_le j Finset.univ _).trans
  apply Finset.sup_le
  intro r _
  apply (MvPolynomial.degreeOf_C_mul_le _ j _).trans
  simp only [MvPolynomial.degreeOf_X]
  split_ifs <;> omega

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mvPolynomial_prod_eval_abs_le {I K : Type*} (s : Finset K)
    (p : K → MvPolynomial I ℝ) (a : I → ℝ) {L : ℝ}
    (hp : ∀ k ∈ s, |MvPolynomial.eval a (p k)| ≤ L) :
    |MvPolynomial.eval a (∏ k ∈ s, p k)| ≤ L ^ s.card := by
  rw [map_prod, Finset.abs_prod]
  calc
    _ ≤ ∏ _k ∈ s, L := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hp
    _ = _ := by simp

theorem mvPolynomial_prod_pderiv_eval_abs_le_of_bound {I K : Type*} (s : Finset K)
    (p : K → MvPolynomial I ℝ) (j : I) (a : I → ℝ) {L D : ℝ}
    (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hp : ∀ k ∈ s, |MvPolynomial.eval a (p k)| ≤ L)
    (hd : ∀ k ∈ s, |MvPolynomial.eval a (MvPolynomial.pderiv j (p k))| ≤ D) :
    |MvPolynomial.eval a (MvPolynomial.pderiv j (∏ k ∈ s, p k))| ≤
      s.card * D * L ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    have hps : ∀ k ∈ s, |MvPolynomial.eval a (p k)| ≤ L :=
      fun k hk => hp k (Finset.mem_insert_of_mem hk)
    have hds : ∀ k ∈ s, |MvPolynomial.eval a (MvPolynomial.pderiv j (p k))| ≤ D :=
      fun k hk => hd k (Finset.mem_insert_of_mem hk)
    have hprod := mvPolynomial_prod_eval_abs_le s p a hps
    have hder := ih hps hds
    rw [Finset.prod_insert hi, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
    calc
      _ ≤ |MvPolynomial.eval a (MvPolynomial.pderiv j (p i))| *
          |MvPolynomial.eval a (∏ k ∈ s, p k)| +
          |MvPolynomial.eval a (p i)| * |MvPolynomial.eval a (MvPolynomial.pderiv j (∏ k ∈ s, p k))| :=
        (abs_add_le _ _).trans_eq (by simp only [abs_mul])
      _ ≤ D * L ^ s.card + L * (s.card * D * L ^ s.card) :=
        add_le_add (mul_le_mul (hd i (Finset.mem_insert_self i s)) hprod (abs_nonneg _) hD)
          (mul_le_mul (hp i (Finset.mem_insert_self i s)) hder (abs_nonneg _) hL0)
      _ ≤ L * (D * L ^ s.card) + L * (s.card * D * L ^ s.card) := by
        apply add_le_add _ le_rfl
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hL (mul_nonneg hD (pow_nonneg hL0 _))
      _ = _ := by rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, pow_succ]; ring

theorem mvPolynomial_prod_pderiv_eval_abs_le {I K : Type*} (s : Finset K)
    (p : K → MvPolynomial I ℝ) (j : I) (a : I → ℝ) {L : ℝ} (hL : 1 ≤ L)
    (hp : ∀ k ∈ s, |MvPolynomial.eval a (p k)| ≤ L)
    (hd : ∀ k ∈ s, |MvPolynomial.eval a (MvPolynomial.pderiv j (p k))| ≤ 1) :
    |MvPolynomial.eval a (MvPolynomial.pderiv j (∏ k ∈ s, p k))| ≤ s.card * L ^ s.card := by
  have h := mvPolynomial_prod_pderiv_eval_abs_le_of_bound s p j a hL zero_le_one hp hd
  simpa only [mul_one] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem polynomial_det_pderiv_eval_abs_le {I O : Type*} [Fintype O] [DecidableEq O]
    (M : Matrix O O (MvPolynomial I ℝ)) (a : I → ℝ) (j : I) {L D : ℝ}
    (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hM : ∀ row col, |MvPolynomial.eval a (M row col)| ≤ L)
    (hd : ∀ row col, |MvPolynomial.eval a (MvPolynomial.pderiv j (M row col))| ≤ D) :
    |MvPolynomial.eval a (MvPolynomial.pderiv j M.det)| ≤
      (Fintype.card O).factorial * (Fintype.card O * D * L ^ Fintype.card O) := by
  classical
  rw [Matrix.det_apply', map_sum, map_sum]
  calc
    _ ≤ ∑ σ : Equiv.Perm O, |MvPolynomial.eval a (MvPolynomial.pderiv j
        (((Equiv.Perm.sign σ : ℤ) : MvPolynomial I ℝ) * ∏ i, M (σ i) i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm O, Fintype.card O * D * L ^ Fintype.card O := by
      apply Finset.sum_le_sum
      intro σ _
      have hsign : (((Equiv.Perm.sign σ : ℤ) : MvPolynomial I ℝ)) =
          MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) := by simp
      rw [hsign, MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.eval_C, abs_mul,
        ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one, one_mul]
      simpa only [Finset.card_univ] using mvPolynomial_prod_pderiv_eval_abs_le_of_bound
        Finset.univ (fun i => M (σ i) i) j a hL hD
        (fun i _ => hM (σ i) i) (fun i _ => hd (σ i) i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

theorem polynomial_det_eval_function {I O : Type*} [Fintype O] [DecidableEq O]
    (M : Matrix O O (MvPolynomial I ℝ)) :
    (fun a => (M.map (MvPolynomial.eval a)).det) = (fun a => MvPolynomial.eval a M.det) := by
  funext a
  have h := (MvPolynomial.eval a).map_det M
  simp only [RingHom.mapMatrix_apply] at h
  exact h.symm

theorem polynomial_det_fderiv_norm_le {I O : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (M : Matrix O O (MvPolynomial I ℝ)) (a : I → ℝ) {L D : ℝ}
    (hL : 1 ≤ L) (hD : 0 ≤ D)
    (hM : ∀ row col, |MvPolynomial.eval a (M row col)| ≤ L)
    (hd : ∀ row col j, |MvPolynomial.eval a (MvPolynomial.pderiv j (M row col))| ≤ D) :
    ‖fderiv ℝ (fun x => (M.map (MvPolynomial.eval x)).det) a‖ ≤
      Fintype.card I * ((Fintype.card O).factorial *
        (Fintype.card O * D * L ^ Fintype.card O)) := by
  rw [polynomial_det_eval_function]
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  apply clm_norm_le_card_mul_of_basis _ (by positivity)
  intro j
  rw [mvPolynomial_fderiv_coordinate, Real.norm_eq_abs]
  exact polynomial_det_pderiv_eval_abs_le M a j hL hD hM (fun row col => hd row col j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SymmetricCubeMeasure
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def symmetricCubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => symmetricScalarMeasure)

instance symmetricCubeMeasure_probability (n : ℕ) : IsProbabilityMeasure (symmetricCubeMeasure n) := by
  unfold symmetricCubeMeasure
  infer_instance

theorem symmetricCubeMeasure_zero : symmetricCubeMeasure 0 = Measure.dirac 0 :=
  Measure.pi_of_empty _ _

theorem symmetricCubeMeasure_cons (n : ℕ) :
    MeasurePreserving (fun z : (Fin n → ℝ) × ℝ => (Fin.cons z.2 z.1 : Fin (n + 1) → ℝ))
      ((symmetricCubeMeasure n).prod symmetricScalarMeasure) (symmetricCubeMeasure (n + 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he : MeasurePreserving e (symmetricCubeMeasure (n + 1))
      (symmetricScalarMeasure.prod (symmetricCubeMeasure n)) :=
    measurePreserving_piFinSuccAbove (fun _ => symmetricScalarMeasure) 0
  have h := (MeasurePreserving.symm e he).comp
    (Measure.measurePreserving_swap (μ := symmetricCubeMeasure n) (ν := symmetricScalarMeasure))
  convert h using 1
  funext z
  simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.cons z.2 z.1 = @Fin.insertNth n (fun _ => ℝ) 0 z.2 z.1
  exact (Fin.insertNth_zero' _ _).symm

theorem symmetricCubeMeasure_sublevel_succ {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (u : ℝ) :
    (symmetricCubeMeasure (n + 1)).real {x | |MvPolynomial.eval x p| ≤ u} =
      ((symmetricCubeMeasure n).prod symmetricScalarMeasure).real
        {z | |(polynomialCoordinateSlice p z.1).eval z.2| ≤ u} := by
  have hs : MeasurableSet {x | |MvPolynomial.eval x p| ≤ u} :=
    (isClosed_le p.continuous_eval.abs continuous_const).measurableSet
  have h := (symmetricCubeMeasure_cons n).measureReal_preimage hs.nullMeasurableSet
  simpa only [Set.preimage_ofPred_eq, polynomialCoordinateSlice_eval] using h.symm

theorem symmetricCubeMeasure_sublevel_step {n d : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hd : 0 < d) (hp : p.degreeOf 0 ≤ d)
    (k : ℕ) {u τ : ℝ} (hu : 0 ≤ u) (hτ : 0 < τ) :
    (symmetricCubeMeasure (n + 1)).real {x | |MvPolynomial.eval x p| ≤ u} ≤
      (symmetricCubeMeasure n).real
        {x | |MvPolynomial.eval x ((MvPolynomial.finSuccEquiv ℝ n p).coeff k)| ≤ τ} +
      univariateSublevelConstant d * (u / τ) ^ ((d : ℝ)⁻¹) := by
  rw [symmetricCubeMeasure_sublevel_succ]
  have h := polynomial_family_sublevel_step (symmetricCubeMeasure n) (polynomialCoordinateSlice p)
    hd (polynomialCoordinateSlice_degree_le p hp) (polynomialCoordinateSlice_measurable_eval p)
    k (polynomialCoordinateSlice_measurable_coeff p k) hu hτ
  simpa only [polynomialCoordinateSlice_coeff] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDilation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def dilateMvPolynomial {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ) : MvPolynomial ι ℝ :=
  ∑ m ∈ p.support, MvPolynomial.monomial m
    (p.coeff m * ∏ i ∈ m.support, R ^ m i)

theorem dilateMvPolynomial_coeff {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :
    (dilateMvPolynomial R p).coeff m =
      p.coeff m * ∏ i ∈ m.support, R ^ m i := by
  classical
  rw [dilateMvPolynomial, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [MvPolynomial.notMem_support_iff.mp h, zero_mul]

theorem dilateMvPolynomial_support_subset {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ) :
    (dilateMvPolynomial R p).support ⊆ p.support := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, dilateMvPolynomial_coeff] at hm
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)

theorem dilateMvPolynomial_degree_le {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ)
    (i : ι) {d : ℕ} (hp : p.degreeOf i ≤ d) : (dilateMvPolynomial R p).degreeOf i ≤ d := by
  rw [MvPolynomial.degreeOf_le_iff] at hp ⊢
  exact fun m hm => hp m (dilateMvPolynomial_support_subset R p hm)

theorem dilateMvPolynomial_eval {ι : Type*} (R : ℝ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (dilateMvPolynomial R p) = MvPolynomial.eval (R • x) p := by
  classical
  rw [dilateMvPolynomial, MvPolynomial.eval_sum, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

theorem dilateMvPolynomial_coeff_abs_le {ι : Type*} {R : ℝ} (hR : 1 ≤ R)
    (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) :
    |p.coeff m| ≤ |(dilateMvPolynomial R p).coeff m| := by
  have hw : 1 ≤ ∏ i ∈ m.support, R ^ m i := by
    calc
      1 = ∏ _i ∈ m.support, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ m.support, R ^ m i := Finset.prod_le_prod₀ (fun _ _ => zero_le_one)
        (fun index _ => one_le_pow₀ hR)
  rw [dilateMvPolynomial_coeff, abs_mul, abs_of_nonneg (zero_le_one.trans hw)]
  exact le_mul_of_one_le_right (abs_nonneg _) hw

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialValueCoefficient
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem mvPolynomial_eval_abs_le_sum_coeff {ι : Type*}
    (p : MvPolynomial ι ℝ) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    |MvPolynomial.eval x p| ≤ ∑ m ∈ p.support, |p.coeff m| := by
  classical
  rw [MvPolynomial.eval_eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m _
  rw [abs_mul, Finset.abs_prod]
  have hprod : (∏ i ∈ m.support, |x i ^ m i|) ≤ 1 := by
    apply Finset.prod_le_one₀
    · exact fun _ _ => abs_nonneg _
    · intro i _
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hx i)
  exact mul_le_of_le_one_right (abs_nonneg _) hprod

theorem mvPolynomial_support_card_le {N d : ℕ}
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ i, p.degreeOf i ≤ d) :
    p.support.card ≤ (d + 1) ^ N := by
  classical
  let f : p.support → (Fin N → Fin (d + 1)) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_iff.mp (hp i)) m.val m.property)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun hab i)
  have h := Fintype.card_le_of_injective f hf
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using h

theorem exists_coefficient_of_unit_box_value {N d : ℕ}
    (p : MvPolynomial (Fin N) ℝ) (hp : ∀ i, p.degreeOf i ≤ d)
    (x : Fin N → ℝ) (hx : ∀ i, |x i| ≤ 1) {v : ℝ} (hv : 0 < v)
    (hval : v ≤ |MvPolynomial.eval x p|) :
    ∃ m : Fin N →₀ ℕ, v / (d + 1 : ℝ) ^ N ≤ |p.coeff m| := by
  classical
  have hp0 : p ≠ 0 := by
    intro h
    simp only [h, map_zero, abs_zero] at hval
    linarith
  obtain ⟨m, _hm, hmax⟩ := p.support.exists_max_image
    (fun monomial => |p.coeff monomial|) (MvPolynomial.support_nonempty.mpr hp0)
  refine ⟨m, (div_le_iff₀ (by positivity : 0 < (d + 1 : ℝ) ^ N)).mpr ?_⟩
  have hcard : (p.support.card : ℝ) ≤ (d + 1 : ℝ) ^ N := by
    exact_mod_cast mvPolynomial_support_card_le p hp
  calc
    v ≤ |MvPolynomial.eval x p| := hval
    _ ≤ ∑ monomial ∈ p.support, |p.coeff monomial| := mvPolynomial_eval_abs_le_sum_coeff p x hx
    _ ≤ ∑ _monomial ∈ p.support, |p.coeff m| := Finset.sum_le_sum hmax
    _ = (p.support.card : ℝ) * |p.coeff m| := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d + 1 : ℝ) ^ N * |p.coeff m| :=
      mul_le_mul_of_nonneg_right hcard (abs_nonneg _)
    _ = _ := mul_comm _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MixedWeightedPolynomialRename
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped Pointwise

variable {σ R : Type*} [CommRing R]

noncomputable def polynomialTranslate (h : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  MvPolynomial.aeval (fun i => X i + C (h i))

@[simp] theorem polynomialTranslate_X (h : σ → R) (i : σ) :
    polynomialTranslate h (X i) = X i + C (h i) := by simp [polynomialTranslate]

@[simp] theorem polynomialTranslate_C (h : σ → R) (r : R) :
    polynomialTranslate h (C r) = C r := by simp [polynomialTranslate]

noncomputable def weightedSupportLE (w : σ → ℕ) (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictSupport R {α | Finsupp.weight w α ≤ d}

noncomputable def weightedSupportLT (w : σ → ℕ) (d : ℕ) : Submodule R (MvPolynomial σ R) :=
  MvPolynomial.restrictSupport R {α | Finsupp.weight w α < d}

theorem weightedSupportLE_monomial (w : σ → ℕ) (α : σ →₀ ℕ) (r : R) :
    monomial α r ∈ weightedSupportLE w (Finsupp.weight w α) := by
  apply (monomial_mem_restrictSupport R).mpr
  left
  change Finsupp.weight w α ≤ Finsupp.weight w α
  exact le_rfl

theorem weightedSupportLE_mul {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (hq : q ∈ weightedSupportLE w e) :
    p * q ∈ weightedSupportLE w (d + e) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hα)
  exact (map_add (Finsupp.weight w) β γ).trans_le (Nat.add_le_add (hp hβ) (hq hγ))

theorem weightedSupportLT_mul_LE {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLT w d) (hq : q ∈ weightedSupportLE w e) :
    p * q ∈ weightedSupportLT w (d + e) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hα)
  exact (map_add (Finsupp.weight w) β γ).trans_lt (Nat.add_lt_add_of_lt_of_le (hp hβ) (hq hγ))

theorem weightedSupportLE_mul_LT {w : σ → ℕ} {d e : ℕ} {p q : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (hq : q ∈ weightedSupportLT w e) :
    p * q ∈ weightedSupportLT w (d + e) := by
  rw [mul_comm, Nat.add_comm]
  exact weightedSupportLT_mul_LE hq hp

private theorem translation_bounds_mul (h : σ → R) (w : σ → ℕ)
    (p q : MvPolynomial σ R) (d e : ℕ)
    (hp : p ∈ weightedSupportLE w d)
    (htp : polynomialTranslate h p ∈ weightedSupportLE w d)
    (htq : polynomialTranslate h q ∈ weightedSupportLE w e)
    (hdp : polynomialTranslate h p - p ∈ weightedSupportLT w d)
    (hdq : polynomialTranslate h q - q ∈ weightedSupportLT w e) :
    polynomialTranslate h (p * q) ∈ weightedSupportLE w (d + e) ∧
      polynomialTranslate h (p * q) - p * q ∈ weightedSupportLT w (d + e) := by
  refine ⟨by rw [map_mul]; exact weightedSupportLE_mul htp htq, ?_⟩
  rw [map_mul, show polynomialTranslate h p * polynomialTranslate h q - p * q =
    (polynomialTranslate h p - p) * polynomialTranslate h q + p * (polynomialTranslate h q - q) by ring]
  exact (weightedSupportLT w (d + e)).add_mem (weightedSupportLT_mul_LE hdp htq)
    (weightedSupportLE_mul_LT hp hdq)

theorem polynomialTranslate_monomial_bounds (h : σ → R) (w : σ → ℕ)
    (hw : ∀ i, 0 < w i) (α : σ →₀ ℕ) :
    polynomialTranslate h (monomial α 1) ∈ weightedSupportLE w (Finsupp.weight w α) ∧
      polynomialTranslate h (monomial α 1) - monomial α 1 ∈
        weightedSupportLT w (Finsupp.weight w α) := by
  classical
  have hX (i : σ) : polynomialTranslate h (X i) ∈ weightedSupportLE w (w i) ∧
      polynomialTranslate h (X i) - X i ∈ weightedSupportLT w (w i) := by
    have hi : (X i : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
      simpa only [X, Finsupp.weight_single, one_smul] using weightedSupportLE_monomial w (Finsupp.single i 1) (1 : R)
    have hc : (C (h i) : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
      exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simp))
    refine ⟨by rw [polynomialTranslate_X]; exact (weightedSupportLE w _).add_mem hi hc, ?_⟩
    rw [polynomialTranslate_X, add_sub_cancel_left]
    exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simpa using hw i))
  have hsingle (i : σ) (n : ℕ) :
      polynomialTranslate h (monomial (Finsupp.single i n) 1) ∈ weightedSupportLE w (n * w i) ∧
      polynomialTranslate h (monomial (Finsupp.single i n) 1) - monomial (Finsupp.single i n) 1 ∈
        weightedSupportLT w (n * w i) := by
    induction n with
    | zero =>
      rw [Finsupp.single_zero, zero_mul]
      change polynomialTranslate h 1 ∈ weightedSupportLE w 0 ∧
        polynomialTranslate h 1 - 1 ∈ weightedSupportLT w 0
      rw [map_one, sub_self]
      exact ⟨by simpa using weightedSupportLE_monomial w (0 : σ →₀ ℕ) (1 : R), Submodule.zero_mem _⟩
    | succ n ih =>
      have hp := weightedSupportLE_monomial w (Finsupp.single i n) (1 : R)
      simp only [Finsupp.weight_single, smul_eq_mul] at hp
      have hh := translation_bounds_mul h w (monomial (Finsupp.single i n) 1) (X i)
        (n * w i) (w i) hp ih.1 (hX i).1 ih.2 (hX i).2
      simpa only [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add, Nat.succ_mul] using hh
  induction α using Finsupp.induction with
  | zero =>
    change polynomialTranslate h 1 ∈ weightedSupportLE w 0 ∧
      polynomialTranslate h 1 - 1 ∈ weightedSupportLT w 0
    rw [map_one, sub_self]
    exact ⟨by simpa using weightedSupportLE_monomial w (0 : σ →₀ ℕ) (1 : R), Submodule.zero_mem _⟩
  | @single_add i n α hi hn ih =>
    have hp := weightedSupportLE_monomial w (Finsupp.single i n) (1 : R)
    have hh := translation_bounds_mul h w (monomial (Finsupp.single i n) 1) (monomial α 1)
      (Finsupp.weight w (Finsupp.single i n)) (Finsupp.weight w α) hp
      (by simpa only [Finsupp.weight_single, smul_eq_mul] using (hsingle i n).1) ih.1
      (by simpa only [Finsupp.weight_single, smul_eq_mul] using (hsingle i n).2) ih.2
    simpa only [monomial_mul_monomial, one_mul, map_add] using hh

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Pointwise

variable {σ : Type*}

noncomputable def polynomialDegreeGap (k d : ℕ) : Submodule ℚ (MvPolynomial σ ℚ) :=
  MvPolynomial.restrictSupport ℚ {α | Finsupp.weight (fun _ => 1) α + k ≤ d}

theorem polynomialDegreeGap_monomial (α : σ →₀ ℕ) (c : ℚ) :
    monomial α c ∈ polynomialDegreeGap 0 (Finsupp.weight (fun _ => 1) α) :=
  (monomial_mem_restrictSupport ℚ).mpr (Or.inl (by simp))

theorem polynomialDegreeGap_mul {i j d e : ℕ} {p q : MvPolynomial σ ℚ}
    (hp : p ∈ polynomialDegreeGap i d) (hq : q ∈ polynomialDegreeGap j e) :
    p * q ∈ polynomialDegreeGap (i + j) (d + e) := by
  classical
  intro α hα
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hα)
  have hb := hp hβ
  have hc := hq hγ
  change Finsupp.weight (fun _ : σ => 1) β + i ≤ d at hb
  change Finsupp.weight (fun _ : σ => 1) γ + j ≤ e at hc
  change Finsupp.weight (fun _ : σ => 1) (β + γ) + (i + j) ≤ d + e
  rw [map_add]
  omega

theorem polynomialDegreeGap_pderiv {k d : ℕ} {p : MvPolynomial σ ℚ}
    (hp : p ∈ polynomialDegreeGap k d) (i : σ) :
    MvPolynomial.pderiv i p ∈ polynomialDegreeGap (k + 1) d := by
  classical
  intro α hα
  change α ∈ (MvPolynomial.pderiv i p).support at hα
  have hn : p.coeff (α + Finsupp.single i 1) ≠ 0 := by
    intro hz
    have hc : (MvPolynomial.pderiv i p).coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
    rw [MvPolynomial.coeff_pderiv, hz, zero_mul] at hc
    exact hc rfl
  have hh := hp (MvPolynomial.mem_support_iff.mpr hn)
  change Finsupp.weight (fun _ : σ => 1) (α + Finsupp.single i 1) + k ≤ d at hh
  simp only [map_add, Finsupp.weight_single, one_smul] at hh
  change Finsupp.weight (fun _ : σ => 1) α + (k + 1) ≤ d
  omega

noncomputable def scalarDirectionalDerivative [Fintype σ] (h : σ → ℚ) :
    Derivation ℚ (MvPolynomial σ ℚ) (MvPolynomial σ ℚ) :=
  ∑ i, h i • MvPolynomial.pderiv i

theorem scalarDirectionalDerivative_apply [Fintype σ] (h : σ → ℚ) (p : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative h p = ∑ i, h i • MvPolynomial.pderiv i p := by
  change (Derivation.coeFnAddMonoidHom (∑ i, h i • MvPolynomial.pderiv i)) p = _
  rw [map_sum]
  simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply]

@[simp] theorem scalarDirectionalDerivative_C [Fintype σ] (h : σ → ℚ) (c : ℚ) :
    scalarDirectionalDerivative h (C c) = 0 := MvPolynomial.derivation_C _ _

@[simp] theorem scalarDirectionalDerivative_X [Fintype σ] (h : σ → ℚ) (j : σ) :
    scalarDirectionalDerivative h (X j) = C (h j) := by
  classical
  simp [scalarDirectionalDerivative_apply, MvPolynomial.pderiv_X, Pi.single_apply, MvPolynomial.C_eq_smul_one]

theorem scalarDirectionalDerivative_mul [Fintype σ] (h : σ → ℚ) (p q : MvPolynomial σ ℚ) :
    scalarDirectionalDerivative h (p * q) = scalarDirectionalDerivative h p * q +
      p * scalarDirectionalDerivative h q := by
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem polynomialDegreeGap_directionalDerivative [Fintype σ] (h : σ → ℚ)
    {k d : ℕ} {p : MvPolynomial σ ℚ} (hp : p ∈ polynomialDegreeGap k d) :
    scalarDirectionalDerivative h p ∈ polynomialDegreeGap (k + 1) d := by
  rw [scalarDirectionalDerivative_apply]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (polynomialDegreeGap_pderiv hp i))

theorem polynomialDegreeGap_translate_monomial (h : σ → ℚ) (α : σ →₀ ℕ) :
    polynomialTranslate h (monomial α 1) ∈ polynomialDegreeGap 0 (Finsupp.weight (fun _ => 1) α) := by
  intro β hβ
  simpa only [Nat.add_zero] using
    (polynomialTranslate_monomial_bounds h (fun _ => 1) (by simp) α).1 hβ

theorem polynomialDegreeGap_translate_sub_monomial (h : σ → ℚ) (α : σ →₀ ℕ) :
    polynomialTranslate h (monomial α 1) - monomial α 1 ∈
      polynomialDegreeGap 1 (Finsupp.weight (fun _ => 1) α) := by
  intro β hβ
  exact Nat.succ_le_of_lt ((polynomialTranslate_monomial_bounds h (fun _ => 1) (by simp) α).2 hβ)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ R S : Type*} [CommRing R] [CommRing S]

theorem eval₂_eq_of_weightedSupport (φ : R →+* S)
    {w : σ → ℕ} {d : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ weightedSupportLE w d) (x y : σ → S)
    (hxy : ∀ i, w i ≤ d → x i = y i) :
    eval₂ φ x P = eval₂ φ y P := by
  apply MvPolynomial.eval₂_congr φ x y
  intro i α hi hα
  exact hxy i ((Finsupp.le_weight_of_ne_zero' w
    (Finsupp.mem_support_iff.mp hi)).trans (hP (MvPolynomial.mem_support_iff.mpr hα)))

theorem aeval_eq_of_weightedSupportLE [Algebra R S]
    {w : σ → ℕ} {d : ℕ} {P : MvPolynomial σ R}
    (hP : P ∈ weightedSupportLE w d) (x y : σ → S)
    (hxy : ∀ i, w i ≤ d → x i = y i) : aeval x P = aeval y P :=
  eval₂_eq_of_weightedSupport (algebraMap R S) hP x y hxy

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

theorem weightedSupportLE_mono {w : σ → ℕ} {d e : ℕ} {p : MvPolynomial σ R}
    (hde : d ≤ e) (hp : p ∈ weightedSupportLE w d) : p ∈ weightedSupportLE w e :=
  fun _ h => (hp h).trans hde

theorem weightedSupportLE_C (w : σ → ℕ) (d : ℕ) (r : R) :
    C r ∈ weightedSupportLE w d := by
  exact (monomial_mem_restrictSupport R).mpr (Or.inl (by simp))

theorem weightedSupportLE_X (w : σ → ℕ) (i : σ) :
    (X i : MvPolynomial σ R) ∈ weightedSupportLE w (w i) := by
  simpa only [X, Finsupp.weight_single, one_smul] using
    weightedSupportLE_monomial w (Finsupp.single i 1) (1 : R)

theorem weightedSupportLE_pow {w : σ → ℕ} {d : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ weightedSupportLE w d) (n : ℕ) :
    p ^ n ∈ weightedSupportLE w (n * d) := by
  induction n with
  | zero => simpa using weightedSupportLE_C w 0 (1 : R)
  | succ n ih =>
    simpa only [pow_succ, Nat.succ_mul] using weightedSupportLE_mul ih hp

theorem weightedSupportLE_prod {ι : Type*} (s : Finset ι) (w : σ → ℕ)
    (f : ι → MvPolynomial σ R) (d : ι → ℕ)
    (hf : ∀ i ∈ s, f i ∈ weightedSupportLE w (d i)) :
    (∏ i ∈ s, f i) ∈ weightedSupportLE w (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedSupportLE_C w 0 (1 : R)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact weightedSupportLE_mul (hf i (Finset.mem_insert_self _ _))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem weightedSupportLE_aeval_monomial (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    (α : σ →₀ ℕ) (r : R) :
    aeval (R := R) f (monomial α r) ∈ weightedSupportLE v (Finsupp.weight w α) := by
  classical
  rw [aeval_monomial]
  have hprod := weightedSupportLE_prod α.support v (fun i => f i ^ α i)
    (fun i => α i * w i) (fun i _ => weightedSupportLE_pow (hf i) (α i))
  have hweight : (∑ i ∈ α.support, α i * w i) = Finsupp.weight w α := by
    simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Nat.cast_id]
  rw [hweight] at hprod
  simpa only [zero_add, MvPolynomial.algebraMap_eq, Finsupp.prod] using
    weightedSupportLE_mul (weightedSupportLE_C v 0 r) hprod

theorem weightedSupportLE_aeval (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, f i ∈ weightedSupportLE v (w i))
    {p : MvPolynomial σ R} {d : ℕ} (hp : p ∈ weightedSupportLE w d) :
    aeval (R := R) f p ∈ weightedSupportLE v d := by
  classical
  rw [← p.support_sum_monomial_coeff, map_sum]
  apply (weightedSupportLE v d).sum_mem
  intro α hα
  exact weightedSupportLE_mono (hp hα) (weightedSupportLE_aeval_monomial w v f hf α _)

theorem mem_weightedSupportLE_iff (w : σ → ℕ) (d : ℕ) (p : MvPolynomial σ R) :
    p ∈ weightedSupportLE w d ↔ p.weightedTotalDegree w ≤ d := by
  classical
  change (∀ α ∈ p.support, Finsupp.weight w α ≤ d) ↔ _
  simp only [weightedTotalDegree, Finset.sup_le_iff]

theorem weightedTotalDegree_aeval_le (w : σ → ℕ) (v : τ → ℕ)
    (f : σ → MvPolynomial τ R) (hf : ∀ i, (f i).weightedTotalDegree v ≤ w i)
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.weightedTotalDegree w ≤ d) :
    (aeval (R := R) f p).weightedTotalDegree v ≤ d := by
  apply (mem_weightedSupportLE_iff v d _).mp
  apply weightedSupportLE_aeval w v f
  · intro i
    exact (mem_weightedSupportLE_iff v (w i) _).mpr (hf i)
  · exact (mem_weightedSupportLE_iff w d _).mpr hp

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*} [Fintype σ]

noncomputable def scalarTaylorRemainder (h : σ → ℚ) :
    MvPolynomial σ ℚ →ₗ[ℚ] MvPolynomial σ ℚ :=
  (polynomialTranslate h).toLinearMap - LinearMap.id - (scalarDirectionalDerivative h).toLinearMap

theorem scalarTaylorRemainder_apply (h : σ → ℚ) (p : MvPolynomial σ ℚ) :
    scalarTaylorRemainder h p = polynomialTranslate h p - p - scalarDirectionalDerivative h p := rfl

@[simp] theorem scalarTaylorRemainder_C (h : σ → ℚ) (c : ℚ) :
    scalarTaylorRemainder h (C c) = 0 := by
  rw [scalarTaylorRemainder_apply, polynomialTranslate_C, scalarDirectionalDerivative_C, sub_self, sub_zero]

@[simp] theorem scalarTaylorRemainder_X (h : σ → ℚ) (i : σ) :
    scalarTaylorRemainder h (X i) = 0 := by
  rw [scalarTaylorRemainder_apply, polynomialTranslate_X, scalarDirectionalDerivative_X]
  ring

theorem scalarTaylorRemainder_mul (h : σ → ℚ) (p q : MvPolynomial σ ℚ) :
    scalarTaylorRemainder h (p * q) =
      scalarTaylorRemainder h p * polynomialTranslate h q +
        scalarDirectionalDerivative h p * (polynomialTranslate h q - q) +
        p * scalarTaylorRemainder h q := by
  simp only [scalarTaylorRemainder_apply, map_mul, scalarDirectionalDerivative_mul]
  ring

private theorem remainder_monomial_add (h : σ → ℚ) (α β : σ →₀ ℕ)
    (hα : scalarTaylorRemainder h (monomial α 1) ∈
      polynomialDegreeGap 2 (Finsupp.weight (fun _ => 1) α))
    (hβ : scalarTaylorRemainder h (monomial β 1) ∈
      polynomialDegreeGap 2 (Finsupp.weight (fun _ => 1) β)) :
    scalarTaylorRemainder h (monomial (α + β) 1) ∈
      polynomialDegreeGap 2 (Finsupp.weight (fun _ => 1) (α + β)) := by
  rw [map_add]
  have he : (monomial (α + β) 1 : MvPolynomial σ ℚ) = monomial α 1 * monomial β 1 := by simp
  rw [he, scalarTaylorRemainder_mul]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact polynomialDegreeGap_mul (i := 2) (j := 0) hα (polynomialDegreeGap_translate_monomial h β)
    · exact polynomialDegreeGap_mul (i := 1) (j := 1)
        (polynomialDegreeGap_directionalDerivative h (k := 0) (polynomialDegreeGap_monomial α 1))
        (polynomialDegreeGap_translate_sub_monomial h β)
  · exact polynomialDegreeGap_mul (i := 0) (j := 2) (polynomialDegreeGap_monomial α 1) hβ

theorem scalarTaylorRemainder_monomial (h : σ → ℚ) (α : σ →₀ ℕ) :
    scalarTaylorRemainder h (monomial α 1) ∈
      polynomialDegreeGap 2 (Finsupp.weight (fun _ => 1) α) := by
  classical
  have hz : scalarTaylorRemainder h (monomial (0 : σ →₀ ℕ) 1) = 0 :=
    scalarTaylorRemainder_C h 1
  have hsingle (i : σ) (n : ℕ) : scalarTaylorRemainder h (monomial (Finsupp.single i n) 1) ∈
      polynomialDegreeGap 2 (Finsupp.weight (fun _ => 1) (Finsupp.single i n)) := by
    induction n with
    | zero => rw [Finsupp.single_zero, hz]; exact Submodule.zero_mem _
    | succ n ih =>
      rw [show Finsupp.single i (n + 1) = Finsupp.single i n + Finsupp.single i 1 from Finsupp.single_add _ _ _]
      apply remainder_monomial_add h _ _ ih
      change scalarTaylorRemainder h (X i) ∈ _
      rw [scalarTaylorRemainder_X]
      exact Submodule.zero_mem _
  induction α using Finsupp.induction with
  | zero => rw [hz]; exact Submodule.zero_mem _
  | @single_add i n α _ _ ih => exact remainder_monomial_add h _ _ (hsingle i n) ih

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

noncomputable def polynomialTranslationPath (x : σ → ℚ) :
    MvPolynomial σ ℚ →ₐ[ℚ] Polynomial (MvPolynomial σ ℚ) :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (X i) - Polynomial.C (C (x i)) * Polynomial.X

@[simp] theorem polynomialTranslationPath_C (x : σ → ℚ) (c : ℚ) :
    polynomialTranslationPath x (C c) = Polynomial.C (C c) := by
  simp [polynomialTranslationPath]

@[simp] theorem polynomialTranslationPath_X (x : σ → ℚ) (i : σ) :
    polynomialTranslationPath x (X i) =
      Polynomial.C (X i) - Polynomial.C (C (x i)) * Polynomial.X := by
  simp [polynomialTranslationPath]

theorem polynomialTranslationPath_eval (x : σ → ℚ) (t : ℚ)
    (V : MvPolynomial σ ℚ) :
    (polynomialTranslationPath x V).eval (C t) =
      polynomialTranslate (fun i => -(t * x i)) V := by
  induction V using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, polynomialTranslationPath_X,
      Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, polynomialTranslate_X]
    congr 1
    simp only [map_neg, map_mul]
    ring

@[simp] theorem polynomialTranslate_zero (V : MvPolynomial σ ℚ) :
    polynomialTranslate (0 : σ → ℚ) V = V := by
  induction V using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp]

@[simp] theorem polynomialTranslationPath_eval_zero (x : σ → ℚ)
    (V : MvPolynomial σ ℚ) :
    (polynomialTranslationPath x V).eval 0 = V := by
  have h := polynomialTranslationPath_eval x 0 V
  simp only [map_zero, zero_mul, neg_zero] at h
  exact h.trans (polynomialTranslate_zero V)

theorem polynomialTranslationPath_derivative [Fintype σ] (x : σ → ℚ)
    (V : MvPolynomial σ ℚ) :
    (polynomialTranslationPath x V).derivative =
      -polynomialTranslationPath x (scalarDirectionalDerivative x V) := by
  induction V using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, neg_add_rev]
    abel
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.derivative_mul, hp,
      polynomialTranslationPath_X, Polynomial.derivative_sub, Polynomial.derivative_C,
      Polynomial.derivative_X, zero_sub, scalarDirectionalDerivative_mul,
      scalarDirectionalDerivative_X, map_add, polynomialTranslationPath_C]
    ring

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ τ R : Type*} [CommRing R]

def lowestSlotWeight (h : ℕ) : σ ⊕ τ → ℕ := Sum.elim (fun _ => 1) (fun _ => h)

theorem exponent_eq_single_of_lowest_slot {h : ℕ} (hh : 0 < h)
    {α : (σ ⊕ τ) →₀ ℕ}
    (hα : Finsupp.weight (lowestSlotWeight h) α ≤ h)
    {j : τ} (hj : α (Sum.inr j) ≠ 0) : α = Finsupp.single (Sum.inr j) 1 := by
  classical
  have hw := Finsupp.weight_sub_single_add (w := lowestSlotWeight (σ := σ) (τ := τ) h) hj
  have hz : Finsupp.weight (lowestSlotWeight h) (α - Finsupp.single (Sum.inr j) 1) = 0 := by
    change _ + h = _ at hw
    omega
  have hzero : α - Finsupp.single (Sum.inr j) 1 = 0 := by
    ext v
    have hv : lowestSlotWeight (σ := σ) (τ := τ) h v ≠ 0 := by
      cases v <;> simp [lowestSlotWeight, hh.ne']
    have hle := Finsupp.le_weight (lowestSlotWeight h) hv (α - Finsupp.single (Sum.inr j) 1)
    rw [hz] at hle
    exact Nat.eq_zero_of_le_zero hle
  have heq := Finsupp.sub_add_single_one_cancel hj
  rw [hzero, zero_add] at heq
  exact heq.symm

def SlotAffine [Fintype τ] (h : ℕ) (p : MvPolynomial (σ ⊕ τ) R) : Prop :=
  ∃ (C₀ : MvPolynomial σ R) (m : τ → R),
    C₀ ∈ weightedSupportLE (fun _ : σ => 1) h ∧
    ∀ (t : σ → R) (x : τ → R),
      aeval (Sum.elim t x) p = aeval t C₀ + ∑ j, m j * x j

namespace SlotAffine

variable [Fintype τ] {h : ℕ}

theorem zero : SlotAffine (σ := σ) (τ := τ) (R := R) h 0 := by
  refine ⟨0, 0, (weightedSupportLE _ _).zero_mem, ?_⟩
  intro t x
  simp

theorem add {p q : MvPolynomial (σ ⊕ τ) R}
    (hp : SlotAffine h p) (hq : SlotAffine h q) : SlotAffine h (p + q) := by
  obtain ⟨Cp, mp, hCp, heqp⟩ := hp
  obtain ⟨Cq, mq, hCq, heqq⟩ := hq
  refine ⟨Cp + Cq, mp + mq, (weightedSupportLE _ _).add_mem hCp hCq, ?_⟩
  intro t x
  simp only [map_add, heqp, heqq, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  abel

theorem of_monomial {α : (σ ⊕ τ) →₀ ℕ} (c : R) (hh : 0 < h)
    (hα : Finsupp.weight (lowestSlotWeight h) α ≤ h) :
    SlotAffine h (monomial α c) := by
  classical
  by_cases hslots : ∀ j : τ, α (Sum.inr j) = 0
  · let C₀ : MvPolynomial σ R :=
      aeval (Sum.elim X (fun _ : τ => 0)) (monomial α c)
    have hC : C₀ ∈ weightedSupportLE (fun _ : σ => 1) h := by
      apply weightedSupportLE_aeval (lowestSlotWeight h) (fun _ : σ => 1)
      · intro v
        cases v with
        | inl a => exact weightedSupportLE_X _ a
        | inr j => exact (weightedSupportLE _ _).zero_mem
      · exact weightedSupportLE_mono hα (weightedSupportLE_monomial _ _ _)
    refine ⟨C₀, 0, hC, ?_⟩
    intro t x
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, C₀,
      MvPolynomial.comp_aeval_apply]
    simp only [aeval_monomial]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    cases v with
    | inl a => simp
    | inr j => simp [hslots j]
  · push Not at hslots
    obtain ⟨j, hj⟩ := hslots
    rw [exponent_eq_single_of_lowest_slot hh hα hj]
    refine ⟨0, Pi.single j c, (weightedSupportLE _ _).zero_mem, ?_⟩
    intro t x
    simp [aeval_monomial, Pi.single_apply]

end SlotAffine

theorem slotAffine_of_weightedSupport [Fintype τ] {h : ℕ} (hh : 0 < h)
    {p : MvPolynomial (σ ⊕ τ) R}
    (hp : p ∈ weightedSupportLE (lowestSlotWeight h) h) : SlotAffine h p := by
  classical
  have hsum (s : Finset ((σ ⊕ τ) →₀ ℕ))
      (hs : ∀ α ∈ s, Finsupp.weight (lowestSlotWeight h) α ≤ h) :
      SlotAffine h (∑ α ∈ s, monomial α (p.coeff α)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (SlotAffine.zero (σ := σ) (τ := τ) (R := R) (h := h))
    | @insert α s hnot ih =>
      rw [Finset.sum_insert hnot]
      exact (SlotAffine.of_monomial _ hh (hs α (Finset.mem_insert_self _ _))).add
        (ih (fun β hβ => hs β (Finset.mem_insert_of_mem hβ)))
  simpa only [p.support_sum_monomial_coeff] using hsum p.support hp

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B R : Type*} [CommRing R]

theorem weightedSupportLE_rename_inl_ring (v : U → ℕ) (w : B → ℕ)
    {d : ℕ} {P : MvPolynomial U R} (hP : P ∈ weightedSupportLE v d) :
    rename (Sum.inl : U → U ⊕ B) P ∈ weightedSupportLE (Sum.elim v w) d := by
  rw [rename_eq_aeval]
  apply weightedSupportLE_aeval _ _ _ _ hP
  intro i
  exact weightedSupportLE_X (Sum.elim v w) (Sum.inl i)

theorem weightedSupportLE_rename_inr_ring (v : U → ℕ) (w : B → ℕ)
    {d : ℕ} {P : MvPolynomial B R} (hP : P ∈ weightedSupportLE w d) :
    rename (Sum.inr : B → U ⊕ B) P ∈ weightedSupportLE (Sum.elim v w) d := by
  rw [rename_eq_aeval]
  apply weightedSupportLE_aeval _ _ _ _ hP
  intro i
  exact weightedSupportLE_X (Sum.elim v w) (Sum.inr i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.BooleanProductSampler
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {B F α : Type*} [Fintype B] [Fintype F] [Fintype α]
  [DecidableEq B] [DecidableEq F] [DecidableEq α]

noncomputable def booleanBlockPolynomial (b : B) (t : Finset α) :
    MvPolynomial (BlockParameter B F α) ℝ :=
  ∏ v : F, booleanAffinePolynomial b v t

noncomputable def booleanSamplerPolynomial (c : B → ℝ) (s : Finset α) :
    MvPolynomial (BlockParameter B F α) ℝ :=
  booleanCoefficient (fun t => ∑ b : B, MvPolynomial.C (c b) * booleanBlockPolynomial b t) s

noncomputable def booleanSelectedColumn (c : B → ℝ) (b : B) (v : F) (r : Option α) (s : Finset α) :
    MvPolynomial (BlockParameter B F α) ℝ :=
  MvPolynomial.C (c b) * booleanCoefficient
    (fun t => MvPolynomial.C (booleanFeature r t : ℝ) *
      ∏ k ∈ Finset.univ.erase v, booleanAffinePolynomial b k t) s

omit [Fintype B] in
theorem booleanBlockPolynomial_pderiv (b b₀ : B) (v₀ : F) (r : Option α) (t : Finset α) :
    MvPolynomial.pderiv (b₀, v₀, r) (booleanBlockPolynomial (F := F) b t) =
      if b = b₀ then MvPolynomial.C (booleanFeature r t : ℝ) *
        ∏ k ∈ Finset.univ.erase v₀, booleanAffinePolynomial b k t else 0 := by
  by_cases hb : b = b₀
  · subst b
    rw [ite_eq_left rfl, booleanBlockPolynomial, pderiv_prod_one_active
      (b₀, v₀, r) Finset.univ (fun k => booleanAffinePolynomial b₀ k t) v₀ (Finset.mem_univ _)]
    · simp only [booleanAffinePolynomial_pderiv, and_self, ite_true]
    · intro k hk
      simp only [booleanAffinePolynomial_pderiv, true_and]
      exact ite_eq_right (Finset.ne_of_mem_erase hk)
  · rw [ite_eq_right hb, booleanBlockPolynomial]
    apply pderiv_prod_zero
    intro k _
    simp only [booleanAffinePolynomial_pderiv, hb, false_and, ite_false]

theorem booleanSamplerPolynomial_pderiv (c : B → ℝ) (s : Finset α) (b₀ : B) (v₀ : F) (r : Option α) :
    MvPolynomial.pderiv (b₀, v₀, r) (booleanSamplerPolynomial (F := F) c s) =
      booleanSelectedColumn c b₀ v₀ r s := by
  rw [booleanSamplerPolynomial, pderiv_booleanCoefficient]
  have hinner (t : Finset α) :
      MvPolynomial.pderiv (b₀, v₀, r)
        (∑ b : B, MvPolynomial.C (c b) * booleanBlockPolynomial (F := F) b t) =
      MvPolynomial.C (c b₀) * (MvPolynomial.C (booleanFeature r t : ℝ) *
        ∏ k ∈ Finset.univ.erase v₀, booleanAffinePolynomial b₀ k t) := by
    simp only [map_sum, MvPolynomial.pderiv_C_mul, booleanBlockPolynomial_pderiv, mul_ite, mul_zero]
    simp
  simp_rw [hinner]
  rw [booleanCoefficient_const_mul]
  rfl

omit [Fintype B] [DecidableEq B] in
theorem booleanSelectedColumn_specialization (c : B → ℝ) (label : B → F → Option α)
    (b : B) (v : F) (S s : Finset α)
    (hlabel : ∀ a, (∃ k, label b k = some a) ↔ a ∈ S) :
    MvPolynomial.eval (blockSpecialization label) (booleanSelectedColumn c b v (label b v) s) =
      c b * if s = S then 1 else 0 := by
  rw [booleanSelectedColumn, map_mul, MvPolynomial.eval_C, booleanCoefficient_map]
  have hinner (t : Finset α) :
      MvPolynomial.eval (blockSpecialization label)
        (MvPolynomial.C (booleanFeature (label b v) t : ℝ) *
          ∏ k ∈ Finset.univ.erase v, booleanAffinePolynomial b k t) =
      if S ⊆ t then (1 : ℝ) else 0 := by
    simp only [map_mul, MvPolynomial.eval_C, map_prod, booleanAffinePolynomial_specialization]
    rw [Finset.mul_prod_erase Finset.univ (fun k => (booleanFeature (label b k) t : ℝ)) (Finset.mem_univ v)]
    exact booleanFeature_product (label b) S hlabel t
  simp_rw [hinner]
  rw [booleanCoefficient_monomial]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateDeterminant
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def coordinateMatrixPolynomial {I X : Type*} (index : I → I → X) :
    Matrix I I (MvPolynomial X ℝ) := fun i j => MvPolynomial.X (index i j)

theorem coordinateMatrixPolynomial_eval {I X : Type*} [Fintype I] [DecidableEq I]
    (index : I → I → X) (x : X → ℝ) :
    MvPolynomial.eval x (coordinateMatrixPolynomial index).det =
      Matrix.det (fun i j => x (index i j)) := by
  rw [(MvPolynomial.eval x).map_det]
  congr 1
  ext i j
  change MvPolynomial.eval x (MvPolynomial.X (index i j) : MvPolynomial X ℝ) = x (index i j)
  simp only [MvPolynomial.eval_X]

theorem coordinateMatrixPolynomial_degree {I X : Type*} [Fintype I] [DecidableEq I]
    [DecidableEq X] (index : I → I → X) (j : X) :
    (coordinateMatrixPolynomial index).det.degreeOf j ≤ Fintype.card I := by
  apply (polynomial_det_degreeOf_le _ j 1 ?_).trans_eq (Nat.mul_one _)
  intro a b
  simp only [coordinateMatrixPolynomial, MvPolynomial.degreeOf_X]
  split_ifs <;> omega

noncomputable def coordinateDeterminantVariation (I X : Type*) [Fintype I] [Fintype X] : ℝ :=
  Fintype.card X * ((Fintype.card I).factorial * Fintype.card I)

theorem coordinateDeterminantVariation_nonneg (I X : Type*) [Fintype I] [Fintype X] :
    0 ≤ coordinateDeterminantVariation I X := by
  unfold coordinateDeterminantVariation
  positivity

theorem coordinateMatrixPolynomial_derivative {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (index : I → I → X) (x : X → ℝ) (hx : ∀ j, |x j| ≤ 1) :
    ‖fderiv ℝ (fun x => MvPolynomial.eval x (coordinateMatrixPolynomial index).det) x‖ ≤
      coordinateDeterminantVariation I X := by
  have h := polynomial_det_fderiv_norm_le (coordinateMatrixPolynomial index) x
    (by norm_num : (1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    (fun a b => by simpa only [coordinateMatrixPolynomial, MvPolynomial.eval_X] using hx (index a b))
    (fun a b j => by
      simp only [coordinateMatrixPolynomial, MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs <;> norm_num)
  rw [polynomial_det_eval_function] at h
  simpa only [one_pow, mul_one, coordinateDeterminantVariation] using h

theorem coordinateMatrixPolynomial_variation {I X : Type*}
    [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    (index : I → I → X) (x y : X → ℝ) (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    |MvPolynomial.eval x (coordinateMatrixPolynomial index).det -
        MvPolynomial.eval y (coordinateMatrixPolynomial index).det| ≤
      coordinateDeterminantVariation I X * ‖x - y‖ := by
  let S : Set (X → ℝ) := Set.Icc (fun _ => -1) (fun _ => 1)
  have hmem (z : X → ℝ) : z ∈ S ↔ ∀ j, |z j| ≤ 1 := by
    simp only [S, Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z ∈ S) => (mvPolynomial_contDiff_eval (coordinateMatrixPolynomial index).det).differentiable
      (by norm_num) z)
    (fun z hz => coordinateMatrixPolynomial_derivative index z ((hmem z).mp hz))
    (convex_Icc _ _) ((hmem y).mpr hy) ((hmem x).mpr hx)
  simpa only [Real.norm_eq_abs] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymmetricCubeSublevel
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem symmetricCubeMeasure_sublevel_one
    (p : MvPolynomial (Fin 1) ℝ) {d : ℕ} (hd : 0 < d) (hp : p.degreeOf 0 ≤ d)
    {u c : ℝ} (hu : 0 ≤ u) (hc : 0 < c) (m : Fin 1 →₀ ℕ)
    (hm : c ≤ |p.coeff m|) :
    (symmetricCubeMeasure 1).real {x | |MvPolynomial.eval x p| ≤ u} ≤
      univariateSublevelConstant d * (u / c) ^ ((d : ℝ)⁻¹) := by
  have htail : m.tail = 0 := Subsingleton.elim _ _
  have hcoeff : (polynomialCoordinateSlice p (0 : Fin 0 → ℝ)).coeff (m 0) =
      p.coeff m := by
    rw [polynomialCoordinateSlice_coeff, MvPolynomial.eval_zero]
    have h := polynomialCoordinateSlice_selected_coefficient p m
    rw [htail] at h
    exact h
  have hs : MeasurableSet {z : (Fin 0 → ℝ) × ℝ | |(polynomialCoordinateSlice p z.1).eval z.2| ≤ u} :=
    measurableSet_le (continuous_abs.measurable.comp (polynomialCoordinateSlice_measurable_eval p))
      measurable_const
  rw [symmetricCubeMeasure_sublevel_succ, product_measureReal_eq_integral_fiber _ _ _ hs,
    symmetricCubeMeasure_zero, integral_dirac]
  exact symmetricScalarMeasure_sublevel_bound _ hd (polynomialCoordinateSlice_degree_le p hp 0)
    hu hc (m 0) (by simpa only [hcoeff] using hm)

theorem symmetricCube_polynomial_sublevel_bound (d : ℕ) (hd : 0 < d) :
    ∀ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ),
      (∀ j, p.degreeOf j ≤ d) → ∀ {u c : ℝ}, 0 < u → 0 < c →
      ∀ m : Fin (n + 1) →₀ ℕ, c ≤ |p.coeff m| →
      (symmetricCubeMeasure (n + 1)).real {x | |MvPolynomial.eval x p| ≤ u} ≤
        ((n + 1 : ℝ) * univariateSublevelConstant d) *
          (u / c) ^ ((((n + 1) * d : ℕ) : ℝ)⁻¹) := by
  intro n
  induction n with
  | zero =>
    intro p hp u c hu hc m hm
    simpa only [Nat.zero_add, Nat.one_mul, Nat.cast_zero, zero_add, one_mul] using
      symmetricCubeMeasure_sublevel_one p hd (hp 0) hu.le hc m hm
  | succ n ih =>
    intro p hp u c hu hc m hm
    obtain ⟨τ, hτ, hfirst, hsecond⟩ := sublevel_threshold_balance (n + 1) d (by omega) hd hu hc
    let q := (MvPolynomial.finSuccEquiv ℝ (n + 1) p).coeff (m 0)
    have hq : ∀ j, q.degreeOf j ≤ d := polynomialCoordinateSlice_coefficient_degrees p hp (m 0)
    have hqc : c ≤ |q.coeff m.tail| := by
      simpa only [q, polynomialCoordinateSlice_selected_coefficient] using hm
    have hbase := ih q hq hτ hc m.tail hqc
    have hstep := symmetricCubeMeasure_sublevel_step p hd (hp 0) (m 0) hu.le hτ
    apply hstep.trans
    calc
      _ ≤ ((n + 1 : ℝ) * univariateSublevelConstant d) *
          (τ / c) ^ ((((n + 1) * d : ℕ) : ℝ)⁻¹) +
          univariateSublevelConstant d * (u / τ) ^ ((d : ℝ)⁻¹) :=
        add_le_add hbase le_rfl
      _ = _ := by rw [hfirst, hsecond]; push_cast; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymmetricCubeVolume
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ENNReal BigOperators

def symmetricUnitBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)

theorem symmetricUnitBox_mem (n : ℕ) (x : Fin n → ℝ) :
    x ∈ symmetricUnitBox n ↔ ∀ i, |x i| ≤ 1 := by
  simp only [symmetricUnitBox, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, abs_le]

theorem symmetricCubeMeasure_eq_smul_restrict (n : ℕ) :
    symmetricCubeMeasure n = (1 / 2 : ℝ≥0∞) ^ n • volume.restrict (symmetricUnitBox n) := by
  unfold symmetricCubeMeasure
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs)]
  change (1 / 2 : ℝ≥0∞) ^ n * volume ((Set.pi Set.univ s) ∩
    (Set.pi Set.univ fun _ : Fin n => Set.Icc (-1 : ℝ) 1)) = _
  rw [← Set.pi_inter_distrib, volume_pi_pi]
  simp only [symmetricScalarMeasure, Measure.smul_apply, Measure.restrict_apply (hs _),
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem symmetricUnitBox_volume_inter (n : ℕ) (s : Set (Fin n → ℝ)) (hs : MeasurableSet s) :
    volume.real (symmetricUnitBox n ∩ s) = (2 : ℝ) ^ n * (symmetricCubeMeasure n).real s := by
  rw [symmetricCubeMeasure_eq_smul_restrict, measureReal_ennreal_smul_apply,
    measureReal_restrict_apply hs, ENNReal.toReal_pow]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  rw [← mul_assoc, ← mul_pow]
  norm_num only [div_self (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_mul]
  rw [Set.inter_comm]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueSliceCountingCost
noncomputable section
namespace OAI

section

namespace Erdos3

theorem scalarResidue_card_mul_le (a b r v : ℤ) (hab : a ≤ b) (hr : 0 < r) :
    ((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℤ) * r ≤ b - a + r := by
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  have hc := Int.Ico_filter_modEq_card a b hr v
  have hcQ := congrArg (fun n : ℤ => (n : ℚ)) hc
  simp only [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_zero] at hcQ
  have hn : (0 : ℚ) ≤ ((b - a : ℤ) : ℚ) / r :=
    div_nonneg (by exact_mod_cast sub_nonneg.mpr hab) hrQ.le
  have hbound : ((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℚ) ≤
      ((b - a : ℤ) : ℚ) / r + 1 := by
    rw [hcQ]
    apply max_le
    · have hx := Int.ceil_lt_add_one (((b : ℚ) - v) / r)
      have hy := Int.le_ceil (((a : ℚ) - v) / r)
      have heq : ((b : ℚ) - v) / r - ((a : ℚ) - v) / r = ((b - a : ℤ) : ℚ) / r := by
        push_cast
        ring
      linarith
    · linarith
  have hm := mul_le_mul_of_nonneg_right hbound hrQ.le
  have heq : (((b - a : ℤ) : ℚ) / r + 1) * r = (b - a : ℤ) + (r : ℚ) := by
    field_simp
  rw [heq] at hm
  exact_mod_cast hm

theorem scalarResidue_card_real_le (a b r v : ℤ) (hab : a ≤ b) (hr : 0 < r) :
    ((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℝ) ≤
      ((b - a : ℤ) : ℝ) / r + 1 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h := scalarResidue_card_mul_le a b r v hab hr
  have hR : ((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℝ) * r ≤
      ((b - a : ℤ) : ℝ) + r := by exact_mod_cast h
  have heq : ((b - a : ℤ) : ℝ) + r = (((b - a : ℤ) : ℝ) / r + 1) * r := by
    field_simp
  rw [heq] at hR
  exact (mul_le_mul_iff_left₀ hrR).mp hR

end Erdos3

end

section

namespace Erdos3

theorem scalarResidue_card_mul_ge (a b r v : ℤ) (hr : 0 < r) :
    b - a - r ≤ ((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℤ) * r := by
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  have hc := congrArg (fun n : ℤ => (n : ℚ)) (Int.Ico_filter_modEq_card a b hr v)
  simp only [Int.cast_natCast, Int.cast_max, Int.cast_sub, Int.cast_zero] at hc
  have hbound : ((b - a : ℤ) : ℚ) / r - 1 ≤
      ((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℚ) := by
    rw [hc]
    apply le_trans _ (le_max_left _ _)
    have hx := Int.le_ceil (((b : ℚ) - v) / r)
    have hy := Int.ceil_lt_add_one (((a : ℚ) - v) / r)
    have heq : ((b : ℚ) - v) / r - ((a : ℚ) - v) / r = ((b - a : ℤ) : ℚ) / r := by
      push_cast
      ring
    linarith
  have hm := mul_le_mul_of_nonneg_right hbound hrQ.le
  have heq : (((b - a : ℤ) : ℚ) / r - 1) * r = ((b - a - r : ℤ) : ℚ) := by
    push_cast
    field_simp
  rw [heq] at hm
  exact_mod_cast hm

theorem scalarResidue_card_absolute_error (a b r v : ℤ) (hab : a ≤ b) (hr : 0 < r) :
    |((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℝ) -
      ((b - a : ℤ) : ℝ) / r| ≤ 1 := by
  have hu := scalarResidue_card_real_le a b r v hab hr
  have hl : ((b - a - r : ℤ) : ℝ) ≤
      ((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℝ) * r := by
    exact_mod_cast scalarResidue_card_mul_ge a b r v hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have heq : (((b - a : ℤ) : ℝ) / r - 1) * r = ((b - a - r : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [← heq] at hl
  have hlow := (mul_le_mul_iff_left₀ hrR).mp hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem scalarResidue_relative_count_error (a b r v : ℤ) (hab : a < b) (hr : 0 < r) :
    |((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℝ) * r /
      ((b - a : ℤ) : ℝ) - 1| ≤ (r : ℝ) / ((b - a : ℤ) : ℝ) := by
  have hL : (0 : ℝ) < ((b - a : ℤ) : ℝ) := by exact_mod_cast sub_pos.mpr hab
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have h := scalarResidue_card_absolute_error a b r v hab.le hr
  have heq : ((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℝ) * r /
      ((b - a : ℤ) : ℝ) - 1 =
      (((Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card : ℝ) -
        ((b - a : ℤ) : ℝ) / r) * ((r : ℝ) / ((b - a : ℤ) : ℝ)) := by
    field_simp
  rw [heq, abs_mul, abs_of_pos (div_pos hrR hL)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right h (div_nonneg hrR.le hL.le)

end Erdos3

end

section

namespace Erdos3

theorem residue_constraints_iff_lcm {M d : ℕ} {u v c : ℤ}
    (hM : c ≡ u [ZMOD (M : ℤ)]) (hd : c ≡ v [ZMOD (d : ℤ)]) (x : ℤ) :
    (x ≡ u [ZMOD (M : ℤ)] ∧ x ≡ v [ZMOD (d : ℤ)]) ↔
      x ≡ c [ZMOD (Nat.lcm M d : ℤ)] := by
  have hlcm : (M : ℤ).lcm (d : ℤ) = Nat.lcm M d := by simp [Int.lcm_def]
  rw [← hlcm, ← Int.modEq_and_modEq_iff_modEq_lcm]
  exact ⟨fun h => ⟨h.1.trans hM.symm, h.2.trans hd.symm⟩,
    fun h => ⟨h.1.trans hM, h.2.trans hd⟩⟩

theorem exists_integer_coprime_residues {M d : ℕ} (hcop : M.Coprime d) (u v : ℤ) :
    ∃ c : ℤ, c ≡ u [ZMOD (M : ℤ)] ∧ c ≡ v [ZMOD (d : ℤ)] := by
  have hbez : (M : ℤ) * Nat.gcdA M d + (d : ℤ) * Nat.gcdB M d = 1 := by
    simpa only [hcop.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab M d).symm
  let c := u * ((d : ℤ) * Nat.gcdB M d) + v * ((M : ℤ) * Nat.gcdA M d)
  refine ⟨c, Int.modEq_iff_dvd.mpr ?_, Int.modEq_iff_dvd.mpr ?_⟩
  · refine ⟨(u - v) * Nat.gcdA M d, ?_⟩
    calc
      u - c = u * ((M : ℤ) * Nat.gcdA M d + (d : ℤ) * Nat.gcdB M d) - c := by rw [hbez, mul_one]
      _ = (M : ℤ) * ((u - v) * Nat.gcdA M d) := by dsimp [c]; ring
  · refine ⟨(v - u) * Nat.gcdB M d, ?_⟩
    calc
      v - c = v * ((M : ℤ) * Nat.gcdA M d + (d : ℤ) * Nat.gcdB M d) - c := by rw [hbez, mul_one]
      _ = (d : ℤ) * ((v - u) * Nat.gcdB M d) := by dsimp [c]; ring

theorem coprime_refinement_preserves_compatibility {M d J : ℕ}
    (hcop : (M * d).Coprime J) (u v w : ℤ) :
    (∃ c : ℤ, c ≡ u [ZMOD (M : ℤ)] ∧ c ≡ v [ZMOD (d : ℤ)]) ↔
      ∃ c : ℤ, c ≡ u [ZMOD (M : ℤ)] ∧ c ≡ v [ZMOD (d : ℤ)] ∧ c ≡ w [ZMOD (J : ℤ)] := by
  constructor
  · rintro ⟨c, hM, hd⟩
    have hL : (Nat.lcm M d).Coprime J := hcop.of_dvd_left (Nat.lcm_dvd_mul M d)
    obtain ⟨t, ht, htJ⟩ := exists_integer_coprime_residues hL c w
    obtain ⟨htM, htd⟩ := (residue_constraints_iff_lcm hM hd t).mpr ht
    exact ⟨t, htM, htd, htJ⟩
  · rintro ⟨c, hM, hd, _⟩
    exact ⟨c, hM, hd⟩

theorem refined_residue_constraints_iff {M d J : ℕ} (hcop : (M * d).Coprime J)
    {u v w c : ℤ} (hM : c ≡ u [ZMOD (M : ℤ)]) (hd : c ≡ v [ZMOD (d : ℤ)])
    (hJ : c ≡ w [ZMOD (J : ℤ)]) (x : ℤ) :
    (x ≡ u [ZMOD (M : ℤ)] ∧ x ≡ v [ZMOD (d : ℤ)] ∧ x ≡ w [ZMOD (J : ℤ)]) ↔
      x ≡ c [ZMOD (Nat.lcm M d * J : ℤ)] := by
  have hL : (Nat.lcm M d).Coprime J := hcop.of_dvd_left (Nat.lcm_dvd_mul M d)
  rw [← and_assoc, residue_constraints_iff_lcm hM hd x,
    residue_constraints_iff_lcm (Int.ModEq.refl c) hJ x, hL.lcm_eq_mul]
  simp only [Nat.cast_mul]

theorem compatible_residue_count_error (a b : ℤ) (hab : a ≤ b) {M d : ℕ}
    (hMpos : 0 < M) (hdpos : 0 < d) {u v c : ℤ}
    (hM : c ≡ u [ZMOD (M : ℤ)]) (hd : c ≡ v [ZMOD (d : ℤ)]) :
    |((Finset.filter (fun x => x ≡ u [ZMOD (M : ℤ)] ∧ x ≡ v [ZMOD (d : ℤ)])
      (Finset.Ico a b)).card : ℝ) - ((b - a : ℤ) : ℝ) / Nat.lcm M d| ≤ 1 := by
  have hp : (0 : ℤ) < Nat.lcm M d := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero hMpos.ne' hdpos.ne')
  have heq : Finset.filter (fun x : ℤ => x ≡ u [ZMOD (M : ℤ)] ∧ x ≡ v [ZMOD (d : ℤ)]) (Finset.Ico a b) =
      Finset.filter (fun x : ℤ => x ≡ c [ZMOD (Nat.lcm M d : ℤ)]) (Finset.Ico a b) := by
    ext x
    simp only [Finset.mem_filter, residue_constraints_iff_lcm hM hd x]
  rw [heq]
  exact scalarResidue_card_absolute_error a b (Nat.lcm M d) c hab hp

end Erdos3

end

section

namespace Erdos3

noncomputable def residueIndexLower (a r v : ℤ) : ℤ :=
  ⌈((a : ℚ) - (v : ℚ)) / (r : ℚ)⌉

noncomputable def residueIndexLength (a b r v : ℤ) : ℕ :=
  (residueIndexLower b r v - residueIndexLower a r v).toNat

def residueAffineEmbedding (r v : ℤ) (hr : r ≠ 0) : ℤ ↪ ℤ where
  toFun k := v + r * k
  inj' _ _ h := mul_left_cancel₀ hr (add_left_cancel h)

theorem residueIndexInterval_eq (a b r v : ℤ) :
    Finset.Ico (residueIndexLower a r v) (residueIndexLower b r v) =
      Finset.Ico (residueIndexLower a r v) (residueIndexLower a r v + residueIndexLength a b r v) := by
  ext x
  simp only [Finset.mem_Ico, residueIndexLength]
  omega

theorem residueInterval_eq_map (a b r v : ℤ) (hr : 0 < r) :
    Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b) =
      (Finset.Ico (residueIndexLower a r v) (residueIndexLower a r v + residueIndexLength a b r v)).map
        (residueAffineEmbedding r v hr.ne') := by
  rw [Int.Ico_filter_modEq_eq, Int.Ico_filter_dvd_eq (a - v) (b - v) hr, Finset.map_map]
  simp only [Int.cast_sub]
  change (Finset.Ico (residueIndexLower a r v) (residueIndexLower b r v)).map _ = _
  rw [residueIndexInterval_eq]
  congr 1
  ext k
  change k * r + v = v + r * k
  ring

noncomputable def residueIntervalEquiv (a b r v : ℤ) (hr : 0 < r) :
    ↥(Finset.Ico (residueIndexLower a r v) (residueIndexLower a r v + residueIndexLength a b r v)) ≃
      ↥(Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)) := by
  let f : ↥(Finset.Ico (residueIndexLower a r v)
      (residueIndexLower a r v + residueIndexLength a b r v)) →
      ↥(Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)) := fun x =>
    ⟨v + r * x.val, by
      rw [residueInterval_eq_map a b r v hr]
      exact Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    exact (residueAffineEmbedding r v hr.ne').injective (congrArg Subtype.val h)
  · intro y
    let yy : ℤ := y.val
    have hy : yy ∈ Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b) := y.property
    rw [residueInterval_eq_map a b r v hr] at hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_map.mp hy
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

@[simp] theorem residueIntervalEquiv_val (a b r v : ℤ) (hr : 0 < r)
    (x : ↥(Finset.Ico (residueIndexLower a r v)
      (residueIndexLower a r v + residueIndexLength a b r v))) :
    (residueIntervalEquiv a b r v hr x).val = v + r * x.val := rfl

theorem residueIndexLength_eq_card (a b r v : ℤ) (hr : 0 < r) :
    residueIndexLength a b r v =
      (Finset.filter (fun x => x ≡ v [ZMOD r]) (Finset.Ico a b)).card := by
  rw [residueInterval_eq_map a b r v hr, Finset.card_map, Int.card_Ico]
  omega

theorem residueIndexLength_absolute_error (a b r v : ℤ) (hab : a ≤ b) (hr : 0 < r) :
    |(residueIndexLength a b r v : ℝ) - ((b - a : ℤ) : ℝ) / (r : ℝ)| ≤ 1 := by
  rw [residueIndexLength_eq_card a b r v hr]
  exact scalarResidue_card_absolute_error a b r v hab hr

end Erdos3

end

section

namespace Erdos3

def integerResidueLabel (d : ℕ) (hd : 0 < d) (x : ℤ) : Fin d :=
  ⟨(x % (d : ℤ)).toNat, by
    have hlo := Int.emod_nonneg x (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')
    have hhi := Int.emod_lt_of_pos x (show (0 : ℤ) < d by exact_mod_cast hd)
    omega⟩

theorem integerResidueLabel_val (d : ℕ) (hd : 0 < d) (x : ℤ) :
    ((integerResidueLabel d hd x).val : ℤ) = x % (d : ℤ) := by
  have hlo := Int.emod_nonneg x (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')
  exact Int.toNat_of_nonneg hlo

theorem integerResidueLabel_eq_iff (d : ℕ) (hd : 0 < d) (x : ℤ) (v : Fin d) :
    integerResidueLabel d hd x = v ↔ x ≡ (v.val : ℤ) [ZMOD (d : ℤ)] := by
  have hv : (v.val : ℤ) % (d : ℤ) = v.val := Int.emod_eq_of_lt
    (Int.natCast_nonneg _) (by exact_mod_cast v.isLt)
  have hx := integerResidueLabel_val d hd x
  rw [Int.ModEq, hv, Fin.ext_iff]
  omega

abbrev CompatibleAuxResidue (M d : ℕ) (u : ℤ) :=
  {v : Fin d // ∃ c : ℤ, c ≡ u [ZMOD (M : ℤ)] ∧ c ≡ (v.val : ℤ) [ZMOD (d : ℤ)]}

noncomputable instance compatibleAuxResidueFintype (M d : ℕ) (u : ℤ) :
    Fintype (CompatibleAuxResidue M d u) := Fintype.ofFinite _

def compatibleAuxResidueOfPoint (M d : ℕ) (hd : 0 < d) (u x : ℤ)
    (hx : x ≡ u [ZMOD (M : ℤ)]) : CompatibleAuxResidue M d u :=
  ⟨integerResidueLabel d hd x, x, hx, (integerResidueLabel_eq_iff d hd x _).mp rfl⟩

theorem compatibleAuxResidueOfPoint_eq_iff (M d : ℕ) (hd : 0 < d) (u x : ℤ)
    (hx : x ≡ u [ZMOD (M : ℤ)]) (v : CompatibleAuxResidue M d u) :
    compatibleAuxResidueOfPoint M d hd u x hx = v ↔
      x ≡ (v.val.val : ℤ) [ZMOD (d : ℤ)] := by
  rw [Subtype.ext_iff]
  exact integerResidueLabel_eq_iff d hd x v.val

theorem compatibleAuxResidue_nonempty (M d : ℕ) (hd : 0 < d) (u : ℤ) :
    Nonempty (CompatibleAuxResidue M d u) :=
  ⟨compatibleAuxResidueOfPoint M d hd u u (Int.ModEq.refl u)⟩

noncomputable def CompatibleAuxResidue.baseValue {M d : ℕ} {u : ℤ}
    (v : CompatibleAuxResidue M d u) : ℤ := Classical.choose v.property

theorem CompatibleAuxResidue.baseValue_spec {M d : ℕ} {u : ℤ}
    (v : CompatibleAuxResidue M d u) :
    v.baseValue ≡ u [ZMOD (M : ℤ)] ∧
      v.baseValue ≡ (v.val.val : ℤ) [ZMOD (d : ℤ)] := Classical.choose_spec v.property

noncomputable def CompatibleAuxResidue.refinedValue {M d J : ℕ} {u : ℤ}
    (v : CompatibleAuxResidue M d u) (hcop : (M * d).Coprime J) (w : ℤ) : ℤ :=
  Classical.choose ((coprime_refinement_preserves_compatibility hcop u v.val.val w).mp v.property)

theorem CompatibleAuxResidue.refinedValue_spec {M d J : ℕ} {u : ℤ}
    (v : CompatibleAuxResidue M d u) (hcop : (M * d).Coprime J) (w : ℤ) :
    v.refinedValue hcop w ≡ u [ZMOD (M : ℤ)] ∧
      v.refinedValue hcop w ≡ (v.val.val : ℤ) [ZMOD (d : ℤ)] ∧
      v.refinedValue hcop w ≡ w [ZMOD (J : ℤ)] :=
  Classical.choose_spec ((coprime_refinement_preserves_compatibility hcop u v.val.val w).mp v.property)

theorem CompatibleAuxResidue.baseConstraint_iff {M d : ℕ} {u : ℤ}
    (v : CompatibleAuxResidue M d u) (x : ℤ) :
    (x ≡ u [ZMOD (M : ℤ)] ∧ x ≡ (v.val.val : ℤ) [ZMOD (d : ℤ)]) ↔
      x ≡ v.baseValue [ZMOD (Nat.lcm M d : ℤ)] :=
  residue_constraints_iff_lcm v.baseValue_spec.1 v.baseValue_spec.2 x

theorem refinement_modEq_iff {M J : ℕ} (hcop : M.Coprime J) {u w : ℤ}
    (hw : w ≡ u [ZMOD (M : ℤ)]) (x : ℤ) :
    x ≡ w [ZMOD (M * J : ℕ)] ↔
      (x ≡ u [ZMOD (M : ℤ)] ∧ x ≡ w [ZMOD (J : ℤ)]) := by
  simpa only [hcop.lcm_eq_mul] using
    (residue_constraints_iff_lcm hw (show w ≡ w [ZMOD (J : ℤ)] from Int.ModEq.refl w) x).symm

theorem CompatibleAuxResidue.refinedConstraint_iff {M d J : ℕ} {u : ℤ}
    (v : CompatibleAuxResidue M d u) (hcop : (M * d).Coprime J)
    (w : ℤ) (hw : w ≡ u [ZMOD (M : ℤ)]) (x : ℤ) :
    (x ≡ w [ZMOD (M * J : ℕ)] ∧ x ≡ (v.val.val : ℤ) [ZMOD (d : ℤ)]) ↔
      x ≡ v.refinedValue hcop w [ZMOD (Nat.lcm M d * J : ℕ)] := by
  have hMJ : M.Coprime J := hcop.of_dvd_left (dvd_mul_right M d)
  rw [refinement_modEq_iff hMJ hw x]
  have hc := v.refinedValue_spec hcop w
  exact (and_assoc.trans (and_congr_right fun _ => and_comm)).trans
    (refined_residue_constraints_iff hcop hc.1 hc.2.1 hc.2.2 x)

end Erdos3

end

section

namespace Erdos3

theorem residueIndexLength_ge_of_width (a b r v : ℤ) (hr : 0 < r)
    (B : ℝ) (hB : 0 ≤ B) (hwidth : (r : ℝ) * (B + 1) ≤ ((b - a : ℤ) : ℝ)) :
    B ≤ (residueIndexLength a b r v : ℝ) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hwidthpos : (0 : ℝ) < ((b - a : ℤ) : ℝ) :=
    (mul_pos hr' (by linarith : 0 < B + 1)).trans_le hwidth
  have hab : a ≤ b := by
    have h : (0 : ℤ) ≤ b - a := by exact_mod_cast hwidthpos.le
    omega
  have hlower := (abs_le.mp (residueIndexLength_absolute_error a b r v hab hr)).1
  have hratio : B + 1 ≤ ((b - a : ℤ) : ℝ) / (r : ℝ) :=
    (le_div_iff₀ hr').mpr (by simpa only [mul_comm] using hwidth)
  linarith

end Erdos3

end

section

namespace Erdos3

theorem residueIndexLength_half_width (a v : ℤ) (N r : ℕ) (hr : 0 < r)
    (hwidth : 2 * (r : ℝ) ≤ (N : ℝ)) :
    0 < residueIndexLength a (a + N) r v ∧
    (N : ℝ) / 2 ≤ (r : ℝ) * (residueIndexLength a (a + N) r v : ℝ) := by
  have hrz : (0 : ℤ) < r := by exact_mod_cast hr
  have hrr : (0 : ℝ) < r := by exact_mod_cast hr
  have hlength := residueIndexLength_ge_of_width a (a + N) r v hrz 1 (by norm_num)
    (by simpa only [add_sub_cancel_left, Int.cast_natCast] using (show (r : ℝ) * (1 + 1) ≤ (N : ℝ) by linarith))
  have herror := residueIndexLength_absolute_error a (a + N) r v (by omega) hrz
  simp only [add_sub_cancel_left, Int.cast_natCast] at herror
  have hlo := (abs_le.mp herror).1
  have hmul := mul_le_mul_of_nonneg_left hlo hrr.le
  have hdiv : (r : ℝ) * ((N : ℝ) / r) = (N : ℝ) := by field_simp
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < (residueIndexLength a (a + N) r v : ℝ) by linarith)
  · nlinarith

end Erdos3

end

section

namespace Erdos3

theorem residueIndexLength_large_of_exp (lo a : ℤ) (N M : ℕ) (P B : ℝ)
    (hM : 0 < M) (hB : 0 ≤ B) (hmodulus : (M : ℝ) ≤ Real.exp P)
    (hside : Real.exp (P + B + 2) ≤ (N : ℝ)) :
    Real.exp B ≤ (residueIndexLength lo (lo + N) M a : ℝ) := by
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hBexp : 1 ≤ Real.exp B := Real.one_le_exp hB
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hproduct : 2 * (M : ℝ) * Real.exp B ≤ Real.exp (P + B + 2) := by
    rw [Real.exp_add, Real.exp_add]
    calc
      2 * (M : ℝ) * Real.exp B ≤ 2 * Real.exp P * Real.exp B := by
        gcongr
      _ ≤ Real.exp P * Real.exp B * Real.exp 2 := by
        have hm := mul_le_mul_of_nonneg_left htwo
          (mul_nonneg (Real.exp_pos P).le (Real.exp_pos B).le)
        nlinarith
  have hwidth : 2 * (M : ℝ) ≤ (N : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hBexp (show 0 ≤ 2 * (M : ℝ) by positivity)
    nlinarith [hproduct.trans hside]
  have hlength := (residueIndexLength_half_width lo a N M hM hwidth).2
  apply le_of_mul_le_mul_left (a := (M : ℝ)) _ hMreal
  nlinarith [hproduct.trans hside]

end Erdos3

end

section

namespace Erdos3

theorem residueIndexLength_le_width (lo a : ℤ) (N M : ℕ) (hM : 0 < M) :
    residueIndexLength lo (lo + N) M a ≤ N := by
  rw [residueIndexLength_eq_card lo (lo + N) M a (Nat.cast_pos.mpr hM)]
  have h := Finset.card_filter_le (Finset.Ico lo (lo + N)) (fun z => z ≡ a [ZMOD (M : ℤ)])
  simpa only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] using h

theorem residue_slice_counting_cost (lo a : ℤ) (H N M : ℕ) (p : ℝ)
    (hM : 0 < M) (hNH : N ≤ H) (hH : Real.exp (p + 2) ≤ (H : ℝ))
    (hcount : Real.exp (-p) * (H : ℝ) ≤ (residueIndexLength lo (lo + N) M a : ℝ)) :
    (M : ℝ) ≤ Real.exp (p + 2) ∧ Real.exp (-p) * (H : ℝ) ≤ (N : ℝ) := by
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hHreal : (0 : ℝ) < H := (Real.exp_pos (p + 2)).trans_le hH
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hinv : Real.exp (-p) * Real.exp p = 1 := by rw [← Real.exp_add]; simp
  have hsmall : 2 ≤ Real.exp (-p) * (H : ℝ) := by
    calc
      2 ≤ Real.exp 2 := htwo
      _ = Real.exp (-p) * Real.exp (p + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-p) * (H : ℝ) := mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le
  have herror := (abs_le.mp (residueIndexLength_absolute_error lo (lo + N) M a
    (by omega) (Nat.cast_pos.mpr hM))).2
  simp only [add_sub_cancel_left, Int.cast_natCast] at herror
  have hNHreal : (N : ℝ) ≤ H := by exact_mod_cast hNH
  have hquotient : Real.exp (-p) * (H : ℝ) / 2 ≤ (H : ℝ) / M := by
    have hquot := div_le_div_of_nonneg_right hNHreal hMreal.le
    linarith
  have hmul : Real.exp (-p) * (H : ℝ) / 2 * (M : ℝ) ≤ H :=
    (le_div_iff₀ hMreal).mp hquotient
  have hfactor : Real.exp (-p) * (M : ℝ) ≤ 2 := by
    apply le_of_mul_le_mul_right (a := (H : ℝ)) _ hHreal
    nlinarith [hmul]
  have hbound : (M : ℝ) ≤ 2 * Real.exp p := by
    have h := mul_le_mul_of_nonneg_right hfactor (Real.exp_pos p).le
    calc
      (M : ℝ) = (Real.exp (-p) * (M : ℝ)) * Real.exp p := by nlinarith [hinv]
      _ ≤ 2 * Real.exp p := h
  refine ⟨?_, ?_⟩
  · calc
      (M : ℝ) ≤ 2 * Real.exp p := hbound
      _ ≤ Real.exp 2 * Real.exp p := mul_le_mul_of_nonneg_right htwo (Real.exp_pos p).le
      _ = Real.exp (p + 2) := by rw [← Real.exp_add, add_comm]
  · exact hcount.trans (by exact_mod_cast residueIndexLength_le_width lo a N M hM)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.NormalizedRealBoxHalfGrid
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def uniformIntervalGrid (B : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  -B + (2 * B / N) * k

theorem uniformIntervalGrid_mem {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 0 < N)
    (k : Fin (N + 1)) : |uniformIntervalGrid B N k| ≤ B := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hstep : 0 ≤ 2 * B / N := by positivity
  have htop : (2 * B / N) * N = 2 * B := div_mul_cancel₀ _ hNr.ne'
  have hle := mul_le_mul_of_nonneg_left hk hstep
  apply abs_le.mpr
  dsimp [uniformIntervalGrid]
  constructor
  · have := mul_nonneg hstep (Nat.cast_nonneg k.val)
    linarith
  · linarith

theorem exists_uniformIntervalGrid_approx {B : ℝ} (hB : 0 < B) {N : ℕ} (hN : 0 < N)
    (x : ℝ) (hx : |x| ≤ B) :
    ∃ k : Fin (N + 1), |x - uniformIntervalGrid B N k| ≤ 2 * B / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let δ : ℝ := 2 * B / N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ * N = 2 * B := div_mul_cancel₀ _ hNr.ne'
  let q : ℝ := (x + B) / δ
  have hq0 : 0 ≤ q := div_nonneg (by linarith [(abs_le.mp hx).1]) hδ.le
  have hqN : q ≤ N := by
    apply (div_le_iff₀ hδ).mpr
    linarith [(abs_le.mp hx).2]
  let k : Fin (N + 1) := ⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hqN)⟩
  refine ⟨k, ?_⟩
  have hq : δ * q = x + B := by dsimp [q]; field_simp
  have heq : x - uniformIntervalGrid B N k = δ * (q - ⌊q⌋₊) := by
    change x - (-B + δ * (⌊q⌋₊ : ℝ)) = _
    rw [mul_sub, hq]
    ring
  rw [heq, abs_mul, abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left (Nat.abs_sub_floor_le hq0) hδ.le).trans_eq (mul_one δ)

noncomputable def uniformBoxGrid {ι : Type*} (B : ℝ) (N : ℕ) (k : ι → Fin (N + 1)) : ι → ℝ :=
  fun i => uniformIntervalGrid B N (k i)

theorem uniformBoxGrid_mem {ι : Type*} {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 0 < N)
    (k : ι → Fin (N + 1)) (i : ι) : |uniformBoxGrid B N k i| ≤ B :=
  uniformIntervalGrid_mem hB hN (k i)

theorem exists_uniformBoxGrid_approx {ι : Type*} [Fintype ι] {B : ℝ} (hB : 0 < B)
    {N : ℕ} (hN : 0 < N) (v : ι → ℝ) (hv : ∀ i, |v i| ≤ B) :
    ∃ k : ι → Fin (N + 1), dist v (uniformBoxGrid B N k) ≤ 2 * B / N := by
  classical
  choose k hk using fun i => exists_uniformIntervalGrid_approx hB hN (v i) (hv i)
  refine ⟨k, ?_⟩
  apply (dist_pi_le_iff (by positivity : (0 : ℝ) ≤ 2 * B / N)).mpr
  intro i
  simpa only [Real.dist_eq, uniformBoxGrid] using hk i

theorem uniformBoxGrid_card (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) :
    Fintype.card (ι → Fin (N + 1)) = (N + 1) ^ Fintype.card ι := by simp

end Erdos3

end

section

namespace Erdos3

noncomputable def normalizedRealBoxGrid {σ : Type*} (T : σ → ℝ) (M : ℕ)
    (j : σ → Fin (M + 1)) : σ → ℝ :=
  fun i => T i * uniformBoxGrid 1 M j i

theorem normalizedRealBoxGrid_bound {σ : Type*} (T : σ → ℝ)
    (hT : ∀ i, 0 < T i) {M : ℕ} (hM : 0 < M)
    (j : σ → Fin (M + 1)) (i : σ) :
    |normalizedRealBoxGrid T M j i| ≤ T i := by
  rw [normalizedRealBoxGrid, abs_mul, abs_of_pos (hT i)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (uniformBoxGrid_mem (by norm_num : (0 : ℝ) ≤ 1) hM j i) (hT i).le

theorem exists_normalizedRealBoxGrid_cell {σ : Type*} [Fintype σ]
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℕ} (hM : 0 < M)
    (v : σ → ℝ) (hv : ∀ i, |v i| ≤ T i) :
    ∃ j : σ → Fin (M + 1), ∀ i,
      |v i - normalizedRealBoxGrid T M j i| ≤ T i * (2 / M) := by
  have hnorm (i : σ) : |v i / T i| ≤ 1 := by
    rw [abs_div, abs_of_pos (hT i)]
    exact (div_le_one (hT i)).mpr (hv i)
  obtain ⟨j, hj⟩ := exists_uniformBoxGrid_approx
    (by norm_num : (0 : ℝ) < 1) hM (fun i => v i / T i) hnorm
  refine ⟨j, fun i => ?_⟩
  have hji : |v i / T i - uniformBoxGrid 1 M j i| ≤ 2 / M := by
    simpa only [Real.dist_eq, mul_one] using
      (dist_le_pi_dist (fun i => v i / T i) (uniformBoxGrid 1 M j) i).trans hj
  calc
    _ = T i * |v i / T i - uniformBoxGrid 1 M j i| := by
      rw [show T i * |v i / T i - uniformBoxGrid 1 M j i| =
        |T i * (v i / T i - uniformBoxGrid 1 M j i)| by
          rw [abs_mul, abs_of_pos (hT i)]]
      congr 1
      dsimp only [normalizedRealBoxGrid]
      field_simp [(hT i).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hji (hT i).le

end Erdos3

end

section

namespace Erdos3

theorem exists_uniformIntervalGrid_half_approx {B : ℝ} (hB : 0 < B)
    {N : ℕ} (hN : 0 < N) (x : ℝ) (hx : |x| ≤ B) :
    ∃ k : Fin (N + 1), |x - uniformIntervalGrid B N k| ≤ B / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let δ : ℝ := 2 * B / N
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδN : δ * N = 2 * B := div_mul_cancel₀ _ hNr.ne'
  let q : ℝ := (x + B) / δ
  have hq0 : 0 ≤ q := div_nonneg (by linarith [(abs_le.mp hx).1]) hδ.le
  have hqN : q ≤ N := by
    apply (div_le_iff₀ hδ).mpr
    linarith [(abs_le.mp hx).2]
  let k : Fin (N + 1) := ⟨⌊q + 1 / 2⌋₊, (Nat.floor_lt (by positivity)).mpr (by
    push_cast
    linarith)⟩
  have hk : |q - (k.val : ℝ)| ≤ 1 / 2 := by
    apply abs_le.mpr
    have hlo := Nat.floor_le (show 0 ≤ q + 1 / 2 by positivity)
    have hhi := Nat.lt_floor_add_one (q + 1 / 2)
    change -(1 / 2) ≤ q - (⌊q + 1 / 2⌋₊ : ℝ) ∧ _
    constructor <;> linarith
  refine ⟨k, ?_⟩
  have heq : x - uniformIntervalGrid B N k = δ * (q - k.val) := by
    have hδq : δ * q = x + B := by dsimp [q]; field_simp
    change x - (-B + δ * k.val) = _
    rw [mul_sub, hδq]
    ring
  rw [heq, abs_mul, abs_of_pos hδ]
  exact (mul_le_mul_of_nonneg_left hk hδ.le).trans_eq (by dsimp [δ]; ring)

theorem exists_normalizedRealBoxGrid_half_cell {σ : Type*}
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {N : ℕ} (hN : 0 < N)
    (v : σ → ℝ) (hv : ∀ i, |v i| ≤ T i) :
    ∃ j : σ → Fin (N + 1), ∀ i,
      |v i - normalizedRealBoxGrid T N j i| ≤ T i / N := by
  classical
  have hnorm (i : σ) : |v i / T i| ≤ 1 := by
    rw [abs_div, abs_of_pos (hT i)]
    exact (div_le_one (hT i)).mpr (hv i)
  choose j hj using fun i => exists_uniformIntervalGrid_half_approx
    (by norm_num : (0 : ℝ) < 1) hN (v i / T i) (hnorm i)
  refine ⟨j, fun i => ?_⟩
  have heq : v i - normalizedRealBoxGrid T N j i =
      T i * (v i / T i - uniformIntervalGrid 1 N (j i)) := by
    dsimp only [normalizedRealBoxGrid, uniformBoxGrid]
    field_simp [(hT i).ne']
  rw [heq, abs_mul, abs_of_pos (hT i)]
  exact (mul_le_mul_of_nonneg_left (hj i) (hT i).le).trans_eq (by ring)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmoothHalfspaceCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal ContDiff

theorem exists_smoothTransition_lipschitz :
    ∃ A : ℝ≥0, 1 ≤ A ∧ LipschitzWith A Real.smoothTransition := by
  have hs : ContDiffOn ℝ 1 Real.smoothTransition (Set.Icc (0 : ℝ) 1) :=
    Real.smoothTransition.contDiff.contDiffOn
  obtain ⟨K, hK⟩ := hs.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hglobal : LipschitzWith K Real.smoothTransition := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx := (Set.projIcc (0 : ℝ) 1 zero_le_one x).property
    have hy := (Set.projIcc (0 : ℝ) 1 zero_le_one y).property
    have h := hK.dist_le_mul _ hx _ hy
    simp only [Real.smoothTransition.projIcc] at h
    have hp := (LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one).dist_le_mul x y
    simp only [NNReal.coe_one, one_mul] at hp
    exact h.trans (mul_le_mul_of_nonneg_left hp K.coe_nonneg)
  exact ⟨K + 1, by simp, hglobal.weaken (by simp)⟩

noncomputable def halfspaceCutoff {E : Type*} (r : ℝ) (d : E → ℝ) (x : E) : ℝ :=
  Real.smoothTransition (d x / r - 1)

theorem halfspaceCutoff_range {E : Type*} (r : ℝ) (d : E → ℝ) (x : E) :
    halfspaceCutoff r d x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem halfspaceCutoff_eq_zero {E : Type*} {r : ℝ} (hr : 0 < r)
    (d : E → ℝ) {x : E} (hx : d x ≤ r) : halfspaceCutoff r d x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((div_le_one hr).mpr hx)

theorem halfspaceCutoff_eq_one {E : Type*} {r : ℝ} (hr : 0 < r)
    (d : E → ℝ) {x : E} (hx : 2 * r ≤ d x) : halfspaceCutoff r d x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := (le_div_iff₀ hr).mpr hx
  linarith

theorem halfspaceCutoff_tsupport_subset {E : Type*} [TopologicalSpace E]
    {r : ℝ} (hr : 0 < r) (d : E → ℝ) (hd : Continuous d) :
    tsupport (halfspaceCutoff r d) ⊆ {x | r ≤ d x} := by
  apply closure_minimal _ (isClosed_le continuous_const hd)
  intro x hx
  change r ≤ d x
  by_contra! h
  exact hx (halfspaceCutoff_eq_zero hr d h.le)

theorem contDiff_halfspaceCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (d : E → ℝ) (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (halfspaceCutoff r d) :=
  Real.smoothTransition.contDiff.comp ((hd.div_const r).sub contDiff_const)

theorem halfspaceCutoff_fderiv_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ≥0) (hLip : LipschitzWith A Real.smoothTransition)
    {r : ℝ} (hr : 0 < r) (d : E → ℝ) {x : E} (hd : DifferentiableAt ℝ d x) :
    ‖fderiv ℝ (halfspaceCutoff r d) x‖ ≤ (A : ℝ) / r * ‖fderiv ℝ d x‖ := by
  have ht : DifferentiableAt ℝ Real.smoothTransition (r⁻¹ • d x - 1) :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ 1 _).differentiable one_ne_zero).differentiableAt
  have heq : halfspaceCutoff r d = Real.smoothTransition ∘ (fun y => r⁻¹ • d y - 1) := by
    funext y
    simp only [halfspaceCutoff, Function.comp_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq]
  change ‖fderiv ℝ (Real.smoothTransition ∘ (fun y => (r⁻¹ • d) y - 1)) x‖ ≤ _
  rw [fderiv_comp x ht ((hd.const_smul r⁻¹).sub_const 1),
    fderiv_sub_const, fderiv_const_smul hd]
  calc
    _ ≤ ‖fderiv ℝ Real.smoothTransition (r⁻¹ • d x - 1)‖ * ‖r⁻¹ • fderiv ℝ d x‖ :=
      (fderiv ℝ Real.smoothTransition _).opNorm_comp_le _
    _ ≤ (A : ℝ) * ‖r⁻¹ • fderiv ℝ d x‖ :=
      mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformProductAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3

theorem abs_finset_prod_sub_prod_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ S, |f i| ≤ B) (hg : ∀ i ∈ S, |g i| ≤ B)
    (hdiff : ∀ i ∈ S, |f i - g i| ≤ δ) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ S.card * δ * B ^ S.card := by
  classical
  revert hf hg hdiff
  induction S using Finset.induction_on with
  | empty => intro _ _ _; simp
  | @insert a S ha ih =>
    intro hf hg hdiff
    have hfS := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgS := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hdS := fun i hi => hdiff i (Finset.mem_insert_of_mem hi)
    have hrec := ih hfS hgS hdS
    have hprod : |∏ i ∈ S, g i| ≤ B ^ S.card := by
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i ∈ S, B := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hgS
        _ = _ := by simp
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc
      _ = |f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) + (f a - g a) * ∏ i ∈ S, g i| := by
        congr 1
        ring
      _ ≤ |f a| * |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| + |f a - g a| * |∏ i ∈ S, g i| := by
        simpa only [abs_mul] using abs_add_le
          (f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i)) ((f a - g a) * ∏ i ∈ S, g i)
      _ ≤ B * (S.card * δ * B ^ S.card) + δ * B ^ S.card :=
        add_le_add (mul_le_mul (hf a (Finset.mem_insert_self _ _)) hrec
          (abs_nonneg _) (by linarith))
          (mul_le_mul (hdiff a (Finset.mem_insert_self _ _)) hprod (abs_nonneg _) hδ)
      _ = (S.card : ℝ) * δ * B ^ (S.card + 1) + δ * B ^ S.card := by rw [pow_succ]; ring
      _ ≤ (S.card : ℝ) * δ * B ^ (S.card + 1) + δ * B ^ (S.card + 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ _)) hδ)
      _ = _ := by push_cast; ring

theorem abs_pow_sub_pow_box_bound {x y B δ : ℝ} {n s : ℕ}
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) (hx : |x| ≤ B) (hy : |y| ≤ B)
    (hxy : |x - y| ≤ δ) (hn : n ≤ s) :
    |x ^ n - y ^ n| ≤ δ * s * B ^ s := by
  apply (abs_pow_sub_pow_le x y n).trans
  apply mul_le_mul (mul_le_mul hxy (Nat.cast_le.mpr hn) (Nat.cast_nonneg _) hδ)
  · exact (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _).trans
      (pow_le_pow_right₀ hB (by omega))
  · positivity
  · positivity

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_finset_prod_sub_prod_le {ι : Type*} (S : Finset ι) (f g : ι → ℂ)
    {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ i ∈ S, ‖f i‖ ≤ B) (hg : ∀ i ∈ S, ‖g i‖ ≤ B)
    (hdiff : ∀ i ∈ S, ‖f i - g i‖ ≤ δ) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ S.card * δ * B ^ S.card := by
  classical
  revert hf hg hdiff
  induction S using Finset.induction_on with
  | empty => intro _ _ _; simp
  | @insert a S ha ih =>
    intro hf hg hdiff
    have hrec := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hdiff i (Finset.mem_insert_of_mem hi))
    have hprod : ‖∏ i ∈ S, g i‖ ≤ B ^ S.card := by
      rw [norm_prod]
      calc
        _ ≤ ∏ _i ∈ S, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        _ = _ := by simp
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    calc
      _ = ‖f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) +
          (f a - g a) * ∏ i ∈ S, g i‖ := by congr 1; ring
      _ ≤ ‖f a‖ * ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ +
          ‖f a - g a‖ * ‖∏ i ∈ S, g i‖ := by
        simpa only [norm_mul] using norm_add_le
          (f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i)) ((f a - g a) * ∏ i ∈ S, g i)
      _ ≤ B * (S.card * δ * B ^ S.card) + δ * B ^ S.card :=
        add_le_add (mul_le_mul (hf a (Finset.mem_insert_self _ _)) hrec
          (norm_nonneg _) (zero_le_one.trans hB))
          (mul_le_mul (hdiff a (Finset.mem_insert_self _ _)) hprod (norm_nonneg _) hδ)
      _ = (S.card : ℝ) * δ * B ^ (S.card + 1) + δ * B ^ S.card := by rw [pow_succ]; ring
      _ ≤ (S.card : ℝ) * δ * B ^ (S.card + 1) + δ * B ^ (S.card + 1) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ _)) hδ)
      _ = _ := by push_cast; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem abs_prod_sub_prod_le_envelope {I : Type*} (s : Finset I) (f g : I → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤
      (∏ i ∈ s, (f i + |f i - g i|)) - ∏ i ∈ s, f i := by
  classical
  revert hf hg
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert a s ha ih =>
    intro hf hg
    have hf' := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hrec := ih hf' hg'
    have hga : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg hg'
    have hprod : (∏ i ∈ s, g i) ≤ ∏ i ∈ s, (f i + |f i - g i|) := by
      apply Finset.prod_le_prod₀ hg'
      intro i hi
      linarith [neg_abs_le (f i - g i)]
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    calc
      _ = |f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) +
          (f a - g a) * ∏ i ∈ s, g i| := by congr 1; ring
      _ ≤ f a * |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| +
          |f a - g a| * ∏ i ∈ s, g i := by
        simpa only [abs_mul, abs_of_nonneg (hf a (Finset.mem_insert_self _ _)),
          abs_of_nonneg hga] using abs_add_le
            (f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i))
            ((f a - g a) * ∏ i ∈ s, g i)
      _ ≤ f a * ((∏ i ∈ s, (f i + |f i - g i|)) - ∏ i ∈ s, f i) +
          |f a - g a| * ∏ i ∈ s, (f i + |f i - g i|) :=
        add_le_add (mul_le_mul_of_nonneg_left hrec (hf a (Finset.mem_insert_self _ _)))
          (mul_le_mul_of_nonneg_left hprod (abs_nonneg _))
      _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def uniformProductAccuracy (N : ℕ) (C δ : ℝ) : ℝ :=
  min 1 (δ / (((N : ℝ) + 1) * (C + 2) ^ N))

theorem uniformProductAccuracy_spec (N : ℕ) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    0 < uniformProductAccuracy N C δ ∧ uniformProductAccuracy N C δ ≤ 1 ∧
      (N : ℝ) * uniformProductAccuracy N C δ * (C + 2) ^ N ≤ δ := by
  have hD : 0 < ((N : ℝ) + 1) * (C + 2) ^ N := by positivity
  have he : 0 < uniformProductAccuracy N C δ := lt_min zero_lt_one (div_pos hδ hD)
  refine ⟨he, min_le_left _ _, ?_⟩
  have hbound : uniformProductAccuracy N C δ * (((N : ℝ) + 1) * (C + 2) ^ N) ≤ δ :=
    (le_div_iff₀ hD).mp (min_le_right _ _)
  have hp : 0 ≤ uniformProductAccuracy N C δ * (C + 2) ^ N := by positivity
  nlinarith

theorem norm_prod_sub_prod_le_uniform_accuracy {A : Type*} [Fintype A]
    (N : ℕ) (hcard : Fintype.card A ≤ N) {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (f g : A → ℂ) (hg : ∀ a, ‖g a‖ ≤ C)
    (herr : ∀ a, ‖f a - g a‖ ≤ uniformProductAccuracy N C δ) :
    ‖(∏ a, f a) - ∏ a, g a‖ ≤ δ := by
  obtain ⟨he0, he1, heδ⟩ := uniformProductAccuracy_spec N hC hδ
  have hB : 1 ≤ C + 2 := by linarith
  have hf (a : A) : ‖f a‖ ≤ C + 2 := by
    have hn : ‖f a‖ ≤ ‖f a - g a‖ + ‖g a‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f a - g a) (g a)
    linarith [herr a, hg a]
  have hprod := norm_finset_prod_sub_prod_le Finset.univ f g hB he0.le
    (fun a _ => hf a) (fun a _ => (hg a).trans (by linarith)) (fun a _ => herr a)
  have hc : (Fintype.card A : ℝ) ≤ N := by exact_mod_cast hcard
  calc
    _ ≤ (Fintype.card A : ℝ) * uniformProductAccuracy N C δ * (C + 2) ^ Fintype.card A := by
      simpa only [Finset.card_univ] using hprod
    _ ≤ (N : ℝ) * uniformProductAccuracy N C δ * (C + 2) ^ N :=
      mul_le_mul (mul_le_mul_of_nonneg_right hc he0.le)
        (pow_le_pow_right₀ hB hcard) (pow_nonneg (by linarith) _) (by positivity)
    _ ≤ δ := heδ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmoothSublevelCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ContDiff NNReal

theorem exists_smooth_scalar_cutoff :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, |x| ≤ 1 / 2 → χ x = 1) ∧
      (∀ x, 3 / 4 ≤ |x| → χ x = 0) ∧ LipschitzWith A χ := by
  let f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hsmooth : ContDiff ℝ 1 f := f.contDiff
  obtain ⟨A, hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport f.hasCompactSupport hsmooth one_ne_zero
  refine ⟨A + 1, by simp, f, f.contDiff, fun x => ⟨f.nonneg, f.le_one⟩, ?_, ?_, ?_⟩
  · intro x hx
    apply f.one_of_mem_closedBall
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hx
  · intro x hx
    apply f.zero_of_le_dist
    simpa only [Real.dist_eq, sub_zero] using hx
  · exact hA.weaken (by simp)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal ContDiff

theorem exists_smooth_sublevel_cutoff :
    ∃ A : ℝ≥0, 1 ≤ A ∧ ∃ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧ (∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t, |t| ≤ 1 → ψ t = 0) ∧
      (∀ t, 2 ≤ |t| → ψ t = 1) ∧ LipschitzWith A ψ := by
  obtain ⟨A, hA, χ, hs, hrange, hone, hzero, hLip⟩ := exists_smooth_scalar_cutoff
  refine ⟨A, hA, fun t => 1 - χ (t / 2), ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub (hs.comp (contDiff_id.div_const 2))
  · intro t
    exact ⟨sub_nonneg.mpr (hrange _).2, by linarith [(hrange (t / 2)).1]⟩
  · intro t ht
    have ht' : |t / 2| ≤ 1 / 2 := by rw [abs_div]; norm_num; linarith
    simp only [hone (t / 2) ht', sub_self]
  · intro t ht
    have ht' : 3 / 4 ≤ |t / 2| := by rw [abs_div]; norm_num; linarith
    simp only [hzero (t / 2) ht', sub_zero]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hLip.dist_le_mul (x / 2) (y / 2)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    rw [Real.dist_eq, Real.dist_eq]
    have heq : (1 - χ (x / 2)) - (1 - χ (y / 2)) = -(χ (x / 2) - χ (y / 2)) := by ring
    rw [heq, abs_neg]
    exact h.trans (by nlinarith [A.coe_nonneg, abs_nonneg (x - y)])

noncomputable def sublevelCutoff {E : Type*} (ψ : ℝ → ℝ) (r : ℝ) (d : E → ℝ) (x : E) : ℝ :=
  ψ (d x / r)

theorem sublevelCutoff_range {E : Type*} (ψ : ℝ → ℝ)
    (hψ : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1) (r : ℝ) (d : E → ℝ) (x : E) :
    sublevelCutoff ψ r d x ∈ Set.Icc (0 : ℝ) 1 := hψ _

theorem sublevelCutoff_eq_zero {E : Type*} (ψ : ℝ → ℝ)
    (hψ : ∀ t, |t| ≤ 1 → ψ t = 0) {r : ℝ} (hr : 0 < r)
    (d : E → ℝ) {x : E} (hx : |d x| ≤ r) : sublevelCutoff ψ r d x = 0 := by
  apply hψ
  rw [abs_div, abs_of_pos hr]
  exact (div_le_one hr).mpr hx

theorem sublevelCutoff_eq_one {E : Type*} (ψ : ℝ → ℝ)
    (hψ : ∀ t, 2 ≤ |t| → ψ t = 1) {r : ℝ} (hr : 0 < r)
    (d : E → ℝ) {x : E} (hx : 2 * r ≤ |d x|) : sublevelCutoff ψ r d x = 1 := by
  apply hψ
  rw [abs_div, abs_of_pos hr]
  exact (le_div_iff₀ hr).mpr hx

theorem sublevelCutoff_tsupport_subset {E : Type*} [TopologicalSpace E]
    (ψ : ℝ → ℝ) (hψ : ∀ t, |t| ≤ 1 → ψ t = 0) {r : ℝ} (hr : 0 < r)
    (d : E → ℝ) (hd : Continuous d) :
    tsupport (sublevelCutoff ψ r d) ⊆ {x | r ≤ |d x|} := by
  apply closure_minimal _ (isClosed_le continuous_const hd.abs)
  intro x hx
  change r ≤ |d x|
  by_contra! h
  exact hx (sublevelCutoff_eq_zero ψ hψ hr d h.le)

theorem contDiff_sublevelCutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (r : ℝ) (d : E → ℝ)
    (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (sublevelCutoff ψ r d) :=
  hψ.comp (hd.div_const r)

theorem sublevelCutoff_fderiv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (A : ℝ≥0) (hLip : LipschitzWith A ψ)
    {r : ℝ} (hr : 0 < r) (d : E → ℝ) {x : E} (hd : DifferentiableAt ℝ d x) :
    ‖fderiv ℝ (sublevelCutoff ψ r d) x‖ ≤ (A : ℝ) / r * ‖fderiv ℝ d x‖ := by
  have hψd : DifferentiableAt ℝ ψ (r⁻¹ • d x) := hψ.differentiable (by norm_num) |>.differentiableAt
  have heq : sublevelCutoff ψ r d = ψ ∘ (fun y => r⁻¹ • d y) := by
    ext y
    simp only [sublevelCutoff, Function.comp_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [heq]
  change ‖fderiv ℝ (ψ ∘ (r⁻¹ • d)) x‖ ≤ _
  rw [fderiv_comp x hψd (hd.const_smul r⁻¹), fderiv_const_smul hd]
  calc
    _ ≤ ‖fderiv ℝ ψ (r⁻¹ • d x)‖ * ‖r⁻¹ • fderiv ℝ d x‖ :=
      (fderiv ℝ ψ (r⁻¹ • d x)).opNorm_comp_le _
    _ ≤ (A : ℝ) * ‖r⁻¹ • fderiv ℝ d x‖ :=
      mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ChartCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open Set
open scoped NNReal

noncomputable def chartCutoff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) (x : X) : ℝ := by
  classical
  exact if x ∈ e.target then ψ (e.symm x) else 0

theorem chartCutoff_apply {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) {v : E} (hv : v ∈ e.source) :
    chartCutoff e ψ (e v) = ψ v := by
  simp only [chartCutoff, ite_eq_left (e.map_source hv), e.left_inv hv]

theorem chartCutoff_range {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) (hψ : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) (x : X) :
    0 ≤ chartCutoff e ψ x ∧ chartCutoff e ψ x ≤ 1 := by
  classical
  by_cases hx : x ∈ e.target
  · simpa only [chartCutoff, ite_eq_left hx] using hψ (e.symm x)
  · simp only [chartCutoff, ite_eq_right hx, le_refl, zero_le_one, and_self]

theorem tsupport_chartCutoff_subset {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) {S : Set E}
    (hS : IsCompact S) (hsource : S ⊆ e.source) (hsupport : Function.support ψ ⊆ S) :
    tsupport (chartCutoff e ψ) ⊆ e '' S := by
  classical
  apply closure_minimal ?_ (hS.image_of_continuousOn (e.continuousOn.mono hsource)).isClosed
  intro x hx
  have hxt : x ∈ e.target := by
    by_contra h
    exact hx (by simp only [chartCutoff, ite_eq_right h])
  refine ⟨e.symm x, hsupport ?_, e.right_inv hxt⟩
  simpa only [Function.mem_support, chartCutoff, ite_eq_left hxt] using hx

theorem hasCompactSupport_chartCutoff {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) {S : Set E}
    (hS : IsCompact S) (hsource : S ⊆ e.source) (hsupport : Function.support ψ ⊆ S) :
    HasCompactSupport (chartCutoff e ψ) :=
  (hS.image_of_continuousOn (e.continuousOn.mono hsource)).of_isClosed_subset
    isClosed_closure (tsupport_chartCutoff_subset e ψ hS hsource hsupport)

theorem lipschitz_chartCutoff {E X : Type*} [MetricSpace E] [MetricSpace X]
    (e : OpenPartialHomeomorph E X) (ψ : E → ℝ) (A K δ : ℝ≥0) (hδ : 0 < δ)
    (hψ : ∀ v, 0 ≤ ψ v ∧ ψ v ≤ 1) (hLip : LipschitzWith A ψ)
    (hInv : LipschitzOnWith K e.symm e.target)
    (hgap : ∀ x ∈ e.target, ψ (e.symm x) ≠ 0 → ∀ y ∉ e.target, (δ : ℝ) ≤ dist x y) :
    LipschitzWith (A * K + 1 / δ) (chartCutoff e ψ) := by
  classical
  have hδ' : (0 : ℝ) < δ := hδ
  have hcross (x) (hx : x ∈ e.target) (y) (hy : y ∉ e.target) :
      dist (ψ (e.symm x)) 0 ≤ ((A * K + 1 / δ : ℝ≥0) : ℝ) * dist x y := by
    by_cases hz : ψ (e.symm x) = 0
    · rw [hz, dist_self]
      positivity
    · have hd := hgap x hx hz y hy
      calc
        _ = ψ (e.symm x) := by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hψ _).1]
        _ ≤ 1 := (hψ _).2
        _ ≤ (1 / (δ : ℝ)) * dist x y := by
          have hd' := (div_le_div_iff_of_pos_right hδ').mpr hd
          simpa only [div_self (ne_of_gt hδ'), one_div_mul_eq_div] using hd'
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right ?_ dist_nonneg
          simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one]
          exact le_add_of_nonneg_left (mul_nonneg A.coe_nonneg K.coe_nonneg)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x ∈ e.target <;> by_cases hy : y ∈ e.target
  · simp only [chartCutoff, ite_eq_left hx, ite_eq_left hy]
    calc
      _ ≤ (A : ℝ) * dist (e.symm x) (e.symm y) := hLip.dist_le_mul _ _
      _ ≤ (A : ℝ) * ((K : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hInv.dist_le_mul x hx y hy) A.coe_nonneg
      _ ≤ _ := by
        simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one]
        nlinarith [mul_nonneg (one_div_nonneg.mpr δ.coe_nonneg) (dist_nonneg (x := x) (y := y))]
  · simpa only [chartCutoff, ite_eq_left hx, ite_eq_right hy] using hcross x hx y hy
  · simpa only [chartCutoff, ite_eq_right hx, ite_eq_left hy, dist_comm] using hcross y hy x hx
  · simp only [chartCutoff, ite_eq_right hx, ite_eq_right hy, dist_self]
    positivity

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CompactSmoothApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ContDiff
open MeasureTheory

theorem exists_compact_smooth_uniform_approx {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ)
    (hf : Continuous f) (hs : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ ∀ x, ‖g x - f x‖ ≤ ε := by
  obtain ⟨u, hu, huf⟩ := (hs.uniformContinuous_of_continuous hf).exists_contDiff_dist_le hε
  obtain ⟨R, hR, hbound⟩ := hs.isCompact.isBounded.exists_pos_norm_le
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  have hfix (x : E) : χ x * f x = f x := by
    by_cases hx : f x = 0
    · simp only [hx, mul_zero]
    · have hχ : χ x = 1 := χ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hbound x (subset_tsupport f hx))
      rw [hχ, one_mul]
  refine ⟨fun x => χ x * u x, χ.contDiff.mul hu, χ.hasCompactSupport.mul_right, ?_⟩
  intro x
  calc
    ‖χ x * u x - f x‖ = ‖χ x * (u x - f x)‖ := by rw [mul_sub, hfix]
    _ = χ x * ‖u x - f x‖ := by rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
    _ ≤ χ x * ε := mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using (huf x).le) χ.nonneg
    _ ≤ ε := mul_le_of_le_one_left hε.le χ.le_one

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitTestClipping
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

def unitTestClip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem unitTestClip_continuous : Continuous unitTestClip :=
  continuous_const.max (continuous_const.min continuous_id)

theorem unitTestClip_mem (x : ℝ) : unitTestClip x ∈ Set.Icc (-1 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem unitTestClip_zero : unitTestClip 0 = 0 := by norm_num [unitTestClip]

theorem unitTestClip_error {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    |x - unitTestClip y| ≤ |x - y| := by
  have hx' := abs_le.mp hx
  by_cases hy : y ≤ -1
  · have hmin : min 1 y = y := min_eq_right (by linarith)
    rw [unitTestClip, hmin, max_eq_left hy,
      abs_of_nonneg (by linarith : 0 ≤ x - -1), abs_of_nonneg (by linarith : 0 ≤ x - y)]
    linarith
  · by_cases hy' : 1 ≤ y
    · rw [unitTestClip, min_eq_left hy', max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        abs_of_nonpos (by linarith : x - 1 ≤ 0), abs_of_nonpos (by linarith : x - y ≤ 0)]
      linarith
    · rw [unitTestClip, min_eq_right (le_of_not_ge hy'), max_eq_right (le_of_not_ge hy)]

theorem exists_continuous_unit_test_l1 {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] [R1Space X] [WeaklyLocallyCompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.Regular] (f : X → ℝ)
    (hf : Measurable f) (hbound : ∀ x, ‖f x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
      Integrable g μ ∧ (∫ x, ‖f x - g x‖ ∂μ) ≤ ε := by
  have hfi : Integrable f μ := (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)
  obtain ⟨u, hus, herr, huc, hui⟩ := hfi.exists_hasCompactSupport_integral_sub_le hε
  let g := fun x => unitTestClip (u x)
  have hgc : Continuous g := unitTestClip_continuous.comp huc
  have hgb : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact unitTestClip_mem (u x)
  have hgi : Integrable g μ := (integrable_const (1 : ℝ)).mono' hgc.aestronglyMeasurable
    (Filter.Eventually.of_forall hgb)
  refine ⟨g, hgc, hus.comp_left unitTestClip_zero, hgb, hgi, ?_⟩
  apply (integral_mono (hfi.sub hgi).norm (hfi.sub hui).norm ?_).trans herr
  intro x
  exact unitTestClip_error (by simpa only [Real.norm_eq_abs] using hbound x) (u x)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalSliceCost
noncomputable section
namespace OAI

section

namespace Erdos3

def PhysicalSubbox {σ : Type*} (parent : σ → ℤ) (H : σ → ℕ)
    (lo : σ → ℤ) (N : σ → ℕ) : Prop :=
  ∀ j, parent j ≤ lo j ∧ lo j + N j ≤ parent j + H j

theorem PhysicalSubbox.length_le {σ : Type*} {parent lo : σ → ℤ} {H N : σ → ℕ}
    (h : PhysicalSubbox parent H lo N) (j : σ) : N j ≤ H j := by
  have hj := h j
  omega

theorem PhysicalSubbox.refl {σ : Type*} (lo : σ → ℤ) (N : σ → ℕ) :
    PhysicalSubbox lo N lo N := fun _ => ⟨le_rfl, le_rfl⟩

def ResidueSliceLogCostLE {σ : Type*} (H : σ → ℕ) (lo : σ → ℤ) (N : σ → ℕ)
    (M : ℕ) (a : σ → ℤ) (P : ℝ) : Prop :=
  ∀ j, Real.exp (-P) * (H j : ℝ) ≤ (residueIndexLength (lo j) (lo j + N j) M (a j) : ℝ)

theorem ResidueSliceLogCostLE.mono {σ : Type*} {H N : σ → ℕ} {lo a : σ → ℤ}
    {M : ℕ} {P Q : ℝ} (h : ResidueSliceLogCostLE H lo N M a P) (hPQ : P ≤ Q) :
    ResidueSliceLogCostLE H lo N M a Q := by
  intro j
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hPQ))
    (Nat.cast_nonneg (H j))).trans (h j)

theorem residueSliceLogCostLE_of_bounds {σ : Type*}
    (H N : σ → ℕ) (lo a : σ → ℤ) (M : ℕ) (A B : ℝ)
    (hM : 0 < M) (hmodulus : (M : ℝ) ≤ Real.exp B)
    (hwidth : ∀ j, Real.exp (-A) * (H j : ℝ) ≤ (N j : ℝ))
    (hlarge : ∀ j, Real.exp (B + 2) ≤ (N j : ℝ)) :
    ResidueSliceLogCostLE H lo N M a (A + B + 2) := by
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have htwomodulus : 2 * (M : ℝ) ≤ Real.exp (B + 2) := by
    calc
      2 * (M : ℝ) ≤ 2 * Real.exp B := mul_le_mul_of_nonneg_left hmodulus (by norm_num)
      _ ≤ Real.exp 2 * Real.exp B := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = Real.exp (B + 2) := by rw [← Real.exp_add, add_comm]
  have hpaid : 2 * (M : ℝ) * Real.exp (-(A + B + 2)) ≤ Real.exp (-A) := by
    calc
      _ ≤ Real.exp (B + 2) * Real.exp (-(A + B + 2)) :=
        mul_le_mul_of_nonneg_right htwomodulus (Real.exp_pos _).le
      _ = Real.exp (-A) := by rw [← Real.exp_add]; congr 1; ring
  intro j
  have hhalf := (residueIndexLength_half_width (lo j) (a j) (N j) M hM
    (htwomodulus.trans (hlarge j))).2
  have hpaidH := mul_le_mul_of_nonneg_right hpaid (Nat.cast_nonneg (H j))
  apply le_of_mul_le_mul_left (a := 2 * (M : ℝ)) _ (by positivity)
  nlinarith [hwidth j]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ShortIntegerDifference
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_short_integer_difference (D : Finset ℤ) {H Q : ℕ} (hQ : 0 < Q)
    (hD : ∀ h ∈ D, |h| ≤ (H : ℤ)) (hcard : 2 * H / Q + 1 < D.card) :
    ∃ x ∈ D, ∃ y ∈ D, x < y ∧ y - x < (Q : ℤ) := by
  let f : ℤ → ℤ := fun h => (h + (H : ℤ)) / (Q : ℤ)
  let B := Finset.Icc (0 : ℤ) ((2 * H / Q : ℕ) : ℤ)
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hmap : ∀ h ∈ D, f h ∈ B := by
    intro h hh
    have hd := abs_le.mp (hD h hh)
    simp only [B, f, Finset.mem_Icc]
    constructor
    · exact Int.ediv_nonneg (by omega) hQ'.le
    · have hl : h + (H : ℤ) ≤ ((2 * H : ℕ) : ℤ) := by omega
      exact_mod_cast Int.ediv_le_ediv hQ' hl
  have hB : B.card = 2 * H / Q + 1 := by
    simp only [B, Int.card_Icc, sub_zero]
    norm_cast
  obtain ⟨x, hx, y, hy, hxy, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rwa [hB] : B.card < D.card) hmap
  have hdif : |x - y| < (Q : ℤ) := by
    have hxrem := Int.emod_nonneg (x + (H : ℤ)) (by omega : (Q : ℤ) ≠ 0)
    have hyrem := Int.emod_nonneg (y + (H : ℤ)) (by omega : (Q : ℤ) ≠ 0)
    have hxlt := Int.emod_lt_of_pos (x + (H : ℤ)) hQ'
    have hylt := Int.emod_lt_of_pos (y + (H : ℤ)) hQ'
    have hxdiv := Int.emod_add_ediv_mul (x + (H : ℤ)) (Q : ℤ)
    have hydiv := Int.emod_add_ediv_mul (y + (H : ℤ)) (Q : ℤ)
    change (x + (H : ℤ)) / Q = (y + (H : ℤ)) / Q at heq
    rw [heq] at hxdiv
    rw [abs_lt]
    constructor <;> omega
  rcases lt_or_gt_of_ne hxy with hxy | hxy
  · exact ⟨x, hx, y, hy, hxy, by have := abs_lt.mp hdif; omega⟩
  · exact ⟨y, hy, x, hx, hxy, by have := abs_lt.mp hdif; omega⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SigmaAxisCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {D : Type*} [Fintype D] (I : D → Type*) [∀ d, Fintype (I d)]

noncomputable def sigmaAxisCoordinates : ((Σ d, I d) → ℝ) ≃L[ℝ] (∀ d, I d → ℝ) where
  toLinearEquiv :=
    { toFun := fun x d i => x ⟨d, i⟩
      invFun := fun x s => x s.1 s.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def sigmaAxisProjection (d : D) : ((Σ d, I d) → ℝ) →L[ℝ] (I d → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj ⟨d, i⟩)

omit [Fintype D] [∀ d, Fintype (I d)] in
theorem sigmaAxisProjection_apply (d : D) (x : (Σ d, I d) → ℝ) (i : I d) :
    sigmaAxisProjection I d x i = x ⟨d, i⟩ := rfl

theorem sigmaAxisProjection_norm_apply_le (d : D) (x : (Σ d, I d) → ℝ) :
    ‖sigmaAxisProjection I d x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro i
  exact norm_le_pi_norm x ⟨d, i⟩

theorem sigmaAxisProjection_norm_le_one (d : D) : ‖sigmaAxisProjection I d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul] using sigmaAxisProjection_norm_apply_le I d x

theorem sigmaAxisCoordinates_norm_le_one : ‖(sigmaAxisCoordinates I).toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro d
  exact sigmaAxisProjection_norm_apply_le I d x

theorem sigmaAxisCoordinates_symm_norm_le_one :
    ‖(sigmaAxisCoordinates I).symm.toContinuousLinearMap‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
  intro s
  exact (norm_le_pi_norm (x s.1) s.2).trans (norm_le_pi_norm x s.1)

theorem sigmaAxisCoordinates_symm_measurePreserving :
    MeasurePreserving (sigmaAxisCoordinates I).symm volume volume := by
  refine ⟨(sigmaAxisCoordinates I).symm.continuous.measurable, ?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (sigmaAxisCoordinates I).symm.continuous.measurable (MeasurableSet.univ_pi hs)]
  have he : (sigmaAxisCoordinates I).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun d => Set.univ.pi (fun i : I d => s ⟨d, i⟩)) := by
    ext x
    constructor
    · intro hx d _ i _
      exact hx ⟨d, i⟩ (Set.mem_univ _)
    · intro hx t _
      exact hx t.1 (Set.mem_univ _) t.2 (Set.mem_univ _)
  rw [he, volume_pi_pi]
  simp only [volume_pi_pi, Fintype.prod_sigma]

theorem sigmaAxisCoordinates_measurePreserving :
    MeasurePreserving (sigmaAxisCoordinates I) volume volume :=
  (sigmaAxisCoordinates_symm_measurePreserving I).symm
    (sigmaAxisCoordinates I).symm.toHomeomorph.toMeasurableEquiv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.DivergenceSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem continuousLinearMap_coordinate_sum (L : (ι → ℝ) →L[ℝ] ℝ) (v : ι → ℝ) :
    L v = ∑ i, v i * L (Pi.single i 1) := by
  have hv : (∑ i, v i • Pi.single i (1 : ℝ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    L v = L (∑ i, v i • Pi.single i (1 : ℝ)) := congrArg L hv.symm
    _ = ∑ i, v i * L (Pi.single i 1) := by simp only [map_sum, map_smul, smul_eq_mul]

noncomputable def coordinateDivergence (Q : ι → (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ i, fderiv ℝ (Q i) x (Pi.single i 1)

theorem coordinateDivergence_continuous (Q : ι → (ι → ℝ) → ℝ)
    (hQ : ∀ i, ContDiff ℝ 1 (Q i)) : Continuous (coordinateDivergence Q) := by
  apply continuous_finsetSum
  intro i _
  exact ((hQ i).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem coordinateDivergence_hasCompactSupport (Q : ι → (ι → ℝ) → ℝ)
    (hQ : ∀ i, HasCompactSupport (Q i)) : HasCompactSupport (coordinateDivergence Q) := by
  have h := HasCompactSupport.finset_sum (s := Finset.univ)
    (fun i _ => (hQ i).fderiv_apply ℝ (Pi.single i 1))
  have heq : (∑ i, fun x => fderiv ℝ (Q i) x (Pi.single i 1)) = coordinateDivergence Q := by
    ext x
    simp [coordinateDivergence]
  rw [heq] at h
  exact h

theorem coordinate_vectorField_integration_by_parts (Q : ι → (ι → ℝ) → ℝ)
    (hQ : ∀ i, ContDiff ℝ 1 (Q i)) (hs : ∀ i, HasCompactSupport (Q i))
    (ψ : (ι → ℝ) → ℝ) (hψ : ContDiff ℝ 1 ψ) :
    (∫ x, fderiv ℝ ψ x (fun i => Q i x)) = - ∫ x, coordinateDivergence Q x * ψ x := by
  have hDQ (i : ι) : Continuous (fun x => fderiv ℝ (Q i) x (Pi.single i 1)) :=
    ((hQ i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDψ (i : ι) : Continuous (fun x => fderiv ℝ ψ x (Pi.single i 1)) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hleft (i : ι) : Integrable (fun x => Q i x * fderiv ℝ ψ x (Pi.single i 1)) :=
    ((hQ i).continuous.mul (hDψ i)).integrable_of_hasCompactSupport ((hs i).mul_right)
  have hright (i : ι) : Integrable (fun x => fderiv ℝ (Q i) x (Pi.single i 1) * ψ x) :=
    ((hDQ i).mul hψ.continuous).integrable_of_hasCompactSupport
      (((hs i).fderiv_apply ℝ (Pi.single i 1)).mul_right)
  have hprod (i : ι) : Integrable (fun x => Q i x * ψ x) :=
    ((hQ i).continuous.mul hψ.continuous).integrable_of_hasCompactSupport ((hs i).mul_right)
  have hibp (i : ι) : (∫ x, Q i x * fderiv ℝ ψ x (Pi.single i 1)) =
      -∫ x, fderiv ℝ (Q i) x (Pi.single i 1) * ψ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hright i) (hleft i) (hprod i)
      (fun x _ => (hQ i).differentiable (by norm_num) x)
      (fun x _ => hψ.differentiable (by norm_num) x)
  calc
    (∫ x, fderiv ℝ ψ x (fun i => Q i x)) =
        ∫ x, ∑ i, Q i x * fderiv ℝ ψ x (Pi.single i 1) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact continuousLinearMap_coordinate_sum _ _
    _ = ∑ i, ∫ x, Q i x * fderiv ℝ ψ x (Pi.single i 1) :=
      integral_finsetSum _ (fun i _ => hleft i)
    _ = -(∑ i, ∫ x, fderiv ℝ (Q i) x (Pi.single i 1) * ψ x) := by
      simp only [hibp, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i, fderiv ℝ (Q i) x (Pi.single i 1) * ψ x) := by
      rw [integral_finsetSum _ (fun i _ => hright i)]
    _ = -∫ x, coordinateDivergence Q x * ψ x := by
      simp only [coordinateDivergence, Finset.sum_mul]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem coordinateDivergence_tsupport_subset
    (Q : ι → (ι → ℝ) → ℝ) {K : Set (ι → ℝ)} (hK : IsClosed K)
    (hQ : ∀ i, tsupport (Q i) ⊆ K) : tsupport (coordinateDivergence Q) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  have hzero : coordinateDivergence Q x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hnot : x ∉ tsupport (fun y => fderiv ℝ (Q i) y (Pi.single i 1)) :=
      fun h => hxK (hQ i ((tsupport_fderiv_apply_subset ℝ (Pi.single i 1)) h))
    exact image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ (Q i) y (Pi.single i 1)) (x := x) hnot
  exact hx hzero

theorem integral_abs_divergence_eq_setIntegral
    (Q : ι → (ι → ℝ) → ℝ) (w : (ι → ℝ) → ℝ) (hQ : ∀ i, tsupport (Q i) ⊆ tsupport w)
    {s : Set (ι → ℝ)} (hs : tsupport w ⊆ s) :
    (∫ x, |coordinateDivergence Q x|) = ∫ x in s, |coordinateDivergence Q x| := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h =>
    hx (hs (coordinateDivergence_tsupport_subset Q (isClosed_tsupport w) hQ h))), abs_zero]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SmoothProbabilityProfile
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff

noncomputable def probabilityProfileBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

noncomputable def smoothProbabilityProfile : ℝ → ℝ :=
  probabilityProfileBump.normed volume

theorem smoothProbabilityProfile_contDiff : ContDiff ℝ ∞ smoothProbabilityProfile :=
  probabilityProfileBump.contDiff_normed

theorem smoothProbabilityProfile_compact : HasCompactSupport smoothProbabilityProfile :=
  probabilityProfileBump.hasCompactSupport_normed

theorem smoothProbabilityProfile_range (x : ℝ) :
    0 ≤ smoothProbabilityProfile x ∧ smoothProbabilityProfile x ≤ 1 := by
  refine ⟨probabilityProfileBump.nonneg_normed x, ?_⟩
  have h := probabilityProfileBump.normed_le_div_measure_closedBall_rIn volume x
  norm_num [probabilityProfileBump] at h
  exact h

theorem smoothProbabilityProfile_zero (x : ℝ) (hx : 3 / 4 ≤ |x|) :
    smoothProbabilityProfile x = 0 := by
  have h : probabilityProfileBump x = 0 := probabilityProfileBump.zero_of_le_dist
    (by simpa only [probabilityProfileBump, Real.dist_eq, sub_zero] using hx)
  simp only [smoothProbabilityProfile, ContDiffBump.normed_def, h, zero_div]

theorem smoothProbabilityProfile_zero_outside (x : ℝ) (hx : 1 < |x|) :
    smoothProbabilityProfile x = 0 :=
  smoothProbabilityProfile_zero x (by linarith)

theorem smoothProbabilityProfile_integral : (∫ x, smoothProbabilityProfile x) = 1 :=
  probabilityProfileBump.integral_normed

theorem smoothProbabilityProfile_pos_zero : 0 < smoothProbabilityProfile 0 := by
  have h : probabilityProfileBump 0 = 1 := probabilityProfileBump.one_of_mem_closedBall
    (by simp [probabilityProfileBump])
  change 0 < probabilityProfileBump 0 / ∫ x, probabilityProfileBump x
  rw [h]
  exact one_div_pos.mpr probabilityProfileBump.integral_pos

theorem exists_smoothProbabilityProfile_lipschitz :
    ∃ A : ℝ≥0, 1 ≤ A ∧ LipschitzWith A smoothProbabilityProfile := by
  obtain ⟨A, hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    smoothProbabilityProfile_compact (smoothProbabilityProfile_contDiff.of_le (by simp) :
      ContDiff ℝ 1 smoothProbabilityProfile) one_ne_zero
  exact ⟨A + 1, by simp, hA.weaken (by simp)⟩

noncomputable def probabilityProfileLipschitz : ℝ≥0 :=
  exists_smoothProbabilityProfile_lipschitz.choose

theorem probabilityProfileLipschitz_one_le : 1 ≤ probabilityProfileLipschitz :=
  exists_smoothProbabilityProfile_lipschitz.choose_spec.1

theorem smoothProbabilityProfile_lipschitz :
    LipschitzWith probabilityProfileLipschitz smoothProbabilityProfile :=
  exists_smoothProbabilityProfile_lipschitz.choose_spec.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealWeightPMF
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ENNReal

noncomputable def realWeightPMF {X : Type*} (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : Summable w) (hZ : 0 < ∑' x, w x) : PMF X :=
  ⟨fun x => ENNReal.ofReal (w x / ∑' y, w y), ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => div_nonneg (hw x) hZ.le) (hs.div_const _),
      tsum_div_const, div_self hZ.ne', ENNReal.ofReal_one])⟩

theorem realWeightPMF_apply {X : Type*} (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : Summable w) (hZ : 0 < ∑' x, w x) (x : X) :
    (realWeightPMF w hw hs hZ x).toReal = w x / ∑' y, w y :=
  ENNReal.toReal_ofReal (div_nonneg (hw x) hZ.le)

theorem realWeightPMF_map_fiber {X Y : Type*} (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hs : Summable w) (hZ : 0 < ∑' x, w x) (F : X → Y) (y : Y) :
    ((realWeightPMF w hw hs hZ).map F y).toReal =
      (∑' x : {x : X // F x = y}, w x.val) / ∑' x, w x := by
  classical
  have he : (realWeightPMF w hw hs hZ).map F y =
      ∑' x : {x : X // F x = y}, realWeightPMF w hw hs hZ x.val := by
    rw [PMF.map_apply]
    calc
      _ = ∑' x : X, ({a : X | F a = y} : Set X).indicator (realWeightPMF w hw hs hZ) x := by
        apply tsum_congr
        intro x
        by_cases hx : F x = y
        · simp [hx]
        · simp [hx, Ne.symm hx]
      _ = _ := (tsum_subtype ({a : X | F a = y}) (realWeightPMF w hw hs hZ)).symm
  rw [he]
  change (∑' x : {x : X // F x = y}, ENNReal.ofReal (w x.val / ∑' z, w z)).toReal = _
  let g : {x : X // F x = y} → ℝ := fun x => w x.val / ∑' z, w z
  have hg : Summable g := (hs.subtype (fun x => F x = y)).div_const _
  have hg0 (x) : 0 ≤ g x := div_nonneg (hw x.val) hZ.le
  have ht := ENNReal.ofReal_tsum_of_nonneg hg0 hg
  change (∑' x, ENNReal.ofReal (g x)).toReal = _
  rw [← ht, ENNReal.toReal_ofReal (tsum_nonneg hg0)]
  exact tsum_div_const

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalProductContinuity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Topology

theorem continuous_mul_of_local_right {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} (hf : Continuous f)
    (hg : ∀ x ∈ tsupport f, ContinuousAt g x) : Continuous (fun x => f x * g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.continuousAt.mul (hg x hx)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hx
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [hz] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TangentModelVector
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Manifold

def tangentModelVector {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {x : M} (v : TangentSpace I x) : E := v

end Erdos3

end

end OAI
end

