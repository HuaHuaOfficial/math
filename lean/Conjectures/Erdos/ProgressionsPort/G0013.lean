import Conjectures.Erdos.ProgressionsPort.G0006
import Conjectures.Erdos.ProgressionsPort.G0007
import Conjectures.Erdos.ProgressionsPort.G0008

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.PairedProductLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem uniform_two_term_sum_sort (a b : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ u, ∫ v, φ (min a b * u + max a b * v) ∂unitScalarMeasure ∂unitScalarMeasure) =
      ∫ u, ∫ v, φ (a * u + b * v) ∂unitScalarMeasure ∂unitScalarMeasure := by
  rcases le_total a b with hab | hab
  · simp only [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hab, max_eq_left hab]
    have hi : Integrable (Function.uncurry (fun u v => φ (b * u + a * v)))
        (unitScalarMeasure.prod unitScalarMeasure) := by
      apply (integrable_const C).mono'
      · exact (hφ.comp ((measurable_const.mul measurable_fst).add
          (measurable_const.mul measurable_snd))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun p => hbound (b * p.1 + a * p.2))
    have h := integral_integral_swap hi
    conv_rhs at h => arg 2; ext u; arg 2; ext v; rw [add_comm]
    exact h

variable {ι : Type*} [Fintype ι]

theorem pairedProductDensity_test_integral (φ : ℝ → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, pairedProductDensity ι x * φ x) =
      ∫ p : (ι → ℝ) × (ι → ℝ), ∫ u, ∫ v,
        φ ((∏ i, p.1 i) * u + (∏ i, p.2 i) * v)
        ∂unitScalarMeasure ∂unitScalarMeasure ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι) := by
  rw [pairedProductDensity_test_sorted φ hφ hbound]
  have hm : Measurable (fun p : (((ι → ℝ) × (ι → ℝ)) × ℝ) × ℝ =>
      φ (pairedProductShift p.1 + pairedProductWidth p.1 * p.2)) :=
    hφ.comp ((pairedProductShift_measurable.comp measurable_fst).add
      ((pairedProductWidth_measurable.comp measurable_fst).mul measurable_snd))
  have hi : Integrable (fun p : (((ι → ℝ) × (ι → ℝ)) × ℝ) × ℝ =>
      φ (pairedProductShift p.1 + pairedProductWidth p.1 * p.2))
      ((pairedProductParameterMeasure ι).prod unitScalarMeasure) :=
    (integrable_const C).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound _))
  change (∫ p, ∫ v, φ (pairedProductShift p + pairedProductWidth p * v)
      ∂unitScalarMeasure ∂((unitBoxMeasure ι).prod (unitBoxMeasure ι)).prod unitScalarMeasure) = _
  rw [integral_prod _ hi.integral_prod_left]
  apply integral_congr_ae
  filter_upwards [] with p
  simp only [pairedProductShift, pairedProductWidth, pairedAmplitude]
  exact uniform_two_term_sum_sort (∏ i, p.1 i) (∏ i, p.2 i) φ hφ hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PhasePreservingCauchySchwarz
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem mean_square_family_eq_cross_re {H Ω : Type*} [Fintype H] [Fintype Ω]
    (v : H → Ω → ℂ) :
    (𝔼 x, ‖𝔼 h, v h x‖ ^ 2) = (𝔼 h, 𝔼 k, 𝔼 x, v h x * star (v k x)).re := by
  simp_rw [square_norm_mean_eq_cross_re]
  rw [← expect_re, Finset.expect_comm]
  congr 1
  apply Finset.expect_congr rfl
  intro h _
  exact Finset.expect_comm _ _ _

theorem finite_family_cauchy_schwarz_re {H Ω : Type*} [Fintype H] [Fintype Ω]
    [Nonempty Ω] (B : Ω → ℂ) (v : H → Ω → ℂ) {M : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) :
    ‖𝔼 x, B x * (𝔼 h, v h x)‖ ^ 2 ≤
      M ^ 2 * (𝔼 h, 𝔼 k, 𝔼 x, v h x * star (v k x)).re := by
  have hcs := norm_expect_mul_star_sq_le B (fun x => star (𝔼 h, v h x))
  simp only [star_star, norm_star] at hcs
  have hBM : (𝔼 x, ‖B x‖ ^ 2) ≤ M ^ 2 :=
    (Finset.expect_le_expect (fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)).trans_eq (Fintype.expect_const _)
  rw [← mean_square_family_eq_cross_re]
  exact hcs.trans (mul_le_mul_of_nonneg_right hBM
    (Finset.expect_nonneg (fun x _ => sq_nonneg _)))

theorem norm_expect_sq_le_expect_norm_sq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (v : Ω → ℂ) : ‖𝔼 x, v x‖ ^ 2 ≤ 𝔼 x, ‖v x‖ ^ 2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) 2).trans
    (expect_square_le (fun x => ‖v x‖))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SlicedPairAmplitude
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

structure SlicedProductBlock (ι : Type*) where
  coefficient : ℝ
  lower : ι → ℝ
  width : ι → ℝ
  lastLower : ℝ
  lastWidth : ℝ

namespace SlicedProductBlock

variable {ι : Type*} [Fintype ι]

structure Admissible (B : SlicedProductBlock ι) : Prop where
  coefficient_ne_zero : B.coefficient ≠ 0
  lower_nonneg : ∀ i, 0 ≤ B.lower i
  width_pos : ∀ i, 0 < B.width i
  lastWidth_pos : 0 < B.lastWidth

noncomputable def prefixProduct (B : SlicedProductBlock ι) (x : ι → ℝ) : ℝ :=
  ∏ i, (B.lower i + B.width i * x i)

noncomputable def value (B : SlicedProductBlock ι) (x : ι → ℝ) (u : ℝ) : ℝ :=
  B.coefficient * B.prefixProduct x * (B.lastLower + B.lastWidth * u)

noncomputable def slope (B : SlicedProductBlock ι) (x : ι → ℝ) : ℝ :=
  B.coefficient * B.lastWidth * B.prefixProduct x

noncomputable def base (B : SlicedProductBlock ι) (x : ι → ℝ) : ℝ :=
  B.coefficient * B.lastLower * B.prefixProduct x

noncomputable def volumeScale (B : SlicedProductBlock ι) : ℝ :=
  |B.coefficient| * B.lastWidth * ∏ i, B.width i

theorem value_eq (B : SlicedProductBlock ι) (x : ι → ℝ) (u : ℝ) :
    B.value x u = B.base x + B.slope x * u := by
  unfold value base slope
  ring

theorem prefixProduct_continuous (B : SlicedProductBlock ι) : Continuous B.prefixProduct := by
  unfold prefixProduct
  fun_prop

theorem slope_continuous (B : SlicedProductBlock ι) : Continuous B.slope :=
  continuous_const.mul B.prefixProduct_continuous

theorem base_continuous (B : SlicedProductBlock ι) : Continuous B.base :=
  continuous_const.mul B.prefixProduct_continuous

theorem volumeScale_pos {B : SlicedProductBlock ι} (hB : B.Admissible) : 0 < B.volumeScale :=
  mul_pos (mul_pos (abs_pos.mpr hB.coefficient_ne_zero) hB.lastWidth_pos)
    (Finset.prod_pos (fun i _ => hB.width_pos i))

theorem prefixProduct_nonneg {B : SlicedProductBlock ι} (hB : B.Admissible)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ B.prefixProduct x :=
  Finset.prod_nonneg (fun i _ => add_nonneg (hB.lower_nonneg i)
    (mul_nonneg (hB.width_pos i).le (hx i).1.le))

theorem slope_lower {B : SlicedProductBlock ι} (hB : B.Admissible)
    {x : ι → ℝ} (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) :
    B.volumeScale * (∏ i, x i) ≤ |B.slope x| := by
  have hp : (∏ i, B.width i) * (∏ i, x i) ≤ B.prefixProduct x := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (hB.width_pos i).le (hx i).1.le)
      (fun i _ => le_add_of_nonneg_left (hB.lower_nonneg i))
  have h := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (abs_nonneg B.coefficient) hB.lastWidth_pos.le)
  simpa only [volumeScale, slope, abs_mul, abs_of_pos hB.lastWidth_pos,
    abs_of_nonneg (prefixProduct_nonneg hB hx), mul_assoc] using h

theorem volumeScale_lower {B : SlicedProductBlock ι} {c δ : ℝ} (_hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hcoeff : c ≤ |B.coefficient|) (hlast : δ ≤ B.lastWidth) (hwidth : ∀ i, δ ≤ B.width i) :
    c * δ ^ (Fintype.card ι + 1) ≤ B.volumeScale := by
  have hp : δ ^ Fintype.card ι ≤ ∏ i, B.width i := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => hδ) (fun i _ => hwidth i)
    simpa only [Finset.prod_const, Finset.card_univ] using h
  have h := mul_le_mul (mul_le_mul hcoeff hlast hδ (abs_nonneg _)) hp
    (pow_nonneg hδ _) (mul_nonneg (abs_nonneg _) (hδ.trans hlast))
  simpa only [volumeScale, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h

end SlicedProductBlock

end Erdos3

end

section

namespace Erdos3.SlicedProductBlock

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def pairScale (A B : SlicedProductBlock ι) : ℝ := min A.volumeScale B.volumeScale

noncomputable def pairWidth (A B : SlicedProductBlock ι) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  max |A.slope p.1| |B.slope p.2|

theorem pairScale_pos {A B : SlicedProductBlock ι} (hA : A.Admissible) (hB : B.Admissible) :
    0 < pairScale A B := lt_min (volumeScale_pos hA) (volumeScale_pos hB)

theorem pairWidth_measurable (A B : SlicedProductBlock ι) : Measurable (pairWidth A B) :=
  ((A.slope_continuous.measurable.comp measurable_fst).abs).max
    (B.slope_continuous.measurable.comp measurable_snd).abs

theorem pairWidth_lower {A B : SlicedProductBlock ι} (hA : A.Admissible) (hB : B.Admissible) :
    ∀ᵐ p ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι),
      pairScale A B * pairedAmplitude p ≤ pairWidth A B p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (unitBoxMeasure_ae (ι := ι)),
    Measure.quasiMeasurePreserving_snd.ae (unitBoxMeasure_ae (ι := ι))] with p hp hq
  have hleft : pairScale A B * (∏ i, p.1 i) ≤ |A.slope p.1| :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.prod_nonneg (fun i _ => (hp i).1.le))).trans
      (slope_lower hA hp)
  have hright : pairScale A B * (∏ i, p.2 i) ≤ |B.slope p.2| :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.prod_nonneg (fun i _ => (hq i).1.le))).trans
      (slope_lower hB hq)
  change pairScale A B * max (∏ i, p.1 i) (∏ i, p.2 i) ≤ _
  rw [mul_max_of_nonneg _ _ (pairScale_pos hA hB).le]
  exact max_le_max hleft hright

theorem pairWidth_pos {A B : SlicedProductBlock ι} (hA : A.Admissible) (hB : B.Admissible) :
    ∀ᵐ p ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι), 0 < pairWidth A B p := by
  filter_upwards [pairWidth_lower hA hB, pairedAmplitude_pos_ae (ι := ι)] with p hp hpos
  exact (mul_pos (pairScale_pos hA hB) hpos).trans_le hp

theorem pairWidth_inverse_bound {A B : SlicedProductBlock ι} (hA : A.Admissible) (hB : B.Admissible) :
    ∀ᵐ p ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι),
      (pairWidth A B p)⁻¹ ≤ (pairScale A B)⁻¹ * (pairedAmplitude p)⁻¹ := by
  filter_upwards [pairWidth_lower hA hB, pairedAmplitude_pos_ae (ι := ι)] with p hp hpos
  have hlow := mul_pos (pairScale_pos hA hB) hpos
  rw [← mul_inv]
  exact (inv_le_inv₀ (hlow.trans_le hp) hlow).mpr hp

theorem pairWidth_inverse_integrable {A B : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) :
    Integrable (fun p => (pairWidth A B p)⁻¹) ((unitBoxMeasure ι).prod (unitBoxMeasure ι)) := by
  apply (pairedAmplitude_inverse_integrable.const_mul (pairScale A B)⁻¹).mono'
    (pairWidth_measurable A B).inv.aestronglyMeasurable
  filter_upwards [pairWidth_inverse_bound hA hB, pairWidth_pos hA hB] with p hp hpos
  change ‖(pairWidth A B p)⁻¹‖ ≤ _
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact hp

noncomputable def pairCap (A B : SlicedProductBlock ι) : ℝ :=
  (pairScale A B)⁻¹ * 4 ^ Fintype.card ι

theorem pairCap_pos {A B : SlicedProductBlock ι} (hA : A.Admissible) (hB : B.Admissible) :
    0 < pairCap A B := mul_pos (inv_pos.mpr (pairScale_pos hA hB)) (by positivity)

theorem pairWidth_inverse_integral_le {A B : SlicedProductBlock ι}
    (hA : A.Admissible) (hB : B.Admissible) :
    (∫ p, (pairWidth A B p)⁻¹ ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι)) ≤ pairCap A B := by
  have h := integral_mono_ae (pairWidth_inverse_integrable hA hB)
    (pairedAmplitude_inverse_integrable.const_mul (pairScale A B)⁻¹) (pairWidth_inverse_bound hA hB)
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left pairedAmplitude_inverse_integral_le
    (inv_nonneg.mpr (pairScale_pos hA hB).le))

theorem pairCap_le_of_scale_lower {A B : SlicedProductBlock ι} {r : ℝ}
    (hr : 0 < r) (hA : r ≤ A.volumeScale) (hB : r ≤ B.volumeScale) :
    pairCap A B ≤ r⁻¹ * 4 ^ Fintype.card ι := by
  have hscale : r ≤ pairScale A B := le_min hA hB
  exact mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (hr.trans_le hscale) hr).mpr hscale) (by positivity)

end Erdos3.SlicedProductBlock

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialCoefficientGridDenominator
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ : Type*}

noncomputable def integralRealPolynomialSubring (σ : Type*) : Subring (MvPolynomial σ ℝ) :=
  (MvPolynomial.map (Int.castRingHom ℝ)).range

def realPolynomialCoefficientGrid (q : ℕ) (P : MvPolynomial σ ℝ) : Prop :=
  (fun m => P.coeff m) ∈ realDenominatorGrid q

theorem mem_integralRealPolynomialSubring_iff (P : MvPolynomial σ ℝ) :
    P ∈ integralRealPolynomialSubring σ ↔
      ∀ m, ∃ z : ℤ, (z : ℝ) = P.coeff m := by
  constructor
  · rintro ⟨Q, rfl⟩ m
    exact ⟨Q.coeff m, by simp [coeff_map]⟩
  · intro h
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact h m

theorem C_int_mem_integralRealPolynomialSubring (z : ℤ) :
    C (z : ℝ) ∈ integralRealPolynomialSubring σ :=
  ⟨C z, by simp⟩

theorem X_mem_integralRealPolynomialSubring (i : σ) :
    (X i : MvPolynomial σ ℝ) ∈ integralRealPolynomialSubring σ :=
  ⟨X i, by simp⟩

theorem rename_mem_integralRealPolynomialSubring {τ : Type*} (f : σ → τ)
    {P : MvPolynomial σ ℝ} (hP : P ∈ integralRealPolynomialSubring σ) :
    rename f P ∈ integralRealPolynomialSubring τ := by
  obtain ⟨Q, rfl⟩ := hP
  exact ⟨rename f Q, MvPolynomial.map_rename _ _ _⟩

theorem realPolynomialCoefficientGrid_iff (q : ℕ) (P : MvPolynomial σ ℝ) :
    realPolynomialCoefficientGrid q P ↔
      C (q : ℝ) * P ∈ integralRealPolynomialSubring σ := by
  rw [mem_integralRealPolynomialSubring_iff]
  simp only [coeff_C_mul]
  constructor
  · rintro ⟨z, hz⟩ m
    exact ⟨z m, congrFun hz m⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext hz⟩

theorem realPolynomialCoefficientGrid_add {q : ℕ} {P Q : MvPolynomial σ ℝ}
    (hP : realPolynomialCoefficientGrid q P) (hQ : realPolynomialCoefficientGrid q Q) :
    realPolynomialCoefficientGrid q (P + Q) := by
  apply (realPolynomialCoefficientGrid_iff q _).mpr
  rw [mul_add]
  exact (integralRealPolynomialSubring σ).add_mem
    ((realPolynomialCoefficientGrid_iff q P).mp hP)
    ((realPolynomialCoefficientGrid_iff q Q).mp hQ)

theorem realPolynomialCoefficientGrid_neg {q : ℕ} {P : MvPolynomial σ ℝ}
    (hP : realPolynomialCoefficientGrid q P) : realPolynomialCoefficientGrid q (-P) := by
  apply (realPolynomialCoefficientGrid_iff q _).mpr
  rw [mul_neg]
  exact (integralRealPolynomialSubring σ).neg_mem
    ((realPolynomialCoefficientGrid_iff q P).mp hP)

theorem realPolynomialCoefficientGrid_X (q : ℕ) (i : σ) :
    realPolynomialCoefficientGrid q (X i) := by
  apply (realPolynomialCoefficientGrid_iff q _).mpr
  exact (integralRealPolynomialSubring σ).mul_mem
    ⟨C (q : ℤ), by simp⟩
    (X_mem_integralRealPolynomialSubring i)

theorem realPolynomialCoefficientGrid_rename {τ : Type*} (f : σ → τ)
    {q : ℕ} {P : MvPolynomial σ ℝ} (hP : realPolynomialCoefficientGrid q P) :
    realPolynomialCoefficientGrid q (rename f P) := by
  apply (realPolynomialCoefficientGrid_iff q _).mpr
  simpa using rename_mem_integralRealPolynomialSubring f
    ((realPolynomialCoefficientGrid_iff q P).mp hP)

theorem realPolynomialCoefficientGrid_mono {q r : ℕ} (hqr : q ∣ r)
    {P : MvPolynomial σ ℝ} (hP : realPolynomialCoefficientGrid q P) :
    realPolynomialCoefficientGrid r P := by
  obtain ⟨k, rfl⟩ := hqr
  apply (realPolynomialCoefficientGrid_iff (q * k) _).mpr
  have hk : C (k : ℝ) ∈ integralRealPolynomialSubring σ := ⟨C (k : ℤ), by simp⟩
  have h := (integralRealPolynomialSubring σ).mul_mem
    hk
    ((realPolynomialCoefficientGrid_iff q P).mp hP)
  simpa [Nat.cast_mul, map_mul, mul_assoc, mul_left_comm] using h

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {U B R : Type*} [CommRing R]

noncomputable def majorShiftCoordinates (e : B → MvPolynomial U R) :
    B → MvPolynomial (U ⊕ B) R :=
  fun b => X (Sum.inr b) + rename Sum.inl (e b)

noncomputable def majorShiftSubstitution (e : B → MvPolynomial U R) :
    U ⊕ B → MvPolynomial (U ⊕ B) R :=
  Sum.elim (fun u => X (Sum.inl u)) (majorShiftCoordinates e)

noncomputable def majorSlowPolynomial (D0 : MvPolynomial B R)
    (E : MvPolynomial (U ⊕ B) R) (V : MvPolynomial B R)
    (e : B → MvPolynomial U R) : MvPolynomial (U ⊕ B) R :=
  rename Sum.inr D0 + eval₂Hom C (majorShiftSubstitution e) E -
    eval₂Hom C (majorShiftCoordinates e) V

noncomputable def majorRationalPolynomial (Q : MvPolynomial (U ⊕ B) R)
    (V : MvPolynomial B R) (a : B → MvPolynomial U R) :
    MvPolynomial (U ⊕ B) R :=
  Q + eval₂Hom C (majorShiftCoordinates (-a)) V

theorem majorShiftCoordinates_map {T : Type*} [CommRing T]
    (φ : R →+* T) (e : B → MvPolynomial U R) (j : B) :
    map φ (majorShiftCoordinates e j) =
      majorShiftCoordinates (fun i => map φ (e i)) j := by
  simp [majorShiftCoordinates, map_rename]

theorem majorRationalPolynomial_map {T : Type*} [CommRing T]
    (φ : R →+* T) (Q : MvPolynomial (U ⊕ B) R)
    (V : MvPolynomial B R) (a : B → MvPolynomial U R) :
    map φ (majorRationalPolynomial Q V a) =
      majorRationalPolynomial (map φ Q) (map φ V) (fun i => map φ (a i)) := by
  unfold majorRationalPolynomial
  rw [map_add, map_eval₂Hom]
  simp only [coe_eval₂Hom, eval₂_map_comp_C, majorShiftCoordinates_map,
    Pi.neg_apply, map_neg]
  rfl

@[simp] theorem majorShiftCoordinates_eval₂ {T : Type*} [CommRing T]
    (φ : R →+* T) (e : B → MvPolynomial U R)
    (u : U → T) (b : B → T) (j : B) :
    eval₂ φ (Sum.elim u b) (majorShiftCoordinates e j) =
      b j + eval₂ φ u (e j) := by
  simp [majorShiftCoordinates, eval₂_rename, Function.comp_def]

@[simp] theorem majorShiftSubstitution_eval₂ {T : Type*} [CommRing T]
    (φ : R →+* T) (e : B → MvPolynomial U R)
    (u : U → T) (b : B → T) (j : U ⊕ B) :
    eval₂ φ (Sum.elim u b) (majorShiftSubstitution e j) =
      Sum.elim u (fun i => b i + eval₂ φ u (e i)) j := by
  cases j <;> simp [majorShiftSubstitution]

theorem majorSlowPolynomial_eval₂ {T : Type*} [CommRing T]
    (φ : R →+* T) (D0 : MvPolynomial B R)
    (E : MvPolynomial (U ⊕ B) R) (V : MvPolynomial B R)
    (e : B → MvPolynomial U R) (u : U → T) (b : B → T) :
    eval₂ φ (Sum.elim u b) (majorSlowPolynomial D0 E V e) =
      eval₂ φ b D0 + eval₂ φ (Sum.elim u (fun i => b i + eval₂ φ u (e i))) E -
        eval₂ φ (fun i => b i + eval₂ φ u (e i)) V := by
  simp only [majorSlowPolynomial, eval₂_sub, eval₂_add, eval₂_rename,
    coe_eval₂Hom, ← eval₂_assoc, majorShiftSubstitution_eval₂,
    majorShiftCoordinates_eval₂, Function.comp_def, Sum.elim_inr]

theorem majorRationalPolynomial_eval₂ {T : Type*} [CommRing T]
    (φ : R →+* T) (Q : MvPolynomial (U ⊕ B) R)
    (V : MvPolynomial B R) (a : B → MvPolynomial U R)
    (u : U → T) (b : B → T) :
    eval₂ φ (Sum.elim u b) (majorRationalPolynomial Q V a) =
      eval₂ φ (Sum.elim u b) Q + eval₂ φ (fun i => b i - eval₂ φ u (a i)) V := by
  simp only [majorRationalPolynomial, eval₂_add, coe_eval₂Hom, ← eval₂_assoc,
    majorShiftCoordinates_eval₂, Pi.neg_apply, eval₂_neg, sub_eq_add_neg]

@[simp] theorem majorShiftCoordinates_eval (e : B → MvPolynomial U R)
    (u : U → R) (b : B → R) (j : B) :
    eval (Sum.elim u b) (majorShiftCoordinates e j) = b j + eval u (e j) := by
  simp [majorShiftCoordinates, eval_rename, Function.comp_def]

@[simp] theorem majorShiftSubstitution_eval (e : B → MvPolynomial U R)
    (u : U → R) (b : B → R) (j : U ⊕ B) :
    eval (Sum.elim u b) (majorShiftSubstitution e j) =
      Sum.elim u (fun i => b i + eval u (e i)) j := by
  cases j <;> simp [majorShiftSubstitution]

theorem majorSlowPolynomial_eval (D0 : MvPolynomial B R)
    (E : MvPolynomial (U ⊕ B) R) (V : MvPolynomial B R)
    (e : B → MvPolynomial U R) (u : U → R) (b : B → R) :
    eval (Sum.elim u b) (majorSlowPolynomial D0 E V e) =
      eval b D0 + eval (Sum.elim u (fun i => b i + eval u (e i))) E -
        eval (fun i => b i + eval u (e i)) V := by
  unfold majorSlowPolynomial
  simp only [map_sub, map_add, eval_rename]
  congr 1
  · congr 1
    change eval (Sum.elim u b) (eval₂ C (majorShiftSubstitution e) E) = _
    rw [← eval_assoc]
    simp only [Function.comp_def, majorShiftSubstitution_eval]
  · change eval (Sum.elim u b) (eval₂ C (majorShiftCoordinates e) V) = _
    rw [← eval_assoc]
    simp only [Function.comp_def, majorShiftCoordinates_eval]

theorem majorRationalPolynomial_eval (Q : MvPolynomial (U ⊕ B) R)
    (V : MvPolynomial B R) (a : B → MvPolynomial U R)
    (u : U → R) (b : B → R) :
    eval (Sum.elim u b) (majorRationalPolynomial Q V a) =
      eval (Sum.elim u b) Q + eval (fun i => b i - eval u (a i)) V := by
  unfold majorRationalPolynomial
  rw [map_add]
  congr 1
  change eval (Sum.elim u b) (eval₂ C (majorShiftCoordinates (-a)) V) = _
  rw [← eval_assoc]
  simp [Function.comp_def, sub_eq_add_neg]

theorem majorShiftCoordinates_mass_le (e : B → MvPolynomial U ℝ)
    {M : ℝ} (he : ∀ i, realPolynomialMass (e i) ≤ M) (j : B) :
    realPolynomialMass (majorShiftCoordinates e j) ≤ 1 + M := by
  apply (realPolynomialMass_add_le _ _).trans
  exact add_le_add (realPolynomialMass_X _).le
    ((realPolynomialMass_rename_le (e j) Sum.inl).trans (he j))

theorem majorShiftSubstitution_mass_le (e : B → MvPolynomial U ℝ)
    {M : ℝ} (hM : 0 ≤ M) (he : ∀ i, realPolynomialMass (e i) ≤ M)
    (j : U ⊕ B) :
    realPolynomialMass (majorShiftSubstitution e j) ≤ 1 + M := by
  cases j with
  | inl i =>
    change realPolynomialMass (X (Sum.inl i) : MvPolynomial (U ⊕ B) ℝ) ≤ _
    rw [realPolynomialMass_X]
    exact le_add_of_nonneg_right hM
  | inr i => exact majorShiftCoordinates_mass_le e he i

theorem majorSlowPolynomial_mass_le (D0 : MvPolynomial B ℝ)
    (E : MvPolynomial (U ⊕ B) ℝ) (V : MvPolynomial B ℝ)
    (e : B → MvPolynomial U ℝ) {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ i, realPolynomialMass (e i) ≤ M) {d : ℕ}
    (hE : E.totalDegree ≤ d) (hV : V.totalDegree ≤ d) :
    realPolynomialMass (majorSlowPolynomial D0 E V e) ≤
      realPolynomialMass D0 +
        (realPolynomialMass E + realPolynomialMass V) * (1 + M) ^ d := by
  have hE' := realPolynomialMass_substitution_le E (majorShiftSubstitution e)
    (show 1 ≤ 1 + M by linarith) (majorShiftSubstitution_mass_le e hM he) hE
  have hV' := realPolynomialMass_substitution_le V (majorShiftCoordinates e)
    (show 1 ≤ 1 + M by linarith) (majorShiftCoordinates_mass_le e he) hV
  unfold majorSlowPolynomial
  exact (realPolynomialMass_sub_le _ _).trans
    (((add_le_add ((realPolynomialMass_add_le _ _).trans
      (add_le_add (realPolynomialMass_rename_le D0 Sum.inr) hE')) hV')).trans
      (by ring_nf; rfl))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

variable {σ J R : Type*} [Fintype J] [CommRing R] [Module R ℝ]

@[simp] theorem coefficients_ofCoordinates_basisFun
    (Q : J → MvPolynomial σ ℝ) (α : σ →₀ ℕ) (j : J) :
    coefficients (ofCoordinates (R := R) (Pi.basisFun ℝ J) Q) α j =
      (Q j).coeff α := by
  have h := congrArg (fun polynomial : MvPolynomial σ ℝ => polynomial.coeff α)
    (coordinate_ofCoordinates (R := R) (Pi.basisFun ℝ J) Q j)
  simpa only [coeff_coordinate, LinearMap.toAddMonoidHom_coe,
    Module.Basis.coord_apply, Pi.basisFun_repr] using h

theorem coefficients_ofCoordinates_mem_realDenominatorGrid
    (Q : J → MvPolynomial σ ℝ) (q : ℕ)
    (hQ : ∀ j, realPolynomialCoefficientGrid q (Q j)) (α : σ →₀ ℕ) :
    coefficients (ofCoordinates (R := R) (Pi.basisFun ℝ J) Q) α ∈
      realDenominatorGrid q := by
  classical
  choose z hz using hQ
  refine ⟨fun j => z j α, funext fun j => ?_⟩
  change (z j α : ℝ) = (q : ℝ) *
    coefficients (ofCoordinates (R := R) (Pi.basisFun ℝ J) Q) α j
  rw [coefficients_ofCoordinates_basisFun]
  exact congrFun (hz j) α

theorem coefficients_ofCoordinates_slowBound
    (Q : J → MvPolynomial σ ℝ) (T : σ → ℝ) (S : ℝ)
    (hQ : ∀ j α, |(Q j).coeff α| ≤ S / monomialScale T α) :
    ∀ α j, |coefficients (ofCoordinates (R := R) (Pi.basisFun ℝ J) Q) α j| ≤
      S / monomialScale T α := by
  intro α j
  rw [coefficients_ofCoordinates_basisFun]
  exact hQ j α

end Erdos3.VectorPolynomial

end

section

namespace Erdos3
open MvPolynomial
open scoped BigOperators

variable {U B R : Type*} [CommRing R]

theorem polynomial_substitution_totalDegree_le_ring {I J : Type*}
    (P : MvPolynomial I R) (f : I → MvPolynomial J R) {k d : ℕ}
    (hf : ∀ i, (f i).totalDegree ≤ k) (hP : P.totalDegree ≤ d) :
    (eval₂Hom C f P).totalDegree ≤ d * k := by
  classical
  rw [coe_eval₂Hom, eval₂_eq]
  apply totalDegree_finsetSum_le
  intro α hα
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ α.support, (f i ^ α i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ α.support, α i * k := Finset.sum_le_sum (fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i)))
    _ = (α.sum fun _ n => n) * k := by rw [← Finset.sum_mul]; rfl
    _ ≤ d * k := Nat.mul_le_mul_right _ ((le_totalDegree hα).trans hP)

private theorem variable_totalDegree_le_one {I : Type*} (i : I) :
    (X i : MvPolynomial I R).totalDegree ≤ 1 := by
  cases subsingleton_or_nontrivial R with
  | inl h =>
    let := h
    have hz : (X i : MvPolynomial I R) = 0 := Subsingleton.elim _ _
    simp only [hz, totalDegree_zero, Nat.zero_le]
  | inr h =>
    let := h
    simp only [totalDegree_X, le_refl]

 theorem majorShiftCoordinates_totalDegree_le (e : B → MvPolynomial U R)
    {k : ℕ} (he : ∀ j, (e j).totalDegree ≤ k) (j : B) :
    (majorShiftCoordinates e j).totalDegree ≤ max 1 k := by
  apply (totalDegree_add _ _).trans
  exact max_le_max (variable_totalDegree_le_one _) ((totalDegree_rename_le _ _).trans (he j))

 theorem majorShiftSubstitution_totalDegree_le (e : B → MvPolynomial U R)
    {k : ℕ} (he : ∀ j, (e j).totalDegree ≤ k) (j : U ⊕ B) :
    (majorShiftSubstitution e j).totalDegree ≤ max 1 k := by
  cases j with
  | inl i => exact (variable_totalDegree_le_one (Sum.inl i)).trans (le_max_left 1 k)
  | inr j => exact majorShiftCoordinates_totalDegree_le e he j

 theorem majorSlowPolynomial_totalDegree_le
    (D₀ : MvPolynomial B R) (E : MvPolynomial (U ⊕ B) R)
    (V : MvPolynomial B R) (e : B → MvPolynomial U R) {d k : ℕ}
    (hD₀ : D₀.totalDegree ≤ d) (hE : E.totalDegree ≤ d) (hV : V.totalDegree ≤ d)
    (he : ∀ j, (e j).totalDegree ≤ k) :
    (majorSlowPolynomial D₀ E V e).totalDegree ≤ d * max 1 k := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_rename_le _ _).trans (hD₀.trans
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (le_max_left 1 k)))
    · exact polynomial_substitution_totalDegree_le_ring E _
        (majorShiftSubstitution_totalDegree_le e he) hE
  · exact polynomial_substitution_totalDegree_le_ring V _
      (majorShiftCoordinates_totalDegree_le e he) hV

 theorem majorRationalPolynomial_totalDegree_le
    (Q : MvPolynomial (U ⊕ B) R) (V : MvPolynomial B R)
    (a : B → MvPolynomial U R) {d k : ℕ}
    (hQ : Q.totalDegree ≤ d) (hV : V.totalDegree ≤ d)
    (ha : ∀ j, (a j).totalDegree ≤ k) :
    (majorRationalPolynomial Q V a).totalDegree ≤ d * max 1 k := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact hQ.trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (le_max_left 1 k))
  · exact polynomial_substitution_totalDegree_le_ring V _
      (majorShiftCoordinates_totalDegree_le (-a)
        (fun j => by simpa only [Pi.neg_apply, totalDegree_neg] using ha j)) hV

 theorem majorSlowPolynomial_totalDegree_le_square
    (D₀ : MvPolynomial B R) (E : MvPolynomial (U ⊕ B) R)
    (V : MvPolynomial B R) (e : B → MvPolynomial U R) {d : ℕ}
    (hD₀ : D₀.totalDegree ≤ d) (hE : E.totalDegree ≤ d) (hV : V.totalDegree ≤ d)
    (he : ∀ j, (e j).totalDegree ≤ d) :
    (majorSlowPolynomial D₀ E V e).totalDegree ≤ (d + 1)^2 := by
  apply (majorSlowPolynomial_totalDegree_le D₀ E V e hD₀ hE hV he).trans
  have hmax : max 1 d ≤ d + 1 := max_le (by omega) (by omega)
  calc
    d * max 1 d ≤ d * (d + 1) := Nat.mul_le_mul_left d hmax
    _ ≤ (d + 1)^2 := by nlinarith

 theorem majorRationalPolynomial_totalDegree_le_square
    (Q : MvPolynomial (U ⊕ B) R) (V : MvPolynomial B R)
    (a : B → MvPolynomial U R) {d : ℕ}
    (hQ : Q.totalDegree ≤ d) (hV : V.totalDegree ≤ d)
    (ha : ∀ j, (a j).totalDegree ≤ d) :
    (majorRationalPolynomial Q V a).totalDegree ≤ (d + 1)^2 := by
  apply (majorRationalPolynomial_totalDegree_le Q V a hQ hV ha).trans
  have hmax : max 1 d ≤ d + 1 := max_le (by omega) (by omega)
  calc
    d * max 1 d ≤ d * (d + 1) := Nat.mul_le_mul_left d hmax
    _ ≤ (d + 1)^2 := by nlinarith

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ τ : Type*}

private theorem cleared_substitution_term
    (V : MvPolynomial σ ℝ) (A : σ → MvPolynomial τ ℝ)
    (qV qA d : ℕ) (m : σ →₀ ℕ) (hm : m.sum (fun _ n => n) ≤ d) :
    C ((qV * qA ^ d : ℕ) : ℝ) *
        (C (V.coeff m) * ∏ i ∈ m.support, A i ^ m i) =
      C ((qV : ℝ) * V.coeff m) * C ((qA : ℝ) ^ (d - m.sum (fun _ n => n))) *
        ∏ i ∈ m.support, (C (qA : ℝ) * A i) ^ m i := by
  classical
  rw [show (∏ i ∈ m.support, (C (qA : ℝ) * A i) ^ m i) =
      C (qA : ℝ) ^ m.sum (fun _ n => n) * ∏ i ∈ m.support, A i ^ m i by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl]
  simp only [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
  calc
    _ = (C (qV : ℝ) * C (V.coeff m)) * C (qA : ℝ) ^ d *
        (∏ i ∈ m.support, A i ^ m i) := by ring
    _ = _ := by
      rw [show C (qA : ℝ) ^ d =
        C (qA : ℝ) ^ (d - m.sum (fun _ n => n)) * C (qA : ℝ) ^ m.sum (fun _ n => n) by
        rw [← pow_add, Nat.sub_add_cancel hm]]
      ring

theorem polynomial_substitution_cleared_mem
    (S : Subring (MvPolynomial τ ℝ))
    (V : MvPolynomial σ ℝ) (A : σ → MvPolynomial τ ℝ)
    (qV qA d : ℕ) (hdegree : V.totalDegree ≤ d)
    (hV : ∀ m ∈ V.support, C ((qV : ℝ) * V.coeff m) ∈ S)
    (hA : ∀ i, C (qA : ℝ) * A i ∈ S)
    (hqA : C (qA : ℝ) ∈ S) :
    C ((qV * qA ^ d : ℕ) : ℝ) * aeval A V ∈ S := by
  classical
  rw [aeval_def, eval₂_eq, Finset.mul_sum]
  apply S.sum_mem
  intro m hm
  change C ((qV * qA ^ d : ℕ) : ℝ) *
    (C (V.coeff m) * ∏ i ∈ m.support, A i ^ m i) ∈ S
  rw [cleared_substitution_term V A qV qA d m ((le_totalDegree hm).trans hdegree)]
  apply S.mul_mem
  · apply S.mul_mem (hV m hm)
    simpa only [map_pow] using S.pow_mem hqA (d - m.sum (fun _ n => n))
  · exact S.prod_mem fun i _ => S.pow_mem (hA i) (m i)

theorem realPolynomialCoefficientGrid_substitute
    (V : MvPolynomial σ ℝ) (A : σ → MvPolynomial τ ℝ)
    (qV qA d : ℕ) (hdegree : V.totalDegree ≤ d)
    (hV : realPolynomialCoefficientGrid qV V)
    (hA : ∀ i, realPolynomialCoefficientGrid qA (A i)) :
    realPolynomialCoefficientGrid (qV * qA ^ d) (aeval A V) := by
  apply (realPolynomialCoefficientGrid_iff _ _).mpr
  apply polynomial_substitution_cleared_mem (integralRealPolynomialSubring τ)
    V A qV qA d hdegree
  · obtain ⟨z, hz⟩ := hV
    intro m _
    have hm : (z m : ℝ) = (qV : ℝ) * V.coeff m := congrFun hz m
    rw [← hm]
    exact C_int_mem_integralRealPolynomialSubring (z m)
  · exact fun i => (realPolynomialCoefficientGrid_iff _ _).mp (hA i)
  · exact ⟨C (qA : ℤ), by simp⟩

theorem realPolynomialCoefficientGrid_substitute_common
    (V : MvPolynomial σ ℝ) (A : σ → MvPolynomial τ ℝ)
    (q d : ℕ) (hdegree : V.totalDegree ≤ d)
    (hV : realPolynomialCoefficientGrid q V)
    (hA : ∀ i, realPolynomialCoefficientGrid q (A i)) :
    realPolynomialCoefficientGrid (q ^ (d + 1)) (aeval A V) := by
  simpa only [pow_succ'] using
    realPolynomialCoefficientGrid_substitute V A q q d hdegree hV hA

theorem majorShiftCoordinates_coefficientGrid {U B : Type*}
    (a : B → MvPolynomial U ℝ) (q : ℕ)
    (ha : ∀ b, realPolynomialCoefficientGrid q (a b)) (b : B) :
    realPolynomialCoefficientGrid q (majorShiftCoordinates a b) := by
  exact realPolynomialCoefficientGrid_add (realPolynomialCoefficientGrid_X q _)
    (realPolynomialCoefficientGrid_rename Sum.inl (ha b))

theorem majorRationalPolynomial_coefficientGrid {U B : Type*}
    (Q : MvPolynomial (U ⊕ B) ℝ) (V : MvPolynomial B ℝ)
    (a : B → MvPolynomial U ℝ) (q d : ℕ)
    (hdegree : V.totalDegree ≤ d)
    (hQ : realPolynomialCoefficientGrid q Q)
    (hV : realPolynomialCoefficientGrid q V)
    (ha : ∀ b, realPolynomialCoefficientGrid q (a b)) :
    realPolynomialCoefficientGrid (q ^ (d + 1)) (majorRationalPolynomial Q V a) := by
  apply realPolynomialCoefficientGrid_add
  · exact realPolynomialCoefficientGrid_mono (dvd_pow_self q (by omega)) hQ
  · exact realPolynomialCoefficientGrid_substitute_common V
      (majorShiftCoordinates (-a)) q d hdegree hV
      (majorShiftCoordinates_coefficientGrid (-a) q
        (fun b => realPolynomialCoefficientGrid_neg (ha b)))

theorem realPolynomialCoefficientGrid_ratCast_iff
    (q : ℕ) (P : MvPolynomial σ ℚ) :
    realPolynomialCoefficientGrid q (map (algebraMap ℚ ℝ) P) ↔
      (fun m => P.coeff m) ∈ denominatorGrid q := by
  simp only [realPolynomialCoefficientGrid, coeff_map]
  exact real_cast_mem_denominatorGrid_iff q (fun m => P.coeff m)

theorem majorRationalPolynomial_denominatorGrid {U B : Type*}
    (Q : MvPolynomial (U ⊕ B) ℚ) (V : MvPolynomial B ℚ)
    (a : B → MvPolynomial U ℚ) (q d : ℕ)
    (hdegree : V.totalDegree ≤ d)
    (hQ : (fun m => Q.coeff m) ∈ denominatorGrid q)
    (hV : (fun m => V.coeff m) ∈ denominatorGrid q)
    (ha : ∀ b, (fun m => (a b).coeff m) ∈ denominatorGrid q) :
    (fun m => (majorRationalPolynomial Q V a).coeff m) ∈ denominatorGrid (q ^ (d + 1)) := by
  apply (realPolynomialCoefficientGrid_ratCast_iff _ _).mp
  rw [majorRationalPolynomial_map]
  apply majorRationalPolynomial_coefficientGrid
  · apply le_trans (b := V.totalDegree) ?_ hdegree
    unfold totalDegree
    apply Finset.sup_le
    intro m hm
    exact le_totalDegree (support_map_subset (algebraMap ℚ ℝ) V hm)
  · exact (realPolynomialCoefficientGrid_ratCast_iff _ _).mpr hQ
  · exact (realPolynomialCoefficientGrid_ratCast_iff _ _).mpr hV
  · exact fun b => (realPolynomialCoefficientGrid_ratCast_iff _ _).mpr (ha b)

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

variable {σ τ : Type*}

theorem realPolynomialCoefficientGrid_aeval_integral
    (P : MvPolynomial σ ℝ) (A : σ → MvPolynomial τ ℝ) (q : ℕ)
    (hP : realPolynomialCoefficientGrid q P)
    (hA : ∀ i, realPolynomialCoefficientGrid 1 (A i)) :
    realPolynomialCoefficientGrid q (aeval A P) := by
  simpa only [one_pow, mul_one] using
    realPolynomialCoefficientGrid_substitute P A q 1 P.totalDegree le_rfl hP hA

theorem realPolynomialCoefficientGrid_intCast (P : MvPolynomial σ ℤ) :
    realPolynomialCoefficientGrid 1 (map (Int.castRingHom ℝ) P) := by
  apply (realPolynomialCoefficientGrid_iff _ _).mpr
  simpa only [Nat.cast_one, map_one, one_mul] using
    (show map (Int.castRingHom ℝ) P ∈ integralRealPolynomialSubring σ from ⟨P, rfl⟩)

theorem realPolynomialCoefficientGrid_integral_aeval
    {q : ℕ} {P : MvPolynomial σ ℝ} (hP : realPolynomialCoefficientGrid q P)
    (A : σ → MvPolynomial τ ℝ)
    (hA : ∀ i, A i ∈ integralRealPolynomialSubring τ) :
    realPolynomialCoefficientGrid q (aeval A P) := by
  have hA' : ∀ i, realPolynomialCoefficientGrid 1 (A i) := by
    intro i
    apply (realPolynomialCoefficientGrid_iff _ _).mpr
    simpa only [Nat.cast_one, map_one, one_mul] using hA i
  exact realPolynomialCoefficientGrid_aeval_integral P A q hP hA'

theorem realPolynomialCoefficientGrid_intCast_aeval
    {q : ℕ} {P : MvPolynomial σ ℝ} (hP : realPolynomialCoefficientGrid q P)
    (A : σ → MvPolynomial τ ℤ) :
    realPolynomialCoefficientGrid q
      (aeval (fun i => map (Int.castRingHom ℝ) (A i)) P) := by
  exact realPolynomialCoefficientGrid_integral_aeval hP _ (fun i => ⟨A i, rfl⟩)

theorem realPolynomialCoefficientGrid_weightedHomogeneousComponent
    {M : Type*} [AddCommMonoid M] (w : σ → M) (d : M)
    (q : ℕ) (P : MvPolynomial σ ℝ) (hP : realPolynomialCoefficientGrid q P) :
    realPolynomialCoefficientGrid q (weightedHomogeneousComponent w d P) := by
  classical
  obtain ⟨z, hz⟩ := hP
  refine ⟨fun m => if Finsupp.weight w m = d then z m else 0, funext (fun m => ?_)⟩
  change ((if Finsupp.weight w m = d then z m else 0 : ℤ) : ℝ) =
    (q : ℝ) * (weightedHomogeneousComponent w d P).coeff m
  by_cases hm : Finsupp.weight w m = d
  · have hzm : (z m : ℝ) = (q : ℝ) * P.coeff m := congrFun hz m
    simpa [coeff_weightedHomogeneousComponent, hm] using hzm
  · simp [coeff_weightedHomogeneousComponent, hm]

end Erdos3

end

section

namespace Erdos3

theorem den_dvd_of_mem_denominatorGrid {ι : Type*} {q : ℕ} (hq : 0 < q)
    {x : ι → ℚ} (hx : x ∈ denominatorGrid q) (i : ι) :
    (x i).den ∣ q := by
  obtain ⟨z, hz⟩ := (mem_denominatorGrid_iff q hq x).mp hx
  rw [hz i]
  have h := Rat.den_dvd (z i) (q : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast] at h
  exact Int.natCast_dvd_natCast.mp h

theorem den_le_of_mem_denominatorGrid {ι : Type*} {q : ℕ} (hq : 0 < q)
    {x : ι → ℚ} (hx : x ∈ denominatorGrid q) (i : ι) :
    (x i).den ≤ q :=
  Nat.le_of_dvd hq (den_dvd_of_mem_denominatorGrid hq hx i)

theorem coeff_den_dvd_of_realPolynomialCoefficientGrid {σ : Type*}
    {q : ℕ} (hq : 0 < q) (P : MvPolynomial σ ℚ)
    (hP : realPolynomialCoefficientGrid q (MvPolynomial.map (algebraMap ℚ ℝ) P))
    (α : σ →₀ ℕ) : (P.coeff α).den ∣ q :=
  den_dvd_of_mem_denominatorGrid hq
    ((realPolynomialCoefficientGrid_ratCast_iff q P).mp hP) α

theorem coeff_den_le_of_realPolynomialCoefficientGrid {σ : Type*}
    {q : ℕ} (hq : 0 < q) (P : MvPolynomial σ ℚ)
    (hP : realPolynomialCoefficientGrid q (MvPolynomial.map (algebraMap ℚ ℝ) P))
    (α : σ →₀ ℕ) : (P.coeff α).den ≤ q :=
  Nat.le_of_dvd hq (coeff_den_dvd_of_realPolynomialCoefficientGrid hq P hP α)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PrimePowerCharacterDepth
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem primePower_character_tag_depth_max
    {Tag : Type*} [Fintype Tag] [DecidableEq Tag] [Nonempty Tag]
    {H : Tag → Type*} [∀ j, AddCommGroup (H j)]
    {p a : ℕ} (hp : p.Prime) (χ : AddChar (∀ j, H j) ℂ)
    (depth : Tag → ℕ)
    (hcoord : ∀ j, orderOf (finiteProductCharacterCoordinate χ j) = p ^ depth j)
    (horder : orderOf χ = p ^ a) :
    (∀ j, depth j ≤ a) ∧ ∃ j, depth j = a := by
  classical
  have hpow : χ ^ (p ^ a) = 1 := by rw [← horder]; exact pow_orderOf_eq_one χ
  have hcoordPow (j : Tag) : (finiteProductCharacterCoordinate χ j) ^ (p ^ a) = 1 := by
    ext x
    exact congrArg (fun ψ : AddChar (∀ j, H j) ℂ => ψ (Pi.single j x)) hpow
  have hdepth (j : Tag) : depth j ≤ a := by
    have hdvd := orderOf_dvd_of_pow_eq_one (hcoordPow j)
    rw [hcoord j] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  refine ⟨hdepth, ?_⟩
  by_cases ha : a = 0
  · obtain ⟨j⟩ := ‹Nonempty Tag›
    exact ⟨j, by have := hdepth j; omega⟩
  by_contra! hmax
  have hsmall (j : Tag) : depth j ≤ a - 1 := by have := hdepth j; have := hmax j; omega
  have hkilled (j : Tag) : (finiteProductCharacterCoordinate χ j) ^ (p ^ (a - 1)) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hcoord j]
    exact pow_dvd_pow p (hsmall j)
  have hkill : χ ^ (p ^ (a - 1)) = 1 := by
    rw [← finiteProductCharacter_decomposition χ, ← map_pow]
    have hpi : (finiteProductCharacterCoordinate χ) ^ (p ^ (a - 1)) = 1 := by
      funext j
      exact hkilled j
    rw [hpi, map_one]
  have hdvd := orderOf_dvd_of_pow_eq_one hkill
  rw [horder] at hdvd
  have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PrimePowerTaggedCharacterRows
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem zmodAddEquiv_apply_eq_std {q : ℕ} [NeZero q] (a x : ZMod q) :
    AddChar.zmodAddEquiv a x = ZMod.stdAddChar (a * x) := by
  rfl

theorem exists_zmod_character_row {I : Type*} [Fintype I] [DecidableEq I]
    {q : ℕ} [NeZero q] (χ : AddChar (I → ZMod q) ℂ) :
    ∃ coeff : I → ZMod q, ∀ x, χ x = ZMod.stdAddChar (∑ i, coeff i * x i) := by
  choose coeff hcoeff using fun i => AddChar.zmodAddEquiv.surjective
    (finiteProductCharacterCoordinate χ i)
  refine ⟨coeff, ?_⟩
  intro x
  have h := congrArg (fun ψ : AddChar (I → ZMod q) ℂ => ψ x)
    (finiteProductCharacter_decomposition χ)
  calc
    χ x = ∏ i, finiteProductCharacterCoordinate χ i (x i) := h.symm
    _ = ∏ i, ZMod.stdAddChar (coeff i * x i) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← hcoeff i, zmodAddEquiv_apply_eq_std]
    _ = ZMod.stdAddChar (∑ i, coeff i * x i) := by
      exact (map_sum ZMod.stdAddChar.toAddMonoidHom (fun i => coeff i * x i) Finset.univ).symm

theorem primePower_character_row_primitive {I : Type*} [Fintype I]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) [NeZero (p ^ a)]
    (χ : AddChar (I → ZMod (p ^ a)) ℂ) (coeff : I → ZMod (p ^ a))
    (hrow : ∀ x, χ x = ZMod.stdAddChar (∑ i, coeff i * x i))
    (horder : orderOf χ = p ^ a) : ∃ i, IsUnit (coeff i) := by
  classical
  by_contra! hunit
  have hdiv (i : I) : p ∣ (coeff i).val := by
    by_contra hh
    apply hunit i
    rw [← ZMod.natCast_zmod_val (coeff i)]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp ha).mpr hh
  have hkill (i : I) : (p ^ (a - 1) : ℕ) * coeff i = (0 : ZMod (p ^ a)) := by
    obtain ⟨b, hb⟩ := hdiv i
    rw [← ZMod.natCast_zmod_val (coeff i), hb, ← Nat.cast_mul,
      ← Nat.mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
    simp only [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hpow : χ ^ (p ^ (a - 1)) = 1 := by
    ext x
    rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow, hrow, AddChar.one_apply]
    have hz : (∑ i, coeff i * ((p ^ (a - 1)) • x) i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp only [Pi.smul_apply, nsmul_eq_mul]
      rw [mul_left_comm, ← mul_assoc, hkill, zero_mul]
    rw [hz, AddChar.map_zero_eq_one]
  have hdvd := orderOf_dvd_of_pow_eq_one hpow
  rw [horder] at hdvd
  have hle := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
  have hlt : p ^ (a - 1) < p ^ a := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

theorem exists_primePower_character_primitive_row {I : Type*} [Fintype I]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) [NeZero (p ^ a)]
    (χ : AddChar (I → ZMod (p ^ a)) ℂ) (horder : orderOf χ = p ^ a) :
    ∃ coeff : I → ZMod (p ^ a), (∃ i, IsUnit (coeff i)) ∧
      ∀ x, χ x = ZMod.stdAddChar (∑ i, coeff i * x i) := by
  classical
  obtain ⟨coeff, hcoeff⟩ := exists_zmod_character_row χ
  exact ⟨coeff, primePower_character_row_primitive hp ha χ coeff hcoeff horder, hcoeff⟩

theorem primePower_primitive_row_cast {I : Type*} {p a b : ℕ} (hab : b ≤ a)
    (coeff : I → ZMod (p ^ a)) (hcoeff : ∃ i, IsUnit (coeff i)) :
    ∃ i, IsUnit (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ b)) (coeff i)) := by
  obtain ⟨i, hi⟩ := hcoeff
  exact ⟨i, hi.map (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ b)))⟩

theorem exists_primePower_character_conductor_row {I : Type*} [Fintype I]
    {p A a : ℕ} (hp : p.Prime) (ha : a ≤ A) [NeZero (p ^ A)] [NeZero (p ^ a)]
    (χ : AddChar (I → ZMod (p ^ A)) ℂ) (horder : orderOf χ = p ^ a) :
    ∃ coeff : I → ZMod (p ^ a),
      (0 < a → ∀ {b : ℕ} (hab : b ≤ a),
        ∃ i, IsUnit (ZMod.castHom (pow_dvd_pow p hab) (ZMod (p ^ b)) (coeff i))) ∧
      ∀ x, χ x = ZMod.stdAddChar
        (∑ i, coeff i * ZMod.castHom (pow_dvd_pow p ha) (ZMod (p ^ a)) (x i)) := by
  classical
  obtain ⟨ψ, hψ, hord⟩ := exists_primePower_character_descent ha χ horder
  obtain ⟨coeff, hcoeff⟩ := exists_zmod_character_row ψ
  refine ⟨coeff, ?_, ?_⟩
  · intro ha0 b hab
    exact primePower_primitive_row_cast hab coeff
      (primePower_character_row_primitive hp ha0 ψ coeff hcoeff hord)
  · intro x
    calc
      χ x = ψ (zmodPiReduction (pow_dvd_pow p ha) x) :=
        (congrArg (fun θ : AddChar (I → ZMod (p ^ A)) ℂ => θ x) hψ).symm
      _ = _ := hcoeff _

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

theorem exists_primePower_tagged_conductor_rows
    {Tag : Type*} [Fintype Tag] [DecidableEq Tag]
    {I : Tag → Type*} [∀ j, Fintype (I j)]
    {p A : ℕ} [NeZero p] (hp : p.Prime)
    (χ : AddChar (∀ j, I j → ZMod (p ^ A)) ℂ) :
    ∃ (depth : Tag → ℕ) (hdepth : ∀ j, depth j ≤ A)
      (coeff : ∀ j, I j → ZMod (p ^ depth j)),
      (∀ j, orderOf (finiteProductCharacterCoordinate χ j) = p ^ depth j) ∧
      (∀ j, 0 < depth j → ∀ {b : ℕ} (hb : b ≤ depth j),
        ∃ i, IsUnit (ZMod.castHom (pow_dvd_pow p hb) (ZMod (p ^ b)) (coeff j i))) ∧
      (∀ j (x : I j → ZMod (p ^ A)), finiteProductCharacterCoordinate χ j x =
        ZMod.stdAddChar (∑ i, coeff j i *
          ZMod.castHom (pow_dvd_pow p (hdepth j)) (ZMod (p ^ depth j)) (x i))) ∧
      ∀ x, χ x = ∏ j, ZMod.stdAddChar (∑ i, coeff j i *
        ZMod.castHom (pow_dvd_pow p (hdepth j)) (ZMod (p ^ depth j)) (x j i)) := by
  classical
  have hkill : ∀ j (x : I j → ZMod (p ^ A)), (p ^ A) • x = 0 := by
    intro j x
    ext i
    simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have horderDiv (j : Tag) : orderOf (finiteProductCharacterCoordinate χ j) ∣ p ^ A :=
    finiteProductCharacterCoordinate_order_dvd χ (fun _ => p ^ A) hkill j
  choose depth hdepth horder using fun j => (Nat.dvd_prime_pow hp).mp (horderDiv j)
  choose coeff hcoeff hrow using fun j =>
    exists_primePower_character_conductor_row hp (hdepth j)
      (finiteProductCharacterCoordinate χ j) (horder j)
  refine ⟨depth, hdepth, coeff, horder, hcoeff, hrow, ?_⟩
  intro x
  calc
    χ x = ∏ j, finiteProductCharacterCoordinate χ j (x j) :=
      (congrArg (fun θ : AddChar (∀ j, I j → ZMod (p ^ A)) ℂ => θ x)
        (finiteProductCharacter_decomposition χ)).symm
    _ = _ := Finset.prod_congr rfl (fun j _ => hrow j (x j))

theorem exists_primePower_tagged_ambient_rows
    {Tag : Type*} [Fintype Tag] [DecidableEq Tag]
    {I : Tag → Type*} [∀ j, Fintype (I j)]
    {p A : ℕ} [NeZero p] (hp : p.Prime)
    (χ : AddChar (∀ j, I j → ZMod (p ^ A)) ℂ) :
    ∃ (depth : Tag → ℕ) (hdepth : ∀ j, depth j ≤ A)
      (coeff : ∀ j, I j → ZMod (p ^ A)),
      (∀ j, orderOf (finiteProductCharacterCoordinate χ j) = p ^ depth j) ∧
      (∀ j, 0 < depth j → ∀ {b : ℕ} (hb : b ≤ depth j),
        ∃ i, IsUnit (ZMod.castHom (pow_dvd_pow p (hb.trans (hdepth j)))
          (ZMod (p ^ b)) (coeff j i))) ∧
      ∀ x, χ x = ZMod.stdAddChar
        (∑ j, ((p ^ (A - depth j) : ℕ) : ZMod (p ^ A)) * ∑ i, coeff j i * x j i) := by
  classical
  obtain ⟨depth, hdepth, c, horder, hunit, hrow, hphase⟩ :=
    exists_primePower_tagged_conductor_rows hp χ
  let coeff := fun j i => ((c j i).val : ZMod (p ^ A))
  refine ⟨depth, hdepth, coeff, horder, ?_, ?_⟩
  · intro j hj b hb
    obtain ⟨i, hi⟩ := hunit j hj hb
    refine ⟨i, ?_⟩
    simpa only [coeff, map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val] using hi
  · intro x
    rw [hphase]
    calc
      _ = ∏ j, ZMod.stdAddChar
          (((p ^ (A - depth j) : ℕ) : ZMod (p ^ A)) * ∑ i, coeff j i * x j i) := by
        apply Finset.prod_congr rfl
        intro j _
        simpa only [coeff, zmodPiReduction_apply, mul_assoc, ← Finset.mul_sum] using
          (stdAddChar_primePower_row_scaling (hdepth j) (c j) (x j)).symm
      _ = ZMod.stdAddChar (∑ j, ((p ^ (A - depth j) : ℕ) : ZMod (p ^ A)) *
          ∑ i, coeff j i * x j i) :=
        (map_sum ZMod.stdAddChar.toAddMonoidHom
          (fun j => ((p ^ (A - depth j) : ℕ) : ZMod (p ^ A)) *
            ∑ i, coeff j i * x j i) Finset.univ).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.JointPolynomialDilationGrid
noncomputable section
namespace OAI


namespace Erdos3

open MvPolynomial
open scoped BigOperators

noncomputable def scaleMvPolynomialAxes {σ : Type*} (T : σ → ℝ) (P : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∑ α ∈ P.support, monomial α (P.coeff α * monomialScale T α)

theorem scaleMvPolynomialAxes_coeff {σ : Type*} (T : σ → ℝ) (P : MvPolynomial σ ℝ)
    (α : σ →₀ ℕ) :
    (scaleMvPolynomialAxes T P).coeff α = P.coeff α * monomialScale T α := by
  classical
  rw [scaleMvPolynomialAxes, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [notMem_support_iff.mp h, zero_mul]

theorem scaleMvPolynomialAxes_support_subset {σ : Type*} (T : σ → ℝ) (P : MvPolynomial σ ℝ) :
    (scaleMvPolynomialAxes T P).support ⊆ P.support := by
  intro α hα
  rw [mem_support_iff, scaleMvPolynomialAxes_coeff] at hα
  exact mem_support_iff.mpr (left_ne_zero_of_mul hα)

theorem scaleMvPolynomialAxes_totalDegree_le {σ : Type*} (T : σ → ℝ) (P : MvPolynomial σ ℝ) :
    (scaleMvPolynomialAxes T P).totalDegree ≤ P.totalDegree :=
  totalDegree_le_of_support_subset (scaleMvPolynomialAxes_support_subset T P)

theorem scaleMvPolynomialAxes_eval {σ : Type*} (T : σ → ℝ) (P : MvPolynomial σ ℝ)
    (x : σ → ℝ) :
    eval x (scaleMvPolynomialAxes T P) = eval (fun i => T i * x i) P := by
  classical
  rw [scaleMvPolynomialAxes, eval_sum, eval_eq]
  apply Finset.sum_congr rfl
  intro α _
  rw [eval_monomial]
  simp only [monomialScale, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  ring

theorem scaleMvPolynomialAxes_mass_le {σ : Type*} (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (P : MvPolynomial σ ℝ) {M : ℝ}
    (hcoeff : ∀ α, |P.coeff α| ≤ M / monomialScale T α) :
    realPolynomialMass (scaleMvPolynomialAxes T P) ≤ P.support.card * M := by
  rw [realPolynomialMass_eq_sum_of_support_subset _ P.support
    (scaleMvPolynomialAxes_support_subset T P)]
  calc
    _ ≤ ∑ _α ∈ P.support, M := by
      apply Finset.sum_le_sum
      intro α _
      rw [scaleMvPolynomialAxes_coeff, abs_mul, abs_of_pos (monomialScale_pos T hT α)]
      exact (le_div_iff₀ (monomialScale_pos T hT α)).mp (hcoeff α)
    _ = P.support.card * M := by simp

end Erdos3


namespace Erdos3

open scoped BigOperators

theorem abs_monomialScale_le_pow {σ : Type*} (T : σ → ℝ) {K : ℝ}
    (hT : ∀ i, |T i| ≤ K) (α : σ →₀ ℕ) :
    |monomialScale T α| ≤ K ^ (α.sum fun _ n => n) := by
  classical
  calc
    _ = ∏ i ∈ α.support, |T i| ^ α i := by
      simp only [monomialScale, Finsupp.prod, Finset.abs_prod, abs_pow]
    _ ≤ ∏ i ∈ α.support, K ^ α i :=
      Finset.prod_le_prod₀ (fun i _ => pow_nonneg (abs_nonneg _) _)
        (fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hT i) _)
    _ = K ^ (α.sum fun _ n => n) := by
      rw [Finset.prod_pow_eq_pow_sum]
      rfl

theorem scaleMvPolynomialAxes_mass_le_of_abs_le {σ : Type*}
    (T : σ → ℝ) (P : MvPolynomial σ ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hT : ∀ i, |T i| ≤ K) {d : ℕ} (hP : P.totalDegree ≤ d) :
    realPolynomialMass (scaleMvPolynomialAxes T P) ≤ K ^ d * realPolynomialMass P := by
  classical
  rw [realPolynomialMass_eq_sum_of_support_subset _ P.support
    (scaleMvPolynomialAxes_support_subset T P)]
  calc
    _ ≤ ∑ α ∈ P.support, |P.coeff α| * K ^ d := by
      apply Finset.sum_le_sum
      intro α hα
      rw [scaleMvPolynomialAxes_coeff, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (abs_monomialScale_le_pow T hT α).trans
        (pow_le_pow_right₀ hK ((MvPolynomial.le_totalDegree hα).trans hP))
    _ = K ^ d * realPolynomialMass P := by
      rw [← Finset.sum_mul]
      exact mul_comm _ _

theorem jointPolynomialDilation_mass_le {U B : Type*}
    (c : U → ℝ) (S : MvPolynomial (U ⊕ B) ℝ) {K : ℝ} (hK : 1 ≤ K)
    (hc : ∀ i, |c i| ≤ K) {d : ℕ} (hS : S.totalDegree ≤ d) :
    realPolynomialMass (scaleMvPolynomialAxes (Sum.elim c (fun _ => 1)) S) ≤
      K ^ d * realPolynomialMass S := by
  apply scaleMvPolynomialAxes_mass_le_of_abs_le _ S hK _ hS
  intro i
  cases i with
  | inl i => exact hc i
  | inr i => simpa only [Sum.elim_inr, abs_one] using hK

end Erdos3


namespace Erdos3
open MvPolynomial
open scoped BigOperators

private theorem abs_prod_sub_prod_unit_sum {ι : Type*} (S : Finset ι)
    (f g e : ι → ℝ) (he : ∀ i ∈ S, 0 ≤ e i)
    (hf : ∀ i ∈ S, |f i| ≤ 1) (hg : ∀ i ∈ S, |g i| ≤ 1)
    (hfg : ∀ i ∈ S, |f i - g i| ≤ e i) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, e i := by
  classical
  revert he hf hg hfg
  induction S using Finset.induction_on with
  | empty => intro _ _ _ _; simp
  | @insert a S ha ih =>
    intro he hf hg hfg
    have hrec := ih (fun i hi => he i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hprod : |∏ i ∈ S, g i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ = |f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i) + (f a - g a) * ∏ i ∈ S, g i| := by
        congr 1
        ring
      _ ≤ |f a| * |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| +
          |f a - g a| * |∏ i ∈ S, g i| := by
        simpa only [abs_mul] using abs_add_le
          (f a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i)) ((f a - g a) * ∏ i ∈ S, g i)
      _ ≤ 1 * (∑ i ∈ S, e i) + e a * 1 :=
        add_le_add (mul_le_mul (hf a (Finset.mem_insert_self _ _)) hrec
          (abs_nonneg _) zero_le_one)
          (mul_le_mul (hfg a (Finset.mem_insert_self _ _)) hprod
            (abs_nonneg _) (he a (Finset.mem_insert_self _ _)))
      _ = _ := by ring

theorem abs_eval_sub_eval_unit_mass_bound {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (x y : σ → ℝ) {δ : ℝ} {m : ℕ}
    (hδ : 0 ≤ δ) (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (hxy : ∀ i, |x i - y i| ≤ δ) (hdegree : P.totalDegree ≤ m) :
    |eval x P - eval y P| ≤ (m : ℝ) * realPolynomialMass P * δ := by
  classical
  have hmonomial (α : σ →₀ ℕ) (hα : α ∈ P.support) :
      |(∏ i, x i ^ α i) - ∏ i, y i ^ α i| ≤ (m : ℝ) * δ := by
    have he (i : σ) : |x i ^ α i - y i ^ α i| ≤ δ * α i := by
      simpa only [one_pow, mul_one] using abs_pow_sub_pow_box_bound
        (B := (1 : ℝ)) le_rfl hδ (hx i) (hy i) (hxy i) (le_refl (α i))
    have hp := abs_prod_sub_prod_unit_sum Finset.univ
      (fun i => x i ^ α i) (fun i => y i ^ α i) (fun i => δ * α i)
      (fun _ _ => by positivity)
      (fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i))
      (fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hy i))
      (fun i _ => he i)
    have hsum : (∑ i, (α i : ℝ)) ≤ (m : ℝ) := by
      exact_mod_cast (show (∑ i, α i) ≤ m by
        have hs : α.sum (fun (_ : σ) (n : ℕ) => n) = ∑ i, α i :=
          Finsupp.sum_fintype α (fun _ n => n) (fun _ => rfl)
        rw [← hs]
        exact (MvPolynomial.le_totalDegree hα).trans hdegree)
    apply hp.trans
    rw [← Finset.mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left hsum hδ]
  change |P.eval₂ (RingHom.id ℝ) x - P.eval₂ (RingHom.id ℝ) y| ≤ _
  rw [eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ α ∈ P.support, |P.coeff α| * ((m : ℝ) * δ) := by
      apply Finset.sum_le_sum
      intro α hα
      change |P.coeff α * ∏ i, x i ^ α i - P.coeff α * ∏ i, y i ^ α i| ≤ _
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (hmonomial α hα) (abs_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold realPolynomialMass; ring

theorem abs_eval_sub_eval_normalized_mass_bound {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (x y : σ → ℝ) {M δ : ℝ} {m : ℕ}
    (hmass : realPolynomialMass (scaleMvPolynomialAxes T P) ≤ M)
    (hδ : 0 ≤ δ) (hx : ∀ i, |x i| ≤ T i) (hy : ∀ i, |y i| ≤ T i)
    (hxy : ∀ i, |x i - y i| ≤ T i * δ) (hdegree : P.totalDegree ≤ m) :
    |eval x P - eval y P| ≤ (m : ℝ) * M * δ := by
  have hunit (v : σ → ℝ) (hv : ∀ i, |v i| ≤ T i) (i : σ) : |v i / T i| ≤ 1 := by
    rw [abs_div, abs_of_pos (hT i)]
    exact (div_le_one (hT i)).mpr (hv i)
  have hdiff (i : σ) : |x i / T i - y i / T i| ≤ δ := by
    rw [← sub_div, abs_div, abs_of_pos (hT i)]
    exact (div_le_iff₀ (hT i)).mpr (by simpa only [mul_comm] using hxy i)
  have hev (v : σ → ℝ) : eval (fun i => v i / T i) (scaleMvPolynomialAxes T P) = eval v P := by
    rw [scaleMvPolynomialAxes_eval]
    apply congrArg (fun z : σ → ℝ => eval z P)
    funext i
    exact mul_div_cancel₀ (v i) (hT i).ne'
  have h := abs_eval_sub_eval_unit_mass_bound (scaleMvPolynomialAxes T P)
    (fun i => x i / T i) (fun i => y i / T i) hδ (hunit x hx) (hunit y hy) hdiff
    ((scaleMvPolynomialAxes_totalDegree_le T P).trans hdegree)
  rw [hev, hev] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg m)) hδ)

end Erdos3


namespace Erdos3

open MvPolynomial

theorem scaleMvPolynomialAxes_eq_aeval {σ : Type*} (T : σ → ℝ)
    (P : MvPolynomial σ ℝ) :
    scaleMvPolynomialAxes T P =
      MvPolynomial.aeval (fun i => MvPolynomial.C (T i) * MvPolynomial.X i) P := by
  apply MvPolynomial.funext
  intro x
  rw [scaleMvPolynomialAxes_eval]
  change aeval (fun i => T i * x i) P = aeval x (aeval _ P)
  rw [comp_aeval_apply]
  simp

theorem scaleMvPolynomialAxes_mem_weightedSupportLE {σ : Type*} (T : σ → ℝ)
    (w : σ → ℕ) (d : ℕ) {P : MvPolynomial σ ℝ}
    (hP : P ∈ weightedSupportLE w d) :
    scaleMvPolynomialAxes T P ∈ weightedSupportLE w d := by
  intro α hα
  exact hP (scaleMvPolynomialAxes_support_subset T P hα)

theorem rationalAxisScaling_map_real {σ : Type*} (T : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    MvPolynomial.map (algebraMap ℚ ℝ)
        (MvPolynomial.aeval (fun i => MvPolynomial.C (T i) * MvPolynomial.X i) P) =
      scaleMvPolynomialAxes (fun i => (T i : ℝ)) (MvPolynomial.map (algebraMap ℚ ℝ) P) := by
  rw [scaleMvPolynomialAxes_eq_aeval]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, aeval_X, map_X, map_C, hP]; rfl

theorem rationalAxisScaling_support_subset {σ : Type*} (T : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C (T i) * MvPolynomial.X i) P).support ⊆
      P.support := by
  intro α hα
  have hreal : α ∈ (MvPolynomial.map (algebraMap ℚ ℝ)
      (MvPolynomial.aeval (fun i => MvPolynomial.C (T i) * MvPolynomial.X i) P)).support := by
    rw [mem_support_iff, coeff_map]
    change ((((aeval fun i => C (T i) * X i) P).coeff α : ℚ) : ℝ) ≠ 0
    exact_mod_cast (mem_support_iff.mp hα)
  rw [rationalAxisScaling_map_real] at hreal
  have hsource := scaleMvPolynomialAxes_support_subset (fun i => (T i : ℝ))
    (MvPolynomial.map (algebraMap ℚ ℝ) P) hreal
  apply mem_support_iff.mpr
  intro hz
  rw [mem_support_iff, coeff_map, hz, map_zero] at hsource
  exact hsource rfl

theorem rationalAxisScaling_totalDegree_le {σ : Type*} (T : σ → ℚ)
    (P : MvPolynomial σ ℚ) :
    (MvPolynomial.aeval (fun i => MvPolynomial.C (T i) * MvPolynomial.X i) P).totalDegree ≤
      P.totalDegree :=
  totalDegree_le_of_support_subset (rationalAxisScaling_support_subset T P)

theorem rationalAxisScaling_mem_weightedSupportLE {σ : Type*} (T : σ → ℚ)
    (w : σ → ℕ) (d : ℕ) {P : MvPolynomial σ ℚ}
    (hP : P ∈ weightedSupportLE w d) :
    MvPolynomial.aeval (fun i => MvPolynomial.C (T i) * MvPolynomial.X i) P ∈
      weightedSupportLE w d := by
  intro α hα
  exact hP (rationalAxisScaling_support_subset T P hα)

end Erdos3


namespace Erdos3

open MvPolynomial

variable {U B : Type*}

theorem jointPolynomialDilation_coefficientGrid
    (R : MvPolynomial (U ⊕ B) ℝ) (q l d : ℕ) (hq : 0 < q)
    (hdegree : R.totalDegree ≤ d) (hR : realPolynomialCoefficientGrid l R) :
    realPolynomialCoefficientGrid (q ^ d * l)
      (scaleMvPolynomialAxes (Sum.elim (fun _ : U => (q : ℝ)⁻¹) (fun _ : B => 1)) R) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [scaleMvPolynomialAxes_eq_aeval, Nat.mul_comm (q ^ d) l]
  apply realPolynomialCoefficientGrid_substitute R _ l q d hdegree hR
  intro i
  cases i with
  | inl u =>
    apply (realPolynomialCoefficientGrid_iff _ _).mpr
    simp only [Sum.elim_inl]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hq0, map_one, one_mul]
    exact X_mem_integralRealPolynomialSubring _
  | inr b =>
    simpa only [Sum.elim_inr, map_one, one_mul] using
      realPolynomialCoefficientGrid_X q (Sum.inr b : U ⊕ B)

theorem jointPolynomialDilation_totalDegree_le
    (R : MvPolynomial (U ⊕ B) ℝ) (q : ℕ) :
    (scaleMvPolynomialAxes (Sum.elim (fun _ : U => (q : ℝ)⁻¹) (fun _ : B => 1)) R).totalDegree ≤
      R.totalDegree :=
  scaleMvPolynomialAxes_totalDegree_le _ R

noncomputable def jointRationalPolynomialDilation (q : ℕ) (R : MvPolynomial (U ⊕ B) ℚ) :
    MvPolynomial (U ⊕ B) ℚ :=
  aeval (fun i => C (Sum.elim (fun _ : U => (q : ℚ)⁻¹) (fun _ : B => 1) i) * X i) R

theorem jointRationalPolynomialDilation_map (q : ℕ) (R : MvPolynomial (U ⊕ B) ℚ) :
    map (algebraMap ℚ ℝ) (jointRationalPolynomialDilation q R) =
      scaleMvPolynomialAxes (Sum.elim (fun _ : U => (q : ℝ)⁻¹) (fun _ : B => 1))
        (map (algebraMap ℚ ℝ) R) := by
  rw [jointRationalPolynomialDilation, rationalAxisScaling_map_real]
  congr 1
  funext i
  cases i <;> simp

theorem jointRationalPolynomialDilation_eval₂ (q : ℕ) (R : MvPolynomial (U ⊕ B) ℚ)
    (u : U → ℝ) (b : B → ℝ) :
    eval₂ (algebraMap ℚ ℝ) (Sum.elim u b) (jointRationalPolynomialDilation q R) =
      eval₂ (algebraMap ℚ ℝ) (Sum.elim (fun i => u i / (q : ℝ)) b) R := by
  rw [← eval_map, jointRationalPolynomialDilation_map, scaleMvPolynomialAxes_eval, eval_map]
  congr 1
  funext i
  cases i <;> simp [div_eq_mul_inv, mul_comm]

theorem jointRationalPolynomialDilation_totalDegree_le
    (q : ℕ) (R : MvPolynomial (U ⊕ B) ℚ) :
    (jointRationalPolynomialDilation q R).totalDegree ≤ R.totalDegree :=
  rationalAxisScaling_totalDegree_le _ R

theorem jointRationalPolynomialDilation_denominatorGrid
    (R : MvPolynomial (U ⊕ B) ℚ) (q l d : ℕ) (hq : 0 < q)
    (hdegree : R.totalDegree ≤ d)
    (hR : (fun α => R.coeff α) ∈ denominatorGrid l) :
    (fun α => (jointRationalPolynomialDilation q R).coeff α) ∈
      denominatorGrid (q ^ d * l) := by
  apply (realPolynomialCoefficientGrid_ratCast_iff _ _).mp
  rw [jointRationalPolynomialDilation_map]
  apply jointPolynomialDilation_coefficientGrid _ q l d hq
  · apply le_trans (b := R.totalDegree) ?_ hdegree
    unfold totalDegree
    apply Finset.sup_le
    intro α hα
    exact le_totalDegree (support_map_subset (algebraMap ℚ ℝ) R hα)
  · exact (realPolynomialCoefficientGrid_ratCast_iff _ _).mpr hR

theorem jointRationalPolynomialDilation_mem_weightedSupportLE
    (q : ℕ) (R : MvPolynomial (U ⊕ B) ℚ) (w : U ⊕ B → ℕ) (d : ℕ)
    (hR : R ∈ weightedSupportLE w d) :
    jointRationalPolynomialDilation q R ∈ weightedSupportLE w d :=
  rationalAxisScaling_mem_weightedSupportLE _ w d hR

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CoordinateProjectionBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem basisCoordinateProjection_abs_repr_le {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis ι ℝ V) (S : Set ι) (x : V) (i : ι) :
    |b.repr (basisCoordinateProjection b S x) i| ≤ |b.repr x i| := by
  classical
  rw [basisCoordinateProjection_repr]
  split_ifs
  · exact le_rfl
  · simpa only [abs_zero] using abs_nonneg (b.repr x i)

theorem basisCoordinateProjection_norm_le {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (b : Basis ι ℝ V) (S : Set ι) (x : V) :
    ‖b.equivFun (basisCoordinateProjection b S x)‖ ≤ ‖b.equivFun x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  exact (basisCoordinateProjection_abs_repr_le b S x i).trans (norm_le_pi_norm (b.equivFun x) i)

theorem basisCoordinateProjection_real_grid {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis ι ℝ V) (S : Set ι) (l : ℕ) (x : V) (hx : (fun i => b.repr x i) ∈ realDenominatorGrid l) :
    (fun i => b.repr (basisCoordinateProjection b S x) i) ∈ realDenominatorGrid l := by
  classical
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => if i ∈ S then z i else 0, ?_⟩
  funext i
  have hi := congrFun hz i
  change (z i : ℝ) = (l : ℝ) * b.repr x i at hi
  change ((if i ∈ S then z i else 0 : ℤ) : ℝ) = (l : ℝ) * b.repr (basisCoordinateProjection b S x) i
  rw [basisCoordinateProjection_repr]
  by_cases h : i ∈ S <;> simp only [h, ↓reduceIte, Int.cast_zero, mul_zero]
  exact hi

theorem basisCoordinateProjection_rational_grid {V ι : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (S : Set ι) (l : ℕ) (x : V) (hx : (fun i => b.repr x i) ∈ denominatorGrid l) :
    (fun i => b.repr (basisCoordinateProjection b S x) i) ∈ denominatorGrid l := by
  classical
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => if i ∈ S then z i else 0, ?_⟩
  intro i
  change (l : ℚ) * b.repr (basisCoordinateProjection b S x) i = ((if i ∈ S then z i else 0 : ℤ) : ℚ)
  rw [basisCoordinateProjection_repr]
  by_cases h : i ∈ S <;> simp only [h, ↓reduceIte, Int.cast_zero, mul_zero]
  exact hz i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MatrixCoordinateSlice
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

def matrixCoordinateSplit {H I : Type*} [DecidableEq I]
    (j : H → I) (X : I → Type*) :
    (H → ∀ k, X k) ≃ (∀ i, X (j i)) × (∀ i, ∀ k : {k // k ≠ j i}, X k) where
  toFun v := (fun i => v i (j i), fun i k => v i k)
  invFun p i := (Equiv.piSplitAt (j i) X).symm (p.1 i, p.2 i)
  left_inv v := by
    funext i
    exact (Equiv.piSplitAt (j i) X).symm_apply_apply (v i)
  right_inv p := by
    apply Prod.ext
    · funext i
      exact congrArg Prod.fst ((Equiv.piSplitAt (j i) X).apply_symm_apply (p.1 i, p.2 i))
    · funext i
      exact congrArg Prod.snd ((Equiv.piSplitAt (j i) X).apply_symm_apply (p.1 i, p.2 i))

theorem matrixCoordinateSplit_symm_update {H I : Type*} [DecidableEq I]
    (j : H → I) (X : I → Type*) (x x₀ : ∀ i, X (j i))
    (r : ∀ i, ∀ k : {k // k ≠ j i}, X k) :
    (matrixCoordinateSplit j X).symm (x, r) =
      fun i => Function.update ((matrixCoordinateSplit j X).symm (x₀, r) i) (j i) (x i) := by
  funext i k
  by_cases hk : k = j i
  · subst k
    simp [matrixCoordinateSplit, Equiv.piSplitAt]
  · simp [matrixCoordinateSplit, Equiv.piSplitAt, hk]

theorem exists_biased_matrix_coordinate_slice {H I : Type*} [Fintype H] [Fintype I]
    [DecidableEq H] [DecidableEq I]
    (X : I → Type*) [∀ k, Fintype (X k)] [∀ k, Nonempty (X k)]
    (j : H → I) (F : (H → ∀ k, X k) → ℂ) {δ : ℝ}
    (hδ : δ ≤ ‖𝔼 v, F v‖) :
    ∃ b : H → ∀ k, X k, δ ≤ ‖𝔼 x : ∀ i, X (j i),
      F (fun i => Function.update (b i) (j i) (x i))‖ := by
  let e := matrixCoordinateSplit j X
  have he := Fintype.expect_equiv e F (fun p => F (e.symm p)) (fun v => by simp)
  rw [he, ← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm] at hδ
  obtain ⟨r, hr⟩ := exists_biased_finite_slice (fun r x => F (e.symm (x, r))) hδ
  let x₀ : ∀ i, X (j i) := fun i => Classical.choice inferInstance
  refine ⟨e.symm (x₀, r), ?_⟩
  have hmean : (𝔼 x : ∀ i, X (j i), F (e.symm (x, r))) =
      𝔼 x : ∀ i, X (j i), F (fun i => Function.update (e.symm (x₀, r) i) (j i) (x i)) := by
    apply Finset.expect_congr rfl
    intro x _
    exact congrArg F (matrixCoordinateSplit_symm_update j X x x₀ r)
  exact hr.trans_eq (congrArg norm hmean)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CommonIntegerIntervalCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def integerGridStart (a L : ℕ) : ℕ := L * (a / L + 1)

def integerGridEnd (b L : ℕ) : ℕ := L * (b / L)

theorem integerGridStart_bounds (a : ℕ) {L : ℕ} (hL : 0 < L) :
    a ≤ integerGridStart a L ∧ integerGridStart a L ≤ a + L := by
  constructor
  · exact (Nat.lt_mul_div_succ a hL).le
  · dsimp [integerGridStart]
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self a L) L

theorem integerGridEnd_bounds (b : ℕ) {L : ℕ} (hL : 0 < L) :
    integerGridEnd b L ≤ b ∧ b < integerGridEnd b L + L := by
  exact ⟨by simpa only [integerGridEnd, Nat.mul_comm] using Nat.div_mul_le_self b L,
    Nat.lt_mul_div_self_add hL⟩

theorem integer_grid_interval_geometry (a len : ℕ) {L : ℕ} (hL : 0 < L)
    (hsmall : 4 * L ≤ len) :
    a ≤ integerGridStart a L ∧ integerGridEnd (a + len) L ≤ a + len ∧
      integerGridStart a L < integerGridEnd (a + len) L ∧
      integerGridEnd (a + len) L - integerGridStart a L ≤ len ∧
      len ≤ 2 * (integerGridEnd (a + len) L - integerGridStart a L) ∧
      len ≤ (integerGridEnd (a + len) L - integerGridStart a L) + 2 * L := by
  have hs := integerGridStart_bounds a hL
  have he := integerGridEnd_bounds (a + len) hL
  omega

theorem norm_sum_subset_card_loss {α : Type*} [DecidableEq α]
    {S T : Finset α} (hTS : T ⊆ S) (f : α → ℂ) (hf : ∀ x ∈ S, ‖f x‖ ≤ 1) :
    ‖∑ x ∈ S, f x‖ ≤ ‖∑ x ∈ T, f x‖ + (S.card : ℝ) - (T.card : ℝ) := by
  have hsum := Finset.sum_sdiff (f := f) hTS
  have hb : ‖∑ x ∈ S \ T, f x‖ ≤ ((S \ T).card : ℝ) := by
    apply (norm_sum_le _ _).trans
    simpa using Finset.sum_le_sum (fun x hx => hf x (Finset.mem_sdiff.mp hx).1)
  have hc : ((S \ T).card : ℝ) + (T.card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hTS
  have hn := norm_add_le (∑ x ∈ S \ T, f x) (∑ x ∈ T, f x)
  rw [hsum] at hn
  linarith only [hb, hc, hn]

theorem integer_grid_interval_correlation (a len : ℕ) {L : ℕ} (hL : 0 < L)
    {ρ : ℝ} (hρ : 0 < ρ) (hρone : ρ ≤ 1) (hsmall : 4 * (L : ℝ) ≤ ρ * len)
    (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hcorr : ρ ≤ ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + len), f n‖) :
    ρ / 2 ≤ ‖𝔼 n ∈ Finset.Ico (integerGridStart a L : ℤ)
      (integerGridEnd (a + len) L : ℤ), f n‖ := by
  have hsmallNat : 4 * L ≤ len := by
    have h := hsmall.trans (mul_le_of_le_one_left (Nat.cast_nonneg len) hρone)
    exact_mod_cast h
  obtain ⟨hstart, hend, hpos, hlenle, _, hloss⟩ := integer_grid_interval_geometry a len hL hsmallNat
  let S := Finset.Ico (a : ℤ) (a + len)
  let T := Finset.Ico (integerGridStart a L : ℤ) (integerGridEnd (a + len) L : ℤ)
  let d := integerGridEnd (a + len) L - integerGridStart a L
  have hTS : T ⊆ S := by
    intro n hn
    simp only [S, T, Finset.mem_Ico] at hn ⊢
    constructor <;> omega
  have hScard : S.card = len := by simp [S, Int.card_Ico]
  have hTcard : T.card = d := by
    simp only [T, Int.card_Ico]
    rw [← Int.natCast_sub hpos.le, Int.toNat_natCast]
  have hbound := norm_sum_subset_card_loss hTS f (fun n _ => hf n)
  rw [← Finset.card_mul_expect S f, ← Finset.card_mul_expect T f] at hbound
  simp only [norm_mul, Complex.norm_natCast, hScard, hTcard] at hbound
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.sub_pos_of_lt hpos
  have hdlen : (d : ℝ) ≤ len := by exact_mod_cast hlenle
  have hlossR : (len : ℝ) ≤ d + 2 * L := by exact_mod_cast hloss
  have hcor := mul_le_mul_of_nonneg_left hcorr (Nat.cast_nonneg len : (0 : ℝ) ≤ len)
  change ρ / 2 ≤ ‖𝔼 n ∈ T, f n‖
  nlinarith only [hbound, hcor, hsmall, hd, hdlen, hlossR, hρ]

end Erdos3

end

section

namespace Erdos3

theorem exists_exp_integer_grid_scale {p : ℝ} (hp : 0 ≤ p) {N : ℕ}
    (hN : Real.exp (2 * p + 8) ≤ (N : ℝ)) :
    ∃ L : ℕ, 0 < L ∧ 4 * (L : ℝ) ≤ Real.exp (-(2 * p)) * N ∧
      ((N / L + 2 : ℕ) : ℝ) ≤ Real.exp (2 * p + 5) := by
  let x := Real.exp (-(2 * p)) * N / 8
  let L := ⌊x⌋₊
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have h16 : (16 : ℝ) ≤ Real.exp 8 :=
    (by norm_num : (16 : ℝ) ≤ 2 ^ 8).trans (two_pow_le_exp_of_le 8 le_rfl)
  have hscaled : Real.exp 8 ≤ Real.exp (-(2 * p)) * N := by
    calc
      _ = Real.exp (-(2 * p)) * Real.exp (2 * p + 8) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hN (Real.exp_nonneg _)
  have hx2 : 2 ≤ x := by dsimp [x]; linarith only [h16, hscaled]
  have hfloor : (L : ℝ) ≤ x := Nat.floor_le hx0
  have hlt : x < (L : ℝ) + 1 := Nat.lt_floor_add_one x
  have hL : 0 < L := by
    have : (0 : ℝ) < L := by linarith only [hx2, hlt]
    exact_mod_cast this
  have hhalf : x ≤ 2 * (L : ℝ) := by linarith only [hx2, hlt]
  have hupper : 4 * (L : ℝ) ≤ Real.exp (-(2 * p)) * N := by
    dsimp [x] at hfloor hx0
    linarith only [hfloor, hx0]
  have hlower : Real.exp (-(2 * p)) * N ≤ 16 * (L : ℝ) := by
    dsimp [x] at hhalf
    linarith only [hhalf]
  have hNL : (N : ℝ) ≤ 16 * Real.exp (2 * p) * L := by
    calc
      _ = Real.exp (2 * p) * (Real.exp (-(2 * p)) * N) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (2 * p) * (16 * L) :=
        mul_le_mul_of_nonneg_left hlower (Real.exp_nonneg _)
      _ = _ := by ring
  have hdiv : ((N / L : ℕ) : ℝ) ≤ 16 * Real.exp (2 * p) :=
    Nat.cast_div_le.trans ((div_le_iff₀ (by exact_mod_cast hL : (0 : ℝ) < L)).mpr hNL)
  have h18 : (18 : ℝ) ≤ Real.exp 5 :=
    (by norm_num : (18 : ℝ) ≤ 2 ^ 5).trans (two_pow_le_exp_of_le 5 le_rfl)
  refine ⟨L, hL, hupper, ?_⟩
  calc
    _ = ((N / L : ℕ) : ℝ) + 2 := by norm_cast
    _ ≤ 18 * Real.exp (2 * p) := by
      have h1 := Real.one_le_exp (show 0 ≤ 2 * p by positivity)
      linarith only [hdiv, h1]
    _ ≤ Real.exp 5 * Real.exp (2 * p) := mul_le_mul_of_nonneg_right h18 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_common_integer_interval {G : Type*} {p : ℝ} (hp : 0 ≤ p) {N : ℕ}
    (hN : Real.exp (2 * p + 8) ≤ (N : ℝ))
    (H : Finset G) (hH : H.Nonempty) (start len : G → ℕ)
    (hend : ∀ t ∈ H, start t + len t ≤ N)
    (hshort : ∀ t ∈ H, 2 * ((len t : ℤ) - 1) < N)
    (hlength : ∀ t ∈ H, Real.exp (-p) * N ≤ (len t : ℝ))
    (f : G → ℤ → ℂ) (hf : ∀ t ∈ H, ∀ n, ‖f t n‖ ≤ 1)
    (hcorr : ∀ t ∈ H, Real.exp (-p) ≤
      ‖𝔼 n ∈ Finset.Ico (start t : ℤ) (start t + len t), f t n‖) :
    ∃ S : Finset G, S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-(4 * p + 10)) * (H.card : ℝ) ≤ (S.card : ℝ) ∧
      ∃ a d : ℕ, 0 < d ∧ a + d ≤ N ∧ 2 * ((d : ℤ) - 1) < N ∧
        Real.exp (-(p + 1)) * N ≤ (d : ℝ) ∧
        ∀ t ∈ S, Real.exp (-(p + 1)) ≤
          ‖𝔼 n ∈ Finset.Ico (a : ℤ) (a + d), f t n‖ := by
  classical
  obtain ⟨L, hL, hscale, hgrid⟩ := exists_exp_integer_grid_scale hp hN
  have hrho : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hp])
  have hsmall (t : G) (ht : t ∈ H) : 4 * (L : ℝ) ≤ Real.exp (-p) * len t := by
    apply hscale.trans
    calc
      _ = Real.exp (-p) * (Real.exp (-p) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlength t ht) (Real.exp_nonneg _)
  have hsmallNat (t : G) (ht : t ∈ H) : 4 * L ≤ len t := by
    exact_mod_cast (hsmall t ht).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hrho)
  let P := Fin (N / L + 2) × Fin (N / L + 2)
  let rel (t : G) (_ : Unit) (c : P) : Prop :=
    start t / L + 1 = c.1.val ∧ (start t + len t) / L = c.2.val
  have hchoice : ∀ t ∈ H, ∀ u, ∃ c, rel t u c := by
    intro t ht _
    have hs : start t ≤ N := by have hh := hend t ht; omega
    have hsd : start t / L ≤ N / L := Nat.div_le_div_right hs
    have hed : (start t + len t) / L ≤ N / L := Nat.div_le_div_right (hend t ht)
    exact ⟨(⟨start t / L + 1, by omega⟩, ⟨(start t + len t) / L, by omega⟩), rfl, rfl⟩
  have hcount : (Fintype.card P : ℝ) ≤ Real.exp (4 * p + 10) := by
    simp only [P, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ Real.exp (2 * p + 5) * Real.exp (2 * p + 5) :=
        mul_le_mul hgrid hgrid (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨c, S, hSH, hS, hSdense, hfixed⟩ := exists_large_fixed_choices H hH rel hchoice hcount
  let a := L * (c ()).1.val
  let b := L * (c ()).2.val
  let d := b - a
  have hround (t : G) (ht : t ∈ S) :
      integerGridStart (start t) L = a ∧ integerGridEnd (start t + len t) L = b := by
    obtain ⟨hs, he⟩ := hfixed t ht ()
    constructor
    · dsimp only [integerGridStart, a]
      rw [hs]
    · dsimp only [integerGridEnd, b]
      rw [he]
  obtain ⟨t0, ht0⟩ := hS
  have ht0H := hSH ht0
  have hgeom := integer_grid_interval_geometry (start t0) (len t0) hL (hsmallNat t0 ht0H)
  rw [(hround t0 ht0).1, (hround t0 ht0).2] at hgeom
  obtain ⟨_, hb, hab, hdlen, hhalf, _⟩ := hgeom
  have had : a + d = b := Nat.add_sub_of_le hab.le
  have hd : 0 < d := Nat.sub_pos_of_lt hab
  have hbN : b ≤ N := hb.trans (hend t0 ht0H)
  have hdshort : 2 * ((d : ℤ) - 1) < N := by
    have hs := hshort t0 ht0H
    change d ≤ len t0 at hdlen
    omega
  have hhalfR : (len t0 : ℝ) ≤ 2 * d := by exact_mod_cast hhalf
  have hvol : Real.exp (-p) / 2 * N ≤ (d : ℝ) := by
    have hv := hlength t0 ht0H
    nlinarith only [hv, hhalfR]
  have hthreshold : Real.exp (-(p + 1)) ≤ Real.exp (-p) / 2 := by
    simpa only [show -(p + 1) = -p - 1 by ring] using exp_sub_one_le_half_exp (-p)
  refine ⟨S, hSH, ⟨t0, ht0⟩, ?_, a, d, hd, ?_, hdshort, ?_, ?_⟩
  · simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hSdense
  · omega
  · exact (mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg _)).trans hvol
  · intro t ht
    have hc := integer_grid_interval_correlation (start t) (len t) hL
      (Real.exp_pos (-p)) hrho (hsmall t (hSH ht)) (f t) (hf t (hSH ht)) (hcorr t (hSH ht))
    rw [(hround t ht).1, (hround t ht).2] at hc
    have hupp : (a : ℤ) + d = b := by exact_mod_cast had
    simpa only [hupp] using hthreshold.trans hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteInnerProgressionFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_finset_expect_le_one {X : Type*} (A : Finset X) (f : X → ℂ)
    (hf : ∀ x ∈ A, ‖f x‖ ≤ 1) : ‖𝔼 x ∈ A, f x‖ ≤ 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · exact (RCLike.norm_expect_le (K := ℂ)).trans (Finset.expect_le hA hf)

theorem norm_expect_subset_sub_le {X : Type*} [DecidableEq X]
    (A B : Finset X) (hA : A.Nonempty) (hAB : A ⊆ B)
    (f : X → ℂ) (hf : ∀ x ∈ B, ‖f x‖ ≤ 1) :
    ‖(𝔼 x ∈ A, f x) - 𝔼 x ∈ B, f x‖ ≤ 2 * (1 - (A.card : ℝ) / B.card) := by
  have hB : B.Nonempty := hA.mono hAB
  have hB0 : (B.card : ℂ) ≠ 0 := by exact_mod_cast hB.card_ne_zero
  have hBR : 0 < (B.card : ℝ) := by exact_mod_cast hB.card_pos
  have hmean := norm_finset_expect_le_one A f (fun x hx => hf x (hAB hx))
  have hsum : (∑ x ∈ B \ A, f x) + ∑ x ∈ A, f x = ∑ x ∈ B, f x :=
    Finset.sum_sdiff hAB
  have hc : ((B \ A).card : ℂ) + (A.card : ℂ) = B.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hAB
  have heq : (𝔼 x ∈ A, f x) - 𝔼 x ∈ B, f x =
      (∑ x ∈ B \ A, ((𝔼 a ∈ A, f a) - f x)) / (B.card : ℂ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [sub_div, mul_div_assoc, Finset.expect_eq_sum_div_card B]
    have hAeq := Finset.card_mul_expect A f
    field_simp
    linear_combination hAeq + hsum - (𝔼 a ∈ A, f a) * hc
  have hnorm : ‖∑ x ∈ B \ A, ((𝔼 a ∈ A, f a) - f x)‖ ≤
      2 * ((B \ A).card : ℝ) := by
    calc
      _ ≤ ∑ x ∈ B \ A, ‖(𝔼 a ∈ A, f a) - f x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ B \ A, (2 : ℝ) := Finset.sum_le_sum (fun x hx =>
        (norm_sub_le _ _).trans (by linarith [hf x (Finset.mem_sdiff.mp hx).1]))
      _ = _ := by simp [mul_comm]
  rw [heq, norm_div, Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right hnorm hBR.le).trans_eq
  have hcR : ((B \ A).card : ℝ) + (A.card : ℝ) = B.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hAB
  field_simp
  nlinarith

theorem norm_expect_injective_sub_le {X Y : Type*} [DecidableEq Y]
    (A : Finset X) (B : Finset Y) (hA : A.Nonempty) (g : X → Y)
    (hg : Set.InjOn g A) (hB : ∀ x ∈ A, g x ∈ B)
    (f : Y → ℂ) (hf : ∀ y ∈ B, ‖f y‖ ≤ 1) :
    ‖(𝔼 x ∈ A, f (g x)) - 𝔼 y ∈ B, f y‖ ≤ 2 * (1 - (A.card : ℝ) / B.card) := by
  have h := norm_expect_subset_sub_le (A.image g) B (hA.image g)
    (Finset.image_subset_iff.mpr hB) f hf
  simpa only [Finset.expect_image hg, Finset.card_image_of_injOn hg] using h

namespace FiniteProbabilityWeights

theorem translated_subset_mixture_compare {X Y Z : Type*} [Fintype Z] [DecidableEq Y]
    (p : FiniteProbabilityWeights Z) (A : Finset X) (B : Finset Y) (hA : A.Nonempty)
    (g : Z → X → Y) (hg : ∀ z, Set.InjOn (g z) A)
    (hB : ∀ z x, x ∈ A → g z x ∈ B)
    (f : Y → ℂ) (hf : ∀ y ∈ B, ‖f y‖ ≤ 1) :
    ‖(𝔼 x ∈ A, p.complexMean (fun z => f (g z x))) - 𝔼 y ∈ B, f y‖ ≤
      2 * (1 - (A.card : ℝ) / B.card) := by
  rw [← p.complexMean_finset_expect]
  have hc : p.complexMean (fun _ => 𝔼 y ∈ B, f y) = 𝔼 y ∈ B, f y := by
    simp only [complexMean, ← Finset.sum_mul, ← Complex.ofReal_sum, p.total,
      Complex.ofReal_one, one_mul]
  rw [← hc]
  exact (p.norm_complexMean_sub_le _ _ (fun _ => 2 * (1 - (A.card : ℝ) / B.card))
    (fun z _ => norm_expect_injective_sub_le A B hA (g z) (hg z) (hB z) f hf)).trans_eq
    (p.mean_const _)

end FiniteProbabilityWeights
end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def finiteSitePreimage {T X : Type*} [Fintype T] [DecidableEq T] [DecidableEq X]
    (e : T → X) (A : Finset X) : Finset T := Finset.univ.filter (fun t => e t ∈ A)

theorem image_finiteSitePreimage {T X : Type*} [Fintype T] [DecidableEq T] [DecidableEq X]
    (e : T → X) (A : Finset X) (hA : A ⊆ Finset.univ.image e) :
    (finiteSitePreimage e A).image e = A := by
  ext x
  simp only [Finset.mem_image, finiteSitePreimage, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht
  · intro hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp (hA hx)
    exact ⟨t, hx, rfl⟩

theorem finiteSitePreimage_card {T X : Type*} [Fintype T] [DecidableEq T] [DecidableEq X]
    (e : T → X) (he : Function.Injective e) (A : Finset X)
    (hA : A ⊆ Finset.univ.image e) : (finiteSitePreimage e A).card = A.card := by
  have h := congrArg Finset.card (image_finiteSitePreimage e A hA)
  simpa only [Finset.card_image_of_injective _ he] using h

theorem finiteSitePreimage_subset {T X : Type*} [Fintype T] [DecidableEq T] [DecidableEq X]
    (e : T → X) (he : Function.Injective e) (A : Finset X) (S : Finset T)
    (hA : A ⊆ S.image e) : finiteSitePreimage e A ⊆ S := by
  intro t ht
  have het : e t ∈ A := (Finset.mem_filter.mp ht).2
  obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp (hA het)
  exact he hst ▸ hs

noncomputable def finiteSiteInnerFamily {T X : Type*} [Fintype T] [DecidableEq T] [DecidableEq X]
    (e : T → X) (D : Finset (Finset X)) : Finset (Finset T) :=
  (D.filter (fun A => A ⊆ Finset.univ.image e)).image (finiteSitePreimage e)

theorem finiteSiteInnerFamily_card {T X : Type*} [Fintype T] [DecidableEq T] [DecidableEq X]
    (e : T → X) (D : Finset (Finset X)) : (finiteSiteInnerFamily e D).card ≤ D.card :=
  Finset.card_image_le.trans (Finset.card_filter_le _ _)

theorem mem_finiteSiteInnerFamily {T X : Type*} [Fintype T] [DecidableEq T] [DecidableEq X]
    (e : T → X) (D : Finset (Finset X)) {A : Finset X}
    (hAD : A ∈ D) (hA : A ⊆ Finset.univ.image e) :
    finiteSitePreimage e A ∈ finiteSiteInnerFamily e D :=
  Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAD, hA⟩, rfl⟩

theorem finiteSiteInnerFamily_image_mem {T X : Type*} [Fintype T] [DecidableEq T] [DecidableEq X]
    (e : T → X) (D : Finset (Finset X)) {A : Finset T}
    (hA : A ∈ finiteSiteInnerFamily e D) : A.image e ∈ D := by
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
  rw [image_finiteSitePreimage e B (Finset.mem_filter.mp hB).2]
  exact (Finset.mem_filter.mp hB).1

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_finite_inner_interval_family {p : ℝ} (hp : 0 ≤ p) (N : ℕ) :
    ∃ C : Finset (Finset ℤ), (C.card : ℝ) ≤ Real.exp (4 * p + 18) ∧
      (∀ S ∈ C, ∃ a b : ℕ, S = Finset.Ico (a : ℤ) (b : ℤ)) ∧
      ∀ a len : ℕ, a + len ≤ N → 0 < len → Real.exp (-p) * N ≤ (len : ℝ) →
        ∃ S ∈ C, S.Nonempty ∧ S ⊆ Finset.Ico (a : ℤ) (a + len) ∧
          (len : ℝ) ≤ 2 * S.card ∧
          2 * (1 - (S.card : ℝ) / len) ≤ Real.exp (-p) := by
  classical
  by_cases hN : Real.exp (2 * p + 8) ≤ (N : ℝ)
  · obtain ⟨L, hL, hscale, hgrid⟩ := exists_exp_integer_grid_scale hp hN
    let C := (Finset.univ : Finset (Fin (N / L + 2) × Fin (N / L + 2))).image
      (fun c => Finset.Ico (L * c.1.val : ℤ) (L * c.2.val : ℤ))
    refine ⟨C, ?_, ?_, ?_⟩
    · have hc : C.card ≤ (N / L + 2) * (N / L + 2) :=
        (Finset.card_image_le).trans_eq (by simp)
      calc
        (C.card : ℝ) ≤ (N / L + 2 : ℕ) * (N / L + 2 : ℕ) := by exact_mod_cast hc
        _ ≤ Real.exp (2 * p + 5) * Real.exp (2 * p + 5) :=
          mul_le_mul hgrid hgrid (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = Real.exp (4 * p + 10) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
    · intro S hS
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨L * c.1.val, L * c.2.val, by simp only [Nat.cast_mul]⟩
    · intro a len hend hlen hdense
      have hrho : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hsmall : 4 * (L : ℝ) ≤ Real.exp (-p) * len := by
        calc
          _ ≤ Real.exp (-(2 * p)) * N := hscale
          _ = Real.exp (-p) * (Real.exp (-p) * N) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdense (Real.exp_nonneg _)
      have hsN : 4 * L ≤ len := by
        exact_mod_cast hsmall.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hrho)
      obtain ⟨hstart, hstop, hne, _, hhalf, hloss⟩ := integer_grid_interval_geometry a len hL hsN
      let S := Finset.Ico (integerGridStart a L : ℤ) (integerGridEnd (a + len) L : ℤ)
      have hcard : S.card = integerGridEnd (a + len) L - integerGridStart a L := by
        simp only [S, Int.card_Ico]
        rw [← Int.natCast_sub hne.le, Int.toNat_natCast]
      have hadiv : a / L ≤ N / L := Nat.div_le_div_right (by omega)
      have hbdiv : (a + len) / L ≤ N / L := Nat.div_le_div_right hend
      refine ⟨S, ?_, ?_, ?_, ?_, ?_⟩
      · exact Finset.mem_image.mpr
          ⟨(⟨a / L + 1, by omega⟩, ⟨(a + len) / L, by omega⟩), Finset.mem_univ _, by
            simp only [S, integerGridStart, integerGridEnd, Nat.cast_mul]⟩
      · apply Finset.card_pos.mp
        rw [hcard]
        exact Nat.sub_pos_of_lt hne
      · intro x hx
        simp only [S, Finset.mem_Ico] at hx ⊢
        constructor <;> omega
      · rw [hcard]
        exact_mod_cast hhalf
      · have hlossR : (len : ℝ) ≤ S.card + 2 * L := by rw [hcard]; exact_mod_cast hloss
        have hlenR : (0 : ℝ) < len := by exact_mod_cast hlen
        have he : 2 * (1 - (S.card : ℝ) / len) = 2 * ((len : ℝ) - S.card) / len := by
          field_simp
        rw [he]
        apply (div_le_iff₀ hlenR).mpr
        linarith
  · let C := (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).image
      (fun c => Finset.Ico (c.1.val : ℤ) (c.2.val : ℤ))
    refine ⟨C, ?_, ?_, ?_⟩
    · have h1 : (1 : ℝ) ≤ Real.exp (2 * p + 8) := Real.one_le_exp (by positivity)
      have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hNp : (N + 1 : ℕ) ≤ Real.exp (2 * p + 9) := by
        have hs : (N : ℝ) + 1 ≤ 2 * Real.exp (2 * p + 8) := by linarith
        calc
          ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_cast
          _ ≤ 2 * Real.exp (2 * p + 8) := hs
          _ ≤ Real.exp 1 * Real.exp (2 * p + 8) :=
            mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
          _ = _ := by rw [← Real.exp_add]; congr 1; ring
      have hc : C.card ≤ (N + 1) * (N + 1) :=
        (Finset.card_image_le).trans_eq (by simp)
      calc
        (C.card : ℝ) ≤ (N + 1 : ℕ) * (N + 1 : ℕ) := by exact_mod_cast hc
        _ ≤ Real.exp (2 * p + 9) * Real.exp (2 * p + 9) :=
          mul_le_mul hNp hNp (Nat.cast_nonneg _) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    · intro S hS
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨c.1.val, c.2.val, rfl⟩
    · intro a len hend hlen _
      have hcard : (Finset.Ico (a : ℤ) (a + len)).card = len := by simp
      refine ⟨Finset.Ico (a : ℤ) (a + len), ?_, ?_, Finset.Subset.refl _, ?_, ?_⟩
      · exact Finset.mem_image.mpr
          ⟨(⟨a, by omega⟩, ⟨a + len, by omega⟩), Finset.mem_univ _, by simp⟩
      · exact Finset.card_pos.mp (by simpa only [hcard] using hlen)
      · rw [hcard]
        nlinarith [Nat.cast_nonneg (α := ℝ) len]
      · rw [hcard, div_self (by exact_mod_cast hlen.ne' : (len : ℝ) ≠ 0)]
        simpa using Real.exp_nonneg (-p)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_finset_expect_sub_const_le {X : Type*} (S : Finset X) (hS : S.Nonempty)
    (f : X → ℂ) (c : ℂ) {ε : ℝ} (hf : ∀ x ∈ S, ‖f x-c‖ ≤ ε) :
    ‖(𝔼 x ∈ S, f x)-c‖ ≤ ε := by
  calc
    _ = ‖Finset.expect S (fun x => f x-c)‖ := by
      rw [Finset.expect_sub_distrib, Finset.expect_const hS]
    _ ≤ Finset.expect S (fun x => ‖f x-c‖) := RCLike.norm_expect_le (K := ℂ)
    _ ≤ ε := Finset.expect_le hS hf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem piFinset_inner_card_loss {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (A B : ∀ i, Finset (X i))
    (hB : ∀ i, (B i).Nonempty) (hsub : ∀ i, A i ⊆ B i) :
    1 - ((Fintype.piFinset A).card : ℝ) / (Fintype.piFinset B).card ≤
      ∑ i, (1 - ((A i).card : ℝ) / (B i).card) := by
  let r : I → ℝ := fun i => ((A i).card : ℝ) / (B i).card
  have hr (i : I) : r i ∈ Set.Icc (0 : ℝ) 1 := by
    have hpos : (0 : ℝ) < (B i).card := by exact_mod_cast (hB i).card_pos
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    exact (div_le_one hpos).mpr (by exact_mod_cast Finset.card_le_card (hsub i))
  have hprod := one_sub_sum_le_positive_prod Finset.univ r (fun i => 1 - r i)
    (fun i _ => (hr i).1) (fun i _ => ⟨by linarith [(hr i).2], by linarith [(hr i).1]⟩)
    (fun i _ => by linarith)
  have he : ((Fintype.piFinset A).card : ℝ) / (Fintype.piFinset B).card = ∏ i, r i := by
    simp only [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_div_distrib, r]
  rw [he]
  change 1 - ∏ i, r i ≤ ∑ i, (1 - r i)
  linarith

theorem piFinset_inner_normalized_loss {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} (A B : ∀ i, Finset (X i))
    (hB : ∀ i, (B i).Nonempty) (hsub : ∀ i, A i ⊆ B i) (ε : I → ℝ)
    (hloss : ∀ i, 2 * (1 - ((A i).card : ℝ) / (B i).card) ≤ ε i) :
    2 * (1 - ((Fintype.piFinset A).card : ℝ) / (Fintype.piFinset B).card) ≤ ∑ i, ε i := by
  calc
    _ ≤ 2 * ∑ i, (1 - ((A i).card : ℝ) / (B i).card) :=
      mul_le_mul_of_nonneg_left (piFinset_inner_card_loss A B hB hsub) (by norm_num)
    _ = ∑ i, 2 * (1 - ((A i).card : ℝ) / (B i).card) := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hloss i)

end Erdos3

end

section

namespace Erdos3

theorem exists_finite_inner_progression_family {p : ℝ} (hp : 0 ≤ p) (N M : ℕ) :
    ∃ D : Finset (Finset ℤ), (D.card : ℝ) ≤ M ^ 2 * Real.exp (4 * p + 18) ∧
      (∀ A ∈ D, ∃ m r a b : ℕ, 0 < m ∧ m ≤ M ∧ r < M ∧
        A = (Finset.Ico (a : ℤ) (b : ℤ)).image (fun x => (r : ℤ) + m * x)) ∧
      ∀ a len m r : ℕ, a + len ≤ N → 0 < len → 0 < m → m ≤ M → r < M →
        Real.exp (-p) * N ≤ (len : ℝ) →
        ∃ A ∈ D, A.Nonempty ∧
          A ⊆ (Finset.Ico (a : ℤ) (a + len)).image (fun x => (r : ℤ) + m * x) ∧
          (len : ℝ) ≤ 2 * A.card ∧
          2 * (1 - (A.card : ℝ) / len) ≤ Real.exp (-p) := by
  classical
  obtain ⟨C, hcount, hshape, hcover⟩ := exists_finite_inner_interval_family hp N
  let D := (Finset.univ : Finset (Fin M × Fin M)).biUnion (fun c =>
    C.image (fun S => S.image (fun x => (c.2.val : ℤ) + (c.1.val + 1 : ℕ) * x)))
  have hcard : D.card ≤ M ^ 2 * C.card := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _c : Fin M × Fin M, C.card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = _ := by simp [pow_two, mul_assoc]
  refine ⟨D, ?_, ?_, ?_⟩
  · exact (show (D.card : ℝ) ≤ M ^ 2 * C.card by exact_mod_cast hcard).trans
      (mul_le_mul_of_nonneg_left hcount (sq_nonneg _))
  · intro A hA
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a, b, rfl⟩ := hshape S hS
    exact ⟨c.1.val + 1, c.2.val, a, b, by omega, by omega, c.2.isLt, rfl⟩
  · intro a len m r hend hlen hm hmM hr hdense
    obtain ⟨S, hS, hSn, hsub, hhalf, herr⟩ := hcover a len hend hlen hdense
    let g : ℤ → ℤ := fun x => (r : ℤ) + m * x
    have hg : Function.Injective g := by
      intro x y he
      exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℤ) ≠ 0) (add_left_cancel he)
    refine ⟨S.image g, ?_, hSn.image g, Finset.image_subset_image hsub, ?_, ?_⟩
    · apply Finset.mem_biUnion.mpr
      refine ⟨(⟨m - 1, by omega⟩, ⟨r, hr⟩), Finset.mem_univ _, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨S, hS, by simp only [Nat.sub_add_cancel hm, g]⟩
    · simpa only [Finset.card_image_of_injective S hg] using hhalf
    · simpa only [Finset.card_image_of_injective S hg] using herr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ClearedSectionFrequency
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem clearedMatrix_real_entry {I S : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (T : Matrix I S ℚ) (i : I) (s : S) :
    ((clearedMatrix T i s : ℤ) : ℝ) = (matrixDenominator T : ℝ) * (T i s : ℝ) := by
  have h : ((clearedMatrix T i s : ℤ) : ℚ) = (matrixDenominator T : ℚ) * T i s :=
    congrFun (congrFun (clearedMatrix_cast T) i) s
  exact_mod_cast h

noncomputable def sectionIntegerFrequency {I S J : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (T : Matrix I S ℚ) (frequency : Matrix I J ℤ) :
    Matrix S J ℤ := (clearedMatrix T)ᵀ * frequency

theorem sectionIntegerFrequency_real {I S J : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (T : Matrix I S ℚ) (frequency : Matrix I J ℤ) :
    Matrix.of (fun s a => ((sectionIntegerFrequency T frequency s a : ℤ) : ℝ)) =
      (matrixDenominator T : ℝ) •
        ((Matrix.of (fun i s => (T i s : ℝ)))ᵀ * Matrix.of (fun i a => (frequency i a : ℝ))) := by
  funext s a
  change ((∑ i, clearedMatrix T i s * frequency i a : ℤ) : ℝ) =
    (matrixDenominator T : ℝ) * (∑ i, (T i s : ℝ) * (frequency i a : ℝ))
  simp only [Int.cast_sum, Int.cast_mul, clearedMatrix_real_entry, Finset.mul_sum, mul_assoc]

theorem sectionIntegerFrequency_bound {I S J : Type*} [Fintype I] [Fintype S]
    [DecidableEq I] [DecidableEq S] (T : Matrix I S ℚ) (frequency : Matrix I J ℤ)
    {C H : ℝ} (hH : 0 ≤ H)
    (hfrequency : ∀ i a, |(frequency i a : ℝ)| ≤ C)
    (hT : ∀ i s, |(T i s : ℝ)| ≤ H) (s : S) (a : J) :
    |(sectionIntegerFrequency T frequency s a : ℝ)| ≤
      (Fintype.card I : ℝ) * C * (matrixDenominator T : ℝ) * H := by
  change |((∑ i, clearedMatrix T i s * frequency i a : ℤ) : ℝ)| ≤ _
  rw [Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : I, (matrixDenominator T : ℝ) * H * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [Int.cast_mul, abs_mul, clearedMatrix_real_entry, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ matrixDenominator T from Nat.cast_nonneg _)]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hT i s) (Nat.cast_nonneg _))
        (hfrequency i a) (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hH)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearQuotientCoverAverage
noncomputable section
namespace OAI

section

namespace Erdos3

def quotientIntegerCover {E : Type*} [AddCommGroup E] (Γ : AddSubgroup E) (q : ℕ) :
    (E ⧸ Γ) →+ (E ⧸ Γ) := nsmulAddMonoidHom q

theorem quotientIntegerCover_mk {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : AddSubgroup E) (q : ℕ) (x : E) :
    quotientIntegerCover Γ q (QuotientAddGroup.mk' Γ x) =
      QuotientAddGroup.mk' Γ ((q : ℝ) • x) := by
  change q • QuotientAddGroup.mk' Γ x = _
  rw [Nat.cast_smul_eq_nsmul, map_nsmul]

theorem quotientIntegerCover_surjective {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : AddSubgroup E) (q : ℕ) (hq : 0 < q) :
    Function.Surjective (quotientIntegerCover Γ q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective Γ y
  refine ⟨QuotientAddGroup.mk' Γ ((q : ℝ)⁻¹ • x), ?_⟩
  rw [quotientIntegerCover_mk, smul_smul, mul_inv_cancel₀ hq0, one_smul]

theorem quotientIntegerCover_continuous {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (Γ : AddSubgroup E) (q : ℕ) :
    Continuous (quotientIntegerCover Γ q) := continuous_id.nsmul q

end Erdos3

end

section

namespace Erdos3

open MeasureTheory CircleFourier
open scoped Classical

theorem character_half : character ((1 / 2 : ℝ) : CircleFourier.Circle) = -1 := by
  have h := fourier_add_half_inv_index (T := (1 : ℝ)) (n := 1)
    (by norm_num) (by norm_num) (0 : CircleFourier.Circle)
  simpa [fourier_apply, character] using h

theorem quotientLinearCharacter_integral {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Γ : AddSubgroup E) [MeasurableSpace (E ⧸ Γ)] [MeasurableAdd₂ (E ⧸ Γ)]
    (L : E →ₗ[ℝ] ℝ) (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n)
    (μ : Measure (E ⧸ Γ)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    (∫ x, quotientLinearCharacter Γ L hint x ∂μ) = if L = 0 then 1 else 0 := by
  classical
  by_cases hL : L = 0
  · subst L
    simp only [quotientLinearCharacter_zero, ite_true, integral_const, probReal_univ, one_smul]
  · rw [ite_eq_right hL]
    have hx : ∃ x, L x ≠ 0 := by
      by_contra hn
      apply hL
      push Not at hn
      ext x
      exact hn x
    obtain ⟨x, hx⟩ := hx
    let v := ((1 / 2) / L x) • x
    have hv : L v = 1 / 2 := by
      change L (((1 / 2) / L x) • x) = _
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
    apply integral_eq_zero_of_add_left_eq_neg (g := QuotientAddGroup.mk' Γ v)
    intro y
    rw [quotientLinearCharacter_add, quotientLinearCharacter_mk, hv, character_half, neg_one_mul]

theorem quotientLinearCharacter_integrable {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (Γ : AddSubgroup E)
    [MeasurableSpace (E ⧸ Γ)] [BorelSpace (E ⧸ Γ)]
    (L : E →ₗ[ℝ] ℝ) (hint : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) (hL : Continuous L)
    (μ : Measure (E ⧸ Γ)) [IsFiniteMeasure μ] :
    Integrable (quotientLinearCharacter Γ L hint) μ := by
  apply Integrable.of_bound (quotientLinearCharacter_continuous Γ L hint hL).aestronglyMeasurable 1
  exact ae_of_all μ (fun x => (quotientLinearCharacter_norm Γ L hint x).le)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module

noncomputable def probabilityAddHaar (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.addHaarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance probabilityAddHaar_probability (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : IsProbabilityMeasure (probabilityAddHaar G) where
  measure_univ := Measure.addHaarMeasure_self

instance probabilityAddHaar_invariant (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : (probabilityAddHaar G).IsAddLeftInvariant :=
  inferInstanceAs (Measure.addHaarMeasure _).IsAddLeftInvariant

theorem compact_quotient_of_integral_basis {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    (Γ : AddSubgroup E) (b : Basis ι ℝ E) (hb : ∀ i, b i ∈ Γ) : CompactSpace (E ⧸ Γ) := by
  let L := Submodule.span ℤ (Set.range b)
  have hin : L ≤ Γ.toIntSubmodule := Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hb i)
  have hc := IsZLattice.isCompact_range_of_periodic L (QuotientAddGroup.mk' Γ)
    (QuotientAddGroup.isQuotientMap_mk Γ).continuous (by
      intro x z hz
      rw [map_add]
      have hzero : QuotientAddGroup.mk' Γ z = 0 :=
        (QuotientAddGroup.eq_zero_iff z).mpr (hin hz)
      rw [hzero, add_zero])
  rw [Set.range_eq_univ.mpr (QuotientAddGroup.mk'_surjective Γ)] at hc
  exact ⟨hc⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Γ : AddSubgroup V)
  (R : V →ₗ[ℝ] V) (hR : ∀ x ∈ Γ, R x ∈ Γ)

noncomputable def linearQuotientEndomorphism : (V ⧸ Γ) →+ (V ⧸ Γ) :=
  QuotientAddGroup.map Γ Γ R.toAddMonoidHom hR

noncomputable def linearQuotientAverage [MeasurableSpace (V ⧸ Γ)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (V ⧸ Γ)) (f : (V ⧸ Γ) → W) (x : V ⧸ Γ) : W :=
  ∫ y, f (x + linearQuotientEndomorphism Γ R hR y) ∂μ

theorem linearQuotientAverage_bound [MeasurableSpace (V ⧸ Γ)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (V ⧸ Γ)) [IsProbabilityMeasure μ] (f : (V ⧸ Γ) → W)
    {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (x : V ⧸ Γ) :
    ‖linearQuotientAverage Γ R hR μ f x‖ ≤ B := by
  have h := norm_integral_le_of_norm_le (integrable_const B (μ := μ))
    (ae_of_all μ (fun y => hf (x + linearQuotientEndomorphism Γ R hR y)))
  simpa only [linearQuotientAverage, integral_const, probReal_univ, one_smul] using h

theorem linearQuotientAverage_nonneg [MeasurableSpace (V ⧸ Γ)]
    (μ : Measure (V ⧸ Γ)) (f : (V ⧸ Γ) → ℝ) (hf : ∀ x, 0 ≤ f x) (x : V ⧸ Γ) :
    0 ≤ linearQuotientAverage Γ R hR μ f x := integral_nonneg (fun _ => hf _)

theorem linearQuotientAverage_character [MeasurableSpace (V ⧸ Γ)] [MeasurableAdd₂ (V ⧸ Γ)]
    (μ : Measure (V ⧸ Γ)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (L : V →ₗ[ℝ] ℝ) (hL : ∀ x ∈ Γ, ∃ n : ℤ, L x = n) (x : V ⧸ Γ) :
    linearQuotientAverage Γ R hR μ (quotientLinearCharacter Γ L hL) x =
      if L.comp R = 0 then quotientLinearCharacter Γ L hL x else 0 := by
  have hr : ∀ y ∈ Γ, ∃ n : ℤ, L.comp R y = n := fun y hy => hL (R y) (hR y hy)
  have he (y : V ⧸ Γ) :
      quotientLinearCharacter Γ L hL (linearQuotientEndomorphism Γ R hR y) =
        quotientLinearCharacter Γ (L.comp R) hr y := by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective Γ y
    rfl
  unfold linearQuotientAverage
  simp_rw [quotientLinearCharacter_add, he]
  rw [integral_const_mul, quotientLinearCharacter_integral]
  split_ifs <;> simp

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Γ : AddSubgroup V)
  (R : V →ₗ[ℝ] V) (hR : ∀ x ∈ Γ, R x ∈ Γ)

theorem linearQuotientEndomorphism_continuous [TopologicalSpace V] (hRc : Continuous R) :
    Continuous (linearQuotientEndomorphism Γ R hR) := by
  apply (QuotientAddGroup.isQuotientMap_mk Γ).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp hRc

theorem linearQuotientAverage_invariant [MeasurableSpace (V ⧸ Γ)] [MeasurableAdd₂ (V ⧸ Γ)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (V ⧸ Γ)) [μ.IsAddLeftInvariant] (f : (V ⧸ Γ) → W) (x z : V ⧸ Γ) :
    linearQuotientAverage Γ R hR μ f (x + linearQuotientEndomorphism Γ R hR z) =
      linearQuotientAverage Γ R hR μ f x := by
  have h := integral_add_left_eq_self (μ := μ)
    (fun y => f (x + linearQuotientEndomorphism Γ R hR y)) z
  simpa only [linearQuotientAverage, map_add, add_assoc] using h

theorem linearQuotientAverage_idempotent [MeasurableSpace (V ⧸ Γ)] [MeasurableAdd₂ (V ⧸ Γ)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (μ : Measure (V ⧸ Γ)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (f : (V ⧸ Γ) → W) (x : V ⧸ Γ) :
    linearQuotientAverage Γ R hR μ (linearQuotientAverage Γ R hR μ f) x =
      linearQuotientAverage Γ R hR μ f x := by
  change (∫ y, linearQuotientAverage Γ R hR μ f
    (x + linearQuotientEndomorphism Γ R hR y) ∂μ) = _
  simp only [linearQuotientAverage_invariant, integral_const, probReal_univ, one_smul]

theorem linearQuotientAverage_approx [MeasurableSpace (V ⧸ Γ)]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (V ⧸ Γ)) [IsProbabilityMeasure μ] (f g : (V ⧸ Γ) → W)
    {ε : ℝ} (hε : ∀ x, ‖f x - g x‖ ≤ ε) (x : V ⧸ Γ)
    (hf : Integrable (fun y => f (x + linearQuotientEndomorphism Γ R hR y)) μ)
    (hg : Integrable (fun y => g (x + linearQuotientEndomorphism Γ R hR y)) μ) :
    ‖linearQuotientAverage Γ R hR μ f x - linearQuotientAverage Γ R hR μ g x‖ ≤ ε := by
  unfold linearQuotientAverage
  rw [← integral_sub hf hg]
  exact linearQuotientAverage_bound Γ R hR μ (fun x => f x - g x) hε x

theorem linearQuotientAverage_probability [MeasurableSpace (V ⧸ Γ)]
    [MeasurableAdd₂ (V ⧸ Γ)] [MeasurableNeg (V ⧸ Γ)]
    (μ : Measure (V ⧸ Γ)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (hRm : Measurable (linearQuotientEndomorphism Γ R hR))
    (f : (V ⧸ Γ) → ℝ) (hfm : Measurable f) (hfi : Integrable f μ)
    (hf0 : ∀ x, 0 ≤ f x) (hfmass : (∫ x, f x ∂μ) = 1) :
    (∀ x, 0 ≤ linearQuotientAverage Γ R hR μ f x) ∧
      Integrable (linearQuotientAverage Γ R hR μ f) μ ∧
      (∫ x, linearQuotientAverage Γ R hR μ f x ∂μ) = 1 := by
  have h := haarShiftDensity_probability μ μ hRm.neg hfm hfi hf0 hfmass
  have he : haarShiftDensity μ (-⇑(linearQuotientEndomorphism Γ R hR)) f =
      linearQuotientAverage Γ R hR μ f := by
    funext x
    simp only [haarShiftDensity, densityMixture, Pi.neg_apply, sub_neg_eq_add, linearQuotientAverage]
  rwa [he] at h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Γ : AddSubgroup V)
  (R : V →ₗ[ℝ] V) (hR : ∀ x ∈ Γ, R x ∈ Γ)
  [MeasurableSpace (V ⧸ Γ)]

theorem linearQuotientAverage_cover {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (V ⧸ Γ)) (q : ℕ)
    (hcover : MeasurePreserving (quotientIntegerCover Γ q) μ μ)
    (f : (V ⧸ Γ) → W) (x : V ⧸ Γ)
    (hf : AEStronglyMeasurable
      (fun y => f (quotientIntegerCover Γ q x + linearQuotientEndomorphism Γ R hR y)) μ) :
    linearQuotientAverage Γ R hR μ f (quotientIntegerCover Γ q x) =
      linearQuotientAverage Γ R hR μ (fun z => f (quotientIntegerCover Γ q z)) x := by
  have hf' : AEStronglyMeasurable
      (fun y => f (quotientIntegerCover Γ q x + linearQuotientEndomorphism Γ R hR y))
      (μ.map (quotientIntegerCover Γ q)) := by rwa [hcover.map_eq]
  have he := integral_map hcover.measurable.aemeasurable hf'
  rw [hcover.map_eq] at he
  change (∫ y, f (quotientIntegerCover Γ q x + linearQuotientEndomorphism Γ R hR y) ∂μ) = _
  rw [he]
  apply integral_congr_ae
  exact ae_of_all μ (fun y => by
    change f (q • x + linearQuotientEndomorphism Γ R hR (q • y)) =
      f (q • (x + linearQuotientEndomorphism Γ R hR y))
    rw [map_nsmul, nsmul_add])

theorem linearQuotientAverage_cover_eq_of_map_eq [MeasurableAdd₂ (V ⧸ Γ)]
    {Y W : Type*} [AddCommGroup Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (V ⧸ Γ)) [μ.IsAddLeftInvariant] (q : ℕ) (E : (V ⧸ Γ) →+ Y)
    (hker : ∀ z, E z = 0 → linearQuotientEndomorphism Γ R hR z = quotientIntegerCover Γ q z)
    (f : (V ⧸ Γ) → W) (x y : V ⧸ Γ) (hxy : E x = E y) :
    linearQuotientAverage Γ R hR μ f (quotientIntegerCover Γ q x) =
      linearQuotientAverage Γ R hR μ f (quotientIntegerCover Γ q y) := by
  have hz : E (y - x) = 0 := by rw [map_sub, hxy, sub_self]
  have he := linearQuotientAverage_invariant Γ R hR μ f (quotientIntegerCover Γ q x) (y - x)
  rw [hker _ hz, map_sub, ← add_sub_assoc, add_sub_cancel_left] at he
  exact he.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeCoordinateLifts
noncomputable section
namespace OAI

section

namespace Erdos3

open Module MeasureTheory

variable {ι : Type*} [Fintype ι]

noncomputable def integerCoordinateLattice : Submodule ℤ (ι → ℝ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))

instance integerCoordinateLattice_discrete :
    DiscreteTopology (integerCoordinateLattice (ι := ι)) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))))

instance integerCoordinateLattice_full : IsZLattice ℝ (integerCoordinateLattice (ι := ι)) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))))

theorem mem_integerCoordinateLattice_iff (x : ι → ℝ) :
    x ∈ integerCoordinateLattice ↔ x ∈ realIntegerGrid := by
  change x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) ↔ _
  rw [(Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ x]
  constructor
  · intro hx
    have h : ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
      intro i
      simpa using hx i
    choose z hz using h
    exact ⟨z, funext hz⟩
  · rintro ⟨z, hz⟩ i
    exact ⟨z i, by simpa using congrFun hz i⟩

theorem integerCoordinateLattice_covolume :
    ZLattice.covolume (integerCoordinateLattice (ι := ι)) = 1 := by
  change ZLattice.covolume (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) = 1
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ ι) volume), measureReal_def]
  have hv : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ ι)) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp only [Real.volume_Ico, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]
  rw [hv]
  simp

theorem integer_lattice_covolume_eq_index
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L ≤ integerCoordinateLattice) :
    ZLattice.covolume L = L.toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex L integerCoordinateLattice hL
  simpa only [integerCoordinateLattice_covolume, div_one] using h

theorem integer_lattice_index_pos
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (hL : L ≤ integerCoordinateLattice) :
    0 < L.toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup := by
  have h := ZLattice.covolume_pos L volume
  rw [integer_lattice_covolume_eq_index L hL] at h
  exact_mod_cast h

theorem integer_lattice_index_nsmul_mem (L : Submodule ℤ (ι → ℝ))
    (x : ι → ℝ) (hx : x ∈ realIntegerGrid) :
    L.toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup • x ∈ L :=
  L.toAddSubgroup.nsmul_relIndex_mem ((mem_integerCoordinateLattice_iff x).mpr hx)

end Erdos3

end

section

namespace Erdos3

open Module

variable {ι : Type*}

def integerVectorRealMap : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by ext i; simp
  map_smul' a x := by ext i; simp

theorem integerVectorRealMap_injective :
    Function.Injective (integerVectorRealMap (ι := ι)) := by
  intro x y h
  ext i
  exact Int.cast_injective (congrFun h i)

variable [Fintype ι] {N : ℕ}

noncomputable def integerVectorRealEquiv :
    (ι → ℤ) ≃ₗ[ℤ] (integerCoordinateLattice (ι := ι)) :=
  LinearEquiv.ofBijective
    (integerVectorRealMap.codRestrict integerCoordinateLattice (fun x =>
      (mem_integerCoordinateLattice_iff _).mpr ⟨x, rfl⟩))
    ⟨fun _ _ h => integerVectorRealMap_injective (congrArg Subtype.val h), by
      intro y
      obtain ⟨x, hx⟩ := (mem_integerCoordinateLattice_iff _).mp y.property
      exact ⟨x, Subtype.ext hx⟩⟩

def cyclicIntegerKernel (η : (ι → ℤ) →+ ZMod N) : Submodule ℤ (ι → ℝ) :=
  (LinearMap.ker η.toIntLinearMap).map integerVectorRealMap

omit [Fintype ι] in
theorem mem_cyclicIntegerKernel (η : (ι → ℤ) →+ ZMod N) (y : ι → ℝ) :
    y ∈ cyclicIntegerKernel η ↔ ∃ x : ι → ℤ, η x = 0 ∧ integerVectorRealMap x = y :=
  Iff.rfl

omit [Fintype ι] in
theorem integerVectorRealMap_mem_cyclicIntegerKernel
    (η : (ι → ℤ) →+ ZMod N) (x : ι → ℤ) :
    integerVectorRealMap x ∈ cyclicIntegerKernel η ↔ η x = 0 := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact integerVectorRealMap_injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem cyclicIntegerKernel_le_integerCoordinateLattice
    (η : (ι → ℤ) →+ ZMod N) : cyclicIntegerKernel η ≤ integerCoordinateLattice := by
  rintro y ⟨x, _, rfl⟩
  exact (mem_integerCoordinateLattice_iff _).mpr ⟨x, rfl⟩

instance cyclicIntegerKernel_discrete (η : (ι → ℤ) →+ ZMod N) :
    DiscreteTopology (cyclicIntegerKernel η) := by
  apply isDiscrete_iff_discreteTopology.mp
  apply isDiscrete_realIntegerGrid.mono
  intro y hy
  exact (mem_integerCoordinateLattice_iff _).mp
    (cyclicIntegerKernel_le_integerCoordinateLattice η hy)

omit [Fintype ι] in
theorem nsmul_integerVectorRealMap_mem_cyclicIntegerKernel
    (η : (ι → ℤ) →+ ZMod N) (x : ι → ℤ) :
    N • integerVectorRealMap x ∈ cyclicIntegerKernel η := by
  rw [← map_nsmul, integerVectorRealMap_mem_cyclicIntegerKernel, map_nsmul]
  simp [nsmul_eq_mul]

instance cyclicIntegerKernel_full [NeZero N] (η : (ι → ℤ) →+ ZMod N) :
    IsZLattice ℝ (cyclicIntegerKernel η) := by
  classical
  constructor
  apply top_unique
  rw [← (Pi.basisFun ℝ ι).span_eq]
  apply Submodule.span_le.mpr
  rintro y ⟨i, rfl⟩
  have hmem := nsmul_integerVectorRealMap_mem_cyclicIntegerKernel η (Pi.single i 1)
  have hcast : integerVectorRealMap (Pi.single i (1 : ℤ)) = Pi.basisFun ℝ ι i := by
    ext j
    simp [integerVectorRealMap, Pi.basisFun_apply, Pi.single_apply]
  rw [hcast] at hmem
  have hmemR : (N : ℝ) • Pi.basisFun ℝ ι i ∈ cyclicIntegerKernel η := by
    rw [Nat.cast_smul_eq_nsmul]
    exact hmem
  have hspan : (N : ℝ) • Pi.basisFun ℝ ι i ∈
      Submodule.span ℝ (cyclicIntegerKernel η : Set (ι → ℝ)) := Submodule.subset_span hmemR
  have hscale := (Submodule.span ℝ (cyclicIntegerKernel η : Set (ι → ℝ))).smul_mem
    ((N : ℝ)⁻¹) hspan
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [smul_smul, inv_mul_cancel₀ hN, one_smul] at hscale
  exact hscale

theorem cyclicIntegerKernel_covolume_eq_card_range [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) :
    ZLattice.covolume (cyclicIntegerKernel η) = (Nat.card η.range : ℝ) := by
  classical
  rw [integer_lattice_covolume_eq_index _ (cyclicIntegerKernel_le_integerCoordinateLattice η)]
  have hindex : (cyclicIntegerKernel η).toAddSubgroup.relIndex
      integerCoordinateLattice.toAddSubgroup = Nat.card η.range := by
    let e := (integerVectorRealEquiv (ι := ι)).toAddEquiv.toAddMonoidHom
    let H := (cyclicIntegerKernel η).toAddSubgroup.addSubgroupOf
      (integerCoordinateLattice (ι := ι)).toAddSubgroup
    have he : H.comap e = η.ker := by
      ext x
      exact integerVectorRealMap_mem_cyclicIntegerKernel η x
    change H.index = Nat.card η.range
    rw [← H.index_comap_of_surjective (f := e) (integerVectorRealEquiv (ι := ι)).surjective,
      he, AddSubgroup.index_ker]
  exact_mod_cast hindex

theorem cyclicIntegerKernel_covolume_le [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) :
    ZLattice.covolume (cyclicIntegerKernel η) ≤ (N : ℝ) := by
  rw [cyclicIntegerKernel_covolume_eq_card_range]
  have h := Nat.card_le_card_of_injective (fun x : η.range => (x : ZMod N))
    Subtype.val_injective
  have hcard : Nat.card (ZMod N) = N := by simp
  rw [hcard] at h
  exact_mod_cast h

end Erdos3

end

section

namespace Erdos3

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι]
  (Λ : Submodule ℤ E) (π : E →ₗ[ℝ] (ι → ℝ))

def latticeImage : Submodule ℤ (ι → ℝ) := Λ.map (π.restrictScalars ℤ)

theorem latticeImage_le_integer (hπ : ∀ x ∈ Λ, π x ∈ realIntegerGrid) :
    latticeImage Λ π ≤ integerCoordinateLattice := by
  rintro y ⟨x, hx, rfl⟩
  exact (mem_integerCoordinateLattice_iff _).mpr (hπ x hx)

theorem latticeImage_discrete (hπ : ∀ x ∈ Λ, π x ∈ realIntegerGrid) :
    DiscreteTopology (latticeImage Λ π) := by
  apply isDiscrete_iff_discreteTopology.mp
  apply isDiscrete_realIntegerGrid.mono
  intro y hy
  exact (mem_integerCoordinateLattice_iff y).mp (latticeImage_le_integer Λ π hπ hy)

theorem latticeImage_full [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    [DiscreteTopology (latticeImage Λ π)] (hπ : Function.Surjective π) :
    IsZLattice ℝ (latticeImage Λ π) := by
  constructor
  change Submodule.span ℝ (π '' (Λ : Set E)) = ⊤
  rw [Submodule.span_image, IsZLattice.span_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hπ

theorem latticeImage_index_lift (x : ι → ℝ) (hx : x ∈ realIntegerGrid) :
    ∃ y ∈ Λ, π y = (latticeImage Λ π).toAddSubgroup.relIndex
      integerCoordinateLattice.toAddSubgroup • x := by
  exact integer_lattice_index_nsmul_mem (latticeImage Λ π) x hx

theorem latticeImage_index_pos [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hinteger : ∀ x ∈ Λ, π x ∈ realIntegerGrid) (hsurj : Function.Surjective π) :
    0 < (latticeImage Λ π).toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup := by
  let : DiscreteTopology (latticeImage Λ π) := latticeImage_discrete Λ π hinteger
  let : IsZLattice ℝ (latticeImage Λ π) := latticeImage_full Λ π hsurj
  exact integer_lattice_index_pos (latticeImage Λ π) (latticeImage_le_integer Λ π hinteger)

end Erdos3

end

section

namespace Erdos3

open Module BohrLattice.MinkowskiDiagonalNormalization
open scoped BigOperators Matrix

theorem lattice_basis_coordinates_bound
    {r : ℕ} (Λ : Submodule ℤ (Fin r → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Basis (Fin r) ℤ Λ) (ρ : Fin r → ℝ) (hρ : ∀ j, 0 < ρ j)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ i j, |(b i : Fin r → ℝ) j| ≤ H * ρ j)
    (hcov : (∏ j, ρ j) ≤ ZLattice.covolume Λ)
    (x : Fin r → ℝ) (hx : ∀ j, |x j| ≤ ρ j) (i : Fin r) :
    |(b.ofZLatticeBasis ℝ Λ).equivFun x i| ≤
      (r : ℝ) * r.factorial * H ^ (r - 1) := by
  classical
  let B := b.ofZLatticeBasis ℝ Λ
  let M : Matrix (Fin r) (Fin r) ℝ := fun i j => B j i / ρ i
  have hM : M = (Matrix.of (normalizedBasis B ρ hρ))ᵀ := by
    ext i j
    simp [M]
  have hB : |(Matrix.of B).det| = ZLattice.covolume Λ := by
    have he : (B : Fin r → Fin r → ℝ) = fun j => (b j : Fin r → ℝ) :=
      funext (fun j => Basis.ofZLatticeBasis_apply ℝ Λ b j)
    rw [he]
    exact (ZLattice.covolume_eq_det Λ b).symm
  have hprod : 0 < ∏ j, ρ j := Finset.prod_pos (fun j _ => hρ j)
  have hdet : 1 ≤ |M.det| := by
    rw [hM, Matrix.det_transpose, abs_det_normalizedBasis, hB, ← div_eq_mul_inv]
    exact (le_div_iff₀ hprod).mpr (by simpa using hcov)
  have hentry : ∀ j k, |M j k| ≤ H := by
    intro j k
    change |B k j / ρ j| ≤ H
    rw [abs_div, abs_of_pos (hρ j)]
    apply (div_le_iff₀ (hρ j)).mpr
    simpa only [B, Basis.ofZLatticeBasis_apply] using hb k j
  have hinv : ∀ j k, |M⁻¹ j k| ≤ (r.factorial : ℝ) * H ^ (r - 1) := by
    intro j k
    simpa only [Fintype.card_fin, div_one] using
      matrix_inverse_entry_abs_le M hentry (by norm_num : (0 : ℝ) < 1) hdet j k
  have hMx : M.mulVec (B.equivFun x) = fun j => x j / ρ j := by
    exact basis_coordinate_matrix_mulVec B (divideCoordinates ρ hρ).toLinearMap x
  have hback : M⁻¹.mulVec (fun j => x j / ρ j) = B.equivFun x := by
    rw [← hMx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr (abs_pos.mp (lt_of_lt_of_le zero_lt_one hdet))), Matrix.one_mulVec]
  have hsmall (j) : |x j / ρ j| ≤ 1 := by
    rw [abs_div, abs_of_pos (hρ j)]
    exact (div_le_one (hρ j)).mpr (hx j)
  change |B.equivFun x i| ≤ _
  rw [← hback]
  change |∑ j, M⁻¹ i j * (x j / ρ j)| ≤ _
  calc
    _ ≤ ∑ j, |M⁻¹ i j * (x j / ρ j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin r, (r.factorial : ℝ) * H ^ (r - 1) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have h := mul_le_mul (hinv i j) (hsmall j) (abs_nonneg _) (by positivity)
      simpa only [mul_one] using h
    _ = _ := by simp [mul_assoc]

end Erdos3

end

section

namespace Erdos3

theorem basisFun_mem_realIntegerGrid {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    Pi.basisFun ℝ ι i ∈ realIntegerGrid := by
  refine ⟨Pi.single i (1 : ℤ), ?_⟩
  funext j
  simp [Pi.basisFun_apply, Pi.single_apply]

theorem latticeImage_basis_lifts {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [DecidableEq ι]
    (Λ : Submodule ℤ E) (π : E →ₗ[ℝ] (ι → ℝ)) :
    let I := (latticeImage Λ π).toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup
    ∀ i, ∃ x ∈ Λ, π x = (I : ℝ) • Pi.basisFun ℝ ι i := by
  intro I i
  obtain ⟨x, hx, hπx⟩ := latticeImage_index_lift Λ π (Pi.basisFun ℝ ι i)
    (basisFun_mem_realIntegerGrid i)
  refine ⟨x, hx, ?_⟩
  simpa only [Nat.cast_smul_eq_nsmul] using hπx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScaledSectionGram
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem gram_det_injective_map_basis
    {ι V E : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : V →ₗ[ℝ] E) (hf : Function.Injective f) (b₀ b₁ : Basis ι ℝ V) :
    (Matrix.gram ℝ (fun i => f (b₁ i))).det =
      (b₀.det b₁) ^ 2 * (Matrix.gram ℝ (fun i => f (b₀ i))).det := by
  let e := LinearEquiv.ofInjective f hf
  have h := gram_det_basis_change (b₀.map e) (fun i => e (b₁ i))
  have hd : (b₀.map e).det (fun i => e (b₁ i)) = b₀.det b₁ := by
    rw [Basis.det_map]
    apply congrArg b₀.det
    funext i
    exact e.symm_apply_apply (b₁ i)
  have h₀ : Matrix.gram ℝ (b₀.map e) = Matrix.gram ℝ (fun i => f (b₀ i)) := by
    ext i j
    simp only [Matrix.gram_apply, Basis.map_apply]
    rfl
  have h₁ : Matrix.gram ℝ (fun i => e (b₁ i)) = Matrix.gram ℝ (fun i => f (b₁ i)) := by
    ext i j
    rfl
  rw [hd, h₀, h₁] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open Module

theorem coordinateScaleEquiv_basis_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ι → ℝ) (hT : ∀ i, T i ≠ 0) :
    (Pi.basisFun ℝ ι).det ((Pi.basisFun ℝ ι).map (coordinateScaleEquiv T hT)) = ∏ i, T i := by
  rw [Pi.basisFun_det_apply]
  have he : Matrix.of ((Pi.basisFun ℝ ι).map (coordinateScaleEquiv T hT)) = Matrix.diagonal T := by
    ext i j
    by_cases hij : i = j <;>
      simp [Basis.map_apply, coordinateScaleEquiv_apply, Pi.basisFun_apply, hij]
  rw [he, Matrix.det_diagonal]

theorem scaled_section_gram_sqrt {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : (ι → ℝ) →ₗ[ℝ] E) (hL : Function.Injective L)
    (T : ι → ℝ) (hT : ∀ i, 0 < T i) :
    Real.sqrt (Matrix.gram ℝ (fun i => L (coordinateScaleEquiv T (fun j => (hT j).ne')
      (Pi.basisFun ℝ ι i)))).det =
      (∏ i, T i) * Real.sqrt (Matrix.gram ℝ (fun i => L (Pi.basisFun ℝ ι i))).det := by
  have h := gram_det_injective_map_basis L hL (Pi.basisFun ℝ ι)
    ((Pi.basisFun ℝ ι).map (coordinateScaleEquiv T (fun j => (hT j).ne')))
  rw [coordinateScaleEquiv_basis_det] at h
  have he := congrArg Real.sqrt h
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Finset.prod_nonneg (fun i _ => (hT i).le))] at he
  simpa only [Basis.map_apply] using he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteImageProducts
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finiteImageMass_pi {D : Type*} [Fintype D] [DecidableEq D]
    {X Z : D → Type*} [∀ d, Fintype (X d)] [∀ d, DecidableEq (Z d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → Z d) (z : ∀ d, Z d) :
    finiteImageMass (FiniteProbabilityWeights.pi p) (fun x d => Y d (x d)) z =
      ∏ d, finiteImageMass (p d) (Y d) (z d) := by
  classical
  have h := FiniteProbabilityWeights.eventProbability_pi p (fun d x => Y d x = z d)
  have he : finiteImageMass (FiniteProbabilityWeights.pi p) (fun x d => Y d (x d)) z =
      (FiniteProbabilityWeights.pi p).eventProbability (fun x => ∀ d, Y d (x d) = z d) := by
    unfold finiteImageMass FiniteProbabilityWeights.eventProbability
    congr 1
    funext x
    by_cases hx : ∀ d, Y d (x d) = z d
    · simp [hx]
    · have hf : (fun d => Y d (x d)) ≠ z := fun e => hx (fun d => congrFun e d)
      simp only [hf, hx, ite_false]
  have hr : (∏ d, (p d).eventProbability (fun x => Y d x = z d)) =
      ∏ d, finiteImageMass (p d) (Y d) (z d) := by
    apply Finset.prod_congr rfl
    intro d _
    unfold FiniteProbabilityWeights.eventProbability finiteImageMass
    congr 1
    funext x
    by_cases hx : Y d x = z d <;> simp only [hx, ite_true, ite_false]
  exact he.trans (h.trans hr)

theorem scaledImageMass_pi {D : Type*} [Fintype D] [DecidableEq D]
    {X Z : D → Type*} [∀ d, Fintype (X d)] [∀ d, DecidableEq (Z d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → Z d) (z : ∀ d, Z d) (scale : D → ℝ) :
    (∏ d, scale d) * finiteImageMass (FiniteProbabilityWeights.pi p) (fun x d => Y d (x d)) z =
      ∏ d, scale d * finiteImageMass (p d) (Y d) (z d) := by
  rw [finiteImageMass_pi, Finset.prod_mul_distrib]

theorem scaledImageMass_pi_approximation {D : Type*} [Fintype D] [DecidableEq D]
    {X Z : D → Type*} [∀ d, Fintype (X d)] [∀ d, DecidableEq (Z d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → Z d) (z : ∀ d, Z d)
    (scale : D → ℝ) (approximation : D → ℂ) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (hcap : ∀ d, ‖((scale d * finiteImageMass (p d) (Y d) (z d) : ℝ) : ℂ)‖ ≤ C)
    (hacap : ∀ d, ‖approximation d‖ ≤ C)
    (herror : ∀ d, ‖((scale d * finiteImageMass (p d) (Y d) (z d) : ℝ) : ℂ) - approximation d‖ ≤ ε) :
    ‖(((∏ d, scale d) * finiteImageMass (FiniteProbabilityWeights.pi p) (fun x d => Y d (x d)) z : ℝ) : ℂ) -
      ∏ d, approximation d‖ ≤ Fintype.card D * ε * C ^ Fintype.card D := by
  rw [scaledImageMass_pi, Complex.ofReal_prod]
  simpa only [Finset.card_univ] using norm_finset_prod_sub_prod_le Finset.univ
    (fun d => ((scale d * finiteImageMass (p d) (Y d) (z d) : ℝ) : ℂ)) approximation hC hε
    (fun d _ => hcap d) (fun d _ => hacap d) (fun d _ => herror d)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CyclicTorusCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ} [NeZero N]
  (η : (ι → ℤ) →+ ZMod N) (b : Basis κ ℤ (cyclicIntegerKernel η))

noncomputable def cyclicKernelRealCoordinates : (ι → ℝ) ≃ₗ[ℝ] (κ → ℝ) :=
  (b.ofZLatticeBasis ℝ (cyclicIntegerKernel η)).equivFun

noncomputable def cyclicKernelCoordinateCharacter (i : κ) :
    (ι → ℤ) →+ AddCircle (1 : ℝ) where
  toFun x := (cyclicKernelRealCoordinates η b (integerVectorRealMap x) i : ℝ)
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Pi.add_apply, AddCircle.coe_add]

theorem cyclicKernelCoordinateCharacter_eq_zero (x : ι → ℤ) (hx : η x = 0) (i : κ) :
    cyclicKernelCoordinateCharacter η b i x = 0 := by
  let y : cyclicIntegerKernel η :=
    ⟨integerVectorRealMap x, (integerVectorRealMap_mem_cyclicIntegerKernel η x).mpr hx⟩
  change ((b.ofZLatticeBasis ℝ (cyclicIntegerKernel η)).repr (y : ι → ℝ) i :
    AddCircle (1 : ℝ)) = 0
  rw [Basis.ofZLatticeBasis_repr_apply]
  apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
  exact ⟨b.repr y i, by simp⟩

theorem cyclicKernelCoordinateCharacters_eq_zero_iff (x : ι → ℤ) :
    (∀ i, cyclicKernelCoordinateCharacter η b i x = 0) ↔ η x = 0 := by
  refine ⟨?_, fun hx i => cyclicKernelCoordinateCharacter_eq_zero η b x hx i⟩
  intro h
  apply (integerVectorRealMap_mem_cyclicIntegerKernel η x).mp
  rw [← b.ofZLatticeBasis_span ℝ (cyclicIntegerKernel η)]
  rw [Basis.mem_span_iff_repr_mem]
  intro i
  obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp (h i)
  exact ⟨z, by simpa [cyclicKernelRealCoordinates, Basis.equivFun_apply] using hz⟩

theorem cyclicKernelCoordinateCharacters_eq_iff (x y : ι → ℤ) :
    (∀ i, cyclicKernelCoordinateCharacter η b i x =
      cyclicKernelCoordinateCharacter η b i y) ↔ η x = η y := by
  rw [← sub_eq_zero, ← map_sub, ← cyclicKernelCoordinateCharacters_eq_zero_iff η b]
  simp only [map_sub, sub_eq_zero]

theorem exists_cyclic_kernel_real_frequencies :
    ∃ t : κ → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
      ∀ (x : ι → ℤ) (n : ℤ), η x = (n : ZMod N) → ∀ i,
        ((cyclicKernelRealCoordinates η b (integerVectorRealMap x) i : ℝ) :
          AddCircle (1 : ℝ)) = (((n : ℝ) * t i : ℝ) : AddCircle (1 : ℝ)) := by
  have h := fun i => exists_cyclic_real_character_lift η
    (cyclicKernelCoordinateCharacter η b i)
    (fun x hx => cyclicKernelCoordinateCharacter_eq_zero η b x hx i)
  choose t ht hperiod hformula using h
  exact ⟨t, ht, hperiod, fun x n hn i => hformula i x n hn⟩

theorem cyclicKernelCoordinateCharacters_injOn
    (S : Set (ι → ℤ)) (hη : Set.InjOn η S) :
    Set.InjOn (fun x i => cyclicKernelCoordinateCharacter η b i x) S := by
  intro x hx y hy hxy
  apply hη hx hy
  exact (cyclicKernelCoordinateCharacters_eq_iff η b x y).mp (congrFun hxy)

theorem exists_affine_cyclic_kernel_real_frequencies
    (h₀ : ZMod N) :
    ∃ t : κ → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
      (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
      ∀ (h : ZMod N) (x : ι → ℤ), h = h₀ + η x → ∀ i,
        ((cyclicKernelRealCoordinates η b (integerVectorRealMap x) i : ℝ) :
          AddCircle (1 : ℝ)) =
            ((((h.val : ℝ) - h₀.val) * t i : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨t, ht, hperiod, hformula⟩ := exists_cyclic_kernel_real_frequencies η b
  refine ⟨t, ht, hperiod, ?_⟩
  intro h x hx i
  have he : η x = (((h.val : ℤ) - h₀.val : ℤ) : ZMod N) := by
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hx, add_sub_cancel_left]
  simpa only [Int.cast_sub, Int.cast_natCast] using hformula x _ he i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ProperCyclicKernelBasis
noncomputable section
namespace OAI

section

namespace Erdos3.IntegerBasisReduction.Mahler

open scoped BigOperators
open Module

def IsSeminormOrdered {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n) : Prop :=
  ∀ {i j : Fin n}, i ≤ j →
    p (integralEmbed (x i)) ≤ p (integralEmbed (x j))

noncomputable def basisReductionStandardPoint {n : ℕ} (i : Fin n) :
    IntegralPoint n :=
  (Pi.basisFun ℤ (Fin n)) i

@[simp]
theorem integralEmbed_basisReductionStandardPoint {n : ℕ} (i : Fin n) :
    integralEmbed (basisReductionStandardPoint i) =
      (Pi.basisFun ℝ (Fin n)) i := by
  ext j
  by_cases hij : i = j
  · subst j
    simp [basisReductionStandardPoint, integralEmbed]
  · simp [basisReductionStandardPoint, integralEmbed, hij]

theorem linearIndependent_basisReductionStandardPoint {n : ℕ} :
    LinearIndependent ℝ
      (fun i : Fin n ↦ integralEmbed (basisReductionStandardPoint i)) := by
  simpa only [integralEmbed_basisReductionStandardPoint] using
    (Pi.basisFun ℝ (Fin n)).linearIndependent

theorem AdmitsIndependent.antitone_rank_basisReduction {n k l : ℕ}
    {p : Seminorm ℝ (Fin n → ℝ)} {r : ℝ} (hkl : k ≤ l)
    (h : AdmitsIndependent p l r) : AdmitsIndependent p k r := by
  obtain ⟨v, hv, hp⟩ := h
  let e : Fin k → Fin l := Fin.castLE hkl
  exact ⟨fun i ↦ v (e i), hv.comp e (Fin.castLE_injective hkl), fun i ↦ hp (e i)⟩

theorem successiveMinimum_set_nonempty_basisReduction {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ)) (i : Fin n) :
    {r : ℝ | AdmitsIndependent p (i.val + 1) r}.Nonempty := by
  let R : ℝ :=
    ∑ j : Fin n, p (integralEmbed (basisReductionStandardPoint j))
  have hfull : AdmitsIndependent p n R := by
    refine ⟨basisReductionStandardPoint,
      linearIndependent_basisReductionStandardPoint, ?_⟩
    intro j
    exact Finset.single_le_sum
      (fun k _ ↦ apply_nonneg p
        (integralEmbed (basisReductionStandardPoint k)))
      (Finset.mem_univ j)
  exact ⟨R, AdmitsIndependent.antitone_rank_basisReduction (by omega) hfull⟩

theorem successiveMinimum_mono_basisReduction {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ)) {i j : Fin n} (hij : i ≤ j) :
    successiveMinimum p i ≤ successiveMinimum p j := by
  rw [successiveMinimum, successiveMinimum]
  refine le_csInf (successiveMinimum_set_nonempty_basisReduction p j) ?_
  intro r hr
  exact csInf_le
    ⟨0, fun R hR ↦ hR.nonneg (Nat.succ_pos i.val)⟩
    (AdmitsIndependent.antitone_rank_basisReduction
      (Nat.succ_le_succ hij) hr)

def IsCenteredReduction {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (a : Fin n → Fin n → ℝ) : Prop :=
  ∀ i,
    integralEmbed (b i) = ∑ j, a i j • integralEmbed (x j) ∧
    (∀ j, i < j → a i j = 0) ∧
    ((|a i i| = 1 ∧ ∀ j, j < i → a i j = 0) ∨
      ∀ j, j ≤ i → |a i j| ≤ (1 : ℝ) / 2)

def IsRawFlagReduction {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
  (u : Fin n → Fin n → ℝ) : Prop :=
  (∀ i, integralEmbed (b i) = ∑ j, u i j • integralEmbed (x j)) ∧
  (∀ i j, i < j → u i j = 0) ∧
  (∀ i j, i < j → b.repr (x i) j = 0) ∧
  ∀ i, b.repr (x i) i ≠ 0 ∧
    ((b.repr (x i) i : ℝ) * u i i = 1)

theorem exists_rawFlagReduction_of_linearIndependent {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (hli : LinearIndependent ℝ (fun i ↦ integralEmbed (x i))) :
    ∃ (b : Basis (Fin n) ℤ (IntegralPoint n))
      (u : Fin n → Fin n → ℝ), IsRawFlagReduction x b u := by
  classical
  have hrealEmbed (z : IntegralPoint n) :
      SaturatedFlag.realEmbed n z = integralEmbed z := by
    ext j
    rfl
  have hli' : LinearIndependent ℝ
      (fun i ↦ SaturatedFlag.realEmbed n (x i)) := by
    simpa only [hrealEmbed] using hli
  obtain ⟨b, hprefix, hxrepr, hxdiag⟩ :=
    SaturatedFlag.exists_prefix_adapted_basis_realPrefixLattice x hli'
  let xb : Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank'
      (fun i ↦ integralEmbed (x i)) hli (by simp)
  let u : Fin n → Fin n → ℝ :=
    fun i j ↦ xb.repr (integralEmbed (b i)) j
  have hxb (i : Fin n) : xb i = integralEmbed (x i) := by
    simp [xb]
  have hexpand (i : Fin n) :
      integralEmbed (b i) = ∑ j, u i j • integralEmbed (x j) := by
    simpa only [hxb] using (xb.sum_repr (integralEmbed (b i))).symm
  have htri : ∀ i j, i < j → u i j = 0 := by
    intro i j hij
    have hbi : b i ∈ SaturatedFlag.realPrefixLattice x i := by
      rw [hprefix i]
      apply Submodule.subset_span
      exact ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hbispan : integralEmbed (b i) ∈
        Submodule.span ℝ (xb '' Set.Iic i) := by
      have hm := SaturatedFlag.mem_realPrefixLattice.mp hbi
      have himage : SaturatedFlag.realEmbed n '' (x '' Set.Iic i) =
          xb '' Set.Iic i := by
        ext y
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          exact ⟨k, hk, (hxb k).trans (hrealEmbed (x k)).symm⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨x k, ⟨k, hk, rfl⟩,
            (hrealEmbed (x k)).trans (hxb k).symm⟩
      rw [himage] at hm
      rw [hrealEmbed] at hm
      exact hm
    have hsupp := xb.repr_support_subset_of_mem_span (Set.Iic i) hbispan
    by_contra hne
    have hjmem : j ∈ Set.Iic i :=
      hsupp (Finsupp.mem_support_iff.mpr hne)
    exact (not_le_of_gt hij) (Set.mem_Iic.mp hjmem)
  refine ⟨b, u, hexpand, htri, hxrepr, ?_⟩
  intro i
  have hxreal :
      ∑ j, (b.repr (x i) j : ℝ) • integralEmbed (b j) =
        integralEmbed (x i) := by
    calc
      (∑ j, (b.repr (x i) j : ℝ) • integralEmbed (b j)) =
          integralEmbed (∑ j, b.repr (x i) j • b j) := by
        ext k
        simp [integralEmbed]
      _ = integralEmbed (x i) := congrArg integralEmbed (b.sum_repr (x i))
  have hcoord := congrArg (fun y : Fin n → ℝ ↦ xb.repr y i) hxreal
  have hrhs : xb.repr (integralEmbed (x i)) i = 1 := by
    rw [← hxb]
    simp
  rw [hrhs] at hcoord
  have hcoord' :
      ∑ j, (b.repr (x i) j : ℝ) * u j i = 1 := by
    simpa [u, hxb] using hcoord
  have hsingle :
      (∑ j, (b.repr (x i) j : ℝ) * u j i) =
        (b.repr (x i) i : ℝ) * u i i := by
    apply Finset.sum_eq_single i
    · intro j _hj hji
      rcases lt_or_gt_of_ne hji with hji | hij
      · rw [htri j i hji]
        simp
      · rw [hxrepr i j hij]
        simp
    · simp
  have hrecip : (b.repr (x i) i : ℝ) * u i i = 1 := by
    rw [← hsingle]
    exact hcoord'
  exact ⟨hxdiag i, hrecip⟩

theorem rawFlagReduction_diag_abs_le_one {n : ℕ}
    {x : Fin n → IntegralPoint n}
    {b : Basis (Fin n) ℤ (IntegralPoint n)}
    {u : Fin n → Fin n → ℝ}
    (hraw : IsRawFlagReduction x b u) (i : Fin n) :
    |u i i| ≤ 1 := by
  have hcne := (hraw.2.2.2 i).1
  have hrecip := (hraw.2.2.2 i).2
  have hcabsZ : (1 : ℤ) ≤ |b.repr (x i) i| := by
    have hpos : (0 : ℤ) < |b.repr (x i) i| := abs_pos.mpr hcne
    omega
  have hcabs : (1 : ℝ) ≤ |(b.repr (x i) i : ℝ)| := by
    exact_mod_cast hcabsZ
  have habsprod : |(b.repr (x i) i : ℝ)| * |u i i| = 1 := by
    rw [← abs_mul, hrecip, abs_one]
  nlinarith [abs_nonneg (u i i)]

theorem rawFlagReduction_diag_abs_le_half_of_not_unit {n : ℕ}
    {x : Fin n → IntegralPoint n}
    {b : Basis (Fin n) ℤ (IntegralPoint n)}
    {u : Fin n → Fin n → ℝ}
    (hraw : IsRawFlagReduction x b u) (i : Fin n)
    (hnot : |b.repr (x i) i| ≠ 1) :
    |u i i| ≤ (1 : ℝ) / 2 := by
  have hcne := (hraw.2.2.2 i).1
  have hrecip := (hraw.2.2.2 i).2
  have hcabsZ : (2 : ℤ) ≤ |b.repr (x i) i| := by
    have hpos : (0 : ℤ) < |b.repr (x i) i| := abs_pos.mpr hcne
    omega
  have hcabs : (2 : ℝ) ≤ |(b.repr (x i) i : ℝ)| := by
    exact_mod_cast hcabsZ
  have habsprod : |(b.repr (x i) i : ℝ)| * |u i i| = 1 := by
    rw [← abs_mul, hrecip, abs_one]
  nlinarith [abs_nonneg (u i i)]

def prefixIndex {n : ℕ} (i : Fin n) (j : Fin i.val) : Fin n :=
  ⟨j.val, lt_trans j.isLt i.isLt⟩

@[simp] theorem prefixIndex_val {n : ℕ} (i : Fin n) (j : Fin i.val) :
    (prefixIndex i j).val = j.val := rfl

theorem prefixIndex_injective {n : ℕ} (i : Fin n) :
    Function.Injective (prefixIndex i) := by
  intro j k h
  apply Fin.ext
  simpa only [prefixIndex_val] using congrArg Fin.val h

theorem prefixIndex_lt {n : ℕ} (i : Fin n) (j : Fin i.val) :
    prefixIndex i j < i := j.isLt

noncomputable def centeredStep {n : ℕ} (r u : Fin n → ℝ) (j : Fin n) :
    Fin n → ℝ :=
  fun h ↦ r h - (round (r j / u j) : ℝ) * u h

theorem abs_centeredStep_apply_self_le {n : ℕ}
    (r u : Fin n → ℝ) (j : Fin n)
    (hdiag_ne : u j ≠ 0) (hdiag_le : |u j| ≤ 1) :
    |centeredStep r u j j| ≤ (1 : ℝ) / 2 := by
  have heq : centeredStep r u j j =
      u j * (r j / u j - (round (r j / u j) : ℝ)) := by
    rw [centeredStep]
    field_simp
  rw [heq, abs_mul]
  calc
    |u j| * |r j / u j - (round (r j / u j) : ℝ)| ≤
        1 * ((1 : ℝ) / 2) :=
      mul_le_mul hdiag_le (abs_sub_round (r j / u j))
        (abs_nonneg _) (by positivity)
    _ = (1 : ℝ) / 2 := one_mul _

theorem centeredStep_apply_of_eq_zero {n : ℕ}
    (r u : Fin n → ℝ) (j h : Fin n) (hzero : u h = 0) :
    centeredStep r u j h = r h := by
  simp [centeredStep, hzero]

theorem exists_integerCombination_abs_le_half : ∀ {n : ℕ}
    (u : Fin n → Fin n → ℝ),
    (∀ j h, j < h → u j h = 0) →
    (∀ j, u j j ≠ 0) →
    (∀ j, |u j j| ≤ (1 : ℝ)) →
    ∀ r : Fin n → ℝ,
      ∃ t : Fin n → ℤ,
        ∀ h, |r h + ∑ j, (t j : ℝ) * u j h| ≤ (1 : ℝ) / 2 := by
  intro n
  induction n with
  | zero =>
      intro u _htri _hne _hle r
      refine ⟨fun i ↦ Fin.elim0 i, ?_⟩
      intro h
      exact Fin.elim0 h
  | succ n ih =>
      intro u htri hne hle r
      let last : Fin (n + 1) := Fin.last n
      let q : ℤ := -round (r last / u last last)
      let rHead : Fin n → ℝ := fun h ↦
        r h.castSucc + (q : ℝ) * u last h.castSucc
      let uHead : Fin n → Fin n → ℝ := fun j h ↦
        u j.castSucc h.castSucc
      have htriHead : ∀ j h, j < h → uHead j h = 0 := by
        intro j h hjh
        exact htri j.castSucc h.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hjh)
      have hneHead : ∀ j, uHead j j ≠ 0 := fun j ↦ hne j.castSucc
      have hleHead : ∀ j, |uHead j j| ≤ (1 : ℝ) := fun j ↦ hle j.castSucc
      obtain ⟨tHead, htHead⟩ := ih uHead htriHead hneHead hleHead rHead
      let t : Fin (n + 1) → ℤ := Fin.lastCases q tHead
      refine ⟨t, ?_⟩
      intro h
      refine Fin.lastCases ?_ (fun h ↦ ?_) h
      · have hzero :
            ∑ j : Fin n, (t j.castSucc : ℝ) * u j.castSucc last = 0 := by
          apply Finset.sum_eq_zero
          intro j _hj
          rw [htri j.castSucc last (Fin.castSucc_lt_last j)]
          simp
        rw [Fin.sum_univ_castSucc, hzero, zero_add]
        have hstep := abs_centeredStep_apply_self_le
          r (u last) last (hne last) (hle last)
        simpa [t, q, last, centeredStep, sub_eq_add_neg] using hstep
      · have hh := htHead h
        simpa [Fin.sum_univ_castSucc, t, rHead, uHead, q,
          add_assoc, add_comm, add_left_comm] using hh

theorem exists_prefix_integerCombination_abs_le_half {n : ℕ}
    (u : Fin n → Fin n → ℝ)
    (htri : ∀ j h, j < h → u j h = 0)
    (hne : ∀ j, u j j ≠ 0)
    (hle : ∀ j, |u j j| ≤ (1 : ℝ))
    (r : Fin n → ℝ) (i : Fin n) :
    ∃ t : Fin i.val → ℤ, ∀ h : Fin i.val,
      |r (prefixIndex i h) +
        ∑ j, (t j : ℝ) * u (prefixIndex i j) (prefixIndex i h)| ≤
          (1 : ℝ) / 2 := by
  let up : Fin i.val → Fin i.val → ℝ :=
    fun j h ↦ u (prefixIndex i j) (prefixIndex i h)
  have htrip : ∀ j h, j < h → up j h = 0 := by
    intro j h hjh
    exact htri (prefixIndex i j) (prefixIndex i h) hjh
  have hnep : ∀ j, up j j ≠ 0 := fun j ↦ hne (prefixIndex i j)
  have hlep : ∀ j, |up j j| ≤ (1 : ℝ) := fun j ↦ hle (prefixIndex i j)
  simpa [up] using exists_integerCombination_abs_le_half up htrip hnep hlep
    (fun h ↦ r (prefixIndex i h))

def shearMatrix {n : ℕ} (t : Fin n → Fin n → ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun j i ↦ if j = i then 1 else if j < i then t i j else 0

theorem shearMatrix_isUpperTriangular {n : ℕ}
    (t : Fin n → Fin n → ℤ) :
    (shearMatrix t).IsUpperTriangular := by
  intro i j hji
  change j < i at hji
  change shearMatrix t i j = 0
  simp [shearMatrix, hji.ne', hji.asymm]

@[simp]
theorem shearMatrix_apply_self {n : ℕ}
    (t : Fin n → Fin n → ℤ) (i : Fin n) :
    shearMatrix t i i = 1 := by
  simp [shearMatrix]

@[simp]
theorem shearMatrix_det {n : ℕ}
    (t : Fin n → Fin n → ℤ) :
    (shearMatrix t).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (shearMatrix_isUpperTriangular t)]
  simp

theorem shearMatrix_isUnit_det {n : ℕ}
    (t : Fin n → Fin n → ℤ) :
    IsUnit (shearMatrix t).det := by
  rw [shearMatrix_det]
  exact isUnit_one

noncomputable def shearBasis {n : ℕ} {M : Type*}
    [AddCommGroup M]
    (b : Basis (Fin n) ℤ M) (t : Fin n → Fin n → ℤ) :
    Basis (Fin n) ℤ M :=
  b.map ((shearMatrix t).toLinearEquiv b (shearMatrix_isUnit_det t))

theorem shearBasis_apply {n : ℕ} {M : Type*}
    [AddCommGroup M]
    (b : Basis (Fin n) ℤ M) (t : Fin n → Fin n → ℤ) (i : Fin n) :
    shearBasis b t i = ∑ j, shearMatrix t j i • b j := by
  simp [shearBasis, Matrix.toLinearEquiv_apply, Matrix.toLin_self]

theorem shearBasis_apply_eq_add_Iio {n : ℕ} {M : Type*}
    [AddCommGroup M]
    (b : Basis (Fin n) ℤ M) (t : Fin n → Fin n → ℤ) (i : Fin n) :
    shearBasis b t i = b i + ∑ j ∈ Finset.Iio i, t i j • b j := by
  classical
  rw [shearBasis_apply]
  let f : Fin n → M := fun j ↦ shearMatrix t j i • b j
  have hsum : (∑ j, f j) = ∑ j ∈ insert i (Finset.Iio i), f j := by
    symm
    apply Finset.sum_subset (by intro j hj; simp)
    intro j _hj hjnot
    have hne : j ≠ i := by
      intro h
      subst j
      exact hjnot (by simp)
    have hnotlt : ¬j < i := by
      intro h
      exact hjnot (Finset.mem_insert.mpr <|
        Or.inr (Finset.mem_Iio.mpr h))
    simp [f, shearMatrix, hne, hnotlt]
  calc
    (∑ j, shearMatrix t j i • b j) = ∑ j ∈ insert i (Finset.Iio i), f j := hsum
    _ = shearMatrix t i i • b i +
          ∑ j ∈ Finset.Iio i, shearMatrix t j i • b j := by
      rw [Finset.sum_insert (by simp)]
    _ = b i + ∑ j ∈ Finset.Iio i, t i j • b j := by
      apply congrArg₂ (·+·)
      · simp
      · apply Finset.sum_congr rfl
        intro j hj
        have hji : j < i := Finset.mem_Iio.mp hj
        simp [shearMatrix, hji, hji.ne]

noncomputable def basisOfUpperTriangularUnits {n : ℕ} {M : Type*}
    [AddCommGroup M] (b : Basis (Fin n) ℤ M)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hupper : A.IsUpperTriangular) (hdiag : ∀ i, IsUnit (A i i)) :
    Basis (Fin n) ℤ M := by
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isUpperTriangular hupper]
    exact IsUnit.prod_univ_iff.mpr hdiag
  exact b.map (A.toLinearEquiv b hdet)

theorem basisOfUpperTriangularUnits_apply {n : ℕ} {M : Type*}
    [AddCommGroup M] (b : Basis (Fin n) ℤ M)
    (A : Matrix (Fin n) (Fin n) ℤ)
    (hupper : A.IsUpperTriangular) (hdiag : ∀ i, IsUnit (A i i))
    (i : Fin n) :
    basisOfUpperTriangularUnits b A hupper hdiag i = ∑ j, A j i • b j := by
  simp [basisOfUpperTriangularUnits, Matrix.toLinearEquiv_apply,
    Matrix.toLin_self]

def extendPrefix {n : ℕ} (i : Fin n) (t : Fin i.val → ℤ) : Fin n → ℤ :=
  fun j ↦ if h : j < i then t ⟨j.val, h⟩ else 0

@[simp]
theorem extendPrefix_prefixIndex {n : ℕ} (i : Fin n)
    (t : Fin i.val → ℤ) (j : Fin i.val) :
    extendPrefix i t (prefixIndex i j) = t j := by
  simp [extendPrefix, prefixIndex_lt]

theorem extendPrefix_eq_zero_of_not_lt {n : ℕ} (i j : Fin n)
    (t : Fin i.val → ℤ) (h : ¬j < i) :
    extendPrefix i t j = 0 := by
  simp [extendPrefix, h]

def prefixIndexEquivIio {n : ℕ} (i : Fin n) :
    Fin i.val ≃ {j : Fin n // j ∈ Finset.Iio i} where
  toFun j := ⟨prefixIndex i j, Finset.mem_Iio.mpr (prefixIndex_lt i j)⟩
  invFun j :=
    { val := j.1.val
      isLt := by
        have hji : j.1 < i := Finset.mem_Iio.mp j.2
        exact hji }
  left_inv j := by ext; rfl
  right_inv j := by ext; rfl

theorem sum_extendPrefix_mul {n : ℕ} (i : Fin n) (t : Fin i.val → ℤ)
    (f : Fin n → ℝ) :
    (∑ j, (extendPrefix i t j : ℝ) * f j) =
      ∑ j : Fin i.val, (t j : ℝ) * f (prefixIndex i j) := by
  classical
  calc
    (∑ j, (extendPrefix i t j : ℝ) * f j) =
        ∑ j ∈ Finset.Iio i, (extendPrefix i t j : ℝ) * f j := by
      symm
      apply Finset.sum_subset (by intro j hj; simp)
      intro j _hj hjnot
      have hnlt : ¬j < i := by simpa using hjnot
      simp [extendPrefix, hnlt]
    _ = ∑ j : {j : Fin n // j ∈ Finset.Iio i},
          (extendPrefix i t j : ℝ) * f j := by
      rw [← Finset.sum_attach]
      simp
    _ = ∑ j : Fin i.val, (t j : ℝ) * f (prefixIndex i j) := by
      symm
      refine Fintype.sum_equiv (prefixIndexEquivIio i) _ _ ?_
      intro j
      simp [prefixIndexEquivIio]

noncomputable def centeredReductionMatrix {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (t : (i : Fin n) → Fin i.val → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun j i ↦
    if |b.repr (x i) i| = 1 then
      b.repr (x i) i * b.repr (x i) j
    else if j = i then 1 else extendPrefix i (t i) j

theorem centeredReductionMatrix_isUpperTriangular {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (t : (i : Fin n) → Fin i.val → ℤ)
    (hupper : ∀ i j, i < j → b.repr (x i) j = 0) :
    (centeredReductionMatrix x b t).IsUpperTriangular := by
  intro i j hji
  change j < i at hji
  change centeredReductionMatrix x b t i j = 0
  by_cases hunit : |b.repr (x j) j| = 1
  · simp [centeredReductionMatrix, hunit, hupper j i hji]
  · have hne : i ≠ j := hji.ne'
    have hnlt : ¬i < j := hji.asymm
    simp [centeredReductionMatrix, hunit, hne, extendPrefix, hnlt]

@[simp]
theorem centeredReductionMatrix_apply_self {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (t : (i : Fin n) → Fin i.val → ℤ) (i : Fin n) :
    centeredReductionMatrix x b t i i = 1 := by
  by_cases hunit : |b.repr (x i) i| = 1
  · have hsquare : b.repr (x i) i * b.repr (x i) i = 1 := by
      by_cases hnonneg : 0 ≤ b.repr (x i) i
      · rw [abs_of_nonneg hnonneg] at hunit
        simp [hunit]
      · have hnonpos : b.repr (x i) i ≤ 0 := le_of_not_ge hnonneg
        rw [abs_of_nonpos hnonpos] at hunit
        have hminus : b.repr (x i) i = -1 := by omega
        simp [hminus]
    simp [centeredReductionMatrix, hunit, hsquare]
  · simp [centeredReductionMatrix, hunit]

theorem centeredReductionMatrix_isUnit_diagonal {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (t : (i : Fin n) → Fin i.val → ℤ) :
    ∀ i, IsUnit (centeredReductionMatrix x b t i i) := by
  intro i
  rw [centeredReductionMatrix_apply_self]
  exact isUnit_one

theorem exists_centeredReduction_of_rawFlagReduction {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (hli : LinearIndependent ℝ (fun i ↦ integralEmbed (x i)))
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (u : Fin n → Fin n → ℝ)
    (hraw : IsRawFlagReduction x b u) :
    ∃ (e : Basis (Fin n) ℤ (IntegralPoint n))
      (a : Fin n → Fin n → ℝ), IsCenteredReduction x e a := by
  classical
  have hudiag_ne : ∀ i, u i i ≠ 0 := by
    intro i hui
    have hrecip := (hraw.2.2.2 i).2
    rw [hui] at hrecip
    norm_num at hrecip
  have hudiag_le : ∀ i, |u i i| ≤ (1 : ℝ) :=
    fun i ↦ rawFlagReduction_diag_abs_le_one hraw i
  have hround : ∀ i, ∃ t : Fin i.val → ℤ, ∀ h : Fin i.val,
      |u i (prefixIndex i h) +
        ∑ j, (t j : ℝ) * u (prefixIndex i j) (prefixIndex i h)| ≤
          (1 : ℝ) / 2 := by
    intro i
    exact exists_prefix_integerCombination_abs_le_half u hraw.2.1
      hudiag_ne hudiag_le (u i) i
  choose t ht using hround
  let A : Matrix (Fin n) (Fin n) ℤ := centeredReductionMatrix x b t
  have hAupper : A.IsUpperTriangular :=
    centeredReductionMatrix_isUpperTriangular x b t hraw.2.2.1
  have hAdiag : ∀ i, IsUnit (A i i) :=
    centeredReductionMatrix_isUnit_diagonal x b t
  let e : Basis (Fin n) ℤ (IntegralPoint n) :=
    basisOfUpperTriangularUnits b A hAupper hAdiag
  let xb : Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank'
      (fun i ↦ integralEmbed (x i)) hli (by simp)
  have hxb (i : Fin n) : xb i = integralEmbed (x i) := by
    simp [xb]
  let a : Fin n → Fin n → ℝ :=
    fun i h ↦ xb.repr (integralEmbed (e i)) h
  have hurepr (j h : Fin n) :
      xb.repr (integralEmbed (b j)) h = u j h := by
    rw [hraw.1 j]
    simp_rw [← hxb]
    simp [Finsupp.single_apply]
  have he_apply (i : Fin n) : e i = ∑ j, A j i • b j :=
    basisOfUpperTriangularUnits_apply b A hAupper hAdiag i
  have hembed (i : Fin n) :
      integralEmbed (e i) = ∑ j, (A j i : ℝ) • integralEmbed (b j) := by
    rw [he_apply]
    ext k
    simp [integralEmbed]
  have haformula (i h : Fin n) :
      a i h = ∑ j, (A j i : ℝ) * u j h := by
    change xb.repr (integralEmbed (e i)) h = _
    rw [hembed]
    simp [hurepr]
  have hexpand (i : Fin n) :
      integralEmbed (e i) = ∑ j, a i j • integralEmbed (x j) := by
    simpa only [hxb] using (xb.sum_repr (integralEmbed (e i))).symm
  refine ⟨e, a, ?_⟩
  intro i
  refine ⟨hexpand i, ?_⟩
  by_cases hunit : |b.repr (x i) i| = 1
  · have heprim : e i = b.repr (x i) i • x i := by
      rw [he_apply]
      simp only [A, centeredReductionMatrix, hunit, ite_true]
      simp_rw [mul_smul]
      rw [← Finset.smul_sum, b.sum_repr]
    have hembedprim : integralEmbed (e i) =
        (b.repr (x i) i : ℝ) • xb i := by
      rw [heprim]
      ext k
      simp [integralEmbed, hxb]
    have haprim (h : Fin n) : a i h =
        (b.repr (x i) i : ℝ) * (if i = h then 1 else 0) := by
      change xb.repr (integralEmbed (e i)) h = _
      rw [hembedprim]
      simp [Finsupp.single_apply]
    have habove : ∀ j, i < j → a i j = 0 := by
      intro j hij
      rw [haprim]
      simp [hij.ne]
    refine ⟨habove, Or.inl ⟨?_, ?_⟩⟩
    · rw [haprim]
      have hcabs : |(b.repr (x i) i : ℝ)| = 1 := by
        exact_mod_cast hunit
      simpa using hcabs
    · intro j hji
      rw [haprim]
      simp [hji.ne']
  · have hainon (h : Fin n) : a i h =
        u i h + ∑ j : Fin i.val,
          (t i j : ℝ) * u (prefixIndex i j) h := by
      rw [haformula]
      calc
        (∑ j, (A j i : ℝ) * u j h) =
            ∑ j, ((if j = i then 1 else 0) +
              (extendPrefix i (t i) j : ℤ) : ℤ) * u j h := by
          apply Finset.sum_congr rfl
          intro j _hj
          by_cases hji : j = i
          · subst j
            simp [A, extendPrefix]
          · simp [A, centeredReductionMatrix, hunit, hji]
        _ = u i h + ∑ j, (extendPrefix i (t i) j : ℝ) * u j h := by
          simp_rw [Int.cast_add, add_mul]
          rw [Finset.sum_add_distrib]
          simp
        _ = u i h + ∑ j : Fin i.val,
              (t i j : ℝ) * u (prefixIndex i j) h := by
          rw [sum_extendPrefix_mul]
    have habove : ∀ h, i < h → a i h = 0 := by
      intro h hih
      rw [hainon, hraw.2.1 i h hih]
      have hsum : (∑ j : Fin i.val,
          (t i j : ℝ) * u (prefixIndex i j) h) = 0 := by
        apply Finset.sum_eq_zero
        intro j _hj
        rw [hraw.2.1 (prefixIndex i j) h
          (lt_trans (prefixIndex_lt i j) hih)]
        simp
      rw [hsum, add_zero]
    refine ⟨habove, Or.inr ?_⟩
    intro h hhi
    rcases lt_or_eq_of_le hhi with hlt | heq
    · let h' : Fin i.val := ⟨h.val, hlt⟩
      have hp : prefixIndex i h' = h := by
        apply Fin.ext
        rfl
      rw [hainon]
      simpa only [hp] using ht i h'
    · subst h
      rw [hainon]
      have hsum : (∑ j : Fin i.val,
          (t i j : ℝ) * u (prefixIndex i j) i) = 0 := by
        apply Finset.sum_eq_zero
        intro j _hj
        rw [hraw.2.1 (prefixIndex i j) i (prefixIndex_lt i j)]
        simp
      rw [hsum, add_zero]
      exact rawFlagReduction_diag_abs_le_half_of_not_unit hraw i hunit

theorem exists_centeredReduction_of_linearIndependent {n : ℕ}
    (x : Fin n → IntegralPoint n)
    (hli : LinearIndependent ℝ (fun i ↦ integralEmbed (x i))) :
    ∃ (b : Basis (Fin n) ℤ (IntegralPoint n))
      (a : Fin n → Fin n → ℝ), IsCenteredReduction x b a := by
  obtain ⟨b, u, hraw⟩ := exists_rawFlagReduction_of_linearIndependent x hli
  exact exists_centeredReduction_of_rawFlagReduction x hli b u hraw

theorem centeredReduction_sum_eq_single {n : ℕ}
    {x : Fin n → IntegralPoint n}
    {a : Fin n → Fin n → ℝ} {i : Fin n}
    (habove : ∀ j, i < j → a i j = 0)
    (hbelow : ∀ j, j < i → a i j = 0) :
    (∑ j, a i j • integralEmbed (x j)) =
      a i i • integralEmbed (x i) := by
  classical
  apply Finset.sum_eq_single i
  · intro j _hj hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · simp [hbelow j hlt]
    · simp [habove j hgt]
  · simp

theorem seminorm_basis_le_of_primitive_branch {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (a : Fin n → Fin n → ℝ) (i : Fin n)
    (hexpand : integralEmbed (b i) =
      ∑ j, a i j • integralEmbed (x j))
    (habove : ∀ j, i < j → a i j = 0)
    (hdiag : |a i i| = 1)
    (hbelow : ∀ j, j < i → a i j = 0) :
    p (integralEmbed (b i)) ≤ p (integralEmbed (x i)) := by
  rw [hexpand, centeredReduction_sum_eq_single habove hbelow,
    map_smul_eq_mul, Real.norm_eq_abs, hdiag, one_mul]

theorem seminorm_basis_le_half_sum {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (a : Fin n → Fin n → ℝ) (i : Fin n)
    (hexpand : integralEmbed (b i) =
      ∑ j, a i j • integralEmbed (x j))
    (habove : ∀ j, i < j → a i j = 0)
    (hhalf : ∀ j, j ≤ i → |a i j| ≤ (1 : ℝ) / 2) :
    p (integralEmbed (b i)) ≤
      (1 : ℝ) / 2 *
        ∑ j ∈ Finset.Iic i, p (integralEmbed (x j)) := by
  classical
  rw [hexpand]
  refine (seminorm_sum_le p (a i) (fun j ↦ integralEmbed (x j))).trans ?_
  have hsupport :
      (∑ j : Fin n, |a i j| * p (integralEmbed (x j))) =
        ∑ j ∈ Finset.Iic i, |a i j| * p (integralEmbed (x j)) := by
    symm
    apply Finset.sum_subset (by intro j hj; simp)
    intro j _hjuniv hj
    have hij : i < j := lt_of_not_ge (by simpa using hj)
    simp [habove j hij]
  rw [hsupport]
  calc
    (∑ j ∈ Finset.Iic i, |a i j| * p (integralEmbed (x j))) ≤
        ∑ j ∈ Finset.Iic i,
          ((1 : ℝ) / 2) * p (integralEmbed (x j)) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hhalf j (Finset.mem_Iic.mp hj))
        (apply_nonneg p (integralEmbed (x j)))
    _ = (1 : ℝ) / 2 *
        ∑ j ∈ Finset.Iic i, p (integralEmbed (x j)) := by
      rw [Finset.mul_sum]

theorem seminorm_basis_le_max_of_centeredReduction {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (a : Fin n → Fin n → ℝ)
    (hred : IsCenteredReduction x b a) (i : Fin n) :
    p (integralEmbed (b i)) ≤
      max (p (integralEmbed (x i)))
        ((1 : ℝ) / 2 *
          ∑ j ∈ Finset.Iic i, p (integralEmbed (x j))) := by
  obtain ⟨hexpand, habove, hprimitive | hcentered⟩ := hred i
  · exact (seminorm_basis_le_of_primitive_branch p x b a i hexpand habove
      hprimitive.1 hprimitive.2).trans (le_max_left _ _)
  · exact (seminorm_basis_le_half_sum p x b a i hexpand habove hcentered).trans
      (le_max_right _ _)

theorem seminorm_basis_le_of_centered_branch {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (a : Fin n → Fin n → ℝ) (i : Fin n)
    (hordered : IsSeminormOrdered p x)
    (hexpand : integralEmbed (b i) =
      ∑ j, a i j • integralEmbed (x j))
    (habove : ∀ j, i < j → a i j = 0)
    (hhalf : ∀ j, j ≤ i → |a i j| ≤ (1 : ℝ) / 2) :
    p (integralEmbed (b i)) ≤
      ((i.val + 1 : ℕ) : ℝ) / 2 * p (integralEmbed (x i)) := by
  classical
  refine (seminorm_basis_le_half_sum p x b a i hexpand habove hhalf).trans ?_
  calc
    (1 : ℝ) / 2 * ∑ j ∈ Finset.Iic i, p (integralEmbed (x j)) ≤
        (1 : ℝ) / 2 * ∑ _j ∈ Finset.Iic i,
          p (integralEmbed (x i)) := by
      gcongr with j hj
      exact hordered (Finset.mem_Iic.mp hj)
    _ = ((i.val + 1 : ℕ) : ℝ) / 2 * p (integralEmbed (x i)) := by
      rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic]
      push_cast
      ring

theorem seminorm_basis_le_mahlerFactor_mul {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (a : Fin n → Fin n → ℝ)
    (hordered : IsSeminormOrdered p x)
    (hred : IsCenteredReduction x b a) :
    ∀ i, p (integralEmbed (b i)) ≤
      mahlerFactor i * p (integralEmbed (x i)) := by
  intro i
  obtain ⟨hexpand, habove, hprimitive | hcentered⟩ := hred i
  · obtain ⟨hdiag, hbelow⟩ := hprimitive
    have hbxi := seminorm_basis_le_of_primitive_branch
      p x b a i hexpand habove hdiag hbelow
    by_cases hi : i.val = 0
    · rw [mahlerFactor_zero i hi, one_mul]
      exact hbxi
    · rw [mahlerFactor_of_pos i (Nat.pos_of_ne_zero hi)]
      have hfac : (1 : ℝ) ≤ (i.val + 1 : ℝ) / 2 := by
        have : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi
        have hreal : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast this
        linarith
      exact hbxi.trans <|
        le_mul_of_one_le_left (apply_nonneg p (integralEmbed (x i))) hfac
  · have hbxi := seminorm_basis_le_of_centered_branch
      p x b a i hordered hexpand habove hcentered
    by_cases hi : i.val = 0
    · rw [mahlerFactor_zero i hi, one_mul]
      have hcoef : (((i.val + 1 : ℕ) : ℝ) / 2) ≤ 1 := by
        norm_num [hi, div_eq_mul_inv]
      exact hbxi.trans <| by
        simpa only [one_mul] using (mul_le_mul_of_nonneg_right hcoef
          (apply_nonneg p (integralEmbed (x i))))
    · rw [mahlerFactor_of_pos i (Nat.pos_of_ne_zero hi)]
      have hbxi' : p (integralEmbed (b i)) ≤
          (i.val + 1 : ℝ) / 2 * p (integralEmbed (x i)) := by
        simpa [Nat.cast_add, Nat.cast_one] using hbxi
      exact hbxi'

theorem isMahlerBasis_of_centeredReduction {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (a : Fin n → Fin n → ℝ)
    (hordered : IsSeminormOrdered p x)
    (hred : IsCenteredReduction x b a)
    (hmin : ∀ i, p (integralEmbed (x i)) ≤ successiveMinimum p i) :
    IsMahlerBasis p b := by
  intro i
  exact (seminorm_basis_le_mahlerFactor_mul p x b a hordered hred i).trans
    (mul_le_mul_of_nonneg_left (hmin i) (mahlerFactor_nonneg i))

theorem isMahlerBasis_of_centeredReduction_of_minima_upper {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (b : Basis (Fin n) ℤ (IntegralPoint n))
    (a : Fin n → Fin n → ℝ)
    (hred : IsCenteredReduction x b a)
    (hmin : ∀ i, p (integralEmbed (x i)) ≤ successiveMinimum p i) :
    IsMahlerBasis p b := by
  intro i
  obtain ⟨hexpand, habove, hprimitive | hcentered⟩ := hred i
  · have hbxi := seminorm_basis_le_of_primitive_branch
      p x b a i hexpand habove hprimitive.1 hprimitive.2
    have hbmin := hbxi.trans (hmin i)
    exact hbmin.trans (le_mul_of_one_le_left (successiveMinimum_nonneg p i) <| by
      by_cases hi : i.val = 0
      · simp [mahlerFactor, hi]
      · rw [mahlerFactor_of_pos i (Nat.pos_of_ne_zero hi)]
        have hnat : 1 ≤ i.val := Nat.one_le_iff_ne_zero.mpr hi
        have hreal : (1 : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hnat
        linarith)
  · refine (seminorm_basis_le_half_sum p x b a i
        hexpand habove hcentered).trans ?_
    have hsum :
        (∑ j ∈ Finset.Iic i, p (integralEmbed (x j))) ≤
          ∑ _j ∈ Finset.Iic i, successiveMinimum p i := by
      apply Finset.sum_le_sum
      intro j hj
      exact (hmin j).trans
        (successiveMinimum_mono_basisReduction p (Finset.mem_Iic.mp hj))
    calc
      (1 : ℝ) / 2 * ∑ j ∈ Finset.Iic i, p (integralEmbed (x j)) ≤
          (1 : ℝ) / 2 *
            ∑ _j ∈ Finset.Iic i, successiveMinimum p i := by
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (((i.val + 1 : ℕ) : ℝ) / 2) * successiveMinimum p i := by
        rw [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic]
        push_cast
        ring
      _ ≤ mahlerFactor i * successiveMinimum p i := by
        apply mul_le_mul_of_nonneg_right _ (successiveMinimum_nonneg p i)
        by_cases hi : i.val = 0
        · norm_num [mahlerFactor, hi, div_eq_mul_inv]
        · rw [mahlerFactor_of_pos i (Nat.pos_of_ne_zero hi)]
          norm_num [Nat.cast_add, Nat.cast_one]

theorem exists_isMahlerBasis_of_centeredReduction_of_minima_upper {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (hmin : ∀ i, p (integralEmbed (x i)) ≤ successiveMinimum p i)
    (hred : ∃ (b : Basis (Fin n) ℤ (IntegralPoint n))
      (a : Fin n → Fin n → ℝ), IsCenteredReduction x b a) :
    ∃ b : Basis (Fin n) ℤ (IntegralPoint n), IsMahlerBasis p b := by
  obtain ⟨b, a, ha⟩ := hred
  exact ⟨b,
    isMahlerBasis_of_centeredReduction_of_minima_upper p x b a ha hmin⟩

theorem exists_isMahlerBasis_of_linearIndependent_of_minima_upper {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (hli : LinearIndependent ℝ (fun i ↦ integralEmbed (x i)))
    (hmin : ∀ i, p (integralEmbed (x i)) ≤ successiveMinimum p i) :
    ∃ b : Basis (Fin n) ℤ (IntegralPoint n), IsMahlerBasis p b := by
  exact exists_isMahlerBasis_of_centeredReduction_of_minima_upper p x hmin
    (exists_centeredReduction_of_linearIndependent x hli)

theorem exists_isMahlerBasis_of_centeredReduction {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (x : Fin n → IntegralPoint n)
    (hordered : IsSeminormOrdered p x)
    (hmin : ∀ i, p (integralEmbed (x i)) ≤ successiveMinimum p i)
    (hred : ∃ (b : Basis (Fin n) ℤ (IntegralPoint n))
      (a : Fin n → Fin n → ℝ), IsCenteredReduction x b a) :
    ∃ b : Basis (Fin n) ℤ (IntegralPoint n), IsMahlerBasis p b := by
  obtain ⟨b, a, ha⟩ := hred
  exact ⟨b, isMahlerBasis_of_centeredReduction p x b a hordered ha hmin⟩

end Erdos3.IntegerBasisReduction.Mahler

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem IntegerBasisReduction.Mahler.IsCenteredReduction.abs_coefficient_le_one
    {n : ℕ} {x : Fin n → IntegerBasisReduction.Mahler.IntegralPoint n}
    {b : Basis (Fin n) ℤ (IntegerBasisReduction.Mahler.IntegralPoint n)}
    {a : Fin n → Fin n → ℝ}
    (h : IntegerBasisReduction.Mahler.IsCenteredReduction x b a) (i j : Fin n) :
    |a i j| ≤ 1 := by
  obtain ⟨_, habove, hprim | hhalf⟩ := h i
  · rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hprim.2 j hlt]
    · exact hprim.1.le
    · simp [habove j hgt]
  · rcases le_or_gt j i with hle | hgt
    · exact (hhalf j hle).trans (by norm_num)
    · simp [habove j hgt]

theorem exists_lattice_basis_bounded_expansion
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {n : ℕ} (b₀ : Basis (Fin n) ℤ Λ) (v : Fin n → E)
    (hv : ∀ i, v i ∈ Λ) (hli : LinearIndependent ℝ v) :
    ∃ (b : Basis (Fin n) ℤ Λ) (a : Fin n → Fin n → ℝ),
      (∀ i j, |a i j| ≤ 1) ∧ ∀ i, (b i : E) = ∑ j, a i j • v j := by
  classical
  let B := (b₀.ofZLatticeBasis ℝ Λ).equivFun
  let w : Fin n → Λ := fun i => ⟨v i, hv i⟩
  let x : Fin n → IntegerBasisReduction.Mahler.IntegralPoint n := fun i => b₀.equivFun (w i)
  have hcoord (i) : IntegerBasisReduction.Mahler.integralEmbed (x i) = B (v i) := by
    ext j
    change (b₀.repr (w i) j : ℝ) = (b₀.ofZLatticeBasis ℝ Λ).repr (w i : E) j
    rw [Basis.ofZLatticeBasis_repr_apply]
  have hxi : LinearIndependent ℝ (fun i => IntegerBasisReduction.Mahler.integralEmbed (x i)) := by
    simpa only [hcoord, Function.comp_def, LinearEquiv.coe_coe] using
      hli.map_injOn B.toLinearMap B.injective.injOn
  obtain ⟨c, a, hred⟩ := IntegerBasisReduction.Mahler.exists_centeredReduction_of_linearIndependent x hxi
  let b := c.map b₀.equivFun.symm
  have hcast (z : Fin n → ℤ) :
      B.symm (IntegerBasisReduction.Mahler.integralEmbed z) = (b₀.equivFun.symm z : E) := by
    apply B.injective
    ext j
    rw [LinearEquiv.apply_symm_apply]
    change (z j : ℝ) = (b₀.ofZLatticeBasis ℝ Λ).repr (b₀.equivFun.symm z : E) j
    rw [Basis.ofZLatticeBasis_repr_apply]
    exact (congrArg (fun q : ℤ => (q : ℝ))
      (congrFun (b₀.equivFun.apply_symm_apply z) j)).symm
  refine ⟨b, a, hred.abs_coefficient_le_one, ?_⟩
  intro i
  have h := congrArg B.symm (hred i).1
  rw [map_sum] at h
  simp only [map_smul, hcoord, LinearEquiv.symm_apply_apply] at h
  rw [hcast] at h
  exact h

theorem exists_lattice_basis_coordinate_bound
    {ι : Type} [Fintype ι] (Λ : Submodule ℤ (ι → ℝ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {n : ℕ} (b₀ : Basis (Fin n) ℤ Λ) (v : Fin n → ι → ℝ)
    (hv : ∀ i, v i ∈ Λ) (hli : LinearIndependent ℝ v)
    (R : ι → ℝ) (hbound : ∀ i j, |v i j| ≤ R j) :
    ∃ b : Basis (Fin n) ℤ Λ, ∀ i j, |(b i : ι → ℝ) j| ≤ (n : ℝ) * R j := by
  obtain ⟨b, a, ha, he⟩ := exists_lattice_basis_bounded_expansion Λ b₀ v hv hli
  refine ⟨b, ?_⟩
  intro i j
  rw [he]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc
    |∑ k, a i k * v k j| ≤ ∑ k, |a i k * v k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, R j := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have h := mul_le_mul_of_nonneg_right (ha i k) (abs_nonneg (v k j))
      have h' : |a i k| * |v k j| ≤ |v k j| := by simpa only [one_mul] using h
      exact h'.trans (hbound k j)
    _ = (n : ℝ) * R j := by simp

end Erdos3

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem cyclicIntegerKernel_eq_zero_of_lt_radii
    {ι : Type} [Fintype ι] {N : ℕ} (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (y : ι → ℝ) (hy : y ∈ cyclicIntegerKernel η)
    (hsmall : ∀ i, |y i| < (R i : ℝ) + 1) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := hy
  change ∀ i, |(x i : ℝ)| < (R i : ℝ) + 1 at hsmall
  have hbound : ∀ i, |x i| ≤ (R i : ℤ) := by
    intro i
    have h : |x i| < (R i : ℤ) + 1 := by exact_mod_cast hsmall i
    omega
  have he : x = 0 := hinj hbound (by simp) (by simpa using hx)
  rw [he, map_zero]

theorem cyclicIntegerKernel_nonzero_large_coordinate
    {ι : Type} [Fintype ι] {N : ℕ} (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (y : ι → ℝ) (hy : y ∈ cyclicIntegerKernel η) (hne : y ≠ 0) :
    ∃ i, (R i : ℝ) + 1 ≤ |y i| := by
  by_contra! h
  exact hne (cyclicIntegerKernel_eq_zero_of_lt_radii η R hinj y hy h)

theorem affine_box_card_le_radius_product
    {ι G : Type} [Fintype ι] [AddCommGroup G]
    (η : (ι → ℤ) →+ G) (R : ι → ℕ) (h₀ : G) (J : Finset G)
    (hrep : ∀ h ∈ J, ∃ x : ι → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    (J.card : ℝ) ≤ (2 : ℝ) ^ Fintype.card ι * ∏ i, ((R i : ℝ) + 1) := by
  classical
  have hsub : J ⊆ (centeredIntegerBox R).image (fun x => h₀ + η x) := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := hrep h hh
    exact Finset.mem_image.mpr ⟨x, (mem_centeredIntegerBox R x).mpr hx, rfl⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_image_le)
  have hp : (centeredIntegerBox R).card ≤ 2 ^ Fintype.card ι * ∏ i, (R i + 1) := by
    rw [card_centeredIntegerBox]
    calc
      (∏ i, (2 * R i + 1)) ≤ ∏ i, (2 * (R i + 1)) := by
        gcongr with i
        omega
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  exact_mod_cast hc.trans hp

theorem cyclicIntegerKernel_normalized_covolume_le
    {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ) (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : ι → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ZLattice.covolume (cyclicIntegerKernel η) * (∏ i, ((R i : ℝ) + 1))⁻¹ ≤
      (2 : ℝ) ^ Fintype.card ι / δ := by
  have hprod : 0 < ∏ i, ((R i : ℝ) + 1) := Finset.prod_pos (by intros; positivity)
  rw [← div_eq_mul_inv, div_le_div_iff₀ hprod hδ]
  have hcov := mul_le_mul_of_nonneg_left (cyclicIntegerKernel_covolume_le η) hδ.le
  have hc := affine_box_card_le_radius_product η R h₀ J hrep
  nlinarith

theorem exists_short_independent_cyclic_kernel_vectors
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ v : Fin r → Fin r → ℝ, LinearIndependent ℝ v ∧
      (∀ i, v i ∈ cyclicIntegerKernel η) ∧
      ∀ i j, |v i j| ≤
        (BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant r * 2 ^ r / δ) *
          ((R j : ℝ) + 1) := by
  classical
  let b : Basis (Fin r) ℤ (cyclicIntegerKernel η) :=
    (finiteLatticeBasis (cyclicIntegerKernel η)).reindex (finCongr (by simp))
  let B := b.ofZLatticeBasis ℝ (cyclicIntegerKernel η)
  have hB : Submodule.span ℤ (Set.range B) = cyclicIntegerKernel η :=
    b.ofZLatticeBasis_span ℝ _
  have hdet : |(Matrix.of B).det| = ZLattice.covolume (cyclicIntegerKernel η) := by
    have he : (B : Fin r → Fin r → ℝ) = fun i => (b i : Fin r → ℝ) :=
      funext (fun i => Basis.ofZLatticeBasis_apply ℝ (cyclicIntegerKernel η) b i)
    rw [he]
    exact (ZLattice.covolume_eq_det (cyclicIntegerKernel η) b).symm
  obtain ⟨C⟩ := BohrLattice.MinkowskiSecondBox.realBox_has_minkowskiSecondCertificate
    B (fun i => (R i : ℝ) + 1) (by intro i; positivity)
  have hmem (i) : C.point i ∈ cyclicIntegerKernel η := hB ▸ C.point_mem i
  have hpoint (i j) : |C.point i j| ≤ C.scale i * ((R j : ℝ) + 1) := by
    have h := C.mem_scaledBox i
    exact abs_le.mpr ⟨h.1 j, h.2 j⟩
  have hone (i) : 1 ≤ C.scale i := by
    obtain ⟨j, hj⟩ := cyclicIntegerKernel_nonzero_large_coordinate η R hinj
      (C.point i) (hmem i) (C.independent.ne_zero i)
    have hp : 0 < (R j : ℝ) + 1 := by positivity
    nlinarith [hpoint i j]
  have hbound : ∏ i, C.scale i ≤
      BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant r * 2 ^ r / δ := by
    have hm : 0 ≤ BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant r := by
      unfold BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant
      positivity
    have hc := mul_le_mul_of_nonneg_left
      (cyclicIntegerKernel_normalized_covolume_le η R h₀ J δ hδ hdense hrep) hm
    have he : ∏ i, C.scale i ≤
        BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant r *
          (ZLattice.covolume (cyclicIntegerKernel η) * (∏ i, ((R i : ℝ) + 1))⁻¹) := by
      simpa only [hdet, mul_assoc] using C.product_le
    simpa only [Fintype.card_fin, mul_div_assoc] using he.trans hc
  refine ⟨C.point, C.independent, hmem, ?_⟩
  intro i j
  have hi : C.scale i ≤ ∏ k, C.scale k := by
    calc
      C.scale i ≤ C.scale i * ∏ k ∈ Finset.univ.erase i, C.scale k :=
        le_mul_of_one_le_right (C.scale_nonneg i) (Finset.one_le_prod₀ (fun k _ => hone k))
      _ = ∏ k, C.scale k := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  exact (hpoint i j).trans (mul_le_mul_of_nonneg_right (hi.trans hbound) (by positivity))

end Erdos3

end

section

namespace Erdos3

open Module
open scoped BigOperators

theorem proper_cyclic_kernel_box_card_le_covolume
    {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)}) :
    ((∏ i, (2 * R i + 1) : ℕ) : ℝ) ≤ ZLattice.covolume (cyclicIntegerKernel η) := by
  classical
  let f : {x // x ∈ centeredIntegerBox R} → η.range := fun x => η.rangeRestrict x.val
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact hinj ((mem_centeredIntegerBox R x.val).mp x.property)
      ((mem_centeredIntegerBox R y.val).mp y.property) (congrArg Subtype.val h)
  have hc := Nat.card_le_card_of_injective f hf
  have hcard : (centeredIntegerBox R).card ≤ Nat.card η.range := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hc
  rw [card_centeredIntegerBox] at hcard
  rw [cyclicIntegerKernel_covolume_eq_card_range]
  exact_mod_cast hcard

theorem proper_cyclic_kernel_covolume_lower_bound
    {ι : Type} [Fintype ι] {N : ℕ} [NeZero N]
    (η : (ι → ℤ) →+ ZMod N) (R : ι → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)}) :
    (∏ i, ((R i : ℝ) + 1)) ≤ ZLattice.covolume (cyclicIntegerKernel η) := by
  have hp : (∏ i, (R i + 1)) ≤ ∏ i, (2 * R i + 1) := by
    gcongr with i
    omega
  have hpR : (∏ i, ((R i : ℝ) + 1)) ≤ ((∏ i, (2 * R i + 1) : ℕ) : ℝ) := by
    exact_mod_cast hp
  exact hpR.trans (proper_cyclic_kernel_box_card_le_covolume η R hinj)

noncomputable def properCyclicKernelBasisBound (r : ℕ) (δ : ℝ) : ℝ :=
  (r : ℝ) * BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant r * 2 ^ r / δ

theorem properCyclicKernelBasisBound_nonneg (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ properCyclicKernelBasisBound r δ := by
  unfold properCyclicKernelBasisBound BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant
  positivity

theorem exists_proper_cyclic_kernel_basis
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ b : Basis (Fin r) ℤ (cyclicIntegerKernel η), ∀ i j,
      |(b i : Fin r → ℝ) j| ≤ properCyclicKernelBasisBound r δ * ((R j : ℝ) + 1) := by
  classical
  obtain ⟨v, hli, hv, hbound⟩ :=
    exists_short_independent_cyclic_kernel_vectors η R hinj h₀ J δ hδ hdense hrep
  let b₀ : Basis (Fin r) ℤ (cyclicIntegerKernel η) :=
    (finiteLatticeBasis (cyclicIntegerKernel η)).reindex (finCongr (by simp))
  obtain ⟨b, hb⟩ := exists_lattice_basis_coordinate_bound (cyclicIntegerKernel η) b₀ v hv hli
    (fun j => (BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant r * 2 ^ r / δ) *
      ((R j : ℝ) + 1)) hbound
  refine ⟨b, ?_⟩
  intro i j
  simpa only [properCyclicKernelBasisBound, mul_div_assoc, mul_assoc] using hb i j

theorem exists_proper_affine_torus_basis
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ b : Basis (Fin r) ℤ (cyclicIntegerKernel η),
      (∀ i j, |(b i : Fin r → ℝ) j| ≤ properCyclicKernelBasisBound r δ * ((R j : ℝ) + 1)) ∧
      ∃ t : Fin r → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
        ∀ (h : ZMod N) (x : Fin r → ℤ), h = h₀ + η x → ∀ i,
          ((cyclicKernelRealCoordinates η b (integerVectorRealMap x) i : ℝ) :
            AddCircle (1 : ℝ)) =
              ((((h.val : ℝ) - h₀.val) * t i : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨b, hb⟩ := exists_proper_cyclic_kernel_basis η R hinj h₀ J δ hδ hdense hrep
  exact ⟨b, hb, exists_affine_cyclic_kernel_real_frequencies η b h₀⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.RealQuarterTorusExtension
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

noncomputable def properCyclicCoordinateBound (r : ℕ) (δ : ℝ) : ℝ :=
  (r : ℝ) * r.factorial * properCyclicKernelBasisBound r δ ^ (r - 1)

theorem properCyclicCoordinateBound_nonneg (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ properCyclicCoordinateBound r δ := by
  have h := properCyclicKernelBasisBound_nonneg r hδ
  unfold properCyclicCoordinateBound
  positivity

theorem exists_controlled_cyclic_torus_model
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N))
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (hrep : ∀ h ∈ J, ∃ x : Fin r → ℤ, (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = h₀ + η x) :
    ∃ b : Basis (Fin r) ℤ (cyclicIntegerKernel η),
      (∀ i j, |(b i : Fin r → ℝ) j| ≤ properCyclicKernelBasisBound r δ * ((R j : ℝ) + 1)) ∧
      (∀ x : Fin r → ℝ, (∀ j, |x j| ≤ (R j : ℝ) + 1) → ∀ i,
        |cyclicKernelRealCoordinates η b x i| ≤ properCyclicCoordinateBound r δ) ∧
      Set.InjOn (fun x i => cyclicKernelCoordinateCharacter η b i x)
        {x | ∀ i, |x i| ≤ (R i : ℤ)} ∧
      ∃ t : Fin r → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
        ∀ (h : ZMod N) (x : Fin r → ℤ), h = h₀ + η x → ∀ i,
          ((cyclicKernelRealCoordinates η b (integerVectorRealMap x) i : ℝ) :
            AddCircle (1 : ℝ)) =
              ((((h.val : ℝ) - h₀.val) * t i : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨b, hb, t, ht, hperiod, hformula⟩ :=
    exists_proper_affine_torus_basis η R hinj h₀ J δ hδ hdense hrep
  refine ⟨b, hb, ?_, cyclicKernelCoordinateCharacters_injOn η b _ hinj,
    t, ht, hperiod, hformula⟩
  intro x hx i
  exact lattice_basis_coordinates_bound (cyclicIntegerKernel η) b
    (fun j => (R j : ℝ) + 1) (by intro j; positivity)
    (properCyclicKernelBasisBound_nonneg r hδ) hb
    (proper_cyclic_kernel_covolume_lower_bound η R hinj) x hx i

end Erdos3

end

section

namespace Erdos3

theorem properCyclicKernelBasisBound_le_exp {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    properCyclicKernelBasisBound r (Real.exp (-p)) ≤ Real.exp ((p + 4) ^ 3) := by
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hpow (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (2 * (k : ℝ)) := by
    calc
      _ ≤ (Real.exp 2) ^ k := pow_le_pow_left₀ (by norm_num) htwo k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hk : r * (r - 1) / 2 ≤ r * r :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left r (Nat.sub_le _ _))
  have hkR : ((r * (r - 1) / 2 : ℕ) : ℝ) ≤ p ^ 2 := by
    have h : ((r * (r - 1) / 2 : ℕ) : ℝ) ≤ (r : ℝ) * r := by exact_mod_cast hk
    exact h.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) r])
  have hM : BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant r ≤ Real.exp (2 * p ^ 2) :=
    (hpow _).trans (Real.exp_le_exp.mpr (by linarith))
  have h2r : (2 : ℝ) ^ r ≤ Real.exp (2 * p) :=
    (hpow r).trans (Real.exp_le_exp.mpr (by linarith))
  have hrp : (r : ℝ) ≤ Real.exp p := hr.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p))
  have hM0 : 0 ≤ BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant r := by
    unfold BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant
    positivity
  have hmain : properCyclicKernelBasisBound r (Real.exp (-p)) ≤ Real.exp (2 * p ^ 2 + 4 * p) := by
    unfold properCyclicKernelBasisBound
    rw [Real.exp_neg, div_eq_mul_inv, inv_inv]
    calc
      _ ≤ Real.exp p * Real.exp (2 * p ^ 2) * Real.exp (2 * p) * Real.exp p := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  apply hmain.trans
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ p ^ 3 + 10 * p ^ 2 + 44 * p + 64 := by positivity
  nlinarith

theorem properCyclicCoordinateBound_le_exp {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    properCyclicCoordinateBound r (Real.exp (-p)) ≤ Real.exp ((p + 4) ^ 5) := by
  have hB := properCyclicKernelBasisBound_le_exp hp hr
  have hB0 := properCyclicKernelBasisBound_nonneg r (Real.exp_pos (-p))
  have hrp : (r : ℝ) ≤ Real.exp p := hr.trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p))
  have hfac : (r.factorial : ℝ) ≤ Real.exp (p ^ 2) :=
    (factorial_le_exp_sq r).trans (Real.exp_le_exp.mpr
      (by nlinarith [Nat.cast_nonneg (α := ℝ) r]))
  have hsub : ((r - 1 : ℕ) : ℝ) ≤ p :=
    (Nat.cast_le.mpr (Nat.sub_le r 1)).trans hr
  have hpower : properCyclicKernelBasisBound r (Real.exp (-p)) ^ (r - 1) ≤
      Real.exp (p * (p + 4) ^ 3) := by
    calc
      _ ≤ (Real.exp ((p + 4) ^ 3)) ^ (r - 1) := pow_le_pow_left₀ hB0 hB _
      _ = Real.exp (((r - 1 : ℕ) : ℝ) * (p + 4) ^ 3) := by rw [Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsub (by positivity))
  have hmain : properCyclicCoordinateBound r (Real.exp (-p)) ≤
      Real.exp (p + p ^ 2 + p * (p + 4) ^ 3) := by
    unfold properCyclicCoordinateBound
    calc
      _ ≤ Real.exp p * Real.exp (p ^ 2) * Real.exp (p * (p + 4) ^ 3) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  apply hmain.trans
  apply Real.exp_le_exp.mpr
  have h : 0 ≤ p ^ 5 + 19 * p ^ 4 + 148 * p ^ 3 + 591 * p ^ 2 + 1215 * p + 1024 := by
    positivity
  nlinarith

end Erdos3

end

section

namespace Erdos3

open Module

noncomputable def centeredCircleLift (z : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) z).val

theorem coe_centeredCircleLift (z : AddCircle (1 : ℝ)) :
    (centeredCircleLift z : AddCircle (1 : ℝ)) = z := AddCircle.coe_equivIco

theorem centeredCircleLift_coe {y : ℝ} (hy : |y| ≤ 1 / 4) :
    centeredCircleLift (y : AddCircle (1 : ℝ)) = y := by
  apply AddCircle.equivIco_coe_of_mem
  constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2]

noncomputable def affineCyclicTorusLocalLift {r N : ℕ}
    (t c : Fin r → ℝ) (h₀ h : ZMod N) : Fin r → ℝ :=
  fun i => centeredCircleLift
    (((((h.val : ℝ) - h₀.val) * t i - c i) : ℝ) : AddCircle (1 : ℝ))

theorem exists_localized_cyclic_torus_chart
    {r N : ℕ} [NeZero N] (η : (Fin r → ℤ) →+ ZMod N) (R : Fin r → ℕ)
    (hinj : Set.InjOn η {x | ∀ i, |x i| ≤ (R i : ℤ)})
    (h₀ : ZMod N) (J : Finset (ZMod N)) (hJ : J.Nonempty)
    (δ : ℝ) (hδ : 0 < δ) (hdense : δ * N ≤ (J.card : ℝ))
    (x : ZMod N → Fin r → ℤ)
    (hx : ∀ h ∈ J, ∀ i, |x h i| ≤ (R i : ℤ))
    (hrep : ∀ h ∈ J, h = h₀ + η (x h)) (q : ℕ) (hq : 2 ≤ q) :
    ∃ b : Basis (Fin r) ℤ (cyclicIntegerKernel η),
      (∀ i j, |(b i : Fin r → ℝ) j| ≤ properCyclicKernelBasisBound r δ * ((R j : ℝ) + 1)) ∧
      ∃ t : Fin r → ℝ, (∀ i, t i ∈ Set.Ico (0 : ℝ) 1) ∧
        (∀ i, ∃ k : ℤ, (N : ℝ) * t i = (k : ℝ)) ∧
        ∃ K ⊆ J, K.Nonempty ∧
          J.card ≤ realBoxCellCount (properCyclicCoordinateBound r δ) q ^ r * K.card ∧
          ∃ c : Fin r → ℝ,
            (∀ i, |c i| ≤ properCyclicCoordinateBound r δ + (1 / 2 : ℝ) / q) ∧
            ∀ h ∈ K,
              cyclicKernelRealCoordinates η b (integerVectorRealMap (x h)) =
                c + affineCyclicTorusLocalLift t c h₀ h ∧
              (∀ i, |affineCyclicTorusLocalLift t c h₀ h i| ≤ (1 / 2 : ℝ) / q) ∧
              integerVectorRealMap (x h) = (cyclicKernelRealCoordinates η b).symm
                (c + affineCyclicTorusLocalLift t c h₀ h) := by
  classical
  obtain ⟨b, hb, hcoordinates, _, t, ht, hperiod, hphase⟩ :=
    exists_controlled_cyclic_torus_model η R hinj h₀ J δ hδ hdense
      (fun h hh => ⟨x h, hx h hh, hrep h hh⟩)
  let y (h : ZMod N) := cyclicKernelRealCoordinates η b (integerVectorRealMap (x h))
  have hy : ∀ h ∈ J, ∀ i, |y h i| ≤ properCyclicCoordinateBound r δ := by
    intro h hh i
    apply hcoordinates _ _ i
    intro j
    have hj : |(x h j : ℝ)| ≤ (R j : ℝ) := by exact_mod_cast hx h hh j
    change |(x h j : ℝ)| ≤ (R j : ℝ) + 1
    linarith
  obtain ⟨K, hKJ, hK, hcard, c, hc, hclose⟩ := exists_dense_real_box_cell J hJ y hy q (by omega)
  have hquarter : (1 / 2 : ℝ) / q ≤ 1 / 4 := by
    have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
    apply (div_le_iff₀ (by linarith : (0 : ℝ) < q)).mpr
    linarith
  refine ⟨b, hb, t, ht, hperiod, K, hKJ, hK, ?_, c, hc, ?_⟩
  · simpa only [Fintype.card_fin] using hcard
  · intro h hh
    have hlocal (i) : affineCyclicTorusLocalLift t c h₀ h i = y h i - c i := by
      have he : ((y h i - c i : ℝ) : AddCircle (1 : ℝ)) =
          (((((h.val : ℝ) - h₀.val) * t i - c i) : ℝ) : AddCircle (1 : ℝ)) := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub]
        exact congrArg (fun z : AddCircle (1 : ℝ) => z - (c i : AddCircle (1 : ℝ)))
          (hphase h (x h) (hrep h (hKJ hh)) i)
      change centeredCircleLift _ = _
      rw [← he]
      exact centeredCircleLift_coe ((hclose h hh i).trans hquarter)
    have he : y h = c + affineCyclicTorusLocalLift t c h₀ h := by
      funext i
      rw [Pi.add_apply, hlocal]
      ring
    refine ⟨he, ?_, ?_⟩
    · intro i
      rw [hlocal]
      exact hclose h hh i
    · exact (LinearEquiv.eq_symm_apply (cyclicKernelRealCoordinates η b)).mpr he

end Erdos3

end

section

namespace Erdos3

theorem centeredCircleLift_eq_sub_floor (x : ℝ) :
    centeredCircleLift (x : AddCircle (1 : ℝ)) = x - (⌊x + 1 / 2⌋ : ℤ) := by
  have hmem : x - (⌊x + 1 / 2⌋ : ℤ) ∈ Set.Ico (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
    constructor
    · linarith [Int.floor_le (x + 1 / 2)]
    · linarith [Int.lt_floor_add_one (x + 1 / 2)]
  have hint : (((⌊x + 1 / 2⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨⌊x + 1 / 2⌋, by simp⟩
  have he : ((x - (⌊x + 1 / 2⌋ : ℤ) : ℝ) : AddCircle (1 : ℝ)) = x := by
    rw [AddCircle.coe_sub, hint, sub_zero]
  rw [← he]
  exact AddCircle.equivIco_coe_of_mem hmem

noncomputable def affineCyclicTorusCarry {r N : ℕ}
    (t c : Fin r → ℝ) (h₀ h : ZMod N) (i : Fin r) : ℤ :=
  ⌊((h.val : ℝ) - h₀.val) * t i - c i + 1 / 2⌋

theorem affineCyclicTorusLocalLift_eq_sub_carry {r N : ℕ}
    (t c : Fin r → ℝ) (h₀ h : ZMod N) (i : Fin r) :
    affineCyclicTorusLocalLift t c h₀ h i =
      ((h.val : ℝ) - h₀.val) * t i - c i - affineCyclicTorusCarry t c h₀ h i :=
  centeredCircleLift_eq_sub_floor _

theorem affineCyclicTorusCarry_identity {r N : ℕ}
    (t c : Fin r → ℝ) (h₀ h : ZMod N) (i : Fin r) :
    (-(h₀.val : ℝ) * t i - c i) +
      ((-(affineCyclicTorusCarry t c h₀ h i) : ℤ) : ℚ) + (h.val : ℝ) * t i =
        affineCyclicTorusLocalLift t c h₀ h i := by
  rw [affineCyclicTorusLocalLift_eq_sub_carry]
  push_cast
  ring

theorem affineCyclicTorusCarry_bound {r N : ℕ} [NeZero N]
    (t c : Fin r → ℝ) (ht : ∀ i, t i ∈ Set.Ico (0 : ℝ) 1)
    (h₀ h : ZMod N) (i : Fin r) :
    |(affineCyclicTorusCarry t c h₀ h i : ℝ)| ≤ N + |c i| + 1 := by
  have hh : (h.val : ℝ) < N := by exact_mod_cast h.val_lt
  have hh₀ : (h₀.val : ℝ) < N := by exact_mod_cast h₀.val_lt
  have ht0 := (ht i).1
  have ht1 := (ht i).2
  have hlo := Int.floor_le (((h.val : ℝ) - h₀.val) * t i - c i + 1 / 2)
  have hhi := Int.lt_floor_add_one (((h.val : ℝ) - h₀.val) * t i - c i + 1 / 2)
  change |((⌊((h.val : ℝ) - h₀.val) * t i - c i + 1 / 2⌋ : ℤ) : ℝ)| ≤ _
  apply abs_le.mpr
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) h.val, Nat.cast_nonneg (α := ℝ) h₀.val,
    le_abs_self (c i), neg_abs_le (c i)]

end Erdos3

end

section

namespace Erdos3

theorem local_cyclic_torus_cell_count_le_exp {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    ((realBoxCellCount (properCyclicCoordinateBound r (Real.exp (-p))) 8 : ℕ) : ℝ) ^ r ≤
      Real.exp ((r : ℝ) * ((p + 4) ^ 5 + 17)) := by
  have hC := properCyclicCoordinateBound_le_exp hp hr
  have hC0 := properCyclicCoordinateBound_nonneg r (Real.exp_pos (-p))
  have hm := realBoxCellCount_le hC0 8
  have hE : 1 ≤ Real.exp ((p + 4) ^ 5) := Real.one_le_exp (by positivity)
  have h17 : (17 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
  have hcount : (realBoxCellCount (properCyclicCoordinateBound r (Real.exp (-p))) 8 : ℝ) ≤
      Real.exp ((p + 4) ^ 5 + 17) := by
    calc
      _ ≤ 17 * Real.exp ((p + 4) ^ 5) := by norm_num at hm; linarith
      _ ≤ Real.exp 17 * Real.exp ((p + 4) ^ 5) :=
        mul_le_mul_of_nonneg_right h17 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ (Real.exp ((p + 4) ^ 5 + 17)) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount r
    _ = _ := (Real.exp_nat_mul _ _).symm

theorem local_cyclic_torus_total_loss_le {r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) :
    p + (r : ℝ) * ((p + 4) ^ 5 + 17) ≤ (p + 4) ^ 7 := by
  let U := p + 4
  have hU : 4 ≤ U := by dsimp [U]; linarith
  have h1 : 1 ≤ U := by linarith
  have hU0 : 0 ≤ U := by linarith
  have hpow : (4 : ℝ) ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (by norm_num) hU 3
  have hlinear : 18 * U ≤ U ^ 4 := by
    have h := mul_le_mul_of_nonneg_right hpow hU0
    nlinarith
  calc
    _ ≤ U + U * (U ^ 5 + 17) := by dsimp [U]; gcongr <;> linarith
    _ = U ^ 6 + 18 * U := by ring
    _ ≤ U ^ 6 + U ^ 4 := add_le_add (le_refl _) hlinear
    _ ≤ U ^ 6 + U ^ 6 := add_le_add (le_refl _) (pow_le_pow_right₀ h1 (by omega))
    _ ≤ U ^ 7 := by
      have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ U by linarith) (pow_nonneg hU0 6)
      nlinarith

theorem local_cyclic_torus_density {r N : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hr : (r : ℝ) ≤ p) (J K : Finset (ZMod N))
    (hJ : Real.exp (-p) * N ≤ (J.card : ℝ))
    (hK : J.card ≤ realBoxCellCount (properCyclicCoordinateBound r (Real.exp (-p))) 8 ^ r * K.card) :
    Real.exp (-((p + 4) ^ 7)) * N ≤ (K.card : ℝ) := by
  let L := (r : ℝ) * ((p + 4) ^ 5 + 17)
  have hcount := local_cyclic_torus_cell_count_le_exp hp hr
  have hretain : Real.exp (-(p + L)) * N ≤ (K.card : ℝ) := by
    apply (mul_le_mul_iff_right₀ (Real.exp_pos L)).mp
    calc
      _ = Real.exp (-p) * N := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ (J.card : ℝ) := hJ
      _ ≤ ((realBoxCellCount (properCyclicCoordinateBound r (Real.exp (-p))) 8 : ℕ) : ℝ) ^ r * K.card := by
        exact_mod_cast hK
      _ ≤ Real.exp L * K.card := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (local_cyclic_torus_total_loss_le hp hr)))
    (Nat.cast_nonneg N)).trans hretain

end Erdos3

end

section

namespace Erdos3

theorem centeredCircleLift_abs_le_half (z : AddCircle (1 : ℝ)) :
    |centeredCircleLift z| ≤ 1 / 2 := by
  have h := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) z).property
  change -(1 / 2 : ℝ) ≤ centeredCircleLift z ∧ centeredCircleLift z < -(1 / 2) + 1 at h
  exact abs_le.mpr ⟨h.1, by linarith [h.2]⟩

theorem norm_eq_abs_centeredCircleLift (z : AddCircle (1 : ℝ)) :
    ‖z‖ = |centeredCircleLift z| := by
  calc
    ‖z‖ = ‖(centeredCircleLift z : AddCircle (1 : ℝ))‖ :=
      congrArg norm (coe_centeredCircleLift z).symm
    _ = _ := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num : (1 : ℝ) ≠ 0)).mpr
      (by simpa only [abs_one] using centeredCircleLift_abs_le_half z)

theorem centeredCircleLift_dist {x y : AddCircle (1 : ℝ)}
    (hx : ‖x‖ ≤ 1 / 4) (hy : ‖y‖ ≤ 1 / 4) :
    dist (centeredCircleLift x) (centeredCircleLift y) = dist x y := by
  rw [norm_eq_abs_centeredCircleLift] at hx hy
  have hsmall : |centeredCircleLift x - centeredCircleLift y| ≤ 1 / 2 :=
    (abs_sub _ _).trans (by linarith)
  have he := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num : (1 : ℝ) ≠ 0)).mpr
    (by simpa only [abs_one] using hsmall)
  calc
    dist (centeredCircleLift x) (centeredCircleLift y) =
        |centeredCircleLift x - centeredCircleLift y| := Real.dist_eq _ _
    _ = ‖((centeredCircleLift x - centeredCircleLift y : ℝ) : AddCircle (1 : ℝ))‖ := he.symm
    _ = dist x y := by rw [AddCircle.coe_sub, coe_centeredCircleLift, coe_centeredCircleLift, dist_eq_norm]

noncomputable def centeredTorusLift {ι : Type*} (x : ι → AddCircle (1 : ℝ)) : ι → ℝ :=
  fun i => centeredCircleLift (x i)

theorem centeredTorusLift_lipschitzOn {ι : Type*} [Fintype ι] :
    LipschitzOnWith 1 (centeredTorusLift (ι := ι))
      {x | ∀ i, ‖x i‖ ≤ 1 / 4} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff (dist_nonneg)).mpr
  intro i
  change dist (centeredCircleLift (x i)) (centeredCircleLift (y i)) ≤ dist x y
  rw [centeredCircleLift_dist (hx i) (hy i)]
  exact dist_le_pi_dist x y i

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_quarter_torus_extension {D : Type*} [Fintype D]
    (F : (D → ℝ) → ℂ) (L B : ℝ≥0) (hL : LipschitzWith L F)
    (hB : ∀ v, ‖F v‖ ≤ B) :
    ∃ g : (D → AddCircle (1 : ℝ)) → ℂ,
      LipschitzWith (2 * L) g ∧ (∀ z, ‖g z‖ ≤ 2 * B) ∧
        ∀ v : D → ℝ, (∀ i, |v i| ≤ 1 / 4) → g (fun i => (v i : AddCircle (1 : ℝ))) = F v := by
  let Q : Set (D → AddCircle (1 : ℝ)) := {z | ∀ i, ‖z i‖ ≤ 1 / 4}
  have hlocal : LipschitzOnWith L (fun z => F (centeredTorusLift z)) Q := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hdist : dist (centeredTorusLift x) (centeredTorusLift y) ≤ dist x y := by
      simpa only [NNReal.coe_one, one_mul] using centeredTorusLift_lipschitzOn.dist_le_mul x hx y hy
    exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  obtain ⟨g, hg, heq, hgb⟩ := exists_complex_bounded_lipschitz_extension
    (fun z => F (centeredTorusLift z)) Q L B hlocal (fun z _ => hB _)
  refine ⟨g, hg, hgb, ?_⟩
  intro v hv
  have hvQ : (fun i => (v i : AddCircle (1 : ℝ))) ∈ Q := by
    intro i
    rw [norm_eq_abs_centeredCircleLift, centeredCircleLift_coe (hv i)]
    exact hv i
  rw [← heq hvQ]
  apply congrArg F
  funext i
  exact centeredCircleLift_coe (hv i)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {D : Type*} [Fintype D]

noncomputable def realPeriodicTorusLift (F : (D → ℝ) → ℝ) (x : D → UnitAddCircle) : ℝ :=
  (integerPeriodicTorusLift (fun y => (F y : ℂ)) x).re

omit [Fintype D] in
theorem realPeriodicTorusLift_coe (F : (D → ℝ) → ℝ)
    (hF : ∀ (x : D → ℝ) (n : D → ℤ), F (fun i => x i + (n i : ℝ)) = F x) (x : D → ℝ) :
    realPeriodicTorusLift F (fun i => (x i : UnitAddCircle)) = F x := by
  unfold realPeriodicTorusLift
  rw [integerPeriodicTorusLift_coe _ (fun x n => congrArg Complex.ofReal (hF x n))]
  rfl

theorem realPeriodicTorusLift_lipschitz (F : (D → ℝ) → ℝ) {L : ℝ≥0}
    (hL : LipschitzWith L F)
    (hF : ∀ (x : D → ℝ) (n : D → ℤ), F (fun i => x i + (n i : ℝ)) = F x) :
    LipschitzWith L (realPeriodicTorusLift F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let a : D → ℝ := fun i => centeredCircleLift (x i)
  let b : D → ℝ := fun i => a i + centeredCircleLift (y i - x i)
  have ha : (fun i => (a i : UnitAddCircle)) = x := funext (fun i => coe_centeredCircleLift _)
  have hb : (fun i => (b i : UnitAddCircle)) = y := by
    funext i
    change ((a i + centeredCircleLift (y i - x i) : ℝ) : UnitAddCircle) = y i
    rw [AddCircle.coe_add, coe_centeredCircleLift, coe_centeredCircleLift]
    change x i + (y i - x i) = y i
    abel
  have hd : dist a b ≤ dist x y := by
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    change dist (a i) (a i + centeredCircleLift (y i - x i)) ≤ dist x y
    rw [Real.dist_eq, sub_add_cancel_left, abs_neg, ← norm_eq_abs_centeredCircleLift, ← dist_eq_norm]
    exact (dist_le_pi_dist y x i).trans_eq (dist_comm y x)
  have heA : realPeriodicTorusLift F x = F a := by
    rw [← ha]
    exact realPeriodicTorusLift_coe F hF a
  have heB : realPeriodicTorusLift F y = F b := by
    rw [← hb]
    exact realPeriodicTorusLift_coe F hF b
  rw [heA, heB]
  exact (hL.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left hd L.coe_nonneg)

omit [Fintype D] in
theorem realPeriodicTorusLift_range (F : (D → ℝ) → ℝ) {B : ℝ}
    (hB : ∀ x, 0 ≤ F x ∧ F x ≤ B) (x : D → UnitAddCircle) :
    0 ≤ realPeriodicTorusLift F x ∧ realPeriodicTorusLift F x ≤ B := by
  exact hB _

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_real_quarter_torus_extension {D : Type*} [Fintype D]
    (F : (D → ℝ) → ℝ) (L : ℝ≥0) (hL : LipschitzWith L F)
    (a b : ℝ) (hab : a ≤ b) (hF : ∀ v, F v ∈ Set.Icc a b) :
    ∃ g : (D → AddCircle (1 : ℝ)) → ℝ,
      LipschitzWith L g ∧ (∀ z, g z ∈ Set.Icc a b) ∧
        ∀ v : D → ℝ, (∀ i, |v i| ≤ 1 / 4) → g (fun i => (v i : AddCircle (1 : ℝ))) = F v := by
  let Q : Set (D → AddCircle (1 : ℝ)) := {z | ∀ i, ‖z i‖ ≤ 1 / 4}
  have hlocal : LipschitzOnWith L (fun z => F (centeredTorusLift z)) Q := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hdist : dist (centeredTorusLift x) (centeredTorusLift y) ≤ dist x y := by
      simpa only [NNReal.coe_one, one_mul] using centeredTorusLift_lipschitzOn.dist_le_mul x hx y hy
    exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdist L.coe_nonneg)
  obtain ⟨g, hg, heq, hgb⟩ := exists_real_lipschitz_extension_interval
    (fun z => F (centeredTorusLift z)) Q L hlocal a b hab (fun z _ => hF _)
  refine ⟨g, hg, hgb, ?_⟩
  intro v hv
  have hvQ : (fun i => (v i : AddCircle (1 : ℝ))) ∈ Q := by
    intro i
    rw [norm_eq_abs_centeredCircleLift, centeredCircleLift_coe (hv i)]
    exact hv i
  rw [← heq hvQ]
  apply congrArg F
  funext i
  exact centeredCircleLift_coe (hv i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformCommutingCircleDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier

open scoped NNReal

variable {X α : Type*} [PseudoMetricSpace X]

noncomputable def iteratedCircleSmooth (N : ℕ) (A : α → IsometricCircleAction X) :
    List α → (X → ℂ) → X → ℂ
  | [], f => f
  | i :: is, f => (A i).smooth N (iteratedCircleSmooth N A is f)

theorem iteratedCircleSmooth_lipschitz {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) : LipschitzWith L (iteratedCircleSmooth N A is f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).smooth_lipschitz hN ih

theorem iteratedCircleSmooth_norm_le {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0} {B : ℝ}
    (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ B) :
    ∀ x, ‖iteratedCircleSmooth N A is f x‖ ≤ B := by
  induction is with
  | nil => exact hb
  | cons i is ih => exact (A i).smooth_norm_le hN (iteratedCircleSmooth_lipschitz hN A is hf).continuous ih

theorem iteratedCircleSmooth_error {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0} {ε : ℝ}
    (hf : LipschitzWith L f)
    (hstep : ∀ i ∈ is, ∀ g : X → ℂ, LipschitzWith L g → ∀ x,
      ‖(A i).smooth N g x - g x‖ ≤ ε) (x : X) :
    ‖iteratedCircleSmooth N A is f x - f x‖ ≤ is.length * ε := by
  induction is with
  | nil => simp [iteratedCircleSmooth]
  | cons i is ih =>
    have ht := ih (fun j hj => hstep j (List.mem_cons_of_mem i hj))
    have hs := hstep i (List.mem_cons_self) (iteratedCircleSmooth N A is f)
      (iteratedCircleSmooth_lipschitz hN A is hf) x
    change ‖(A i).smooth N (iteratedCircleSmooth N A is f) x - f x‖ ≤ _
    calc
      _ ≤ ‖(A i).smooth N (iteratedCircleSmooth N A is f) x - iteratedCircleSmooth N A is f x‖ +
          ‖iteratedCircleSmooth N A is f x - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε + is.length * ε := add_le_add hs ht
      _ = (i :: is).length * ε := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

theorem iteratedCircleSmooth_orbit_error {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L D : ℝ≥0}
    (hf : LipschitzWith L f) {η : ℝ} (hη : 0 < η)
    (horbit : ∀ i ∈ is, ∀ (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖) (x : X) :
    ‖iteratedCircleSmooth N A is f x - f x‖ ≤
      is.length * ((L : ℝ) * D * (η + 1 / (8 * N * η ^ 2))) := by
  apply iteratedCircleSmooth_error hN A is hf
  intro i hi g hg y
  apply (A i).smooth_error hN hg.continuous (mul_nonneg L.coe_nonneg D.coe_nonneg) hη
  intro t z
  rw [← dist_eq_norm]
  calc
    dist (g ((A i).act t z)) (g z) ≤ L * dist ((A i).act t z) z := hg.dist_le_mul _ _
    _ ≤ L * (D * ‖t‖) := mul_le_mul_of_nonneg_left (horbit i hi t z) L.coe_nonneg
    _ = (L : ℝ) * D * ‖t‖ := by ring

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped NNReal

variable {X α : Type*} [PseudoMetricSpace X]

noncomputable def iteratedCircleComponent (N : ℕ) (A : α → IsometricCircleAction X) :
    (is : List α) → (Fin is.length → ℤ) → (X → ℂ) → X → ℂ
  | [], _, f => f
  | i :: is, k, f => (A i).component N (k 0)
      (iteratedCircleComponent N A is (fun j => k j.succ) f)

theorem iteratedCircleComponent_lipschitz {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    {f : X → ℂ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    LipschitzWith L (iteratedCircleComponent N A is k f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).component_lipschitz hN (k 0) (ih (fun j => k j.succ))

theorem iteratedCircleComponent_norm_le {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    {f : X → ℂ} {B : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ B) :
    ∀ x, ‖iteratedCircleComponent N A is k f x‖ ≤ B := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).component_norm_le hN (k 0) (ih (fun j => k j.succ))

theorem iteratedCircleComponent_character (N : ℕ)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    (hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j)) (f : X → ℂ)
    (j : Fin is.length) : ∀ (t : Circle) x,
    iteratedCircleComponent N A is k f ((A (is.get j)).act t x) =
      character ((-k j) • t) * iteratedCircleComponent N A is k f x := by
  induction is with
  | nil => exact Fin.elim0 j
  | cons i is ih =>
    have ht : ∀ a ∈ is, ∀ b ∈ is, (A a).Commutes (A b) :=
      fun a ha b hb => hcomm a (List.mem_cons_of_mem i ha) b (List.mem_cons_of_mem i hb)
    refine Fin.cases ?_ (fun q => ?_) j
    · exact (A i).component_character N (k 0) (iteratedCircleComponent N A is (fun q => k q.succ) f)
    · have hm : is.get q ∈ is := List.get_mem is q
      exact (A i).component_preserves_character (A (is.get q))
        (hcomm i (List.mem_cons_self) (is.get q) (List.mem_cons_of_mem i hm))
        N (k 0) (-(k q.succ)) (ih (fun r => k r.succ) ht q)

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

abbrev FejerChoice (N : ℕ) := ↥(fejerFrequencies N)

theorem sum_fin_tuple_cons {β : Type*} [Fintype β] (n : ℕ) (f : (Fin (n + 1) → β) → ℂ) :
    ∑ k, f k = ∑ b : β, ∑ k : Fin n → β, f (Fin.cons b k) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => β)).sum_comp f]
  exact Fintype.sum_prod_type _

variable {X α : Type*} [PseudoMetricSpace X]

theorem iteratedCircleSmooth_eq_sum {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) {f : X → ℂ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x : X) :
    iteratedCircleSmooth N A is f x =
      ∑ k : Fin is.length → FejerChoice N,
        iteratedCircleComponent N A is (fun j => (k j : ℤ)) f x := by
  classical
  induction is generalizing x with
  | nil => simp [iteratedCircleSmooth, iteratedCircleComponent]
  | cons i is ih =>
    have ht : iteratedCircleSmooth N A is f = fun y =>
        ∑ k : Fin is.length → FejerChoice N,
          iteratedCircleComponent N A is (fun j => (k j : ℤ)) f y := funext ih
    change (A i).smooth N (iteratedCircleSmooth N A is f) x = _
    rw [ht, (A i).smooth_eq_sum]
    apply Eq.trans ?_ (sum_fin_tuple_cons is.length (fun k : Fin (is.length + 1) → FejerChoice N =>
      iteratedCircleComponent N A (i :: is) (fun j => (k j : ℤ)) f x)).symm
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro b _
    rw [(A i).component_sum N (b : ℤ) Finset.univ
      (fun k : Fin is.length → FejerChoice N =>
        iteratedCircleComponent N A is (fun j => (k j : ℤ)) f)
      (fun k _ => (iteratedCircleComponent_lipschitz hN A is (fun j => (k j : ℤ)) hf).continuous) x]
    apply Finset.sum_congr rfl
    intro k _
    rfl

theorem card_fejerChoices (N d : ℕ) :
    Fintype.card (Fin d → FejerChoice N) ≤ N ^ (2 * d) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  apply (Nat.pow_le_pow_left (card_fejerFrequencies_le N) d).trans_eq
  rw [pow_mul]

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier
open MeasureTheory
open scoped NNReal

variable {X α : Type*} [PseudoMetricSpace X]

namespace IsometricCircleAction

theorem component_sub (A : IsometricCircleAction X) (N : ℕ) (h : ℤ)
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) (x : X) :
    A.component N h (fun y => f y - g y) x =
      A.component N h f x - A.component N h g x := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  change (fejerCoefficient N h : ℂ) *
    (∫ t : Circle, character ((-(-h)) • t) * (f (t +ᵥ x) - g (t +ᵥ x)) ∂circleHaar) = _
  simp_rw [mul_sub]
  rw [integral_sub (integrable_circleFourierComponent (-h) hf x)
    (integrable_circleFourierComponent (-h) hg x)]
  exact mul_sub _ _ _

theorem component_norm_sub_le (A : IsometricCircleAction X) {N : ℕ} (hN : 0 < N)
    (h : ℤ) {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (hfg : ∀ x, ‖f x - g x‖ ≤ ε) (x : X) :
    ‖A.component N h f x - A.component N h g x‖ ≤ ε := by
  rw [← A.component_sub N h hf hg x]
  let := A.toAddAction
  change ‖(fejerCoefficient N h : ℂ) *
    circleFourierComponent (-h) (fun y => f y - g y) x‖ ≤ ε
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (fejerCoefficient_nonneg N h)]
  exact (mul_le_mul (fejerCoefficient_le_one hN h)
    (norm_circleFourierComponent_le (-h) _ hfg x) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _)

end IsometricCircleAction

theorem iteratedCircleComponent_norm_sub_le {N : ℕ} (hN : 0 < N)
    (A : α → IsometricCircleAction X) (is : List α) (k : Fin is.length → ℤ)
    {f g : X → ℂ} {K H : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith H g)
    {ε : ℝ} (hfg : ∀ x, ‖f x - g x‖ ≤ ε) (x : X) :
    ‖iteratedCircleComponent N A is k f x - iteratedCircleComponent N A is k g x‖ ≤ ε := by
  induction is generalizing x with
  | nil => exact hfg x
  | cons i is ih =>
    apply (A i).component_norm_sub_le hN (k 0)
      (iteratedCircleComponent_lipschitz hN A is (fun j => k j.succ) hf).continuous
      (iteratedCircleComponent_lipschitz hN A is (fun j => k j.succ) hg).continuous
    intro y
    exact ih (fun j => k j.succ) y

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X α : Type*} [PseudoMetricSpace X]

theorem iteratedCircleComponent_equivariant (N : ℕ) (A : α → IsometricCircleAction X)
    (is : List α) (k : Fin is.length → ℤ) (g : X → X) (z : ℂ)
    (hg : ∀ i ∈ is, ∀ t x, (A i).act t (g x) = g ((A i).act t x))
    {f : X → ℂ} (hf : ∀ x, f (g x) = z * f x) :
    ∀ x, iteratedCircleComponent N A is k f (g x) = z * iteratedCircleComponent N A is k f x := by
  induction is with
  | nil => exact hf
  | cons i is ih =>
    exact (A i).component_equivariant N (k 0) g z (hg i List.mem_cons_self)
      (ih (fun j => k j.succ) (fun a ha => hg a (List.mem_cons_of_mem i ha)))

theorem exists_controlled_finite_circle_decomposition
    (A : α → IsometricCircleAction X) (is : List α)
    (hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j))
    (f : X → ℂ) (L B D : ℝ≥0) (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ B)
    (horbit : ∀ i ∈ is, ∀ (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hd : (is.length : ℝ) ≤ p)
    (hLp : (L : ℝ) ≤ Real.exp p) (hDp : (D : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4) ∧
      (Fintype.card (Fin is.length → FejerChoice N) : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ k : Fin is.length → FejerChoice N,
        (∀ j, (|(k j : ℤ)| : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
        LipschitzWith L (iteratedCircleComponent N A is (fun j => (k j : ℤ)) f) ∧
        (∀ x, ‖iteratedCircleComponent N A is (fun j => (k j : ℤ)) f x‖ ≤ B) ∧
        ∀ (j : Fin is.length) (t : Circle) x,
          iteratedCircleComponent N A is (fun r => (k r : ℤ)) f ((A (is.get j)).act t x) =
            character ((-(k j : ℤ)) • t) *
              iteratedCircleComponent N A is (fun r => (k r : ℤ)) f x) ∧
      ∀ x, ‖(∑ k : Fin is.length → FejerChoice N,
        iteratedCircleComponent N A is (fun j => (k j : ℤ)) f x) - f x‖ ≤ δ := by
  let O : ℝ := (L : ℝ) * D
  have hO : 0 ≤ O := mul_nonneg L.coe_nonneg D.coe_nonneg
  let ε := δ / (is.length + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hOp : O ≤ Real.exp (2 * p) := by
    calc
      O ≤ Real.exp p * Real.exp p := mul_le_mul hLp hDp D.coe_nonneg (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hεp : ε⁻¹ ≤ Real.exp (2 * p) := by
    have hlen : (is.length : ℝ) + 1 ≤ Real.exp p :=
      (by linarith : (is.length : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
    calc
      ε⁻¹ = ((is.length : ℝ) + 1) * δ⁻¹ := by dsimp [ε]; rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hlen hδp (inv_nonneg.mpr hδ.le) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨N, hN, hcut, hNb⟩ := exists_fejer_cutoff hO hε
  have hNe : (N : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4) :=
    hNb.trans (fejer_cutoff_bound (by linarith : 0 ≤ 2 * p) hO hε hOp hεp)
  refine ⟨N, hN, hNe, ?_, ?_, ?_⟩
  · apply (Nat.cast_le.mpr (card_fejerChoices N is.length)).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg N) hNe _).trans
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num)) (by positivity))
  · intro k
    refine ⟨?_, iteratedCircleComponent_lipschitz hN A is _ hf,
      iteratedCircleComponent_norm_le hN A is _ hb, ?_⟩
    · intro j
      have hk : (|(k j : ℤ)| : ℝ) < N := by
        exact_mod_cast abs_lt_of_mem_fejerFrequencies (k j).property
      exact hk.le.trans hNe
    · exact fun j => iteratedCircleComponent_character N A is _ hcomm f j
  · intro x
    rw [← iteratedCircleSmooth_eq_sum hN A is hf x]
    have hstep : ∀ i ∈ is, ∀ g : X → ℂ, LipschitzWith L g → ∀ y,
        ‖(A i).smooth N g y - g y‖ ≤ ε := by
      intro i hi g hg y
      have hη : 0 < ε / (2 * (O + 1)) := by positivity
      apply ((A i).smooth_error hN hg.continuous hO hη ?_ y).trans
        (fejer_error_le_of_cutoff hO hε hN hcut)
      intro t z
      rw [← dist_eq_norm]
      exact (hg.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (horbit i hi t z) L.coe_nonneg).trans_eq
        (by dsimp [O]; ring))
    apply (iteratedCircleSmooth_error hN A is hf hstep x).trans
    change (is.length : ℝ) * (δ / (is.length + 1)) ≤ δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

theorem exists_controlled_commuting_circle_decomposition
    (A : ι → IsometricCircleAction X) (hcomm : ∀ i j, (A i).Commutes (A j))
    (f : X → ℂ) (L B D : ℝ≥0) (hf : LipschitzWith L f) (hb : ∀ x, ‖f x‖ ≤ B)
    (horbit : ∀ i (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hLp : (L : ℝ) ≤ Real.exp p) (hDp : (D : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (ν : J → ι → ℤ) (v : J → X → ℂ),
      (Fintype.card J : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ j i, (|ν j i| : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
      (∀ j, LipschitzWith L (v j) ∧ (∀ x, ‖v j x‖ ≤ B)) ∧
      (∀ j i (t : Circle) x, v j ((A i).act t x) = character (ν j i • t) * v j x) ∧
      (∀ (g : X → X) (z : ℂ),
        (∀ i t x, (A i).act t (g x) = g ((A i).act t x)) →
        (∀ x, f (g x) = z * f x) → ∀ j x, v j (g x) = z * v j x) ∧
      ∀ x, ‖(∑ j, v j x) - f x‖ ≤ δ := by
  classical
  let is := (Finset.univ : Finset ι).toList
  have hd' : (is.length : ℝ) ≤ p := by simpa [is] using hd
  obtain ⟨N, _, _, hcard, hprops, herr⟩ := exists_controlled_finite_circle_decomposition A is
    (fun i _ j _ => hcomm i j) f L B D hf hb (fun i _ => horbit i)
    δ p hδ hp hd' hLp hDp hδp
  have hcover : ∀ i : ι, ∃ r : Fin is.length, is.get r = i := by
    intro i
    apply List.mem_iff_get.mp
    simp [is]
  choose index hindex using hcover
  let J := Fin is.length → FejerChoice N
  let ν : J → ι → ℤ := fun k i => -(k (index i) : ℤ)
  let v : J → X → ℂ := fun k => iteratedCircleComponent N A is (fun r => (k r : ℤ)) f
  refine ⟨J, inferInstance, ν, v, hcard, ?_, ?_, ?_, ?_, herr⟩
  · intro k i
    simpa only [ν, Int.cast_neg, abs_neg] using (hprops k).1 (index i)
  · intro k
    exact ⟨(hprops k).2.1, (hprops k).2.2.1⟩
  · intro k i t x
    have hi := (hprops k).2.2.2 (index i) t x
    rw [hindex i] at hi
    exact hi
  · intro g z hg hf k x
    exact iteratedCircleComponent_equivariant N A is (fun r => (k r : ℤ))
      g z (fun i _ => hg i) hf x

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

theorem exists_uniform_controlled_commuting_circle_operators
    (A : ι → IsometricCircleAction X) (hcomm : ∀ i j, (A i).Commutes (A j))
    (D : ℝ≥0)
    (horbit : ∀ i (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hDp : (D : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (ν : J → ι → ℤ) (V : J → (X → ℂ) → X → ℂ),
      (Fintype.card J : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ j i, (|ν j i| : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
      (∀ j (f g : X → ℂ) (K H : ℝ≥0), LipschitzWith K f → LipschitzWith H g →
        ∀ ε : ℝ, (∀ x, ‖f x - g x‖ ≤ ε) → ∀ x, ‖V j f x - V j g x‖ ≤ ε) ∧
      ∀ (f : X → ℂ) (L B : ℝ≥0), LipschitzWith L f → (∀ x, ‖f x‖ ≤ B) →
        (L : ℝ) ≤ Real.exp p →
          (∀ j, LipschitzWith L (V j f) ∧ (∀ x, ‖V j f x‖ ≤ B)) ∧
          (∀ j i (t : Circle) x, V j f ((A i).act t x) = character (ν j i • t) * V j f x) ∧
          (∀ (g : X → X) (z : ℂ),
            (∀ i t x, (A i).act t (g x) = g ((A i).act t x)) →
            (∀ x, f (g x) = z * f x) → ∀ j x, V j f (g x) = z * V j f x) ∧
          ∀ x, ‖(∑ j, V j f x) - f x‖ ≤ δ := by
  classical
  let is := (Finset.univ : Finset ι).toList
  have hd' : (is.length : ℝ) ≤ p := by simpa [is] using hd
  let O : ℝ := Real.exp p * D
  have hO : 0 ≤ O := mul_nonneg (Real.exp_nonneg _) D.coe_nonneg
  let ε := δ / (is.length + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hOp : O ≤ Real.exp (2 * p) := by
    calc
      O ≤ Real.exp p * Real.exp p := mul_le_mul_of_nonneg_left hDp (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hεp : ε⁻¹ ≤ Real.exp (2 * p) := by
    have hlen : (is.length : ℝ) + 1 ≤ Real.exp p :=
      (by linarith : (is.length : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
    calc
      ε⁻¹ = ((is.length : ℝ) + 1) * δ⁻¹ := by dsimp [ε]; rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp p * Real.exp p :=
        mul_le_mul hlen hδp (inv_nonneg.mpr hδ.le) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨N, hN, hcut, hNb⟩ := exists_fejer_cutoff hO hε
  have hNe : (N : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4) :=
    hNb.trans (fejer_cutoff_bound (by linarith : 0 ≤ 2 * p) hO hε hOp hεp)
  have hcard : (Fintype.card (Fin is.length → FejerChoice N) : ℝ) ≤
      Real.exp (2 * p * (2 * p + 2) ^ 4) := by
    apply (Nat.cast_le.mpr (card_fejerChoices N is.length)).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg N) hNe _).trans
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd' (by norm_num)) (by positivity))
  have hcover : ∀ i : ι, ∃ r : Fin is.length, is.get r = i := by
    intro i
    apply List.mem_iff_get.mp
    simp [is]
  choose index hindex using hcover
  let J := Fin is.length → FejerChoice N
  let ν : J → ι → ℤ := fun k i => -(k (index i) : ℤ)
  let V : J → (X → ℂ) → X → ℂ := fun k f =>
    iteratedCircleComponent N A is (fun r => (k r : ℤ)) f
  refine ⟨J, inferInstance, ν, V, hcard, ?_, ?_, ?_⟩
  · intro k i
    have hk : (|(k (index i) : ℤ)| : ℝ) < N := by
      exact_mod_cast abs_lt_of_mem_fejerFrequencies (k (index i)).property
    simpa only [ν, Int.cast_neg, abs_neg] using hk.le.trans hNe
  · intro k f g K H hf hg ε hfg x
    exact iteratedCircleComponent_norm_sub_le hN A is (fun r => (k r : ℤ)) hf hg hfg x
  · intro f L B hf hb hLp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      exact ⟨iteratedCircleComponent_lipschitz hN A is _ hf,
        iteratedCircleComponent_norm_le hN A is _ hb⟩
    · intro k i t x
      have hi := iteratedCircleComponent_character N A is (fun r => (k r : ℤ))
        (fun a _ b _ => hcomm a b) f (index i) t x
      rw [hindex i] at hi
      exact hi
    · intro g z hg hfz k x
      exact iteratedCircleComponent_equivariant N A is (fun r => (k r : ℤ))
        g z (fun i _ => hg i) hfz x
    · intro x
      change ‖(∑ k : Fin is.length → FejerChoice N,
        iteratedCircleComponent N A is (fun r => (k r : ℤ)) f x) - f x‖ ≤ δ
      rw [← iteratedCircleSmooth_eq_sum hN A is hf x]
      have hstep : ∀ i ∈ is, ∀ g : X → ℂ, LipschitzWith L g → ∀ y,
          ‖(A i).smooth N g y - g y‖ ≤ ε := by
        intro i _ g hg y
        have hη : 0 < ε / (2 * (O + 1)) := by positivity
        apply ((A i).smooth_error hN hg.continuous hO hη ?_ y).trans
          (fejer_error_le_of_cutoff hO hε hN hcut)
        intro t z
        rw [← dist_eq_norm]
        calc
          dist (g ((A i).act t z)) (g z) ≤ L * dist ((A i).act t z) z := hg.dist_le_mul _ _
          _ ≤ L * (D * ‖t‖) := mul_le_mul_of_nonneg_left (horbit i t z) L.coe_nonneg
          _ ≤ Real.exp p * (D * ‖t‖) :=
            mul_le_mul_of_nonneg_right hLp (mul_nonneg D.coe_nonneg (norm_nonneg _))
          _ = O * ‖t‖ := by dsimp [O]; ring
      apply (iteratedCircleSmooth_error hN A is hf hstep x).trans
      change (is.length : ℝ) * (δ / (is.length + 1)) ≤ δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

theorem exists_uniform_controlled_commuting_circle_decomposition
    (A : ι → IsometricCircleAction X) (hcomm : ∀ i j, (A i).Commutes (A j))
    (D : ℝ≥0)
    (horbit : ∀ i (t : Circle) x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hDp : (D : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ ν : J → ι → ℤ,
      (Fintype.card J : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ j i, (|ν j i| : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
      ∀ (f : X → ℂ) (L B : ℝ≥0), LipschitzWith L f → (∀ x, ‖f x‖ ≤ B) →
        (L : ℝ) ≤ Real.exp p → ∃ v : J → X → ℂ,
          (∀ j, LipschitzWith L (v j) ∧ (∀ x, ‖v j x‖ ≤ B)) ∧
          (∀ j i (t : Circle) x, v j ((A i).act t x) = character (ν j i • t) * v j x) ∧
          (∀ (g : X → X) (z : ℂ),
            (∀ i t x, (A i).act t (g x) = g ((A i).act t x)) →
            (∀ x, f (g x) = z * f x) → ∀ j x, v j (g x) = z * v j x) ∧
          ∀ x, ‖(∑ j, v j x) - f x‖ ≤ δ := by
  classical
  let is := (Finset.univ : Finset ι).toList
  have hd' : (is.length : ℝ) ≤ p := by simpa [is] using hd
  let O : ℝ := Real.exp p * D
  have hO : 0 ≤ O := mul_nonneg (Real.exp_nonneg _) D.coe_nonneg
  let ε := δ / (is.length + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hOp : O ≤ Real.exp (2 * p) := by
    calc
      O ≤ Real.exp p * Real.exp p := mul_le_mul_of_nonneg_left hDp (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hεp : ε⁻¹ ≤ Real.exp (2 * p) := by
    have hlen : (is.length : ℝ) + 1 ≤ Real.exp p :=
      (by linarith : (is.length : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
    calc
      ε⁻¹ = ((is.length : ℝ) + 1) * δ⁻¹ := by dsimp [ε]; rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp p * Real.exp p :=
        mul_le_mul hlen hδp (inv_nonneg.mpr hδ.le) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨N, hN, hcut, hNb⟩ := exists_fejer_cutoff hO hε
  have hNe : (N : ℝ) ≤ Real.exp ((2 * p + 2) ^ 4) :=
    hNb.trans (fejer_cutoff_bound (by linarith : 0 ≤ 2 * p) hO hε hOp hεp)
  have hcard : (Fintype.card (Fin is.length → FejerChoice N) : ℝ) ≤
      Real.exp (2 * p * (2 * p + 2) ^ 4) := by
    apply (Nat.cast_le.mpr (card_fejerChoices N is.length)).trans
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg N) hNe _).trans
    rw [← Real.exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd' (by norm_num)) (by positivity))
  have hcover : ∀ i : ι, ∃ r : Fin is.length, is.get r = i := by
    intro i
    apply List.mem_iff_get.mp
    simp [is]
  choose index hindex using hcover
  let J := Fin is.length → FejerChoice N
  let ν : J → ι → ℤ := fun k i => -(k (index i) : ℤ)
  refine ⟨J, inferInstance, ν, hcard, ?_, ?_⟩
  · intro k i
    have hk : (|(k (index i) : ℤ)| : ℝ) < N := by
      exact_mod_cast abs_lt_of_mem_fejerFrequencies (k (index i)).property
    simpa only [ν, Int.cast_neg, abs_neg] using hk.le.trans hNe
  · intro f L B hf hb hLp
    let v : J → X → ℂ := fun k => iteratedCircleComponent N A is (fun r => (k r : ℤ)) f
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · intro k
      exact ⟨iteratedCircleComponent_lipschitz hN A is _ hf,
        iteratedCircleComponent_norm_le hN A is _ hb⟩
    · intro k i t x
      have hi := iteratedCircleComponent_character N A is (fun r => (k r : ℤ))
        (fun a _ b _ => hcomm a b) f (index i) t x
      rw [hindex i] at hi
      exact hi
    · intro g z hg hfz k x
      exact iteratedCircleComponent_equivariant N A is (fun r => (k r : ℤ))
        g z (fun i _ => hg i) hfz x
    · intro x
      change ‖(∑ k : Fin is.length → FejerChoice N,
        iteratedCircleComponent N A is (fun r => (k r : ℤ)) f x) - f x‖ ≤ δ
      rw [← iteratedCircleSmooth_eq_sum hN A is hf x]
      have hstep : ∀ i ∈ is, ∀ g : X → ℂ, LipschitzWith L g → ∀ y,
          ‖(A i).smooth N g y - g y‖ ≤ ε := by
        intro i _ g hg y
        have hη : 0 < ε / (2 * (O + 1)) := by positivity
        apply ((A i).smooth_error hN hg.continuous hO hη ?_ y).trans
          (fejer_error_le_of_cutoff hO hε hN hcut)
        intro t z
        rw [← dist_eq_norm]
        calc
          dist (g ((A i).act t z)) (g z) ≤ L * dist ((A i).act t z) z := hg.dist_le_mul _ _
          _ ≤ L * (D * ‖t‖) := mul_le_mul_of_nonneg_left (horbit i t z) L.coe_nonneg
          _ ≤ Real.exp p * (D * ‖t‖) :=
            mul_le_mul_of_nonneg_right hLp (mul_nonneg D.coe_nonneg (norm_nonneg _))
          _ = O * ‖t‖ := by dsimp [O]; ring
      apply (iteratedCircleSmooth_error hN A is hf hstep x).trans
      change (is.length : ℝ) * (δ / (is.length + 1)) ≤ δ
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

end Erdos3.CircleFourier

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CoverBasisResidues
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [AddCommGroup E] [Module ℝ E] (Γ : AddSubgroup E)

noncomputable def coverLatticePoint (d : ℕ) (hd : 0 < d) :
    Γ →+ (quotientIntegerCover Γ d).ker where
  toFun x := ⟨QuotientAddGroup.mk' Γ ((d : ℝ)⁻¹ • x.val), by
    change quotientIntegerCover Γ d (QuotientAddGroup.mk' Γ _) = 0
    rw [quotientIntegerCover_mk, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hd.ne'), one_smul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr x.property⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; simp [smul_add]

theorem coverLatticePoint_val (d : ℕ) (hd : 0 < d) (x : Γ) :
    (coverLatticePoint Γ d hd x).val =
      QuotientAddGroup.mk' Γ ((d : ℝ)⁻¹ • x.val) := rfl

theorem coverLatticePoint_surjective (d : ℕ) (hd : 0 < d) :
    Function.Surjective (coverLatticePoint Γ d hd) := by
  intro y
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective Γ y.val
  have hxΓ : (d : ℝ) • x ∈ Γ := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' Γ ((d : ℝ) • x) = 0
    rw [← quotientIntegerCover_mk, hx]
    exact y.property
  refine ⟨⟨(d : ℝ) • x, hxΓ⟩, ?_⟩
  apply Subtype.ext
  rw [coverLatticePoint_val, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hd.ne'), one_smul]
  exact hx

theorem coverLatticePoint_ker (d : ℕ) (hd : 0 < d) :
    (coverLatticePoint Γ d hd).ker = (nsmulAddMonoidHom (α := Γ) d).range := by
  ext x
  constructor
  · intro hx
    have he : QuotientAddGroup.mk' Γ ((d : ℝ)⁻¹ • x.val) = 0 :=
      congrArg Subtype.val hx
    have hΓ := (QuotientAddGroup.eq_zero_iff _).mp he
    refine ⟨⟨(d : ℝ)⁻¹ • x.val, hΓ⟩, ?_⟩
    apply Subtype.ext
    change d • ((d : ℝ)⁻¹ • x.val) = x.val
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hd.ne'), one_smul]
  · rintro ⟨y, rfl⟩
    change coverLatticePoint Γ d hd (d • y) = 0
    apply Subtype.ext
    rw [coverLatticePoint_val]
    change QuotientAddGroup.mk' Γ ((d : ℝ)⁻¹ • (d • y.val)) = 0
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hd.ne'), one_smul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr y.property

abbrev CoverLatticeResidue (d : ℕ) := Γ ⧸ (nsmulAddMonoidHom (α := Γ) d).range

noncomputable def coverLatticeResidueEquiv (d : ℕ) (hd : 0 < d) :
    CoverLatticeResidue Γ d ≃+ (quotientIntegerCover Γ d).ker :=
  (QuotientAddGroup.quotientAddEquivOfEq (coverLatticePoint_ker Γ d hd)).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (coverLatticePoint Γ d hd)
      (coverLatticePoint_surjective Γ d hd))

theorem coverLatticeResidueEquiv_mk (d : ℕ) (hd : 0 < d) (x : Γ) :
    coverLatticeResidueEquiv Γ d hd (QuotientAddGroup.mk' _ x) =
      coverLatticePoint Γ d hd x := rfl

end Erdos3

end

section

namespace Erdos3

open Module

variable {E I : Type*} [AddCommGroup E] [Module ℝ E] [Fintype I]
variable (Γ : AddSubgroup E) (b : Basis I ℤ Γ)

noncomputable def latticeBasisResidue (d : ℕ) : Γ →+ (I → ZMod d) :=
  (integerResidueMap I d).toAddMonoidHom.comp b.equivFun.toAddMonoidHom

omit [Module ℝ E] in
theorem latticeBasisResidue_surjective (d : ℕ) :
    Function.Surjective (latticeBasisResidue Γ b d) :=
  (integerResidueMap_surjective I d).comp b.equivFun.surjective

omit [Module ℝ E] in
theorem latticeBasisResidue_ker (d : ℕ) :
    (latticeBasisResidue Γ b d).ker = (nsmulAddMonoidHom (α := Γ) d).range := by
  ext x
  constructor
  · intro hx
    have hz : b.equivFun x ∈ integerScalarLattice I (d : ℤ) := by
      rw [← integerResidueMap_ker]
      exact hx
    obtain ⟨z, hz⟩ := (integerScalarLattice_mem _ _).mp hz
    refine ⟨b.equivFun.symm z, ?_⟩
    apply b.equivFun.injective
    change b.equivFun (d • b.equivFun.symm z) = b.equivFun x
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    simpa only [natCast_zsmul] using hz
  · rintro ⟨y, rfl⟩
    change integerResidueMap I d (b.equivFun (d • y)) = 0
    have hz : b.equivFun (d • y) ∈ integerScalarLattice I (d : ℤ) := by
      apply (integerScalarLattice_mem _ _).mpr
      exact ⟨b.equivFun y, by simp only [map_nsmul, natCast_zsmul]⟩
    rw [← integerResidueMap_ker] at hz
    exact hz

noncomputable def coverLatticeBasisEquiv (d : ℕ) :
    CoverLatticeResidue Γ d ≃+ (I → ZMod d) :=
  (QuotientAddGroup.quotientAddEquivOfEq (latticeBasisResidue_ker Γ b d)).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (latticeBasisResidue Γ b d)
      (latticeBasisResidue_surjective Γ b d))

omit [Module ℝ E] in
theorem coverLatticeBasisEquiv_mk (d : ℕ) (x : Γ) :
    coverLatticeBasisEquiv Γ b d (QuotientAddGroup.mk' _ x) =
      latticeBasisResidue Γ b d x := rfl

noncomputable def coverKernelBasisEquiv (d : ℕ) (hd : 0 < d) :
    (I → ZMod d) ≃+ (quotientIntegerCover Γ d).ker :=
  (coverLatticeBasisEquiv Γ b d).symm.trans (coverLatticeResidueEquiv Γ d hd)

theorem coverKernelBasisEquiv_residue (d : ℕ) (hd : 0 < d) (x : Γ) :
    coverKernelBasisEquiv Γ b d hd (latticeBasisResidue Γ b d x) =
      coverLatticePoint Γ d hd x := by
  rw [← coverLatticeBasisEquiv_mk]
  simp only [coverKernelBasisEquiv, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  exact coverLatticeResidueEquiv_mk Γ d hd x

include b in
theorem coverKernel_card (d : ℕ) (hd : 0 < d) :
    Nat.card (quotientIntegerCover Γ d).ker = d ^ Fintype.card I := by
  calc
    _ = Nat.card (I → ZMod d) := Nat.card_congr (coverKernelBasisEquiv Γ b d hd).symm.toEquiv
    _ = (Nat.card (ZMod d)) ^ Nat.card I := Nat.card_fun
    _ = _ := by rw [Nat.card_zmod, Nat.card_eq_fintype_card]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeCoverMeasure
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

theorem latticeQuotient_compact : CompactSpace (E ⧸ Λ.toAddSubgroup) := by
  have hc := IsZLattice.isCompact_range_of_periodic Λ
    (QuotientAddGroup.mk' Λ.toAddSubgroup) QuotientAddGroup.continuous_mk (by
      intro x z hz
      have hz0 : QuotientAddGroup.mk' Λ.toAddSubgroup z = 0 :=
        (QuotientAddGroup.eq_zero_iff z).mpr hz
      rw [map_add, hz0, add_zero])
  rw [Set.range_eq_univ.mpr (QuotientAddGroup.mk'_surjective _)] at hc
  exact ⟨hc⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem latticeCover_measurePreserving
    (μ : Measure (E ⧸ Λ.toAddSubgroup)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (d : ℕ) (hd : 0 < d) :
    MeasurePreserving (quotientIntegerCover Λ.toAddSubgroup d) μ μ := by
  let : IsClosed (Λ.toAddSubgroup : Set E) := AddSubgroup.isClosed_of_discreteTopology
  let : CompactSpace (E ⧸ Λ.toAddSubgroup) := latticeQuotient_compact Λ
  let : BorelSpace (E ⧸ Λ.toAddSubgroup) := QuotientAddGroup.borelSpace
  let : μ.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := μ) Set.univ isCompact_univ (by simp) }
  exact AddMonoidHom.measurePreserving
    (quotientIntegerCover_continuous Λ.toAddSubgroup d)
    (quotientIntegerCover_surjective Λ.toAddSubgroup d hd) rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.WordTruncationBracket
noncomputable section
namespace OAI

section

namespace Erdos3

variable {X : Type*}

theorem wordTruncation_eq_zero_iff (s : ℕ) (p : WordPolynomial X) :
    wordTruncation s p = 0 ↔ ∀ w, w.length ≤ s → p.coeff w = 0 := by
  simpa using wordTruncation_eq_iff s p 0

theorem wordTruncation_succ_mul_eq_zero (s : ℕ) (p q : WordPolynomial X)
    (h : wordTruncation s p = 0 ∨ wordTruncation s q = 0) :
    wordTruncation (s + 1) (p * q) = 0 := by
  classical
  apply (wordTruncation_eq_zero_iff _ _).mpr
  intro w hw
  rw [MonoidAlgebra.coeff_mul]
  apply Finset.sum_eq_zero
  intro u hu
  apply Finset.sum_eq_zero
  intro v hv
  have hne : u * v ≠ w := by
    intro he
    have hlen : u.length + v.length ≤ s + 1 := by
      simpa only [← he, FreeSemigroup.length_mul] using hw
    have hu0 : 0 < u.length := by change 0 < u.tail.length + 1; omega
    have hv0 : 0 < v.length := by change 0 < v.tail.length + 1; omega
    rcases h with hp | hq
    · exact (Finsupp.mem_support_iff.mp hu)
        ((wordTruncation_eq_zero_iff s p).mp hp u (by omega))
    · exact (Finsupp.mem_support_iff.mp hv)
        ((wordTruncation_eq_zero_iff s q).mp hq v (by omega))
  simp only [hne, ite_false]

theorem wordTruncation_succ_lie_eq_zero (s : ℕ) (p q : WordPolynomial X)
    (hq : wordTruncation s q = 0) : wordTruncation (s + 1) ⁅p, q⁆ = 0 := by
  rw [wordPolynomial_lie, map_sub, wordTruncation_succ_mul_eq_zero s p q (Or.inr hq),
    wordTruncation_succ_mul_eq_zero s q p (Or.inl hq), sub_self]

theorem freeLieTruncation_zero (p : FreeLieAlgebra ℚ X) : freeLieTruncation 0 p = 0 := by
  apply freeLieWordExpansion_injective
  rw [freeLieTruncation_expansion, map_zero]
  apply (wordTruncation_eq_zero_iff _ _).mpr
  intro w hw
  have : 0 < w.length := by change 0 < w.tail.length + 1; omega
  omega

theorem freeLie_lowerCentralSeries_truncation_zero (s : ℕ) (p : FreeLieAlgebra ℚ X)
    (hp : p ∈ LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) s) :
    freeLieTruncation s p = 0 := by
  induction s generalizing p with
  | zero => exact freeLieTruncation_zero p
  | succ s ih =>
    have hsub : (LieModule.lowerCentralSeries ℚ (FreeLieAlgebra ℚ X) (FreeLieAlgebra ℚ X) (s + 1)).toSubmodule ≤
        LinearMap.ker (freeLieTruncation (X := X) (s + 1)) := by
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span]
      apply Submodule.span_le.mpr
      rintro z ⟨x, y, rfl⟩
      change freeLieTruncation (s + 1) ⁅x.val, y.val⁆ = 0
      apply freeLieWordExpansion_injective
      rw [freeLieTruncation_expansion, map_zero, LieHom.map_lie]
      apply wordTruncation_succ_lie_eq_zero
      rw [← freeLieTruncation_expansion, ih y.val y.property, map_zero]
    exact hsub hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RationalPowerGrid
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rational_power_clear_denominator (a : ℤ) (d s k : ℕ) (hd : 0 < d) (hk : k ≤ s) :
    (d : ℝ) ^ s * ((a : ℝ) / d) ^ k = (a : ℝ) ^ k * (d : ℝ) ^ (s - k) := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hpow : (d : ℝ) ^ s = (d : ℝ) ^ (s - k) * (d : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hpow, div_pow]
  field_simp

theorem realDenominatorGrid_rational_power_scale {ι : Type*}
    (degree : ι → ℕ) (D d s : ℕ) (a : ℤ) (hd : 0 < d) (hdegree : ∀ i, degree i ≤ s)
    (x : ι → ℝ) (hx : x ∈ realDenominatorGrid D) :
    (fun i => ((a : ℝ) / d) ^ degree i * x i) ∈ realDenominatorGrid (D * d ^ s) := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => a ^ degree i * (d : ℤ) ^ (s - degree i) * z i, ?_⟩
  funext i
  have hi : (z i : ℝ) = (D : ℝ) * x i := congrFun hz i
  change ((a ^ degree i * (d : ℤ) ^ (s - degree i) * z i : ℤ) : ℝ) =
    ((D * d ^ s : ℕ) : ℝ) * (((a : ℝ) / d) ^ degree i * x i)
  push_cast
  rw [hi]
  calc
    _ = (D : ℝ) * ((d : ℝ) ^ s * ((a : ℝ) / d) ^ degree i) * x i := by
      rw [rational_power_clear_denominator a d s (degree i) hd (hdegree i)]
      ring
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ProductSliceAxisDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem piFinset_axis_subset {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    (A B : ∀ i, Finset (X i)) (hA : ∀ i, (A i).Nonempty)
    (hsub : Fintype.piFinset A ⊆ Fintype.piFinset B) (i : I) : A i ⊆ B i := by
  have hi := Finset.image_subset_image (f := fun x : ∀ i, X i => x i) hsub
  rw [Fintype.eval_image_piFinset A i (fun j _ => hA j)] at hi
  exact hi.trans (Fintype.eval_image_piFinset_subset B i)

theorem piFinset_card_ratio_le_axis {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}
    (A B : ∀ i, Finset (X i)) (hA : ∀ i, (A i).Nonempty) (hB : ∀ i, (B i).Nonempty)
    (hsub : Fintype.piFinset A ⊆ Fintype.piFinset B) (i : I) :
    ((Fintype.piFinset A).card : ℝ) / (Fintype.piFinset B).card ≤
      ((A i).card : ℝ) / (B i).card := by
  let r : I → ℝ := fun j => ((A j).card : ℝ) / (B j).card
  have hr (j : I) : 0 ≤ r j ∧ r j ≤ 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
    apply (div_le_one (by exact_mod_cast (hB j).card_pos : (0 : ℝ) < (B j).card)).mpr
    exact_mod_cast Finset.card_le_card (piFinset_axis_subset A B hA hsub j)
  have he : ((Fintype.piFinset A).card : ℝ) / (Fintype.piFinset B).card = ∏ j, r j := by
    simp only [Fintype.card_piFinset, Nat.cast_prod, Finset.prod_div_distrib, r]
  rw [he, ← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)]
  exact mul_le_of_le_one_right (hr i).1 (Finset.prod_le_one₀ (fun j _ => (hr j).1) (fun j _ => (hr j).2))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ExternalFamilyCircleProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_weighted_mean_sub_le {G : Type*} [Fintype G] [Nonempty G]
    (w f g : G → ℂ) {B rho : ℝ} (hB : 0 ≤ B)
    (hw : ∀ n, ‖w n‖ ≤ B) (hfg : ∀ n, ‖f n - g n‖ ≤ rho) :
    ‖(𝔼 n, w n * f n) - (𝔼 n, w n * g n)‖ ≤ B * rho := by
  rw [← Finset.expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply (Finset.expect_le_expect _).trans_eq (Finset.expect_const Finset.univ_nonempty _)
  intro n _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hw n) (hfg n) (norm_nonneg _) hB

theorem finite_projection_tested_error {G J : Type*} [Fintype G] [Nonempty G] [Fintype J]
    (w f projected : G → ℂ) (v : J → G → ℂ) (keep : J → Prop) [DecidablePred keep]
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau)
    (hw : ∀ n, ‖w n‖ ≤ B)
    (hfull : ∀ n, ‖f n - ∑ j, v j n‖ ≤ rho)
    (hprojected : ∀ n, ‖(∑ j, if keep j then v j n else 0) - projected n‖ ≤ rho)
    (hdiscard : ∀ j, ¬ keep j → ‖𝔼 n, w n * v j n‖ ≤ tau) :
    ‖(𝔼 n, w n * f n) - (𝔼 n, w n * projected n)‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  have hfirst := norm_weighted_mean_sub_le w f (fun n => ∑ j, v j n) hB hw hfull
  have hlast := norm_weighted_mean_sub_le w
    (fun n => ∑ j, if keep j then v j n else 0) projected hB hw hprojected
  have hid : (𝔼 n, w n * ∑ j, v j n) -
      (𝔼 n, w n * ∑ j, if keep j then v j n else 0) =
      ∑ j, if keep j then 0 else (𝔼 n, w n * v j n) := by
    calc
      _ = 𝔼 n, w n * ((∑ j, v j n) - ∑ j, if keep j then v j n else 0) := by
        simp only [mul_sub, Finset.expect_sub_distrib]
      _ = 𝔼 n, ∑ j, if keep j then 0 else w n * v j n := by
        apply Finset.expect_congr rfl
        intro n _
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : keep j <;> simp [hj]
      _ = ∑ j, 𝔼 n, if keep j then 0 else w n * v j n := Finset.expect_sum_comm _ _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : keep j <;> simp [hj]
  have hmiddle : ‖(𝔼 n, w n * ∑ j, v j n) -
      (𝔼 n, w n * ∑ j, if keep j then v j n else 0)‖ ≤ Fintype.card J * tau := by
    rw [hid]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : J, tau := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : keep j
        · simpa only [hj, ite_true, norm_zero] using htau
        · simpa only [hj, ite_false] using hdiscard j hj
      _ = _ := by simp
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (𝔼 n, w n * f n) (𝔼 n, w n * ∑ j, v j n) (𝔼 n, w n * projected n)
  have htriangle' := norm_sub_le_norm_sub_add_norm_sub
    (𝔼 n, w n * ∑ j, v j n) (𝔼 n, w n * ∑ j, if keep j then v j n else 0)
    (𝔼 n, w n * projected n)
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_finiteWeightedSum_sub_le {G : Type*} [Fintype G]
    (w f g : G → ℂ) {B rho : ℝ}
    (hmass : (∑ x, ‖w x‖) ≤ B) (hrho : 0 ≤ rho)
    (hfg : ∀ x, ‖f x - g x‖ ≤ rho) :
    ‖(∑ x, w x * f x) - (∑ x, w x * g x)‖ ≤ B * rho := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, ‖w x * f x - w x * g x‖ := norm_sum_le _ _
    _ ≤ ∑ x, ‖w x‖ * rho := by
      apply Finset.sum_le_sum
      intro x _
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (hfg x) (norm_nonneg _)
    _ = (∑ x, ‖w x‖) * rho := (Finset.sum_mul ..).symm
    _ ≤ B * rho := mul_le_mul_of_nonneg_right hmass hrho

theorem finiteWeightedProjection_error {G J : Type*} [Fintype G] [Fintype J]
    (w f projected : G → ℂ) (v : J → G → ℂ) (keep : J → Prop) [DecidablePred keep]
    {B rho tau : ℝ} (hmass : (∑ x, ‖w x‖) ≤ B) (hrho : 0 ≤ rho) (htau : 0 ≤ tau)
    (hfull : ∀ x, ‖f x - ∑ j, v j x‖ ≤ rho)
    (hprojected : ∀ x, ‖(∑ j, if keep j then v j x else 0) - projected x‖ ≤ rho)
    (hdiscard : ∀ j, ¬ keep j → ‖∑ x, w x * v j x‖ ≤ tau) :
    ‖(∑ x, w x * f x) - (∑ x, w x * projected x)‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  have hfirst := norm_finiteWeightedSum_sub_le w f (fun x => ∑ j, v j x) hmass hrho hfull
  have hlast := norm_finiteWeightedSum_sub_le w
    (fun x => ∑ j, if keep j then v j x else 0) projected hmass hrho hprojected
  have hid : (∑ x, w x * ∑ j, v j x) -
      (∑ x, w x * ∑ j, if keep j then v j x else 0) =
      ∑ j, if keep j then 0 else (∑ x, w x * v j x) := by
    calc
      _ = ∑ x, w x * ((∑ j, v j x) - ∑ j, if keep j then v j x else 0) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ = ∑ x, ∑ j, if keep j then 0 else w x * v j x := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : keep j <;> simp [hj]
      _ = ∑ j, ∑ x, if keep j then 0 else w x * v j x := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : keep j <;> simp [hj]
  have hmiddle : ‖(∑ x, w x * ∑ j, v j x) -
      (∑ x, w x * ∑ j, if keep j then v j x else 0)‖ ≤ Fintype.card J * tau := by
    rw [hid]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : J, tau := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : keep j
        · simpa only [hj, ite_true, norm_zero] using htau
        · simpa only [hj, ite_false] using hdiscard j hj
      _ = _ := by simp
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (∑ x, w x * f x) (∑ x, w x * ∑ j, v j x) (∑ x, w x * projected x)
  have htriangle' := norm_sub_le_norm_sub_add_norm_sub
    (∑ x, w x * ∑ j, v j x) (∑ x, w x * ∑ j, if keep j then v j x else 0)
    (∑ x, w x * projected x)
  linarith

end Erdos3

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

theorem lipschitz_finite_complex_sum {X J : Type*} [PseudoMetricSpace X] [Fintype J]
    (v : J → X → ℂ) (L : J → ℝ≥0) (hv : ∀ j, LipschitzWith (L j) (v j)) :
    LipschitzWith (∑ j, L j) (fun x => ∑ j, v j x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j, ‖v j x - v j y‖ := norm_sum_le _ _
    _ ≤ ∑ j, (L j : ℝ) * dist x y := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [dist_eq_norm] using (hv j).dist_le_mul x y
    _ = _ := by simp only [NNReal.coe_sum, Finset.sum_mul]

theorem iteratedCircleAverage_tested_error
    {X α G J : Type*} [PseudoMetricSpace X] [Fintype G] [Nonempty G] [Fintype J]
    (A : α → IsometricCircleAction X) (is : List α) (f : X → ℂ)
    (v : J → X → ℂ) (n : J → α → ℤ) (path : G → X) (weight : G → ℂ)
    (Lf : ℝ≥0) (Lv : J → ℝ≥0) (hf : LipschitzWith Lf f)
    (hv : ∀ j, LipschitzWith (Lv j) (v j))
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau)
    (hweight : ∀ x, ‖weight x‖ ≤ B)
    (happrox : ∀ x, ‖f x - ∑ j, v j x‖ ≤ rho)
    (heigen : ∀ j i, i ∈ is → ∀ t x, v j ((A i).act t x) = character (n j i • t) * v j x)
    (hdiscard : ∀ j, ¬ (∀ i ∈ is, n j i = 0) →
      ‖𝔼 x, weight x * v j (path x)‖ ≤ tau) :
    ‖(𝔼 x, weight x * f (path x)) -
      (𝔼 x, weight x * iteratedCircleAverage A is f (path x))‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  classical
  let keep : J → Prop := fun j => ∀ i ∈ is, n j i = 0
  have hsum (x : X) : iteratedCircleAverage A is (fun y => ∑ j, v j y) x =
      ∑ j, if keep j then v j x else 0 := by
    rw [iteratedCircleAverage_sum A is Finset.univ v Lv (fun j _ => hv j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedCircleAverage_eigenfunction A is (n j) (v j) (heigen j)]
    dsimp only [keep]
    split_ifs <;> rfl
  apply finite_projection_tested_error weight (fun x => f (path x))
    (fun x => iteratedCircleAverage A is f (path x))
    (fun j x => v j (path x)) keep hB htau hweight (fun x => happrox (path x)) _ hdiscard
  intro x
  rw [← hsum, norm_sub_rev]
  exact iteratedCircleAverage_sub_norm_le A is hf (lipschitz_finite_complex_sum v Lv hv)
    happrox (path x)

end Erdos3.CircleFourier

end

section

namespace Erdos3

open scoped BigOperators NNReal

namespace FiniteProbabilityWeights

variable {G : Type*} [Fintype G] (p : FiniteProbabilityWeights G)

theorem norm_tested_difference_le (w f g : G → ℂ) {B rho : ℝ} (hB : 0 ≤ B)
    (hw : ∀ x, ‖w x‖ ≤ B) (hfg : ∀ x, ‖f x - g x‖ ≤ rho) :
    ‖p.complexMean (fun x => w x * f x) - p.complexMean (fun x => w x * g x)‖ ≤ B * rho := by
  apply (p.norm_complexMean_sub_le _ _ (fun _ => B * rho) ?_).trans_eq (p.mean_const _)
  intro x _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul (hw x) (hfg x) (norm_nonneg _) hB

theorem finite_projection_tested_error {J : Type*} [Fintype J]
    (w f projected : G → ℂ) (v : J → G → ℂ) (keep : J → Prop) [DecidablePred keep]
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau) (hw : ∀ x, ‖w x‖ ≤ B)
    (hfull : ∀ x, ‖f x - ∑ j, v j x‖ ≤ rho)
    (hprojected : ∀ x, ‖(∑ j, if keep j then v j x else 0) - projected x‖ ≤ rho)
    (hdiscard : ∀ j, ¬ keep j → ‖p.complexMean (fun x => w x * v j x)‖ ≤ tau) :
    ‖p.complexMean (fun x => w x * f x) - p.complexMean (fun x => w x * projected x)‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  have hfirst := p.norm_tested_difference_le w f (fun x => ∑ j, v j x) hB hw hfull
  have hlast := p.norm_tested_difference_le w
    (fun x => ∑ j, if keep j then v j x else 0) projected hB hw hprojected
  have hid : p.complexMean (fun x => w x * ∑ j, v j x) -
      p.complexMean (fun x => w x * ∑ j, if keep j then v j x else 0) =
      ∑ j, if keep j then 0 else p.complexMean (fun x => w x * v j x) := by
    rw [← p.complexMean_sub]
    calc
      _ = ∑ x, ∑ j, if keep j then 0 else (p.weight x : ℂ) * (w x * v j x) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : keep j <;> simp [hj]
      _ = ∑ j, ∑ x, if keep j then 0 else (p.weight x : ℂ) * (w x * v j x) :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : keep j <;> simp [hj, complexMean]
  have hmiddle : ‖p.complexMean (fun x => w x * ∑ j, v j x) -
      p.complexMean (fun x => w x * ∑ j, if keep j then v j x else 0)‖ ≤ Fintype.card J * tau := by
    rw [hid]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : J, tau := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : keep j
        · simpa only [hj, ite_true, norm_zero] using htau
        · simpa only [hj, ite_false] using hdiscard j hj
      _ = _ := by simp
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (p.complexMean (fun x => w x * f x)) (p.complexMean (fun x => w x * ∑ j, v j x))
    (p.complexMean (fun x => w x * projected x))
  have htriangle' := norm_sub_le_norm_sub_add_norm_sub
    (p.complexMean (fun x => w x * ∑ j, v j x))
    (p.complexMean (fun x => w x * ∑ j, if keep j then v j x else 0))
    (p.complexMean (fun x => w x * projected x))
  linarith

end FiniteProbabilityWeights

namespace CircleFourier

theorem iteratedCircleAverage_tested_weighted_error
    {X α G J : Type*} [PseudoMetricSpace X] [Fintype G] [Fintype J]
    (p : FiniteProbabilityWeights G)
    (A : α → IsometricCircleAction X) (is : List α) (f : X → ℂ)
    (v : J → X → ℂ) (n : J → α → ℤ) (path : G → X) (weight : G → ℂ)
    (Lf : ℝ≥0) (Lv : J → ℝ≥0) (hf : LipschitzWith Lf f)
    (hv : ∀ j, LipschitzWith (Lv j) (v j))
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau)
    (hweight : ∀ x, ‖weight x‖ ≤ B)
    (happrox : ∀ x, ‖f x - ∑ j, v j x‖ ≤ rho)
    (heigen : ∀ j i, i ∈ is → ∀ t x, v j ((A i).act t x) = character (n j i • t) * v j x)
    (hdiscard : ∀ j, ¬ (∀ i ∈ is, n j i = 0) →
      ‖p.complexMean (fun x => weight x * v j (path x))‖ ≤ tau) :
    ‖p.complexMean (fun x => weight x * f (path x)) -
      p.complexMean (fun x => weight x * iteratedCircleAverage A is f (path x))‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  classical
  let keep : J → Prop := fun j => ∀ i ∈ is, n j i = 0
  have hsum (x : X) : iteratedCircleAverage A is (fun y => ∑ j, v j y) x =
      ∑ j, if keep j then v j x else 0 := by
    rw [iteratedCircleAverage_sum A is Finset.univ v Lv (fun j _ => hv j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedCircleAverage_eigenfunction A is (n j) (v j) (heigen j)]
    dsimp only [keep]
    split_ifs <;> rfl
  apply p.finite_projection_tested_error weight (fun x => f (path x))
    (fun x => iteratedCircleAverage A is f (path x))
    (fun j x => v j (path x)) keep hB htau hweight (fun x => happrox (path x)) _ hdiscard
  intro x
  rw [← hsum, norm_sub_rev]
  exact iteratedCircleAverage_sub_norm_le A is hf (lipschitz_finite_complex_sum v Lv hv)
    happrox (path x)

theorem iteratedCircleAverage_weighted_error
    {X α G J : Type*} [PseudoMetricSpace X] [Fintype G] [Fintype J]
    (A : α → IsometricCircleAction X) (is : List α) (f : X → ℂ)
    (v : J → X → ℂ) (n : J → α → ℤ) (path : G → X) (weight : G → ℂ)
    (Lf : ℝ≥0) (Lv : J → ℝ≥0) (hf : LipschitzWith Lf f)
    (hv : ∀ j, LipschitzWith (Lv j) (v j))
    {B rho tau : ℝ} (hmass : (∑ x, ‖weight x‖) ≤ B)
    (hrho : 0 ≤ rho) (htau : 0 ≤ tau)
    (happrox : ∀ x, ‖f x - ∑ j, v j x‖ ≤ rho)
    (heigen : ∀ j i, i ∈ is → ∀ t x, v j ((A i).act t x) = character (n j i • t) * v j x)
    (hdiscard : ∀ j, ¬ (∀ i ∈ is, n j i = 0) →
      ‖∑ x, weight x * v j (path x)‖ ≤ tau) :
    ‖(∑ x, weight x * f (path x)) -
      (∑ x, weight x * iteratedCircleAverage A is f (path x))‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  classical
  let keep : J → Prop := fun j => ∀ i ∈ is, n j i = 0
  let full : X → ℂ := fun x => ∑ j, v j x
  let retained : X → ℂ := fun x => ∑ j, if keep j then v j x else 0
  have hsum (x : X) : iteratedCircleAverage A is full x = retained x := by
    rw [iteratedCircleAverage_sum A is Finset.univ v Lv (fun j _ => hv j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedCircleAverage_eigenfunction A is (n j) (v j) (heigen j)]
    dsimp only [keep]
    split_ifs <;> rfl
  have htested (a b : X → ℂ) (hab : ∀ x, ‖a x - b x‖ ≤ rho) :
      ‖(∑ x, weight x * a (path x)) - (∑ x, weight x * b (path x))‖ ≤ B * rho := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ x, ‖weight x * a (path x) - weight x * b (path x)‖ := norm_sum_le _ _
      _ ≤ ∑ x, ‖weight x‖ * rho := by
        apply Finset.sum_le_sum
        intro x _
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hab (path x)) (norm_nonneg _)
      _ = (∑ x, ‖weight x‖) * rho := (Finset.sum_mul ..).symm
      _ ≤ B * rho := mul_le_mul_of_nonneg_right hmass hrho
  have hfirst := htested f full happrox
  have hlast := htested retained (iteratedCircleAverage A is f) (fun x => by
    rw [← hsum, norm_sub_rev]
    exact iteratedCircleAverage_sub_norm_le A is hf (lipschitz_finite_complex_sum v Lv hv)
      happrox x)
  have hid : (∑ x, weight x * full (path x)) - (∑ x, weight x * retained (path x)) =
      ∑ j, if keep j then 0 else ∑ x, weight x * v j (path x) := by
    simp only [full, retained, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x j => weight x * if keep j then v j (path x) else 0),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : keep j <;> simp [hj]
  have hmiddle : ‖(∑ x, weight x * full (path x)) - (∑ x, weight x * retained (path x))‖ ≤
      Fintype.card J * tau := by
    rw [hid]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _j : J, tau := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : keep j
        · simpa only [hj, ite_true, norm_zero] using htau
        · simpa only [hj, ite_false] using hdiscard j hj
      _ = _ := by simp
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∑ x, weight x * f (path x)) (∑ x, weight x * full (path x))
    (∑ x, weight x * iteratedCircleAverage A is f (path x))
  have htri' := norm_sub_le_norm_sub_add_norm_sub
    (∑ x, weight x * full (path x)) (∑ x, weight x * retained (path x))
    (∑ x, weight x * iteratedCircleAverage A is f (path x))
  linarith

end CircleFourier
end Erdos3

end

section

namespace Erdos3.CircleFourier

open scoped BigOperators NNReal

theorem iteratedCircleAverage_family_tested_weighted_error
    {X Y α G J : Type*} [PseudoMetricSpace Y] [Fintype G] [Fintype J]
    (p : FiniteProbabilityWeights G)
    (A : α → IsometricCircleAction Y) (is : List α) (f : X → Y → ℂ)
    (v : J → X → Y → ℂ) (n : J → α → ℤ)
    (physical : G → X) (path : G → Y) (weight : G → ℂ)
    (Lf : X → ℝ≥0) (Lv : J → X → ℝ≥0)
    (hf : ∀ x, LipschitzWith (Lf x) (f x))
    (hv : ∀ j x, LipschitzWith (Lv j x) (v j x))
    {B rho tau : ℝ} (hB : 0 ≤ B) (htau : 0 ≤ tau)
    (hweight : ∀ g, ‖weight g‖ ≤ B)
    (happrox : ∀ x y, ‖f x y - ∑ j, v j x y‖ ≤ rho)
    (heigen : ∀ j i, i ∈ is → ∀ t x y,
      v j x ((A i).act t y) = character (n j i • t) * v j x y)
    (hdiscard : ∀ j, ¬ (∀ i ∈ is, n j i = 0) →
      ‖p.complexMean (fun g => weight g * v j (physical g) (path g))‖ ≤ tau) :
    ‖p.complexMean (fun g => weight g * f (physical g) (path g)) -
      p.complexMean (fun g =>
        weight g * iteratedCircleAverage A is (f (physical g)) (path g))‖ ≤
      2 * B * rho + Fintype.card J * tau := by
  classical
  let keep : J → Prop := fun j => ∀ i ∈ is, n j i = 0
  have hsum (x : X) (y : Y) :
      iteratedCircleAverage A is (fun z => ∑ j, v j x z) y =
        ∑ j, if keep j then v j x y else 0 := by
    rw [iteratedCircleAverage_sum A is Finset.univ
      (fun j => v j x) (fun j => Lv j x) (fun j _ => hv j x)]
    apply Finset.sum_congr rfl
    intro j _
    rw [iteratedCircleAverage_eigenfunction A is (n j) (v j x)
      (fun i hi t y => heigen j i hi t x y)]
    dsimp only [keep]
    split_ifs <;> rfl
  apply p.finite_projection_tested_error weight
    (fun g => f (physical g) (path g))
    (fun g => iteratedCircleAverage A is (f (physical g)) (path g))
    (fun j g => v j (physical g) (path g)) keep hB htau hweight
    (fun g => happrox (physical g) (path g)) _ hdiscard
  intro g
  rw [← hsum, norm_sub_rev]
  exact iteratedCircleAverage_sub_norm_le A is (hf (physical g))
    (lipschitz_finite_complex_sum (fun j => v j (physical g))
      (fun j => Lv j (physical g)) (fun j => hv j (physical g)))
    (happrox (physical g)) (path g)

end Erdos3.CircleFourier

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SortedBasisTriangular
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem basis_reindex_equivFun {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Fintype ι]
    (b : Basis ι K E) (e : Equiv.Perm ι) (x : E) :
    (b.reindex e.symm).equivFun x = fun i => b.equivFun x (e i) := by
  funext i
  simp only [Basis.equivFun_apply, Basis.repr_reindex_apply, Equiv.symm_symm]

theorem basis_reindex_toMatrix {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K E) (e : Equiv.Perm ι) (f : E →ₗ[K] E) (i j : ι) :
    LinearMap.toMatrix (b.reindex e.symm) (b.reindex e.symm) f i j =
      LinearMap.toMatrix b b f (e i) (e j) := by
  simp only [LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
    Equiv.symm_symm]

theorem basis_coordinate_linearEquiv_matrix {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] [Fintype ι] [DecidableEq ι]
    (b : Basis ι K E) (f : E ≃ₗ[K] E) :
    LinearMap.toMatrix' (b.equivFun.symm.trans (f.trans b.equivFun)).toLinearMap =
      LinearMap.toMatrix b b f.toLinearMap := by
  ext i j
  rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply]
  change b.equivFun (f (b.equivFun.symm (Pi.single j 1))) i = b.repr (f (b j)) i
  have he : b.equivFun.symm (Pi.single j 1) = b j := by
    apply b.equivFun.injective
    simp only [b.equivFun.apply_symm_apply]
    funext i
    simp [Basis.equivFun_self, Pi.single_apply, eq_comm]
  rw [he, Basis.equivFun_apply]

theorem realDenominatorGrid_comp {ι κ : Type*} (l : ℕ) (x : ι → ℝ)
    (hx : x ∈ realDenominatorGrid l) (e : κ → ι) :
    (x ∘ e) ∈ realDenominatorGrid l := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨z ∘ e, ?_⟩
  funext i
  exact congrFun hz (e i)

theorem basis_reindex_grid {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (b : Basis ι ℝ E) (e : Equiv.Perm ι) (l : ℕ) (x : E)
    (hx : b.equivFun x ∈ realDenominatorGrid l) :
    (b.reindex e.symm).equivFun x ∈ realDenominatorGrid l := by
  rw [basis_reindex_equivFun]
  exact realDenominatorGrid_comp l (b.equivFun x) hx e

end Erdos3

end

section

namespace Erdos3

open Module

theorem sorted_basis_upper_zero {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] {d : ℕ}
    (b : Basis (Fin d) K E) (w : Fin d → ℕ) (f : E →ₗ[K] E)
    (hf : ∀ i j, w i ≤ w j → LinearMap.toMatrix b b f i j = (1 : Matrix (Fin d) (Fin d) K) i j)
    (e : Equiv.Perm (Fin d)) (hm : Monotone (w ∘ e)) (i j : Fin d) (hij : i < j) :
    LinearMap.toMatrix (b.reindex e.symm) (b.reindex e.symm) f i j = 0 := by
  rw [basis_reindex_toMatrix, hf _ _ (hm hij.le)]
  simp only [Matrix.one_apply, e.injective.eq_iff, ite_eq_right (ne_of_lt hij)]

theorem sorted_basis_diagonal_one {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] {d : ℕ}
    (b : Basis (Fin d) K E) (w : Fin d → ℕ) (f : E →ₗ[K] E)
    (hf : ∀ i j, w i ≤ w j → LinearMap.toMatrix b b f i j = (1 : Matrix (Fin d) (Fin d) K) i j)
    (e : Equiv.Perm (Fin d)) (i : Fin d) :
    LinearMap.toMatrix (b.reindex e.symm) (b.reindex e.symm) f i i = 1 := by
  rw [basis_reindex_toMatrix, hf _ _ le_rfl, Matrix.one_apply_eq]

theorem sorted_basis_initial_identity {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] {d a : ℕ}
    (b : Basis (Fin d) K E) (w : Fin d → ℕ) (f : E →ₗ[K] E)
    (hf : ∀ i j, w i ≤ w j → LinearMap.toMatrix b b f i j = (1 : Matrix (Fin d) (Fin d) K) i j)
    (e : Equiv.Perm (Fin d)) (hfirst : ∀ i, i.val < a → w (e i) = 1)
    (i j : Fin d) (hi : i.val < a) (hj : j.val < a) :
    LinearMap.toMatrix (b.reindex e.symm) (b.reindex e.symm) f i j =
      (1 : Matrix (Fin d) (Fin d) K) i j := by
  rw [basis_reindex_toMatrix, hf _ _ (by rw [hfirst i hi, hfirst j hj])]
  simp only [Matrix.one_apply, e.injective.eq_iff]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FullAffineCoefficientBound
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

noncomputable def realAxisAffinePolynomial {σ : Type*} (h r : σ → ℝ) (i : σ) : MvPolynomial σ ℝ :=
  C (h i) + C (r i) * X i

noncomputable def realAxisAffinePullback {σ : Type*} (h r : σ → ℝ) :
    MvPolynomial σ ℝ →+* MvPolynomial σ ℝ :=
  eval₂Hom C (realAxisAffinePolynomial h r)

theorem realAxisAffinePullback_eval {σ : Type*} (h r x : σ → ℝ) (P : MvPolynomial σ ℝ) :
    eval x (realAxisAffinePullback h r P) = eval (fun i => h i + r i * x i) P := by
  have heq : (eval x).comp (realAxisAffinePullback h r) = eval (fun i => h i + r i * x i) := by
    ext <;> simp [realAxisAffinePullback, realAxisAffinePolynomial]
  exact RingHom.congr_fun heq P

theorem realAxisAffinePullback_totalDegree_le {σ : Type*} (h r : σ → ℝ)
    (P : MvPolynomial σ ℝ) :
    (realAxisAffinePullback h r P).totalDegree ≤ P.totalDegree := by
  have hf (i : σ) : (realAxisAffinePolynomial h r i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply (totalDegree_mul _ _).trans
      simp
  simpa only [realAxisAffinePullback, mul_one] using polynomial_substitution_totalDegree_le P
    (realAxisAffinePolynomial h r) hf le_rfl

theorem realAxisAffinePolynomial_mass_le {σ : Type*} (h r : σ → ℝ) (i : σ) :
    realPolynomialMass (realAxisAffinePolynomial h r i) ≤ |h i| + |r i| := by
  apply (realPolynomialMass_add_le _ _).trans
  apply add_le_add
  · exact (realPolynomialMass_C _).le
  · simpa only [realPolynomialMass_X, mul_one] using realPolynomialMass_C_mul_le (r i) (X i)

theorem scaleMvPolynomialAxes_affine {σ : Type*} (T A h r : σ → ℝ)
    (hT : ∀ i, T i ≠ 0) (P : MvPolynomial σ ℝ) :
    scaleMvPolynomialAxes A (realAxisAffinePullback h r P) =
      realAxisAffinePullback (fun i => h i / T i) (fun i => r i * A i / T i)
        (scaleMvPolynomialAxes T P) := by
  apply MvPolynomial.funext
  intro x
  rw [scaleMvPolynomialAxes_eval, realAxisAffinePullback_eval,
    realAxisAffinePullback_eval, scaleMvPolynomialAxes_eval]
  apply congrArg (fun y : σ → ℝ => eval y P)
  funext i
  field_simp [hT i]

theorem realAxisAffinePullback_coeff_bound {σ : Type*}
    (T A h r : σ → ℝ) (hT : ∀ i, 0 < T i) (hA : ∀ i, 0 < A i)
    (P : MvPolynomial σ ℝ) {M B : ℝ} {s : ℕ} (hB : 1 ≤ B)
    (hcoeff : ∀ α, |P.coeff α| ≤ M / monomialScale T α)
    (hphysical : ∀ i, |h i| + |r i| * A i ≤ B * T i)
    (hdegree : P.totalDegree ≤ s) (α : σ →₀ ℕ) :
    |(realAxisAffinePullback h r P).coeff α| ≤
      (P.support.card * M * B ^ s) / monomialScale A α := by
  have hf (i : σ) : realPolynomialMass
      (realAxisAffinePolynomial (fun j => h j / T j) (fun j => r j * A j / T j) i) ≤ B := by
    apply (realAxisAffinePolynomial_mass_le _ _ i).trans
    calc
      _ = (|h i| + |r i| * A i) / T i := by
        rw [abs_div, abs_div, abs_mul, abs_of_pos (hT i), abs_of_pos (hA i)]
        ring
      _ ≤ B := (div_le_iff₀ (hT i)).mpr (hphysical i)
  have hmass : realPolynomialMass (scaleMvPolynomialAxes A (realAxisAffinePullback h r P)) ≤
      P.support.card * M * B ^ s := by
    rw [scaleMvPolynomialAxes_affine T A h r (fun i => (hT i).ne')]
    apply (realPolynomialMass_substitution_le (scaleMvPolynomialAxes T P) _ hB hf
      ((scaleMvPolynomialAxes_totalDegree_le T P).trans hdegree)).trans
    exact mul_le_mul_of_nonneg_right (scaleMvPolynomialAxes_mass_le T hT P hcoeff)
      (pow_nonneg (zero_le_one.trans hB) _)
  have hc := (realPolynomialMass_coeff_le (scaleMvPolynomialAxes A (realAxisAffinePullback h r P)) α).trans hmass
  rw [scaleMvPolynomialAxes_coeff, abs_mul, abs_of_pos (monomialScale_pos A hA α)] at hc
  exact (le_div_iff₀ (monomialScale_pos A hA α)).mpr hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteProductWitnessProbability
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem finite_witness_probability_tenth_tail {Ω : Type*} [Fintype Ω]
    (w : FiniteProbabilityWeights Ω) (E : ℕ → Ω → Prop) {R B : ℕ} (hR : 0 < R)
    {η : ℝ} (hη : 0 ≤ η)
    (hE : ∀ d ∈ Finset.Ioc R B, w.eventProbability (E d) ≤ 1 / (d : ℝ) ^ 10 + η) :
    w.eventProbability (fun x => ∃ d ∈ Finset.Ioc R B, E d x) ≤
      1 / (9 * (R : ℝ) ^ 9) + (B : ℝ) * η := by
  have hunion := w.eventProbability_union_bound
    (fun x => ∃ d ∈ Finset.Ioc R B, E d x)
    (fun (d : Finset.Ioc R B) x => E d.val x)
    (by intro x hx; obtain ⟨d, hd, hdx⟩ := hx; exact ⟨⟨d, hd⟩, hdx⟩)
  have htail := finite_reciprocal_tenth_tail (Finset.Ioc R B) hR
    (fun d hd => (Finset.mem_Ioc.mp hd).1)
  have hcard : ((Finset.Ioc R B).card : ℝ) ≤ B := by
    exact_mod_cast (show (Finset.Ioc R B).card ≤ B by simp)
  calc
    _ ≤ ∑ d : Finset.Ioc R B, (1 / (d.val : ℝ) ^ 10 + η) :=
      hunion.trans (Finset.sum_le_sum (fun d _ => hE d.val d.property))
    _ = (∑ d ∈ Finset.Ioc R B, 1 / (d : ℝ) ^ 10) + ((Finset.Ioc R B).card : ℝ) * η := by
      calc
        _ = ∑ d ∈ Finset.Ioc R B, (1 / (d : ℝ) ^ 10 + η) :=
          Finset.sum_coe_sort (Finset.Ioc R B) (fun d : ℕ => 1 / (d : ℝ) ^ 10 + η)
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := add_le_add htail (mul_le_mul_of_nonneg_right hcard hη)

theorem finite_product_witness_probability {Ω I : Type*} [Fintype Ω]
    (w : FiniteProbabilityWeights Ω) (S : Finset I) (f : Ω → I → ℕ)
    (single composite : ℕ → Ω → Prop) {R Q : ℕ} (hR : 0 < R)
    (hQ : ∀ x i, i ∈ S → f x i ≤ Q)
    (hsingle : ∀ x i, i ∈ S → R < f x i → single (f x i) x)
    (hcomposite : ∀ x T, T ⊆ S → R < ∏ i ∈ T, f x i →
      (∏ i ∈ T, f x i) ≤ R ^ 2 → composite (∏ i ∈ T, f x i) x)
    {η : ℝ} (hη : 0 ≤ η)
    (hsingleProb : ∀ d ∈ Finset.Ioc R Q,
      w.eventProbability (single d) ≤ 1 / (d : ℝ) ^ 10 + η)
    (hcompositeProb : ∀ d ∈ Finset.Ioc R (R ^ 2),
      w.eventProbability (composite d) ≤ 1 / (d : ℝ) ^ 10 + η) :
    w.eventProbability (fun x => R < ∏ i ∈ S, f x i) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  let Esingle := fun x => ∃ d ∈ Finset.Ioc R Q, single d x
  let Ecomposite := fun x => ∃ d ∈ Finset.Ioc R (R ^ 2), composite d x
  have hcover (x) (hx : R < ∏ i ∈ S, f x i) : Esingle x ∨ Ecomposite x := by
    obtain h | ⟨T, hT, hlo, hhi⟩ := finite_product_witness S (f x) hR hx
    · obtain ⟨i, hi, hlarge⟩ := h
      exact Or.inl ⟨f x i, Finset.mem_Ioc.mpr ⟨hlarge, hQ x i hi⟩, hsingle x i hi hlarge⟩
    · exact Or.inr ⟨∏ i ∈ T, f x i, Finset.mem_Ioc.mpr ⟨hlo, hhi⟩,
        hcomposite x T hT hlo hhi⟩
  have hsingleTail := finite_witness_probability_tenth_tail w single hR hη hsingleProb
  have hcompositeTail := finite_witness_probability_tenth_tail w composite hR hη hcompositeProb
  calc
    _ ≤ w.eventProbability (fun x => Esingle x ∨ Ecomposite x) :=
      w.eventProbability_mono _ _ hcover
    _ ≤ w.eventProbability Esingle + w.eventProbability Ecomposite :=
      w.eventProbability_or_le Esingle Ecomposite
    _ ≤ (1 / (9 * (R : ℝ) ^ 9) + (Q : ℝ) * η) +
        (1 / (9 * (R : ℝ) ^ 9) + ((R ^ 2 : ℕ) : ℝ) * η) :=
      add_le_add hsingleTail hcompositeTail
    _ = _ := by push_cast; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialTranslationExponentialSeries
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ : Type*} [Fintype σ]

theorem polynomialTranslate_exponentialCoordinate_series_of_nilpotent (x : σ → ℚ)
    {P : MvPolynomial σ ℚ} {n : ℕ}
    (hP : ((scalarDirectionalDerivative x).toLinearMap ^ (n + 1)) P = 0) :
    polynomialTranslate x (polynomialExponentialCoordinate x P) =
      ∑ i ∈ Finset.range (n + 1),
        (((i + 1).factorial : ℚ)⁻¹) • ((scalarDirectionalDerivative x).toLinearMap ^ i) P := by
  rw [polynomialTranslate_exponentialCoordinate]
  exact polynomialExponentialCoordinate_neg_series_of_nilpotent x hP

theorem polynomialTranslate_exponentialCoordinate_series
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (x : σ → ℚ)
    {P : MvPolynomial σ ℚ} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    polynomialTranslate x (polynomialExponentialCoordinate x P) =
      ∑ i ∈ Finset.range (n + 1),
        (((i + 1).factorial : ℚ)⁻¹) • ((scalarDirectionalDerivative x).toLinearMap ^ i) P :=
  polynomialTranslate_exponentialCoordinate_series_of_nilpotent x
    (scalarDirectionalDerivative_pow_eq_zero_of_weightedSupport w hw x hP)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SparseGeneratorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def sparseGeneratorBudget (p : ℝ) : ℝ := p + p * ((p + 2) ^ 7 + p)

theorem sparseGeneratorBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ sparseGeneratorBudget p := by
  unfold sparseGeneratorBudget
  positivity

theorem sparseGeneratorHeight_bound {p : ℝ} (hp : 0 ≤ p) (r n H : ℕ)
    (hr : (r : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (((n + 1) * (rationalKernelHeight r H * H) ^ n : ℕ) : ℝ) ≤
      Real.exp (sparseGeneratorBudget p) := by
  have hfront : (n : ℝ) + 1 ≤ Real.exp p :=
    (add_le_add hn le_rfl).trans (Real.add_one_le_exp p)
  have hbase : (rationalKernelHeight r H : ℝ) * H ≤ Real.exp ((p + 2) ^ 7 + p) := by
    rw [Real.exp_add]
    exact mul_le_mul (rationalKernelHeight_le_budget r H hp hr hH) hH
      (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hpower := pow_le_pow_left₀ (by positivity : 0 ≤ (rationalKernelHeight r H : ℝ) * H) hbase n
  rw [← Real.exp_nat_mul] at hpower
  push_cast
  calc
    ((n : ℝ) + 1) * ((rationalKernelHeight r H : ℝ) * H) ^ n ≤
        Real.exp p * Real.exp ((n : ℝ) * ((p + 2) ^ 7 + p)) :=
      mul_le_mul hfront hpower (by positivity) (Real.exp_pos _).le
    _ = Real.exp (p + (n : ℝ) * ((p + 2) ^ 7 + p)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (sparseGeneratorBudget p) := by
      apply Real.exp_le_exp.mpr
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (by positivity))

theorem exists_sparse_generators_exp_height
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (K : Finset (Fin 4))
    (v : κ → Fin 4 → ι → ℚ) (hv : Submodule.span ℚ (Set.range v) = J)
    {H : ℕ} (hH : 1 ≤ H) (hvH : ∀ a k i, RationalHeightLE (v a k i) H)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card (Σ _ : K, ι) : ℝ) ≤ p)
    (hcols : (Fintype.card κ : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Real.exp (sparseGeneratorBudget p) ∧
      ∃ w : κ → ι → ℚ, Submodule.span ℚ (Set.range w) = fourSparseFirstProjection J K ∧
        ∀ a i, RationalHeightLE (w a i) M := by
  obtain ⟨r, hr, w, hw, hwH⟩ := exists_bounded_sparse_generators J K v hv hH hvH
  refine ⟨(Fintype.card κ + 1) * (rationalKernelHeight r H * H) ^ Fintype.card κ, ?_,
    sparseGeneratorHeight_bound hp r (Fintype.card κ) H
      ((Nat.cast_le.mpr hr).trans hrows) hcols hHp, w, hw, hwH⟩
  have hkernel := rationalKernelHeight_pos r hH
  exact Nat.mul_pos (Nat.zero_lt_succ _) (pow_pos (Nat.mul_pos hkernel hH) _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedQuotientFunctional
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix BigOperators

variable {ι κ V U : Type*} [Fintype ι] [Fintype κ]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

theorem exists_bounded_linear_retraction (a : Basis κ ℚ U) (b : Basis ι ℚ V)
    (φ : U →ₗ[ℚ] V) (hφ : Function.Injective φ) {H : ℕ} (hH : 1 ≤ H)
    (ha : ∀ i j, RationalHeightLE (b.repr (φ (a j)) i) H) :
    ∃ ρ : V →ₗ[ℚ] U, (∀ x, ρ (φ x) = x) ∧
      ∀ i j, RationalHeightLE (a.repr (ρ (b j)) i)
        (rationalSolveHeight (Fintype.card κ) H) := by
  classical
  let A := LinearMap.toMatrix a b φ
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have heq (z : κ → ℚ) : A *ᵥ z = b.equivFun (φ (a.equivFun.symm z)) := by
      have hz := LinearMap.toMatrix_mulVec_repr a b φ (a.equivFun.symm z)
      simpa only [A, ← a.equivFun_apply, ← b.equivFun_apply,
        LinearEquiv.apply_symm_apply] using hz
    rw [heq, heq] at hxy
    exact a.equivFun.symm.injective (hφ (b.equivFun.injective hxy))
  obtain ⟨P, hPA, hP⟩ := exists_bounded_rational_left_inverse A
    (Matrix.mulVec_injective_iff.mp hinj) hH
    (by simpa only [A, LinearMap.toMatrix_apply] using ha)
  refine ⟨Matrix.toLin b a P, ?_, ?_⟩
  · intro x
    have hcomp : (Matrix.toLin b a P).comp φ = LinearMap.id := by
      calc
        _ = (Matrix.toLin b a P).comp (Matrix.toLin a b A) := by
          rw [Matrix.toLin_toMatrix]
        _ = Matrix.toLin a a (P * A) := (Matrix.toLin_mul a b a P A).symm
        _ = LinearMap.id := by rw [hPA, Matrix.toLin_one]
    exact LinearMap.congr_fun hcomp x
  · intro i j
    have hij := LinearMap.toMatrix_toLin b a P
    have hv := congrArg (fun M => M i j) hij
    rw [LinearMap.toMatrix_apply] at hv
    rw [hv]
    exact hP i j

theorem exists_bounded_functional_extension (a : Basis κ ℚ U) (b : Basis ι ℚ V)
    (φ : U →ₗ[ℚ] V) (hφ : Function.Injective φ) (η : U →ₗ[ℚ] ℚ)
    {H K : ℕ} (hH : 1 ≤ H)
    (ha : ∀ i j, RationalHeightLE (b.repr (φ (a j)) i) H)
    (hη : ∀ j, RationalHeightLE (η (a j)) K) :
    ∃ ξ : V →ₗ[ℚ] ℚ, (∀ x, ξ (φ x) = η x) ∧
      ∀ i, RationalHeightLE (ξ (b i))
        ((Fintype.card κ + 1) *
          (rationalSolveHeight (Fintype.card κ) H * K) ^ Fintype.card κ) := by
  classical
  obtain ⟨ρ, hρ, hheight⟩ := exists_bounded_linear_retraction a b φ hφ hH ha
  refine ⟨η.comp ρ, fun x => by simp only [LinearMap.comp_apply, hρ], ?_⟩
  intro i
  have he : η (ρ (b i)) = ∑ j, a.repr (ρ (b i)) j * η (a j) := by
    conv_lhs => rw [← a.sum_repr (ρ (b i))]
    simp only [map_sum, map_smul, smul_eq_mul]
  change RationalHeightLE (η (ρ (b i))) _
  rw [he]
  exact rationalHeightLE_sum _ (fun j => (hheight j i).mul (hη j))

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_bounded_functional_preserving_subspace
    {ι κ V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
    (b : Basis ι ℚ V) (W : Submodule ℚ V) (v : κ → V)
    (hspan : Submodule.span ℚ (Set.range v) = W) (η : V →ₗ[ℚ] ℚ)
    {H K : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE (b.repr (v i) j) H)
    (hη : ∀ i, RationalHeightLE (η (v i)) K) :
    ∃ ξ : V →ₗ[ℚ] ℚ, (∀ x ∈ W, ξ x = η x) ∧
      ∀ i, RationalHeightLE (ξ (b i))
        ((finrank ℚ W + 1) * (rationalSolveHeight (finrank ℚ W) H * K) ^ finrank ℚ W) := by
  classical
  let : FiniteDimensional ℚ V := b.finiteDimensional_of_finite
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
  rw [hspan] at hex
  obtain ⟨z, hz, hzspan, hzli⟩ := hex
  let a : Basis (Fin (finrank ℚ W)) ℚ W :=
    (Basis.span hzli).map (LinearEquiv.ofEq _ _ hzspan)
  have ha (i) : (a i : V) = z i := by
    simp only [a, Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  have hcoords (i j) : RationalHeightLE (b.repr (W.subtype (a j)) i) H := by
    change RationalHeightLE (b.repr (a j : V) i) H
    rw [ha]
    obtain ⟨k, hk⟩ := hz j
    rw [← hk]
    exact hv k i
  have hvalues (j) : RationalHeightLE ((η.comp W.subtype) (a j)) K := by
    change RationalHeightLE (η (a j : V)) K
    rw [ha]
    obtain ⟨k, hk⟩ := hz j
    rw [← hk]
    exact hη k
  obtain ⟨ξ, hξ, hbound⟩ := exists_bounded_functional_extension a b W.subtype
    Subtype.val_injective (η.comp W.subtype) hH hcoords hvalues
  refine ⟨ξ, fun x hx => hξ ⟨x, hx⟩, ?_⟩
  simpa only [Fintype.card_fin] using hbound

theorem exists_bounded_quotient_functional
    {ι κ V : Type*} [Fintype ι] [AddCommGroup V] [Module ℚ V]
    (U I : Submodule ℚ V) (b : Basis ι ℚ (V ⧸ I))
    (v : κ → V) (hspan : Submodule.span ℚ (Set.range v) = U)
    (η : V →ₗ[ℚ] ℚ) (hann : U ⊓ I ≤ η.ker)
    {H K : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE (b.repr (I.mkQ (v i)) j) H)
    (hη : ∀ i, RationalHeightLE (η (v i)) K) :
    ∃ ξ : (V ⧸ I) →ₗ[ℚ] ℚ, (∀ x ∈ U, ξ (I.mkQ x) = η x) ∧
      ∀ i, RationalHeightLE (ξ (b i))
        ((finrank ℚ (U.map I.mkQ) + 1) *
          (rationalSolveHeight (finrank ℚ (U.map I.mkQ)) H * K) ^
            finrank ℚ (U.map I.mkQ)) := by
  obtain ⟨η₀, hη₀⟩ := exists_quotient_functional_preserving_subspace U I η hann
  have hmem (i) : v i ∈ U := hspan ▸ Submodule.subset_span (Set.mem_range_self i)
  have hproject : Submodule.span ℚ (Set.range (I.mkQ ∘ v)) = U.map I.mkQ := by
    rw [Set.range_comp, ← Submodule.map_span, hspan]
  obtain ⟨ξ, hξ, hbound⟩ := exists_bounded_functional_preserving_subspace b
    (U.map I.mkQ) (I.mkQ ∘ v) hproject η₀ hH hv
    (fun i => by simpa only [Function.comp_apply, hη₀ (v i) (hmem i)] using hη i)
  refine ⟨ξ, ?_, hbound⟩
  intro x hx
  rw [hξ (I.mkQ x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)]
  exact hη₀ x hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerKernelCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

def nsmulKernelCongr {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (d : ℕ) :
    (nsmulAddMonoidHom (α := G) d).ker ≃+
      (nsmulAddMonoidHom (α := H) d).ker where
  toFun x := ⟨e x.val, by
    change d • e x.val = 0
    rw [← map_nsmul, show d • x.val = 0 from x.property, map_zero]⟩
  invFun y := ⟨e.symm y.val, by
    change d • e.symm y.val = 0
    rw [← map_nsmul, show d • y.val = 0 from y.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)

theorem nsmulKernelCongr_val {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (d : ℕ) (x : (nsmulAddMonoidHom (α := G) d).ker) :
    (nsmulKernelCongr e d x).val = e x.val := rfl

def nsmulKernelPiEquiv {I : Type*} (G : I → Type*) [∀ i, AddCommGroup (G i)]
    (d : ℕ) : (nsmulAddMonoidHom (α := ∀ i, G i) d).ker ≃+
      ∀ i, (nsmulAddMonoidHom (α := G i) d).ker where
  toFun x i := ⟨x.val i, congrFun x.property i⟩
  invFun y := ⟨fun i => (y i).val, funext fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem nsmulKernelPiEquiv_val {I : Type*} (G : I → Type*) [∀ i, AddCommGroup (G i)]
    (d : ℕ) (x : (nsmulAddMonoidHom (α := ∀ i, G i) d).ker) (i : I) :
    (nsmulKernelPiEquiv G d x i).val = x.val i := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SubmoduleCoordinateHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

theorem submodule_basis_coordinate_height {ν κ L : Type*} [Fintype ν] [Fintype κ]
    [AddCommGroup L] [Module ℚ L] (U : Submodule ℚ L)
    (b : Basis κ ℚ U) (e : Basis ν ℚ L) {H : ℕ} (hH : 1 ≤ H)
    (hB : ∀ i j, RationalHeightLE (e.repr (b j).val i) H)
    (x : U) {K : ℕ} (hx : ∀ i, RationalHeightLE (e.repr x.val i) K) (j : κ) :
    RationalHeightLE (b.repr x j)
      ((Fintype.card ν + 1) * (rationalSolveHeight (Fintype.card κ) H * K) ^ Fintype.card ν) := by
  classical
  let B := LinearMap.toMatrix b e U.subtype
  have hBmul (w : κ → ℚ) : B *ᵥ w = e.equivFun (b.equivFun.symm w).val := by
    have h := LinearMap.toMatrix_mulVec_repr b e U.subtype (b.equivFun.symm w)
    simp only [← b.equivFun_apply, LinearEquiv.apply_symm_apply, ← e.equivFun_apply] at h
    exact h
  have hBi : Function.Injective B.mulVec := by
    intro u v huv
    rw [hBmul, hBmul] at huv
    exact b.equivFun.symm.injective (Subtype.ext (e.equivFun.injective huv))
  obtain ⟨P, hPB, hP⟩ := exists_bounded_rational_left_inverse B
    (Matrix.mulVec_injective_iff.mp hBi) hH
    (by
      intro i j
      dsimp only [B]
      rw [LinearMap.toMatrix_apply]
      exact hB i j)
  have hretract : P *ᵥ e.repr x.val = b.repr x := by
    have hrepr : B *ᵥ b.repr x = e.repr x.val :=
      LinearMap.toMatrix_mulVec_repr b e U.subtype x
    rw [← hrepr, Matrix.mulVec_mulVec, hPB, Matrix.one_mulVec]
  rw [← congrFun hretract j]
  exact rationalHeightLE_sum (fun i => P j i * e.repr x.val i)
    (fun i => (hP j i).mul (hx i))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnnormalizedTensorL1
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem tensor_density_l1_le_prod_error {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (f g : ∀ i, X i → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (hg : ∀ i, Integrable (g i) (μ i))
    (hf0 : ∀ i x, 0 ≤ f i x) (hg0 : ∀ i x, 0 ≤ g i x)
    (hmass : ∀ i, (∫ x, f i x ∂μ i) = 1)
    (ε : I → ℝ) (he : ∀ i, (∫ x, |f i x - g i x| ∂μ i) ≤ ε i) :
    (∫ x, |(∏ i, f i (x i)) - ∏ i, g i (x i)| ∂Measure.pi μ) ≤
      (∏ i, (1 + ε i)) - 1 := by
  let H := fun i x => f i x + |f i x - g i x|
  have hH (i) : Integrable (H i) (μ i) := (hf i).add ((hf i).sub (hg i)).abs
  have hF := Integrable.fintype_prod_dep hf
  have hG := Integrable.fintype_prod_dep hg
  have hHH := Integrable.fintype_prod_dep hH
  have hbound := integral_mono (hF.sub hG).abs (hHH.sub hF)
    (fun x => abs_prod_sub_prod_le_envelope Finset.univ (fun i => f i (x i))
      (fun i => g i (x i)) (fun i _ => hf0 i _) (fun i _ => hg0 i _))
  change (∫ x, |(∏ i, f i (x i)) - ∏ i, g i (x i)| ∂Measure.pi μ) ≤
    ∫ x, (∏ i, H i (x i)) - ∏ i, f i (x i) ∂Measure.pi μ at hbound
  rw [integral_sub hHH hF, integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod] at hbound
  simp only [hmass, Finset.prod_const_one] at hbound
  refine hbound.trans (sub_le_sub_right ?_ 1)
  apply Finset.prod_le_prod₀
  · intro i _
    exact integral_nonneg (fun x => add_nonneg (hf0 i x) (abs_nonneg _))
  · intro i _
    change (∫ x, f i x + |f i x - g i x| ∂μ i) ≤ 1 + ε i
    have hd : Integrable (fun x => |f i x - g i x|) (μ i) := ((hf i).sub (hg i)).abs
    rw [integral_add (hf i) hd, hmass]
    linarith [he i]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SmallTensorDensityError
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem prod_one_add_error_le_exp {I : Type*} [Fintype I]
    (ε : I → ℝ) (hε : ∀ i, 0 ≤ ε i) :
    (∏ i, (1 + ε i)) ≤ Real.exp (∑ i, ε i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i _ => by linarith [hε i])
    (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (ε i))

theorem tensor_density_l1_le_twice_sum {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (f g : ∀ i, X i → ℝ) (hf : ∀ i, Integrable (f i) (μ i))
    (hg : ∀ i, Integrable (g i) (μ i))
    (hf0 : ∀ i x, 0 ≤ f i x) (hg0 : ∀ i x, 0 ≤ g i x)
    (hmass : ∀ i, (∫ x, f i x ∂μ i) = 1)
    (ε : I → ℝ) (he : ∀ i, (∫ x, |f i x - g i x| ∂μ i) ≤ ε i)
    (hsmall : (∑ i, ε i) ≤ 1) :
    (∫ x, |(∏ i, f i (x i)) - ∏ i, g i (x i)| ∂Measure.pi μ) ≤ 2 * ∑ i, ε i := by
  have hε (i) : 0 ≤ ε i := (integral_nonneg (fun _ => abs_nonneg _)).trans (he i)
  have hsum : 0 ≤ ∑ i, ε i := Finset.sum_nonneg (fun i _ => hε i)
  have hexp := Real.abs_exp_sub_one_le (x := ∑ i, ε i)
    (by simpa only [abs_of_nonneg hsum] using hsmall)
  rw [abs_of_nonneg hsum] at hexp
  exact (tensor_density_l1_le_prod_error μ f g hf hg hf0 hg0 hmass ε he).trans
    ((sub_le_sub_right (prod_one_add_error_le_exp ε hε) 1).trans
      ((le_abs_self _).trans hexp))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CyclicAffineCharacterPhase
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier

theorem character_sub (x y : Circle) : character (x - y) = character x / character y := by
  have hne : character y ≠ 0 := by
    intro h
    have hn := norm_character y
    rw [h, norm_zero] at hn
    norm_num at hn
  apply (eq_div_iff hne).mpr
  rw [← character_add, sub_add_cancel]

theorem exists_real_character_phase {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ r : ℝ, character (r : Circle) = z := by
  let c : _root_.Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
  rw [AddCircle.homeomorphCircle_apply] at ht
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨r, congrArg (fun c : _root_.Circle => (c : ℂ)) ht⟩

end Erdos3.CircleFourier

namespace Erdos3.CyclicBohr

variable {N : ℕ} [NeZero N]

theorem exists_real_frequency_phase (r : ZMod N) :
    ∃ theta : ℝ, ∀ x : ZMod N,
      CircleFourier.character (((x.val : ℝ) * theta : ℝ) : CircleFourier.Circle) = character r x := by
  obtain ⟨theta, htheta⟩ := CircleFourier.exists_real_character_phase (norm_character r 1)
  refine ⟨theta, ?_⟩
  intro x
  have hphase : (((x.val : ℝ) * theta : ℝ) : CircleFourier.Circle) =
      x.val • (theta : CircleFourier.Circle) := by
    simpa only [nsmul_eq_mul] using
      (AddCircle.coe_nsmul (p := (1 : ℝ)) (n := x.val) (x := theta))
  rw [hphase, CircleFourier.character_nsmul, htheta]
  calc
    _ = character r (x.val • (1 : ZMod N)) := (AddChar.map_nsmul_eq_pow _ _ _).symm
    _ = character r x := by simp

theorem real_frequency_phase_sub {r : ZMod N} {theta : ℝ}
    (htheta : ∀ x : ZMod N,
      CircleFourier.character (((x.val : ℝ) * theta : ℝ) : CircleFourier.Circle) = character r x)
    (x z : ZMod N) :
    CircleFourier.character ((((x.val : ℝ) - (z.val : ℝ)) * theta : ℝ) : CircleFourier.Circle) =
      character r (x - z) := by
  rw [sub_mul, AddCircle.coe_sub, CircleFourier.character_sub, htheta, htheta,
    AddChar.map_sub_eq_div]

theorem exists_real_frequency_phases (B : Set N) :
    ∃ theta : B.frequencies → ℝ, ∀ x z : ZMod N, ∀ r : B.frequencies,
      CircleFourier.character ((((x.val : ℝ) - (z.val : ℝ)) * theta r : ℝ) : CircleFourier.Circle) =
        character r (x - z) := by
  classical
  choose theta htheta using (fun r : B.frequencies => exists_real_frequency_phase (r : ZMod N))
  exact ⟨theta, fun x z r => real_frequency_phase_sub (htheta r) x z⟩

end Erdos3.CyclicBohr

end

section

namespace Erdos3

open scoped BigOperators

theorem CircleFourier.character_affine_integer_combination
    {I : Type*} [Fintype I] (a t : ℝ) (b : I → ℝ) (x : I → ℤ) :
    character ((t * (a + ∑ i, (x i : ℝ) * b i) : ℝ) : Circle) =
      character ((t * a : ℝ) : Circle) *
        ∏ i, character ((t * b i : ℝ) : Circle) ^ (x i) := by
  classical
  have hcoe (v : I → ℝ) : ((∑ i, v i : ℝ) : Circle) = ∑ i, (v i : Circle) :=
    map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) v Finset.univ
  rw [mul_add, Finset.mul_sum, AddCircle.coe_add, character_add, hcoe, character_fintype_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← character_zsmul, ← AddCircle.coe_zsmul]
  congr 1
  congr 1
  simp only [zsmul_eq_mul]
  ring

theorem exists_affine_cyclic_character_phase {I : Type*} [Fintype I]
    {N : ℕ} [NeZero N] (ξ : (I → ℤ) →+ ZMod N) (ξ₀ : ZMod N) :
    ∃ (a : ℝ) (b : I → ℝ), ∀ (x : I → ℤ) (n : ZMod N),
      CircleFourier.character
        (((n.val : ℝ) * (a + ∑ i, (x i : ℝ) * b i) : ℝ) : CircleFourier.Circle) =
          AddChar.zmodAddEquiv (ξ₀ + ξ x) n := by
  classical
  obtain ⟨a, ha⟩ := CyclicBohr.exists_real_frequency_phase ξ₀
  choose b hb using fun i => CyclicBohr.exists_real_frequency_phase (ξ (Pi.single i 1))
  simp only [CyclicBohr.character] at ha hb
  refine ⟨a, b, ?_⟩
  intro x n
  have hx : ξ x = ∑ i, (x i) • ξ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    simp only [map_zsmul]
  rw [CircleFourier.character_affine_integer_combination, ha n, hx]
  simp only [map_add, map_sum, map_zsmul, AddChar.add_apply, AddChar.sum_apply,
    AddChar.zsmul_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hb i n]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ChordBoxCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def chordBoxCutoff (a : ℝ) (h : ℝ≥0) (z : ι → ℂ) : ℝ :=
  ∏ i, linearCutoff a h ‖1 - z i‖

theorem chordBoxCutoff_range (a : ℝ) (h : ℝ≥0) (z : ι → ℂ) :
    0 ≤ chordBoxCutoff a h z ∧ chordBoxCutoff a h z ≤ 1 := by
  exact ⟨Finset.prod_nonneg (fun i _ => (linearCutoff_range a h _).1),
    Finset.prod_le_one₀ (fun i _ => (linearCutoff_range a h _).1)
      (fun i _ => (linearCutoff_range a h _).2)⟩

theorem chordBoxCutoff_eq_one (a : ℝ) (h : ℝ≥0) (hh : 0 < h)
    (z : ι → ℂ) (hz : ∀ i, ‖1 - z i‖ ≤ a) : chordBoxCutoff a h z = 1 := by
  exact Finset.prod_eq_one (fun i _ => linearCutoff_eq_one a h hh (hz i))

theorem chordBoxCutoff_eq_zero (a : ℝ) (h : ℝ≥0) (z : ι → ℂ)
    (hz : ∃ i, a + (h : ℝ) ≤ ‖1 - z i‖) : chordBoxCutoff a h z = 0 := by
  classical
  obtain ⟨i, hi⟩ := hz
  exact Finset.prod_eq_zero (Finset.mem_univ i) (linearCutoff_eq_zero a h hi)

theorem chordBoxCutoff_mono_center {a b : ℝ} (hab : a ≤ b) (h : ℝ≥0) (z : ι → ℂ) :
    chordBoxCutoff a h z ≤ chordBoxCutoff b h z := by
  exact Finset.prod_le_prod₀ (fun i _ => (linearCutoff_range a h _).1)
    (fun i _ => linearCutoff_mono_center hab h _)

theorem chordBoxCutoff_lipschitz (a : ℝ) (h : ℝ≥0) (hh : 0 < h) :
    LipschitzWith (Fintype.card ι * h⁻¹) (chordBoxCutoff (ι := ι) a h) := by
  have hsingle : LipschitzWith h⁻¹ (fun z : ℂ => linearCutoff a h ‖1 - z‖) := by
    simpa only [Function.comp_def, mul_one, dist_eq_norm] using
      (linearCutoff_lipschitz a h hh).comp (LipschitzWith.dist_right (1 : ℂ))
  apply LipschitzWith.of_dist_le_mul
  intro z w
  have hcoord (i : ι) :
      |linearCutoff a h ‖1 - z i‖ - linearCutoff a h ‖1 - w i‖| ≤
        (h⁻¹ : ℝ≥0) * dist z w := by
    have hi := hsingle.dist_le_mul (z i) (w i)
    rw [Real.dist_eq] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist z w i) (by positivity))
  have hprod := abs_finset_prod_sub_prod_le Finset.univ
    (fun i => linearCutoff a h ‖1 - z i‖) (fun i => linearCutoff a h ‖1 - w i‖)
    (B := 1) (δ := (h⁻¹ : ℝ≥0) * dist z w) le_rfl (by positivity)
    (fun i _ => by rw [abs_of_nonneg (linearCutoff_range a h _).1]; exact (linearCutoff_range a h _).2)
    (fun i _ => by rw [abs_of_nonneg (linearCutoff_range a h _).1]; exact (linearCutoff_range a h _).2)
    (fun i _ => hcoord i)
  rw [Real.dist_eq]
  apply hprod.trans_eq
  simp only [Finset.card_univ, one_pow, mul_one, NNReal.coe_mul, NNReal.coe_natCast]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.EuclideanDerivativeProjection
noncomputable section
namespace OAI

section

namespace Erdos3

theorem euclideanDerivativeLattice_shortSpan_projection
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i)
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 1 ≤ R)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → κ → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hlarge : ∀ i, (3 * R) ^ (Fintype.card σ - 1) < δ * T i) :
    let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T
      (fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne') scale hscale Y A l hl
    (shortVectorSpan Λ ρ).map ((LinearMap.fst ℝ (σ → ℝ) (κ → ℝ)).comp
      productEuclideanEquiv.symm.toLinearMap) = ⊤ := by
  let hT0 : ∀ i, 0 < T i := fun i => lt_of_lt_of_le zero_lt_one (hT i)
  let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
  let Λ := euclideanDerivativeLattice T (fun i => (hT0 i).ne') scale hscale Y A l hl
  let π₀ := (LinearMap.fst ℝ (σ → ℝ) (κ → ℝ)).comp productEuclideanEquiv.symm.toLinearMap
  let e := coordinateScaleEquiv T (fun i => (hT0 i).ne')
  let π := e.toLinearMap.comp π₀
  have hspan := integer_points_span_eq_top_of_density H T R δ hT hR
    (fun h hh => derivativeGridPoint_shift_bound T hT0 scale Y _ h (r h) R (hnorm h hh))
    hdense hlarge
  have hmap : (shortVectorSpan Λ ρ).map π = ⊤ := by
    apply shortVectorSpan_map_eq_top_of_spanning_integer_images Λ π H ρ hspan
    intro h hh
    let v := derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)
    refine ⟨productEuclideanEquiv v, ?_, ?_, ?_⟩
    · apply (productEuclideanEquiv_mem_derivativeLattice T
        (fun i => (hT0 i).ne') scale hscale Y A l hl v).mpr
      rw [← SetLike.mem_coe, derivativeLattice_carrier]
      exact derivativeGridPoint_mem T scale Y _ l h (r h) (hr h hh)
    · exact (productEuclideanEquiv_norm_le v).trans
        (mul_le_mul_of_nonneg_left (hnorm h hh) (Nat.cast_nonneg _))
    · change e (LinearMap.fst ℝ (σ → ℝ) (κ → ℝ)
        (productEuclideanEquiv.symm (productEuclideanEquiv v))) = _
      rw [LinearEquiv.symm_apply_apply]
      funext i
      exact mul_div_cancel₀ (h i : ℝ) (hT0 i).ne'
  have hmap' : ((shortVectorSpan Λ ρ).map π₀).map e.toLinearMap = ⊤ := by
    simpa only [← Submodule.map_comp] using hmap
  exact (Submodule.map_eq_top_iff (e := e)).mp hmap'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EuclideanDerivativeCovolume
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shortVectorLattice_covolume_le
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (R N : ℝ) (hR : 0 ≤ R) (hN : 0 < N)
    (P : Finset (shortVectorLattice Λ R))
    (hP : ∀ p ∈ P, ‖(p : shortVectorSpan Λ R)‖ ≤ R) (hcard : N ≤ (P.card : ℝ)) :
    ZLattice.covolume (shortVectorLattice Λ R) ≤
      (((finrank ℝ (shortVectorSpan Λ R) : ℝ) + 2) * R) ^
        finrank ℝ (shortVectorSpan Λ R) / N := by
  let d := finrank ℝ (shortVectorSpan Λ R)
  have hpack := shortVectorLattice_covolume_packing Λ R P hP
  have hvol := euclidean_closedBall_volume_le (E := shortVectorSpan Λ R)
    (R + (d : ℝ) * R / 2) (by positivity)
  have he : 2 * (R + (d : ℝ) * R / 2) = ((d : ℝ) + 2) * R := by ring
  rw [he] at hvol
  have hcov : 0 ≤ ZLattice.covolume (shortVectorLattice Λ R) :=
    (ZLattice.covolume_pos (shortVectorLattice Λ R) volume).le
  apply (le_div_iff₀ hN).mpr
  calc
    ZLattice.covolume (shortVectorLattice Λ R) * N =
        N * ZLattice.covolume (shortVectorLattice Λ R) := mul_comm _ _
    _ ≤ (P.card : ℝ) * ZLattice.covolume (shortVectorLattice Λ R) :=
      mul_le_mul_of_nonneg_right hcard hcov
    _ ≤ _ := hpack.trans hvol

theorem shortVectorLattice_covolume_le_of_points
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (R N : ℝ) (hR : 0 ≤ R) (hN : 0 < N)
    (P : Finset E) (hP : ∀ p ∈ P, p ∈ Λ ∧ ‖p‖ ≤ R) (hcard : N ≤ (P.card : ℝ)) :
    ZLattice.covolume (shortVectorLattice Λ R) ≤
      (((finrank ℝ (shortVectorSpan Λ R) : ℝ) + 2) * R) ^
        finrank ℝ (shortVectorSpan Λ R) / N := by
  classical
  let f : P → shortVectorLattice Λ R := fun p =>
    ⟨⟨p.val, mem_shortVectorSpan Λ R (hP p.val p.property).1 (hP p.val p.property).2⟩,
      (hP p.val p.property).1⟩
  have hf : Function.Injective f := by
    intro p q hpq
    exact Subtype.ext (congrArg (fun z : shortVectorLattice Λ R => z.val.val) hpq)
  let Q : Finset (shortVectorLattice Λ R) := Finset.univ.image f
  have hQcard : Q.card = P.card := by
    rw [Finset.card_image_of_injective _ hf]
    simp
  have hQ : ∀ q ∈ Q, ‖(q : shortVectorSpan Λ R)‖ ≤ R := by
    intro q hq
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    exact (hP p.val p.property).2
  exact shortVectorLattice_covolume_le Λ R N hR hN Q hQ (hQcard ▸ hcard)

end Erdos3

end

section

namespace Erdos3

open Module

theorem euclideanDerivativeLattice_covolume_le
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (R N : ℝ) (hR : 0 ≤ R) (hN : 0 < N)
    (P : Finset ((σ → ℝ) × (κ → ℝ)))
    (hP : ∀ v ∈ P,
      v ∈ derivativeGridPoints T scale Y (LinearMap.toMatrix' A.toLinearMap) l ∧ ‖v‖ ≤ R)
    (hcard : N ≤ (P.card : ℝ)) :
    let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T hT scale hscale Y A l hl
    ZLattice.covolume (shortVectorLattice Λ ρ) ≤
      (((finrank ℝ (shortVectorSpan Λ ρ) : ℝ) + 2) * ρ) ^
        finrank ℝ (shortVectorSpan Λ ρ) / N := by
  obtain ⟨Q, hQcard, hQ⟩ := exists_bounded_euclideanDerivativeLattice_family
    T hT scale hscale Y A l hl R P hP
  apply shortVectorLattice_covolume_le_of_points _ _ N
    (mul_nonneg (Nat.cast_nonneg _) hR) hN Q hQ
  simpa only [hQcard] using hcard

end Erdos3

end

end OAI
end

