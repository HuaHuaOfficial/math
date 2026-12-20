import Conjectures.Erdos.ProgressionsPort.G0064

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.ControlledJointGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem integrable_snd_probability {Z X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (f : X → ℝ) (hf : Integrable f ν) :
    Integrable (fun x : Z × X => f x.2) (μ.prod ν) := by
  simpa only [one_mul] using
    (integrable_const (1 : ℝ) : Integrable (fun _ : Z => (1 : ℝ)) μ).mul_prod hf

theorem integral_snd_probability {Z X : Type*}
    [MeasurableSpace Z] [MeasurableSpace X]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (f : X → ℝ) (hf : Integrable f ν) :
    (∫ x : Z × X, f x.2 ∂μ.prod ν) = ∫ x, f x ∂ν := by
  rw [integral_prod _ (integrable_snd_probability μ ν f hf)]
  simp

theorem retained_density_test_error {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f ν) (hgi : Integrable g ν)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (T : Z × X → Y) (hT : Measurable T) (φ : Y → ℝ) (hφ : Measurable φ)
    {B : ℝ} (hb : ∀ y, ‖φ y‖ ≤ B) :
    |(∫ y, φ y ∂(μ.prod (realDensityMeasure ν f)).map T) -
      ∫ y, φ y ∂(μ.prod (realDensityMeasure ν g)).map T| ≤
      B * ∫ x, |f x - g x| ∂ν := by
  rw [integral_map hT.aemeasurable hφ.aestronglyMeasurable,
    integral_map hT.aemeasurable hφ.aestronglyMeasurable,
    realDensityMeasure_prod_right μ ν f hf,
    realDensityMeasure_prod_right μ ν g hg,
    realDensityMeasure_integral (μ.prod ν) (fun x : Z × X => f x.2)
      (hf.comp measurable_snd) (fun x => hf0 x.2),
    realDensityMeasure_integral (μ.prod ν) (fun x : Z × X => g x.2)
      (hg.comp measurable_snd) (fun x => hg0 x.2)]
  have he := density_bounded_test_error (μ.prod ν)
    (fun x => f x.2) (fun x => g x.2)
    (integrable_snd_probability μ ν f hfi) (integrable_snd_probability μ ν g hgi)
    (fun x => φ (T x)) (hφ.comp hT) (fun x => hb (T x))
  rwa [integral_snd_probability μ ν (fun x => |f x - g x|) (hfi.sub hgi).abs] at he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem pmf_real_integral_count {X : Type*} [Countable X]
    [MeasurableSpace X] [MeasurableSingletonClass X] (p : PMF X) :
    (∫ x, (p x).toReal ∂Measure.count) = 1 := by
  rw [integral_countable (pmf_real_integrable p)]
  simpa only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    using pmf_real_mass p

theorem independentPMF_count_density {I : Type*} [Fintype I]
    {X : I → Type*} [∀ i, Countable (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : ∀ i, PMF (X i)) :
    Measure.pi (fun i => (p i).toMeasure) =
      realDensityMeasure (Measure.pi (fun i => (Measure.count : Measure (X i))))
        (fun x => ∏ i, (p i (x i)).toReal) := by
  simp_rw [pmf_realDensity_count]
  exact realDensityMeasure_pi (fun i => (Measure.count : Measure (X i)))
    (fun i x => (p i x).toReal) (fun i => pmf_real_integrable (p i))
    (fun _ _ => ENNReal.toReal_nonneg)

private theorem grid_error_of_density
    {I Z Y : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    (f g : ∀ i, X i → ℝ)
    (hfm : ∀ i, Measurable (f i)) (hgm : ∀ i, Measurable (g i))
    (hf : ∀ i, Integrable (f i) (ν i)) (hg : ∀ i, Integrable (g i) (ν i))
    (hf0 : ∀ i x, 0 ≤ f i x) (hg0 : ∀ i x, 0 ≤ g i x)
    (hf1 : ∀ i, (∫ x, f i x ∂ν i) = 1) (ε : I → ℝ)
    (he : ∀ i, (∫ x, |f i x - g i x| ∂ν i) ≤ ε i) (hsmall : (∑ i, ε i) ≤ 1)
    (T : Z × (∀ i, X i) → Y) (hT : Measurable T)
    (φ : Y → ℝ) (hφ : Measurable φ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y, ‖φ y‖ ≤ B)
    (τ : Measure (∀ i, X i))
    (hτ : τ = realDensityMeasure (Measure.pi ν) (fun x => ∏ i, f i (x i))) :
    |(∫ y, φ y ∂(μ.prod τ).map T) -
      ∫ y, φ y ∂(μ.prod (realDensityMeasure (Measure.pi ν)
        (fun x => ∏ i, g i (x i)))).map T| ≤ B * (2 * ∑ i, ε i) := by
  subst τ
  have ht := retained_density_test_error μ (Measure.pi ν)
    (fun x => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i))
    (Finset.measurable_prod _ (fun i _ => (hfm i).comp (measurable_pi_apply i)))
    (Finset.measurable_prod _ (fun i _ => (hgm i).comp (measurable_pi_apply i)))
    (Integrable.fintype_prod_dep hf) (Integrable.fintype_prod_dep hg)
    (fun x => Finset.prod_nonneg (fun i _ => hf0 i (x i)))
    (fun x => Finset.prod_nonneg (fun i _ => hg0 i (x i))) T hT φ hφ hb
  exact ht.trans (mul_le_mul_of_nonneg_left
    (tensor_density_l1_le_twice_sum ν f g hf hg hf0 hg0 hf1 ε he hsmall) hB)

theorem independentPMF_retained_grid_error {I Z Y : Type*} [Fintype I]
    {X : I → Type*} [∀ i, Countable (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (p : ∀ i, PMF (X i)) (g : ∀ i, X i → ℝ)
    (hg : ∀ i, Integrable (g i) Measure.count) (hg0 : ∀ i x, 0 ≤ g i x)
    (ε : I → ℝ)
    (he : ∀ i, (∫ x, |(p i x).toReal - g i x| ∂Measure.count) ≤ ε i)
    (hsmall : (∑ i, ε i) ≤ 1)
    (T : Z × (∀ i, X i) → Y) (hT : Measurable T)
    (φ : Y → ℝ) (hφ : Measurable φ) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y, ‖φ y‖ ≤ B) :
    |(∫ y, φ y ∂(μ.prod (Measure.pi (fun i => (p i).toMeasure))).map T) -
      ∫ y, φ y ∂(μ.prod (realDensityMeasure
        (Measure.pi (fun i => (Measure.count : Measure (X i))))
        (fun x => ∏ i, g i (x i)))).map T| ≤ B * (2 * ∑ i, ε i) := by
  exact grid_error_of_density μ (fun i => (Measure.count : Measure (X i)))
    (fun i x => (p i x).toReal) g
    (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _)
    (fun i => pmf_real_integrable (p i)) hg (fun _ _ => ENNReal.toReal_nonneg) hg0
    (fun i => pmf_real_integral_count (p i)) ε he hsmall T hT φ hφ hB hb
    (Measure.pi (fun i => (p i).toMeasure)) (independentPMF_count_density p)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem realDensityMeasure_integral_complex {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (φ : X → ℂ) :
    (∫ x, φ x ∂realDensityMeasure μ f) = ∫ x, (f x : ℂ) * φ x ∂μ := by
  unfold realDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hf0 _), Complex.real_smul]

theorem density_bounded_complex_test_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (φ : X → ℂ) (hφ : Measurable φ) {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) :
    ‖(∫ x, (f x : ℂ) * φ x ∂μ) - ∫ x, (g x : ℂ) * φ x ∂μ‖ ≤
      B * ∫ x, |f x - g x| ∂μ := by
  have hfi : Integrable (fun x => (f x : ℂ) * φ x) μ :=
    hf.ofReal.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hgi : Integrable (fun x => (g x : ℂ) * φ x) μ :=
    hg.ofReal.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  rw [← integral_sub hfi hgi]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, B * |f x - g x| ∂μ := by
      apply integral_mono (hfi.sub hgi).norm ((hf.sub hg).abs.const_mul B)
      intro x
      change ‖(f x : ℂ) * φ x - (g x : ℂ) * φ x‖ ≤ B * |f x - g x|
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      simpa only [mul_comm B] using mul_le_mul_of_nonneg_left (hb x) (abs_nonneg (f x - g x))
    _ = _ := integral_const_mul _ _

theorem retained_density_complex_test_error {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (f g : X → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfi : Integrable f ν) (hgi : Integrable g ν)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (T : Z × X → Y) (hT : Measurable T) (φ : Y → ℂ) (hφ : Measurable φ)
    {B : ℝ} (hb : ∀ y, ‖φ y‖ ≤ B) :
    ‖(∫ y, φ y ∂(μ.prod (realDensityMeasure ν f)).map T) -
      ∫ y, φ y ∂(μ.prod (realDensityMeasure ν g)).map T‖ ≤ B * ∫ x, |f x - g x| ∂ν := by
  rw [integral_map hT.aemeasurable hφ.aestronglyMeasurable,
    integral_map hT.aemeasurable hφ.aestronglyMeasurable,
    realDensityMeasure_prod_right μ ν f hf, realDensityMeasure_prod_right μ ν g hg,
    realDensityMeasure_integral_complex (μ.prod ν) (fun x : Z × X => f x.2)
      (hf.comp measurable_snd) (fun x => hf0 x.2),
    realDensityMeasure_integral_complex (μ.prod ν) (fun x : Z × X => g x.2)
      (hg.comp measurable_snd) (fun x => hg0 x.2)]
  have he := density_bounded_complex_test_error (μ.prod ν) (fun x => f x.2) (fun x => g x.2)
    (integrable_snd_probability μ ν f hfi) (integrable_snd_probability μ ν g hgi)
    (fun x => φ (T x)) (hφ.comp hT) (fun x => hb (T x))
  rwa [integral_snd_probability μ ν (fun x => |f x - g x|) (hfi.sub hgi).abs] at he

private theorem grid_complex_error_of_density
    {I Z Y : Type*} [Fintype I] {X : I → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) [IsProbabilityMeasure μ] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    (f g : ∀ i, X i → ℝ)
    (hfm : ∀ i, Measurable (f i)) (hgm : ∀ i, Measurable (g i))
    (hf : ∀ i, Integrable (f i) (ν i)) (hg : ∀ i, Integrable (g i) (ν i))
    (hf0 : ∀ i x, 0 ≤ f i x) (hg0 : ∀ i x, 0 ≤ g i x)
    (hf1 : ∀ i, (∫ x, f i x ∂ν i) = 1) (ε : I → ℝ)
    (he : ∀ i, (∫ x, |f i x - g i x| ∂ν i) ≤ ε i) (hsmall : (∑ i, ε i) ≤ 1)
    (T : Z × (∀ i, X i) → Y) (hT : Measurable T)
    (φ : Y → ℂ) (hφ : Measurable φ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y, ‖φ y‖ ≤ B)
    (τ : Measure (∀ i, X i))
    (hτ : τ = realDensityMeasure (Measure.pi ν) (fun x => ∏ i, f i (x i))) :
    ‖(∫ y, φ y ∂(μ.prod τ).map T) -
      ∫ y, φ y ∂(μ.prod (realDensityMeasure (Measure.pi ν)
        (fun x => ∏ i, g i (x i)))).map T‖ ≤ B * (2 * ∑ i, ε i) := by
  subst τ
  have ht := retained_density_complex_test_error μ (Measure.pi ν)
    (fun x => ∏ i, f i (x i)) (fun x => ∏ i, g i (x i))
    (Finset.measurable_prod _ (fun i _ => (hfm i).comp (measurable_pi_apply i)))
    (Finset.measurable_prod _ (fun i _ => (hgm i).comp (measurable_pi_apply i)))
    (Integrable.fintype_prod_dep hf) (Integrable.fintype_prod_dep hg)
    (fun x => Finset.prod_nonneg (fun i _ => hf0 i (x i)))
    (fun x => Finset.prod_nonneg (fun i _ => hg0 i (x i))) T hT φ hφ hb
  exact ht.trans (mul_le_mul_of_nonneg_left
    (tensor_density_l1_le_twice_sum ν f g hf hg hf0 hg0 hf1 ε he hsmall) hB)

theorem independentPMF_retained_complex_grid_error {I Z Y : Type*} [Fintype I]
    {X : I → Type*} [∀ i, Countable (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSpace Z] [MeasurableSpace Y]
    (μ : Measure Z) [IsProbabilityMeasure μ] (p : ∀ i, PMF (X i)) (g : ∀ i, X i → ℝ)
    (hg : ∀ i, Integrable (g i) Measure.count) (hg0 : ∀ i x, 0 ≤ g i x)
    (ε : I → ℝ) (he : ∀ i, (∫ x, |(p i x).toReal - g i x| ∂Measure.count) ≤ ε i)
    (hsmall : (∑ i, ε i) ≤ 1) (T : Z × (∀ i, X i) → Y) (hT : Measurable T)
    (φ : Y → ℂ) (hφ : Measurable φ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y, ‖φ y‖ ≤ B) :
    ‖(∫ y, φ y ∂(μ.prod (Measure.pi (fun i => (p i).toMeasure))).map T) -
      ∫ y, φ y ∂(μ.prod (realDensityMeasure
        (Measure.pi (fun i => (Measure.count : Measure (X i))))
        (fun x => ∏ i, g i (x i)))).map T‖ ≤ B * (2 * ∑ i, ε i) := by
  exact grid_complex_error_of_density μ (fun i => (Measure.count : Measure (X i)))
    (fun i x => (p i x).toReal) g
    (fun _ => measurable_of_countable _) (fun _ => measurable_of_countable _)
    (fun i => pmf_real_integrable (p i)) hg (fun _ _ => ENNReal.toReal_nonneg) hg0
    (fun i => pmf_real_integral_count (p i)) ε he hsmall T hT φ hφ hB hb
    (Measure.pi (fun i => (p i).toMeasure)) (independentPMF_count_density p)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem count_finite_sum_le_integral {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (f : X → ℝ) (hf : Integrable f Measure.count)
    (hf0 : ∀ x, 0 ≤ f x) (s : Finset X) :
    (∑ x ∈ s, f x) ≤ ∫ x, f x ∂Measure.count := by
  have hs : Summable f := by
    simpa only [Real.norm_of_nonneg (hf0 _)] using integrable_count_iff.mp hf
  rw [integral_countable hf]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  exact hs.sum_le_tsum s (fun x _ => hf0 x)

theorem independentPMF_finite_test_error {Q : Type*} [Fintype Q]
    {X : Q → Type*} [∀ q, Countable (X q)]
    [∀ q, MeasurableSpace (X q)] [∀ q, MeasurableSingletonClass (X q)]
    (p : ∀ q, PMF (X q)) (g : ∀ q, X q → ℝ)
    (hg : ∀ q, Integrable (g q) Measure.count) (hg0 : ∀ q x, 0 ≤ g q x)
    (ε : Q → ℝ) (he : ∀ q, (∫ x, |(p q x).toReal - g q x| ∂Measure.count) ≤ ε q)
    (hsmall : (∑ q, ε q) ≤ 1) (s : Finset (∀ q, X q)) (φ : (∀ q, X q) → ℂ)
    (hφ : ∀ x ∈ s, ‖φ x‖ ≤ 1) :
    ‖(∑ x ∈ s, ((∏ q, (p q (x q)).toReal : ℝ) : ℂ) * φ x) -
      (∑ x ∈ s, ((∏ q, g q (x q) : ℝ) : ℂ) * φ x)‖ ≤ 2 * ∑ q, ε q := by
  have hi : Integrable (fun x : ∀ q, X q => |(∏ q, (p q (x q)).toReal) - ∏ q, g q (x q)|) Measure.count := by
    rw [← pi_count_measure]
    exact ((Integrable.fintype_prod_dep (fun q => pmf_real_integrable (p q))).sub
      (Integrable.fintype_prod_dep hg)).abs
  have hn := norm_masked_density_sum_sub_le s (fun x => ∏ q, (p q (x q)).toReal)
    (fun x => ∏ q, g q (x q)) (fun _ => 1) φ (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ _ => by norm_num) hφ
  simp only [one_mul] at hn
  apply hn.trans
  apply (count_finite_sum_le_integral _ hi (fun _ => abs_nonneg _) s).trans
  rw [← pi_count_measure]
  exact tensor_density_l1_le_twice_sum (fun q => (Measure.count : Measure (X q)))
    (fun q x => (p q x).toReal) g (fun q => pmf_real_integrable (p q)) hg
    (fun _ _ => ENNReal.toReal_nonneg) hg0 (fun q => pmf_real_integral_count (p q)) ε he hsmall

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem conditionalPMF_retained_grid_error {Ω I Z Y : Type*} [Fintype Ω] [Fintype I]
    {X : I → Type*} [∀ i, Countable (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    [MeasurableSpace Z] [MeasurableSpace Y]
    (q : FiniteProbabilityWeights Ω) (μ : Ω → Measure Z) [∀ ω, IsProbabilityMeasure (μ ω)]
    (p : Ω → ∀ i, PMF (X i)) (g : Ω → ∀ i, X i → ℝ) (ε : Ω → I → ℝ)
    (hg : ∀ ω, q.weight ω ≠ 0 → ∀ i, Integrable (g ω i) Measure.count)
    (hg0 : ∀ ω, q.weight ω ≠ 0 → ∀ i x, 0 ≤ g ω i x)
    (he : ∀ ω, q.weight ω ≠ 0 → ∀ i,
      (∫ x, |(p ω i x).toReal - g ω i x| ∂Measure.count) ≤ ε ω i)
    (hsmall : ∀ ω, q.weight ω ≠ 0 → (∑ i, ε ω i) ≤ 1)
    (T : Ω → Z × (∀ i, X i) → Y) (hT : ∀ ω, Measurable (T ω))
    (φ : Ω → Y → ℂ) (hφ : ∀ ω, Measurable (φ ω)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ ω y, ‖φ ω y‖ ≤ B) :
    ‖q.complexMean (fun ω => ∫ y, φ ω y ∂((μ ω).prod
        (Measure.pi (fun i => (p ω i).toMeasure))).map (T ω)) -
      q.complexMean (fun ω => ∫ y, φ ω y ∂((μ ω).prod (realDensityMeasure
        (Measure.pi (fun i => (Measure.count : Measure (X i))))
        (fun x => ∏ i, g ω i (x i)))).map (T ω))‖ ≤
      q.mean (fun ω => B * (2 * ∑ i, ε ω i)) := by
  apply q.norm_complexMean_sub_le
  intro ω hω
  exact independentPMF_retained_complex_grid_error (μ ω) (p ω) (g ω) (hg ω hω) (hg0 ω hω)
    (ε ω) (he ω hω) (hsmall ω hω) (T ω) (hT ω) (φ ω) (hφ ω) hB (hb ω)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem gridDensityTest_independent {Q : Type*} [Fintype Q]
    (I : Q → Type*) [∀ q, Fintype (I q)]
    (ρ : ∀ q, (I q → ℝ) → ℝ) (H : Q → ℝ)
    (mask : ∀ q, (I q → ℤ) → ℝ) (grid : Finset ((Σ q, I q) → ℤ))
    (φ : ((Σ q, I q) → ℤ) → ℂ) :
    gridDensityTest (J := Σ q, I q) (fun x => ∏ q, ρ q (fun i => x ⟨q, i⟩)) 0 (fun j => H j.1)
      grid (fun v => ∏ q, mask q (fun i => v ⟨q, i⟩)) φ =
        ∑ v ∈ grid, ((∏ q, mask q (fun i => v ⟨q, i⟩) *
          ρ q (fun i => (v ⟨q, i⟩ : ℝ) / H q) / H q^Fintype.card (I q) : ℝ) : ℂ) * φ v := by
  have hprod : (∏ j : Σ q, I q, H j.1) = ∏ q, H q^Fintype.card (I q) := by
    rw [Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ]
  unfold gridDensityTest
  rw [hprod, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro v _
  simp only [rectangularLatticePoint, Pi.zero_apply, sub_zero, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Complex.ofReal_div, Complex.ofReal_mul]
  ring

theorem independentPMF_grid_test_error {Q : Type*} [Fintype Q]
    (I : Q → Type*) [∀ q, Fintype (I q)]
    (p : ∀ q, PMF (I q → ℤ)) (ρ : ∀ q, (I q → ℝ) → ℝ)
    (H : Q → ℝ) (mask : ∀ q, (I q → ℤ) → ℝ) (ε : Q → ℝ)
    (hg : ∀ q, Integrable (fun v => mask q v * ρ q (fun i => (v i : ℝ) / H q) /
      H q^Fintype.card (I q)) Measure.count)
    (hg0 : ∀ q v, 0 ≤ mask q v * ρ q (fun i => (v i : ℝ) / H q) / H q^Fintype.card (I q))
    (he : ∀ q, (∫ v, |(p q v).toReal - mask q v * ρ q (fun i => (v i : ℝ) / H q) /
      H q^Fintype.card (I q)| ∂Measure.count) ≤ ε q)
    (hsmall : (∑ q, ε q) ≤ 1) (grid : Finset ((Σ q, I q) → ℤ))
    (φ : ((Σ q, I q) → ℤ) → ℂ) (hφ : ∀ v ∈ grid, ‖φ v‖ ≤ 1) :
    ‖(∑ v ∈ grid, ((∏ q, (p q (fun i => v ⟨q, i⟩)).toReal : ℝ) : ℂ) * φ v) -
      gridDensityTest (J := Σ q, I q) (fun x => ∏ q, ρ q (fun i => x ⟨q, i⟩)) 0 (fun j => H j.1)
        grid (fun v => ∏ q, mask q (fun i => v ⟨q, i⟩)) φ‖ ≤ 2 * ∑ q, ε q := by
  classical
  let E : ((Σ q, I q) → ℤ) ↪ (∀ q, I q → ℤ) :=
    ⟨fun v q i => v ⟨q, i⟩, fun v w h => funext (fun j => congrFun (congrFun h j.1) j.2)⟩
  have htest : ∀ x ∈ grid.map E, ‖φ (fun j => x j.1 j.2)‖ ≤ 1 := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
    exact hφ v hv
  have hc := independentPMF_finite_test_error p
    (fun q v => mask q v * ρ q (fun i => (v i : ℝ) / H q) / H q^Fintype.card (I q))
    hg hg0 ε he hsmall (grid.map E) (fun x => φ (fun j => x j.1 j.2)) htest
  rw [gridDensityTest_independent]
  have hround (v : (Σ q, I q) → ℤ) : (fun j => E v j.1 j.2) = v := by
    funext j
    cases j
    rfl
  have hE (v : (Σ q, I q) → ℤ) (q) : E v q = fun i => v ⟨q, i⟩ := rfl
  simp only [Finset.sum_map] at hc
  simp only [hround] at hc
  simpa only [hE] using hc

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem fixed_mixed_output_grid_error {I J : Type*} [Fintype I] [Fintype J]
    (select : J ↪ I) (f g : (I → ℝ) → ℝ) {Kf Kg : ℝ≥0} (R : ℝ≥0)
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hfs : ∀ v, (R : ℝ) < ‖v‖ → f v = 0)
    (hgs : ∀ v, (R : ℝ) < ‖v‖ → g v = 0)
    (hfg : Integrable (fun v => f v - g v)) {ε : ℝ}
    (he : (∫ v, |f v - g v|) ≤ ε)
    (a S : (UnselectedColumn select → ℝ) → J → ℝ)
    (hS : ∀ v j, 0 < S v j) {mesh M : ℝ}
    (hmesh0 : 0 ≤ mesh) (hmesh1 : mesh ≤ 1) (hmesh : ∀ v j, 1 / S v j ≤ mesh)
    (grid : (UnselectedColumn select → ℝ) → Finset (J → ℤ))
    (mask : (UnselectedColumn select → ℝ) → (J → ℤ) → ℝ)
    (φ : (UnselectedColumn select → ℝ) → (J → ℤ) → ℂ)
    (hM : 0 ≤ M) (hmask : ∀ v k, k ∈ grid v → |mask v k| ≤ M)
    (hφ : ∀ v k, k ∈ grid v → ‖φ v k‖ ≤ 1) :
    ‖∫ v, gridDensityTest (selectedOutputSlice select f v) (a v) (S v)
        (grid v) (mask v) (φ v) -
      gridDensityTest (selectedOutputSlice select g v) (a v) (S v)
        (grid v) (mask v) (φ v)‖ ≤
      M * (ε + (2 * (R : ℝ)) ^ Fintype.card (UnselectedColumn select) *
        ((2 * (R : ℝ) + 2) ^ Fintype.card J * ((Kf : ℝ) + Kg) * mesh)) := by
  have hi := integrable_snd_probability (Measure.dirac ()) volume (fun v => f v - g v) hfg
  have he' : (∫ p : Unit × (I → ℝ), |f p.2 - g p.2| ∂(Measure.dirac ()).prod volume) ≤ ε := by
    rw [integral_snd_probability (Measure.dirac ()) volume (fun v => |f v - g v|) hfg.abs]
    exact he
  have ht := mixed_output_grid_error select (Measure.dirac ()) (fun _ => f) (fun _ => g) R
    (Filter.Eventually.of_forall (fun _ => ⟨hf, hg, hfs, hgs⟩)) hi he'
    (fun p => a p.2) (fun p => S p.2) (fun p => hS p.2)
    hmesh0 hmesh1 (fun p => hmesh p.2) (fun p => grid p.2)
    (fun p => mask p.2) (fun p => φ p.2) hM (fun p => hmask p.2) (fun p => hφ p.2)
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).integral_map] at ht
  exact ht

end Erdos3

end

section

namespace Erdos3

theorem coefficientGridBoxFactor_le_exp (i j : ℕ) {C R b : ℝ}
    (hb : 0 ≤ b) (hC0 : 0 ≤ C) (hR0 : 0 ≤ R)
    (hC : C ≤ Real.exp b) (hR : R ≤ Real.exp b) :
    coefficientGridBoxFactor i j C R ≤ Real.exp ((i : ℝ) * (j + 2 * b + 3)) := by
  have hj : (j : ℝ) ≤ Real.exp (j : ℝ) := by linarith [Real.add_one_le_exp (j : ℝ)]
  have hprod : (j : ℝ) * C * R ≤ Real.exp (j + 2 * b) := by
    calc
      _ ≤ Real.exp (j : ℝ) * Real.exp b * Real.exp b := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hone : 1 ≤ Real.exp (j + 2 * b) := Real.one_le_exp_iff.mpr (by positivity)
  have hthree : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hbase : 2 * (j * C * R) + 1 ≤ Real.exp (j + 2 * b + 3) := by
    rw [Real.exp_add]
    nlinarith [Real.exp_pos (j + 2 * b)]
  calc
    _ ≤ (Real.exp (j + 2 * b + 3)) ^ i := pow_le_pow_left₀ (by positivity) hbase i
    _ = _ := (Real.exp_nat_mul _ _).symm

theorem coefficientGridReplacementScale_le {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {C R b t ε L : ℝ} (h : ℕ)
    (hb : 0 ≤ b) (hC0 : 0 ≤ C) (hR0 : 0 ≤ R) (hε : 0 < ε) (hL : 0 ≤ L)
    (hC : C ≤ Real.exp b) (hR : R ≤ Real.exp b) :
    coefficientGridReplacementScale s C R b t ε L h ≤
      Real.exp (coefficientLogAllowance (Fintype.card I) (Fintype.card (UnselectedColumn s))
        (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card (UnselectedColumn s)) b t) +
          (Fintype.card I : ℝ) * (Fintype.card J + 2 * b + 3)) *
        (1 + ε⁻¹) * L ^ (h * (Fintype.card I + 1)) := by
  let q : ℝ := (Fintype.card I : ℝ) * (Fintype.card J + 2 * b + 3)
  have hbox : coefficientGridBoxFactor (Fintype.card I) (Fintype.card J) C R ≤ Real.exp q :=
    coefficientGridBoxFactor_le_exp _ _ hb hC0 hR0 hC hR
  have hone : 1 ≤ Real.exp q := Real.one_le_exp_iff.mpr (by dsimp [q]; positivity)
  have hfac : 1 + coefficientGridBoxFactor (Fintype.card I) (Fintype.card J) C R / ε ≤
      Real.exp q * (1 + ε⁻¹) := by
    rw [div_eq_mul_inv, mul_add, mul_one]
    exact add_le_add hone (mul_le_mul_of_nonneg_right hbox (inv_nonneg.mpr hε.le))
  rw [coefficientGridReplacementScale_eq, Real.exp_add]
  calc
    _ ≤ _ * (Real.exp q * (1 + ε⁻¹)) * L ^ (h * (Fintype.card I + 1)) := by
      gcongr
    _ = _ := by dsimp only [q]; ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem affineCoefficientGrid_joint_tolerance {Ω K Z Y : Type*} [Fintype Ω] [Fintype K]
    {O J : K → Type*} [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
    [∀ k, Fintype (J k)] [∀ k, DecidableEq (J k)]
    [MeasurableSpace Z] [MeasurableSpace Y]
    (q : FiniteProbabilityWeights Ω) (μ : Ω → Measure Z) [∀ ω, IsProbabilityMeasure (μ ω)]
    (A : Ω → ∀ k, Matrix (O k) (J k) ℤ) (s : ∀ k, O k ↪ J k)
    (hA : ∀ ω k, ((A ω k).submatrix id (s k)).det ≠ 0)
    (S : ∀ k, J k → ℝ) (hS : ∀ k j, 0 < S k j) (H L C U G : K → ℝ) (h : K → ℕ)
    (ctrl : ∀ ω, q.weight ω ≠ 0 → ∀ k,
      CoefficientFiberControl (A ω k) (s k) (S k) (H k) (L k) (h k) (C k) (U k) (G k))
    (hL : ∀ k, 0 < L k) (hH : ∀ k, 0 < H k) (hH1 : ∀ k, 1 ≤ H k)
    (hC0 : ∀ k, 0 ≤ C k) (hU0 : ∀ k, 0 ≤ U k) (hG0 : ∀ k, 0 ≤ G k)
    (c w : ∀ k, J k → ℝ) (hw : ∀ k j, 0 < w k j) (δ : K → ℝ≥0) (hδ : ∀ k, 0 < δ k)
    (hwidth : ∀ k j, (δ k : ℝ) ≤ w k j) (R b t ε : K → ℝ)
    (hR0 : ∀ k, 0 ≤ R k) (hsupport : ∀ k j, |c k j| + w k j ≤ R k)
    (hb : ∀ k, 0 ≤ b k) (ht : ∀ k, 0 ≤ t k) (hε : ∀ k, 0 < ε k)
    (hG : ∀ k, G k ≤ Real.exp (b k)) (hU : ∀ k, U k ≤ Real.exp (b k))
    (hC : ∀ k, C k ≤ Real.exp (b k)) (hR : ∀ k, R k ≤ Real.exp (b k))
    (hi : ∀ k, (δ k : ℝ)⁻¹ ≤ Real.exp (t k))
    (hlarge : ∀ k, coefficientGridReplacementScale (s k) (C k) (R k) (b k) (t k)
      (ε k) (L k) (h k) ≤ H k) (hsmall : (∑ k, ε k) ≤ 1)
    (F : Ω → Z × (∀ k, O k → ℤ) → Y) (hF : ∀ ω, Measurable (F ω))
    (φ : Ω → Y → ℂ) (hφ : ∀ ω, Measurable (φ ω)) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ ω y, ‖φ ω y‖ ≤ B) :
    ∃ hZ : ∀ k, 0 < coefficientWeightSum (affineProductProfile (c k) (w k)) (S k),
      ‖q.complexMean (fun ω => ∫ y, φ ω y ∂((μ ω).prod (Measure.pi (fun k =>
          (coefficientImagePMF (A ω k) (affineProductProfile (c k) (w k))
            (affineProductProfile_nonneg (c k) (w k) (hw k)) (S k) (hS k)
            (affineProductProfile_zero_outside (c k) (w k) (hw k) (hR0 k) (hsupport k))
            (hZ k)).toMeasure))).map (F ω)) -
        q.complexMean (fun ω => ∫ y, φ ω y ∂((μ ω).prod (realDensityMeasure
          (Measure.pi (fun k => (Measure.count : Measure (O k → ℤ))))
          (fun x => ∏ k, coefficientGridProxy (A ω k) (s k) (hA ω k) (S k) (fun _ => H k)
            (hS k) (fun _ => hH k) (affineProductProfile (c k) (w k)) (x k)))).map (F ω))‖ ≤
        B * (2 * ∑ k, ε k) := by
  classical
  obtain ⟨ω₀, hω₀⟩ := finiteProbability_exists_nonzero_weight q
  have hrow (ω : Ω) (hω : q.weight ω ≠ 0) (k : K) :=
    affineCoefficientGrid_tolerance (A ω k) (s k) (S k) (hS k) (h k) (ctrl ω hω k)
      (hL k) (hH k) (hH1 k) (hC0 k) (hU0 k) (hG0 k)
      (c k) (w k) (hw k) (hδ k) (hwidth k) (hR0 k) (hsupport k)
      (hb k) (ht k) (hε k) (hG k) (hU k) (hC k) (hR k) (hi k) (hlarge k)
  choose hZ hzero using hrow ω₀ hω₀
  refine ⟨hZ, ?_⟩
  let p : Ω → ∀ k, PMF (O k → ℤ) := fun ω k =>
    coefficientImagePMF (A ω k) (affineProductProfile (c k) (w k))
      (affineProductProfile_nonneg (c k) (w k) (hw k)) (S k) (hS k)
      (affineProductProfile_zero_outside (c k) (w k) (hw k) (hR0 k) (hsupport k)) (hZ k)
  let g : Ω → ∀ k, (O k → ℤ) → ℝ := fun ω k =>
    coefficientGridProxy (A ω k) (s k) (hA ω k) (S k) (fun _ => H k)
      (hS k) (fun _ => hH k) (affineProductProfile (c k) (w k))
  have hgi (ω) (hω : q.weight ω ≠ 0) (k) : Integrable (g ω k) Measure.count :=
    coefficientGridProxy_integrable_of_control (A ω k) (s k) (S k) (hS k) (h k) (ctrl ω hω k)
      (hH k) (hC0 k) (affineProductProfile (c k) (w k)) (hR0 k)
      (affineProductProfile_zero_outside (c k) (w k) (hw k) (hR0 k) (hsupport k))
  have hg0 (ω) (_hω : q.weight ω ≠ 0) (k) (v) : 0 ≤ g ω k v :=
    coefficientGridProxy_nonneg (A ω k) (s k) (hA ω k) (S k) (fun _ => H k)
      (hS k) (fun _ => hH k) _ (affineProductProfile_nonneg (c k) (w k) (hw k)) v
  have he (ω) (hω : q.weight ω ≠ 0) (k) :
      (∫ v, |(p ω k v).toReal - g ω k v| ∂Measure.count) ≤ ε k := by
    obtain ⟨_, he⟩ := hrow ω hω k
    exact he
  have herr := conditionalPMF_retained_grid_error q μ p g (fun _ => ε)
    hgi hg0 he (fun _ _ => hsmall) F hF φ hφ hB hbound
  simpa only [q.mean_const] using herr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.JointSamplerProductivity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

namespace FiniteProbabilityWeights

theorem productive_mass_lower_bound {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (score : Ω → ℝ) (bad : Finset Ω)
    {a : ℝ} (ha : 0 ≤ a) (hscore : ∀ x, score x ≤ 1) :
    p.mean score - a - p.mass bad ≤
      p.mass (Finset.univ.filter (fun x => x ∉ bad ∧ a ≤ score x)) := by
  classical
  let productive := Finset.univ.filter (fun x => x ∉ bad ∧ a ≤ score x)
  have hpoint (x : Ω) : score x ≤ a + (if x ∈ productive then 1 else 0) +
      (if x ∈ bad then 1 else 0) := by
    by_cases hb : x ∈ bad
    · simp only [hb, ite_true]
      split_ifs <;> linarith [hscore x]
    · by_cases hs : a ≤ score x
      · have hp : x ∈ productive := by simp [productive, hb, hs]
        simp only [hb, hp, ite_true, ite_false]
        linarith [hscore x]
      · have hp : x ∉ productive := by simp [productive, hs]
        simp only [hb, hp, ite_false, add_zero]
        linarith
  have h := p.mean_mono hpoint
  rw [p.mean_add, p.mean_add, p.mean_const, p.mean_indicator, p.mean_indicator] at h
  linarith

end FiniteProbabilityWeights

theorem exists_productive_sampler_center {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω) (score : C → Ω → ℝ) (bad : C → Finset Ω)
    {σ : ℝ} (hσ : 0 < σ)
    (hscore : ∀ c x, score c x ≤ 1)
    (hbad : ∀ c, (law c).mass (bad c) ≤ σ / 16)
    (hint : Integrable (fun c => (law c).mean (score c)) μ)
    (hmean : 7 * σ / 8 ≤ ∫ c, (law c).mean (score c) ∂μ) :
    ∃ c, σ / 4 ≤ (law c).mass
      (Finset.univ.filter (fun x => x ∉ bad c ∧ σ / 2 ≤ score c x)) := by
  classical
  have hex : ∃ c, 13 * σ / 16 < (law c).mean (score c) := by
    by_contra! h
    have hi := integral_mono hint (integrable_const (13 * σ / 16)) h
    rw [integral_const, probReal_univ, one_smul] at hi
    linarith
  obtain ⟨c, hc⟩ := hex
  refine ⟨c, ?_⟩
  have hmass := (law c).productive_mass_lower_bound (score c) (bad c)
    (by positivity : 0 ≤ σ / 2) (hscore c)
  linarith [hbad c]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

theorem exists_productive_injective_center {C Ω R Y : Type*}
    [MeasurableSpace C] [Fintype Ω] [Fintype R]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω) (sites : FiniteProbabilityWeights R)
    (image : Ω → R → Y) (test : Y → ℝ)
    {σ η parent : ℝ} (hσ : 0 < σ) (hη : η ≤ σ / 8) (hparent : σ ≤ parent)
    (htest : ∀ y, test y ≤ 1)
    (hint : ∀ r, Integrable (fun c => (law c).mean (fun z => test (image z r))) μ)
    (hmarginal : ∀ r, parent - η ≤ ∫ c, (law c).mean (fun z => test (image z r)) ∂μ)
    (hcollision : ∀ c, (law c).mean (fun z => noninjectivityIndicator (image z)) ≤ σ / 16) :
    ∃ c, σ / 4 ≤ (law c).mass (Finset.univ.filter (fun z =>
      Function.Injective (image z) ∧ σ / 2 ≤ sites.mean (fun r => test (image z r)))) := by
  let score := fun z => sites.mean (fun r => test (image z r))
  let bad := Finset.univ.filter (fun z => ¬Function.Injective (image z))
  have hscore (z) : score z ≤ 1 := by
    calc
      _ ≤ sites.mean (fun _ => 1) := sites.mean_mono (fun r => htest _)
      _ = 1 := sites.mean_const 1
  have hbad (c) : (law c).mass bad ≤ σ / 16 := by
    rw [← (law c).mean_indicator]
    convert hcollision c using 1
    congr 1
    funext z
    by_cases hz : Function.Injective (image z) <;> simp [bad, hz, noninjectivityIndicator]
  have he (c) : (law c).mean score =
      sites.mean (fun r => (law c).mean (fun z => test (image z r))) :=
    (law c).mean_comm sites (fun z r => test (image z r))
  have hi : Integrable (fun c => (law c).mean score) μ := by
    simp_rw [he]
    exact sites.mean_integrable μ _ hint
  have havg : 7 * σ / 8 ≤ ∫ c, (law c).mean score ∂μ := by
    simp_rw [he]
    rw [sites.integral_mean μ _ hint]
    calc
      _ ≤ parent - η := by linarith
      _ = sites.mean (fun _ => parent - η) := (sites.mean_const _).symm
      _ ≤ _ := sites.mean_mono hmarginal
  obtain ⟨c, hc⟩ := exists_productive_sampler_center μ law (fun _ => score) (fun _ => bad)
    hσ (fun _ => hscore) hbad hi havg
  refine ⟨c, ?_⟩
  simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not, score] using hc

theorem exists_productive_injective_center_of_complex_marginals {C Ω R Y : Type*}
    [MeasurableSpace C] [Fintype Ω] [Fintype R]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω) (sites : FiniteProbabilityWeights R)
    (image : Ω → R → Y) (test : Y → ℝ)
    {σ η parent : ℝ} (hσ : 0 < σ) (hη : η ≤ σ / 8) (hparent : σ ≤ parent)
    (htest : ∀ y, test y ≤ 1)
    (hint : ∀ r, Integrable
      (fun c => (law c).complexMean (fun z => (test (image z r) : ℂ))) μ)
    (hmarginal : ∀ r, ‖(∫ c, (law c).complexMean (fun z => (test (image z r) : ℂ)) ∂μ) -
      (parent : ℂ)‖ ≤ η)
    (hcollision : ∀ c, (law c).mean (fun z => noninjectivityIndicator (image z)) ≤ σ / 16) :
    ∃ c, σ / 4 ≤ (law c).mass (Finset.univ.filter (fun z =>
      Function.Injective (image z) ∧ σ / 2 ≤ sites.mean (fun r => test (image z r)))) := by
  apply exists_productive_injective_center μ law sites image test hσ hη hparent htest
  · intro r
    have hi := (hint r).re
    change Integrable (fun c => ((law c).complexMean
      (fun z => (test (image z r) : ℂ))).re) μ at hi
    simpa only [FiniteProbabilityWeights.complexMean_ofReal, Complex.ofReal_re] using hi
  · intro r
    have h := hmarginal r
    simp only [FiniteProbabilityWeights.complexMean_ofReal, integral_complex_ofReal,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  · exact hcollision

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

theorem integral_productive_sampler_mass {C Ω : Type*}
    [MeasurableSpace C] [Fintype Ω]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω) (score : C → Ω → ℝ)
    (bad : C → Finset Ω) {σ : ℝ} (hσ : 0 < σ)
    (hscore : ∀ c z, score c z ≤ 1)
    (hiScore : Integrable (fun c => (law c).mean (score c)) μ)
    (hiBad : Integrable (fun c => (law c).mass (bad c)) μ)
    (hiProductive : Integrable (fun c => (law c).mass
      (Finset.univ.filter (fun z => z ∉ bad c ∧ σ / 2 ≤ score c z))) μ)
    (hmean : 7 * σ / 8 ≤ ∫ c, (law c).mean (score c) ∂μ)
    (hbad : (∫ c, (law c).mass (bad c) ∂μ) ≤ σ / 16) :
    σ / 4 ≤ ∫ c, (law c).mass
      (Finset.univ.filter (fun z => z ∉ bad c ∧ σ / 2 ≤ score c z)) ∂μ := by
  have h := integral_mono ((hiScore.sub (integrable_const (σ / 2))).sub hiBad)
    hiProductive (fun c => (law c).productive_mass_lower_bound (score c) (bad c)
      (by positivity : 0 ≤ σ / 2) (hscore c))
  simp only [Pi.sub_apply] at h
  rw [integral_sub (f := fun c => (law c).mean (score c) - σ / 2)
      (g := fun c => (law c).mass (bad c))
      (hiScore.sub (integrable_const (σ / 2))) hiBad,
    integral_sub hiScore (integrable_const (σ / 2)),
    integral_const, probReal_univ, one_smul] at h
  linarith

theorem integral_productive_injective_mass {C Ω R Y : Type*}
    [MeasurableSpace C] [Fintype Ω] [Fintype R]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω) (sites : FiniteProbabilityWeights R)
    (image : Ω → R → Y) (test : Y → ℝ)
    {σ η parent : ℝ} (hσ : 0 < σ) (hη : η ≤ σ / 8) (hparent : σ ≤ parent)
    (htest : ∀ y, test y ≤ 1)
    (hint : ∀ r, Integrable (fun c => (law c).mean (fun z => test (image z r))) μ)
    (hmarginal : ∀ r, parent - η ≤ ∫ c, (law c).mean (fun z => test (image z r)) ∂μ)
    (hiBad : Integrable (fun c => (law c).mean
      (fun z => noninjectivityIndicator (image z))) μ)
    (hiProductive : Integrable (fun c => (law c).mass (Finset.univ.filter (fun z =>
      Function.Injective (image z) ∧ σ / 2 ≤ sites.mean (fun r => test (image z r))))) μ)
    (hcollision : (∫ c, (law c).mean (fun z => noninjectivityIndicator (image z)) ∂μ) ≤ σ / 16) :
    σ / 4 ≤ ∫ c, (law c).mass (Finset.univ.filter (fun z =>
      Function.Injective (image z) ∧ σ / 2 ≤ sites.mean (fun r => test (image z r)))) ∂μ := by
  let score := fun z => sites.mean (fun r => test (image z r))
  let bad := Finset.univ.filter (fun z => ¬Function.Injective (image z))
  have hscore (z) : score z ≤ 1 := by
    calc
      _ ≤ sites.mean (fun _ => 1) := sites.mean_mono (fun r => htest _)
      _ = 1 := sites.mean_const 1
  have hbad (c) : (law c).mass bad =
      (law c).mean (fun z => noninjectivityIndicator (image z)) := by
    rw [← (law c).mean_indicator]
    congr 1
    funext z
    by_cases hz : Function.Injective (image z) <;> simp [bad, hz, noninjectivityIndicator]
  have hprod : (Finset.univ.filter (fun z => z ∉ bad ∧ σ / 2 ≤ score z)) =
      Finset.univ.filter (fun z => Function.Injective (image z) ∧
        σ / 2 ≤ sites.mean (fun r => test (image z r))) := by
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not, score]
  have he (c) : (law c).mean score =
      sites.mean (fun r => (law c).mean (fun z => test (image z r))) :=
    (law c).mean_comm sites (fun z r => test (image z r))
  have hi : Integrable (fun c => (law c).mean score) μ := by
    simp_rw [he]
    exact sites.mean_integrable μ _ hint
  have havg : 7 * σ / 8 ≤ ∫ c, (law c).mean score ∂μ := by
    simp_rw [he]
    rw [sites.integral_mean μ _ hint]
    calc
      _ ≤ parent - η := by linarith
      _ = sites.mean (fun _ => parent - η) := (sites.mean_const _).symm
      _ ≤ _ := sites.mean_mono hmarginal
  have hiBad' : Integrable (fun c => (law c).mass bad) μ := by
    simp_rw [hbad]
    exact hiBad
  have hiProd' : Integrable (fun c => (law c).mass
      (Finset.univ.filter (fun z => z ∉ bad ∧ σ / 2 ≤ score z))) μ := by
    simpa only [hprod] using hiProductive
  have hbad' : (∫ c, (law c).mass bad ∂μ) ≤ σ / 16 := by
    simpa only [hbad] using hcollision
  have h := integral_productive_sampler_mass μ law (fun _ => score) (fun _ => bad)
    hσ (fun _ => hscore) hi hiBad' hiProd' havg hbad'
  simpa only [hprod] using h

theorem integral_productive_injective_mass_of_complex_marginals {C Ω R Y : Type*}
    [MeasurableSpace C] [Fintype Ω] [Fintype R]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω) (sites : FiniteProbabilityWeights R)
    (image : Ω → R → Y) (test : Y → ℝ)
    {σ η parent : ℝ} (hσ : 0 < σ) (hη : η ≤ σ / 8) (hparent : σ ≤ parent)
    (htest : ∀ y, test y ≤ 1)
    (hint : ∀ r, Integrable
      (fun c => (law c).complexMean (fun z => (test (image z r) : ℂ))) μ)
    (hmarginal : ∀ r, ‖(∫ c, (law c).complexMean (fun z => (test (image z r) : ℂ)) ∂μ) -
      (parent : ℂ)‖ ≤ η)
    (hiBad : Integrable (fun c => (law c).mean
      (fun z => noninjectivityIndicator (image z))) μ)
    (hiProductive : Integrable (fun c => (law c).mass (Finset.univ.filter (fun z =>
      Function.Injective (image z) ∧ σ / 2 ≤ sites.mean (fun r => test (image z r))))) μ)
    (hcollision : (∫ c, (law c).mean (fun z => noninjectivityIndicator (image z)) ∂μ) ≤ σ / 16) :
    σ / 4 ≤ ∫ c, (law c).mass (Finset.univ.filter (fun z =>
      Function.Injective (image z) ∧ σ / 2 ≤ sites.mean (fun r => test (image z r)))) ∂μ := by
  apply integral_productive_injective_mass μ law sites image test hσ hη hparent htest
  · intro r
    have hi := (hint r).re
    change Integrable (fun c => ((law c).complexMean
      (fun z => (test (image z r) : ℂ))).re) μ at hi
    simpa only [FiniteProbabilityWeights.complexMean_ofReal, Complex.ofReal_re] using hi
  · intro r
    have h := hmarginal r
    simp only [FiniteProbabilityWeights.complexMean_ofReal, integral_complex_ofReal,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).1]
  · exact hiBad
  · exact hiProductive
  · exact hcollision

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MarginalTailModeling
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

theorem exists_modeling_dual_obstruction (X : Seminorm ℂ E) {S : Set E}
    (hS : Balanced ℂ S) (hSn : S.Nonempty) {R tau : ℝ} (hR : 0 < R) (htau : 0 < tau)
    (b : E) (hb : b ∉ closure (R • convexHull ℝ S + X.closedBall 0 tau)) :
    ∃ f : E →L[ℂ] ℂ, 1 < (f b).re ∧
      (∀ v, tau * ‖f v‖ ≤ X v) ∧ (∀ Q ∈ S, R * ‖f Q‖ < 1) := by
  let A : Set E := R • convexHull ℝ S + X.closedBall 0 tau
  have hconv : Convex ℝ A :=
    ((convex_convexHull ℝ S).smul R).add (X.convex_closedBall 0 tau)
  have hzS : (0 : E) ∈ convexHull ℝ S := subset_convexHull ℝ S (hS.zero_mem hSn)
  have hzR : (0 : E) ∈ R • convexHull ℝ S := by
    simpa only [smul_zero] using Set.smul_mem_smul_set (a := R) hzS
  have hzBall : (0 : E) ∈ X.closedBall 0 tau := X.mem_closedBall_self htau.le
  have hz : (0 : E) ∈ A := by
    simpa only [add_zero] using Set.add_mem_add hzR hzBall
  obtain ⟨g, u, hgu, hub⟩ := RCLike.geometric_hahn_banach_closed_point
    (𝕜 := ℂ) hconv.closure isClosed_closure hb
  have hu : 0 < u := by simpa only [map_zero, Complex.zero_re] using hgu 0 (subset_closure hz)
  let f : E →L[ℂ] ℂ := (u⁻¹ : ℝ) • g
  have hf (v : E) : (f v).re = (g v).re / u := by
    change (u⁻¹ • g v).re = _
    rw [Complex.smul_re, smul_eq_mul]
    ring
  have hfb : 1 < (f b).re := by
    rw [hf]
    exact (lt_div_iff₀ hu).mpr (by simpa using hub)
  have hfa : ∀ v ∈ A, (f v).re < 1 := by
    intro v hv
    rw [hf]
    exact (div_lt_iff₀ hu).mpr (by simpa using hgu v (subset_closure hv))
  have hballRe : ∀ v ∈ X.closedBall 0 tau, (f v).re < 1 := by
    intro v hv
    apply hfa
    simpa only [zero_add] using Set.add_mem_add hzR hv
  have hballNorm := norm_lt_of_re_lt_on_balanced f.toLinearMap
    (X.balanced_closedBall_zero tau) hballRe
  have hdual : ∀ v, tau * ‖f v‖ ≤ X v :=
    seminorm_dual_bound_of_ball X f.toLinearMap htau
      (fun v hv => hballNorm v (X.mem_closedBall_zero.mpr hv))
  have hstructRe : ∀ Q ∈ S, (((R : ℝ) • f) Q).re < 1 := by
    intro Q hQ
    have hRQ : R • Q ∈ R • convexHull ℝ S :=
      Set.smul_mem_smul_set (subset_convexHull ℝ S hQ)
    have hQA : R • Q ∈ A := by
      simpa only [add_zero] using Set.add_mem_add hRQ hzBall
    simpa only [smul_apply, ContinuousLinearMap.map_smul_of_tower] using hfa _ hQA
  have hstruct := norm_lt_of_re_lt_on_balanced ((R : ℝ) • f).toLinearMap hS hstructRe
  refine ⟨f, hfb, hdual, ?_⟩
  intro Q hQ
  have h := hstruct Q hQ
  change ‖R • f Q‖ < 1 at h
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hR] using h

theorem mem_closure_model_set_of_dual_detector (X : Seminorm ℂ E) {S : Set E}
    (hS : Balanced ℂ S) (hSn : S.Nonempty) {R tau : ℝ} (hR : 0 < R) (htau : 0 < tau)
    (b : E)
    (hdetect : ∀ f : E →L[ℂ] ℂ, 1 < (f b).re → (∀ v, tau * ‖f v‖ ≤ X v) →
      ∃ Q ∈ S, 1 ≤ R * ‖f Q‖) :
    b ∈ closure (R • convexHull ℝ S + X.closedBall 0 tau) := by
  by_contra hb
  obtain ⟨f, hfb, hdual, hsmall⟩ := exists_modeling_dual_obstruction X hS hSn hR htau b hb
  obtain ⟨Q, hQ, hlarge⟩ := hdetect f hfb hdual
  exact (hsmall Q hQ).not_ge hlarge

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem exists_uniform_convex_approximation {S : Set (Ω → ℂ)} {z : Ω → ℂ}
    (hz : z ∈ convexHull ℝ S) (hS : ∀ q ∈ S, ∀ x, ‖q x‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) :
    ∃ q : Fin n → (Ω → ℂ), (∀ i, q i ∈ S) ∧
      (𝔼 x, ‖((n : ℝ)⁻¹ • (∑ i, q i) - z) x‖ ^ 2) ≤ 1 / (n : ℝ) := by
  let e : (Ω → ℂ) ≃ₗ[ℝ] EuclideanSpace ℂ Ω :=
    (WithLp.linearEquiv 2 ℝ (Ω → ℂ)).symm
  have hz' : e z ∈ convexHull ℝ (e '' S) := by
    change e.toLinearMap z ∈ convexHull ℝ (e.toLinearMap '' S)
    rw [← e.toLinearMap.image_convexHull S]
    exact ⟨z, hz, rfl⟩
  have hS' : ∀ v ∈ e '' S, ‖v‖ ≤ Real.sqrt (Fintype.card Ω : ℝ) := by
    rintro v ⟨q, hq, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    change ‖(WithLp.toLp 2 q : EuclideanSpace ℂ Ω)‖ ^ 2 ≤ (Fintype.card Ω : ℝ)
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _x : Ω, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro x _
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (q x)) (hS q hq x) 2
      _ = _ := by simp
  obtain ⟨v, hv, hsq⟩ := exists_convex_empirical_average hz' hS' n hn
  let q : Fin n → (Ω → ℂ) := fun i => e.symm (v i)
  have hq : ∀ i, q i ∈ S := by
    intro i
    obtain ⟨w, hw, hew⟩ := hv i
    change e.symm (v i) ∈ S
    rw [← hew, e.symm_apply_apply]
    exact hw
  have hid : e ((n : ℝ)⁻¹ • (∑ i, q i) - z) =
      (n : ℝ)⁻¹ • (∑ i, v i) - e z := by
    simp only [map_sub, map_smul, map_sum, q, LinearEquiv.apply_symm_apply]
  rw [← hid, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  change ‖(WithLp.toLp 2 ((n : ℝ)⁻¹ • (∑ i, q i) - z) : EuclideanSpace ℂ Ω)‖ ^ 2 ≤
    (Fintype.card Ω : ℝ) / n at hsq
  rw [EuclideanSpace.norm_sq_eq] at hsq
  refine ⟨q, hq, ?_⟩
  rw [Fintype.expect_eq_sum_div_card]
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (div_le_div_of_nonneg_right hsq (Nat.cast_nonneg _)).trans_eq
  field_simp

theorem seminorm_sq_le_square_mean (X : Seminorm ℂ (Ω → ℂ)) {K : ℝ}
    (hX : ∀ v, X v ≤ K * (𝔼 x, ‖v x‖)) (v : Ω → ℂ) :
    (X v) ^ 2 ≤ K ^ 2 * (𝔼 x, ‖v x‖ ^ 2) := by
  have h := pow_le_pow_left₀ (apply_nonneg X v) (hX v) 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left (expect_square_le (fun x => ‖v x‖)) (sq_nonneg K))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

noncomputable def weightedEuclideanMap (p : FiniteProbabilityWeights Ω) :
    (Ω → ℂ) →ₗ[ℝ] EuclideanSpace ℂ Ω :=
  (WithLp.linearEquiv 2 ℝ (Ω → ℂ)).symm.toLinearMap.comp
    (LinearMap.pi fun x => Real.sqrt (p.weight x) • LinearMap.proj x)

theorem weightedEuclideanMap_norm_sq (p : FiniteProbabilityWeights Ω) (v : Ω → ℂ) :
    ‖weightedEuclideanMap p v‖ ^ 2 = p.mean (fun x => ‖v x‖ ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro x _
  change ‖Real.sqrt (p.weight x) • v x‖ ^ 2 = p.weight x * ‖v x‖ ^ 2
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (p.nonneg x)]

theorem exists_weighted_convex_approximation (p : FiniteProbabilityWeights Ω)
    {S : Set (Ω → ℂ)} {z : Ω → ℂ} (hz : z ∈ convexHull ℝ S)
    (hS : ∀ q ∈ S, ∀ x, ‖q x‖ ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∃ q : Fin n → (Ω → ℂ), (∀ i, q i ∈ S) ∧
      p.mean (fun x => ‖((n : ℝ)⁻¹ • (∑ i, q i) - z) x‖ ^ 2) ≤ 1 / (n : ℝ) := by
  classical
  let e := weightedEuclideanMap p
  have hz' : e z ∈ convexHull ℝ (e '' S) := by
    rw [← e.image_convexHull S]
    exact ⟨z, hz, rfl⟩
  have hS' : ∀ v ∈ e '' S, ‖v‖ ≤ 1 := by
    rintro v ⟨q, hq, rfl⟩
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    change ‖weightedEuclideanMap p q‖ ^ 2 ≤ 1 ^ 2
    rw [weightedEuclideanMap_norm_sq, one_pow]
    exact (p.mean_mono (fun x => by
      nlinarith [hS q hq x, norm_nonneg (q x)])).trans_eq (p.mean_const 1)
  obtain ⟨v, hv, hsq⟩ := exists_convex_empirical_average hz' hS' n hn
  have hpre : ∀ i, ∃ q ∈ S, e q = v i := hv
  choose q hq heq using hpre
  have hid : e ((n : ℝ)⁻¹ • (∑ i, q i) - z) =
      (n : ℝ)⁻¹ • (∑ i, v i) - e z := by
    simp only [map_sub, map_smul, map_sum, heq]
  rw [← hid, one_pow] at hsq
  exact ⟨q, hq, (weightedEuclideanMap_norm_sq p _).ge.trans hsq⟩

theorem seminorm_sq_le_weighted_square_mean (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) {K : ℝ}
    (hX : ∀ v, X v ≤ K * p.mean (fun x => ‖v x‖)) (v : Ω → ℂ) :
    (X v) ^ 2 ≤ K ^ 2 * p.mean (fun x => ‖v x‖ ^ 2) := by
  have h := pow_le_pow_left₀ (apply_nonneg X v) (hX v) 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (p.mean_square_le (fun x => ‖v x‖)) (sq_nonneg K))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

omit [DecidableEq Ω] [Nonempty Ω] in
theorem norm_uniform_inner_symm (v w : Ω → ℂ) :
    ‖𝔼 x, v x * star (w x)‖ = ‖𝔼 x, w x * star (v x)‖ := by
  have h : star (𝔼 x, v x * star (w x)) = 𝔼 x, w x * star (v x) := by
    simp [Fintype.expect_eq_sum_div_card, mul_comm]
  rw [← h, norm_star]

theorem mem_closure_model_of_uniform_detector
    (X : Seminorm ℂ (Ω → ℂ)) {S : Set (Ω → ℂ)} (hS : Balanced ℂ S) (hSn : S.Nonempty)
    {K M beta tau : ℝ} (hM : 0 < M) (hbeta : 0 < beta) (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * (𝔼 x, ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
      ∃ Q ∈ S, beta ≤ ‖𝔼 x, psi x * star (Q x)‖)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    b ∈ closure ((2 / beta : ℝ) • convexHull ℝ S + X.closedBall 0 tau) := by
  apply mem_closure_model_set_of_dual_detector X hS hSn (by positivity) htau b
  intro f hfb hdual
  have hcap := uniformDualVector_cap X f.toLinearMap htau hX hdual
  have hlarge := uniformDualVector_detectable X f.toLinearMap b hM htau hb hfb hdual
  obtain ⟨Q, hQ, hcor⟩ := hdetect (uniformDualVector f.toLinearMap) hcap hlarge.le
  rw [norm_uniform_inner_symm, ← functional_eq_uniform_inner] at hcor
  refine ⟨Q, hQ, ?_⟩
  have h := mul_le_mul_of_nonneg_left hcor (show 0 ≤ 2 / beta by positivity)
  rw [div_mul_cancel₀ 2 hbeta.ne'] at h
  exact (by norm_num : (1 : ℝ) ≤ 2).trans h

theorem exists_convex_model_of_uniform_detector
    (X : Seminorm ℂ (Ω → ℂ)) {S : Set (Ω → ℂ)} (hS : Balanced ℂ S) (hSn : S.Nonempty)
    {K M beta tau eta : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hbeta : 0 < beta)
    (htau : 0 < tau) (heta : 0 < eta)
    (hX : ∀ v, X v ≤ K * (𝔼 x, ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
      ∃ Q ∈ S, beta ≤ ‖𝔼 x, psi x * star (Q x)‖)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ z ∈ convexHull ℝ S, X (b - (2 / beta : ℝ) • z) ≤ tau + eta := by
  have hc := mem_closure_model_of_uniform_detector X hS hSn hM hbeta htau hX hdetect b hb
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hc (eta / (K + 1)) (by positivity)
  obtain ⟨v, hv, e, he, hve⟩ := Set.mem_add.mp hy
  obtain ⟨z, hz, hzv⟩ := Set.mem_smul_set.mp hv
  have hxe : X e ≤ tau := X.mem_closedBall_zero.mp he
  have hnorm : ‖b - y‖ < eta / (K + 1) := by
    simpa only [dist_eq_norm] using hdist
  have hsmall : K * ‖b - y‖ ≤ eta := by
    have h := (lt_div_iff₀ (show 0 < K + 1 by linarith)).mp hnorm
    nlinarith [norm_nonneg (b - y)]
  have hmean : (𝔼 x, ‖(b - y) x‖) ≤ ‖b - y‖ :=
    (Finset.expect_le_expect (fun x (_ : x ∈ Finset.univ) => norm_le_pi_norm (b - y) x)).trans_eq
      (Finset.expect_const Finset.univ_nonempty ‖b - y‖)
  have hxy : X (b - y) ≤ eta := (hX (b - y)).trans
    ((mul_le_mul_of_nonneg_left hmean hK).trans hsmall)
  refine ⟨z, hz, ?_⟩
  have hid : b - (2 / beta : ℝ) • z = (b - y) + e := by
    rw [← hve, ← hzv]
    abel
  rw [hid]
  exact (map_add_le_add X _ _).trans (by linarith)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_empirical_length {R K tau : ℝ} (htau : 0 < tau) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 1 + R ^ 2 * K ^ 2 / tau ^ 2 ∧
      Real.sqrt (R ^ 2 * K ^ 2 / n) < tau := by
  let t := R ^ 2 * K ^ 2 / tau ^ 2
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  let n := ⌊t⌋₊ + 1
  have hn : 0 < n := by dsimp only [n]; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlen : (n : ℝ) ≤ 1 + t := by
    dsimp only [n]
    push_cast
    linarith [Nat.floor_le ht]
  have hlt : t < (n : ℝ) := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one t
  have hprod : R ^ 2 * K ^ 2 < tau ^ 2 * n := by
    have h := (div_lt_iff₀ (pow_pos htau 2)).mp hlt
    simpa only [mul_comm] using h
  have hsmall : R ^ 2 * K ^ 2 / n < tau ^ 2 := (div_lt_iff₀ hnR).mpr hprod
  have hsquare := Real.sq_sqrt (show 0 ≤ R ^ 2 * K ^ 2 / n by positivity)
  refine ⟨n, hn, hlen, ?_⟩
  nlinarith [Real.sqrt_nonneg (R ^ 2 * K ^ 2 / n)]

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

theorem scaled_empirical_seminorm_bound (X : Seminorm ℂ (Ω → ℂ)) {K R : ℝ}
    (hR : 0 ≤ R) (hX : ∀ v, X v ≤ K * (𝔼 x, ‖v x‖))
    (v : Ω → ℂ) (n : ℕ) (hn : 0 < n) (hv : (𝔼 x, ‖v x‖ ^ 2) ≤ 1 / (n : ℝ)) :
    X (R • v) ≤ Real.sqrt (R ^ 2 * K ^ 2 / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := (seminorm_sq_le_square_mean X hX v).trans
    (mul_le_mul_of_nonneg_left hv (sq_nonneg K))
  have hsmul : X (R • v) = R * X v := by
    change (X.restrictScalars ℝ) (R • v) = _
    rw [map_smul_eq_mul, Real.norm_of_nonneg hR]
    rfl
  have hscaled : (X (R • v)) ^ 2 ≤ R ^ 2 * K ^ 2 / n := by
    rw [hsmul, mul_pow]
    have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg R)
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_assoc] using h
  have hroot := Real.sq_sqrt (show 0 ≤ R ^ 2 * K ^ 2 / n by positivity)
  exact (sq_le_sq₀ (apply_nonneg X _) (Real.sqrt_nonneg _)).mp (hscaled.trans_eq hroot.symm)

variable [DecidableEq Ω]

theorem exists_uniform_model_of_detector
    (X : Seminorm ℂ (Ω → ℂ)) {S : Set (Ω → ℂ)}
    (hS : Balanced ℂ S) (hSn : S.Nonempty) (hSbound : ∀ Q ∈ S, ∀ x, ‖Q x‖ ≤ 1)
    {K M beta tau : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hbeta : 0 < beta) (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * (𝔼 x, ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
      ∃ Q ∈ S, beta ≤ ‖𝔼 x, psi x * star (Q x)‖)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (Ω → ℂ)) (c : Fin n → ℝ) (e : Ω → ℂ),
      (∀ i, Q i ∈ S) ∧ b = (∑ i, c i • Q i) + e ∧
      (∑ i, |c i|) ≤ 2 / beta ∧ X e ≤ 2 * tau ∧
      (n : ℝ) ≤ 1 + 4 * K ^ 2 / (beta ^ 2 * tau ^ 2) := by
  let R := 2 / beta
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨n, hn, hlen, hsmall⟩ := exists_empirical_length (R := R) (K := K) htau
  let s := Real.sqrt (R ^ 2 * K ^ 2 / n)
  have hs : s < tau := hsmall
  let eta := (tau - s) / 2
  have heta : 0 < eta := by dsimp only [eta]; linarith
  obtain ⟨z, hz, hmodel⟩ := exists_convex_model_of_uniform_detector X hS hSn hK hM hbeta htau
    heta hX hdetect b hb
  obtain ⟨Q, hQ, happrox⟩ := exists_uniform_convex_approximation hz hSbound n hn
  let avg := (n : ℝ)⁻¹ • (∑ i, Q i)
  have hnoise : X (R • (avg - z)) ≤ s :=
    scaled_empirical_seminorm_bound X hR.le hX (avg - z) n hn happrox
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let c : Fin n → ℝ := fun _ => R / n
  have hstruct : (∑ i, c i • Q i) = R • avg := by
    calc
      _ = (R / (n : ℝ)) • (∑ i, Q i) := by rw [Finset.smul_sum]
      _ = _ := by dsimp only [avg]; rw [smul_smul]; congr 1
  have hcost : (∑ i, |c i|) = R := by
    simp only [c, abs_of_nonneg (div_nonneg hR.le hnR.le), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨n, hn, Q, c, b - ∑ i, c i • Q i, hQ, ?_, hcost.le, ?_, ?_⟩
  · abel
  · rw [hstruct]
    have hid : b - R • avg = (b - R • z) - R • (avg - z) := by
      rw [smul_sub]
      abel
    rw [hid]
    have h := map_sub_le_add X (b - R • z) (R • (avg - z))
    change X (b - R • z) ≤ tau + eta at hmodel
    dsimp only [eta] at hmodel
    linarith
  · have heq : R ^ 2 * K ^ 2 / tau ^ 2 = 4 * K ^ 2 / (beta ^ 2 * tau ^ 2) := by
      dsimp only [R]
      field_simp
      ring
    simpa only [heq] using hlen

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Pointwise

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem mem_closure_model_of_weighted_detector (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) {S : Set (Ω → ℂ)} (hS : Balanced ℂ S) (hSn : S.Nonempty)
    {K M beta tau : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hbeta : 0 < beta) (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * p.mean (fun x => ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
      ∃ Q ∈ S, beta ≤ ‖p.correlation psi Q‖)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    b ∈ closure ((2 / beta : ℝ) • convexHull ℝ S + X.closedBall 0 tau) := by
  apply mem_closure_model_set_of_dual_detector X hS hSn (by positivity) htau b
  intro f hfb hdual
  have hzero := modeling_dual_zero_weight p X f.toLinearMap htau hX hdual
  have hcap := weightedDualVector_cap p X f.toLinearMap hK htau hX hdual
  have hlarge := weightedDualVector_detectable p X f.toLinearMap b hM htau hb hfb hdual hzero
  obtain ⟨Q, hQ, hcor⟩ := hdetect (weightedDualVector p f.toLinearMap) hcap hlarge.le
  rw [p.norm_correlation_symm, ← functional_eq_weighted_inner p f.toLinearMap hzero] at hcor
  refine ⟨Q, hQ, ?_⟩
  have h := mul_le_mul_of_nonneg_left hcor (show 0 ≤ 2 / beta by positivity)
  rw [div_mul_cancel₀ 2 hbeta.ne'] at h
  exact (by norm_num : (1 : ℝ) ≤ 2).trans h

theorem exists_convex_model_of_weighted_detector (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) {S : Set (Ω → ℂ)} (hS : Balanced ℂ S) (hSn : S.Nonempty)
    {K M beta tau eta : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hbeta : 0 < beta)
    (htau : 0 < tau) (heta : 0 < eta)
    (hX : ∀ v, X v ≤ K * p.mean (fun x => ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
      ∃ Q ∈ S, beta ≤ ‖p.correlation psi Q‖)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ z ∈ convexHull ℝ S, X (b - (2 / beta : ℝ) • z) ≤ tau + eta := by
  have hc := mem_closure_model_of_weighted_detector p X hS hSn hK hM hbeta htau hX hdetect b hb
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hc (eta / (K + 1)) (by positivity)
  obtain ⟨v, hv, e, he, hve⟩ := Set.mem_add.mp hy
  obtain ⟨z, hz, hzv⟩ := Set.mem_smul_set.mp hv
  have hxe : X e ≤ tau := X.mem_closedBall_zero.mp he
  have hnorm : ‖b - y‖ < eta / (K + 1) := by
    simpa only [dist_eq_norm] using hdist
  have hsmall : K * ‖b - y‖ ≤ eta := by
    have h := (lt_div_iff₀ (show 0 < K + 1 by linarith)).mp hnorm
    nlinarith [norm_nonneg (b - y)]
  have hmean : p.mean (fun x => ‖(b - y) x‖) ≤ ‖b - y‖ :=
    (p.mean_mono (fun x => norm_le_pi_norm (b - y) x)).trans_eq (p.mean_const ‖b - y‖)
  have hxy : X (b - y) ≤ eta := (hX (b - y)).trans
    ((mul_le_mul_of_nonneg_left hmean hK).trans hsmall)
  refine ⟨z, hz, ?_⟩
  have hid : b - (2 / beta : ℝ) • z = (b - y) + e := by
    rw [← hve, ← hzv]
    abel
  rw [hid]
  exact (map_add_le_add X _ _).trans (by linarith)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

theorem scaled_weighted_empirical_seminorm_bound (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) {K R : ℝ} (hR : 0 ≤ R)
    (hX : ∀ v, X v ≤ K * p.mean (fun x => ‖v x‖))
    (v : Ω → ℂ) (n : ℕ) (hn : 0 < n)
    (hv : p.mean (fun x => ‖v x‖ ^ 2) ≤ 1 / (n : ℝ)) :
    X (R • v) ≤ Real.sqrt (R ^ 2 * K ^ 2 / n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq := (seminorm_sq_le_weighted_square_mean p X hX v).trans
    (mul_le_mul_of_nonneg_left hv (sq_nonneg K))
  have hsmul : X (R • v) = R * X v := by
    change (X.restrictScalars ℝ) (R • v) = _
    rw [map_smul_eq_mul, Real.norm_of_nonneg hR]
    rfl
  have hscaled : (X (R • v)) ^ 2 ≤ R ^ 2 * K ^ 2 / n := by
    rw [hsmul, mul_pow]
    have h := mul_le_mul_of_nonneg_left hsq (sq_nonneg R)
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_assoc] using h
  have hroot := Real.sq_sqrt (show 0 ≤ R ^ 2 * K ^ 2 / n by positivity)
  exact (sq_le_sq₀ (apply_nonneg X _) (Real.sqrt_nonneg _)).mp (hscaled.trans_eq hroot.symm)

variable [DecidableEq Ω]

theorem exists_weighted_model_of_detector (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) {S : Set (Ω → ℂ)}
    (hS : Balanced ℂ S) (hSn : S.Nonempty) (hSbound : ∀ Q ∈ S, ∀ x, ‖Q x‖ ≤ 1)
    {K M beta tau : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hbeta : 0 < beta) (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * p.mean (fun x => ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
      ∃ Q ∈ S, beta ≤ ‖p.correlation psi Q‖)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (Ω → ℂ)) (c : Fin n → ℝ) (e : Ω → ℂ),
      (∀ i, Q i ∈ S) ∧ b = (∑ i, c i • Q i) + e ∧
      (∑ i, |c i|) ≤ 2 / beta ∧ X e ≤ 2 * tau ∧
      (n : ℝ) ≤ 1 + 4 * K ^ 2 / (beta ^ 2 * tau ^ 2) := by
  let R := 2 / beta
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨n, hn, hlen, hsmall⟩ := exists_empirical_length (R := R) (K := K) htau
  let s := Real.sqrt (R ^ 2 * K ^ 2 / n)
  have hs : s < tau := hsmall
  let eta := (tau - s) / 2
  have heta : 0 < eta := by dsimp only [eta]; linarith
  obtain ⟨z, hz, hmodel⟩ := exists_convex_model_of_weighted_detector p X hS hSn
    hK hM hbeta htau heta hX hdetect b hb
  obtain ⟨Q, hQ, happrox⟩ := exists_weighted_convex_approximation p hz hSbound n hn
  let avg := (n : ℝ)⁻¹ • (∑ i, Q i)
  have hnoise : X (R • (avg - z)) ≤ s :=
    scaled_weighted_empirical_seminorm_bound p X hR.le hX (avg - z) n hn happrox
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let c : Fin n → ℝ := fun _ => R / n
  have hstruct : (∑ i, c i • Q i) = R • avg := by
    calc
      _ = (R / (n : ℝ)) • (∑ i, Q i) := by rw [Finset.smul_sum]
      _ = _ := by dsimp only [avg]; rw [smul_smul]; congr 1
  have hcost : (∑ i, |c i|) = R := by
    simp only [c, abs_of_nonneg (div_nonneg hR.le hnR.le), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨n, hn, Q, c, b - ∑ i, c i • Q i, hQ, ?_, hcost.le, ?_, ?_⟩
  · abel
  · rw [hstruct]
    have hid : b - R • avg = (b - R • z) - R • (avg - z) := by
      rw [smul_sub]
      abel
    rw [hid]
    have h := map_sub_le_add X (b - R • z) (R • (avg - z))
    change X (b - R • z) ≤ tau + eta at hmodel
    dsimp only [eta] at hmodel
    linarith
  · have heq : R ^ 2 * K ^ 2 / tau ^ 2 = 4 * K ^ 2 / (beta ^ 2 * tau ^ 2) := by
      dsimp only [R]
      field_simp
      ring
    simpa only [heq] using hlen

theorem exists_finite_probability_model (p : FiniteProbabilityWeights Ω)
    (X : Seminorm ℂ (Ω → ℂ)) {S : Set (Ω → ℂ)}
    (hS : Balanced ℂ S) (hSn : S.Nonempty) (hSbound : ∀ Q ∈ S, ∀ x, ‖Q x‖ ≤ 1)
    {K M beta tau : ℝ} (hK : 0 ≤ K) (hM : 0 < M) (hbeta : 0 < beta) (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * p.mean (fun x => ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ K / tau) → tau / M ^ 2 ≤ X psi →
      ∃ Q ∈ S, beta ≤ ‖p.correlation psi Q‖)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (Ω → ℂ)) (c : Fin n → ℂ) (e : Ω → ℂ),
      (∀ i, Q i ∈ S) ∧ b = (∑ i, c i • Q i) + e ∧
      (∑ i, ‖c i‖) ≤ 2 / beta ∧ X e ≤ 2 * tau ∧
      (n : ℝ) ≤ 1 + 4 * K ^ 2 / (beta ^ 2 * tau ^ 2) := by
  obtain ⟨n, hn, Q, c, e, hQ, hb', hc, he, hlen⟩ :=
    exists_weighted_model_of_detector p X hS hSn hSbound hK hM hbeta htau hX hdetect b hb
  refine ⟨n, hn, Q, fun i => (c i : ℂ), e, hQ, ?_, ?_, he, hlen⟩
  · have hreal (i) : (c i : ℂ) • Q i = c i • Q i := by
      ext x
      exact Complex.real_smul.symm
    simpa only [hreal] using hb'
  · simpa only [Complex.norm_real, Real.norm_eq_abs] using hc

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem seminorm_mask_le (p : FiniteProbabilityWeights Ω) (G : Finset Ω)
    (X : Seminorm ℂ (Ω → ℂ)) (m : Ω → ℝ) {C C₀ : ℝ}
    (hC : 0 ≤ C) (_hC₀ : 0 ≤ C₀)
    (hX : ∀ v, X v ≤ C * p.mean (fun x => m x * ‖v x‖))
    (hgood : ∀ x ∈ G, m x ≤ C₀) (v : Ω → ℂ) :
    X (finiteMask G v) ≤ C * C₀ * p.mean (fun x => if x ∈ G then ‖v x‖ else 0) := by
  have hmean : p.mean (fun x => m x * ‖finiteMask G v x‖) ≤
      C₀ * p.mean (fun x => if x ∈ G then ‖v x‖ else 0) := by
    rw [← p.mean_const_mul]
    apply p.mean_mono
    intro x
    by_cases hx : x ∈ G
    · simpa only [finiteMask_apply, hx, ite_true] using
        mul_le_mul_of_nonneg_right (hgood x hx) (norm_nonneg (v x))
    · simp [hx]
  exact (hX _).trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hmean hC)

theorem seminorm_mask_le_condition (p : FiniteProbabilityWeights Ω) (G : Finset Ω)
    (hG : 0 < p.mass G) (X : Seminorm ℂ (Ω → ℂ)) (m : Ω → ℝ) {C C₀ : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hX : ∀ v, X v ≤ C * p.mean (fun x => m x * ‖v x‖))
    (hgood : ∀ x ∈ G, m x ≤ C₀) (v : Ω → ℂ) :
    X (finiteMask G v) ≤ C * C₀ * (p.condition G hG).mean (fun x => ‖v x‖) := by
  have h := seminorm_mask_le p G X m hC hC₀ hX hgood v
  rw [← p.mass_mul_condition_mean G hG] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC hC₀)
  exact mul_le_of_le_one_left ((p.condition G hG).mean_nonneg (fun x => norm_nonneg _))
    (p.mass_le_one G)

theorem seminorm_tail_le (p : FiniteProbabilityWeights Ω) (G : Finset Ω)
    (X : Seminorm ℂ (Ω → ℂ)) (m : Ω → ℝ) {C B : ℝ}
    (hC : 0 ≤ C) (hm : ∀ x, 0 ≤ m x)
    (hX : ∀ v, X v ≤ C * p.mean (fun x => m x * ‖v x‖))
    (v : Ω → ℂ) (hv : ∀ x, ‖v x‖ ≤ B) :
    X (v - finiteMask G v) ≤ C * B * p.mean (fun x => if x ∈ G then 0 else m x) := by
  have hmean : p.mean (fun x => m x * ‖(v - finiteMask G v) x‖) ≤
      B * p.mean (fun x => if x ∈ G then 0 else m x) := by
    rw [← p.mean_const_mul]
    apply p.mean_mono
    intro x
    by_cases hx : x ∈ G
    · simp [hx]
    · simpa only [Pi.sub_apply, finiteMask_apply, hx, ite_false, sub_zero, mul_comm B]
        using mul_le_mul_of_nonneg_left (hv x) (hm x)
  exact (hX _).trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left hmean hC)

theorem seminorm_le_mask_add_tail (p : FiniteProbabilityWeights Ω) (G : Finset Ω)
    (X : Seminorm ℂ (Ω → ℂ)) (m : Ω → ℝ) {C B : ℝ}
    (hC : 0 ≤ C) (hm : ∀ x, 0 ≤ m x)
    (hX : ∀ v, X v ≤ C * p.mean (fun x => m x * ‖v x‖))
    (v : Ω → ℂ) (hv : ∀ x, ‖v x‖ ≤ B) :
    X v ≤ X (finiteMask G v) +
      C * B * p.mean (fun x => if x ∈ G then 0 else m x) := by
  calc
    X v = X (finiteMask G v + (v - finiteMask G v)) := by congr 1; abel
    _ ≤ X (finiteMask G v) + X (v - finiteMask G v) := map_add_le_add X _ _
    _ ≤ _ := add_le_add le_rfl (seminorm_tail_le p G X m hC hm hX v hv)

omit [Fintype Ω] [DecidableEq Ω] in

theorem model_error_norm_le {ι : Type*} [Fintype ι]
    {b e : Ω → ℂ} {Q : ι → (Ω → ℂ)} {c : ι → ℝ} {M R : ℝ}
    (hb : ∀ x, ‖b x‖ ≤ M) (hQ : ∀ i x, ‖Q i x‖ ≤ 1)
    (hdecomp : b = (∑ i, c i • Q i) + e) (hc : (∑ i, |c i|) ≤ R) :
    ∀ x, ‖e x‖ ≤ M + R := by
  intro x
  have hsum : ‖(∑ i, c i • Q i) x‖ ≤ R := by
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply (norm_sum_le _ _).trans
    apply (Finset.sum_le_sum (fun i _ => ?_)).trans hc
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hQ i x)
  have he : e x = b x - (∑ i, c i • Q i) x := by
    have h := congrFun hdecomp x
    simp only [Pi.add_apply] at h
    exact eq_sub_of_add_eq' h.symm
  rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (hb x) hsum)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem exists_model_with_tail_error (p : FiniteProbabilityWeights Ω) (G : Finset Ω)
    (X : Seminorm ℂ (Ω → ℂ)) (m : Ω → ℝ) {S : Set (Ω → ℂ)}
    (hS : Balanced ℂ S) (hSn : S.Nonempty) (hSbound : ∀ Q ∈ S, ∀ x, ‖Q x‖ ≤ 1)
    {C C₀ M beta tau : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hM : 0 < M) (hbeta : 0 < beta) (htau : 0 < tau)
    (hm : ∀ x, 0 ≤ m x) (hgood : ∀ x ∈ G, m x ≤ C₀)
    (hX : ∀ v, X v ≤ C * p.mean (fun x => m x * ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ C * C₀ / tau) →
      tau / M ^ 2 ≤ X psi → ∃ Q ∈ S, beta ≤ ‖p.correlation psi Q‖)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (Ω → ℂ)) (c : Fin n → ℝ) (e : Ω → ℂ),
      (∀ i, Q i ∈ S) ∧ b = (∑ i, c i • Q i) + e ∧
      (∑ i, |c i|) ≤ 2 / beta ∧
      X e ≤ 2 * tau + C * (M + 2 / beta) *
        p.mean (fun x => if x ∈ G then 0 else m x) ∧
      (n : ℝ) ≤ 1 + 4 * (C * C₀) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  have hK : 0 ≤ C * C₀ := mul_nonneg hC hC₀
  have hR : 0 ≤ 2 / beta := by positivity
  have htail : 0 ≤ p.mean (fun x => if x ∈ G then 0 else m x) :=
    p.mean_nonneg (fun x => by split_ifs; exact le_rfl; exact hm x)
  by_cases hG : 0 < p.mass G
  · let XG := X.comp (finiteMask G)
    have hXG (v : Ω → ℂ) : XG v ≤
        (C * C₀) * (p.condition G hG).mean (fun x => ‖v x‖) :=
      seminorm_mask_le_condition p G hG X m hC hC₀ hX hgood v
    have hdetG (psi : Ω → ℂ) (hpsi : ∀ x, ‖psi x‖ ≤ C * C₀ / tau)
        (hlarge : tau / M ^ 2 ≤ XG psi) :
        ∃ Q ∈ S, beta ≤ ‖(p.condition G hG).correlation psi Q‖ := by
      have hmask : ∀ x, ‖finiteMask G psi x‖ ≤ C * C₀ / tau := by
        intro x
        by_cases hx : x ∈ G
        · simpa [hx] using hpsi x
        · simpa [hx] using div_nonneg hK htau.le
      obtain ⟨Q, hQ, hcorr⟩ := hdetect (finiteMask G psi) hmask hlarge
      refine ⟨Q, hQ, hcorr.trans ?_⟩
      rw [p.norm_correlation_mask G hG]
      exact mul_le_of_le_one_left (norm_nonneg _) (p.mass_le_one G)
    obtain ⟨n, hn, Q, c, e, hQ, hdecomp, hc, he, hlen⟩ :=
      exists_weighted_model_of_detector (p.condition G hG) XG hS hSn hSbound
        hK hM hbeta htau hXG hdetG b hb
    refine ⟨n, hn, Q, c, e, hQ, hdecomp, hc, ?_, hlen⟩
    have herror := model_error_norm_le hb (fun i => hSbound (Q i) (hQ i)) hdecomp hc
    have hglobal := seminorm_le_mask_add_tail p G X m hC hm hX e herror
    exact hglobal.trans (add_le_add he le_rfl)
  · have hmass : p.mass G = 0 := le_antisymm (le_of_not_gt hG) (p.mass_nonneg G)
    obtain ⟨Q₀, hQ₀⟩ := hSn
    refine ⟨1, by decide, fun _ => Q₀, fun _ => 0, b, fun _ => hQ₀, ?_, ?_, ?_, ?_⟩
    · simp
    · simpa using hR
    · have hmask : X (finiteMask G b) ≤ 0 := by
        have h := seminorm_mask_le p G X m hC hC₀ hX hgood b
        simpa [p.mean_mask_zero G hmass] using h
      have hglobal := seminorm_le_mask_add_tail p G X m hC hm hX b hb
      have hmono : C * M * p.mean (fun x => if x ∈ G then 0 else m x) ≤
          C * (M + 2 / beta) * p.mean (fun x => if x ∈ G then 0 else m x) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) hC) htail
      linarith
    · have hnonneg : 0 ≤ 4 * (C * C₀) ^ 2 / (beta ^ 2 * tau ^ 2) := by positivity
      simpa using (le_add_of_nonneg_right hnonneg : (1 : ℝ) ≤ 1 + _)

theorem exists_model_of_small_weighted_tail
    (p : FiniteProbabilityWeights Ω) (G : Finset Ω)
    (X : Seminorm ℂ (Ω → ℂ)) (m : Ω → ℝ) {S : Set (Ω → ℂ)}
    (hS : Balanced ℂ S) (hSn : S.Nonempty) (hSbound : ∀ Q ∈ S, ∀ x, ‖Q x‖ ≤ 1)
    {C C₀ M beta tau eta : ℝ} (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    (hM : 0 < M) (hbeta : 0 < beta) (htau : 0 < tau)
    (hm : ∀ x, 0 ≤ m x) (hgood : ∀ x ∈ G, m x ≤ C₀)
    (hX : ∀ v, X v ≤ C * p.mean (fun x => m x * ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ C * C₀ / tau) →
      tau / M ^ 2 ≤ X psi → ∃ Q ∈ S, beta ≤ ‖p.correlation psi Q‖)
    (htail : C * (M + 2 / beta) * p.mean (fun x => if x ∈ G then 0 else m x) ≤
      eta - 2 * tau)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ M) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (Ω → ℂ)) (c : Fin n → ℝ) (e : Ω → ℂ),
      (∀ i, Q i ∈ S) ∧ b = (∑ i, c i • Q i) + e ∧
      (∑ i, |c i|) ≤ 2 / beta ∧ X e ≤ eta ∧
      (n : ℝ) ≤ 1 + 4 * (C * C₀) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  obtain ⟨n, hn, Q, c, e, hQ, hdecomp, hc, he, hlen⟩ :=
    exists_model_with_tail_error p G X m hS hSn hSbound hC hC₀ hM hbeta htau
      hm hgood hX hdetect b hb
  exact ⟨n, hn, Q, c, e, hQ, hdecomp, hc, by linarith, hlen⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_model_of_marginal_excess {Ω : Type*} [Fintype Ω]
    (p q : FiniteProbabilityWeights Ω) (hp : ∀ x, 0 < p.weight x)
    (X : Seminorm ℂ (Ω → ℂ)) {S : Set (Ω → ℂ)}
    (hS : Balanced ℂ S) (hSn : S.Nonempty) (hSbound : ∀ Q ∈ S, ∀ x, ‖Q x‖ ≤ 1)
    {K C B beta tau ε : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hB : 0 < B) (hbeta : 0 < beta) (htau : 0 < tau)
    (hX : ∀ v, X v ≤ K * q.mean (fun x => ‖v x‖))
    (hdetect : ∀ psi : Ω → ℂ, (∀ x, ‖psi x‖ ≤ K * (2*C) / tau) →
      tau / B ^ 2 ≤ X psi → ∃ Q ∈ S, beta ≤ ‖p.correlation psi Q‖)
    (hexcess : p.excessMass q C ≤ ε)
    (b : Ω → ℂ) (hb : ∀ x, ‖b x‖ ≤ B) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (Ω → ℂ)) (c : Fin n → ℝ) (e : Ω → ℂ),
      (∀ i, Q i ∈ S) ∧ b = (∑ i, c i • Q i) + e ∧
      (∑ i, |c i|) ≤ 2 / beta ∧
      X e ≤ 2*tau + 2*K*(B + 2/beta)*ε ∧
      (n : ℝ) ≤ 1 + 4 * (K * (2*C)) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  let G := Finset.univ.filter (fun x => p.relativeDensity q x ≤ 2*C)
  have htail : p.mean (fun x => if x ∈ G then 0 else p.relativeDensity q x) ≤ 2*ε := by
    rw [p.relativeDensity_tail_mass q hp]
    exact FiniteProbabilityWeights.mass_above_double_cap_le_of_excess p q hexcess
  have hbound (v : Ω → ℂ) : X v ≤ K * p.mean (fun x => p.relativeDensity q x * ‖v x‖) := by
    rw [p.mean_relativeDensity q hp]
    exact hX v
  obtain ⟨n, hn, Q, c, e, hQ, hdecomp, hc, he, hlen⟩ :=
    exists_model_with_tail_error p G X (p.relativeDensity q) hS hSn hSbound hK
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hB hbeta htau
      (p.relativeDensity_nonneg q) (fun x hx => (Finset.mem_filter.mp hx).2)
      hbound hdetect b hb
  refine ⟨n, hn, Q, c, e, hQ, hdecomp, hc, ?_, hlen⟩
  have hscale : 0 ≤ K*(B + 2/beta) := by positivity
  have hsmall := mul_le_mul_of_nonneg_left htail hscale
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.JointProductiveMeasure
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (μ : Measure C) (law : C → FiniteProbabilityWeights Ω)
variable (hweight : ∀ x, Measurable (fun c => (law c).weight x))

noncomputable def centeredFiniteProbabilityMeasure : Measure (C × Ω) :=
  realDensityMeasure (μ.prod Measure.count) (centeredFiniteWeightDensity law)

include hweight

theorem centeredFiniteProbabilityMeasure_probability [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (centeredFiniteProbabilityMeasure μ law) :=
  realDensityMeasure_probability _ _ (centeredFiniteWeightDensity_integrable law hweight μ)
    (centeredFiniteWeightDensity_nonneg law) (centeredFiniteWeightDensity_integral law hweight μ)

theorem centeredFiniteProbabilityMeasure_ae_positive_weight :
    ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, 0 < (law z.1).weight z.2 := by
  exact realDensityMeasure_ae_of_support (μ.prod Measure.count) (centeredFiniteWeightDensity law)
    (centeredFiniteWeightDensity_measurable law hweight) _ (fun z hz =>
      lt_of_le_of_ne (centeredFiniteWeightDensity_nonneg law z) (Ne.symm hz))

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem centeredFinite_weight_integrable [IsFiniteMeasure μ] (x : Ω) :
    Integrable (fun c => (law c).weight x) μ :=
  Integrable.of_bound (hweight x).aestronglyMeasurable 1 (ae_of_all μ (fun c => by
    rw [Real.norm_of_nonneg ((law c).nonneg x)]
    exact centeredFiniteWeightDensity_le_one law (c, x)))

omit μ [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem centeredFinite_mean_measurable (f : C → Ω → ℝ)
    (hf : ∀ x, Measurable (fun c => f c x)) :
    Measurable (fun c => (law c).mean (f c)) :=
  Finset.measurable_sum _ (fun x _ => (hweight x).mul (hf x))

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem centeredFinite_mean_integrable (f : C → Ω → ℝ)
    (hf : ∀ x, Integrable (fun c => f c x) μ) :
    Integrable (fun c => (law c).mean (f c)) μ := by
  apply integrable_finsetSum
  intro x _
  exact (hf x).bdd_mul (hweight x).aestronglyMeasurable (ae_of_all μ (fun c => by
    rw [Real.norm_of_nonneg ((law c).nonneg x)]
    exact centeredFiniteWeightDensity_le_one law (c, x)))

theorem centeredFiniteProbabilityMeasure_integral [IsProbabilityMeasure μ]
    (f : C × Ω → ℝ) (hf : Integrable f (centeredFiniteProbabilityMeasure μ law)) :
    (∫ z, f z ∂centeredFiniteProbabilityMeasure μ law) =
      ∫ c, (law c).mean (fun x => f (c, x)) ∂μ := by
  have hi := (integrable_withDensity_iff_integrable_smul'
    (centeredFiniteWeightDensity_measurable law hweight).ennreal_ofReal
    (ae_of_all (μ.prod Measure.count) (fun _ => ENNReal.ofReal_lt_top))).mp hf
  simp only [ENNReal.toReal_ofReal (centeredFiniteWeightDensity_nonneg law _), smul_eq_mul] at hi
  rw [centeredFiniteProbabilityMeasure, realDensityMeasure_integral _ _
    (centeredFiniteWeightDensity_measurable law hweight) (centeredFiniteWeightDensity_nonneg law),
    integral_prod _ hi]
  simp only [integral_count, centeredFiniteWeightDensity, FiniteProbabilityWeights.mean]

theorem centeredFiniteProbabilityMeasure_integral_bounded [IsProbabilityMeasure μ]
    (f : C × Ω → ℝ) (hf : Measurable f) {M : ℝ} (hbound : ∀ z, ‖f z‖ ≤ M) :
    (∫ z, f z ∂centeredFiniteProbabilityMeasure μ law) =
      ∫ c, (law c).mean (fun x => f (c, x)) ∂μ := by
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  exact centeredFiniteProbabilityMeasure_integral μ law hweight f
    (Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hbound))

theorem centeredFiniteProbabilityMeasure_complexIntegral [IsProbabilityMeasure μ]
    (f : C × Ω → ℂ) (hf : Integrable f (centeredFiniteProbabilityMeasure μ law)) :
    (∫ z, f z ∂centeredFiniteProbabilityMeasure μ law) =
      ∫ c, (law c).complexMean (fun x => f (c, x)) ∂μ := by
  have hi := (integrable_withDensity_iff_integrable_smul'
    (centeredFiniteWeightDensity_measurable law hweight).ennreal_ofReal
    (ae_of_all (μ.prod Measure.count) (fun _ => ENNReal.ofReal_lt_top))).mp hf
  simp only [ENNReal.toReal_ofReal (centeredFiniteWeightDensity_nonneg law _), Complex.real_smul] at hi
  rw [centeredFiniteProbabilityMeasure, realDensityMeasure_integral_complex _ _
    (centeredFiniteWeightDensity_measurable law hweight) (centeredFiniteWeightDensity_nonneg law),
    integral_prod _ hi]
  simp only [integral_count, centeredFiniteWeightDensity, FiniteProbabilityWeights.complexMean]

theorem centeredFiniteProbabilityMeasure_complexIntegral_bounded [IsProbabilityMeasure μ]
    (f : C × Ω → ℂ) (hf : Measurable f) {M : ℝ} (hbound : ∀ z, ‖f z‖ ≤ M) :
    (∫ z, f z ∂centeredFiniteProbabilityMeasure μ law) =
      ∫ c, (law c).complexMean (fun x => f (c, x)) ∂μ := by
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  exact centeredFiniteProbabilityMeasure_complexIntegral μ law hweight f
    (Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hbound))

theorem centeredFiniteProbabilityMeasure_real_event [IsProbabilityMeasure μ]
    (event : Set (C × Ω)) (hevent : MeasurableSet event) :
    (centeredFiniteProbabilityMeasure μ law).real event =
      ∫ c, (law c).mean (fun x => if (c, x) ∈ event then 1 else 0) ∂μ := by
  rw [← integral_indicator_one (μ := centeredFiniteProbabilityMeasure μ law) hevent]
  have hmeas : Measurable (event.indicator (1 : C × Ω → ℝ)) :=
    measurable_const.indicator hevent
  have hbound (z : C × Ω) : ‖event.indicator (1 : C × Ω → ℝ) z‖ ≤ 1 := by
    by_cases hz : z ∈ event <;> simp [hz]
  rw [centeredFiniteProbabilityMeasure_integral_bounded μ law hweight _ hmeas hbound]
  rfl

theorem centeredFiniteProbabilityMeasure_real_finset_fiber [IsProbabilityMeasure μ]
    (F : Finset Ω) :
    (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ F} =
      ∫ c, (law c).mass F ∂μ := by
  have hevent : MeasurableSet {z : C × Ω | z.2 ∈ F} :=
    (Finset.measurableSet F).preimage measurable_snd
  have h := centeredFiniteProbabilityMeasure_real_event μ law hweight _ hevent
  refine h.trans (integral_congr_ae (ae_of_all μ (fun c => ?_)))
  calc
    _ = (law c).mean (fun x => if x ∈ F then 1 else 0) := by
      apply congrArg (law c).mean
      funext x
      by_cases hx : x ∈ F <;> simp [hx]
    _ = _ := (law c).mean_indicator F

omit μ law hweight in
theorem centeredFinite_finite_event_measurable (F : C → Finset Ω)
    (hF : ∀ x, MeasurableSet {c | x ∈ F c}) :
    MeasurableSet {z : C × Ω | z.2 ∈ F z.1} := by
  have hm : Measurable (fun z : C × Ω => if z.2 ∈ F z.1 then (1 : ℝ) else 0) :=
    measurable_from_prod_countable_left
      (fun x => measurable_const.ite (hF x) measurable_const)
  have he : {z : C × Ω | z.2 ∈ F z.1} =
      (fun z : C × Ω => if z.2 ∈ F z.1 then (1 : ℝ) else 0) ⁻¹' {1} := by
    ext z
    by_cases hz : z.2 ∈ F z.1 <;> simp [hz]
  rw [he]
  exact hm (measurableSet_singleton 1)

theorem centeredFiniteProbabilityMeasure_real_finite_events [IsProbabilityMeasure μ]
    (F : C → Finset Ω) (hevent : MeasurableSet {z : C × Ω | z.2 ∈ F z.1}) :
    (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ F z.1} =
      ∫ c, (law c).mass (F c) ∂μ := by
  have h := centeredFiniteProbabilityMeasure_real_event μ law hweight _ hevent
  refine h.trans (integral_congr_ae (ae_of_all μ (fun c => ?_)))
  calc
    _ = (law c).mean (fun x => if x ∈ F c then 1 else 0) := by
      apply congrArg (law c).mean
      funext x
      by_cases hx : x ∈ F c <;> simp [hx]
    _ = _ := (law c).mean_indicator (F c)

theorem centeredFiniteProbabilityMeasure_real_finite_events_of_measurable_membership
    [IsProbabilityMeasure μ] (F : C → Finset Ω)
    (hF : ∀ x, MeasurableSet {c | x ∈ F c}) :
    (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ F z.1} =
      ∫ c, (law c).mass (F c) ∂μ :=
  centeredFiniteProbabilityMeasure_real_finite_events μ law hweight F
    (centeredFinite_finite_event_measurable F hF)

omit μ [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem centeredFinite_mass_measurable (F : C → Finset Ω)
    (hF : ∀ x, MeasurableSet {c | x ∈ F c}) :
    Measurable (fun c => (law c).mass (F c)) := by
  have h := centeredFinite_mean_measurable law hweight
    (fun c x => if x ∈ F c then 1 else 0)
    (fun x => measurable_const.ite (hF x) measurable_const)
  simpa only [FiniteProbabilityWeights.mean_indicator] using h

omit [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem centeredFinite_mass_integrable [IsFiniteMeasure μ] (F : C → Finset Ω)
    (hF : ∀ x, MeasurableSet {c | x ∈ F c}) :
    Integrable (fun c => (law c).mass (F c)) μ := by
  apply Integrable.of_bound (centeredFinite_mass_measurable law hweight F hF).aestronglyMeasurable 1
  exact ae_of_all μ (fun c => by
    rw [Real.norm_of_nonneg ((law c).mass_nonneg (F c))]
    exact (law c).mass_le_one (F c))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable (μ : Measure C) [IsProbabilityMeasure μ]
variable (law : C → FiniteProbabilityWeights Ω)
variable (hweight : ∀ x, Measurable (fun c => (law c).weight x))

noncomputable def integratedFiniteProbabilityWeights : FiniteProbabilityWeights Ω where
  weight x := ∫ c, (law c).weight x ∂μ
  nonneg x := integral_nonneg (fun c => (law c).nonneg x)
  total := by
    rw [← integral_finsetSum _ (fun x _ => centeredFinite_weight_integrable μ law hweight x)]
    simp only [(law _).total, integral_const, probReal_univ, smul_eq_mul, one_mul]

@[simp] theorem integratedFiniteProbabilityWeights_weight (x : Ω) :
    (integratedFiniteProbabilityWeights μ law hweight).weight x =
      ∫ c, (law c).weight x ∂μ := rfl

theorem integratedFiniteProbabilityWeights_mean (f : Ω → ℝ) :
    (integratedFiniteProbabilityWeights μ law hweight).mean f =
      ∫ c, (law c).mean f ∂μ := by
  rw [FiniteProbabilityWeights.mean]
  simp only [integratedFiniteProbabilityWeights_weight, ← integral_mul_const]
  exact (integral_finsetSum _ (fun x _ =>
    (centeredFinite_weight_integrable μ law hweight x).mul_const (f x))).symm

theorem integratedFiniteProbabilityWeights_mass (F : Finset Ω) :
    (integratedFiniteProbabilityWeights μ law hweight).mass F =
      ∫ c, (law c).mass F ∂μ := by
  unfold FiniteProbabilityWeights.mass
  simp only [integratedFiniteProbabilityWeights_weight]
  exact (integral_finsetSum _ (fun x _ =>
    centeredFinite_weight_integrable μ law hweight x)).symm

theorem integratedFiniteProbabilityWeights_mass_eq_joint
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (F : Finset Ω) :
    (integratedFiniteProbabilityWeights μ law hweight).mass F =
      (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ F} := by
  rw [integratedFiniteProbabilityWeights_mass,
    centeredFiniteProbabilityMeasure_real_finset_fiber μ law hweight F]

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators Classical

theorem centeredFiniteProbabilityMeasure_productive_family
    {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun c => (law c).weight z))
    (productive : Finset Ω) (Qgood : C × Ω → Prop)
    (hgood : ∀ c z, 0 < (law c).weight z → Qgood (c,z))
    {τ : ℝ} (hmass : τ ≤ ∫ c, (law c).mass productive ∂μ) :
    IsProbabilityMeasure (centeredFiniteProbabilityMeasure μ law) ∧
      MeasurableSet {z : C × Ω | z.2 ∈ productive} ∧
      τ ≤ (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive} ∧
      ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, Qgood z := by
  refine ⟨centeredFiniteProbabilityMeasure_probability μ law hweight,
    (Finset.measurableSet productive).preimage measurable_snd, ?_, ?_⟩
  · rw [centeredFiniteProbabilityMeasure_real_finset_fiber μ law hweight]
    exact hmass
  · filter_upwards [centeredFiniteProbabilityMeasure_ae_positive_weight μ law hweight] with z hz
    exact hgood z.1 z.2 hz

theorem centeredFiniteProbabilityMeasure_productive_injective
    {C Ω R Y : Type*} [MeasurableSpace C] [Fintype Ω] [Fintype R]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun c => (law c).weight z))
    (sites : FiniteProbabilityWeights R) (image : Ω → R → Y) (test : Y → ℝ)
    (Qgood : C × Ω → Prop) (hgood : ∀ c z, 0 < (law c).weight z → Qgood (c,z))
    {σ η parent : ℝ} (hσ : 0 < σ) (hη : η ≤ σ / 8) (hparent : σ ≤ parent)
    (htest : ∀ y, test y ≤ 1)
    (hmarginal : ∀ r,
      Integrable (fun c => (law c).complexMean (fun z => (test (image z r) : ℂ))) μ ∧
      ‖(∫ c, (law c).complexMean (fun z => (test (image z r) : ℂ)) ∂μ) -
        (parent : ℂ)‖ ≤ η)
    (hcollision : (∫ c, (law c).mean (fun z => noninjectivityIndicator (image z)) ∂μ) ≤ σ / 16) :
    let productive := Finset.univ.filter (fun z => Function.Injective (image z) ∧
      σ / 2 ≤ sites.mean (fun r => test (image z r)))
    IsProbabilityMeasure (centeredFiniteProbabilityMeasure μ law) ∧
      MeasurableSet {z : C × Ω | z.2 ∈ productive} ∧
      σ / 4 ≤ (centeredFiniteProbabilityMeasure μ law).real {z | z.2 ∈ productive} ∧
      ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, Qgood z := by
  intro productive
  apply centeredFiniteProbabilityMeasure_productive_family μ law hweight productive Qgood hgood
  have hiBad := centeredFinite_mean_integrable μ law hweight
    (fun _ z => noninjectivityIndicator (image z)) (fun z => integrable_const _)
  have hiProd : Integrable (fun c => (law c).mass productive) μ :=
    centeredFinite_mass_integrable μ law hweight (fun _ => productive)
      (fun z => by by_cases hz : z ∈ productive <;> simp [hz])
  exact integral_productive_injective_mass_of_complex_marginals μ law sites image test
    hσ hη hparent htest (fun r => (hmarginal r).1) (fun r => (hmarginal r).2)
    hiBad hiProd hcollision

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CenteredFiniteSliceResidualEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def normalizedSliceTest {T : Type*} [Fintype T]
    (S : Finset T) (w : T → ℂ) (t : T) : ℂ :=
  ((Fintype.card T : ℂ) / S.card) * (if t ∈ S then w t else 0)

theorem normalizedSliceTest_norm_le {T : Type*} [Fintype T]
    (S : Finset T) (w : T → ℂ) {K : ℝ}
    (hsize : (Fintype.card T : ℝ) / S.card ≤ K) (hw : ∀ t, ‖w t‖ ≤ 1) (t : T) :
    ‖normalizedSliceTest S w t‖ ≤ K := by
  have hr : 0 ≤ (Fintype.card T : ℝ) / S.card := by positivity
  by_cases ht : t ∈ S
  · simp only [normalizedSliceTest, ht, ite_true, norm_mul, norm_div, Complex.norm_natCast]
    exact (mul_le_of_le_one_right hr (hw t)).trans hsize
  · simpa only [normalizedSliceTest, ht, ite_false, mul_zero, norm_zero] using hr.trans hsize

theorem normalizedSliceTest_mean {T : Type*} [Fintype T] [Nonempty T]
    (S : Finset T) (hS : S.Nonempty) (w f : T → ℂ) :
    (𝔼 t, f t * normalizedSliceTest S w t) = 𝔼 t ∈ S, f t * w t := by
  have hT : (Fintype.card T : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hS0 : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_ne_zero
  have he : (∑ t, f t * normalizedSliceTest S w t) =
      ((Fintype.card T : ℂ) / S.card) * ∑ t ∈ S, f t * w t := by
    rw [Finset.mul_sum]
    have hterm (t : T) : f t * normalizedSliceTest S w t =
        if t ∈ S then ((Fintype.card T : ℂ) / S.card) * (f t * w t) else 0 := by
      by_cases ht : t ∈ S <;> simp only [normalizedSliceTest, ht, ite_true, ite_false, mul_zero]
      ring
    simp_rw [hterm]
    simp
  rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, he]
  field_simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def sampledTestLinearMap {T X : Type*} [Fintype T]
    (F : T → X) (w : T → ℂ) : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun v := 𝔼 t, v (F t) * w t
  map_add' v u := by simp [Pi.add_apply, add_mul, Finset.expect_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply, Finset.mul_expect]

noncomputable def sampledSingleTestSeminorm {T X : Type*} [Fintype T]
    (F : T → X) (w : T → ℂ) : Seminorm ℂ (X → ℂ) :=
  (normSeminorm ℂ ℂ).comp (sampledTestLinearMap F w)

theorem sampledSingleTestSeminorm_le {T X : Type*} [Fintype T]
    (F : T → X) (w : T → ℂ) {K : ℝ} (hw : ∀ t, ‖w t‖ ≤ K) (v : X → ℂ) :
    sampledSingleTestSeminorm F w v ≤ K * (𝔼 t, ‖v (F t)‖) := by
  change ‖𝔼 t, v (F t) * w t‖ ≤ _
  rw [Finset.mul_expect]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le_expect
  intro t _
  rw [norm_mul, mul_comm K]
  exact mul_le_mul_of_nonneg_left (hw t) (norm_nonneg _)

noncomputable def sampledTestSeminorm {Ω T X : Type*} [Fintype Ω] [Fintype T]
    {J : Ω → Type*} (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (w : ∀ z, J z → T → ℂ) : Seminorm ℂ (X → ℂ) :=
  Seminorm.of (fun v => p.mean (fun z => (⨆ j, sampledSingleTestSeminorm (F z) (w z j)) v))
    (fun u v => by
      rw [← p.mean_add]
      exact p.mean_mono (fun z => map_add_le_add _ _ _))
    (fun a v => by
      simp only [map_smul_eq_mul]
      exact p.mean_const_mul ‖a‖ _)

theorem sampledSingleTestSeminorm_bddAbove {Ω T X : Type*} [Fintype T]
    {J : Ω → Type*} (F : Ω → T → X) (w : ∀ z, J z → T → ℂ)
    {K : ℝ} (hw : ∀ z j t, ‖w z j t‖ ≤ K) (z : Ω) :
    BddAbove (Set.range (fun j => sampledSingleTestSeminorm (F z) (w z j))) := by
  apply Seminorm.bddAbove_range_iff.mpr
  intro v
  refine ⟨K * (𝔼 t, ‖v (F z t)‖), ?_⟩
  rintro _ ⟨j, rfl⟩
  exact sampledSingleTestSeminorm_le (F z) (w z j) (hw z j) v

theorem sampledTestSeminorm_apply {Ω T X : Type*} [Fintype Ω] [Fintype T]
    {J : Ω → Type*} (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (w : ∀ z, J z → T → ℂ) {K : ℝ} (hw : ∀ z j t, ‖w z j t‖ ≤ K) (v : X → ℂ) :
    sampledTestSeminorm p F w v = p.mean (fun z => ⨆ j, ‖𝔼 t, v (F z t) * w z j t‖) := by
  change p.mean _ = p.mean _
  congr 1
  funext z
  rw [Seminorm.iSup_apply (sampledSingleTestSeminorm_bddAbove F w hw z)]
  rfl

theorem sampledTestSeminorm_le_siteLaw {Ω T X : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (w : ∀ z, J z → T → ℂ) {K : ℝ} (hw : ∀ z j t, ‖w z j t‖ ≤ K) (v : X → ℂ) :
    sampledTestSeminorm p F w v ≤ K * (p.siteLaw F).mean (fun x => ‖v x‖) := by
  rw [sampledTestSeminorm_apply p F w hw, p.siteLaw_mean, ← p.mean_const_mul]
  apply p.mean_mono
  intro z
  apply ciSup_le
  intro j
  exact sampledSingleTestSeminorm_le (F z) (w z j) (hw z j) v

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def sampledSliceSeminorm {Ω T X : Type*} [Fintype Ω] [Fintype T]
    {J : Ω → Type*} (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ) : Seminorm ℂ (X → ℂ) :=
  sampledTestSeminorm p F (fun z j => normalizedSliceTest (S z j) (w z j))

theorem sampledSliceSeminorm_apply {Ω T X : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T]
    {J : Ω → Type*} (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ) {K : ℝ}
    (hS : ∀ z j, (S z j).Nonempty) (hsize : ∀ z j, (Fintype.card T : ℝ) / (S z j).card ≤ K)
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1) (v : X → ℂ) :
    sampledSliceSeminorm p F S w v =
      p.mean (fun z => ⨆ j, ‖𝔼 t ∈ S z j, v (F z t) * w z j t‖) := by
  rw [sampledSliceSeminorm, sampledTestSeminorm_apply p F _
    (fun z j t => normalizedSliceTest_norm_le (S z j) (w z j) (hsize z j) (hw z j) t)]
  have he (z) (j) := normalizedSliceTest_mean (S z j) (hS z j) (w z j) (fun t => v (F z t))
  simp only [he]

theorem sampledSliceSeminorm_le_siteLaw {Ω T X : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ) {K : ℝ}
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (S z j).card ≤ K)
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1) (v : X → ℂ) :
    sampledSliceSeminorm p F S w v ≤ K * (p.siteLaw F).mean (fun x => ‖v x‖) :=
  sampledTestSeminorm_le_siteLaw p F _
    (fun z j t => normalizedSliceTest_norm_le (S z j) (w z j) (hsize z j) (hw z j) t) v

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable (μ : Measure C) [IsProbabilityMeasure μ]
variable (law : C → FiniteProbabilityWeights Ω)
variable (hweight : ∀ z, Measurable (fun c => (law c).weight z))

noncomputable def centeredFiniteMarginal : FiniteProbabilityWeights Ω where
  weight z := ∫ c, (law c).weight z ∂μ
  nonneg z := integral_nonneg (fun c => (law c).nonneg z)
  total := by
    rw [← integral_finsetSum _ (fun z _ => centeredFinite_weight_integrable μ law hweight z)]
    simp only [FiniteProbabilityWeights.total, integral_const, probReal_univ, one_smul]

theorem centeredFiniteMarginal_mean (f : Ω → ℝ) :
    (centeredFiniteMarginal μ law hweight).mean f = ∫ c, (law c).mean f ∂μ := by
  unfold FiniteProbabilityWeights.mean
  rw [integral_finsetSum _ (fun z _ =>
    (centeredFinite_weight_integrable μ law hweight z).mul_const (f z))]
  simp only [integral_mul_const, centeredFiniteMarginal]

theorem centeredFiniteMarginal_sampledSliceSeminorm
    {T X : Type*} [Fintype T] {J : Ω → Type*}
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) (f : X → ℂ) :
    sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical slices tests f =
      ∫ c, sampledSliceSeminorm (law c) physical slices tests f ∂μ :=
  centeredFiniteMarginal_mean μ law hweight _

theorem exists_center_of_sampledSliceSeminorm
    {T X : Type*} [Fintype T] {J : Ω → Type*}
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) (f : X → ℂ)
    {α : ℝ} (hα : 0 < α)
    (hlarge : α ≤ sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
      physical slices tests f) :
    ∃ c, α / 2 ≤ sampledSliceSeminorm (law c) physical slices tests f := by
  by_contra! hn
  have hi : Integrable (fun c => sampledSliceSeminorm (law c) physical slices tests f) μ :=
    centeredFinite_mean_integrable μ law hweight _ (fun _ => integrable_const _)
  rw [centeredFiniteMarginal_sampledSliceSeminorm] at hlarge
  have hle := integral_mono hi (integrable_const (α / 2)) (fun c => (hn c).le)
  simp only [integral_const, probReal_univ, one_smul] at hle
  linarith

section Joint
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

theorem integral_norm_le_centeredFiniteMarginal
    (f : C × Ω → ℂ) (hf : Measurable f) (envelope : Ω → ℝ)
    (hbound : ∀ c z, ‖f (c, z)‖ ≤ envelope z) :
    Integrable f (centeredFiniteProbabilityMeasure μ law) ∧
      (∫ y, ‖f y‖ ∂centeredFiniteProbabilityMeasure μ law) ≤
        (centeredFiniteMarginal μ law hweight).mean envelope := by
  classical
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  have henv (y : C × Ω) : ‖envelope y.2‖ ≤ ∑ z, ‖envelope z‖ :=
    Finset.single_le_sum (fun z _ => norm_nonneg _) (Finset.mem_univ y.2)
  have henvMeas : Measurable (fun y : C × Ω => envelope y.2) :=
    measurable_from_prod_countable_left
      (fun z => (measurable_const : Measurable (fun _ : C => envelope z)))
  have hi : Integrable f (centeredFiniteProbabilityMeasure μ law) :=
    Integrable.of_bound hf.aestronglyMeasurable _ (Filter.Eventually.of_forall (fun y =>
      (hbound y.1 y.2).trans ((le_abs_self _).trans (henv y))))
  have hei : Integrable (fun y : C × Ω => envelope y.2)
      (centeredFiniteProbabilityMeasure μ law) :=
    Integrable.of_bound henvMeas.aestronglyMeasurable _ (Filter.Eventually.of_forall henv)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y, envelope y.2 ∂centeredFiniteProbabilityMeasure μ law :=
      integral_mono hi.norm hei (fun y => hbound y.1 y.2)
    _ = ∫ c, (law c).mean envelope ∂μ :=
      centeredFiniteProbabilityMeasure_integral μ law hweight _ hei
    _ = _ := (centeredFiniteMarginal_mean μ law hweight envelope).symm

theorem integral_selected_slice_residual_le
    {T X : Type*} [Fintype T] [Nonempty T] {J : Ω → Type*}
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) {K : ℝ}
    (hslices : ∀ z j, (slices z j).Nonempty)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (signal : X → ℂ) (err : C × Ω → ℂ) (hmeas : Measurable err)
    (hselected : ∀ c z, ∃ j, err (c, z) =
      𝔼 t ∈ slices z j, signal (physical z t) * tests z j t) :
    Integrable err (centeredFiniteProbabilityMeasure μ law) ∧
      (∫ y, ‖err y‖ ∂centeredFiniteProbabilityMeasure μ law) ≤
        sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
          physical slices tests signal := by
  let W := fun z j => normalizedSliceTest (slices z j) (tests z j)
  have hW (z) (j) (t) : ‖W z j t‖ ≤ K :=
    normalizedSliceTest_norm_le _ _ (hsize z j) (htests z j) t
  apply integral_norm_le_centeredFiniteMarginal μ law hweight err hmeas
    (fun z => (⨆ j, sampledSingleTestSeminorm (physical z) (W z j)) signal)
  intro c z
  obtain ⟨j, hj⟩ := hselected c z
  rw [hj, Seminorm.iSup_apply (sampledSingleTestSeminorm_bddAbove physical W hW z)]
  have he : sampledSingleTestSeminorm (physical z) (W z j) signal =
      ‖𝔼 t ∈ slices z j, signal (physical z t) * tests z j t‖ := by
    change ‖𝔼 t, signal (physical z t) * W z j t‖ = _
    rw [normalizedSliceTest_mean _ (hslices z j)]
  rw [← he]
  exact le_ciSup (Seminorm.bddAbove_range_iff.mp
    (sampledSingleTestSeminorm_bddAbove physical W hW z) signal) j

end Joint
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem productive_mass_mul_le_sampledSliceSeminorm
    {Ω T X : Type*} [Fintype Ω] [Fintype T] [Nonempty T]
    {J : Ω → Type*} (p : FiniteProbabilityWeights Ω) (good : Finset Ω)
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (weight : ∀ z, J z → T → ℂ)
    (hslices : ∀ z j, (slices z j).Nonempty)
    (hweight : ∀ z j t, ‖weight z j t‖ ≤ 1)
    (signal : X → ℂ) (δ : ℝ)
    (hcorr : ∀ z ∈ good, ∃ j : J z,
      δ ≤ ‖𝔼 t ∈ slices z j, signal (physical z t) * weight z j t‖) :
    δ * p.mass good ≤ sampledSliceSeminorm p physical slices weight signal := by
  let W := fun z j => normalizedSliceTest (slices z j) (weight z j)
  have hsize (z) (j) : (Fintype.card T : ℝ) / (slices z j).card ≤ Fintype.card T := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (hslices z j).card_pos)).mpr
    have hcard : (1 : ℝ) ≤ (slices z j).card := by exact_mod_cast (hslices z j).card_pos
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card T)]
  have hW (z) (j) (t) : ‖W z j t‖ ≤ Fintype.card T :=
    normalizedSliceTest_norm_le _ _ (hsize z j) (hweight z j) t
  have hpoint (z) : (if z ∈ good then δ else 0) ≤
      (⨆ j, sampledSingleTestSeminorm (physical z) (W z j)) signal := by
    by_cases hz : z ∈ good
    · rw [ite_eq_left hz]
      obtain ⟨j, hj⟩ := hcorr z hz
      rw [Seminorm.iSup_apply (sampledSingleTestSeminorm_bddAbove physical W hW z)]
      apply hj.trans
      have he : sampledSingleTestSeminorm (physical z) (W z j) signal =
          ‖𝔼 t ∈ slices z j, signal (physical z t) * weight z j t‖ := by
        change ‖𝔼 t, signal (physical z t) * W z j t‖ = _
        rw [normalizedSliceTest_mean _ (hslices z j)]
      rw [← he]
      exact le_ciSup (Seminorm.bddAbove_range_iff.mp
        (sampledSingleTestSeminorm_bddAbove physical W hW z) signal) j
    · rw [ite_eq_right hz]
      exact apply_nonneg _ _
  calc
    δ * p.mass good = p.mean (fun z => if z ∈ good then δ else 0) := by
      rw [← p.mean_indicator good, ← p.mean_const_mul]
      apply congrArg p.mean
      funext z
      split_ifs <;> simp
    _ ≤ p.mean (fun z => (⨆ j, sampledSingleTestSeminorm (physical z) (W z j)) signal) :=
      p.mean_mono hpoint
    _ = sampledSliceSeminorm p physical slices weight signal := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_sampled_slice_model {Ω T X : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ)
    (r : FiniteProbabilityWeights X) (hr : ∀ x, 0 < r.weight x)
    {atoms : Set (X → ℂ)} (hbal : Balanced ℂ atoms) (hatoms : atoms.Nonempty)
    (hatomBound : ∀ Q ∈ atoms, ∀ x, ‖Q x‖ ≤ 1)
    {K C B beta tau ε : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hB : 0 < B) (hbeta : 0 < beta) (htau : 0 < tau)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (S z j).card ≤ K)
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1)
    (hdetect : ∀ psi : X → ℂ, (∀ x, ‖psi x‖ ≤ K * (2*C) / tau) →
      tau / B^2 ≤ sampledSliceSeminorm p F S w psi →
        ∃ Q ∈ atoms, beta ≤ ‖r.correlation psi Q‖)
    (hexcess : r.excessMass (p.siteLaw F) C ≤ ε)
    (b : X → ℂ) (hb : ∀ x, ‖b x‖ ≤ B) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (X → ℂ)) (c : Fin n → ℝ) (e : X → ℂ),
      (∀ i, Q i ∈ atoms) ∧ b = (∑ i, c i • Q i) + e ∧
      (∑ i, |c i|) ≤ 2/beta ∧
      sampledSliceSeminorm p F S w e ≤ 2*tau + 2*K*(B+2/beta)*ε ∧
      (n : ℝ) ≤ 1 + 4*(K*(2*C))^2/(beta^2*tau^2) :=
  exists_model_of_marginal_excess r (p.siteLaw F) hr (sampledSliceSeminorm p F S w)
    hbal hatoms hatomBound hK hC hB hbeta htau
    (sampledSliceSeminorm_le_siteLaw p F S w hsize hw) hdetect hexcess b hb

end Erdos3

end

section

namespace Erdos3

theorem sampledSliceSeminorm_congr_values {Ω T X Y : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T]
    {J : Ω → Type*} (p : FiniteProbabilityWeights Ω)
    (F : Ω → T → X) (G : Ω → T → Y)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ)
    {K : ℝ} (hsize : ∀ z j, (Fintype.card T : ℝ) / (S z j).card ≤ K)
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1)
    (f : X → ℂ) (g : Y → ℂ) (hvalue : ∀ z t, f (F z t) = g (G z t)) :
    sampledSliceSeminorm p F S w f = sampledSliceSeminorm p G S w g := by
  have hb (z) (j) (t) := normalizedSliceTest_norm_le (S z j) (w z j) (hsize z j) (hw z j) t
  unfold sampledSliceSeminorm
  rw [sampledTestSeminorm_apply p F _ hb, sampledTestSeminorm_apply p G _ hb]
  simp only [hvalue]

theorem sampledSliceSeminorm_finiteSiteExtension {Ω T X Y : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T] [Nonempty X]
    {J : Ω → Type*} (p : FiniteProbabilityWeights Ω)
    (F : Ω → T → X) (e : X → Y) (he : Function.Injective e)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ)
    {K : ℝ} (hsize : ∀ z j, (Fintype.card T : ℝ) / (S z j).card ≤ K)
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1) (g : X → ℂ) :
    sampledSliceSeminorm p (fun z t => e (F z t)) S w (finiteSiteExtension e g) =
      sampledSliceSeminorm p F S w g :=
  sampledSliceSeminorm_congr_values p _ F S w hsize hw _ g
    (fun z t => finiteSiteExtension_apply e he g (F z t))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_nearly_maximizing_sampled_slice_tests {Ω T X : Type*}
    [Fintype Ω] [Fintype T] [Nonempty T]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ) {K : ℝ}
    (hS : ∀ z j, (S z j).Nonempty) (hsize : ∀ z j, (Fintype.card T : ℝ) / (S z j).card ≤ K)
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1) (v : X → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ∀ z, J z, sampledSliceSeminorm p F S w v ≤
      p.mean (fun z => ‖𝔼 t ∈ S z (j z), v (F z t) * w z (j z) t‖) + ε := by
  have hchoice (z : Ω) : ∃ j : J z,
      (⨆ i, ‖𝔼 t ∈ S z i, v (F z t) * w z i t‖) - ε <
        ‖𝔼 t ∈ S z j, v (F z t) * w z j t‖ :=
    exists_lt_of_lt_ciSup (sub_lt_self _ hε)
  choose j hj using hchoice
  refine ⟨j, ?_⟩
  rw [sampledSliceSeminorm_apply p F S w hS hsize hw]
  calc
    _ ≤ p.mean (fun z => ‖𝔼 t ∈ S z (j z), v (F z t) * w z (j z) t‖ + ε) :=
      p.mean_mono (fun z => by linarith [hj z])
    _ = _ := by rw [p.mean_add, p.mean_const]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable (μ : Measure C) [IsProbabilityMeasure μ]
variable (law : C → FiniteProbabilityWeights Ω)
variable (hweight : ∀ z, Measurable (fun c => (law c).weight z))

include hweight

theorem centeredFinite_excessMass_integrable (reference : FiniteProbabilityWeights Ω) (cap : ℝ) :
    Integrable (fun c => reference.excessMass (law c) cap) μ := by
  apply integrable_finsetSum
  intro z _
  exact ((centeredFinite_weight_integrable μ law hweight z).sub
    (integrable_const _)).sup (integrable_const 0)

theorem centeredFiniteMarginal_excessMass_le (reference : FiniteProbabilityWeights Ω) (cap : ℝ) :
    reference.excessMass (centeredFiniteMarginal μ law hweight) cap ≤
      ∫ c, reference.excessMass (law c) cap ∂μ := by
  unfold FiniteProbabilityWeights.excessMass
  have hmax (z : Ω) : Integrable (fun c => max ((law c).weight z - cap * reference.weight z) 0) μ :=
    ((centeredFinite_weight_integrable μ law hweight z).sub
      (integrable_const (cap * reference.weight z))).sup (integrable_const 0)
  rw [integral_finsetSum _ (fun z _ => hmax z)]
  apply Finset.sum_le_sum
  intro z _
  change max ((∫ c, (law c).weight z ∂μ) - cap * reference.weight z) 0 ≤ _
  apply max_le
  · have hi := (centeredFinite_weight_integrable μ law hweight z).sub
      (integrable_const (cap * reference.weight z))
    have hm := hi.sup (integrable_const 0)
    have h := integral_mono hi hm (fun c => le_max_left ((law c).weight z - cap * reference.weight z) 0)
    change (∫ c, (law c).weight z - cap * reference.weight z ∂μ) ≤
      ∫ c, max ((law c).weight z - cap * reference.weight z) 0 ∂μ at h
    simpa only [integral_sub (centeredFinite_weight_integrable μ law hweight z)
      (integrable_const _), integral_const, probReal_univ, one_smul] using h
  · exact integral_nonneg (fun _ => le_max_right _ _)

theorem centeredFiniteMarginal_excessMass_le_of_ae (reference : FiniteProbabilityWeights Ω)
    (cap ε : ℝ) (h : ∀ᵐ c ∂μ, reference.excessMass (law c) cap ≤ ε) :
    reference.excessMass (centeredFiniteMarginal μ law hweight) cap ≤ ε := by
  apply (centeredFiniteMarginal_excessMass_le μ law hweight reference cap).trans
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae (centeredFinite_excessMass_integrable μ law hweight reference cap)
      (integrable_const ε) h

theorem centeredFiniteMarginal_excessMass_le_of_uniform (reference : FiniteProbabilityWeights Ω)
    (cap ε : ℝ) (h : ∀ c, reference.excessMass (law c) cap ≤ ε) :
    reference.excessMass (centeredFiniteMarginal μ law hweight) cap ≤ ε :=
  centeredFiniteMarginal_excessMass_le_of_ae μ law hweight reference cap ε (ae_of_all μ h)

section Site

variable {T X : Type*} [Fintype T] [Nonempty T] [Fintype X]
variable (physical : Ω → T → X)

include hweight in
theorem centeredFinite_siteLaw_weight_measurable (x : X) :
    Measurable (fun c => ((law c).siteLaw physical).weight x) := by
  have h := centeredFinite_mean_measurable law hweight
    (fun _ z => 𝔼 t, ‖(Pi.single x (1 : ℂ) : X → ℂ) (physical z t)‖)
    (fun _ => measurable_const)
  have he (c : C) : (law c).mean
      (fun z => 𝔼 t, ‖(Pi.single x (1 : ℂ) : X → ℂ) (physical z t)‖) =
      ((law c).siteLaw physical).weight x := by
    exact (FiniteProbabilityWeights.siteLaw_mean (law c) physical
      (fun y => ‖(Pi.single x (1 : ℂ) : X → ℂ) y‖)).symm.trans
        (FiniteProbabilityWeights.mean_single_norm _ x)
  simpa only [he] using h

theorem centeredFiniteMarginal_siteLaw :
    (centeredFiniteMarginal μ law hweight).siteLaw physical =
      centeredFiniteMarginal μ (fun c => (law c).siteLaw physical)
        (centeredFinite_siteLaw_weight_measurable law hweight physical) := by
  apply FiniteProbabilityWeights.ext_weight
  funext x
  change ((centeredFiniteMarginal μ law hweight).siteLaw physical).weight x =
    ∫ c, ((law c).siteLaw physical).weight x ∂μ
  calc
    _ = ((centeredFiniteMarginal μ law hweight).siteLaw physical).mean
        (fun y => ‖(Pi.single x (1 : ℂ) : X → ℂ) y‖) :=
      (FiniteProbabilityWeights.mean_single_norm _ x).symm
    _ = ∫ c, (law c).mean
        (fun z => 𝔼 t, ‖(Pi.single x (1 : ℂ) : X → ℂ) (physical z t)‖) ∂μ := by
      rw [FiniteProbabilityWeights.siteLaw_mean, centeredFiniteMarginal_mean]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with c
      exact (FiniteProbabilityWeights.siteLaw_mean (law c) physical
        (fun y => ‖(Pi.single x (1 : ℂ) : X → ℂ) y‖)).symm.trans
          (FiniteProbabilityWeights.mean_single_norm _ x)

theorem centeredFiniteMarginal_siteLaw_excessMass_le
    (reference : FiniteProbabilityWeights X) (cap : ℝ) :
    reference.excessMass ((centeredFiniteMarginal μ law hweight).siteLaw physical) cap ≤
      ∫ c, reference.excessMass ((law c).siteLaw physical) cap ∂μ := by
  rw [centeredFiniteMarginal_siteLaw]
  exact centeredFiniteMarginal_excessMass_le μ _ _ reference cap

theorem centeredFiniteMarginal_siteLaw_mass_le
    (reference : FiniteProbabilityWeights X) (cap ε : ℝ)
    (h : ∀ᵐ c ∂μ, reference.excessMass ((law c).siteLaw physical) cap ≤ ε)
    (A : Finset X) :
    ((centeredFiniteMarginal μ law hweight).siteLaw physical).mass A ≤
      cap * reference.mass A + ε := by
  have he : reference.excessMass ((centeredFiniteMarginal μ law hweight).siteLaw physical) cap ≤ ε := by
    rw [centeredFiniteMarginal_siteLaw]
    exact centeredFiniteMarginal_excessMass_le_of_ae μ _ _ reference cap ε h
  exact (reference.mass_le_of_excessMass _ cap A).trans (add_le_add_right he _)

end Site

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def centeredFiniteSliceResidualEnvelope
    {Ω T X : Type*} [Fintype T] {J : Ω → Type*}
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) (signal : X → ℂ) (z : Ω) : ℝ :=
  (⨆ j, sampledSingleTestSeminorm (physical z)
    (normalizedSliceTest (slices z j) (tests z j))) signal

theorem centeredFiniteSliceResidualEnvelope_nonneg
    {Ω T X : Type*} [Fintype T] {J : Ω → Type*}
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) (signal : X → ℂ) (z : Ω) :
    0 ≤ centeredFiniteSliceResidualEnvelope physical slices tests signal z :=
  apply_nonneg _ _

theorem centeredFiniteSliceResidualEnvelope_dominates
    {Ω T X : Type*} [Fintype T] [Nonempty T] {J : Ω → Type*}
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) {K : ℝ}
    (hS : ∀ z j, (slices z j).Nonempty)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (signal : X → ℂ) (z : Ω) (j : J z) :
    ‖𝔼 t ∈ slices z j, signal (physical z t) * tests z j t‖ ≤
      centeredFiniteSliceResidualEnvelope physical slices tests signal z := by
  let W := fun z j => normalizedSliceTest (slices z j) (tests z j)
  have hW (z) (j) (t) : ‖W z j t‖ ≤ K :=
    normalizedSliceTest_norm_le _ _ (hsize z j) (htests z j) t
  change _ ≤ (⨆ j, sampledSingleTestSeminorm (physical z) (W z j)) signal
  rw [Seminorm.iSup_apply (sampledSingleTestSeminorm_bddAbove physical W hW z)]
  have he : sampledSingleTestSeminorm (physical z) (W z j) signal =
      ‖𝔼 t ∈ slices z j, signal (physical z t) * tests z j t‖ := by
    change ‖𝔼 t, signal (physical z t) * W z j t‖ = _
    rw [normalizedSliceTest_mean _ (hS z j)]
  rw [← he]
  exact le_ciSup (Seminorm.bddAbove_range_iff.mp
    (sampledSingleTestSeminorm_bddAbove physical W hW z) signal) j

set_option maxHeartbeats 520000 in
theorem centeredFiniteSliceResidualEnvelope_joint
    {C Ω T X : Type*} [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype T]
    {J : Ω → Type*} (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun c => (law c).weight z))
    (physical : Ω → T → X) (slices : ∀ z, J z → Finset T)
    (tests : ∀ z, J z → T → ℂ) (signal : X → ℂ) :
    Measurable (fun y : C × Ω =>
      centeredFiniteSliceResidualEnvelope physical slices tests signal y.2) ∧
    Integrable (fun y : C × Ω =>
      centeredFiniteSliceResidualEnvelope physical slices tests signal y.2)
      (centeredFiniteProbabilityMeasure μ law) ∧
    (∫ y, centeredFiniteSliceResidualEnvelope physical slices tests signal y.2
      ∂centeredFiniteProbabilityMeasure μ law) =
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight)
        physical slices tests signal := by
  classical
  let envelope := centeredFiniteSliceResidualEnvelope physical slices tests signal
  let := centeredFiniteProbabilityMeasure_probability μ law hweight
  have hbound (y : C × Ω) : ‖envelope y.2‖ ≤ ∑ z, ‖envelope z‖ :=
    Finset.single_le_sum (fun z _ => norm_nonneg _) (Finset.mem_univ y.2)
  have hmeas : Measurable (fun y : C × Ω => envelope y.2) :=
    measurable_from_prod_countable_left
      (fun z => (measurable_const : Measurable (fun _ : C => envelope z)))
  have hi : Integrable (fun y : C × Ω => envelope y.2)
      (centeredFiniteProbabilityMeasure μ law) :=
    Integrable.of_bound hmeas.aestronglyMeasurable _
      (Filter.Eventually.of_forall hbound)
  refine ⟨hmeas, hi, ?_⟩
  calc
    _ = ∫ c, (law c).mean envelope ∂μ :=
      centeredFiniteProbabilityMeasure_integral μ law hweight _ hi
    _ = (centeredFiniteMarginal μ law hweight).mean envelope :=
      (centeredFiniteMarginal_mean μ law hweight envelope).symm
    _ = _ := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SampledCommonSlice
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem sum_mass_choice_fibers {Ω C : Type*} [Fintype Ω] [Fintype C]
    (p : FiniteProbabilityWeights Ω) (G : Finset Ω) (code : Ω → C) :
    (∑ c, p.mass (G.filter (fun z => code z = c))) = p.mass G := by
  simp only [mass, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem exists_large_mass_choice_fiber {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (p : FiniteProbabilityWeights Ω) (G : Finset Ω) (code : Ω → C) :
    ∃ c, p.mass G / Fintype.card C ≤ p.mass (G.filter (fun z => code z = c)) := by
  have he : (𝔼 c, p.mass (G.filter (fun z => code z = c))) =
      p.mass G / Fintype.card C := by
    rw [Fintype.expect_eq_sum_div_card, p.sum_mass_choice_fibers]
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty he.ge
  exact ⟨c, hc⟩

theorem mass_superlevel_ge {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (f : Ω → ℝ) {α ρ B : ℝ}
    (hρ : 0 ≤ ρ) (hB : 0 < B) (hcap : ∀ z, f z ≤ B) (hmean : α ≤ p.mean f) :
    (α - ρ) / B ≤ p.mass (Finset.univ.filter (fun z => ρ ≤ f z)) := by
  let G := Finset.univ.filter (fun z => ρ ≤ f z)
  have hpoint (z : Ω) : f z ≤ ρ + B * (if z ∈ G then 1 else 0) := by
    by_cases hz : ρ ≤ f z
    · simpa only [G, Finset.mem_filter, Finset.mem_univ, true_and, hz, ite_true,
        mul_one] using (hcap z).trans (by linarith)
    · simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, hz, ite_false,
        mul_zero, add_zero]
      exact le_of_not_ge hz
  have h := p.mean_mono hpoint
  rw [p.mean_add, p.mean_const, p.mean_const_mul, p.mean_indicator] at h
  apply (div_le_iff₀ hB).mpr
  change α - ρ ≤ p.mass G * B
  nlinarith only [hmean, h]

theorem mass_mul_le_mean_of_lower_bound {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (G : Finset Ω) (f : Ω → ℝ) {a : ℝ}
    (hf : ∀ z, 0 ≤ f z) (hG : ∀ z ∈ G, a ≤ f z) :
    a * p.mass G ≤ p.mean f := by
  rw [← p.mean_indicator G, ← p.mean_const_mul]
  apply p.mean_mono
  intro z
  by_cases hz : z ∈ G
  · simpa only [hz, ite_true, mul_one] using hG z hz
  · simpa only [hz, ite_false, mul_zero] using hf z

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

theorem exists_fixed_outer_cells {Ω K C : Type*}
    [Fintype Ω] [Fintype K] [Fintype C]
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (rel : Ω → K → C → Prop) {κ : ℝ} (hκ : 0 < κ)
    (hproductive : κ ≤ outer.mass productive)
    (hlocal : ∀ ω ∈ productive, ∀ k, ∃ c, rel ω k c) :
    ∃ (cell : K → C) (retained : Finset Ω),
      retained ⊆ productive ∧ retained.Nonempty ∧ 0 < outer.mass retained ∧
      κ / (Fintype.card C : ℝ) ^ Fintype.card K ≤ outer.mass retained ∧
      ∀ ω ∈ retained, ∀ k, rel ω k (cell k) := by
  have hproductivepos : 0 < outer.mass productive := hκ.trans_le hproductive
  have hnonempty : productive.Nonempty := by
    by_contra hn
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [hempty, mass, Finset.sum_empty, lt_self_iff_false] at hproductivepos
  obtain ⟨ω₀, hω₀⟩ := hnonempty
  choose choice hchoice using hlocal
  let code : Ω → K → C := fun ω =>
    if hω : ω ∈ productive then choice ω hω else choice ω₀ hω₀
  let : Nonempty (K → C) := ⟨choice ω₀ hω₀⟩
  obtain ⟨cell, hcell⟩ := outer.exists_large_mass_choice_fiber productive code
  let retained := productive.filter (fun ω => code ω = cell)
  have hsub : retained ⊆ productive := Finset.filter_subset _ _
  have hcard : (Fintype.card (K → C) : ℝ) = (Fintype.card C : ℝ) ^ Fintype.card K := by
    rw [Fintype.card_fun, Nat.cast_pow]
  have hden : 0 < (Fintype.card C : ℝ) ^ Fintype.card K := by
    rw [← hcard]
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hlower : κ / (Fintype.card C : ℝ) ^ Fintype.card K ≤ outer.mass retained := by
    rw [hcard] at hcell
    have hh := (div_le_div_of_nonneg_right hproductive hden.le).trans hcell
    convert hh using 1; try rfl
    congr 1
    ext ω
    simp only [retained, Finset.mem_filter]
  have hpos : 0 < outer.mass retained := (div_pos hκ hden).trans_le hlower
  have hretained : retained.Nonempty := by
    by_contra hn
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [hempty, mass, Finset.sum_empty, lt_self_iff_false] at hpos
  refine ⟨cell, retained, hsub, hretained, hpos, hlower, ?_⟩
  intro ω hω k
  have he := (Finset.mem_filter.mp hω).2
  rw [← he]
  simpa only [code, dite_eq_left (hsub hω)] using hchoice ω (hsub hω) k

theorem exists_fixed_outer_cells_exp {Ω K C : Type*}
    [Fintype Ω] [Fintype K] [Fintype C]
    (outer : FiniteProbabilityWeights Ω) (productive : Finset Ω)
    (rel : Ω → K → C → Prop) {κ B : ℝ} (hκ : 0 < κ)
    (hproductive : κ ≤ outer.mass productive)
    (hlocal : ∀ ω ∈ productive, ∀ k, ∃ c, rel ω k c)
    (hcount : (Fintype.card C : ℝ) ≤ Real.exp B) :
    ∃ (cell : K → C) (retained : Finset Ω),
      retained ⊆ productive ∧ retained.Nonempty ∧ 0 < outer.mass retained ∧
      κ * Real.exp (-(B * Fintype.card K)) ≤ outer.mass retained ∧
      ∀ ω ∈ retained, ∀ k, rel ω k (cell k) := by
  obtain ⟨cell, retained, hsub, hn, hpos, hlower, hrel⟩ :=
    outer.exists_fixed_outer_cells productive rel hκ hproductive hlocal
  let : Nonempty (K → C) := ⟨cell⟩
  have hden : 0 < (Fintype.card C : ℝ) ^ Fintype.card K := by
    have hh : (0 : ℝ) < Fintype.card (K → C) := Nat.cast_pos.mpr Fintype.card_pos
    simpa only [Fintype.card_fun, Nat.cast_pow] using hh
  have hpow : (Fintype.card C : ℝ) ^ Fintype.card K ≤ Real.exp (B * Fintype.card K) := by
    calc
      _ ≤ (Real.exp B) ^ Fintype.card K := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount _
      _ = _ := by rw [← Real.exp_nat_mul, mul_comm]
  refine ⟨cell, retained, hsub, hn, hpos, ?_, hrel⟩
  calc
    _ = κ / Real.exp (B * Fintype.card K) := by rw [Real.exp_neg, div_eq_mul_inv]
    _ ≤ κ / (Fintype.card C : ℝ) ^ Fintype.card K :=
      div_le_div_of_nonneg_left hκ.le hden hpow
    _ ≤ outer.mass retained := hlower

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def normalizedSupportedCubeSum {A : Type*} [AddCommGroup A]
    (j : ℕ) (Q : Finset A) (F : (Fin j → Bool) → A → ℂ) : ℂ :=
  supportedCubeSum j (Q : Set A) F / Nat.card (SupportedCube j (Q : Set A))

theorem normalizedSupportedCubeSum_self_re {A B : Type*} [AddCommGroup A]
    [AddCommGroup B] [Fintype B] [DecidableEq B] {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ) :
    (normalizedSupportedCubeSum (j + 1) Q (fun _ => f)).re =
      finiteSupportGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) := by
  rw [finiteSupportGowersNorm_eq_restricted hφ, restrictedGowersNorm_imageExtension_pow hφ]
  exact Complex.div_natCast_re _ _

theorem sampled_normalized_cube_lower_bound {Ω A B : Type*} [Fintype Ω]
    [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
    {φ : A →+ B} {Q : Finset A} (hφ : ReflectsPairSums φ (Q : Set A))
    (p : FiniteProbabilityWeights Ω) (G : Finset Ω) (j : ℕ) (f : Ω → A → ℂ)
    {τ a : ℝ} (ha : 0 ≤ a) (hmass : τ ≤ p.mass G)
    (hdetect : ∀ z ∈ G, a ≤ finiteSupportGowersNorm (j + 1) Q (f z)) :
    τ * a ^ (2 ^ (j + 1)) ≤
      (p.complexMean (fun z => normalizedSupportedCubeSum (j + 1) Q (fun _ => f z))).re := by
  rw [p.complexMean_re]
  simp_rw [normalizedSupportedCubeSum_self_re hφ]
  have hn (z) : 0 ≤ finiteSupportGowersNorm (j + 1) Q (f z) := by
    rw [finiteSupportGowersNorm_eq_restricted hφ]
    exact restrictedGowersNorm_nonneg _ _ _
  have hg := p.mass_mul_le_mean_of_lower_bound G
    (fun z => finiteSupportGowersNorm (j + 1) Q (f z) ^ (2 ^ (j + 1)))
    (fun z => pow_nonneg (hn z) _) (fun z hz => pow_le_pow_left₀ ha (hdetect z hz) _)
  exact (mul_le_mul_of_nonneg_right hmass (pow_nonneg ha _)).trans (by simpa [mul_comm] using hg)

theorem exists_large_ambient_cube_of_sampled_norm {Ω A B X Y I : Type*}
    [Fintype Ω] [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
    [AddCommGroup X] [AddCommGroup Y] [Fintype Y] [DecidableEq Y] [Fintype I]
    {φ : A →+ B} {Q : Finset A} (hφ : ReflectsPairSums φ (Q : Set A))
    {ψ : X →+ Y} {U : Finset X} (hψ : ReflectsPairSums ψ (U : Set X))
    (p : FiniteProbabilityWeights Ω) (G : Finset Ω) (j : ℕ) (f : Ω → A → ℂ)
    (c : I → ℂ) (F : I → (Fin (j + 1) → Bool) → X → ℂ)
    {τ a ε M : ℝ} (ha : 0 ≤ a) (hmass : τ ≤ p.mass G)
    (hdetect : ∀ z ∈ G, a ≤ finiteSupportGowersNorm (j + 1) Q (f z))
    (hM : 0 < M) (hc : (∑ i, ‖c i‖) ≤ M)
    (hpositive : ε < τ * a ^ (2 ^ (j + 1)))
    (hcompare : ‖p.complexMean (fun z => normalizedSupportedCubeSum (j + 1) Q (fun _ => f z)) -
      ∑ i, c i * normalizedSupportedCubeSum (j + 1) U (F i)‖ ≤ ε) :
    ∃ i, (τ * a ^ (2 ^ (j + 1)) - ε) / M ≤
      ‖normalizedSupportedCubeSum (j + 1) U (F i)‖ ∧
      (τ * a ^ (2 ^ (j + 1)) - ε) / M ≤
        ∏ ω, finiteSupportGowersNorm (j + 1) U (F i ω) := by
  have hlower := sampled_normalized_cube_lower_bound hφ p G j f ha hmass hdetect
  have hs : τ * a ^ (2 ^ (j + 1)) - ε ≤
      ‖∑ i, c i * normalizedSupportedCubeSum (j + 1) U (F i)‖ := by
    have hreal := Complex.re_le_norm
      (p.complexMean (fun z => normalizedSupportedCubeSum (j + 1) Q (fun _ => f z)))
    have hnorm := norm_sub_norm_le
      (p.complexMean (fun z => normalizedSupportedCubeSum (j + 1) Q (fun _ => f z)))
      (∑ i, c i * normalizedSupportedCubeSum (j + 1) U (F i))
    linarith
  obtain ⟨i, hi⟩ := exists_large_weighted_term c
    (fun i => normalizedSupportedCubeSum (j + 1) U (F i)) (sub_pos.mpr hpositive) hM hc hs
  refine ⟨i, hi, hi.trans ?_⟩
  simpa only [normalizedSupportedCubeSum, norm_div, Complex.norm_natCast] using
    norm_supportedCubeSum_le_of_embedding hψ j (F i)

end Erdos3

end

section

namespace Erdos3

theorem normalizedSupportedCubeSum_finiteSiteExtension
    {T A : Type*} [Nonempty T] [AddCommGroup A]
    (j : ℕ) (Q : Finset A) (e : T → A) (he : Function.Injective e)
    (hcover : ∀ x ∈ Q, ∃ t, e t = x) (f : A → ℂ) :
    normalizedSupportedCubeSum j Q
        (fun _ x => finiteSiteExtension e (fun t => f (e t)) x) =
      normalizedSupportedCubeSum j Q (fun _ => f) := by
  unfold normalizedSupportedCubeSum
  congr 1
  apply supportedCubeSum_congr_on
  intro ω x hx
  obtain ⟨t, rfl⟩ := hcover x hx
  exact finiteSiteExtension_apply e he (fun t => f (e t)) t

end Erdos3

end

section

namespace Erdos3

theorem normalizedSupportedCubeSum_finiteSiteExtension_on_map
    {T A Y : Type*} [Nonempty T] [AddCommGroup A]
    (j : ℕ) (Q : Finset A) (e : T → Y) (he : Function.Injective e)
    (φ : A → Y) (hcover : ∀ x ∈ Q, ∃ t, e t = φ x) (f : Y → ℂ) :
    normalizedSupportedCubeSum j Q
        (fun _ x => finiteSiteExtension e (fun t => f (e t)) (φ x)) =
      normalizedSupportedCubeSum j Q (fun _ x => f (φ x)) := by
  unfold normalizedSupportedCubeSum
  congr 1
  apply supportedCubeSum_congr_on
  intro ω x hx
  obtain ⟨t, ht⟩ := hcover x hx
  rw [← ht]
  exact finiteSiteExtension_apply e he (fun t => f (e t)) t

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

set_option maxHeartbeats 520000 in
theorem exists_common_inner_sampled_slice {Ω T X : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ) {K : ℝ}
    (hS : ∀ z j, (S z j).Nonempty) (hsize : ∀ z j, (Fintype.card T : ℝ) / (S z j).card ≤ K)
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1) (v : X → ℂ) (hv : ∀ x, ‖v x‖ ≤ 1)
    (C : Finset (Finset T)) {α ε η ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hlarge : ε + η + ρ < α)
    (hcover : ∀ z j, ∃ A ∈ C, A.Nonempty ∧ A ⊆ S z j ∧
      2 * (1 - (A.card : ℝ) / (S z j).card) ≤ η)
    (hmean : α ≤ sampledSliceSeminorm p F S w v) :
    ∃ A ∈ C, A.Nonempty ∧ ∃ G : Finset Ω, ∃ j : ∀ z, J z,
      (α - ε - η - ρ) / C.card ≤ p.mass G ∧
      ∀ z ∈ G, A ⊆ S z (j z) ∧
        2 * (1 - (A.card : ℝ) / (S z (j z)).card) ≤ η ∧
        ρ ≤ ‖𝔼 t ∈ A, v (F z t) * w z (j z) t‖ := by
  obtain ⟨j, hj⟩ := exists_nearly_maximizing_sampled_slice_tests p F S w hS hsize hw v hε
  choose A hAC hAn hAS hAerr using fun z => hcover z (j z)
  let code : Ω → C := fun z => ⟨A z, hAC z⟩
  let _ : Nonempty C := ⟨code (Classical.arbitrary Ω)⟩
  let f : Ω → ℝ := fun z => ‖𝔼 t ∈ A z, v (F z t) * w z (j z) t‖
  have hunit (z : Ω) (t : T) : ‖v (F z t) * w z (j z) t‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (hw _ _ _)
  have happrox (z : Ω) : ‖𝔼 t ∈ S z (j z), v (F z t) * w z (j z) t‖ ≤ f z + η := by
    have he := (norm_expect_subset_sub_le (A z) (S z (j z)) (hAn z) (hAS z)
      (fun t => v (F z t) * w z (j z) t) (fun t _ => hunit z t)).trans (hAerr z)
    have ht := norm_sub_norm_le (𝔼 t ∈ S z (j z), v (F z t) * w z (j z) t)
      (𝔼 t ∈ A z, v (F z t) * w z (j z) t)
    rw [norm_sub_rev] at he
    dsimp [f]
    linarith
  have hm : α - ε - η ≤ p.mean f := by
    have hm' := p.mean_mono happrox
    rw [p.mean_add, p.mean_const] at hm'
    linarith
  let G := Finset.univ.filter (fun z => ρ ≤ f z)
  have hG : α - ε - η - ρ ≤ p.mass G := by
    simpa only [div_one] using p.mass_superlevel_ge f hρ zero_lt_one
      (fun z => norm_finset_expect_le_one _ _ (fun t _ => hunit z t)) hm
  obtain ⟨c, hc⟩ := p.exists_large_mass_choice_fiber G code
  let H := G.filter (fun z => code z = c)
  have hmass : (α - ε - η - ρ) / C.card ≤ p.mass H := by
    have hh := (div_le_div_of_nonneg_right hG (Nat.cast_nonneg (Fintype.card C))).trans hc
    rw [Fintype.card_coe] at hh
    refine hh.trans_eq ?_
    apply congrArg p.mass
    ext z
    simp only [H, Finset.mem_filter]
  have hHpos : 0 < p.mass H := lt_of_lt_of_le
    (div_pos (by linarith) (by exact_mod_cast C.card_pos.mpr ⟨c.val, c.property⟩)) hmass
  have hH : H.Nonempty := by
    by_contra h
    have he : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he, FiniteProbabilityWeights.mass, Finset.sum_empty] at hHpos
    exact lt_irrefl _ hHpos
  have hcode (z : Ω) (hz : z ∈ H) : A z = c.val :=
    congrArg Subtype.val (Finset.mem_filter.mp hz).2
  obtain ⟨z₀, hz₀⟩ := hH
  refine ⟨c.val, c.property, ?_, H, j, hmass, ?_⟩
  · rw [← hcode z₀ hz₀]
    exact hAn z₀
  · intro z hz
    rw [← hcode z hz]
    exact ⟨hAS z, hAerr z, (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SampledCommonBox
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem commonStrideCount_exp_bound {p : ℝ} (hp : 0 ≤ p) :
    (⌈2 / Real.exp (-p)⌉₊ : ℝ) ≤ Real.exp (p + 2) := by
  rw [Real.exp_neg, div_inv_eq_mul]
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.exp p by positivity)).le
  have h1 := Real.one_le_exp hp
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ 3 * Real.exp p := by linarith
    _ ≤ Real.exp 2 * Real.exp p := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

theorem exists_dense_box_inner_family {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℝ} (hp : 0 ≤ p) (N : I → ℕ) :
    ∃ D : Finset (Finset (I → ℤ)),
      (D.card : ℝ) ≤ Real.exp ((5 * p + 20) * Fintype.card I + p + 2) ∧
      (∀ A ∈ D, ∃ (c : I → ℤ) (m : ℕ) (H : I → ℕ),
        0 < m ∧ m ≤ ⌈2 / Real.exp (-p)⌉₊ ∧ A = commonStrideBox c m H) ∧
      ∀ (c : I → ℤ) (m : ℕ) (H : I → ℕ), 0 < m → (∀ i, 0 < H i) →
        (∀ i, integerProgressionSupport (c i) m (H i) ⊆ Finset.Ico (0 : ℤ) (N i)) →
        (∀ i, Real.exp (-p) * N i ≤ (H i : ℝ)) →
        ∃ A ∈ D, A.Nonempty ∧ A ⊆ commonStrideBox c m H ∧
          2 * (1 - (A.card : ℝ) / (commonStrideBox c m H).card) ≤
            Fintype.card I * Real.exp (-p) := by
  classical
  choose C hcount hshape hcover using fun i => exists_finite_inner_interval_family hp (N i)
  let M := ⌈2 / Real.exp (-p)⌉₊
  let D := finiteCommonStrideFamily M C
  have hprod : (∏ i, ((C i).card : ℝ)) ≤ Real.exp ((4 * p + 18) * Fintype.card I) := by
    calc
      _ ≤ ∏ _i : I, Real.exp (4 * p + 18) :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hcount i)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
        congr 1
        ring
  refine ⟨D, ?_, fun A hA => finiteCommonStrideFamily_shape M C hshape hA, ?_⟩
  · calc
      (D.card : ℝ) ≤ (M : ℝ) ^ (Fintype.card I + 1) * ∏ i, ((C i).card : ℝ) := by
        exact_mod_cast finiteCommonStrideFamily_card M C
      _ ≤ Real.exp (p + 2) ^ (Fintype.card I + 1) *
          Real.exp ((4 * p + 18) * Fintype.card I) :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (commonStrideCount_exp_bound hp) _)
          hprod (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) (by positivity)
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
  · intro c m H hm hH hsub hdense
    obtain ⟨d, r, a, hd, hdM, hcoord⟩ := exists_bounded_common_stride_reindex N H c hm hH
      (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by linarith)) hsub hdense
    choose S hSC hSn hSsub hShalf hSerr using fun i =>
      hcover i (a i) (H i) (hcoord i).2.1 (hH i) (hdense i)
    let Aaxis (i : I) := (S i).image (fun x => (r i : ℤ) + d * x)
    let A := Fintype.piFinset Aaxis
    have hg (i : I) : Function.Injective (fun x : ℤ => (r i : ℤ) + d * x) := by
      intro x y he
      exact mul_left_cancel₀ (by exact_mod_cast hd.ne' : (d : ℤ) ≠ 0) (add_left_cancel he)
    have hAsub (i : I) : Aaxis i ⊆ integerProgressionSupport (c i) m (H i) := by
      rw [(hcoord i).2.2]
      exact Finset.image_subset_image (hSsub i)
    have hB (i : I) : (integerProgressionSupport (c i) m (H i)).Nonempty := by
      apply Finset.card_pos.mp
      simpa only [card_integerProgressionSupport _ _ _ hm] using hH i
    refine ⟨A, mem_finiteCommonStrideFamily M C hd hdM r (fun i => (hcoord i).1) S hSC,
      Fintype.piFinset_nonempty.mpr (fun i => (hSn i).image _),
      Fintype.piFinset_subset _ _ hAsub, ?_⟩
    have hloss := piFinset_inner_normalized_loss Aaxis
      (fun i => integerProgressionSupport (c i) m (H i)) hB hAsub
      (fun _ => Real.exp (-p)) (fun i => by
        simpa only [Aaxis, Finset.card_image_of_injective _ (hg i),
          card_integerProgressionSupport _ _ _ hm] using hSerr i)
    simpa only [A, commonStrideBox, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hloss

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def IsDenseCommonStrideBox {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) (p : ℝ) (A : Finset (I → ℤ)) : Prop :=
  ∃ (c : I → ℤ) (m : ℕ) (H : I → ℕ), 0 < m ∧ (∀ i, 0 < H i) ∧
    (∀ i, integerProgressionSupport (c i) m (H i) ⊆ Finset.Ico (0 : ℤ) (N i)) ∧
    (∀ i, Real.exp (-p) * N i ≤ (H i : ℝ)) ∧ A = commonStrideBox c m H

theorem IsDenseCommonStrideBox.nonempty {I : Type*} [Fintype I] [DecidableEq I]
    {N : I → ℕ} {p : ℝ} {A : Finset (I → ℤ)} (h : IsDenseCommonStrideBox N p A) :
    A.Nonempty := by
  obtain ⟨c, m, H, hm, hH, _, _, rfl⟩ := h
  exact commonStrideBox_nonempty c hm H hH

theorem exists_finite_site_box_inner_family {I T : Type*} [Fintype I] [DecidableEq I]
    [Fintype T] (e : T → I → ℤ) (he : Function.Injective e) {p : ℝ} (hp : 0 ≤ p) (N : I → ℕ) :
    ∃ C : Finset (Finset T),
      (C.card : ℝ) ≤ Real.exp ((5 * p + 20) * Fintype.card I + p + 2) ∧
      (∀ A ∈ C, A.Nonempty → ∃ (c : I → ℤ) (m : ℕ) (H : I → ℕ),
        0 < m ∧ (∀ i, 0 < H i) ∧ A.image e = commonStrideBox c m H) ∧
      ∀ S : Finset T, IsDenseCommonStrideBox N p (S.image e) →
        ∃ A ∈ C, A.Nonempty ∧ A ⊆ S ∧
          2 * (1 - (A.card : ℝ) / S.card) ≤ Fintype.card I * Real.exp (-p) := by
  obtain ⟨D, hD, hshape, hcover⟩ := exists_dense_box_inner_family hp N
  refine ⟨finiteSiteInnerFamily e D, ?_, ?_, ?_⟩
  · exact (show ((finiteSiteInnerFamily e D).card : ℝ) ≤ D.card by
      exact_mod_cast finiteSiteInnerFamily_card e D).trans hD
  · intro A hA hAn
    obtain ⟨c, m, H, hm, _, heq⟩ := hshape (A.image e) (finiteSiteInnerFamily_image_mem e D hA)
    have hBn : (commonStrideBox c m H).Nonempty := heq ▸ hAn.image e
    have haxis := Fintype.piFinset_nonempty.mp hBn
    refine ⟨c, m, H, hm, ?_, heq⟩
    intro i
    have hcard := (haxis i).card_pos
    simpa only [card_integerProgressionSupport _ _ _ hm] using hcard
  · intro S hS
    obtain ⟨c, m, H, hm, hH, hsub, hdense, heq⟩ := hS
    obtain ⟨A, hAD, hAn, hAS, hloss⟩ := hcover c m H hm hH hsub hdense
    have hAS' : A ⊆ S.image e := by rw [heq]; exact hAS
    have hAall : A ⊆ Finset.univ.image e := hAS'.trans (Finset.image_subset_image (Finset.subset_univ S))
    have hcard := finiteSitePreimage_card e he A hAall
    refine ⟨finiteSitePreimage e A, mem_finiteSiteInnerFamily e D hAD hAall,
      Finset.card_pos.mp (by rw [hcard]; exact hAn.card_pos),
      finiteSitePreimage_subset e he A S hAS', ?_⟩
    rw [← heq, Finset.card_image_of_injective _ he] at hloss
    simpa only [hcard] using hloss

end Erdos3

end

section

namespace Erdos3

theorem commonStridePoint_coordinateEquiv {X Y : Type*} (e : X ≃ Y)
    (c : X → ℤ) (m : ℕ) (x : X → ℤ) :
    integerPointCoordinateEquiv e (commonStridePoint c m x) =
      commonStridePoint (integerPointCoordinateEquiv e c) m
        (integerPointCoordinateEquiv e x) := rfl

theorem commonStrideIndex_coordinateEquiv {X Y : Type*} (e : X ≃ Y)
    (c : X → ℤ) (m : ℕ) (x : X → ℤ) :
    integerPointCoordinateEquiv e (commonStrideIndex c m x) =
      commonStrideIndex (integerPointCoordinateEquiv e c) m
        (integerPointCoordinateEquiv e x) := rfl

theorem commonStrideBox_map_coordinateEquiv {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (c : X → ℤ) (m : ℕ) (H : X → ℕ) :
    (commonStrideBox c m H).map (integerPointCoordinateEquiv e).toEmbedding =
      commonStrideBox (integerPointCoordinateEquiv e c) m
        (coordinateReindexedSides e H) := by
  classical
  ext y
  rw [Finset.mem_map_equiv]
  simp only [commonStrideBox, Fintype.mem_piFinset]
  change (∀ i, y (e i) ∈ integerProgressionSupport (c i) m (H i)) ↔
    ∀ j, y j ∈ integerProgressionSupport (c (e.symm j)) m (H (e.symm j))
  constructor
  · intro h j
    simpa only [Equiv.apply_symm_apply] using h (e.symm j)
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (e i)

theorem commonStrideBox_image_coordinateEquiv {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) (c : X → ℤ) (m : ℕ) (H : X → ℕ) :
    (commonStrideBox c m H).image (integerPointCoordinateEquiv e) =
      commonStrideBox (integerPointCoordinateEquiv e c) m
        (coordinateReindexedSides e H) := by
  simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using
    commonStrideBox_map_coordinateEquiv e c m H

theorem IsDenseCommonStrideBox.coordinateEquiv {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) {N : X → ℕ} {p : ℝ} {A : Finset (X → ℤ)}
    (h : IsDenseCommonStrideBox N p A) :
    IsDenseCommonStrideBox (coordinateReindexedSides e N) p
      (A.image (integerPointCoordinateEquiv e)) := by
  obtain ⟨c, m, H, hm, hH, hsub, hdense, rfl⟩ := h
  refine ⟨integerPointCoordinateEquiv e c, m, coordinateReindexedSides e H,
    hm, fun j => hH (e.symm j), fun j => hsub (e.symm j),
    fun j => hdense (e.symm j), commonStrideBox_image_coordinateEquiv e c m H⟩

theorem IsDenseCommonStrideBox.coordinateEquiv_map {X Y : Type*}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : X ≃ Y) {N : X → ℕ} {p : ℝ} {A : Finset (X → ℤ)}
    (h : IsDenseCommonStrideBox N p A) :
    IsDenseCommonStrideBox (coordinateReindexedSides e N) p
      (A.map (integerPointCoordinateEquiv e).toEmbedding) := by
  simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using h.coordinateEquiv e

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def denseBoxGowersTransferCost (j n : ℕ) (p q : ℝ) : ℝ :=
  (q + (2 * p + 6) * n + 1) * (2 ^ (j + 2) * n + 1 : ℕ) + ((n + 3) * n : ℕ)

theorem denseBox_gowers_transfer (j : ℕ) {I : Type*} [Fintype I] [DecidableEq I]
    (N : I → ℕ) [∀ i, NeZero (N i)] {A : Finset (I → ℤ)} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hA : IsDenseCommonStrideBox N p A)
    (f : (I → ℤ) → ℂ) (hf : ∀ x ∈ integerBox N, ‖f x‖ ≤ 1)
    (hnorm : Real.exp (-q) ≤ finiteSupportGowersNorm (j + 2) A f) :
    Real.exp (-denseBoxGowersTransferCost j (Fintype.card I) p q) ≤
      finiteSupportGowersNorm (j + 2) (integerBox N) f := by
  obtain ⟨c, m, H, hm, hH, hsub, hdense, rfl⟩ := hA
  obtain ⟨d, r, a, hd, hdmax, hrepr⟩ := exists_bounded_common_stride_reindex N H c hm hH
    (Real.exp_pos (-p)) (Real.exp_le_one_iff.mpr (by linarith)) hsub hdense
  let b : I → ℤ := fun i => (r i : ℤ) + (d : ℤ) * a i
  have hsame (i) : integerProgressionSupport (c i) m (H i) =
      integerProgressionSupport (b i) d (H i) := by
    exact (hrepr i).2.2.trans (integerProgressionSupport_reindex (r i) d (a i) (H i)).symm
  have hsameBox : commonStrideBox c m H = commonStrideBox b d H := by
    unfold commonStrideBox
    exact congrArg Fintype.piFinset (funext hsame)
  have hdexp : (d : ℝ) ≤ Real.exp (p + 2) :=
    (Nat.cast_le.mpr hdmax).trans (commonStrideCount_exp_bound hp)
  have hsub' (i) : integerProgressionSupport (b i) d (H i) ⊆ Finset.Ico (0 : ℤ) (N i) := by
    rw [← hsame i]
    exact hsub i
  have hdense' (i) : Real.exp (-(p + 2)) * N i ≤ (H i : ℝ) :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)).trans
      (hdense i)
  have hratio := product_box_volume_ratio_exp N H (fun i => NeZero.pos _) hd
    (show 0 ≤ p + 2 by linarith) hdexp hdense'
  have hlocal : Real.exp (-q) ≤ finiteSupportGowersNorm (j + 2) (integerBox H)
      (fun x => f (commonStridePoint b d x)) := by
    rw [← finiteSupportGowersNorm_commonStride (j + 2) b hd H f, ← hsameBox]
    exact hnorm
  let Q := q + (2 * (p + 2) + 2) * Fintype.card I
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hlarge : Real.exp (-Q) ≤ ((∏ i, H i : ℕ) : ℝ) /
      ((∏ i, 4 * (d * N i) : ℕ) : ℝ) *
        finiteSupportGowersNorm (j + 2) (integerBox H)
          (fun x => f (commonStridePoint b d x)) := by
    calc
      _ = Real.exp (-((2 * (p + 2) + 2) * Fintype.card I)) * Real.exp (-q) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [Q]
        ring
      _ ≤ _ := mul_le_mul hratio hlocal (Real.exp_nonneg _) (by positivity)
  have htransfer := commonStride_gowers_transfer j N H b hd hH hsub' f hf
    (Real.exp_pos (-Q)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hQ)) hlarge
  have hbudget := (productCutoff_transfer_exp j (Fintype.card I) hQ).trans htransfer
  have hcost : (Q + 1) * ((2 ^ (j + 2) * Fintype.card I + 1 : ℕ) : ℝ) +
      (((Fintype.card I + 3) * Fintype.card I : ℕ) : ℝ) =
      denseBoxGowersTransferCost j (Fintype.card I) p q := by
    dsimp only [denseBoxGowersTransferCost, Q]
    ring
  rwa [hcost] at hbudget

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem exists_common_sampled_box {Ω T X I : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T] [Fintype I] [DecidableEq I]
    {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (μ : FiniteProbabilityWeights Ω) (F : Ω → T → X)
    (S : ∀ z, J z → Finset T) (w : ∀ z, J z → T → ℂ)
    (e : T → I → ℤ) (he : Function.Injective e) {p : ℝ} (hp : 0 ≤ p) (N : I → ℕ)
    (hslice : ∀ z j, IsDenseCommonStrideBox N p ((S z j).image e))
    (hw : ∀ z j t, ‖w z j t‖ ≤ 1) (v : X → ℂ) (hv : ∀ x, ‖v x‖ ≤ 1)
    {α ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hlarge : ε + Fintype.card I * Real.exp (-p) + ρ < α)
    (hmean : α ≤ sampledSliceSeminorm μ F S w v) :
    ∃ A : Finset T, A.Nonempty ∧
      (∃ (c : I → ℤ) (m : ℕ) (H : I → ℕ),
        0 < m ∧ (∀ i, 0 < H i) ∧ A.image e = commonStrideBox c m H) ∧
      ∃ G : Finset Ω, ∃ j : ∀ z, J z,
        Real.exp (-((5 * p + 20) * Fintype.card I + p + 2)) *
          (α - ε - Fintype.card I * Real.exp (-p) - ρ) ≤ μ.mass G ∧
        ∀ z ∈ G, A ⊆ S z (j z) ∧
          2 * (1 - (A.card : ℝ) / (S z (j z)).card) ≤ Fintype.card I * Real.exp (-p) ∧
          ρ ≤ ‖𝔼 t ∈ A, v (F z t) * w z (j z) t‖ := by
  obtain ⟨C, hcount, hshape, hcover⟩ := exists_finite_site_box_inner_family e he hp N
  have hS (z) (j) : (S z j).Nonempty := Finset.image_nonempty.mp (hslice z j).nonempty
  have hsize (z) (j) : (Fintype.card T : ℝ) / (S z j).card ≤ Fintype.card T :=
    div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hS z j).card_pos)
  obtain ⟨A, hAC, hAn, G, j, hmass, hlocal⟩ := exists_common_inner_sampled_slice μ F S w
    hS hsize hw v hv C hε hρ hlarge (fun z j => hcover (S z j) (hslice z j)) hmean
  refine ⟨A, hAn, hshape A hAC hAn, G, j, ?_, hlocal⟩
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast C.card_pos.mpr ⟨A, hAC⟩
  have hfrac := div_le_div_of_nonneg_left
    (show 0 ≤ α - ε - Fintype.card I * Real.exp (-p) - ρ by linarith) hcard hcount
  have h := hfrac.trans hmass
  simpa only [div_eq_mul_inv, ← Real.exp_neg, mul_comm] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueBoxSliceCoordinateDisintegration
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators

variable {U : Type*} {N : U → ℕ} {q : ℕ}

def integerPoint (A : ResidueBoxSlice N q) (j : ∀ i, Fin (A.length i)) : U → ℤ :=
  fun i => ((A.point j i).val : ℤ)

theorem integerPoint_eq (A : ResidueBoxSlice N q) (j : ∀ i, Fin (A.length i)) :
    A.integerPoint j = commonStridePoint (fun i => (A.start i : ℤ)) q
      (fun i => ((j i).val : ℤ)) := by
  funext i
  simp only [integerPoint, point, commonStridePoint, Nat.cast_add, Nat.cast_mul]

@[simp] theorem commonStrideIndex_integerPoint (A : ResidueBoxSlice N q) (hq : 0 < q)
    (j : ∀ i, Fin (A.length i)) :
    commonStrideIndex (fun i => (A.start i : ℤ)) q (A.integerPoint j) =
      (fun i => ((j i).val : ℤ)) := by
  rw [integerPoint_eq, commonStrideIndex_point _ hq]

theorem integerPoint_injective (A : ResidueBoxSlice N q) (hq : 0 < q) :
    Function.Injective A.integerPoint := by
  intro j k h
  have hi := congrArg (commonStrideIndex (fun i => (A.start i : ℤ)) q) h
  rw [A.commonStrideIndex_integerPoint hq, A.commonStrideIndex_integerPoint hq] at hi
  funext i
  apply Fin.ext
  exact_mod_cast congrFun hi i

variable [Fintype U] [DecidableEq U]

noncomputable def integerPoints (A : ResidueBoxSlice N q) : Finset (U → ℤ) :=
  Finset.univ.image A.integerPoint

theorem integerPoints_eq_commonStrideBox (A : ResidueBoxSlice N q) :
    A.integerPoints = commonStrideBox (fun i => (A.start i : ℤ)) q A.length := by
  classical
  rw [commonStrideBox_eq_image]
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_image.mpr ⟨fun i => ((j i).val : ℤ), ?_, (A.integerPoint_eq j).symm⟩
    exact (mem_integerBox _ _).mpr (fun i => ⟨by positivity, by exact_mod_cast (j i).isLt⟩)
  · intro hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hz' := (mem_integerBox _ _).mp hz
    let j : ∀ i, Fin (A.length i) := fun i => ⟨(z i).toNat, by
      have hzi := hz' i
      omega⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rw [A.integerPoint_eq]
    congr 1
    funext i
    exact Int.toNat_of_nonneg (hz' i).1

omit [Fintype U] [DecidableEq U] in
theorem progression_inside (A : ResidueBoxSlice N q) (i : U) :
    integerProgressionSupport (A.start i : ℤ) q (A.length i) ⊆
      Finset.Ico (0 : ℤ) (N i) := by
  intro y hy
  obtain ⟨j, hj0, hjlt, rfl⟩ := (mem_integerProgressionSupport_iff_parameter _ _ _ _).mp hy
  have hj : j.toNat < A.length i := by omega
  have hinside := A.inside i j.toNat hj
  have he : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
  apply Finset.mem_Ico.mpr
  constructor
  · positivity
  · rw [← he]
    exact_mod_cast hinside

theorem isDenseCommonStrideBox (A : ResidueBoxSlice N q) (hq : 0 < q)
    {ρ : ℝ} (hρ : 0 < ρ) (hA : ∀ i, 0 < A.length i)
    (hlength : ∀ i, ρ * N i ≤ 4 * q * A.length i) :
    IsDenseCommonStrideBox N (Real.log (4 * (q : ℝ) / ρ)) A.integerPoints := by
  refine ⟨fun i => (A.start i : ℤ), q, A.length, hq, hA,
    A.progression_inside, ?_, A.integerPoints_eq_commonStrideBox⟩
  intro i
  rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 4 * (q : ℝ) / ρ), inv_div]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 4 * (q : ℝ))).mpr
  nlinarith [hlength i]

theorem densityCost_nonneg (hq : 0 < q) {ρ : ℝ} (hρ : 0 < ρ) (hρone : ρ ≤ 1) :
    0 ≤ Real.log (4 * (q : ℝ) / ρ) := by
  apply Real.log_nonneg
  apply (le_div_iff₀ hρ).mpr
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
  linarith

theorem expect_integerPoints (A : ResidueBoxSlice N q) (hq : 0 < q)
    {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V] (f : (U → ℤ) → V) :
    (𝔼 x ∈ A.integerPoints, f x) =
      (𝔼 j : (∀ i, Fin (A.length i)), f (A.integerPoint j)) := by
  exact Finset.expect_image (A.integerPoint_injective hq).injOn

end Erdos3.ResidueBoxSlice

namespace Erdos3

theorem IsDenseCommonStrideBox.mono {U : Type*} [Fintype U] [DecidableEq U]
    {N : U → ℕ} {p p' : ℝ} {A : Finset (U → ℤ)}
    (hA : IsDenseCommonStrideBox N p A) (hpp' : p ≤ p') :
    IsDenseCommonStrideBox N p' A := by
  obtain ⟨c, m, H, hm, hH, hinside, hlength, heq⟩ := hA
  refine ⟨c, m, H, hm, hH, hinside, ?_, heq⟩
  intro i
  exact (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg hpp')) (Nat.cast_nonneg (N i))).trans (hlength i)

end Erdos3

end

section

namespace Erdos3

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem commonStrideBox_axis_card (c : I → ℤ) (m : ℕ) (H : I → ℕ)
    (hm : 0 < m) (hH : ∀ i, 0 < H i) (i : I) :
    ((commonStrideBox c m H).image (fun x => x i)).card = H i := by
  classical
  have hnonempty (j : I) : (integerProgressionSupport (c j) m (H j)).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_integerProgressionSupport _ _ _ hm]
    exact hH j
  have hproject := Fintype.eval_image_piFinset
    (fun j => integerProgressionSupport (c j) m (H j)) i (fun j _ => hnonempty j)
  exact (congrArg Finset.card hproject).trans (card_integerProgressionSupport _ _ _ hm)

namespace ResidueBoxSlice

variable {N : I → ℕ} {q : ℕ}

theorem length_pos_of_integerPoints_nonempty (A : ResidueBoxSlice N q)
    (hA : A.integerPoints.Nonempty) (i : I) : 0 < A.length i := by
  classical
  obtain ⟨x, hx⟩ := hA
  obtain ⟨j, _, _⟩ := Finset.mem_image.mp hx
  exact lt_of_le_of_lt (Nat.zero_le ((j i).val)) (j i).isLt

theorem length_pos_of_dense (A : ResidueBoxSlice N q) {c : ℝ}
    (hA : IsDenseCommonStrideBox N c A.integerPoints) (i : I) :
    0 < A.length i :=
  A.length_pos_of_integerPoints_nonempty hA.nonempty i

theorem length_lower_of_dense (A : ResidueBoxSlice N q) (hq : 0 < q) {c : ℝ}
    (hA : IsDenseCommonStrideBox N c A.integerPoints) (i : I) :
    Real.exp (-c) * (N i : ℝ) ≤ (A.length i : ℝ) := by
  have hlength := A.length_pos_of_dense hA
  obtain ⟨start, m, H, hm, hH, _, hdense, heq⟩ := hA
  have hcard := congrArg
    (fun s : Finset (I → ℤ) => (s.image (fun x => x i)).card) heq
  rw [A.integerPoints_eq_commonStrideBox,
    commonStrideBox_axis_card _ _ _ hq hlength,
    commonStrideBox_axis_card _ _ _ hm hH] at hcard
  rw [hcard]
  exact hdense i

end ResidueBoxSlice
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {I : Type*} {P N : I → ℕ} {q : ℕ}

namespace ResidueBoxSlice

def enlargeBox (S : ResidueBoxSlice P q) (N : I → ℕ)
    (hPN : ∀ i, P i ≤ N i) : ResidueBoxSlice N q where
  start := S.start
  length := S.length
  inside i j hj := (S.inside i j hj).trans_le (hPN i)

@[simp] theorem enlargeBox_start (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) : (S.enlargeBox N hPN).start = S.start := rfl

@[simp] theorem enlargeBox_length (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) : (S.enlargeBox N hPN).length = S.length := rfl

@[simp] theorem enlargeBox_integerPoint (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) (u : ∀ i, Fin (S.length i)) :
    (S.enlargeBox N hPN).integerPoint u = S.integerPoint u := rfl

variable [Fintype I] [DecidableEq I]

@[simp] theorem enlargeBox_integerPoints (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) :
    (S.enlargeBox N hPN).integerPoints = S.integerPoints := rfl

theorem expect_enlargeBox (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V]
    (f : (I → ℤ) → V) :
    (𝔼 x ∈ (S.enlargeBox N hPN).integerPoints, f x) =
      𝔼 x ∈ S.integerPoints, f x := rfl

end ResidueBoxSlice

variable [Fintype I] [DecidableEq I]

def integerBoxInclusion (hPN : ∀ i, P i ≤ N i) : integerBox P → integerBox N :=
  fun x => ⟨x.val, (mem_integerBox N x.val).mpr (fun i =>
    ⟨((mem_integerBox P x.val).mp x.property i).1,
      (((mem_integerBox P x.val).mp x.property i).2).trans_le
        (by exact_mod_cast hPN i)⟩)⟩

@[simp] theorem integerBoxInclusion_val (hPN : ∀ i, P i ≤ N i)
    (x : integerBox P) : (integerBoxInclusion hPN x).val = x.val := rfl

theorem IsDenseCommonStrideBox.enlargeBox {c extra : ℝ} {A : Finset (I → ℤ)}
    (hA : IsDenseCommonStrideBox P c A) (hPN : ∀ i, P i ≤ N i)
    (hside : ∀ i, Real.exp (-extra) * (N i : ℝ) ≤ (P i : ℝ)) :
    IsDenseCommonStrideBox N (c + extra) A := by
  obtain ⟨start, m, H, hm, hH, hinside, hlength, heq⟩ := hA
  refine ⟨start, m, H, hm, hH, ?_, ?_, heq⟩
  · intro i x hx
    have h := Finset.mem_Ico.mp (hinside i hx)
    exact Finset.mem_Ico.mpr ⟨h.1, h.2.trans_le (by exact_mod_cast hPN i)⟩
  · intro i
    calc
      Real.exp (-(c + extra)) * (N i : ℝ) =
          Real.exp (-c) * (Real.exp (-extra) * (N i : ℝ)) := by
            rw [neg_add, Real.exp_add, mul_assoc]
      _ ≤ Real.exp (-c) * (P i : ℝ) :=
        mul_le_mul_of_nonneg_left (hside i) (Real.exp_pos _).le
      _ ≤ (H i : ℝ) := hlength i

namespace ResidueBoxSlice

theorem enlargeBox_dense (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) {c extra : ℝ}
    (hS : IsDenseCommonStrideBox P c S.integerPoints)
    (hside : ∀ i, Real.exp (-extra) * (N i : ℝ) ≤ (P i : ℝ)) :
    IsDenseCommonStrideBox N (c + extra) (S.enlargeBox N hPN).integerPoints :=
  hS.enlargeBox hPN hside

omit [Fintype I] [DecidableEq I] in
theorem enlargeBox_length_lower (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) {c extra : ℝ}
    (hlength : ∀ i, Real.exp (-c) * (P i : ℝ) ≤ (S.length i : ℝ))
    (hside : ∀ i, Real.exp (-extra) * (N i : ℝ) ≤ (P i : ℝ)) (i : I) :
    Real.exp (-(c + extra)) * (N i : ℝ) ≤ ((S.enlargeBox N hPN).length i : ℝ) := by
  calc
    Real.exp (-(c + extra)) * (N i : ℝ) =
        Real.exp (-c) * (Real.exp (-extra) * (N i : ℝ)) := by
          rw [neg_add, Real.exp_add, mul_assoc]
    _ ≤ Real.exp (-c) * (P i : ℝ) :=
      mul_le_mul_of_nonneg_left (hside i) (Real.exp_pos _).le
    _ ≤ ((S.enlargeBox N hPN).length i : ℝ) := hlength i

@[simp] theorem enlargeBox_fullSlicePointInIntegerBox (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) (u : ∀ i, Fin (S.length i)) :
    (S.enlargeBox N hPN).fullSlicePointInIntegerBox u =
      integerBoxInclusion hPN (S.fullSlicePointInIntegerBox u) := rfl

theorem enlargeBox_fullSliceLaw_mean (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) (hlen : ∀ i, 0 < S.length i)
    (f : integerBox N → ℝ) :
    ((S.enlargeBox N hPN).fullSliceLaw hlen).mean f =
      (S.fullSliceLaw hlen).mean (fun x => f (integerBoxInclusion hPN x)) := by
  exact ((S.enlargeBox N hPN).fullSliceLaw_mean hlen f).trans
    (S.fullSliceLaw_mean hlen (fun x => f (integerBoxInclusion hPN x))).symm

theorem enlargeBox_fullSliceLaw_mean_ambient (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) (hlen : ∀ i, 0 < S.length i)
    (f : (I → ℤ) → ℝ) :
    ((S.enlargeBox N hPN).fullSliceLaw hlen).mean (fun x => f x.val) =
      (S.fullSliceLaw hlen).mean (fun x => f x.val) :=
  S.enlargeBox_fullSliceLaw_mean hPN hlen (fun x => f x.val)

theorem enlargeBox_fullSliceLaw (S : ResidueBoxSlice P q)
    (hPN : ∀ i, P i ≤ N i) (hlen : ∀ i, 0 < S.length i) :
    (S.enlargeBox N hPN).fullSliceLaw hlen =
      (S.fullSliceLaw hlen).finitePushforward (integerBoxInclusion hPN) := by
  have ext_weight {p p' : FiniteProbabilityWeights (integerBox N)}
      (h : p.weight = p'.weight) : p = p' := by
    cases p
    cases p'
    cases h
    rfl
  apply ext_weight
  funext x
  have hm := (S.enlargeBox_fullSliceLaw_mean hPN hlen
    (fun y => if y = x then 1 else 0)).trans
    (FiniteProbabilityWeights.mean_finitePushforward (S.fullSliceLaw hlen)
      (integerBoxInclusion hPN) (fun y => if y = x then 1 else 0)).symm
  simpa [FiniteProbabilityWeights.mean] using hm

end ResidueBoxSlice

omit [DecidableEq I] in

theorem RelativePatchSliceConclusion.enlargeBox {s rankBound : ℕ}
    {f : (I → ℤ) → ℝ} {target c extra : ℝ}
    (h : RelativePatchSliceConclusion s P f target rankBound c)
    (hPN : ∀ i, P i ≤ N i)
    (hside : ∀ i, Real.exp (-extra) * (N i : ℝ) ≤ (P i : ℝ))
    (hextra : 0 ≤ extra) :
    RelativePatchSliceConclusion s N f target rankBound (c + extra) := by
  obtain ⟨q, hq, S, d, Q, hlength, hd, hcost, hscore⟩ := h
  refine ⟨q, hq, S.enlargeBox N hPN, d, Q,
    S.enlargeBox_length_lower hPN hlength hside, hd, ?_, ?_⟩
  · exact hcost.trans (le_add_of_nonneg_right hextra)
  · exact (Real.exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right hextra))).trans hscore

end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators

variable {U : Type*} [Fintype U] [DecidableEq U] {N : U → ℕ} {q : ℕ}

noncomputable def finiteSites (A : ResidueBoxSlice N q) : Finset (∀ i, Fin (N i)) :=
  Finset.univ.image A.point

theorem finiteSites_image_integerCast (A : ResidueBoxSlice N q) :
    A.finiteSites.image (fun t i => ((t i).val : ℤ)) = A.integerPoints := by
  classical
  simp only [finiteSites, integerPoints, Finset.image_image]
  rfl

omit [Fintype U] [DecidableEq U] in

theorem finiteBox_integerCast_injective :
    Function.Injective (fun t : (∀ i, Fin (N i)) => fun i => ((t i).val : ℤ)) := by
  intro t u h
  funext i
  apply Fin.ext
  exact Int.ofNat_inj.mp (congrFun h i)

theorem expect_finiteSites (A : ResidueBoxSlice N q)
    {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V] (f : (U → ℤ) → V) :
    (𝔼 t ∈ A.finiteSites, f (fun i => ((t i).val : ℤ))) =
      𝔼 x ∈ A.integerPoints, f x := by
  classical
  rw [← A.finiteSites_image_integerCast]
  exact (Finset.expect_image finiteBox_integerCast_injective.injOn).symm

theorem finiteSites_nonempty (A : ResidueBoxSlice N q)
    (hA : ∀ i, 0 < A.length i) : A.finiteSites.Nonempty := by
  classical
  let j : ∀ i, Fin (A.length i) := fun i => ⟨0, hA i⟩
  exact ⟨A.point j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩

theorem finiteSites_nonempty_of_integerPoints (A : ResidueBoxSlice N q)
    (h : A.integerPoints.Nonempty) : A.finiteSites.Nonempty := by
  classical
  rw [← A.finiteSites_image_integerCast, Finset.image_nonempty] at h
  exact h

theorem finiteSites_dense (A : ResidueBoxSlice N q) {p : ℝ}
    (h : IsDenseCommonStrideBox N p A.integerPoints) :
    IsDenseCommonStrideBox N p
      (A.finiteSites.image (fun t i => ((t i).val : ℤ))) := by
  classical
  rw [A.finiteSites_image_integerCast]
  exact h

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {I V : Type*} {N : I → ℕ} {q : ℕ}

def comap (A : ResidueBoxSlice N q) (e : V → I) :
    ResidueBoxSlice (fun v => N (e v)) q where
  start v := A.start (e v)
  length v := A.length (e v)
  inside v j hj := A.inside (e v) j hj

def coordinateProjection (A : ResidueBoxSlice N q) (keep : I → Prop) :
    ResidueBoxSlice (fun i : {i // keep i} => N i) q :=
  A.comap Subtype.val

variable [Fintype I] [DecidableEq I]

theorem comap_isDenseCommonStrideBox [Fintype V] [DecidableEq V]
    (A : ResidueBoxSlice N q) (hq : 0 < q) {c : ℝ}
    (hA : IsDenseCommonStrideBox N c A.integerPoints) (e : V → I) :
    IsDenseCommonStrideBox (fun v => N (e v)) c (A.comap e).integerPoints := by
  refine ⟨fun v => ((A.comap e).start v : ℤ), q, (A.comap e).length,
    hq, ?_, (A.comap e).progression_inside, ?_,
    (A.comap e).integerPoints_eq_commonStrideBox⟩
  · intro v
    exact A.length_pos_of_dense hA (e v)
  · intro v
    exact A.length_lower_of_dense hq hA (e v)

theorem coordinateProjection_isDenseCommonStrideBox
    (A : ResidueBoxSlice N q) (hq : 0 < q) {c : ℝ}
    (hA : IsDenseCommonStrideBox N c A.integerPoints) (keep : I → Prop) :
    IsDenseCommonStrideBox (fun i : {i // keep i} => N i) c
      (A.coordinateProjection keep).integerPoints :=
  A.comap_isDenseCommonStrideBox hq hA Subtype.val

theorem mem_integerPoints_iff (A : ResidueBoxSlice N q) (x : I → ℤ) :
    x ∈ A.integerPoints ↔
      ∀ i, x i ∈ integerProgressionSupport (A.start i : ℤ) q (A.length i) := by
  rw [A.integerPoints_eq_commonStrideBox]
  exact Fintype.mem_piFinset

theorem finiteSplitPoint_mem_integerPoints
    (A : ResidueBoxSlice N q) (keep : I → Prop)
    (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i : {i // ¬keep i},
      fixed i ∈ integerProgressionSupport (A.start i : ℤ) q (A.length i))
    {x : {i // keep i} → ℤ} (hx : x ∈ (A.coordinateProjection keep).integerPoints) :
    finiteSplitPoint keep x fixed ∈ A.integerPoints := by
  apply (A.mem_integerPoints_iff _).mpr
  have hx' := ((A.coordinateProjection keep).mem_integerPoints_iff x).mp hx
  intro i
  by_cases hi : keep i
  · simpa only [finiteSplitPoint, dite_eq_left hi, coordinateProjection, comap] using hx' ⟨i, hi⟩
  · simpa only [finiteSplitPoint, dite_eq_right hi] using hfixed ⟨i, hi⟩

theorem exists_coordinate_fiber_score
    (A : ResidueBoxSlice N q) (hq : 0 < q) (hlength : ∀ i, 0 < A.length i)
    (keep : I → Prop) (score : (I → ℤ) → ℝ) {a : ℝ}
    (hmean : a ≤ 𝔼 x ∈ A.integerPoints, score x) :
    ∃ fixed : {i // ¬keep i} → ℤ,
      (∀ i : {i // ¬keep i},
        fixed i ∈ integerProgressionSupport (A.start i : ℤ) q (A.length i)) ∧
      (∀ x ∈ (A.coordinateProjection keep).integerPoints,
        finiteSplitPoint keep x fixed ∈ A.integerPoints) ∧
      a ≤ 𝔼 x ∈ (A.coordinateProjection keep).integerPoints,
        score (finiteSplitPoint keep x fixed) := by
  let e := Equiv.piEquivPiSubtypeProd keep (fun i => Fin (A.length i))
  let : ∀ i, Nonempty (Fin (A.length i)) := fun i => ⟨⟨0, hlength i⟩⟩
  let fixedOf (v : ∀ i : {i // ¬keep i}, Fin (A.length i)) : {i // ¬keep i} → ℤ :=
    fun i => ((A.start i + q * (v i).val : ℕ) : ℤ)
  have hsplit : (𝔼 j : (∀ i, Fin (A.length i)), score (A.integerPoint j)) =
      𝔼 v : (∀ i : {i // ¬keep i}, Fin (A.length i)),
        𝔼 u : (∀ i : {i // keep i}, Fin (A.length i)),
          score (finiteSplitPoint keep ((A.coordinateProjection keep).integerPoint u)
            (fixedOf v)) := by
    calc
      _ = 𝔼 uv : (∀ i : {i // keep i}, Fin (A.length i)) ×
          (∀ i : {i // ¬keep i}, Fin (A.length i)),
          score (finiteSplitPoint keep ((A.coordinateProjection keep).integerPoint uv.1)
            (fixedOf uv.2)) := by
        apply Fintype.expect_equiv e
        intro j
        congr 1
        funext i
        by_cases hi : keep i <;>
          simp [e, integerPoint, point, coordinateProjection, comap, fixedOf,
            finiteSplitPoint, hi, Equiv.piEquivPiSubtypeProd]
      _ = _ := by
        rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  rw [A.expect_integerPoints hq score, hsplit] at hmean
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
  have hfixed (i : {i // ¬keep i}) :
      fixedOf v i ∈ integerProgressionSupport (A.start i : ℤ) q (A.length i) := by
    simpa only [fixedOf, Nat.cast_add, Nat.cast_mul] using
      integerProgressionSupport_point (A.start i : ℤ) q (A.length i) hq
        (v i).val (v i).isLt
  refine ⟨fixedOf v, hfixed, ?_, ?_⟩
  · intro x hx
    exact A.finiteSplitPoint_mem_integerPoints keep (fixedOf v) hfixed hx
  · rw [(A.coordinateProjection keep).expect_integerPoints hq]
    exact hv

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {K : Type*} (oldKeep keep : K → Prop)

def axisInclusion (hsub : ∀ i, keep i → oldKeep i) (i : {i // keep i}) :
    {i // oldKeep i} :=
  ⟨i.val, hsub i.val i.property⟩

noncomputable def axisInsertion
    (fixed : {i : {i // oldKeep i} // ¬keep i.val} → ℤ)
    (u : {i // keep i} → ℤ) : {i // oldKeep i} → ℤ :=
  fun i => if hi : keep i.val then u ⟨i.val, hi⟩ else fixed ⟨i, hi⟩

@[simp] theorem axisInsertion_kept (hsub : ∀ i, keep i → oldKeep i)
    (fixed : {i : {i // oldKeep i} // ¬keep i.val} → ℤ)
    (u : {i // keep i} → ℤ) (i : {i // keep i}) :
    axisInsertion oldKeep keep fixed u (axisInclusion oldKeep keep hsub i) = u i := by
  simp [axisInsertion, axisInclusion, i.property]

theorem axisInsertion_injective (hsub : ∀ i, keep i → oldKeep i)
    (fixed : {i : {i // oldKeep i} // ¬keep i.val} → ℤ) :
    Function.Injective (axisInsertion oldKeep keep fixed) := by
  intro x y h
  funext i
  simpa only [axisInsertion_kept] using
    congrFun h (axisInclusion oldKeep keep hsub i)

variable {oldKeep keep} {N : K → ℕ} {q oldq : ℕ}

noncomputable def extendAxes
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (A : ResidueBoxSlice (fun i : {i // oldKeep i} => N i.val) oldq)
    (fixed : {i : {i // oldKeep i} // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (A.start i.val : ℤ) oldq (A.length i.val)) :
    ResidueBoxSlice (fun i : {i // oldKeep i} => N i.val) q where
  start i := if hi : keep i.val then S.start ⟨i.val, hi⟩ else (fixed ⟨i, hi⟩).toNat
  length i := if hi : keep i.val then S.length ⟨i.val, hi⟩ else 1
  inside i j hj := by
    by_cases hi : keep i.val
    · simpa only [dite_eq_left hi] using
        S.inside ⟨i.val, hi⟩ j (by simpa only [dite_eq_left hi] using hj)
    · have hj0 : j = 0 := by
        simpa only [dite_eq_right hi, Nat.lt_one_iff] using hj
      have hf := Finset.mem_Ico.mp (A.progression_inside i (hfixed ⟨i, hi⟩))
      simpa only [dite_eq_right hi, hj0, mul_zero, add_zero] using
        (show (fixed ⟨i, hi⟩).toNat < N i.val by omega)

attribute [local irreducible] integerProgressionSupport

variable [Fintype K]

theorem extendAxes_integerPoints
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (A : ResidueBoxSlice (fun i : {i // oldKeep i} => N i.val) oldq)
    (hsub : ∀ i, keep i → oldKeep i)
    (fixed : {i : {i // oldKeep i} // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (A.start i.val : ℤ) oldq (A.length i.val)) :
    (@extendAxes K oldKeep keep N q oldq S A fixed hfixed).integerPoints =
      S.integerPoints.image (axisInsertion oldKeep keep fixed) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    let t : ∀ i : {i // keep i}, Fin (S.length i) := fun i =>
      ⟨(j (axisInclusion oldKeep keep hsub i)).val, by
        simpa [extendAxes, axisInclusion, i.property] using
          (j (axisInclusion oldKeep keep hsub i)).isLt⟩
    refine Finset.mem_image.mpr ⟨S.integerPoint t,
      Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩, ?_⟩
    funext i
    by_cases hi : keep i.val
    · simp [axisInsertion, integerPoint, point, extendAxes, hi, t, axisInclusion]
    · have hj0 : (j i).val = 0 := by
        have := (j i).isLt
        simpa only [extendAxes, dite_eq_right hi, Nat.lt_one_iff] using this
      have hf := (Finset.mem_Ico.mp (A.progression_inside i (hfixed ⟨i, hi⟩))).1
      simp [axisInsertion, integerPoint, point, extendAxes, hi, hj0,
        Int.toNat_of_nonneg hf]
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hy
    let j : ∀ i, Fin ((@extendAxes K oldKeep keep N q oldq S A fixed hfixed).length i) := fun i =>
      if hi : keep i.val then
        ⟨(t ⟨i.val, hi⟩).val, by
          simp only [extendAxes, dite_eq_left hi]
          exact (t ⟨i.val, hi⟩).isLt⟩
      else ⟨0, by simp [extendAxes, hi]⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    funext i
    by_cases hi : keep i.val
    · simp [axisInsertion, integerPoint, point, extendAxes, hi, j]
    · have hf := (Finset.mem_Ico.mp (A.progression_inside i (hfixed ⟨i, hi⟩))).1
      simp [axisInsertion, integerPoint, point, extendAxes, hi, j,
        Int.toNat_of_nonneg hf]

theorem expect_extendAxes
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (A : ResidueBoxSlice (fun i : {i // oldKeep i} => N i.val) oldq)
    (hsub : ∀ i, keep i → oldKeep i)
    (fixed : {i : {i // oldKeep i} // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (A.start i.val : ℤ) oldq (A.length i.val))
    {W : Type*} [AddCommMonoid W] [Module ℚ≥0 W]
    (f : ({i // oldKeep i} → ℤ) → W) :
    (𝔼 x ∈ (@extendAxes K oldKeep keep N q oldq S A fixed hfixed).integerPoints, f x) =
      𝔼 x ∈ S.integerPoints, f (axisInsertion oldKeep keep fixed x) := by
  rw [S.extendAxes_integerPoints (N := N) A hsub fixed hfixed]
  exact Finset.expect_image (axisInsertion_injective oldKeep keep hsub fixed).injOn

theorem extendAxes_dense
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (A : ResidueBoxSlice (fun i : {i // oldKeep i} => N i.val) oldq)
    (fixed : {i : {i // oldKeep i} // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (A.start i.val : ℤ) oldq (A.length i.val))
    (hq : 0 < q) {outCost shortCost : ℝ}
    (hS : IsDenseCommonStrideBox (fun i : {i // keep i} => N i.val)
      outCost S.integerPoints)
    (hshort : ∀ i : {i // oldKeep i}, ¬keep i.val →
      (N i.val : ℝ) ≤ Real.exp shortCost) :
    IsDenseCommonStrideBox (fun i : {i // oldKeep i} => N i.val)
      (max outCost shortCost) (@extendAxes K oldKeep keep N q oldq S A fixed hfixed).integerPoints := by
  let T := @extendAxes K oldKeep keep N q oldq S A fixed hfixed
  refine ⟨fun i => (T.start i : ℤ), q, T.length, hq, ?_,
    T.progression_inside, ?_, T.integerPoints_eq_commonStrideBox⟩
  · intro i
    by_cases hi : keep i.val
    · simpa only [T, extendAxes, dite_eq_left hi] using S.length_pos_of_dense hS ⟨i.val, hi⟩
    · simp [T, extendAxes, hi]
  · intro i
    by_cases hi : keep i.val
    · calc
        _ ≤ Real.exp (-outCost) * (N i.val : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _))) (Nat.cast_nonneg _)
        _ ≤ T.length i := by
          simpa only [T, extendAxes, dite_eq_left hi] using
            S.length_lower_of_dense hq hS ⟨i.val, hi⟩
    · simp only [T, extendAxes, dite_eq_right hi, Nat.cast_one]
      calc
        _ ≤ Real.exp (-shortCost) * (N i.val : ℝ) :=
          mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))) (Nat.cast_nonneg _)
        _ ≤ Real.exp (-shortCost) * Real.exp shortCost :=
          mul_le_mul_of_nonneg_left (hshort i hi) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem extendAxes_subset
    (S : ResidueBoxSlice (fun i : {i // keep i} => N i.val) q)
    (A : ResidueBoxSlice (fun i : {i // oldKeep i} => N i.val) oldq)
    (hsub : ∀ i, keep i → oldKeep i)
    (fixed : {i : {i // oldKeep i} // ¬keep i.val} → ℤ)
    (hfixed : ∀ i, fixed i ∈ integerProgressionSupport
      (A.start i.val : ℤ) oldq (A.length i.val))
    (hS : S.integerPoints ⊆
      (A.comap (axisInclusion oldKeep keep hsub)).integerPoints) :
    (@extendAxes K oldKeep keep N q oldq S A fixed hfixed).integerPoints ⊆ A.integerPoints := by
  rw [S.extendAxes_integerPoints (N := N) A hsub fixed hfixed]
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  apply (A.mem_integerPoints_iff _).mpr
  have hu' := ((A.comap (axisInclusion oldKeep keep hsub)).mem_integerPoints_iff _).mp (hS hu)
  intro i
  by_cases hi : keep i.val
  · simpa only [axisInsertion, dite_eq_left hi, comap, axisInclusion] using hu' ⟨i.val, hi⟩
  · simpa only [axisInsertion, dite_eq_right hi] using hfixed ⟨i, hi⟩

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators Classical

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → ℕ} {q : ℕ}

theorem coordinate_complexMean
    (A : ResidueBoxSlice N q) (hq : 0 < q) (hlength : ∀ i, 0 < A.length i)
    (keep : I → Prop) (f : (I → ℤ) → ℂ) :
    (𝔼 x ∈ A.integerPoints, f x) =
      𝔼 v : (∀ i : {i // ¬keep i}, Fin (A.length i)),
        𝔼 u ∈ (A.coordinateProjection keep).integerPoints,
          f (finiteSplitPoint keep u
            (fun i => ((A.start i + q * (v i).val : ℕ) : ℤ))) := by
  let e := Equiv.piEquivPiSubtypeProd keep (fun i => Fin (A.length i))
  let : ∀ i, Nonempty (Fin (A.length i)) := fun i => ⟨⟨0, hlength i⟩⟩
  let fixedOf (v : ∀ i : {i // ¬keep i}, Fin (A.length i)) : {i // ¬keep i} → ℤ :=
    fun i => ((A.start i + q * (v i).val : ℕ) : ℤ)
  have hsplit : (𝔼 j : (∀ i, Fin (A.length i)), f (A.integerPoint j)) =
      𝔼 v : (∀ i : {i // ¬keep i}, Fin (A.length i)),
        𝔼 u : (∀ i : {i // keep i}, Fin (A.length i)),
          f (finiteSplitPoint keep ((A.coordinateProjection keep).integerPoint u)
            (fixedOf v)) := by
    calc
      _ = 𝔼 uv : (∀ i : {i // keep i}, Fin (A.length i)) ×
          (∀ i : {i // ¬keep i}, Fin (A.length i)),
          f (finiteSplitPoint keep ((A.coordinateProjection keep).integerPoint uv.1)
            (fixedOf uv.2)) := by
        apply Fintype.expect_equiv e
        intro j
        congr 1
        funext i
        by_cases hi : keep i <;>
          simp [e, integerPoint, point, coordinateProjection, comap, fixedOf,
            finiteSplitPoint, hi, Equiv.piEquivPiSubtypeProd]
      _ = _ := by
        rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
  rw [A.expect_integerPoints hq f, hsplit]
  apply Finset.expect_congr rfl
  intro v _
  exact ((A.coordinateProjection keep).expect_integerPoints hq
    (fun u => f (finiteSplitPoint keep u (fixedOf v)))).symm

theorem exists_coordinate_fiber_norm
    (A : ResidueBoxSlice N q) (hq : 0 < q) (hlength : ∀ i, 0 < A.length i)
    (keep : I → Prop) (f : (I → ℤ) → ℂ) :
    ∃ fixed : {i // ¬keep i} → ℤ,
      (∀ i : {i // ¬keep i},
        fixed i ∈ integerProgressionSupport (A.start i : ℤ) q (A.length i)) ∧
      (∀ x ∈ (A.coordinateProjection keep).integerPoints,
        finiteSplitPoint keep x fixed ∈ A.integerPoints) ∧
      ‖𝔼 x ∈ A.integerPoints, f x‖ ≤
        ‖𝔼 u ∈ (A.coordinateProjection keep).integerPoints,
          f (finiteSplitPoint keep u fixed)‖ := by
  let : ∀ i, Nonempty (Fin (A.length i)) := fun i => ⟨⟨0, hlength i⟩⟩
  let fixedOf (v : ∀ i : {i // ¬keep i}, Fin (A.length i)) : {i // ¬keep i} → ℤ :=
    fun i => ((A.start i + q * (v i).val : ℕ) : ℤ)
  have hmean : ‖𝔼 x ∈ A.integerPoints, f x‖ ≤
      𝔼 v : (∀ i : {i // ¬keep i}, Fin (A.length i)),
        ‖𝔼 u ∈ (A.coordinateProjection keep).integerPoints,
          f (finiteSplitPoint keep u (fixedOf v))‖ := by
    rw [A.coordinate_complexMean hq hlength keep f]
    exact RCLike.norm_expect_le (K := ℂ)
  obtain ⟨v, _, hv⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
  have hfixed (i : {i // ¬keep i}) :
      fixedOf v i ∈ integerProgressionSupport (A.start i : ℤ) q (A.length i) := by
    simpa only [fixedOf, Nat.cast_add, Nat.cast_mul] using
      integerProgressionSupport_point (A.start i : ℤ) q (A.length i) hq
        (v i).val (v i).isLt
  exact ⟨fixedOf v, hfixed,
    fun _ hx => A.finiteSplitPoint_mem_integerPoints keep (fixedOf v) hfixed hx, hv⟩

theorem exists_coordinate_fiber_correlation
    (A : ResidueBoxSlice N q) (hq : 0 < q) (hlength : ∀ i, 0 < A.length i)
    (keep : I → Prop) (f : (I → ℤ) → ℂ) {δ : ℝ}
    (hmean : δ ≤ ‖𝔼 x ∈ A.integerPoints, f x‖) :
    ∃ fixed : {i // ¬keep i} → ℤ,
      (∀ i : {i // ¬keep i},
        fixed i ∈ integerProgressionSupport (A.start i : ℤ) q (A.length i)) ∧
      (∀ x ∈ (A.coordinateProjection keep).integerPoints,
        finiteSplitPoint keep x fixed ∈ A.integerPoints) ∧
      δ ≤ ‖𝔼 u ∈ (A.coordinateProjection keep).integerPoints,
        f (finiteSplitPoint keep u fixed)‖ := by
  obtain ⟨fixed, hfixed, hinside, hnorm⟩ :=
    A.exists_coordinate_fiber_norm hq hlength keep f
  exact ⟨fixed, hfixed, hinside, hmean.trans hnorm⟩

end Erdos3.ResidueBoxSlice

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.LocalMajorDenseSliceNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def scaleComplex (T : D.Niltest w) (c : ℂ) : D.Niltest w where
  orbit := T.orbit
  observable := fun x => c * T.observable x
  normBound := ‖c‖₊ * T.normBound
  lipBound := ‖c‖₊ * T.lipBound
  norm_le x := by
    simpa only [norm_mul, NNReal.coe_mul, coe_nnnorm] using
      mul_le_mul_of_nonneg_left (T.norm_le x) (norm_nonneg c)
  lipschitz := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← mul_sub, norm_mul, NNReal.coe_mul, coe_nnnorm, mul_assoc] using
      mul_le_mul_of_nonneg_left (T.lipschitz.dist_le_mul x y) (norm_nonneg c)

theorem scaleComplex_eval (T : D.Niltest w) (c : ℂ) (x : σ → ℤ) :
    (T.scaleComplex c).eval x = c * T.eval x := rfl

theorem scaleComplex_evalCyclic (T : D.Niltest w) (c : ℂ) (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (T.scaleComplex c).evalCyclic N x = c * T.evalCyclic N x := rfl

theorem scaleComplex_norm (T : D.Niltest w) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    (T.scaleComplex c).normBound ≤ T.normBound := by
  change ‖c‖₊ * T.normBound ≤ T.normBound
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)

theorem scaleComplex_complexity (T : D.Niltest w) {c : ℂ} (hc : ‖c‖ ≤ 1)
    {p : ℝ} (hT : T.ComplexityLE p) : (T.scaleComplex c).ComplexityLE p := by
  refine ⟨hT.1, ?_⟩
  change Real.log (2 + ‖c‖ * (T.normBound : ℝ) + ‖c‖ * (T.lipBound : ℝ)) ≤ p
  have hn := mul_le_mul_of_nonneg_right hc T.normBound.coe_nonneg
  have hl := mul_le_mul_of_nonneg_right hc T.lipBound.coe_nonneg
  exact (Real.log_le_log (by positivity) (by linarith)).trans hT.2

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct Manifold ContDiff

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def evalReal (T : D.Niltest w) (x : σ → ℝ) : ℂ :=
  T.observable (QuotientGroup.mk (D.filtration.realification.polynomialOrbitRealEval w x T.orbit))

theorem evalReal_integer (T : D.Niltest w) (x : σ → ℤ) :
    T.evalReal (fun i => (x i : ℝ)) = T.eval x := by
  unfold evalReal eval
  rw [NilpotentLieFiltration.polynomialOrbitRealEval_integer]

theorem norm_evalReal_le (T : D.Niltest w) (x : σ → ℝ) : ‖T.evalReal x‖ ≤ T.normBound :=
  T.norm_le _

theorem continuous_evalReal [Fintype σ] (T : D.Niltest w) : Continuous T.evalReal := by
  let := D.metricSpace
  let := NilpotentLieBCHGroup.basisChartedSpace
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  have hp := D.filtration.realification.contMDiff_polynomialOrbitRealEval
    (D.basis.baseChange ℝ) w T.orbit ⊤
  exact T.lipschitz.continuous.comp (QuotientGroup.continuous_mk.comp hp.continuous)

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def expNormalize (T : D.Niltest w) (p : ℝ) : D.Niltest w :=
  T.scaleComplex (Real.exp (-p) : ℂ)

theorem expNormalize_norm (T : D.Niltest w) {p : ℝ} (hT : T.ComplexityLE p) :
    (T.expNormalize p).normBound ≤ 1 := by
  have hb := T.observable_budget hT
  have hl := T.lipBound.coe_nonneg
  have hn : (T.normBound : ℝ) ≤ Real.exp p := by linarith
  change ‖(Real.exp (-p) : ℂ)‖₊ * T.normBound ≤ 1
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_mul, coe_nnnorm, NNReal.coe_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-p))]
  calc
    _ ≤ Real.exp (-p) * Real.exp p := mul_le_mul_of_nonneg_left hn (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem expNormalize_complexity (T : D.Niltest w) {p : ℝ} (hT : T.ComplexityLE p) :
    (T.expNormalize p).ComplexityLE p := by
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hT.1.1
  apply T.scaleComplex_complexity _ hT
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-p))]
  exact Real.exp_le_one_iff.mpr (by linarith)

theorem expNormalize_eval (T : D.Niltest w) (p : ℝ) (x : σ → ℤ) :
    (T.expNormalize p).eval x = (Real.exp (-p) : ℂ) * T.eval x := rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem exists_bounded_niltest_pair_sum {J σ L K : Type*} [Fintype J] [Nonempty J]
    [LieRing L] [LieAlgebra ℚ L] [LieRing K] [LieAlgebra ℚ K]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] K)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] K)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] K)] [T2Space (ℝ ⊗[ℚ] K)]
    {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
    (E : RationalFilteredNilmanifold K t e) (w : σ → ℕ)
    (gD : D.filtration.realification.PolynomialOrbit w)
    (gE : E.filtration.realification.PolynomialOrbit w)
    (A : J → D.Niltest w) (B : J → E.Niltest w) (c : J → ℂ) {p : ℝ}
    (hAnorm : ∀ j, (A j).normBound ≤ 1) (hBnorm : ∀ j, (B j).normBound ≤ 1)
    (hA : ∀ j, (A j).ComplexityLE p) (hB : ∀ j, (B j).ComplexityLE p)
    (hAg : ∀ j, (A j).orbit = gD) (hBg : ∀ j, (B j).orbit = gE)
    (hc : ∀ j, ‖c j‖ ≤ 2) :
    ∃ N : ℕ, 0 < N ∧ N = 2 * Fintype.card J ∧
      ∃ (A' : Fin N → D.Niltest w) (B' : Fin N → E.Niltest w),
        (∀ j, (A' j).normBound ≤ 1) ∧ (∀ j, (B' j).normBound ≤ 1) ∧
        (∀ j, (A' j).ComplexityLE p) ∧ (∀ j, (B' j).ComplexityLE p) ∧
        (∀ j, (A' j).orbit = gD) ∧ (∀ j, (B' j).orbit = gE) ∧
        ∀ x, ∑ j, (A' j).eval x * (B' j).eval x =
          ∑ j, ((A j).eval x * (B j).eval x) * c j := by
  classical
  let f := (Fintype.equivFin (Bool × J)).symm
  let A' (j : Fin (Fintype.card (Bool × J))) :=
    (A (f j).2).scaleComplex (c (f j).2 / 2)
  let B' (j : Fin (Fintype.card (Bool × J))) := B (f j).2
  refine ⟨Fintype.card (Bool × J), Fintype.card_pos, ?_, A', B', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_bool]
  · intro j
    exact ((A (f j).2).scaleComplex_norm (norm_complex_half_le_one (hc (f j).2))).trans (hAnorm _)
  · intro j
    exact hBnorm _
  · intro j
    exact (A (f j).2).scaleComplex_complexity (norm_complex_half_le_one (hc (f j).2)) (hA _)
  · intro j
    exact hB _
  · intro j
    exact hAg _
  · intro j
    exact hBg _
  · intro x
    exact (f.sum_comp (fun j => (c j.2 / 2 * (A j.2).eval x) * (B j.2).eval x)).trans
      (sum_double_half_products (fun j => (A j).eval x) (fun j => (B j).eval x) c)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def phaseShift (T : D.Niltest w) (a : ℝ) : D.Niltest w :=
  T.scaleComplex (Real.fourierChar a : ℂ)

@[simp] theorem phaseShift_orbit (T : D.Niltest w) (a : ℝ) :
    (T.phaseShift a).orbit = T.orbit := rfl

@[simp] theorem phaseShift_normBound (T : D.Niltest w) (a : ℝ) :
    (T.phaseShift a).normBound = T.normBound := by
  have hn : ‖(Real.fourierChar a : ℂ)‖₊ = 1 := by
    apply NNReal.coe_injective
    exact Circle.norm_coe _
  change ‖(Real.fourierChar a : ℂ)‖₊ * T.normBound = T.normBound
  rw [hn, one_mul]

@[simp] theorem phaseShift_lipBound (T : D.Niltest w) (a : ℝ) :
    (T.phaseShift a).lipBound = T.lipBound := by
  have hn : ‖(Real.fourierChar a : ℂ)‖₊ = 1 := by
    apply NNReal.coe_injective
    exact Circle.norm_coe _
  change ‖(Real.fourierChar a : ℂ)‖₊ * T.lipBound = T.lipBound
  rw [hn, one_mul]

@[simp] theorem phaseShift_complexity_iff (T : D.Niltest w) (a p : ℝ) :
    (T.phaseShift a).ComplexityLE p ↔ T.ComplexityLE p := by
  simp only [ComplexityLE, phaseShift_normBound, phaseShift_lipBound]

@[simp] theorem phaseShift_eval (T : D.Niltest w) (a : ℝ) (u : σ → ℤ) :
    (T.phaseShift a).eval u = (Real.fourierChar a : ℂ) * T.eval u := rfl

@[simp] theorem phaseShift_evalReal (T : D.Niltest w) (a : ℝ) (u : σ → ℝ) :
    (T.phaseShift a).evalReal u = (Real.fourierChar a : ℂ) * T.evalReal u := rfl

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalTorus

instance zeroAlgebraSubsingleton : Subsingleton (Algebra 0) :=
  inferInstanceAs (Subsingleton (Fin 0 → ℚ))

def trivialFiltration (s : ℕ) : NilpotentLieFiltration (Algebra 0) s where
  layer _ := ⊤
  antitone _ _ _ := le_rfl
  one_eq_top := rfl
  lie_mem _ _ := Submodule.mem_top
  terminal := by
    apply le_antisymm _ bot_le
    intro x _
    simpa only [Submodule.mem_bot] using (Subsingleton.elim x 0)

theorem trivialFiltration_basis_layers (s j : ℕ) :
    (trivialFiltration s).layer j = Submodule.span ℚ ((basis 0) '' {_i : Fin 0 | j ≤ (0 : ℕ)}) := by
  ext x
  rw [Subsingleton.elim x 0]
  simp only [Submodule.zero_mem]

theorem trivial_lattice_inner_grid (s : ℕ) :
    scaledIntegerGrid 1 ⊆ bchSubgroupCoordinates (basis 0) (⊤ : Subgroup (trivialFiltration s).Group) := by
  intro x _
  trivial

theorem trivial_lattice_outer_grid (s : ℕ) :
    bchSubgroupCoordinates (basis 0) (⊤ : Subgroup (trivialFiltration s).Group) ⊆ denominatorGrid 1 := by
  intro x _
  exact ⟨0, fun i => Fin.elim0 i⟩

noncomputable def trivialNilmanifold (s : ℕ) : RationalFilteredNilmanifold (Algebra 0) s 0 :=
  (trivialFiltration s).ofAdaptedBasis (basis 0) (fun _ => 0) (trivialFiltration_basis_layers s)
    ⊤ 1 (by omega) (trivial_lattice_inner_grid s) (trivial_lattice_outer_grid s)

theorem trivialNilmanifold_geometry (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (trivialNilmanifold s).GeometryComplexityLE p := by
  apply (trivialFiltration s).ofAdaptedBasis_geometry (basis 0) (fun _ => 0)
    (trivialFiltration_basis_layers s) ⊤ 1 (by omega)
    (trivial_lattice_inner_grid s) (trivial_lattice_outer_grid s) hp (by simpa using hp)
  · simpa only [Nat.cast_one] using Real.one_le_exp hp
  · intro i
    exact Fin.elim0 i

theorem trivialNilmanifold_const_one_complexity (s : ℕ) {σ : Type*} (w : σ → ℕ) {p : ℝ}
    (hp : 2 ≤ p) :
    (RationalFilteredNilmanifold.Niltest.const (trivialNilmanifold s) w 1).ComplexityLE p := by
  refine ⟨trivialNilmanifold_geometry s (by linarith), ?_⟩
  change Real.log (2 + (‖(1 : ℂ)‖₊ : ℝ) + (0 : ℝ)) ≤ p
  simp only [nnnorm_one, NNReal.coe_one, add_zero]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at *
  linarith

end Erdos3.RationalTorus

end

section

namespace Erdos3

open MvPolynomial

variable {U : Type*}

noncomputable def zeroDegreePolynomialPhaseNiltest (w : U → ℕ)
    (P : MvPolynomial U ℝ) : (RationalTorus.trivialNilmanifold 0).Niltest w :=
  RationalFilteredNilmanifold.Niltest.const (RationalTorus.trivialNilmanifold 0) w
    (Real.fourierChar (P.coeff 0) : ℂ)

@[simp] theorem zeroDegreePolynomialPhaseNiltest_normBound (w : U → ℕ)
    (P : MvPolynomial U ℝ) :
    (zeroDegreePolynomialPhaseNiltest w P).normBound = 1 := by
  apply NNReal.eq
  exact Circle.norm_coe _

theorem zeroDegreePolynomialPhaseNiltest_complexity (w : U → ℕ)
    (P : MvPolynomial U ℝ) {p : ℝ} (hp : 2 ≤ p) :
    (zeroDegreePolynomialPhaseNiltest w P).ComplexityLE p := by
  refine ⟨RationalTorus.trivialNilmanifold_geometry 0 (by linarith), ?_⟩
  change Real.log (2 + (‖(Real.fourierChar (P.coeff 0) : ℂ)‖₊ : ℝ) + 0) ≤ p
  simp only [coe_nnnorm, Circle.norm_coe, add_zero]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at h ⊢
  linarith

theorem zeroDegreePolynomialPhaseNiltest_evalReal (w : U → ℕ)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ 0) (u : U → ℝ) :
    (zeroDegreePolynomialPhaseNiltest w P).evalReal u =
      (Real.fourierChar (eval u P) : ℂ) := by
  have heq : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
  change (Real.fourierChar (P.coeff 0) : ℂ) = (Real.fourierChar (eval u P) : ℂ)
  conv_rhs => rw [heq, eval_C]

theorem exists_zeroDegreePolynomialPhaseNiltest (w : U → ℕ)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ 0) :
    ∃ T : (RationalTorus.trivialNilmanifold 0).Niltest w,
      T.normBound = 1 ∧ T.ComplexityLE 2 ∧
      ∀ u : U → ℝ, T.evalReal u = (Real.fourierChar (eval u P) : ℂ) :=
  ⟨zeroDegreePolynomialPhaseNiltest w P,
    zeroDegreePolynomialPhaseNiltest_normBound w P,
    zeroDegreePolynomialPhaseNiltest_complexity w P le_rfl,
    zeroDegreePolynomialPhaseNiltest_evalReal w P hP⟩

end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module NilpotentLieBCHGroup
open scoped NNReal TensorProduct

variable {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]

noncomputable def weightedTranslationBufferedObservable (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ) :
    (weightedTranslationNilmanifold w d hw hwd).Space → ℂ :=
  bufferedTranslationQuotientPhase Ψ D₀ ∘ weightedTranslationPhaseQuotientMap w d hw hwd

@[simp] theorem weightedTranslationBufferedObservable_mk (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : (weightedFiltration w d hwd).realification.Group) :
    weightedTranslationBufferedObservable w d hw hwd Ψ D₀ (QuotientGroup.mk g) =
      bufferedTranslationPhase Ψ D₀ (bchRealTranslationHom w d hwd g) := rfl

theorem weightedTranslationBufferedObservable_norm_le_one (Ψ : PatchKernel m)
    (D₀ : MvPolynomial (Fin m) ℝ)
    (g : (weightedTranslationNilmanifold w d hw hwd).Space) :
    ‖weightedTranslationBufferedObservable w d hw hwd Ψ D₀ g‖ ≤ 1 :=
  bufferedTranslationQuotientPhase_norm_le_one Ψ D₀ _

variable [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]

theorem weightedTranslationBufferedObservable_lipschitz
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M) :
    letI := (weightedTranslationNilmanifold w d hw hwd).metricSpace
    LipschitzWith (2 * bufferedTranslationTermLip w d Ψ M)
      (weightedTranslationBufferedObservable w d hw hwd Ψ D₀) := by
  let e := (weightedOrderedBasis w d hw).baseChange ℝ
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d) := e.finiteDimensional_of_finite
  let := rightMetricSpace
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot) e
  let := rightMetricSpace_isIsometricSMul
    (hnil := (weightedFiltration w d hwd).realification.lowerCentralSeries_eq_bot) e
  exact rightCosetMetricSpace_lipschitz_lift
    (weightedTranslationNilmanifold w d hw hwd).realLattice
    (weightedTranslationNilmanifold w d hw hwd).realLattice_closed_discrete.1
    (weightedTranslationBufferedObservable w d hw hwd Ψ D₀)
    (bufferedTranslationPhase_lipschitz w d hw hd hwd Ψ D₀ M hdegree hD)

noncomputable def weightedTranslationBufferedNiltest {U : Type*} (ω : U → ℕ)
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) :
    (weightedTranslationNilmanifold w d hw hwd).Niltest ω where
  orbit := q
  observable := weightedTranslationBufferedObservable w d hw hwd Ψ D₀
  normBound := 1
  lipBound := 2 * bufferedTranslationTermLip w d Ψ M
  norm_le := weightedTranslationBufferedObservable_norm_le_one w d hw hwd Ψ D₀
  lipschitz := weightedTranslationBufferedObservable_lipschitz w d hw hwd hd Ψ D₀ M hdegree hD

@[simp] theorem weightedTranslationBufferedNiltest_eval {U : Type*} (ω : U → ℕ)
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) (t : U → ℤ) :
    (weightedTranslationBufferedNiltest w d hw hwd ω hd Ψ D₀ M hdegree hD q).eval t =
      bufferedTranslationPhase Ψ D₀ (bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).realification.polynomialOrbitEval ω t q)) := rfl

@[simp] theorem weightedTranslationBufferedNiltest_evalReal {U : Type*} (ω : U → ℕ)
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) (t : U → ℝ) :
    (weightedTranslationBufferedNiltest w d hw hwd ω hd Ψ D₀ M hdegree hD q).evalReal t =
      bufferedTranslationPhase Ψ D₀ (bchRealTranslationHom w d hwd
        ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval ω t q)) := rfl

theorem weightedTranslationBufferedNiltest_complexity {U : Type*} (ω : U → ℕ)
    (hd : 0 < d) (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (M : ℝ≥0)
    (hdegree : D₀.totalDegree ≤ d) (hD : realPolynomialMass D₀ ≤ M)
    (q : (weightedFiltration w d hwd).realification.PolynomialOrbit ω) {p : ℝ}
    (hgeometry : (weightedTranslationNilmanifold w d hw hwd).GeometryComplexityLE p)
    (hbound : Real.log (3 + (2 * bufferedTranslationTermLip w d Ψ M : ℝ≥0)) ≤ p) :
    (weightedTranslationBufferedNiltest w d hw hwd ω hd Ψ D₀ M hdegree hD q).ComplexityLE p := by
  refine ⟨hgeometry, ?_⟩
  simpa only [weightedTranslationBufferedNiltest, NNReal.coe_one,
    show (2 : ℝ) + 1 = 3 by norm_num] using hbound

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.OrdinaryPolynomialPhase

open MvPolynomial PolynomialTranslationLie
open scoped TensorProduct NNReal

def weight : Fin 0 → ℕ := fun _ => 1

theorem weight_pos : ∀ i, 0 < weight i := fun i => Fin.elim0 i

theorem weight_le (s : ℕ) : ∀ i, weight i ≤ s := fun i => Fin.elim0 i

noncomputable local instance phaseBasisFintype (s : ℕ) :
    Fintype (WeightedBasisIndex weight s) := by
  let := weightedBasisIndex_finite weight s weight_pos
  exact Fintype.ofFinite _

noncomputable abbrev nilmanifold (s : ℕ) :=
  weightedTranslationNilmanifold weight s weight_pos (weight_le s)

noncomputable def budget (s : ℕ) : ℝ :=
  max ((0 + (0 + 1)^s + s.factorial + 2*s + 1 : ℕ) : ℝ)
    (Real.log (3 + (2 * bufferedTranslationTermLip weight s
      (localTentKernel 0 8 (by decide)) 0 : ℝ≥0)))

theorem two_le_budget (s : ℕ) : 2 ≤ budget s := by
  apply le_trans _ (le_max_left _ _)
  have hf := Nat.factorial_pos s
  have hn : 2 ≤ 0 + (0 + 1)^s + s.factorial + 2*s + 1 := by
    simp only [zero_add, one_pow]
    omega
  exact_mod_cast hn

theorem nilmanifold_geometry (s : ℕ) : (nilmanifold s).GeometryComplexityLE (budget s) := by
  apply RationalFilteredNilmanifold.GeometryComplexityLE.mono _
    (weightedTranslationNilmanifold_complexity_budget weight s weight_pos (weight_le s))
  simpa only [Fintype.card_fin, budget] using le_max_left
    (((0 + (0 + 1)^s + s.factorial + 2*s + 1 : ℕ) : ℝ))
    (Real.log (3 + (2 * bufferedTranslationTermLip weight s
      (localTentKernel 0 8 (by decide)) 0 : ℝ≥0)))

theorem specialize_rename {U : Type*} (P : MvPolynomial U ℝ) (u : U → ℝ) :
    specializeMajorParameters (RingHom.id ℝ) (rename (Sum.inl : U → U ⊕ Fin 0) P) u =
      C (eval u P) := by
  simp only [specializeMajorParameters, RingHom.comp_id, eval₂Hom_rename]
  change eval₂ C (fun i => C (u i)) P = C (eval u P)
  exact (eval₂_comp C u P).symm

theorem exists_phase_orbit {U : Type*} (s : ℕ) (hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) :
    ∃ q : (nilmanifold s).filtration.realification.PolynomialOrbit (fun _ : U => 1),
      ∀ u : U → ℝ,
        bchRealTranslationHom weight s (weight_le s)
          ((nilmanifold s).filtration.realification.polynomialOrbitRealEval
            (fun _ : U => 1) u q) = ⟨0, C (eval u P)⟩ := by
  have hslot : ∀ u : U → ℝ,
      specializeMajorParameters (RingHom.id ℝ) (rename (Sum.inl : U → U ⊕ Fin 0) P) u ∈
        weightedSupportLT weight s := by
    intro u α _
    have hα : α = 0 := Subsingleton.elim _ _
    change Finsupp.weight weight α < s
    simpa only [hα, map_zero] using hs
  obtain ⟨q, hq⟩ := exists_translation_coordinate_polynomialOrbit weight s weight_pos
    (weight_le s) (fun _ : Fin 0 => (0 : MvPolynomial U ℝ)) (fun i => Fin.elim0 i)
    (rename Sum.inl P)
    (majorParameterRename_degree (fun _ : U => 1) weight
      ((mem_weightedSupportLE_one_iff P s).mpr hP)) hslot
  refine ⟨q, fun u => ?_⟩
  change bchRealTranslationHom weight s (weight_le s)
    ((weightedFiltration weight s (weight_le s)).realification.polynomialOrbitRealEval
      (fun _ : U => 1) u q) = _
  rw [hq u, specialize_rename]
  rfl

variable {s : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra weight s)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra weight s)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra weight s)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra weight s)]

theorem exists_niltest {U : Type*} (hs : 0 < s)
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) :
    ∃ T : (nilmanifold s).Niltest (fun _ : U => 1),
      T.normBound = 1 ∧ T.ComplexityLE (budget s) ∧
      ∀ u : U → ℝ, T.evalReal u = (Real.fourierChar (eval u P) : ℂ) := by
  obtain ⟨q, hq⟩ := exists_phase_orbit s hs P hP
  let Ψ := localTentKernel 0 8 (by decide)
  let T := weightedTranslationBufferedNiltest weight s weight_pos (weight_le s)
    (fun _ : U => 1) hs Ψ 0 0 (by simp) (by simp [realPolynomialMass]) q
  refine ⟨T, rfl, ?_, ?_⟩
  · apply weightedTranslationBufferedNiltest_complexity
    · exact nilmanifold_geometry s
    · exact le_max_right _ _
  · intro u
    change bufferedTranslationPhase Ψ 0 (bchRealTranslationHom weight s (weight_le s)
      ((nilmanifold s).filtration.realification.polynomialOrbitRealEval
        (fun _ : U => 1) u q)) = _
    rw [hq u]
    rw [bufferedTranslationPhase_eq_chart Ψ 0 _ 0 (fun i => Fin.elim0 i)]
    have hd : ∀ x y : Fin 0 → ℝ, dist x y = 0 := by
      intro x y
      rw [Subsingleton.elim x y, dist_self]
    simp [bufferedTranslationTerm, translationPhaseArgument, Ψ, localTentKernel, hd]

theorem exists_niltest_of_degree {U : Type*}
    (P : MvPolynomial U ℝ) (hP : P.totalDegree ≤ s) :
    ∃ T : (nilmanifold s).Niltest (fun _ : U => 1),
      T.normBound = 1 ∧ T.ComplexityLE (budget s) ∧
      ∀ u : U → ℝ, T.evalReal u = (Real.fourierChar (eval u P) : ℂ) := by
  by_cases hs : 0 < s
  · exact exists_niltest hs P hP
  · have hs : s = 0 := by omega
    subst s
    let T := RationalFilteredNilmanifold.Niltest.const (nilmanifold 0)
      (fun _ : U => 1) (Real.fourierChar (P.coeff 0) : ℂ)
    have hn : T.normBound = 1 := by
      apply NNReal.eq
      exact Circle.norm_coe _
    refine ⟨T, hn, ⟨nilmanifold_geometry 0, ?_⟩, ?_⟩
    · rw [hn]
      change Real.log (2 + (1 : ℝ) + 0) ≤ budget 0
      have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      norm_num at hl ⊢
      exact hl.trans (two_le_budget 0)
    · intro u
      have heq : P = C (P.coeff 0) :=
        totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
      change (Real.fourierChar (P.coeff 0) : ℂ) = (Real.fourierChar (eval u P) : ℂ)
      conv_rhs => rw [heq, eval_C]

end Erdos3.OrdinaryPolynomialPhase

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators TensorProduct

variable {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]

theorem exists_localMajor_slice_niltest
    (N : U → ℕ) (q : ℕ) (hq : 0 < q)
    (P E R : MvPolynomial U ℝ) (hP : P.totalDegree ≤ n + 1)
    (hE : E.totalDegree ≤ n + 1)
    (htop : homogeneousComponent (n + 1) P = E + R)
    (hR : realPolynomialCoefficientGrid q R)
    (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hcoeff : ∀ α, |E.coeff α| ≤ M / monomialScale (fun i => (N i : ℝ)) α)
    (f : (∀ i, Fin (N i)) → ℝ) :
    let K := ((n + 1 : ℕ) + 1 : ℝ) * ((Fintype.card U : ℝ) + 1) ^ (n + 1) *
      M * Fintype.card U * (n + 1)
    let ρ := min 1 (δ / (K + 1))
    (∀ i, 4 * (q : ℝ) ≤ ρ * N i) →
    ∃ A : ResidueBoxSlice N q,
      (∀ i, 0 < A.length i ∧ ρ * N i ≤ 4 * q * A.length i) ∧
      (𝔼 x, f x) ≤ (𝔼 j : (∀ i, Fin (A.length i)), f (A.point j)) ∧
      ∃ T : (OrdinaryPolynomialPhase.nilmanifold n).Niltest (fun _ : U => 1),
        T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget n) ∧
        1 - 2 * Real.pi * δ ≤ ‖𝔼 j : (∀ i, Fin (A.length i)),
          (Real.fourierChar (eval (fun i => ((A.point j i).val : ℝ)) P) : ℂ) *
            star (T.eval (fun i => ((j i).val : ℤ)))‖ := by
  intro K ρ hlarge
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hKρ : K * ρ ≤ δ := by
    have hle := (le_div_iff₀ (by linarith : 0 < K + 1)).mp
      (min_le_right (1 : ℝ) (δ / (K + 1)))
    change ρ * (K + 1) ≤ δ at hle
    nlinarith
  obtain ⟨A, hA, hscore, hslow⟩ := exists_slowPolynomial_residueSlice N hq hρ
    (min_le_left _ _) hM hlarge E hE hcoeff f
  let r : U → ℤ := fun i => (A.start i : ℤ)
  let v : (∀ i, Fin (A.length i)) → U → ℤ := fun j i => ((j i).val : ℤ)
  let Q := localMajorLowerPhase n q r P
  obtain ⟨T, hnorm, hbudget, hT⟩ := OrdinaryPolynomialPhase.exists_niltest_of_degree
    Q (localMajorLowerPhase_totalDegree_le n q r P hP)
  refine ⟨A, hA, hscore, T, hnorm, hbudget, ?_⟩
  let : ∀ i, Nonempty (Fin (A.length i)) := fun i => ⟨⟨0, (hA i).1⟩⟩
  have hpoint (j : ∀ i, Fin (A.length i)) :
      (fun i => ((r i + (q : ℤ) * v j i : ℤ) : ℝ)) =
        (fun i => ((A.point j i).val : ℝ)) := by
    funext i
    simp only [r, v, ResidueBoxSlice.point, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  have hlocal := (localMajorPhaseCorrelation
    (FiniteProbabilityWeights.uniform (∀ i, Fin (A.length i))) v n q hq r P E R hP htop hR
    (eval (fun i => (A.start i : ℝ)) E) δ (by
      intro j _
      rw [hpoint j]
      exact (hslow j).trans (by simpa only [K, Nat.cast_add, Nat.cast_one] using hKρ))).2
  rw [FiniteProbabilityWeights.uniform_complexMean] at hlocal
  have heval (j : ∀ i, Fin (A.length i)) : T.eval (v j) =
      (Real.fourierChar (eval (fun i => (v j i : ℝ)) Q) : ℂ) := by
    rw [← T.evalReal_integer, hT]
  simpa only [hpoint, heval, Q, v] using hlocal

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators TensorProduct

variable {U : Type*} [Fintype U] [DecidableEq U] {n : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]

theorem exists_localMajor_dense_slice_niltest
    (N : U → ℕ) (q : ℕ) (hq : 0 < q)
    (P E R : MvPolynomial U ℝ) (hP : P.totalDegree ≤ n + 1)
    (hE : E.totalDegree ≤ n + 1)
    (htop : homogeneousComponent (n + 1) P = E + R)
    (hR : realPolynomialCoefficientGrid q R)
    (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hcoeff : ∀ α, |E.coeff α| ≤ M / monomialScale (fun i => (N i : ℝ)) α)
    (f : (U → ℤ) → ℝ) :
    let K := ((n + 1 : ℕ) + 1 : ℝ) * ((Fintype.card U : ℝ) + 1) ^ (n + 1) *
      M * Fintype.card U * (n + 1)
    let ρ := min 1 (δ / (K + 1))
    (∀ i, 4 * (q : ℝ) ≤ ρ * N i) →
    ∃ A : ResidueBoxSlice N q,
      IsDenseCommonStrideBox N (Real.log (4 * (q : ℝ) / ρ)) A.integerPoints ∧
      (𝔼 x : (∀ i, Fin (N i)), f (fun i => ((x i).val : ℤ))) ≤
        (𝔼 x ∈ A.integerPoints, f x) ∧
      ∃ T : (OrdinaryPolynomialPhase.nilmanifold n).Niltest (fun _ : U => 1),
        T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget n) ∧
        1 - 2 * Real.pi * δ ≤ ‖𝔼 x ∈ A.integerPoints,
          (Real.fourierChar (eval (fun i => (x i : ℝ)) P) : ℂ) *
            star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))‖ := by
  intro K ρ hlarge
  obtain ⟨A, hA, hscore, T, hnorm, hbudget, hcorr⟩ := exists_localMajor_slice_niltest
    N q hq P E R hP hE htop hR M δ hM hδ hcoeff
    (fun x => f (fun i => ((x i).val : ℤ))) hlarge
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hδ (by linarith))
  refine ⟨A, A.isDenseCommonStrideBox hq hρ (fun i => (hA i).1)
    (fun i => (hA i).2), ?_, T, hnorm, hbudget, ?_⟩
  · rw [A.expect_integerPoints hq]
    exact hscore
  · rw [A.expect_integerPoints hq]
    simp only [A.commonStrideIndex_integerPoint hq, ResidueBoxSlice.integerPoint,
      Int.cast_natCast]
    exact hcorr

theorem major_phase_nine_tenths :
    1 - 2 * Real.pi * (1 / (20 * Real.pi)) = (9 / 10 : ℝ) := by
  field_simp
  ring

theorem exists_localMajor_dense_slice_niltest_nine_tenths
    (N : U → ℕ) (q : ℕ) (hq : 0 < q)
    (P E R : MvPolynomial U ℝ) (hP : P.totalDegree ≤ n + 1)
    (hE : E.totalDegree ≤ n + 1)
    (htop : homogeneousComponent (n + 1) P = E + R)
    (hR : realPolynomialCoefficientGrid q R)
    (M : ℝ) (hM : 0 ≤ M)
    (hcoeff : ∀ α, |E.coeff α| ≤ M / monomialScale (fun i => (N i : ℝ)) α)
    (f : (U → ℤ) → ℝ) :
    let K := ((n + 1 : ℕ) + 1 : ℝ) * ((Fintype.card U : ℝ) + 1) ^ (n + 1) *
      M * Fintype.card U * (n + 1)
    let ρ := min 1 ((1 / (20 * Real.pi)) / (K + 1))
    (∀ i, 4 * (q : ℝ) ≤ ρ * N i) →
    ∃ A : ResidueBoxSlice N q,
      IsDenseCommonStrideBox N (Real.log (4 * (q : ℝ) / ρ)) A.integerPoints ∧
      (𝔼 x : (∀ i, Fin (N i)), f (fun i => ((x i).val : ℤ))) ≤
        (𝔼 x ∈ A.integerPoints, f x) ∧
      ∃ T : (OrdinaryPolynomialPhase.nilmanifold n).Niltest (fun _ : U => 1),
        T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget n) ∧
        (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ A.integerPoints,
          (Real.fourierChar (eval (fun i => (x i : ℝ)) P) : ℂ) *
            star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))‖ := by
  simpa only [major_phase_nine_tenths] using exists_localMajor_dense_slice_niltest
    N q hq P E R hP hE htop hR M (1 / (20 * Real.pi)) hM (by positivity) hcoeff f

theorem exists_localMajor_dense_slice_niltest_early
    (N : U → ℕ) (q : ℕ) (hq : 0 < q)
    (P E R : MvPolynomial U ℝ) (hP : P.totalDegree ≤ n + 1)
    (hE : E.totalDegree ≤ n + 1)
    (htop : homogeneousComponent (n + 1) P = E + R)
    (hR : realPolynomialCoefficientGrid q R)
    (M p : ℝ) (hM : 0 ≤ M) (hp : 1 ≤ p)
    (hdim : (Fintype.card U : ℝ) ≤ p) (hMexp : M ≤ Real.exp p)
    (hqexp : (q : ℝ) ≤ Real.exp p)
    (hcoeff : ∀ α, |E.coeff α| ≤ M / monomialScale (fun i => (N i : ℝ)) α)
    (f : (U → ℤ) → ℝ)
    (hN : ∀ i, Real.exp ((p + (n + 401 : ℕ)) ^ (n + 401)) ≤ (N i : ℝ)) :
    ∃ A : ResidueBoxSlice N q,
      IsDenseCommonStrideBox N ((p + (n + 401 : ℕ)) ^ (n + 401)) A.integerPoints ∧
      (𝔼 x : (∀ i, Fin (N i)), f (fun i => ((x i).val : ℤ))) ≤
        (𝔼 x ∈ A.integerPoints, f x) ∧
      ∃ T : (OrdinaryPolynomialPhase.nilmanifold n).Niltest (fun _ : U => 1),
        T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget n) ∧
        (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ A.integerPoints,
          (Real.fourierChar (eval (fun i => (x i : ℝ)) P) : ℂ) *
            star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))‖ := by
  let ρ := slowPolynomialSliceRadius (n + 1) (Fintype.card U) M
  have hρ : 0 < ρ := slowPolynomialSliceRadius_pos _ _ hM
  have hcost : Real.log (4 * (q : ℝ) / ρ) ≤ (p + (n + 401 : ℕ)) ^ (n + 401) := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using slowPolynomialSlice_log_cost
      (n + 1) (Fintype.card U) hp hdim hM hMexp (by exact_mod_cast hq) hqexp
  have hlarge : ∀ i, 4 * (q : ℝ) ≤ ρ * N i := by
    intro i
    have hratio : 4 * (q : ℝ) / ρ ≤ Real.exp ((p + (n + 401 : ℕ)) ^ (n + 401)) :=
      (Real.log_le_iff_le_exp (by positivity)).mp hcost
    simpa only [mul_comm] using (div_le_iff₀ hρ).mp (hratio.trans (hN i))
  obtain ⟨A, hA, hscore, hT⟩ := exists_localMajor_dense_slice_niltest_nine_tenths
    N q hq P E R hP hE htop hR M hM hcoeff f (by
      simpa only [ρ, slowPolynomialSliceRadius, slowPolynomialSliceSlope,
        Nat.cast_add, Nat.cast_one] using hlarge)
  have hA' : IsDenseCommonStrideBox N (Real.log (4 * (q : ℝ) / ρ)) A.integerPoints := by
    simpa only [ρ, slowPolynomialSliceRadius, slowPolynomialSliceSlope,
      Nat.cast_add, Nat.cast_one] using hA
  exact ⟨A, hA'.mono hcost, hscore, hT⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformControlledNativeExternalNetsOfRecovery
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {X Y : Type*} [Nonempty X] [PseudoMetricSpace Y]
  (φ : X → Y) (L : ℝ≥0)

noncomputable def positiveImageExtension (f : X → ℂ) (y : Y) : ℂ :=
  positiveClip (mcShaneEnvelope φ L (fun x => (f x).re) y)

omit [Nonempty X] in
theorem positiveImageExtension_unit_interval (f : X → ℂ) (y : Y) :
    (positiveImageExtension φ L f y).im = 0 ∧
      0 ≤ (positiveImageExtension φ L f y).re ∧ (positiveImageExtension φ L f y).re ≤ 1 :=
  positiveClip_unit_interval _

omit [Nonempty X] in
theorem positiveImageExtension_norm_le_one (f : X → ℂ) (y : Y) :
    ‖positiveImageExtension φ L f y‖ ≤ 1 := norm_positiveClip_le_one _

theorem positiveImageExtension_lipschitz (f : X → ℂ) (hf : ∀ x, 0 ≤ (f x).re) :
    LipschitzWith L (positiveImageExtension φ L f) := by
  unfold positiveImageExtension
  have h := positiveClip_lipschitz.comp
    (Complex.isometry_ofReal.lipschitzWith.comp (mcShaneEnvelope_lipschitz φ L _ hf))
  simpa only [Function.comp_def, one_mul] using h

theorem positiveImageExtension_eq (f : X → ℂ)
    (hf : ∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1)
    (hLip : ∀ x z, ‖f x - f z‖ ≤ L * dist (φ x) (φ z)) (x : X) :
    positiveImageExtension φ L f (φ x) = f x := by
  have hreal : ∀ x z, |(f x).re - (f z).re| ≤ L * dist (φ x) (φ z) :=
    fun x z => (Complex.abs_re_le_norm (f x - f z)).trans (hLip x z)
  have heq : ((f x).re : ℂ) = f x := Complex.ext rfl (hf x).1.symm
  unfold positiveImageExtension
  rw [mcShaneEnvelope_eq φ L _ (fun x => (hf x).2.1) hreal, heq,
    positiveClip_eq_self _ (hf x)]

theorem positiveImageExtension_nonexpansive (f g : X → ℂ)
    (hf : ∀ x, 0 ≤ (f x).re) (hg : ∀ x, 0 ≤ (g x).re)
    {δ : ℝ} (hfg : ∀ x, ‖f x - g x‖ ≤ δ) (y : Y) :
    ‖positiveImageExtension φ L f y - positiveImageExtension φ L g y‖ ≤ δ := by
  have henv := mcShaneEnvelope_abs_sub_le φ L (fun x => (f x).re) (fun x => (g x).re)
    hf hg (fun x => (Complex.abs_re_le_norm (f x - g x)).trans (hfg x)) y
  have hclip := positiveClip_lipschitz.dist_le_mul
    (mcShaneEnvelope φ L (fun x => (f x).re) y : ℂ)
    (mcShaneEnvelope φ L (fun x => (g x).re) y : ℂ)
  have hbound : ‖positiveImageExtension φ L f y - positiveImageExtension φ L g y‖ ≤
      |mcShaneEnvelope φ L (fun x => (f x).re) y - mcShaneEnvelope φ L (fun x => (g x).re) y| := by
    simpa only [positiveImageExtension, NNReal.coe_one, one_mul, dist_eq_norm,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hclip
  exact hbound.trans henv

theorem positiveImageExtension_bound_of_reconstruction (f : X → ℂ) (v : Y → ℂ)
    (hv : LipschitzWith L v) (heval : ∀ x, v (φ x) = f x)
    (hf : ∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1) :
    LipschitzWith L (positiveImageExtension φ L f) ∧
      (∀ y, (positiveImageExtension φ L f y).im = 0 ∧
        0 ≤ (positiveImageExtension φ L f y).re ∧ (positiveImageExtension φ L f y).re ≤ 1) ∧
      (∀ y, ‖positiveImageExtension φ L f y‖ ≤ 1) ∧
      ∀ x, positiveImageExtension φ L f (φ x) = f x := by
  refine ⟨positiveImageExtension_lipschitz φ L f (fun x => (hf x).2.1),
    positiveImageExtension_unit_interval φ L f, positiveImageExtension_norm_le_one φ L f, ?_⟩
  apply positiveImageExtension_eq φ L f hf
  intro x z
  simpa only [dist_eq_norm, heval] using hv.dist_le_mul (φ x) (φ z)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {X Y Z : Type*} [Nonempty X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  (φ : X → Y × Z) (L : ℝ≥0)

noncomputable def positiveImageSlice (f : X → ℂ) (z : Z) (y : Y) : ℂ :=
  positiveImageExtension φ L f (y, z)

theorem positiveImageSlice_lipschitz (f : X → ℂ) (hf : ∀ x, 0 ≤ (f x).re) (z : Z) :
    LipschitzWith L (positiveImageSlice φ L f z) := by
  apply LipschitzWith.of_dist_le_mul
  intro y y'
  have h := (positiveImageExtension_lipschitz φ L f hf).dist_le_mul (y, z) (y', z)
  simpa only [positiveImageSlice, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using h

theorem positiveImageSlice_eq (f : X → ℂ)
    (hf : ∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1)
    (hLip : ∀ x z, ‖f x - f z‖ ≤ L * dist (φ x) (φ z)) (x : X) :
    positiveImageSlice φ L f (φ x).2 (φ x).1 = f x :=
  positiveImageExtension_eq φ L f hf hLip x

theorem positiveImageSlice_parameter_bound (f g : X → ℂ)
    (hf : ∀ x, 0 ≤ (f x).re) (hg : ∀ x, 0 ≤ (g x).re)
    {δ : ℝ} (hfg : ∀ x, ‖f x - g x‖ ≤ δ) (z z' : Z) (y : Y) :
    ‖positiveImageSlice φ L f z y - positiveImageSlice φ L g z' y‖ ≤
      δ + L * dist z z' := by
  have hleft := positiveImageExtension_nonexpansive φ L f g hf hg hfg (y, z)
  have hright : ‖positiveImageSlice φ L g z y - positiveImageSlice φ L g z' y‖ ≤
      L * dist z z' := by
    have h := (positiveImageExtension_lipschitz φ L g hg).dist_le_mul (y, z) (y, z')
    simpa only [positiveImageSlice, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      dist_eq_norm] using h
  exact (norm_sub_le_norm_sub_add_norm_sub (positiveImageSlice φ L f z y) (positiveImageSlice φ L g z y)
    (positiveImageSlice φ L g z' y)).trans (add_le_add hleft hright)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_stable_positive_reconstruction {Θ X Y : Type*}
    [Nonempty X] [PseudoMetricSpace Y] (φ : X → Y) (f : Θ → X → ℂ) (L : ℝ≥0)
    (hf : ∀ θ x, (f θ x).im = 0 ∧ 0 ≤ (f θ x).re ∧ (f θ x).re ≤ 1)
    (hrec : ∀ θ, ∃ (v : Y → ℂ) (K : ℝ≥0), K ≤ L ∧ LipschitzWith K v ∧
      ∀ x, v (φ x) = f θ x) :
    ∃ V : Θ → Y → ℂ,
      (∀ θ, LipschitzWith L (V θ)) ∧
      (∀ θ y, (V θ y).im = 0 ∧ 0 ≤ (V θ y).re ∧ (V θ y).re ≤ 1) ∧
      (∀ θ y, ‖V θ y‖ ≤ 1) ∧ (∀ θ x, V θ (φ x) = f θ x) ∧
      ∀ θ θ' δ, (∀ x, ‖f θ x - f θ' x‖ ≤ δ) → ∀ y, ‖V θ y - V θ' y‖ ≤ δ := by
  refine ⟨fun θ => positiveImageExtension φ L (f θ),
    fun θ => positiveImageExtension_lipschitz φ L (f θ) (fun x => (hf θ x).2.1),
    fun θ => positiveImageExtension_unit_interval φ L (f θ),
    fun θ => positiveImageExtension_norm_le_one φ L (f θ), ?_, ?_⟩
  · intro θ
    obtain ⟨v, K, hK, hv, heval⟩ := hrec θ
    exact (positiveImageExtension_bound_of_reconstruction φ L (f θ) v
      (hv.weaken hK) heval (hf θ)).2.2.2
  · intro θ θ' δ hdiff y
    exact positiveImageExtension_nonexpansive φ L (f θ) (f θ')
      (fun x => (hf θ x).2.1) (fun x => (hf θ' x).2.1) hdiff y

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

variable {X Y Z : Type*} [Nonempty X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
  (φ : X → Y × Z) (K : ℝ≥0) (f : X → ℂ)
  (hf : ∀ x, 0 ≤ (f x).re)
  (hrecovery : ∀ x, positiveImageSlice φ K f (φ x).2 (φ x).1 = f x)

include hf hrecovery

theorem positiveImageExtension_reconstructs_of_positiveImageSlice_eq :
    LipschitzWith K (positiveImageExtension φ K f) ∧
      ∀ x, positiveImageExtension φ K f (φ x) = f x := by
  refine ⟨positiveImageExtension_lipschitz φ K f hf, ?_⟩
  intro x
  simpa only [positiveImageSlice, Prod.mk.eta] using hrecovery x

theorem exists_lipschitz_reconstruction_of_positiveImageSlice_eq :
    ∃ (v : Y × Z → ℂ) (K' : ℝ≥0), K' ≤ K ∧ LipschitzWith K' v ∧
      ∀ x, v (φ x) = f x := by
  exact ⟨positiveImageExtension φ K f, K, le_rfl,
    positiveImageExtension_reconstructs_of_positiveImageSlice_eq φ K f hf hrecovery⟩

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_external_test_net {O A R X Y Z IO IA IZ : Type*}
    [Nonempty X] [PseudoMetricSpace A] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    [Fintype IO] [Fintype IA] [Fintype R] [Fintype IZ]
    (φ : X → Y × Z) (F : O → A → R → X → ℂ) (L M : ℝ≥0)
    (hpositive : ∀ o a r x, (F o a r x).im = 0 ∧ 0 ≤ (F o a r x).re ∧ (F o a r x).re ≤ 1)
    (hreconstruct : ∀ o a r, ∃ (v : Y × Z → ℂ) (K : ℝ≥0), K ≤ L ∧ LipschitzWith K v ∧
      ∀ x, v (φ x) = F o a r x)
    (hvariation : ∀ o a a' r x, ‖F o a r x - F o a' r x‖ ≤ M * dist a a')
    (oc : IO → O) (ac : IA → A) (zc : IZ → Z) {δO δA δZ : ℝ}
    (hO : ∀ o, ∃ i, ∀ a r x, ‖F o a r x - F (oc i) a r x‖ ≤ δO)
    (hA : ∀ a, ∃ i, dist a (ac i) ≤ δA) (hZ : ∀ z, ∃ i, dist z (zc i) ≤ δZ) :
    let n := Fintype.card IO * Fintype.card IA * Fintype.card R * Fintype.card IZ
    ∃ centers : Fin n → Y → ℂ,
      (∀ i, LipschitzWith L (centers i)) ∧
      (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
      (∀ i y, ‖centers i y‖ ≤ 1) ∧
      (∀ o a r x, positiveImageSlice φ L (F o a r) (φ x).2 (φ x).1 = F o a r x) ∧
      ∀ o a r z, ∃ i, ∀ y,
        ‖positiveImageSlice φ L (F o a r) z y - centers i y‖ ≤ δO + M * δA + L * δZ := by
  classical
  let I := IO × IA × R × IZ
  let n := Fintype.card IO * Fintype.card IA * Fintype.card R * Fintype.card IZ
  have hcard : Fintype.card I = n := by simp only [I, n, Fintype.card_prod, Nat.mul_assoc]
  let e : I ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let centers : Fin n → Y → ℂ := fun i =>
    positiveImageSlice φ L (F (oc (e.symm i).1) (ac (e.symm i).2.1) (e.symm i).2.2.1)
      (zc (e.symm i).2.2.2)
  refine ⟨centers, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact positiveImageSlice_lipschitz φ L _ (fun x => (hpositive _ _ _ x).2.1) _
  · intro i y
    exact positiveImageExtension_unit_interval φ L _ _
  · intro i y
    exact positiveImageExtension_norm_le_one φ L _ _
  · intro o a r x
    obtain ⟨v, K, hK, hv, heval⟩ := hreconstruct o a r
    exact (positiveImageExtension_bound_of_reconstruction φ L (F o a r) v
      (hv.weaken hK) heval (hpositive o a r)).2.2.2 x
  · intro o a r z
    obtain ⟨io, hio⟩ := hO o
    obtain ⟨ia, hia⟩ := hA a
    obtain ⟨iz, hiz⟩ := hZ z
    refine ⟨e (io, ia, r, iz), ?_⟩
    intro y
    have hsource : ∀ x, ‖F o a r x - F (oc io) (ac ia) r x‖ ≤ δO + M * δA := by
      intro x
      exact (norm_sub_le_norm_sub_add_norm_sub (F o a r x) (F (oc io) a r x)
        (F (oc io) (ac ia) r x)).trans (add_le_add (hio a r x)
          ((hvariation (oc io) a (ac ia) r x).trans (mul_le_mul_of_nonneg_left hia M.coe_nonneg)))
    have h := (positiveImageSlice_parameter_bound φ L (F o a r) (F (oc io) (ac ia) r)
      (fun x => (hpositive _ _ _ x).2.1) (fun x => (hpositive _ _ _ x).2.1) hsource z (zc iz) y).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hiz L.coe_nonneg))
    simpa only [centers, Equiv.symm_apply_apply] using h

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct

namespace NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)

noncomputable def adaptedPolynomialRealValueHom (t : σ → ℝ) :
    (F.realification.adaptedPolynomialFiltration w).Group →* F.realification.Group :=
  (F.realification.polynomialOrbitRealEval w t).comp (F.realification.adaptedBCHToOrbit w)

theorem adaptedPolynomialRealValueHom_coord (t : σ → ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    (F.adaptedPolynomialRealValueHom w t g).coord =
      eval₂ t (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := rfl

theorem adaptedPolynomialRealValueHom_constant (t : σ → ℝ) (κ : F.realification.Group) :
    F.adaptedPolynomialRealValueHom w t (F.realification.adaptedConstantGroupHom w κ) = κ := by
  apply NilpotentLieBCHGroup.ext
  rw [adaptedPolynomialRealValueHom_coord, F.realification.adaptedConstantGroupHom_log,
    eval₂_monomial, Finsupp.prod_zero_index, one_smul]

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ)

theorem lattice_factorization_quotient
    (g E b R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (hprod : E * b * R * D.filtration.realification.adaptedConstantGroupHom w κ = g)
    (t : σ → ℝ) :
    (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w t g) : D.Space) =
      QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w t E *
        D.filtration.adaptedPolynomialRealValueHom w t b *
        D.filtration.adaptedPolynomialRealValueHom w t R) := by
  have h := congrArg (D.filtration.adaptedPolynomialRealValueHom w t) hprod
  simp only [map_mul, NilpotentLieFiltration.adaptedPolynomialRealValueHom_constant] at h
  rw [← h]
  exact QuotientGroup.mk_mul_of_mem _ hκ

namespace Niltest

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem evalReal_of_lattice_factorization (T : D.Niltest w)
    (E b R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (hprod : E * b * R * D.filtration.realification.adaptedConstantGroupHom w κ =
      ⟨⟨T.orbit.log, T.orbit.property⟩⟩) (t : σ → ℝ) :
    T.evalReal t = T.observable (QuotientGroup.mk
      (D.filtration.adaptedPolynomialRealValueHom w t E *
        D.filtration.adaptedPolynomialRealValueHom w t b *
        D.filtration.adaptedPolynomialRealValueHom w t R)) := by
  exact congrArg T.observable (lattice_factorization_quotient D w _ E b R κ hκ hprod t)

theorem eval_of_lattice_factorization (T : D.Niltest w)
    (E b R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (hprod : E * b * R * D.filtration.realification.adaptedConstantGroupHom w κ =
      ⟨⟨T.orbit.log, T.orbit.property⟩⟩) (x : σ → ℤ) :
    T.eval x = T.observable (QuotientGroup.mk
      (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) E *
        D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) b *
        D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) R)) := by
  rw [← T.evalReal_integer]
  exact evalReal_of_lattice_factorization D w T E b R κ hκ hprod _

end Niltest
end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem observable_change_left (T : D.Niltest w) (a a₀ : D.RealGroup) (x : D.Space) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
    ‖T.observable (a • x) - T.observable (a₀ • x)‖ ≤ (T.lipBound : ℝ) * dist a a₀ := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := D.metricSpace
  have hpoint : dist (a • x) (a₀ • x) ≤ dist a a₀ := by
    have hLip : LipschitzWith 1 (fun a : D.RealGroup => a • x) :=
      quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ) D.realLattice
        D.realLattice_closed_discrete.1 x
    simpa only [NNReal.coe_one, one_mul] using hLip.dist_le_mul a a₀
  calc
    _ ≤ (T.lipBound : ℝ) * dist (a • x) (a₀ • x) := by
      simpa only [dist_eq_norm] using T.lipschitz.dist_le_mul (a • x) (a₀ • x)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoint T.lipBound.coe_nonneg

theorem observable_freeze_factors (T : D.Niltest w) (a a₀ b r r₀ : D.RealGroup)
    (hr : (QuotientGroup.mk r : D.Space) = QuotientGroup.mk r₀) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
    ‖T.observable (QuotientGroup.mk (a * b * r)) -
      T.observable (QuotientGroup.mk (a₀ * b * r₀))‖ ≤ (T.lipBound : ℝ) * dist a a₀ := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  have heq : T.observable (QuotientGroup.mk (a * b * r)) =
      T.observable (QuotientGroup.mk (a * b * r₀)) :=
    congrArg (fun x : D.Space => T.observable ((a * b) • x)) hr
  rw [heq, mul_assoc a b r₀, mul_assoc a₀ b r₀]
  exact T.observable_change_left a a₀ (QuotientGroup.mk (b * r₀))

theorem eval_freeze_of_lattice_factorization (T : D.Niltest w)
    (E b R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
    (κ : D.RealGroup) (hκ : κ ∈ D.realLattice)
    (hprod : E * b * R * D.filtration.realification.adaptedConstantGroupHom w κ =
      ⟨⟨T.orbit.log, T.orbit.property⟩⟩) (x : σ → ℤ) (a₀ r₀ : D.RealGroup)
    {p δ : ℝ} (hT : T.ComplexityLE p)
    (hr : (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) R) : D.Space) =
      QuotientGroup.mk r₀)
    (hE : letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      dist (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) E) a₀ ≤ δ) :
    ‖T.eval x - T.observable (QuotientGroup.mk
      (a₀ * D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) b * r₀))‖ ≤
      Real.exp p * δ := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  have hLip : (T.lipBound : ℝ) ≤ Real.exp p := by
    have hb := T.observable_budget hT
    linarith [T.normBound.coe_nonneg]
  rw [eval_of_lattice_factorization D w T E b R κ hκ hprod x]
  exact (T.observable_freeze_factors _ a₀ _ _ r₀ hr).trans
    ((mul_le_mul_of_nonneg_right hLip dist_nonneg).trans
      (mul_le_mul_of_nonneg_left hE (Real.exp_pos p).le))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

theorem frozen_observable_change_left (S : D.Space → ℂ) {ℓ : ℝ≥0}
    (hS : letI := D.metricSpace; LipschitzWith ℓ S) (a a' b r : D.RealGroup) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    ‖S (QuotientGroup.mk (a * b * r)) - S (QuotientGroup.mk (a' * b * r))‖ ≤
      (ℓ : ℝ) * dist a a' := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := D.metricSpace
  let x : D.Space := QuotientGroup.mk (b * r)
  have hLip : LipschitzWith 1 (fun a : D.RealGroup => a • x) :=
    quotientMetricSpace_lipschitz_orbit (D.basis.baseChange ℝ) D.realLattice
      D.realLattice_closed_discrete.1 x
  have hpoint : dist (a • x) (a' • x) ≤ dist a a' := by
    simpa only [NNReal.coe_one, one_mul] using hLip.dist_le_mul a a'
  have h := (hS.dist_le_mul (a • x) (a' • x)).trans
    (mul_le_mul_of_nonneg_left hpoint ℓ.coe_nonneg)
  simpa only [x, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, dist_eq_norm] using h

theorem frozen_observable_variation (S S' : D.Space → ℂ) {ℓ : ℝ≥0}
    (hS' : letI := D.metricSpace; LipschitzWith ℓ S') {δ : ℝ}
    (hSS' : ∀ x, ‖S x - S' x‖ ≤ δ) (a a' b r : D.RealGroup) :
    letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (D.basis.baseChange ℝ)
    ‖S (QuotientGroup.mk (a * b * r)) - S' (QuotientGroup.mk (a' * b * r))‖ ≤
      δ + (ℓ : ℝ) * dist a a' := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  exact (norm_sub_le_norm_sub_add_norm_sub (S (QuotientGroup.mk (a * b * r))) (S' (QuotientGroup.mk (a * b * r)))
    (S' (QuotientGroup.mk (a' * b * r)))).trans
    (add_le_add (hSS' _) (D.frozen_observable_change_left S' hS' a a' b r))

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_frozen_external_test_net {L O R X Y Z IO IA IZ : Type*}
    [LieRing L] [LieAlgebra ℚ L] [Nonempty X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    [Fintype IO] [Fintype IA] [Fintype R] [Fintype IZ]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (φ : X → Y × Z)
    (b : X → D.RealGroup) (S : O → D.Space → ℂ) (A : Set D.RealGroup) (r : R → D.RealGroup)
    (K ℓ : ℝ≥0) (hS : ∀ o, letI := D.metricSpace; LipschitzWith ℓ (S o))
    (hpositive : ∀ o x, (S o x).im = 0 ∧ 0 ≤ (S o x).re ∧ (S o x).re ≤ 1)
    (hreconstruct : ∀ o (a : A) j, ∃ (v : Y × Z → ℂ) (C : ℝ≥0),
      C ≤ K ∧ LipschitzWith C v ∧ ∀ x, v (φ x) = S o (QuotientGroup.mk (a.val * b x * r j)))
    (oc : IO → O) (ac : IA → A) (zc : IZ → Z) {δO δA δZ : ℝ}
    (hO : ∀ o, ∃ i, ∀ x, ‖S o x - S (oc i) x‖ ≤ δO)
    (hA :
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      ∀ a : A, ∃ i, dist a (ac i) ≤ δA)
    (hZ : ∀ z, ∃ i, dist z (zc i) ≤ δZ) :
    let F := fun o (a : A) j x => S o (QuotientGroup.mk (a.val * b x * r j))
    let n := Fintype.card IO * Fintype.card IA * Fintype.card R * Fintype.card IZ
    ∃ centers : Fin n → Y → ℂ,
      (∀ i, LipschitzWith K (centers i)) ∧
      (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
      (∀ i y, ‖centers i y‖ ≤ 1) ∧
      (∀ o a j x, positiveImageSlice φ K (F o a j) (φ x).2 (φ x).1 =
        S o (QuotientGroup.mk (a.val * b x * r j))) ∧
      ∀ o a j z, ∃ i, ∀ y,
        ‖positiveImageSlice φ K (F o a j) z y - centers i y‖ ≤ δO + ℓ * δA + K * δZ := by
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let F := fun o (a : A) j x => S o (QuotientGroup.mk (a.val * b x * r j))
  have hvariation : ∀ o (a a' : A) j x, ‖F o a j x - F o a' j x‖ ≤ ℓ * dist a a' := by
    intro o a a' j x
    exact D.frozen_observable_change_left (S o) (hS o) a.val a'.val (b x) (r j)
  exact exists_external_test_net φ F K ℓ (fun o a j x => hpositive o _)
    hreconstruct hvariation oc ac zc
    (fun o => by obtain ⟨i, hi⟩ := hO o; exact ⟨i, fun a j x => hi _⟩) hA hZ

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_controlled_native_external_net (s t r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M O R IO X Y : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [Fintype IO] [Fintype R] [Nonempty X] [PseudoMetricSpace Y] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
      (B K ℓ : ℝ≥0) {p ε : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      1 ≤ B → (B : ℝ) ≤ Real.exp ((p + 2) ^ r) →
      (K : ℝ) ≤ Real.exp p → (ℓ : ℝ) ≤ Real.exp p →
      0 < ε → 1 / ε ≤ Real.exp p →
      (Fintype.card IO : ℝ) ≤ Real.exp p → (Fintype.card R : ℝ) ≤ Real.exp p →
      ∀ (S : O → D.Space → ℂ) (b : X → D.RealGroup) (r₀ : R → D.RealGroup)
        (φ : X → Y × E.Space) (oc : IO → O),
      (∀ o, letI := D.metricSpace; LipschitzWith ℓ (S o)) →
      (∀ o x, (S o x).im = 0 ∧ 0 ≤ (S o x).re ∧ (S o x).re ≤ 1) →
      (∀ o, ∃ i, ∀ x, ‖S o x - S (oc i) x‖ ≤ ε / 3) →
      (∀ o (a : coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ) B) j,
        ∃ (v : Y × E.Space → ℂ) (K' : ℝ≥0), K' ≤ K ∧
          (letI := E.metricSpace; LipschitzWith K' v) ∧
          ∀ x, v (φ x) = S o (QuotientGroup.mk (a.val * b x * r₀ j))) →
      letI := E.metricSpace
      let A := coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ) B
      let F := fun o (a : A) j x => S o (QuotientGroup.mk (a.val * b x * r₀ j))
      ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ ∃ centers : Fin n → Y → ℂ,
        (∀ i, LipschitzWith K (centers i)) ∧
        (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
        (∀ i y, ‖centers i y‖ ≤ 1) ∧
        (∀ o a j x, positiveImageSlice φ K (F o a j) (φ x).2 (φ x).1 = F o a j x) ∧
        ∀ o a j z, ∃ i, ∀ y, ‖positiveImageSlice φ K (F o a j) z y - centers i y‖ ≤ ε := by
  obtain ⟨cA, _, hgroup⟩ := exists_native_group_parameter_cover s r
  obtain ⟨cZ, _, hquot⟩ := exists_native_quotient_parameter_cover t
  let X : Polynomial ℕ := Polynomial.X
  let T := 2 * X + 7
  let P := 2 * X + (T + Polynomial.C cA) ^ cA + (T + Polynomial.C cZ) ^ cZ
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M O R IO X₀ Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e D E B K ℓ p ε
    hp hD hE hB hBp hK hℓ hε hεinv hIO hR S b r₀ φ oc hS hpositive hO hreconstruct
  let q := 2 * p + 7
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hBq : (B : ℝ) ≤ Real.exp ((q + 2) ^ r) := hBp.trans
    (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) r))
  obtain ⟨nA, _, hnA, ac, hAcov⟩ := hgroup D B hq (hD.mono D hpq) hB hBq
    (externalNetMesh_pos ℓ hε) (externalNetMesh_inverse_bound ℓ hε hp hℓ hεinv)
  obtain ⟨nZ, _, hnZ, zc, hZcov⟩ := hquot E hq (hE.mono E hpq)
    (externalNetMesh_pos K hε) (externalNetMesh_inverse_bound K hε hp hK hεinv)
  let := E.metricSpace
  have hnet := D.exists_frozen_external_test_net φ b S
    (coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ) B)
    r₀ K ℓ hS hpositive hreconstruct oc ac zc hO hAcov hZcov
  dsimp only at hnet
  obtain ⟨centers, hLip, hunit, hcap, heval, hcover⟩ := hnet
  have hfinal : 2 * p + (q + cA) ^ cA + (q + cZ) ^ cZ ≤ (p + C) ^ C := by
    simpa [P, T, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hcount : ((Fintype.card IO * nA * Fintype.card R * nZ : ℕ) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    push_cast
    calc
      _ ≤ Real.exp p * Real.exp ((q + cA) ^ cA) * Real.exp p * Real.exp ((q + cZ) ^ cZ) := by
        gcongr
      _ = Real.exp (2 * p + (q + cA) ^ cA + (q + cZ) ^ cZ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr hfinal
  refine ⟨_, ?_, centers, hLip, hunit, hcap, heval, ?_⟩
  · simpa only [Fintype.card_fin] using hcount
  · intro o a j z
    obtain ⟨i, hi⟩ := hcover o a j z
    exact ⟨i, fun y => (hi y).trans (externalNetMesh_error K ℓ hε.le)⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_controlled_native_external_nets (s t r netExponent : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M O R X Y : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [Fintype R] [Nonempty X] [PseudoMetricSpace Y] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
      (B K ℓ : ℝ≥0) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      1 ≤ B → (B : ℝ) ≤ Real.exp ((p + 2) ^ r) →
      (K : ℝ) ≤ Real.exp p → (ℓ : ℝ) ≤ Real.exp p →
      (Fintype.card R : ℝ) ≤ Real.exp p →
      ∀ (S : O → D.Space → ℂ) (b : X → D.RealGroup) (r₀ : R → D.RealGroup)
        (φ : X → Y × E.Space),
      (∀ o, letI := D.metricSpace; LipschitzWith ℓ (S o)) →
      (∀ o x, (S o x).im = 0 ∧ 0 ≤ (S o x).re ∧ (S o x).re ≤ 1) →
      (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
        (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + netExponent) ^ netExponent) ∧
        ∃ oc : Fin n → O, ∀ o, ∃ i, ∀ x, ‖S o x - S (oc i) x‖ ≤ η) →
      (∀ o (a : coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ) B) j,
        ∃ (v : Y × E.Space → ℂ) (K' : ℝ≥0), K' ≤ K ∧
          (letI := E.metricSpace; LipschitzWith K' v) ∧
          ∀ x, v (φ x) = S o (QuotientGroup.mk (a.val * b x * r₀ j))) →
      letI := E.metricSpace
      let A := coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ) B
      let F := fun o (a : A) j x => S o (QuotientGroup.mk (a.val * b x * r₀ j))
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((p + Real.log (1 / ε) + C) ^ C) ∧ ∃ centers : Fin n → Y → ℂ,
        (∀ i, LipschitzWith K (centers i)) ∧
        (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
        (∀ i y, ‖centers i y‖ ≤ 1) ∧
        (∀ o a j x, positiveImageSlice φ K (F o a j) (φ x).2 (φ x).1 = F o a j x) ∧
        ∀ o a j z, ∃ i, ∀ y, ‖positiveImageSlice φ K (F o a j) z y - centers i y‖ ≤ ε := by
  obtain ⟨localExponent, _, hnet⟩ := exists_controlled_native_external_net s t r
  obtain ⟨C, hC, hscalar⟩ := exists_uniformExternalNetScalarBudget netExponent localExponent
  refine ⟨C, hC, ?_⟩
  intro L M O R X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e D E B K ℓ p
    hp hD hE hB hBp hK hℓ hR S b r₀ φ hS hpositive hO hreconstruct
  let := E.metricSpace
  dsimp only
  intro ε hε hε1
  obtain ⟨q, hq, hpq, hlogq, hmemberq, hqC⟩ := hscalar p ε hp hε hε1
  obtain ⟨nO, hnO, oc, hcoverO⟩ := hO (ε / 3) (by positivity) (by linarith)
  have hexp := Real.exp_le_exp.mpr hpq
  have hBq : (B : ℝ) ≤ Real.exp ((q + 2) ^ r) :=
    hBp.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) r))
  have hεinv : 1 / ε ≤ Real.exp q := by
    calc
      1 / ε = Real.exp (Real.log (1 / ε)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlogq
  have hnOq : (Fintype.card (Fin nO) : ℝ) ≤ Real.exp q := by
    simpa only [Fintype.card_fin] using hnO.trans (Real.exp_le_exp.mpr hmemberq)
  obtain ⟨n, hn, centers, hLip, hunit, hcap, heval, hcover⟩ :=
    hnet D E B K ℓ hq (hD.mono D hpq) (hE.mono E hpq)
      hB hBq (hK.trans hexp) (hℓ.trans hexp) hε hεinv hnOq (hR.trans hexp)
      S b r₀ φ oc hS hpositive hcoverO hreconstruct
  exact ⟨n, hn.trans (Real.exp_le_exp.mpr hqC), centers, hLip, hunit, hcap, heval, hcover⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_controlled_native_external_nets_of_recovery (s t r netExponent : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M O R X Y : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [Fintype R] [Nonempty X] [PseudoMetricSpace Y] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
      (B K ℓ : ℝ≥0) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      1 ≤ B → (B : ℝ) ≤ Real.exp ((p + 2) ^ r) →
      (K : ℝ) ≤ Real.exp p → (ℓ : ℝ) ≤ Real.exp p →
      (Fintype.card R : ℝ) ≤ Real.exp p →
      ∀ (S : O → D.Space → ℂ) (b : X → D.RealGroup) (r₀ : R → D.RealGroup)
        (φ : X → Y × E.Space),
      (∀ o, letI := D.metricSpace; LipschitzWith ℓ (S o)) →
      (∀ o x, (S o x).im = 0 ∧ 0 ≤ (S o x).re ∧ (S o x).re ≤ 1) →
      (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
        (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + netExponent) ^ netExponent) ∧
        ∃ oc : Fin n → O, ∀ o, ∃ i, ∀ x, ‖S o x - S (oc i) x‖ ≤ η) →
      letI := E.metricSpace
      let A := coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ) B
      let F := fun o (a : A) j x => S o (QuotientGroup.mk (a.val * b x * r₀ j))
      (∀ o a j x, positiveImageSlice φ K (F o a j) (φ x).2 (φ x).1 = F o a j x) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n : ℝ) ≤ Real.exp ((p + Real.log (1 / ε) + C) ^ C) ∧ ∃ centers : Fin n → Y → ℂ,
        (∀ i, LipschitzWith K (centers i)) ∧
        (∀ i y, (centers i y).im = 0 ∧ 0 ≤ (centers i y).re ∧ (centers i y).re ≤ 1) ∧
        (∀ i y, ‖centers i y‖ ≤ 1) ∧
        (∀ o a j x, positiveImageSlice φ K (F o a j) (φ x).2 (φ x).1 = F o a j x) ∧
        ∀ o a j z, ∃ i, ∀ y, ‖positiveImageSlice φ K (F o a j) z y - centers i y‖ ≤ ε := by
  obtain ⟨C, hC, hnet⟩ := exists_uniform_controlled_native_external_nets s t r netExponent
  refine ⟨C, hC, ?_⟩
  intro L M O R X Y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e D E B K ℓ p
    hp hD hE hB hBp hK hℓ hR S b r₀ φ hS hpositive hO
  let := E.metricSpace
  dsimp only
  intro hrecovery
  apply hnet D E B K ℓ hp hD hE hB hBp hK hℓ hR S b r₀ φ hS hpositive hO
  intro o a j
  exact exists_lipschitz_reconstruction_of_positiveImageSlice_eq φ K
    (fun x => S o (QuotientGroup.mk (a.val * b x * r₀ j)))
    (fun x => (hpositive o _).2.1) (hrecovery o a j)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RefilteredPolynomialProjection
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem mem_native_refiltration_layer (j : ℕ)
    (x : ℝ ⊗[ℚ] F.gradedRefiltrationSubalgebra W) :
    x ∈ (F.gradedRefiltration W).realification.layer j ↔
      realificationLieHom (F.gradedRefiltrationSubalgebra W).incl x ∈
        F.realGradedRefiltrationLayer W j := by
  change x ∈ ((F.gradedRefiltrationLayer W j).comap
    (F.gradedRefiltrationSubalgebra W).incl.toLinearMap).baseChange ℝ ↔ _
  rw [realification_comap]
  rfl

theorem exists_native_refiltered_orbit (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer W (Finsupp.weight w α))
    (hzero : coefficients p 0 = 0) :
    ∃ q : (F.gradedRefiltration W).realification.PolynomialOrbit w,
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        q.log = p ∧ coefficients q.log 0 = 0 := by
  obtain ⟨q₀, _, hq₀, hz₀⟩ := F.exists_refiltered_polynomial_of_coefficients w W hw p hp hzero
  let H := F.gradedRefiltrationSubalgebra W
  let inc := (realLieHomToRat (realificationLieHom H.incl)).toLinearMap
  let lift : F.realGradedRefiltrationSubalgebra W →ₗ[ℚ] (ℝ ⊗[ℚ] H) :=
    (realificationSubmoduleEquiv H.toSubmodule).symm.toLinearMap.restrictScalars ℚ
  have hcomp : inc.comp lift = (F.realGradedRefiltrationSubalgebra W).incl.toLinearMap := by
    ext x
    exact congrArg Subtype.val ((realificationSubmoduleEquiv H.toSubmodule).apply_symm_apply x)
  let q := VectorPolynomial.map lift q₀
  have hmap : VectorPolynomial.map inc q = p := by
    apply coefficients.injective
    ext α
    dsimp only [q]
    rw [coefficients_map, coefficients_map]
    change (inc.comp lift) (coefficients q₀ α) = coefficients p α
    rw [hcomp]
    simpa only [coefficients_map] using congrArg (fun r => coefficients r α) hq₀
  have hadapted : (F.gradedRefiltration W).realification.Adapted w q := by
    apply ((F.gradedRefiltration W).realification.adapted_iff_coefficients w q).mpr
    intro α
    rw [F.mem_native_refiltration_layer]
    have h := congrArg (fun r => coefficients r α) hmap
    rw [coefficients_map] at h
    change inc (coefficients q α) ∈ F.realGradedRefiltrationLayer W (Finsupp.weight w α)
    rw [h]
    exact hp α
  refine ⟨polynomialOrbitOfLog q hadapted, hmap, ?_⟩
  change coefficients (VectorPolynomial.map lift q₀) 0 = 0
  rw [coefficients_map, hz₀, map_zero]

theorem native_refiltered_orbit_real_value (w : σ → ℕ)
    (q : (F.gradedRefiltration W).realification.PolynomialOrbit w)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hmap : VectorPolynomial.map
      (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
      q.log = p) (t : σ → ℝ) :
    NilpotentLieBCHGroup.realificationMap
      (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
      (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
      ((F.gradedRefiltration W).realification.polynomialOrbitRealEval w t q) =
        (⟨eval₂ t p⟩ : F.realification.Group) := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (F.gradedRefiltrationSubalgebra W).incl (eval₂ t q.log) = eval₂ t p
  rw [← hmap]
  exact (eval₂_map (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl).toLinearMap t q.log).symm

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

include hφ in
theorem realificationLieHom_mem_layer (j : ℕ) (x : ℝ ⊗[ℚ] L)
    (hx : x ∈ F.realification.layer j) :
    realificationLieHom φ x ∈ G.realification.layer j :=
  baseChange_mem_of_mapsTo (F.layer j) (G.layer j) φ.toLinearMap (hφ j) hx

noncomputable def realPolynomialGroupMap :
    (F.realification.adaptedPolynomialFiltration w).Group →*
      (G.realification.adaptedPolynomialFiltration w).Group :=
  mapOfSteps (hL := (F.realification.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (hM := (G.realification.adaptedPolynomialFiltration w).lowerCentralSeries_eq_bot)
    (F.realification.filteredPolynomialMap G.realification
      (realLieHomToRat (realificationLieHom φ)) (F.realificationLieHom_mem_layer G φ hφ) w)

theorem realPolynomialGroupMap_log
    (g : (F.realification.adaptedPolynomialFiltration w).Group) :
    ((F.realPolynomialGroupMap G φ hφ w g).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) =
      VectorPolynomial.map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ)
        (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := rfl

theorem realPolynomialGroupMap_value
    (g : (F.realification.adaptedPolynomialFiltration w).Group) (x : σ → ℝ) :
    G.adaptedPolynomialRealValueHom w x (F.realPolynomialGroupMap G φ hφ w g) =
      realificationMap (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
        (F.adaptedPolynomialRealValueHom w x g) := by
  apply NilpotentLieBCHGroup.ext
  exact eval₂_map (realificationLieHom φ).toLinearMap x
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))

theorem realPolynomialGroupMap_constant (c : F.realification.Group) :
    F.realPolynomialGroupMap G φ hφ w (F.realification.adaptedConstantGroupHom w c) =
      G.realification.adaptedConstantGroupHom w
        (realificationMap (hnil := F.lowerCentralSeries_eq_bot)
          (hM := G.lowerCentralSeries_eq_bot) φ c) := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change VectorPolynomial.map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ)
    (monomial 0 c.coord) = monomial 0 (realificationLieHom φ c.coord)
  exact map_monomial _ _ _

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

variable {L σ : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (W : LieSubalgebra ℚ F.AssociatedGraded)

theorem refiltration_coefficients_mem_first_of_constant
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer W (Finsupp.weight w α))
    (hconstant : coefficients p 0 ∈ F.realGradedRefiltrationLayer W 1) :
    ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer W 1 := by
  intro α
  by_cases hα : α = 0
  · simpa only [hα] using hconstant
  · exact F.realGradedRefiltrationLayer_antitone W
      (positive_weight_of_ne_zero w hw hα) (hp α)

theorem exists_native_refiltered_orbit_of_constant
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer W (Finsupp.weight w α))
    (hconstant : coefficients p 0 ∈ F.realGradedRefiltrationLayer W 1) :
    ∃ q : (F.gradedRefiltration W).realification.PolynomialOrbit w,
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        q.log = p := by
  have hfirst := F.refiltration_coefficients_mem_first_of_constant W w hw p hp hconstant
  have hcoeff : ∀ α, coefficients p α ∈ (F.realGradedRefiltrationSubalgebra W).toSubmodule := by
    intro α
    exact (F.mem_realGradedRefiltrationSubalgebra W _).mpr (hfirst α)
  let q₀ := restrictCoefficients (F.realGradedRefiltrationSubalgebra W).toSubmodule p hcoeff
  have hq₀ : VectorPolynomial.map
      (F.realGradedRefiltrationSubalgebra W).incl.toLinearMap q₀ = p :=
    map_restrictCoefficients (F.realGradedRefiltrationSubalgebra W).toSubmodule p hcoeff
  let H := F.gradedRefiltrationSubalgebra W
  let inc := (realLieHomToRat (realificationLieHom H.incl)).toLinearMap
  let lift : F.realGradedRefiltrationSubalgebra W →ₗ[ℚ] (ℝ ⊗[ℚ] H) :=
    (realificationSubmoduleEquiv H.toSubmodule).symm.toLinearMap.restrictScalars ℚ
  have hcomp : inc.comp lift = (F.realGradedRefiltrationSubalgebra W).incl.toLinearMap := by
    ext x
    exact congrArg Subtype.val ((realificationSubmoduleEquiv H.toSubmodule).apply_symm_apply x)
  let q := VectorPolynomial.map lift q₀
  have hmap : VectorPolynomial.map inc q = p := by
    apply coefficients.injective
    ext α
    dsimp only [q]
    rw [coefficients_map, coefficients_map]
    change (inc.comp lift) (coefficients q₀ α) = coefficients p α
    rw [hcomp]
    simpa only [coefficients_map] using congrArg (fun r => coefficients r α) hq₀
  have hadapted : (F.gradedRefiltration W).realification.Adapted w q := by
    apply ((F.gradedRefiltration W).realification.adapted_iff_coefficients w q).mpr
    intro α
    rw [F.mem_native_refiltration_layer]
    have h := congrArg (fun r => coefficients r α) hmap
    rw [coefficients_map] at h
    change inc (coefficients q α) ∈ F.realGradedRefiltrationLayer W (Finsupp.weight w α)
    rw [h]
    exact hp α
  exact ⟨polynomialOrbitOfLog q hadapted, hmap⟩

theorem exists_native_refiltered_orbit_real_values_of_constant
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer W (Finsupp.weight w α))
    (hconstant : coefficients p 0 ∈ F.realGradedRefiltrationLayer W 1) :
    ∃ q : (F.gradedRefiltration W).realification.PolynomialOrbit w,
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        q.log = p ∧
      ∀ t : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
        ((F.gradedRefiltration W).realification.polynomialOrbitRealEval w t q) =
          (⟨eval₂ t p⟩ : F.realification.Group) := by
  obtain ⟨q, hq⟩ := F.exists_native_refiltered_orbit_of_constant W w hw p hp hconstant
  exact ⟨q, hq, fun t => F.native_refiltered_orbit_real_value W w q p hq t⟩

theorem exists_native_pointwise_refiltered_orbit_of_constant
    {ι : Type*} (b : Module.Basis ι ℚ L) (ω : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : F.realification.adaptedLieSubalgebra w)
    (hconstant : coefficients (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 ∈
      F.realGradedRefiltrationLayer W 1)
    (hW : ∀ t : σ → ℝ, eval₂ t (F.realGradedSymbolPolynomial b ω hlayers w
      (F.realPolynomialSymbolMap b ω hlayers w p)) ∈ realificationLieSubalgebra W) :
    ∃ q : (F.gradedRefiltration W).realification.PolynomialOrbit w,
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        q.log = p ∧
      ∀ t : σ → ℝ, NilpotentLieBCHGroup.realificationMap
        (hnil := (F.gradedRefiltration W).lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
        ((F.gradedRefiltration W).realification.polynomialOrbitRealEval w t q) =
          (⟨eval₂ t (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))⟩ : F.realification.Group) :=
  F.exists_native_refiltered_orbit_real_values_of_constant W w hw p
    ((F.real_symbol_values_iff_refiltration_coefficients b ω hlayers w W p).mp hW) hconstant

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped TensorProduct

variable {ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  (b : Basis ι ℚ L) (e : Basis κ ℚ M) (φ : L →ₗ⁅ℚ⁆ M) (ν : κ → ι)
  (hν : ∀ x k, e.repr (φ x) k = b.repr x (ν k))

include hν in
theorem realificationLieHom_repr_of_coordinate (x : ℝ ⊗[ℚ] L) (k : κ) :
    (e.baseChange ℝ).repr (realificationLieHom φ x) k = (b.baseChange ℝ).repr x (ν k) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => simp only [realificationLieHom_tmul, Basis.baseChange_repr_tmul, hν]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

namespace NilpotentLieFiltration

variable {σ : Type*} {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j) (w : σ → ℕ)

include hν in
theorem realPolynomialGroupMap_slow (T : σ → ℝ) (R : ℝ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialSlowBound b w T R g) :
    G.PolynomialSlowBound e w T R (F.realPolynomialGroupMap G φ hφ w g) := by
  intro α k
  change |(e.baseChange ℝ).repr (coefficients
    ((F.realPolynomialGroupMap G φ hφ w g).coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) α) k| ≤ _
  rw [realPolynomialGroupMap_log, coefficients_map]
  change |(e.baseChange ℝ).repr (realificationLieHom φ
    (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α)) k| ≤ _
  rw [realificationLieHom_repr_of_coordinate b e φ ν hν]
  exact hg α (ν k)

include hν in
theorem realPolynomialGroupMap_rational (q : ℕ)
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.PolynomialRationalGrid b w q g) :
    G.PolynomialRationalGrid e w q (F.realPolynomialGroupMap G φ hφ w g) := by
  obtain ⟨z, hz⟩ := hg
  refine ⟨fun x => z (x.1, ν x.2), ?_⟩
  funext x
  change (z (x.1, ν x.2) : ℝ) = (q : ℝ) * (e.baseChange ℝ).repr
    (coefficients ((F.realPolynomialGroupMap G φ hφ w g).coord :
      VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) x.1) x.2
  rw [realPolynomialGroupMap_log, coefficients_map]
  change (z (x.1, ν x.2) : ℝ) = (q : ℝ) * (e.baseChange ℝ).repr
    (realificationLieHom φ (coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) x.1)) x.2
  rw [realificationLieHom_repr_of_coordinate b e φ ν hν]
  exact congrFun hz (x.1, ν x.2)

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
    (w : σ → ℕ)

noncomputable def filteredRealPolynomialSection (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (g : (G.realification.adaptedPolynomialFiltration w).Group) :
    (F.realification.adaptedPolynomialFiltration w).Group :=
  ⟨⟨map ((S.baseChange ℝ).restrictScalars ℚ)
      (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)), by
    intro α
    rw [coefficients_map]
    exact baseChange_mem_of_mapsTo (G.layer (Finsupp.weight w α))
      (F.layer (Finsupp.weight w α)) S (hS _) (g.coord.property α)⟩⟩

theorem filteredRealPolynomialSection_value (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (g : (G.realification.adaptedPolynomialFiltration w).Group) (z : σ → ℝ) :
    F.adaptedPolynomialRealValueHom w z (F.filteredRealPolynomialSection G w S hS g) =
      ⟨S.baseChange ℝ (G.adaptedPolynomialRealValueHom w z g).coord⟩ := by
  apply NilpotentLieBCHGroup.ext
  exact eval₂_map (S.baseChange ℝ) z (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M))

variable (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem realPolynomialGroupMap_filteredSection (S : M →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (hsection : Function.RightInverse S φ)
    (g : (G.realification.adaptedPolynomialFiltration w).Group) :
    F.realPolynomialGroupMap G φ hφ w (F.filteredRealPolynomialSection G w S hS g) = g := by
  have hcomp : φ.toLinearMap.comp S = LinearMap.id := LinearMap.ext hsection
  have hcompR := congrArg
    (fun f : M →ₗ[ℚ] M => f.baseChange ℝ) hcomp
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hcompR
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  ext α
  change coefficients (map ((φ.toLinearMap.baseChange ℝ).restrictScalars ℚ)
    (map ((S.baseChange ℝ).restrictScalars ℚ)
      (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)))) α = _
  rw [coefficients_map, coefficients_map]
  exact DFunLike.congr_fun hcompR _

theorem coefficient_mem_kernel_of_realPolynomialGroupMap_eq_one
    (g : (F.realification.adaptedPolynomialFiltration w).Group)
    (hg : F.realPolynomialGroupMap G φ hφ w g = 1) (α : σ →₀ ℕ) :
    coefficients (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
      (LinearMap.ker φ.toLinearMap).baseChange ℝ := by
  rw [real_baseChange_ker]
  change φ.toLinearMap.baseChange ℝ (coefficients
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) = 0
  have hc := congrArg (fun q : (G.realification.adaptedPolynomialFiltration w).Group =>
    coefficients (q.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] M)) α) hg
  change coefficients (map ((φ.toLinearMap.baseChange ℝ).restrictScalars ℚ)
    (g.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))) α = coefficients 0 α at hc
  simpa only [coefficients_map, LinearMap.restrictScalars_apply, map_zero,
    Finsupp.zero_apply] using hc

theorem marked_kernel_polynomial_factors
    (S : M →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ G.layer j, S y ∈ F.layer j)
    (hsection : Function.RightInverse S φ)
    (E R : (F.realification.adaptedPolynomialFiltration w).Group)
    (EF RF : (G.realification.adaptedPolynomialFiltration w).Group)
    (hE : F.realPolynomialGroupMap G φ hφ w E = EF)
    (hR : F.realPolynomialGroupMap G φ hφ w R = RF) :
    let ρ := F.filteredRealPolynomialSection G w S hS
    let KE := E * (ρ EF)⁻¹
    let KR := (ρ RF)⁻¹ * R
    E = KE * ρ EF ∧ R = ρ RF * KR ∧
      F.realPolynomialGroupMap G φ hφ w KE = 1 ∧
      F.realPolynomialGroupMap G φ hφ w KR = 1 ∧
      (∀ α, coefficients (KE.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
        (LinearMap.ker φ.toLinearMap).baseChange ℝ) ∧
      ∀ α, coefficients (KR.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
        (LinearMap.ker φ.toLinearMap).baseChange ℝ := by
  intro ρ KE KR
  have hKE : F.realPolynomialGroupMap G φ hφ w KE = 1 := by
    dsimp only [KE, ρ]
    rw [map_mul, map_inv, hE,
      F.realPolynomialGroupMap_filteredSection G w φ hφ S hS hsection EF, mul_inv_cancel]
  have hKR : F.realPolynomialGroupMap G φ hφ w KR = 1 := by
    dsimp only [KR, ρ]
    rw [map_mul, map_inv, hR,
      F.realPolynomialGroupMap_filteredSection G w φ hφ S hS hsection RF, inv_mul_cancel]
  refine ⟨by dsimp only [KE]; group, by dsimp only [KR]; group, hKE, hKR, ?_, ?_⟩
  · exact F.coefficient_mem_kernel_of_realPolynomialGroupMap_eq_one G w φ hφ KE hKE
  · exact F.coefficient_mem_kernel_of_realPolynomialGroupMap_eq_one G w φ hφ KR hKR

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t e : ℕ} (F : NilpotentLieFiltration L s)
  (W : LieSubalgebra ℚ F.AssociatedGraded)
  (E : RationalFilteredNilmanifold (F.gradedRefiltrationSubalgebra W) s e)
  (hEF : E.filtration = F.gradedRefiltration W) (w : σ → ℕ)

include hEF in
theorem exists_model_refiltered_polynomial (hw : ∀ i, 0 < w i)
    (b : (F.realification.adaptedPolynomialFiltration w).Group)
    (hb : ∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
      F.realGradedRefiltrationLayer W (Finsupp.weight w α))
    (hb0 : coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0) :
    ∃ g : E.filtration.realification.PolynomialOrbit w,
      ∀ x : σ → ℤ,
        realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
          (E.filtration.realification.polynomialOrbitEval w x g) =
            F.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) b := by
  rw [hEF]
  obtain ⟨g, hg, _⟩ := F.exists_native_refiltered_orbit W w hw
    (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) hb hb0
  refine ⟨g, ?_⟩
  intro x
  rw [← polynomialOrbitRealEval_integer]
  exact F.native_refiltered_orbit_real_value W w g _ hg _

theorem refiltered_polynomial_projection (G : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (b : (F.realification.adaptedPolynomialFiltration w).Group)
    (g : E.filtration.realification.PolynomialOrbit w)
    (hg : ∀ x : σ → ℤ,
      realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) (F.gradedRefiltrationSubalgebra W).incl
        (E.filtration.realification.polynomialOrbitEval w x g) =
          F.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) b)
    (x : σ → ℤ) :
    G.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (F.realPolynomialGroupMap G φ hφ w b) =
      realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := G.lowerCentralSeries_eq_bot) (φ.comp (F.gradedRefiltrationSubalgebra W).incl)
        (E.filtration.realification.polynomialOrbitEval w x g) := by
  rw [realPolynomialGroupMap_value, ← hg x]
  apply NilpotentLieBCHGroup.ext
  change φ.toLinearMap.baseChange ℝ
    ((F.gradedRefiltrationSubalgebra W).incl.toLinearMap.baseChange ℝ _) =
      (φ.toLinearMap.comp (F.gradedRefiltrationSubalgebra W).incl.toLinearMap).baseChange ℝ _
  rw [LinearMap.baseChange_comp]
  rfl

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealifiedTopQuotient
noncomputable section
namespace OAI

section

namespace Erdos3

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M]

noncomputable def lieQuotientProjection (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ x ∈ I, φ x ∈ J) :
    (L ⧸ I) →ₗ⁅ℚ⁆ (M ⧸ J) :=
  lieQuotientDescend I ((lieQuotientMap J).comp φ)
    (fun x hx => (lieQuotientMap_eq_zero J (φ x)).mpr (hφ x hx))

@[simp] theorem lieQuotientProjection_mk (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ x ∈ I, φ x ∈ J) (x : L) :
    lieQuotientProjection I J φ hφ (lieQuotientMap I x) = lieQuotientMap J (φ x) := rfl

noncomputable def lieQuotientFiberProduct (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ x ∈ I, φ x ∈ J) :
    LieSubalgebra ℚ ((L ⧸ I) × M) where
  carrier := {z | lieQuotientProjection I J φ hφ z.1 = lieQuotientMap J z.2}
  zero_mem' := by simp
  add_mem' hx hy := by
    change _ = _
    simpa only [Prod.fst_add, Prod.snd_add, map_add] using congrArg₂ (· + ·) hx hy
  smul_mem' c x hx := by
    change lieQuotientProjection I J φ hφ (c • x.1) = lieQuotientMap J (c • x.2)
    simpa only [map_smul] using congrArg (c • ·) hx
  lie_mem' := by
    intro x y hx hy
    change lieQuotientProjection I J φ hφ ⁅x.1, y.1⁆ = lieQuotientMap J ⁅x.2, y.2⁆
    simpa only [LieHom.map_lie] using congrArg₂ (⁅·, ·⁆) hx hy

noncomputable def lieQuotientFiberMap (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ x ∈ I, φ x ∈ J) :
    L →ₗ⁅ℚ⁆ lieQuotientFiberProduct I J φ hφ where
  toFun x := ⟨(lieQuotientMap I x, φ x), rfl⟩
  map_add' x y := by apply Subtype.ext; exact Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' c x := by apply Subtype.ext; exact Prod.ext (map_smul _ _ _) (map_smul _ _ _)
  map_lie' {x y} := by
    apply Subtype.ext
    exact Prod.ext (LieHom.map_lie _ _ _) (LieHom.map_lie _ _ _)

theorem lieQuotientFiberMap_bijective (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ x ∈ I, φ x ∈ J)
    (hinj : ∀ x ∈ I, φ x = 0 → x = 0)
    (honto : ∀ y ∈ J, ∃ x ∈ I, φ x = y) :
    Function.Bijective (lieQuotientFiberMap I J φ hφ) := by
  constructor
  · intro x y hxy
    have hq : lieQuotientMap I (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun z : lieQuotientFiberProduct I J φ hφ => z.val.1) hxy
    have hp : φ (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg (fun z : lieQuotientFiberProduct I J φ hφ => z.val.2) hxy
    exact sub_eq_zero.mp (hinj (x - y) ((lieQuotientMap_eq_zero I _).mp hq) hp)
  · intro z
    obtain ⟨x, hx⟩ := lieQuotientMap_surjective I z.val.1
    have hc : lieQuotientMap J (z.val.2 - φ x) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact z.property.symm.trans (congrArg (lieQuotientProjection I J φ hφ) hx.symm)
    obtain ⟨a, ha, hpa⟩ := honto (z.val.2 - φ x) ((lieQuotientMap_eq_zero J _).mp hc)
    refine ⟨x + a, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change lieQuotientMap I (x + a) = z.val.1
      rw [map_add, (lieQuotientMap_eq_zero I a).mpr ha, add_zero, hx]
    · change φ (x + a) = z.val.2
      rw [map_add, hpa]
      abel

noncomputable def lieQuotientFiberEquiv (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ x ∈ I, φ x ∈ J)
    (hinj : ∀ x ∈ I, φ x = 0 → x = 0)
    (honto : ∀ y ∈ J, ∃ x ∈ I, φ x = y) :
    L ≃ₗ⁅ℚ⁆ lieQuotientFiberProduct I J φ hφ :=
  LieEquiv.ofBijective (lieQuotientFiberMap I J φ hφ)
    (lieQuotientFiberMap_bijective I J φ hφ hinj honto)

@[simp] theorem lieQuotientFiberEquiv_apply (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ x ∈ I, φ x ∈ J)
    (hinj : ∀ x ∈ I, φ x = 0 → x = 0)
    (honto : ∀ y ∈ J, ∃ x ∈ I, φ x = y) (x : L) :
    (lieQuotientFiberEquiv I J φ hφ hinj honto x).val =
      (lieQuotientMap I x, φ x) := rfl

namespace NilpotentLieFiltration

variable {s : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

include hφ in

theorem mem_layer_iff_quotient_and_projection
    (hinj : ∀ x ∈ F.layer s, φ x = 0 → x = 0) (j : ℕ) (x : L) :
    x ∈ F.layer j ↔
      lieQuotientMap (F.layerIdeal s) x ∈
        (F.layer j).map (lieQuotientMap (F.layerIdeal s)).toLinearMap ∧ φ x ∈ G.layer j := by
  constructor
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, hφ j x hx⟩
  · rintro ⟨⟨a, ha, hqa⟩, hp⟩
    have htop : x - a ∈ F.layer s := by
      apply (lieQuotientMap_eq_zero (F.layerIdeal s) _).mp
      rw [map_sub, sub_eq_zero]
      exact hqa.symm
    by_cases hjs : j ≤ s
    · have hd := F.antitone hjs htop
      have := (F.layer j).add_mem hd ha
      simpa only [sub_add_cancel] using this
    · have hj : s + 1 ≤ j := by omega
      have hz : φ x = 0 := by
        have h := G.antitone hj hp
        rw [G.terminal] at h
        exact h
      have ha0 : a = 0 := by
        have h := F.antitone hj ha
        rw [F.terminal] at h
        exact h
      rw [ha0, sub_zero] at htop
      rw [hinj x htop hz]
      exact (F.layer j).zero_mem

noncomputable def quotientFiberEquiv
    (hinj : ∀ x ∈ F.layer s, φ x = 0 → x = 0)
    (honto : ∀ y ∈ G.layer s, ∃ x ∈ F.layer s, φ x = y) :
    L ≃ₗ⁅ℚ⁆ lieQuotientFiberProduct (F.layerIdeal s) (G.layerIdeal s) φ (hφ s) :=
  lieQuotientFiberEquiv (F.layerIdeal s) (G.layerIdeal s) φ (hφ s) hinj honto

theorem quotientFiberEquiv_layer_surjective
    (hinj : ∀ x ∈ F.layer s, φ x = 0 → x = 0)
    (honto : ∀ y ∈ G.layer s, ∃ x ∈ F.layer s, φ x = y)
    (j : ℕ) (z : lieQuotientFiberProduct (F.layerIdeal s) (G.layerIdeal s) φ (hφ s))
    (hq : z.val.1 ∈ (F.layer j).map (lieQuotientMap (F.layerIdeal s)).toLinearMap)
    (hp : z.val.2 ∈ G.layer j) :
    ∃ x ∈ F.layer j, F.quotientFiberEquiv G φ hφ hinj honto x = z := by
  obtain ⟨x, hx⟩ := (F.quotientFiberEquiv G φ hφ hinj honto).surjective z
  refine ⟨x, (F.mem_layer_iff_quotient_and_projection G φ hφ hinj j x).mpr ?_, hx⟩
  have he : (lieQuotientMap (F.layerIdeal s) x, φ x) = z.val :=
    congrArg Subtype.val hx
  have hqe : lieQuotientMap (F.layerIdeal s) x = z.val.1 := congrArg Prod.fst he
  have hpe : φ x = z.val.2 := congrArg Prod.snd he
  rw [← hqe] at hq
  rw [← hpe] at hp
  exact ⟨hq, hp⟩

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem exists_quotient_marked_layer_lift
    (honto : ∀ y ∈ G.layer s, ∃ x ∈ F.layer s, φ x = y)
    (j : ℕ) (a : L ⧸ F.layerIdeal s) (b : M)
    (ha : a ∈ (F.layer j).map (lieQuotientMap (F.layerIdeal s)).toLinearMap)
    (hb : b ∈ G.layer j)
    (hcompat : lieQuotientProjection (F.layerIdeal s) (G.layerIdeal s) φ (hφ s) a =
      lieQuotientMap (G.layerIdeal s) b) :
    ∃ x ∈ F.layer j, lieQuotientMap (F.layerIdeal s) x = a ∧ φ x = b := by
  by_cases hjs : j ≤ s
  · obtain ⟨z, hz, hza⟩ := ha
    have hδ : b - φ z ∈ G.layer s := by
      apply (lieQuotientMap_eq_zero (G.layerIdeal s) _).mp
      rw [map_sub, sub_eq_zero]
      exact hcompat.symm.trans
        (congrArg (lieQuotientProjection (F.layerIdeal s) (G.layerIdeal s) φ (hφ s)) hza.symm)
    obtain ⟨t, ht, hφt⟩ := honto (b - φ z) hδ
    refine ⟨z + t, (F.layer j).add_mem hz (F.antitone hjs ht), ?_, ?_⟩
    · rw [map_add, (lieQuotientMap_eq_zero (F.layerIdeal s) t).mpr ht, add_zero]
      exact hza
    · rw [map_add, hφt]
      abel
  · have hj : s + 1 ≤ j := by omega
    have ha0 : a = 0 := by
      obtain ⟨z, hz, rfl⟩ := ha
      have hz0 : z = 0 := by
        have h := F.antitone hj hz
        rw [F.terminal] at h
        exact h
      rw [hz0, map_zero]
    have hb0 : b = 0 := by
      have h := G.antitone hj hb
      rw [G.terminal] at h
      exact h
    exact ⟨0, (F.layer j).zero_mem, by rw [map_zero, ha0], by rw [map_zero, hb0]⟩

theorem quotientFiberMap_layer_surjective
    (honto : ∀ y ∈ G.layer s, ∃ x ∈ F.layer s, φ x = y)
    (j : ℕ) (z : lieQuotientFiberProduct (F.layerIdeal s) (G.layerIdeal s) φ (hφ s))
    (hq : z.val.1 ∈ (F.layer j).map (lieQuotientMap (F.layerIdeal s)).toLinearMap)
    (hp : z.val.2 ∈ G.layer j) :
    ∃ x ∈ F.layer j,
      lieQuotientFiberMap (F.layerIdeal s) (G.layerIdeal s) φ (hφ s) x = z := by
  obtain ⟨x, hx, hqx, hφx⟩ :=
    F.exists_quotient_marked_layer_lift G φ hφ honto j z.val.1 z.val.2 hq hp z.property
  exact ⟨x, hx, Subtype.ext (Prod.ext hqx hφx)⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L M : Type*} [LieRing L] [LieAlgebra ℚ L]
  [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem exists_adapted_quotient_fiber_polynomial_lift
    (honto : ∀ y ∈ G.layer s, ∃ x ∈ F.layer s, φ x = y)
    (w : σ → ℕ) (pbar : VectorPolynomial σ ℚ (L ⧸ F.layerIdeal s))
    (q : VectorPolynomial σ ℚ M)
    (hcompat : map (lieQuotientProjection (F.layerIdeal s) (G.layerIdeal s) φ (hφ s)).toLinearMap
      pbar = map (lieQuotientMap (G.layerIdeal s)).toLinearMap q)
    (hpbar : ∀ a, coefficients pbar a ∈
      (F.layer (Finsupp.weight w a)).map (lieQuotientMap (F.layerIdeal s)).toLinearMap)
    (hq : G.Adapted w q) :
    ∃ p : VectorPolynomial σ ℚ L,
      F.Adapted w p ∧ map (lieQuotientMap (F.layerIdeal s)).toLinearMap p = pbar ∧
        map φ.toLinearMap p = q := by
  classical
  have hc (a : σ →₀ ℕ) :
      lieQuotientProjection (F.layerIdeal s) (G.layerIdeal s) φ (hφ s) (coefficients pbar a) =
        lieQuotientMap (G.layerIdeal s) (coefficients q a) := by
    simpa only [coefficients_map, LieHom.coe_toLinearMap] using
      congrArg (fun P => coefficients P a) hcompat
  have hex (a : σ →₀ ℕ) : ∃ x ∈ F.layer (Finsupp.weight w a),
      lieQuotientMap (F.layerIdeal s) x = coefficients pbar a ∧ φ x = coefficients q a :=
    F.exists_quotient_marked_layer_lift G φ hφ honto (Finsupp.weight w a)
      (coefficients pbar a) (coefficients q a) (hpbar a)
      ((G.adapted_iff_coefficients w q).mp hq a) (hc a)
  let v (a : σ →₀ ℕ) : L :=
    if coefficients pbar a = 0 ∧ coefficients q a = 0 then 0 else Classical.choose (hex a)
  have hv (a : σ →₀ ℕ) : v a ∈ F.layer (Finsupp.weight w a) ∧
      lieQuotientMap (F.layerIdeal s) (v a) = coefficients pbar a ∧
        φ (v a) = coefficients q a := by
    dsimp only [v]
    split_ifs with hz
    · exact ⟨(F.layer _).zero_mem, (map_zero _).trans hz.1.symm,
        (map_zero _).trans hz.2.symm⟩
    · exact Classical.choose_spec (hex a)
  let c : (σ →₀ ℕ) →₀ L := Finsupp.onFinset
    ((coefficients pbar).support ∪ (coefficients q).support) v (by
      intro a ha
      apply Finset.mem_union.mpr
      by_cases hp0 : coefficients pbar a = 0
      · right
        apply Finsupp.mem_support_iff.mpr
        intro hq0
        exact ha (by simp only [v, hp0, hq0, and_self, ite_true])
      · exact Or.inl (Finsupp.mem_support_iff.mpr hp0))
  let p : VectorPolynomial σ ℚ L := coefficients.symm c
  have hcoef (a : σ →₀ ℕ) : coefficients p a = v a := by
    simp only [p, LinearEquiv.apply_symm_apply, c, Finsupp.onFinset_apply]
  refine ⟨p, ?_, ?_, ?_⟩
  · apply (F.adapted_iff_coefficients w p).mpr
    intro a
    rw [hcoef]
    exact (hv a).1
  · apply coefficients.injective
    ext a
    rw [coefficients_map, hcoef]
    exact (hv a).2.1
  · apply coefficients.injective
    ext a
    rw [coefficients_map, hcoef]
    exact (hv a).2.2

theorem exists_quotient_fiber_polynomialOrbit_lift
    {r : ℕ} (F : NilpotentLieFiltration L (r + 1)) (G : NilpotentLieFiltration M (r + 1))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (honto : ∀ y ∈ G.layer (r + 1), ∃ x ∈ F.layer (r + 1), φ x = y)
    (w : σ → ℕ) (pbar : F.quotientTop.PolynomialOrbit w) (q : G.PolynomialOrbit w)
    (hcompat : map (lieQuotientProjection (F.layerIdeal (r + 1)) (G.layerIdeal (r + 1))
      φ (hφ (r + 1))).toLinearMap pbar.log =
        map (lieQuotientMap (G.layerIdeal (r + 1))).toLinearMap q.log) :
    ∃ p : F.PolynomialOrbit w,
      map (lieQuotientMap (F.layerIdeal (r + 1))).toLinearMap p.log = pbar.log ∧
        map φ.toLinearMap p.log = q.log := by
  have hpbar : ∀ a, coefficients pbar.log a ∈
      (F.layer (Finsupp.weight w a)).map
        (lieQuotientMap (F.layerIdeal (r + 1))).toLinearMap :=
    (F.quotientTop.adapted_iff_coefficients w pbar.log).mp pbar.adapted
  obtain ⟨p, hp, heq, hproj⟩ := F.exists_adapted_quotient_fiber_polynomial_lift G φ hφ honto
    w pbar.log q.log hcompat hpbar q.adapted
  exact ⟨polynomialOrbitOfLog p hp, heq, hproj⟩

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module

def quotientInducedMapHeightBudget (p : ℝ) : ℝ :=
  let q := p + (p + 3) ^ 7 + 1
  ((q + 2) ^ 4 + q + 2) ^ 4

theorem exists_quotientInducedMapHeightBudget_power :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → quotientInducedMapHeightBudget p ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + 3) ^ 7 + 1
  let P : Polynomial ℕ := ((Q + 2) ^ 4 + Q + 2) ^ 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, Q, quotientInducedMapHeightBudget, Polynomial.eval₂_pow] using hbound p hp

theorem lieQuotientProjection_basis_logHeight
    {L M ι κ β γ : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] [Fintype ι] [Fintype κ] [Fintype β]
    (I : LieIdeal ℚ L) (J : LieIdeal ℚ M)
    (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (b : Basis β ℚ (L ⧸ I)) (c : Basis γ ℚ (M ⧸ J))
    (φ : L →ₗ⁅ℚ⁆ M) (hIJ : ∀ x ∈ I, φ x ∈ J)
    {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hβ : (Fintype.card β : ℝ) ≤ p)
    (hI : ∀ i j, rationalLogHeight (b.repr (lieQuotientMap I (e i)) j) ≤ p)
    (hφ : ∀ i j, rationalLogHeight (f.repr (φ (e i)) j) ≤ p)
    (hJ : ∀ i j, rationalLogHeight (c.repr (lieQuotientMap J (f i)) j) ≤ p) :
    ∀ i j, rationalLogHeight (c.repr (lieQuotientProjection I J φ hIJ (b i)) j) ≤
      quotientInducedMapHeightBudget p := by
  let H := ⌈Real.exp p⌉₊
  obtain ⟨S, hsection, hSH⟩ := exists_bounded_linear_image_section e b
    (lieQuotientMap I).toLinearMap (one_le_ceil_exp p)
    (fun i j => rationalHeightLE_ceil_exp (hI j i))
  have hright (x : L ⧸ I) : lieQuotientMap I (S x) = x := by
    obtain ⟨y, rfl⟩ := lieQuotientMap_surjective I x
    exact congrArg (fun T : L →ₗ[ℚ] (L ⧸ I) => T y) hsection
  have hcost : (rationalKernelHeight (Fintype.card β) H : ℝ) ≤ Real.exp ((p + 3) ^ 7) := by
    have h := rationalKernelHeight_le_budget (Fintype.card β) H
      (show 0 ≤ p + 1 by linarith) (hβ.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    simpa only [show p + 1 + 2 = p + 3 by ring] using h
  have hS (i : β) (j : ι) : rationalLogHeight (e.repr (S (b i)) j) ≤ (p + 3) ^ 7 :=
    rationalLogHeight_le_of_height (hSH j i) hcost
  let q := p + (p + 3) ^ 7 + 1
  have hseven : 0 ≤ (p + 3) ^ 7 := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith only [hseven]
  have hsevenq : (p + 3) ^ 7 ≤ q := by dsimp [q]; linarith only [hp]
  have hmarked (i : β) (j : κ) : rationalLogHeight (f.repr (φ (S (b i))) j) ≤ (q + 2) ^ 4 :=
    linearMap_coordinate_logHeight e f φ.toLinearMap hq (hι.trans hpq)
      (fun a k => (hφ a k).trans hpq) (S (b i)) (fun a => (hS i a).trans hsevenq) j
  let t := (q + 2) ^ 4 + q
  have hfour : 0 ≤ (q + 2) ^ 4 := by positivity
  have ht : 0 ≤ t := add_nonneg hfour hq
  have hqt : q ≤ t := le_add_of_nonneg_left hfour
  have hpowt : (q + 2) ^ 4 ≤ t := le_add_of_nonneg_right hq
  intro i j
  have hinduced : lieQuotientProjection I J φ hIJ (b i) = lieQuotientMap J (φ (S (b i))) := by
    simpa only [hright] using lieQuotientProjection_mk I J φ hIJ (S (b i))
  rw [hinduced]
  exact linearMap_coordinate_logHeight f c (lieQuotientMap J).toLinearMap ht
    (hκ.trans (hpq.trans hqt)) (fun a k => (hJ a k).trans (hpq.trans hqt))
    (φ (S (b i))) (fun a => (hmarked i a).trans hpowt) j

end Erdos3

end

section

namespace Erdos3
open Module

noncomputable def quotientInducedMarkHeightBudget (p : ℝ) : ℝ :=
  (p + (p + 3) ^ 7 + 3) ^ 4

theorem quotientInducedMark_basis_logHeight
    {L M ι κ β : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] [Fintype ι] [Fintype β]
    (I : LieIdeal ℚ L) (e : Basis ι ℚ L) (f : Basis κ ℚ M)
    (b : Basis β ℚ (L ⧸ I)) (φ : L →ₗ⁅ℚ⁆ M)
    (hker : ∀ x ∈ I, φ x = 0) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hβ : (Fintype.card β : ℝ) ≤ p)
    (hI : ∀ i j, rationalLogHeight (b.repr (lieQuotientMap I (e i)) j) ≤ p)
    (hφ : ∀ i j, rationalLogHeight (f.repr (φ (e i)) j) ≤ p) :
    ∀ i j, rationalLogHeight (f.repr (quotientInducedMark I φ hker (b i)) j) ≤
      quotientInducedMarkHeightBudget p := by
  let H := ⌈Real.exp p⌉₊
  obtain ⟨sectionMap, hsection, hheight⟩ := exists_bounded_linear_image_section e b
    (lieQuotientMap I).toLinearMap (one_le_ceil_exp p)
    (fun i j => rationalHeightLE_ceil_exp (hI j i))
  have hright (x : L ⧸ I) : lieQuotientMap I (sectionMap x) = x := by
    obtain ⟨y, rfl⟩ := lieQuotientMap_surjective I x
    exact congrArg (fun T : L →ₗ[ℚ] (L ⧸ I) => T y) hsection
  have hcost : (rationalKernelHeight (Fintype.card β) H : ℝ) ≤
      Real.exp ((p + 3) ^ 7) := by
    have h := rationalKernelHeight_le_budget (Fintype.card β) H
      (show 0 ≤ p + 1 by linarith) (hβ.trans (by linarith))
      (ceil_exp_le_exp_add_one hp)
    simpa only [show p + 1 + 2 = p + 3 by ring] using h
  have hS (i : β) (j : ι) :
      rationalLogHeight (e.repr (sectionMap (b i)) j) ≤ (p + 3) ^ 7 :=
    rationalLogHeight_le_of_height (hheight j i) hcost
  let q := p + (p + 3) ^ 7 + 1
  have hseven : 0 ≤ (p + 3) ^ 7 := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hsevenq : (p + 3) ^ 7 ≤ q := by dsimp [q]; linarith
  intro i j
  have hinduced : quotientInducedMark I φ hker (b i) = φ (sectionMap (b i)) := by
    simpa only [hright] using quotientInducedMark_mk I φ hker (sectionMap (b i))
  rw [hinduced]
  have hbound := linearMap_coordinate_logHeight e f φ.toLinearMap hq (hι.trans hpq)
    (fun a k => (hφ a k).trans hpq) (sectionMap (b i))
    (fun a => (hS i a).trans hsevenq) j
  change rationalLogHeight (f.repr (φ (sectionMap (b i))) j) ≤ (q + 2) ^ 4 at hbound
  convert hbound using 1
  unfold quotientInducedMarkHeightBudget q
  congr 1
  ring

namespace RationalFilteredNilmanifold

theorem quotientInducedMark_native_logHeight
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s t r d f n : ℕ}
    (D : RationalFilteredNilmanifold L s d) (Fmark : RationalFilteredNilmanifold M t f)
    (I : LieIdeal ℚ L) (Q : RationalFilteredNilmanifold (L ⧸ I) r n)
    (φ : L →ₗ⁅ℚ⁆ M) (hker : ∀ x ∈ I, φ x = 0)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hQ : Q.GeometryComplexityLE p)
    (hprojection : ∀ i j, rationalLogHeight
      (Q.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p)
    (hmark : ∀ i j, rationalLogHeight (Fmark.basis.repr (φ (D.basis j)) i) ≤ p) :
    ∀ i j, rationalLogHeight
      (Fmark.basis.repr (quotientInducedMark I φ hker (Q.basis j)) i) ≤
      quotientInducedMarkHeightBudget p := by
  intro i j
  exact quotientInducedMark_basis_logHeight I D.basis Fmark.basis Q.basis φ hker hp
    (by simpa only [Fintype.card_fin] using hD.1)
    (by simpa only [Fintype.card_fin] using hQ.1)
    (fun a k => hprojection k a) (fun a k => hmark k a) j i

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1))

noncomputable def realificationTopQuotientHom :
    ((ℝ ⊗[ℚ] L) ⧸ F.realification.layerIdeal (s + 1)) →ₗ⁅ℚ⁆
      (ℝ ⊗[ℚ] (L ⧸ F.layerIdeal (s + 1))) :=
  lieQuotientDescend (F.realification.layerIdeal (s + 1))
    (realLieHomToRat (realificationLieHom (lieQuotientMap (F.layerIdeal (s + 1)))))
    (fun x hx => (realification_mkQ_eq_zero_iff (F.layer (s + 1)) x).mpr hx)

@[simp] theorem realificationTopQuotientHom_mk (x : ℝ ⊗[ℚ] L) :
    F.realificationTopQuotientHom (lieQuotientMap (F.realification.layerIdeal (s + 1)) x) =
      realificationLieHom (lieQuotientMap (F.layerIdeal (s + 1))) x := rfl

theorem realificationTopQuotientHom_bijective :
    Function.Bijective F.realificationTopQuotientHom := by
  constructor
  · intro x y hxy
    obtain ⟨a, rfl⟩ := lieQuotientMap_surjective (F.realification.layerIdeal (s + 1)) x
    obtain ⟨b, rfl⟩ := lieQuotientMap_surjective (F.realification.layerIdeal (s + 1)) y
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (lieQuotientMap_eq_zero _ _).mpr
    apply (realification_mkQ_eq_zero_iff (F.layer (s + 1)) (a - b)).mp
    change realificationLieHom (lieQuotientMap (F.layerIdeal (s + 1))) (a - b) = 0
    rw [map_sub, sub_eq_zero]
    exact hxy
  · intro y
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ
      (lieQuotientMap_surjective (F.layerIdeal (s + 1))) y
    exact ⟨lieQuotientMap (F.realification.layerIdeal (s + 1)) x, hx⟩

noncomputable def realificationTopQuotientEquiv :
    ((ℝ ⊗[ℚ] L) ⧸ F.realification.layerIdeal (s + 1)) ≃ₗ⁅ℚ⁆
      (ℝ ⊗[ℚ] (L ⧸ F.layerIdeal (s + 1))) :=
  LieEquiv.ofBijective F.realificationTopQuotientHom F.realificationTopQuotientHom_bijective

@[simp] theorem realificationTopQuotientEquiv_mk (x : ℝ ⊗[ℚ] L) :
    F.realificationTopQuotientEquiv (lieQuotientMap (F.realification.layerIdeal (s + 1)) x) =
      realificationLieHom (lieQuotientMap (F.layerIdeal (s + 1))) x := rfl

theorem realificationTopQuotientEquiv_mem_layer_iff (j : ℕ)
    (x : (ℝ ⊗[ℚ] L) ⧸ F.realification.layerIdeal (s + 1)) :
    F.realificationTopQuotientEquiv x ∈ F.quotientTop.realification.layer j ↔
      x ∈ F.realification.quotientTop.layer j := by
  change F.realificationTopQuotientEquiv x ∈
    ((F.layer j).map (lieQuotientMap (F.layerIdeal (s + 1))).toLinearMap).baseChange ℝ ↔ _
  rw [realification_map]
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨a, ha, F.realificationTopQuotientEquiv.injective ?_⟩
    exact he
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem realificationTopQuotientEquiv_projection {M : Type*}
    [LieRing M] [LieAlgebra ℚ M] (G : NilpotentLieFiltration M (s + 1))
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)
    (x : (ℝ ⊗[ℚ] L) ⧸ F.realification.layerIdeal (s + 1)) :
    G.realificationTopQuotientEquiv
      (lieQuotientProjection (F.realification.layerIdeal (s + 1))
        (G.realification.layerIdeal (s + 1))
        (realLieHomToRat (realificationLieHom φ))
        (F.realificationLieHom_mem_layer G φ hφ (s + 1)) x) =
      realificationLieHom
        (lieQuotientProjection (F.layerIdeal (s + 1)) (G.layerIdeal (s + 1)) φ (hφ (s + 1)))
        (F.realificationTopQuotientEquiv x) := by
  obtain ⟨v, rfl⟩ := lieQuotientMap_surjective (F.realification.layerIdeal (s + 1)) x
  change realificationLieHom (lieQuotientMap (G.layerIdeal (s + 1)))
      (realificationLieHom φ v) =
    realificationLieHom
      (lieQuotientProjection (F.layerIdeal (s + 1)) (G.layerIdeal (s + 1)) φ (hφ (s + 1)))
      (realificationLieHom (lieQuotientMap (F.layerIdeal (s + 1))) v)
  induction v using TensorProduct.inductionOn with
  | tmul r v => rfl
  | add v z hv hz => simp only [map_add, hv, hz]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.WeightedTranslationBufferedCentralFrequency
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped TensorProduct

variable {σ : Type*} [Fintype σ]

noncomputable def centralConstantPolynomial (w : σ → ℕ) (d : ℕ) (hd : 0 < d)
    (t : ℝ) : weightedSupportLT (R := ℝ) w d :=
  ⟨C t, (monomial_mem_restrictSupport ℝ).mpr (Or.inl (by simpa using hd))⟩

noncomputable def centralRealLine (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (t : ℝ) :
    (weightedFiltration w d hwd).realification.Group :=
  ⟨polynomialRealElement w d hw (centralConstantPolynomial w d hd t)⟩

@[simp] theorem centralRealLine_map (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (t : ℝ) :
    bchRealTranslationHom w d hwd (centralRealLine w d hw hd hwd t) = ⟨0, C t⟩ :=
  bchRealTranslationHom_pure_polynomial_of_shape w d hwd _ _
    (polynomialRealElement_shear_base w d hw _)
    (polynomialRealElement_shear_extra w d hw _)

@[simp] theorem centralRealLine_zero (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) :
    centralRealLine w d hw hd hwd 0 = 1 := by
  apply bchRealTranslationHom_injective w d hwd
  simp only [centralRealLine_map, map_one, map_zero]
  rfl

@[simp] theorem centralRealLine_add (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (t u : ℝ) :
    centralRealLine w d hw hd hwd (t + u) =
      centralRealLine w d hw hd hwd t * centralRealLine w d hw hd hwd u := by
  apply bchRealTranslationHom_injective w d hwd
  simp only [map_mul, centralRealLine_map]
  apply PolynomialTranslationGroupOver.ext <;> simp

 theorem centralRealLine_commute (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (t : ℝ)
    (g : (weightedFiltration w d hwd).realification.Group) :
    Commute (centralRealLine w d hw hd hwd t) g := by
  apply bchRealTranslationHom_injective w d hwd
  simp only [map_mul, centralRealLine_map]
  apply PolynomialTranslationGroupOver.ext <;> simp [add_comm]

variable {m : ℕ} (w : Fin m → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)]

theorem weightedTranslationBufferedObservable_central
    (Ψ : PatchKernel m) (D₀ : MvPolynomial (Fin m) ℝ) (t : ℝ)
    (q : (weightedTranslationNilmanifold w d hw hwd).Space) :
    weightedTranslationBufferedObservable w d hw hwd Ψ D₀
      (centralRealLine w d hw hd hwd t • q) =
    weightedTranslationBufferedObservable w d hw hwd Ψ D₀ q *
      (Real.fourierChar t : ℂ) := by
  induction q using Quotient.inductionOn with
  | h g =>
    change weightedTranslationBufferedObservable w d hw hwd Ψ D₀
      (QuotientGroup.mk (centralRealLine w d hw hd hwd t * g)) = _
    rw [(centralRealLine_commute w d hw hd hwd t g).eq]
    simp only [weightedTranslationBufferedObservable_mk, map_mul, centralRealLine_map]
    exact bufferedTranslationPhase_central Ψ D₀ _ t

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedTranslationCentralLattice
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ : Type*} [Fintype σ]

noncomputable def centralRationalElement (w : σ → ℕ) (d : ℕ) (hd : 0 < d)
    (q : ℚ) : weightedSubalgebra w d :=
  ⟨⟨0, C q⟩, ⟨by simp, (monomial_mem_restrictSupport ℚ).mpr
    (Or.inl (by simpa using hd))⟩⟩

noncomputable def centralRationalLine (w : σ → ℕ) (d : ℕ) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) (q : ℚ) : (weightedFiltration w d hwd).Group :=
  ⟨centralRationalElement w d hd q⟩

@[simp] theorem bchTranslationHom_centralRationalLine (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (q : ℚ) :
    bchTranslationHom w d hw hwd (centralRationalLine w d hd hwd q) = ⟨0, C q⟩ := by
  change PolynomialTranslationGroup.exponentialElement 0 (C q) = _
  apply PolynomialTranslationGroup.ext
  · rfl
  · exact polynomialExponentialCoordinate_C 0 q

theorem centralRationalLine_mem_lattice (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (n : ℤ) :
    centralRationalLine w d hd hwd (n : ℚ) ∈ weightedTranslationLattice w d hwd := by
  rw [weightedTranslationLattice_eq_integral_preimage w d hw hwd]
  change bchTranslationHom w d hw hwd _ ∈ PolynomialTranslationGroup.integralGroup
  rw [bchTranslationHom_centralRationalLine]
  exact (PolynomialTranslationGroup.mem_integralGroup_iff _).mpr
    ⟨fun _ => ⟨0, by simp⟩, integerCoefficientPolynomials_C n⟩

@[simp] theorem bchRealTranslationHom_realification_centralRationalLine
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) (q : ℚ) :
    bchRealTranslationHom w d hwd (NilpotentLieBCHGroup.realificationHom
      (centralRationalLine w d hd hwd q)) = ⟨0, C (q : ℝ)⟩ := by
  rw [bchRealTranslationHom_rational w d hw hwd, bchTranslationHom_centralRationalLine]
  apply PolynomialTranslationGroupOver.ext
  · funext i
    change algebraMap ℚ ℝ 0 = 0
    exact map_zero _
  · change MvPolynomial.map (algebraMap ℚ ℝ) (C q) = C (q : ℝ)
    simp

theorem realification_centralRationalLine_mem_realLattice
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)] (n : ℤ) :
    NilpotentLieBCHGroup.realificationHom (centralRationalLine w d hd hwd (n : ℚ)) ∈
      (weightedTranslationNilmanifold w d hw hwd).realLattice :=
  ⟨_, centralRationalLine_mem_lattice w d hw hd hwd n, rfl⟩

theorem centralRealLine_rat (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (q : ℚ) :
    centralRealLine w d hw hd hwd (q : ℝ) =
      NilpotentLieBCHGroup.realificationHom (centralRationalLine w d hd hwd q) := by
  apply bchRealTranslationHom_injective w d hwd
  rw [centralRealLine_map, bchRealTranslationHom_realification_centralRationalLine w d hw hd hwd q]

theorem centralRealLine_int_mem_realLattice
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)] (n : ℤ) :
    centralRealLine w d hw hd hwd (n : ℝ) ∈
      (weightedTranslationNilmanifold w d hw hwd).realLattice := by
  have h := realification_centralRationalLine_mem_realLattice w d hw hd hwd n
  rw [← centralRealLine_rat] at h
  simpa only [Rat.cast_intCast] using h

theorem centralRealLine_mem_realLattice_iff
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)] (t : ℝ) :
    centralRealLine w d hw hd hwd t ∈
      (weightedTranslationNilmanifold w d hw hwd).realLattice ↔
      ∃ n : ℤ, t = (n : ℝ) := by
  constructor
  · rintro ⟨g, hg, he⟩
    have hgi : bchTranslationHom w d hw hwd g ∈ PolynomialTranslationGroup.integralGroup := by
      have hg' : g ∈ weightedTranslationLattice w d hwd := hg
      rw [weightedTranslationLattice_eq_integral_preimage w d hw hwd] at hg'
      exact hg'
    have hp := ((PolynomialTranslationGroup.mem_integralGroup_iff _).mp hgi).2
    obtain ⟨n, hn⟩ := (mem_integerCoefficientPolynomials_iff _).mp hp 0
    have he' := congrArg (bchRealTranslationHom w d hwd) he
    rw [bchRealTranslationHom_rational w d hw hwd, centralRealLine_map] at he'
    have hc := congrArg (fun x : PolynomialTranslationGroupOver ℝ σ => x.polynomial.coeff 0) he'
    change (MvPolynomial.map (algebraMap ℚ ℝ)
      (bchTranslationHom w d hw hwd g).polynomial).coeff 0 = (C t).coeff 0 at hc
    rw [coeff_map, hn] at hc
    exact ⟨n, by simpa using hc.symm⟩
  · rintro ⟨n, rfl⟩
    exact centralRealLine_int_mem_realLattice w d hw hd hwd n

theorem centralRealLine_int_smul
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)] (n : ℤ)
    (x : (weightedTranslationNilmanifold w d hw hwd).Space) :
    centralRealLine w d hw hd hwd (n : ℝ) • x = x :=
  central_lattice_smul_eq _ _ (centralRealLine_int_mem_realLattice w d hw hd hwd n)
    (fun g => (centralRealLine_commute w d hw hd hwd n g).eq) x

theorem centralRealLine_add_int_smul
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)] (t : ℝ) (n : ℤ)
    (x : (weightedTranslationNilmanifold w d hw hwd).Space) :
    centralRealLine w d hw hd hwd (t + n) • x = centralRealLine w d hw hd hwd t • x :=
  central_lattice_int_add_smul_eq _ _ (centralRealLine_add w d hw hd hwd)
    (centralRealLine_int_mem_realLattice w d hw hd hwd)
    (fun n g => (centralRealLine_commute w d hw hd hwd n g).eq) t n x

theorem centralRealLine_smul_eq_iff
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) [Fintype (WeightedBasisIndex w d)] (t : ℝ)
    (x : (weightedTranslationNilmanifold w d hw hwd).Space) :
    centralRealLine w d hw hd hwd t • x = x ↔ ∃ n : ℤ, t = (n : ℝ) := by
  induction x using Quotient.inductionOn' with
  | h g =>
    change (QuotientGroup.mk (centralRealLine w d hw hd hwd t * g) :
      (weightedTranslationNilmanifold w d hw hwd).Space) = QuotientGroup.mk g ↔ _
    rw [(centralRealLine_commute w d hw hd hwd t g).eq, QuotientGroup.eq]
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, Subgroup.inv_mem_iff] using
      centralRealLine_mem_realLattice_iff w d hw hd hwd t

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedTranslationCentralTop
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie
open MvPolynomial Module
open scoped TensorProduct

variable {σ : Type*} [Fintype σ]

@[simp] theorem centralRealLine_coord (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (t : ℝ) :
    (centralRealLine w d hw hd hwd t).coord =
      t ⊗ₜ[ℚ] centralRationalElement w d hd 1 := by
  classical
  apply ((weightedBasis w d hw).baseChange ℝ).repr.injective
  ext a
  change ((weightedBasis w d hw).baseChange ℝ).repr
    (polynomialRealElement w d hw (centralConstantPolynomial w d hd t)) a = _
  rw [polynomialRealElement_repr, Basis.baseChange_repr_tmul]
  cases a with
  | inl i => simp [weightedBasis_repr_inl, centralRationalElement]
  | inr a =>
    simp only [Sum.elim_inr, centralConstantPolynomial, weightedBasis_repr_inr,
      centralRationalElement, coeff_C]
    split_ifs <;> simp

 theorem centralRationalElement_mem_top (w : σ → ℕ) (d : ℕ) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d) (q : ℚ) :
    centralRationalElement w d hd q ∈ (weightedFiltration w d hwd).layer d := by
  refine ⟨fun i hi => rfl, ?_⟩
  exact (monomial_mem_restrictSupport ℚ).mpr (Or.inl (by simp))

 theorem centralRealLine_mem_top (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hwd : ∀ i, w i ≤ d) (t : ℝ) :
    centralRealLine w d hw hd hwd t ∈
      (weightedFiltration w d hwd).realification.subgroup d := by
  change (centralRealLine w d hw hd hwd t).coord ∈
    (weightedFiltration w d hwd).realLayer d
  rw [centralRealLine_coord]
  exact LieSubmodule.tmul_mem_baseChange_of_mem t
    (centralRationalElement_mem_top w d hd hwd 1)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

