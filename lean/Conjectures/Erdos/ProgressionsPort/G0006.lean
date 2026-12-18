import Conjectures.Erdos.ProgressionsPort.G0000
import Conjectures.Erdos.ProgressionsPort.G0001

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.NormalizedSampledHistogram
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem sampledWeightSum_bounds (ψ : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L ψ)
    {a S R : ℝ} (hR : 0 ≤ R) (hS : 1 ≤ S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hI : 0 < ∫ x, ψ x) (hlarge : 2 * ((2 * R + 2) * (L : ℝ)) / (∫ x, ψ x) ≤ S) :
    (∫ x, ψ x) * S / 2 ≤ sampledWeightSum ψ a S R ∧
      sampledWeightSum ψ a S R ≤ 3 * (∫ x, ψ x) * S / 2 := by
  have hSp : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hlarge' := (div_le_iff₀ hI).mp hlarge
  have hs : (2 * R + 2) * (L : ℝ) / S ≤ (∫ x, ψ x) / 2 :=
    (div_le_iff₀ hSp).mpr (by nlinarith)
  have he := (sampledWeightSum_error ψ hLip (a := a) hR hS hsupport).trans hs
  obtain ⟨hl, hu⟩ := abs_le.mp he
  have hl' : (∫ x, ψ x) / 2 ≤ sampledWeightSum ψ a S R / S := by linarith
  have hu' : sampledWeightSum ψ a S R / S ≤ 3 * (∫ x, ψ x) / 2 := by linarith
  constructor
  · have hh := (le_div_iff₀ hSp).mp hl'
    nlinarith
  · have hh := (div_le_iff₀ hSp).mp hu'
    nlinarith

theorem sampledWeightSum_pos (ψ : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L ψ)
    {a S R : ℝ} (hR : 0 ≤ R) (hS : 1 ≤ S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hI : 0 < ∫ x, ψ x) (hlarge : 2 * ((2 * R + 2) * (L : ℝ)) / (∫ x, ψ x) ≤ S) :
    0 < sampledWeightSum ψ a S R :=
  lt_of_lt_of_le (by positivity) (sampledWeightSum_bounds ψ hLip (a := a) hR hS hsupport hI hlarge).1

theorem sampledWeightSum_scale_ratio (ψ : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L ψ)
    {a S R : ℝ} (hR : 0 ≤ R) (hS : 1 ≤ S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hI : 0 < ∫ x, ψ x) (hlarge : 2 * ((2 * R + 2) * (L : ℝ)) / (∫ x, ψ x) ≤ S) :
    S / sampledWeightSum ψ a S R ≤ 2 / (∫ x, ψ x) := by
  apply (div_le_div_iff₀ (sampledWeightSum_pos ψ hLip hR hS hsupport hI hlarge) hI).mpr
  have hb := (sampledWeightSum_bounds ψ hLip (a := a) hR hS hsupport hI hlarge).1
  nlinarith

theorem compactProfile_integral_pos (ψ : ℝ → ℝ) (hcont : Continuous ψ)
    {R : ℝ} (hsupport : ∀ x, R < |x| → ψ x = 0) (hψ : ∀ x, 0 ≤ ψ x)
    {x : ℝ} (hx : ψ x ≠ 0) : 0 < ∫ y, ψ y :=
  integral_pos_of_integrable_nonneg_nonzero hcont
    (compactInterval_integrable ψ hcont R hsupport) hψ hx

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable def sampledWeightMass (ψ : ℝ → ℝ) (a S R : ℝ) (k : ℤ) : ℝ :=
  sampledWeight ψ a S k / sampledWeightSum ψ a S R

noncomputable def sampledWeightInterpolant (ψ : ℝ → ℝ) (a S R K u : ℝ) : ℝ :=
  K * ψ ((K * u - a) / S) / sampledWeightSum ψ a S R

theorem sampledWeightMass_sum (ψ : ℝ → ℝ) (a S R : ℝ)
    (hZ : sampledWeightSum ψ a S R ≠ 0) :
    (∑ k ∈ sampledWeightIndices a S R, sampledWeightMass ψ a S R k) = 1 := by
  simp only [sampledWeightMass, ← Finset.sum_div]
  exact div_self hZ

theorem sampledWeightMass_nonneg (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (a S R : ℝ)
    (k : ℤ) : 0 ≤ sampledWeightMass ψ a S R k :=
  div_nonneg (hψ _) (sampledWeightSum_nonneg ψ hψ a S R)

theorem sampledWeightInterpolant_at_lattice (ψ : ℝ → ℝ) (a S R : ℝ)
    {K : ℝ} (hK : K ≠ 0) (k : ℤ) :
    sampledWeightInterpolant ψ a S R K ((k : ℝ) / K) = K * sampledWeightMass ψ a S R k := by
  simp only [sampledWeightInterpolant, sampledWeightMass, sampledWeight,
    mul_div_cancel₀ _ hK, mul_div_assoc]

theorem sampledWeightInterpolant_contDiff (ψ : ℝ → ℝ) {n : ℕ∞ω} (hψ : ContDiff ℝ n ψ)
    (a S R K : ℝ) : ContDiff ℝ n (sampledWeightInterpolant ψ a S R K) := by
  have ha : ContDiff ℝ n (fun u : ℝ => (K * u - a) / S) :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).div_const S
  exact (contDiff_const.mul (hψ.comp ha)).div_const _

theorem iteratedDeriv_affine (n : ℕ) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ n ψ) (A B u : ℝ) :
    iteratedDeriv n (fun x => ψ (A * x + B)) u = A ^ n * iteratedDeriv n ψ (A * u + B) := by
  have hshift : ContDiff ℝ n (fun x : ℝ => ψ (x + B)) := hψ.comp (contDiff_id.add contDiff_const)
  have he := congrFun (iteratedDeriv_comp_const_mul hshift A) u
  simpa only [iteratedDeriv_comp_add_const] using he

theorem sampledWeightInterpolant_deriv (n : ℕ) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ n ψ)
    (a S R K u : ℝ) :
    iteratedDeriv n (sampledWeightInterpolant ψ a S R K) u =
      (K / sampledWeightSum ψ a S R) * (K / S) ^ n * iteratedDeriv n ψ ((K * u - a) / S) := by
  have he : sampledWeightInterpolant ψ a S R K =
      fun x => (K / sampledWeightSum ψ a S R) * ψ ((K / S) * x + (-a / S)) := by
    funext x
    unfold sampledWeightInterpolant
    rw [show (K * x - a) / S = (K / S) * x + (-a / S) by ring]
    ring
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_affine n ψ hψ]
  have hx : (K / S) * u + (-a / S) = (K * u - a) / S := by ring
  rw [hx]
  ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def normalizedWeightHistogram (ψ : ℝ → ℝ) (a S R x : ℝ) : ℝ :=
  sampledWeightHistogram ψ a S R x / (sampledWeightSum ψ a S R / S)

theorem normalizedWeightHistogram_integrable (ψ : ℝ → ℝ) (a S R : ℝ) :
    Integrable (normalizedWeightHistogram ψ a S R) :=
  (sampledWeightHistogram_integrable ψ a S R).div_const _

theorem normalizedWeightHistogram_integral (ψ : ℝ → ℝ) (a R : ℝ)
    {S : ℝ} (hS : 0 < S) (hZ : sampledWeightSum ψ a S R ≠ 0) :
    (∫ x, normalizedWeightHistogram ψ a S R x) = 1 := by
  unfold normalizedWeightHistogram
  rw [integral_div, sampledWeightHistogram_integral ψ a hS R, div_self (div_ne_zero hZ hS.ne')]

theorem normalizedWeightHistogram_on_cell (ψ : ℝ → ℝ) {a S R : ℝ} (hS : 0 < S)
    (hsupport : ∀ x, R < |x| → ψ x = 0) (k : ℤ) {x : ℝ}
    (hx : x ∈ latticeSamplingCell a S k) :
    normalizedWeightHistogram ψ a S R x = S * sampledWeightMass ψ a S R k := by
  rw [normalizedWeightHistogram, sampledWeightHistogram_eq ψ hS hsupport]
  unfold latticeSample
  rw [(latticeSamplingCell_iff hS k).mp hx]
  simp only [sampledWeightMass, sampledWeight, div_div_eq_mul_div]
  ring

theorem normalizedWeightHistogram_nonneg (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    {a S R : ℝ} (hS : 0 < S) (hsupport : ∀ x, R < |x| → ψ x = 0) (x : ℝ) :
    0 ≤ normalizedWeightHistogram ψ a S R x := by
  rw [normalizedWeightHistogram, sampledWeightHistogram_eq ψ hS hsupport]
  exact div_nonneg (hψ _) (div_nonneg (sampledWeightSum_nonneg ψ hψ a S R) hS.le)

theorem normalizedWeightHistogram_l1 (ψ : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L ψ)
    {a S R : ℝ} (hR : 0 ≤ R) (hS : 1 ≤ S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hψ : ∀ x, 0 ≤ ψ x) (hI : 0 < ∫ x, ψ x)
    (hlarge : 2 * ((2 * R + 2) * (L : ℝ)) / (∫ x, ψ x) ≤ S) :
    (∫ x, |normalizedWeightHistogram ψ a S R x - ψ x / (∫ y, ψ y)|) ≤
      2 * ((2 * R + 2) * (L : ℝ)) / (S * (∫ x, ψ x)) := by
  have hSp := lt_of_lt_of_le zero_lt_one hS
  have hZ := sampledWeightSum_pos ψ hLip (a := a) hR hS hsupport hI hlarge
  have hg0 : ∀ x, 0 ≤ sampledWeightHistogram ψ a S R x := by
    intro x
    rw [sampledWeightHistogram_eq ψ hSp hsupport]
    exact hψ _
  have hgI : 0 < ∫ x, sampledWeightHistogram ψ a S R x := by
    rw [sampledWeightHistogram_integral ψ a hSp R]
    exact div_pos hZ hSp
  have he := normalized_density_l1 volume ψ (sampledWeightHistogram ψ a S R)
    (compactInterval_integrable ψ hLip.continuous R hsupport)
    (sampledWeightHistogram_integrable ψ a S R) hg0 hI hgI
  rw [sampledWeightHistogram_integral ψ a hSp R] at he
  have herr : (∫ x, |ψ x - sampledWeightHistogram ψ a S R x|) ≤
      (2 * R + 2) * (L : ℝ) / S := by
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      sampledWeightHistogram_l1_error ψ hLip (a := a) hR hS hsupport
  calc
    _ ≤ 2 * (∫ x, |ψ x - sampledWeightHistogram ψ a S R x|) / (∫ x, ψ x) := by
      simpa only [normalizedWeightHistogram, abs_sub_comm] using he
    _ ≤ 2 * ((2 * R + 2) * (L : ℝ) / S) / (∫ x, ψ x) := by
      gcongr
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RationalKernelBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rationalKernelHeight_le_budget (r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hr : (r : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalKernelHeight r H : ℝ) ≤ Real.exp ((p + 2) ^ 7) := by
  have hsolve := rationalSolveHeight_le_budget r H hp hr hH
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hfront : (2 : ℝ) * (r + 1) ≤ Real.exp (1 + (r : ℝ)) := by
    rw [Real.exp_add]
    exact mul_le_mul htwo (Real.add_one_le_exp r) (by positivity) (by positivity)
  have hbase : (rationalSolveHeight r H : ℝ) * H ≤
      Real.exp ((p + 2) ^ 5 + p) := by
    rw [Real.exp_add]
    exact mul_le_mul hsolve hH (Nat.cast_nonneg _) (by positivity)
  have hpower := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    hbase r
  rw [← Real.exp_nat_mul] at hpower
  have hbound : (rationalKernelHeight r H : ℝ) ≤
      Real.exp (1 + (r : ℝ) + (r : ℝ) * ((p + 2) ^ 5 + p)) := by
    unfold rationalKernelHeight
    push_cast
    rw [Real.exp_add]
    exact mul_le_mul hfront hpower (by positivity) (by positivity)
  apply hbound.trans
  apply Real.exp_le_exp.mpr
  calc
    1 + (r : ℝ) + (r : ℝ) * ((p + 2) ^ 5 + p) ≤
        1 + p + p * ((p + 2) ^ 5 + p) := by gcongr
    _ ≤ (p + 2) ^ 7 := by
      have h : 0 ≤ p ^ 7 + 13 * p ^ 6 + 74 * p ^ 5 + 240 * p ^ 4 +
          480 * p ^ 3 + 591 * p ^ 2 + 415 * p + 127 := by positivity
      nlinarith

theorem exists_rational_kernel_basis_exp_height {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℚ) {H : ℕ} (hHpos : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hdim : (Fintype.card ι : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ (LinearMap.ker A.mulVecLin)))
      ℚ (LinearMap.ker A.mulVecLin), ∀ i j,
        ((((b i : κ → ℚ) j).num.natAbs) : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
        ((((b i : κ → ℚ) j).den) : ℝ) ≤ Real.exp ((p + 2) ^ 7) := by
  obtain ⟨r, hr, b, hb⟩ := exists_bounded_rational_kernel_basis A hHpos hA
  have hrp : (r : ℝ) ≤ p := (show (r : ℝ) ≤ Fintype.card ι from by exact_mod_cast hr).trans hdim
  have hbudget := rationalKernelHeight_le_budget r H hp hrp hH
  refine ⟨b, fun i j => ?_⟩
  constructor
  · exact (show ((((b i : κ → ℚ) j).num.natAbs) : ℝ) ≤ rationalKernelHeight r H from
      by exact_mod_cast (hb i j).1).trans hbudget
  · exact (show ((((b i : κ → ℚ) j).den) : ℝ) ≤ rationalKernelHeight r H from
      by exact_mod_cast (hb i j).2).trans hbudget

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SampledWeightCellLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def independentCoordinateDensity (f : ι → ℝ → ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i, f i (x i)

theorem independentCoordinateDensity_measurable (f : ι → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (independentCoordinateDensity f) := by
  apply Finset.measurable_prod
  intro i _
  exact (hf i).comp (measurable_pi_apply i)

theorem independentCoordinateDensity_integrable (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (independentCoordinateDensity f) := Integrable.fintype_prod hf

theorem independentCoordinateDensity_mass (f : ι → ℝ → ℝ) (hf : ∀ i, (∫ x, f i x) = 1) :
    (∫ x, independentCoordinateDensity f x) = 1 := by
  unfold independentCoordinateDensity
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [hf, Finset.prod_const_one]

theorem independentCoordinateDensity_cap (f : ι → ℝ → ℝ) (C : ι → ℝ)
    (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) (C i)) (x : ι → ℝ) :
    independentCoordinateDensity f x ∈ Set.Icc (0 : ℝ) (∏ i, C i) :=
  ⟨Finset.prod_nonneg (fun i _ => (hf i (x i)).1),
    Finset.prod_le_prod₀ (fun i _ => (hf i (x i)).1) (fun i _ => (hf i (x i)).2)⟩

theorem independentCoordinateDensity_lipschitz (f : ι → ℝ → ℝ) (C L : ι → ℝ≥0)
    (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) (C i)) (hL : ∀ i, LipschitzWith (L i) (f i)) :
    LipschitzWith ((∏ i, (C i + 1)) * ∑ i, L i) (independentCoordinateDensity f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  have h := bounded_nonnegative_prod_difference Finset.univ (fun i => f i (x i))
    (fun i => f i (y i)) (fun i => (C i : ℝ) + 1)
    (fun i => by linarith [(C i).coe_nonneg])
    (fun i => ⟨(hf i _).1, (hf i _).2.trans (by linarith)⟩)
    (fun i => ⟨(hf i _).1, (hf i _).2.trans (by linarith)⟩)
  have hsum : (∑ i, |f i (x i) - f i (y i)|) ≤ (∑ i, (L i : ℝ)) * dist x y := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hi := (hL i).dist_le_mul (x i) (y i)
    rw [Real.dist_eq] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (L i).coe_nonneg)
  apply h.trans
  have hprod : 0 ≤ ∏ i, ((C i : ℝ) + 1) :=
    Finset.prod_nonneg (fun i _ => add_nonneg (C i).coe_nonneg zero_le_one)
  have hb := mul_le_mul_of_nonneg_left hsum hprod
  simpa only [NNReal.coe_mul, NNReal.coe_prod, NNReal.coe_sum, NNReal.coe_add,
    NNReal.coe_one, mul_assoc] using hb

theorem independentCoordinateDensity_test_product (f φ : ι → ℝ → ℝ) :
    (∫ x : ι → ℝ, independentCoordinateDensity f x * ∏ i, φ i (x i)) =
      ∏ i, ∫ x, f i x * φ i x := by
  unfold independentCoordinateDensity
  simp_rw [← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i x => f i x * φ i x)

theorem independentCoordinateDensity_lipschitz_uniform (f : ι → ℝ → ℝ) (C L : ℝ≥0)
    (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) C) (hL : ∀ i, LipschitzWith L (f i)) :
    LipschitzWith ((C + 1) ^ Fintype.card ι * (Fintype.card ι * L)) (independentCoordinateDensity f) := by
  have h := independentCoordinateDensity_lipschitz f (fun _ => C) (fun _ => L) hf hL
  simpa only [Finset.prod_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem abs_sub_eq_add_sub_two_min (x y : ℝ) : |x - y| = x + y - 2 * min x y := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem integral_density_overlap (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (hfmass : (∫ x, f x) = 1) (hgmass : (∫ x, g x) = 1) :
    (∫ x, |f x - g x|) = 2 - 2 * ∫ x, min (f x) (g x) := by
  have hm : Integrable (fun x => min (f x) (g x)) := hf.inf hg
  have hsum : Integrable (fun x => f x + g x) := hf.add hg
  simp_rw [abs_sub_eq_add_sub_two_min]
  rw [integral_sub hsum (hm.const_mul 2), integral_add hf hg, integral_const_mul,
    hfmass, hgmass]
  norm_num

theorem density_overlap_mass (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hfmass : (∫ x, f x) = 1) :
    (∫ x, min (f x) (g x)) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => le_min (hf0 x) (hg0 x)), ?_⟩
  have hm : Integrable (fun x => min (f x) (g x)) := hf.inf hg
  exact (integral_mono hm hf (fun x => min_le_left _ _)).trans_eq hfmass

private theorem product_density_finish {x y z : ℝ}
    (hx : x ≤ 1 + 1 - 2 * y) (hy : 1 - z ≤ y) : x ≤ 2 * z := by
  linarith

theorem measured_density_overlap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfmass : (∫ x, f x ∂μ) = 1) (hgmass : (∫ x, g x ∂μ) = 1) :
    (∫ x, min (f x) (g x) ∂μ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (∫ x, |f x-g x| ∂μ) = 2 - 2 * ∫ x, min (f x) (g x) ∂μ := by
  have hm : Integrable (fun x => min (f x) (g x)) μ := hf.inf hg
  have hsum : Integrable (fun x => f x + g x) μ := hf.add hg
  constructor
  · exact ⟨integral_nonneg (fun x => le_min (hf0 x) (hg0 x)),
      (integral_mono hm hf (fun x => min_le_left _ _)).trans_eq hfmass⟩
  · simp_rw [abs_sub_eq_add_sub_two_min]
    rw [integral_sub hsum (hm.const_mul 2), integral_add hf hg,
      integral_const_mul, hfmass, hgmass]
    norm_num

private theorem density_common_lower_bound {Y D : Type*} [MeasurableSpace Y] [Fintype D]
    (ν : Measure Y) (F G H : Y → ℝ) (mass err : D → ℝ)
    (hF : Integrable F ν) (hG : Integrable G ν)
    (hH0 : ∀ y, 0 ≤ H y) (hHF : ∀ y, H y ≤ F y) (hHG : ∀ y, H y ≤ G y)
    (hFm : (∫ y, F y ∂ν) = 1) (hGm : (∫ y, G y ∂ν) = 1)
    (hHm : (∫ y, H y ∂ν) = ∏ d, mass d)
    (hc : ∀ d, mass d ∈ Set.Icc (0 : ℝ) 1 ∧ err d = 2 - 2 * mass d) :
    (∫ y, |F y - G y| ∂ν) ≤ ∑ d, err d := by
  have hOverlap := (measured_density_overlap ν F G hF hG
    (fun y => (hH0 y).trans (hHF y)) (fun y => (hH0 y).trans (hHG y)) hFm hGm).2
  have hmin : Integrable (fun y => min (F y) (G y)) ν := hF.inf hG
  have hle : (∫ y, H y ∂ν) ≤ ∫ y, min (F y) (G y) ∂ν :=
    integral_mono_of_nonneg (ae_of_all ν hH0) hmin
      (ae_of_all ν (fun y => le_min (hHF y) (hHG y)))
  have hp := one_sub_sum_le_positive_prod Finset.univ mass (fun d => 1 - mass d)
    (fun d _ => (hc d).1.1)
    (fun d _ => ⟨sub_nonneg.mpr (hc d).1.2, sub_le_self _ (hc d).1.1⟩)
    (fun d _ => (sub_sub_cancel _ _).le)
  have hs : (∑ d, err d) = 2 * ∑ d, (1 - mass d) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [(hc d).2, mul_sub, mul_one]
  rw [hs]
  exact product_density_finish (by rw [hOverlap]; norm_num) (hp.trans (hHm.ge.trans hle))

theorem tensor_density_l1_le_sum {D : Type*} [Fintype D] [DecidableEq D]
    {X : D → Type*} [∀ d, MeasurableSpace (X d)] (μ : ∀ d, Measure (X d)) [∀ d, SigmaFinite (μ d)]
    (f g : ∀ d, X d → ℝ) (hf : ∀ d, Integrable (f d) (μ d)) (hg : ∀ d, Integrable (g d) (μ d))
    (hf0 : ∀ d x, 0 ≤ f d x) (hg0 : ∀ d x, 0 ≤ g d x)
    (hfmass : ∀ d, (∫ x, f d x ∂μ d) = 1) (hgmass : ∀ d, (∫ x, g d x ∂μ d) = 1) :
    (∫ x, |(∏ d, f d (x d)) - ∏ d, g d (x d)| ∂Measure.pi μ) ≤
      ∑ d, ∫ x, |f d x-g d x| ∂μ d := by
  refine density_common_lower_bound (Measure.pi μ)
    (fun x => ∏ d, f d (x d)) (fun x => ∏ d, g d (x d))
    (fun x => ∏ d, min (f d (x d)) (g d (x d)))
    (fun d => ∫ x, min (f d x) (g d x) ∂μ d)
    (fun d => ∫ x, |f d x - g d x| ∂μ d)
    (Integrable.fintype_prod_dep hf) (Integrable.fintype_prod_dep hg)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun x => Finset.prod_nonneg (fun d _ => le_min (hf0 d (x d)) (hg0 d (x d)))
  · exact fun x => Finset.prod_le_prod₀
      (fun d _ => le_min (hf0 d (x d)) (hg0 d (x d))) (fun _ _ => min_le_left _ _)
  · exact fun x => Finset.prod_le_prod₀
      (fun d _ => le_min (hf0 d (x d)) (hg0 d (x d))) (fun _ _ => min_le_right _ _)
  · rw [integral_fintype_prod_eq_prod]
    simp only [hfmass, Finset.prod_const_one]
  · rw [integral_fintype_prod_eq_prod]
    simp only [hgmass, Finset.prod_const_one]
  · exact integral_fintype_prod_eq_prod (μ := μ) (fun d x => min (f d x) (g d x))
  · exact fun d => measured_density_overlap (μ d) (f d) (g d) (hf d) (hg d)
      (hf0 d) (hg0 d) (hfmass d) (hgmass d)

theorem product_density_l1_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) (hg : ∀ i, Integrable (g i))
    (hf0 : ∀ i x, 0 ≤ f i x) (hg0 : ∀ i x, 0 ≤ g i x)
    (hfmass : ∀ i, (∫ x, f i x) = 1) (hgmass : ∀ i, (∫ x, g i x) = 1) :
    (∫ x : ι → ℝ, |(∏ i, f i (x i)) - ∏ i, g i (x i)|) ≤
      ∑ i, ∫ x, |f i x - g i x| := by
  exact tensor_density_l1_le_sum (X := fun _ : ι => ℝ)
    (fun _ : ι => (volume : Measure ℝ)) f g hf hg hf0 hg0 hfmass hgmass

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def realDensityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) : Measure X := μ.withDensity (fun x => ENNReal.ofReal (f x))

theorem realDensityMeasure_apply {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) {s : Set X} (hs : MeasurableSet s) :
    realDensityMeasure μ f s = ENNReal.ofReal (∫ x in s, f x ∂μ) := by
  rw [realDensityMeasure, withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Filter.Eventually.of_forall hf0)).symm

theorem realDensityMeasure_probability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1) :
    IsProbabilityMeasure (realDensityMeasure μ f) := by
  constructor
  rw [realDensityMeasure_apply μ f hf hf0 MeasurableSet.univ, Measure.restrict_univ,
    hmass, ENNReal.ofReal_one]

theorem binaryDensity_measure {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (f : X → ℝ) (g : Y → ℝ) (hf : Measurable f) (hg : Measurable g) (hf0 : ∀ x, 0 ≤ f x) :
    (realDensityMeasure μ f).prod (realDensityMeasure ν g) =
      realDensityMeasure (μ.prod ν) (binaryDensity f g) := by
  unfold realDensityMeasure
  rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal]
  congr 1
  funext p
  exact (ENNReal.ofReal_mul (hf0 p.1)).symm

theorem independentCoordinateDensity_measure {ι : Type*} [Fintype ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (hmass : ∀ i, (∫ x, f i x) = 1) :
    Measure.pi (fun i => realDensityMeasure volume (f i)) =
      realDensityMeasure volume (independentCoordinateDensity f) := by
  let : ∀ i, IsProbabilityMeasure (realDensityMeasure volume (f i)) :=
    fun i => realDensityMeasure_probability volume (f i) (hf i) (hf0 i) (hmass i)
  apply Measure.pi_eq
  intro s hs
  have hprod0 (x : ι → ℝ) : 0 ≤ independentCoordinateDensity f x :=
    Finset.prod_nonneg (fun i _ => hf0 i (x i))
  rw [realDensityMeasure_apply volume _ (independentCoordinateDensity_integrable f hf) hprod0
    (MeasurableSet.univ_pi hs)]
  have hint : (∫ x in Set.univ.pi s, independentCoordinateDensity f x) =
      ∏ i, ∫ x in s i, f i x := by
    change (∫ x, (∏ i, f i (x i)) ∂(Measure.pi (fun _ : ι => (volume : Measure ℝ))).restrict
      (Set.univ.pi s)) = _
    rw [Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (fun i x => f i x)
  rw [hint, ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (hf0 i))]
  apply Finset.prod_congr rfl
  intro i _
  exact (realDensityMeasure_apply volume (f i) (hf i) (hf0 i) (hs i)).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem independentCoordinateDensity_translation_l1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) (hf0 : ∀ i x, 0 ≤ f i x)
    (hfmass : ∀ i, (∫ x, f i x) = 1) (D : ι → ℝ≥0)
    (hmove : ∀ i a b, (∫ x, |f i (x + a) - f i (x + b)|) ≤ D i * |a - b|)
    (a b : ι → ℝ) :
    (∫ x, |independentCoordinateDensity f (x + a) - independentCoordinateDensity f (x + b)|) ≤
      (∑ i, (D i : ℝ)) * dist a b := by
  have hi (c : ι → ℝ) (i : ι) : Integrable (fun x => f i (x + c i)) :=
    (hf i).comp_add_right (c i)
  have hmass (c : ι → ℝ) (i : ι) : (∫ x, f i (x + c i)) = 1 := by
    rw [integral_add_right_eq_self, hfmass]
  have h := product_density_l1_le_sum (fun i x => f i (x + a i)) (fun i x => f i (x + b i))
    (hi a) (hi b) (fun i x => hf0 i _) (fun i x => hf0 i _) (hmass a) (hmass b)
  apply h.trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply (hmove i (a i) (b i)).trans
  apply mul_le_mul_of_nonneg_left _ (D i).coe_nonneg
  simpa only [Real.dist_eq] using dist_le_pi_dist a b i

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem continuousDensity_eq_of_measure_eq {I : Type*} [Fintype I]
    {f g : (I → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (he : realDensityMeasure volume f = realDensityMeasure volume g) : f = g := by
  have hae := (withDensity_eq_iff_of_sigmaFinite
    hf.measurable.ennreal_ofReal.aemeasurable hg.measurable.ennreal_ofReal.aemeasurable).mp he
  apply (hf.ae_eq_iff_eq volume hg).mp
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hf0 x) (hg0 x)).mp hx

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ENNReal

theorem sampledWeightMass_zero_off (ψ : ℝ → ℝ) {a S R : ℝ} (hS : 0 < S)
    (hsupport : ∀ x, R < |x| → ψ x = 0) (k : ℤ) (hk : k ∉ sampledWeightIndices a S R) :
    sampledWeightMass ψ a S R k = 0 := by
  rw [sampledWeightMass, sampledWeight_zero_off_indices ψ hS hsupport k hk, zero_div]

noncomputable def sampledWeightPMF (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    (a S R : ℝ) (hS : 0 < S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hZ : sampledWeightSum ψ a S R ≠ 0) : PMF ℤ :=
  PMF.ofFinset (fun k => ENNReal.ofReal (sampledWeightMass ψ a S R k))
    (sampledWeightIndices a S R)
    (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sampledWeightMass_nonneg ψ hψ a S R k),
        sampledWeightMass_sum ψ a S R hZ, ENNReal.ofReal_one])
    (fun k hk => by rw [sampledWeightMass_zero_off ψ hS hsupport k hk, ENNReal.ofReal_zero])

theorem sampledWeightPMF_apply (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    (a S R : ℝ) (hS : 0 < S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hZ : sampledWeightSum ψ a S R ≠ 0) (k : ℤ) :
    (sampledWeightPMF ψ hψ a S R hS hsupport hZ k).toReal = sampledWeightMass ψ a S R k :=
  ENNReal.toReal_ofReal (sampledWeightMass_nonneg ψ hψ a S R k)

theorem sampledWeightPMF_singleton (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    (a S R : ℝ) (hS : 0 < S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hZ : sampledWeightSum ψ a S R ≠ 0) (k : ℤ) :
    (sampledWeightPMF ψ hψ a S R hS hsupport hZ).toMeasure.real {k} = sampledWeightMass ψ a S R k := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
  exact sampledWeightPMF_apply ψ hψ a S R hS hsupport hZ k

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem normalizedWeightHistogram_cell_integral (ψ : ℝ → ℝ) {a S R : ℝ} (hS : 0 < S)
    (hsupport : ∀ x, R < |x| → ψ x = 0) (k : ℤ) :
    (∫ x in latticeSamplingCell a S k, normalizedWeightHistogram ψ a S R x) =
      sampledWeightMass ψ a S R k := by
  rw [setIntegral_congr_fun (latticeSamplingCell_measurable a S k)
    (fun x hx => normalizedWeightHistogram_on_cell ψ hS hsupport k hx),
    setIntegral_const, latticeSamplingCell_volume hS, smul_eq_mul]
  field_simp

theorem normalizedWeightHistogram_probability (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    {a S R : ℝ} (hS : 0 < S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hZ : sampledWeightSum ψ a S R ≠ 0) :
    IsProbabilityMeasure (realDensityMeasure volume (normalizedWeightHistogram ψ a S R)) :=
  realDensityMeasure_probability volume _ (normalizedWeightHistogram_integrable ψ a S R)
    (normalizedWeightHistogram_nonneg ψ hψ hS hsupport)
    (normalizedWeightHistogram_integral ψ a R hS hZ)

theorem normalizedWeightHistogram_cell_mass (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    {a S R : ℝ} (hS : 0 < S) (hsupport : ∀ x, R < |x| → ψ x = 0) (k : ℤ) :
    realDensityMeasure volume (normalizedWeightHistogram ψ a S R) (latticeSamplingCell a S k) =
      ENNReal.ofReal (sampledWeightMass ψ a S R k) := by
  rw [realDensityMeasure_apply volume _ (normalizedWeightHistogram_integrable ψ a S R)
    (normalizedWeightHistogram_nonneg ψ hψ hS hsupport) (latticeSamplingCell_measurable a S k),
    normalizedWeightHistogram_cell_integral ψ hS hsupport]

theorem normalizedWeightHistogram_rounding_law (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x)
    {a S R : ℝ} (hS : 0 < S) (hsupport : ∀ x, R < |x| → ψ x = 0)
    (hZ : sampledWeightSum ψ a S R ≠ 0) :
    (realDensityMeasure volume (normalizedWeightHistogram ψ a S R)).map
      (fun x => ⌊a + S * x⌋) = (sampledWeightPMF ψ hψ a S R hS hsupport hZ).toMeasure := by
  apply Measure.ext_of_singleton
  intro k
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton k),
    PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
  have hc : (fun x : ℝ => ⌊a + S * x⌋) ⁻¹' {k} = latticeSamplingCell a S k := by
    ext x
    exact (latticeSamplingCell_iff hS k).symm
  rw [hc, normalizedWeightHistogram_cell_mass ψ hψ hS hsupport]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalImageIntersections
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in

theorem kernel_equations_of_transpose_kernel (A : Matrix ι κ ℚ)
    (v : Fin (Module.finrank ℚ (LinearMap.ker Aᵀ.mulVecLin)) → (ι → ℚ))
    (hli : LinearIndependent ℚ v)
    (hspan : Submodule.span ℚ (Set.range v) = LinearMap.ker Aᵀ.mulVecLin) :
    Function.Surjective (Matrix.mulVec v) ∧
      LinearMap.ker (Matrix.mulVecLin v) = LinearMap.range A.mulVecLin := by
  let D : Matrix (Fin (Module.finrank ℚ (LinearMap.ker Aᵀ.mulVecLin))) ι ℚ := v
  have hrows : LinearIndependent ℚ D.row := hli
  have hDA : D * A = 0 := by
    ext i j
    have hi : v i ∈ LinearMap.ker Aᵀ.mulVecLin := by
      rw [← hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hj := congrFun hi j
    change (∑ k, A k j * v i k) = 0 at hj
    change (∑ k, v i k * A k j) = 0
    simpa only [mul_comm] using hj
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.ker D.mulVecLin := by
    rintro y ⟨x, rfl⟩
    change D *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hDA, Matrix.zero_mulVec]
  have hdimD := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
  have hdimA := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
  change D.rank + Module.finrank ℚ (LinearMap.ker D.mulVecLin) =
    Module.finrank ℚ (ι → ℚ) at hdimD
  change Aᵀ.rank + Module.finrank ℚ (LinearMap.ker Aᵀ.mulVecLin) =
    Module.finrank ℚ (ι → ℚ) at hdimA
  rw [hrows.rank_matrix, Fintype.card_fin] at hdimD
  rw [Matrix.rank_transpose] at hdimA
  have heq : Module.finrank ℚ (LinearMap.range A.mulVecLin) =
      Module.finrank ℚ (LinearMap.ker D.mulVecLin) := by
    change A.rank = _
    omega
  exact ⟨mulVec_surjective_of_independent_rows D hrows,
    (Submodule.eq_of_le_of_finrank_eq hle heq).symm⟩

theorem exists_bounded_image_equations (A : Matrix ι κ ℚ) {H : ℕ}
    (hH : 1 ≤ H) (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ t : ℕ, t ≤ Fintype.card κ ∧ ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ D : Matrix (Fin d) ι ℚ, Function.Surjective D.mulVec ∧
        LinearMap.ker D.mulVecLin = LinearMap.range A.mulVecLin ∧
        ∀ i j, RationalHeightLE (D i j) (rationalKernelHeight t H) := by
  obtain ⟨t, ht, v, hli, hspan, hv⟩ := exists_bounded_rational_kernel_family Aᵀ hH
    (fun i j => hA j i)
  have hD := kernel_equations_of_transpose_kernel A v hli hspan
  refine ⟨t, ht, Module.finrank ℚ (LinearMap.ker Aᵀ.mulVecLin), ?_, v, hD.1, hD.2, hv⟩
  simpa only [Module.finrank_pi] using (LinearMap.ker Aᵀ.mulVecLin).finrank_le

theorem rationalKernelHeight_pos (t : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    0 < rationalKernelHeight t H := by
  have hsolve := rationalSolveHeight_pos t hH
  have hHpos : 0 < H := Nat.zero_lt_one.trans_le hH
  unfold rationalKernelHeight
  positivity

theorem exists_bounded_quotient_presentation (A : Matrix ι κ ℚ) {H : ℕ}
    (hH : 1 ≤ H) (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ t : ℕ, t ≤ Fintype.card κ ∧ ∃ d : ℕ, d ≤ Fintype.card ι ∧
      ∃ D : Matrix (Fin d) ι ℚ, ∃ S : Matrix ι (Fin d) ℚ,
        LinearMap.ker D.mulVecLin = LinearMap.range A.mulVecLin ∧ D * S = 1 ∧
        (∀ i j, RationalHeightLE (D i j) (rationalKernelHeight t H)) ∧
        ∀ i j, RationalHeightLE (S i j) (rationalSolveHeight d (rationalKernelHeight t H)) := by
  obtain ⟨t, ht, d, hd, D, hsurj, hker, hD⟩ := exists_bounded_image_equations A hH hA
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_section D hsurj
    (rationalKernelHeight_pos t hH) hD
  exact ⟨t, ht, d, hd, D, S, hker, hS, hD, by simpa only [Fintype.card_fin] using hSH⟩

section Coordinates

variable [DecidableEq κ]

noncomputable def rationalQuotientEquiv (D : Matrix ι κ ℚ)
    (K : Submodule ℚ (κ → ℚ)) (hker : LinearMap.ker D.mulVecLin = K)
    (hsurj : Function.Surjective D.mulVec) :
    ((κ → ℚ) ⧸ K) ≃ₗ[ℚ] (ι → ℚ) :=
  (Submodule.quotEquivOfEq K (LinearMap.ker D.mulVecLin) hker.symm).trans
    (D.mulVecLin.quotKerEquivOfSurjective hsurj)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem rationalQuotientEquiv_apply_mk (D : Matrix ι κ ℚ)
    (K : Submodule ℚ (κ → ℚ)) (hker : LinearMap.ker D.mulVecLin = K)
    (hsurj : Function.Surjective D.mulVec) (x : κ → ℚ) :
    rationalQuotientEquiv D K hker hsurj (Submodule.Quotient.mk x) = D *ᵥ x := by
  simp only [rationalQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact D.mulVecLin.quotKerEquivOfSurjective_apply_mk hsurj x

omit [DecidableEq κ] in

theorem rationalQuotientEquiv_symm_apply (D : Matrix ι κ ℚ)
    (K : Submodule ℚ (κ → ℚ)) (hker : LinearMap.ker D.mulVecLin = K)
    (hsurj : Function.Surjective D.mulVec) (S : Matrix κ ι ℚ) (hS : D * S = 1)
    (y : ι → ℚ) : (rationalQuotientEquiv D K hker hsurj).symm y =
      Submodule.Quotient.mk (S *ᵥ y) := by
  apply (rationalQuotientEquiv D K hker hsurj).injective
  rw [LinearEquiv.apply_symm_apply, rationalQuotientEquiv_apply_mk,
    Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]

end Coordinates

end Erdos3

end

section

namespace Erdos3

theorem rationalSolveHeight_mono {r s H : ℕ} (hH : 1 ≤ H) (hrs : r ≤ s) :
    rationalSolveHeight r H ≤ rationalSolveHeight s H := by
  unfold rationalSolveHeight
  apply Nat.mul_le_mul (Nat.factorial_le hrs)
  have he : r * r + r ≤ s * s + s := Nat.add_le_add (Nat.mul_le_mul hrs hrs) hrs
  have hbase := pow_le_pow_right₀ hH he
  calc
    _ ≤ (H ^ (s * s + s)) ^ r := pow_le_pow_left₀ (Nat.zero_le _) hbase r
    _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ hH) hrs

theorem rationalKernelHeight_mono {r s H : ℕ} (hH : 1 ≤ H) (hrs : r ≤ s) :
    rationalKernelHeight r H ≤ rationalKernelHeight s H := by
  unfold rationalKernelHeight
  apply Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hrs))
  have hbase := Nat.mul_le_mul_right H (rationalSolveHeight_mono hH hrs)
  have hpos : 1 ≤ rationalSolveHeight s H * H :=
    Nat.mul_pos (rationalSolveHeight_pos s hH) (Nat.zero_lt_one.trans_le hH)
  calc
    _ ≤ (rationalSolveHeight s H * H) ^ r := pow_le_pow_left₀ (Nat.zero_le _) hbase r
    _ ≤ _ := pow_le_pow_right₀ hpos hrs

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {η κ : Type*} [Fintype η] [Fintype κ] [DecidableEq κ]
variable {ρ : η → Type*} [∀ i, Fintype (ρ i)]

theorem exists_bounded_image_intersection_basis (A : ∀ i, Matrix κ (ρ i) ℚ)
    {H : ℕ} (hH : 1 ≤ H) (hA : ∀ i j k, RationalHeightLE (A i j k) H) :
    ∃ r : ℕ, r ≤ Fintype.card η * Fintype.card κ ∧
      ∃ b : Module.Basis (Fin (Module.finrank ℚ
          (⨅ i, LinearMap.range (A i).mulVecLin : Submodule ℚ (κ → ℚ))))
        ℚ (⨅ i, LinearMap.range (A i).mulVecLin : Submodule ℚ (κ → ℚ)),
        ∀ i j, RationalHeightLE ((b i : κ → ℚ) j)
          (rationalKernelHeight r (rationalKernelHeight (∑ i, Fintype.card (ρ i)) H)) := by
  classical
  choose t ht d hd D hsurj hker hD using
    (fun i => exists_bounded_image_equations (A i) hH (hA i))
  let M := ∑ i, Fintype.card (ρ i)
  let K := rationalKernelHeight M H
  have htM : ∀ i, t i ≤ M := by
    intro i
    exact (ht i).trans (Finset.single_le_sum (fun j _ => Nat.zero_le (Fintype.card (ρ j)))
      (Finset.mem_univ i))
  have hDK : ∀ i j k, RationalHeightLE (D i j k) K := by
    intro i j k
    exact (hD i j k).mono (rationalKernelHeight_mono hH (htM i))
  have hsub : (⨅ i, LinearMap.ker (D i).mulVecLin : Submodule ℚ (κ → ℚ)) =
      ⨅ i, LinearMap.range (A i).mulVecLin := iInf_congr hker
  rw [← hsub]
  obtain ⟨r, hr, b, hb⟩ := exists_bounded_rational_intersection_basis D
    (rationalKernelHeight_pos M hH) hDK
  refine ⟨r, ?_, b, hb⟩
  calc
    r ≤ ∑ i, d i := by simpa only [Fintype.card_fin] using hr
    _ ≤ ∑ _ : η, Fintype.card κ := Finset.sum_le_sum fun i _ => hd i
    _ = _ := by simp

theorem exists_image_intersection_basis_exp_height (A : ∀ i, Matrix κ (ρ i) ℚ)
    {H : ℕ} (hHpos : 1 ≤ H) (hA : ∀ i j k, RationalHeightLE (A i j k) H)
    {p : ℝ} (hp : 0 ≤ p) (hcount : (Fintype.card η : ℝ) ≤ p)
    (hdim : (Fintype.card κ : ℝ) ≤ p)
    (hcols : ((∑ i, Fintype.card (ρ i) : ℕ) : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ
        (⨅ i, LinearMap.range (A i).mulVecLin : Submodule ℚ (κ → ℚ))))
      ℚ (⨅ i, LinearMap.range (A i).mulVecLin : Submodule ℚ (κ → ℚ)), ∀ i j,
        ((((b i : κ → ℚ) j).num.natAbs) : ℝ) ≤ Real.exp ((p + 2) ^ 63) ∧
        ((((b i : κ → ℚ) j).den) : ℝ) ≤ Real.exp ((p + 2) ^ 63) := by
  obtain ⟨r, hr, b, hb⟩ := exists_bounded_image_intersection_basis A hHpos hA
  let M := ∑ i, Fintype.card (ρ i)
  have hK := rationalKernelHeight_le_budget M H hp hcols hH
  have hrp : (r : ℝ) ≤ (p + 2) ^ 7 := by
    calc
      (r : ℝ) ≤ (Fintype.card η : ℝ) * Fintype.card κ := by exact_mod_cast hr
      _ ≤ (p + 2) ^ 2 := by nlinarith [mul_le_mul hcount hdim (Nat.cast_nonneg _) hp]
      _ ≤ (p + 2) ^ 7 := pow_le_pow_right₀ (by linarith) (by decide)
  have hbudget : (rationalKernelHeight r (rationalKernelHeight M H) : ℝ) ≤
      Real.exp ((p + 2) ^ 63) := by
    have h := rationalKernelHeight_le_budget r (rationalKernelHeight M H)
      (by positivity : 0 ≤ (p + 2) ^ 7) hrp hK
    exact exponential_budget_comp hp (by positivity) 7 7 le_rfl h
  refine ⟨b, fun i j => ?_⟩
  constructor
  · exact (show ((((b i : κ → ℚ) j).num.natAbs) : ℝ) ≤
      rationalKernelHeight r (rationalKernelHeight M H) from
      by exact_mod_cast (hb i j).1).trans hbudget
  · exact (show ((((b i : κ → ℚ) j).den) : ℝ) ≤
      rationalKernelHeight r (rationalKernelHeight M H) from
      by exact_mod_cast (hb i j).2).trans hbudget

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxWindowAveraging
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def boxProbabilityWindow (ℓ x t : ι → ℝ) : ℝ :=
  ∏ i, normalizedIntervalWindow (ℓ i) (x i) (t i)

noncomputable def boxWindowTranslationBound (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) : ℝ≥0 :=
  ⟨∑ i, 2 / ℓ i, Finset.sum_nonneg (fun i _ => div_nonneg (by norm_num) (hℓ i).le)⟩

theorem boxProbabilityWindow_nonneg (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) (x t : ι → ℝ) :
    0 ≤ boxProbabilityWindow ℓ x t :=
  Finset.prod_nonneg (fun i _ => normalizedIntervalWindow_nonneg (hℓ i) _ _)

theorem boxProbabilityWindow_integrable (ℓ x : ι → ℝ) :
    Integrable (boxProbabilityWindow ℓ x) :=
  Integrable.fintype_prod (fun i => normalizedIntervalWindow_integrable (ℓ i) (x i))

theorem boxProbabilityWindow_measurable (ℓ x : ι → ℝ) : Measurable (boxProbabilityWindow ℓ x) := by
  apply Finset.measurable_prod
  intro i _
  exact (normalizedIntervalWindow_measurable _ _).comp (measurable_pi_apply i)

theorem boxProbabilityWindow_mass (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) (x : ι → ℝ) :
    (∫ t, boxProbabilityWindow ℓ x t) = 1 := by
  unfold boxProbabilityWindow
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [normalizedIntervalWindow_mass (hℓ _), Finset.prod_const_one]

theorem boxProbabilityWindow_cap (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) (x t : ι → ℝ) :
    boxProbabilityWindow ℓ x t ≤ ∏ i, 1 / ℓ i :=
  Finset.prod_le_prod₀ (fun i _ => normalizedIntervalWindow_nonneg (hℓ i) _ _)
    (fun i _ => normalizedIntervalWindow_le (hℓ i) _ _)

theorem boxProbabilityWindow_translation_le [DecidableEq ι]
    (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i) (x y : ι → ℝ) :
    (∫ t, |boxProbabilityWindow ℓ x t - boxProbabilityWindow ℓ y t|) ≤
      (boxWindowTranslationBound ℓ hℓ : ℝ) * dist x y := by
  have h := product_density_l1_le_sum
    (fun i => normalizedIntervalWindow (ℓ i) (x i)) (fun i => normalizedIntervalWindow (ℓ i) (y i))
    (fun i => normalizedIntervalWindow_integrable _ _) (fun i => normalizedIntervalWindow_integrable _ _)
    (fun i => normalizedIntervalWindow_nonneg (hℓ i) _) (fun i => normalizedIntervalWindow_nonneg (hℓ i) _)
    (fun i => normalizedIntervalWindow_mass (hℓ i) _) (fun i => normalizedIntervalWindow_mass (hℓ i) _)
  apply h.trans
  change (∑ i, ∫ t, |normalizedIntervalWindow (ℓ i) (x i) t - normalizedIntervalWindow (ℓ i) (y i) t|) ≤
    (∑ i, 2 / ℓ i) * dist x y
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  apply (normalizedIntervalWindow_translation_le (hℓ i) (x i) (y i)).trans
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (hℓ i).le)
  simpa only [Real.dist_eq] using dist_le_pi_dist x y i

theorem boxAverage_lipschitz [DecidableEq ι] (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (g : (ι → ℝ) → ℝ) (C : ℝ≥0) (hg : AEStronglyMeasurable g volume)
    (hbound : ∀ t, ‖g t‖ ≤ C) :
    LipschitzWith (C * boxWindowTranslationBound ℓ hℓ)
      (kernelAverage volume (boxProbabilityWindow ℓ) g) :=
  kernelAverage_lipschitz volume (boxProbabilityWindow ℓ) g C (boxWindowTranslationBound ℓ hℓ)
    (boxProbabilityWindow_integrable ℓ) hg hbound (boxProbabilityWindow_translation_le ℓ hℓ)

theorem boxAverage_mem_Icc (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (g : (ι → ℝ) → ℝ) {C : ℝ} (hg : AEStronglyMeasurable g volume)
    (hbound : ∀ t, g t ∈ Set.Icc (0 : ℝ) C) (x : ι → ℝ) :
    kernelAverage volume (boxProbabilityWindow ℓ) g x ∈ Set.Icc (0 : ℝ) C :=
  ⟨kernelAverage_nonneg volume _ g (boxProbabilityWindow_nonneg ℓ hℓ) (fun t => (hbound t).1) x,
    kernelAverage_cap volume _ g (boxProbabilityWindow_integrable ℓ) (boxProbabilityWindow_nonneg ℓ hℓ)
      (boxProbabilityWindow_mass ℓ hℓ) hg hbound x⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.RationalSpanGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι κ : Type*}

def IntegralVector (x : ι → ℚ) : Prop := ∃ z : ι → ℤ, ∀ i, x i = (z i : ℚ)

theorem IntegralVector.nat_smul {x : ι → ℚ} (hx : IntegralVector x) (n : ℕ) :
    IntegralVector ((n : ℚ) • x) := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨fun i => (n : ℤ) * z i, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, hz, Int.cast_mul, Int.cast_natCast]

def scaledIntegerGrid (L : ℕ) : Set (ι → ℚ) :=
  {x | ∃ z : ι → ℤ, x = (L : ℚ) • (fun i => (z i : ℚ))}

def denominatorGrid (L : ℕ) : Set (ι → ℚ) :=
  {x | IntegralVector ((L : ℚ) • x)}

theorem mem_denominatorGrid_iff (L : ℕ) (hL : 0 < L) (x : ι → ℚ) :
    x ∈ denominatorGrid L ↔ ∃ z : ι → ℤ, ∀ i, x i = (z i : ℚ) / L := by
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL.ne'
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, fun i => ?_⟩
    apply (eq_div_iff hLq).mpr
    simpa only [Pi.smul_apply, smul_eq_mul, mul_comm] using hz i
  · rintro ⟨z, hz⟩
    refine ⟨z, fun i => ?_⟩
    change (L : ℚ) * x i = (z i : ℚ)
    rw [hz i, mul_div_cancel₀ _ hLq]

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def matrixDenominator (A : Matrix ι κ ℚ) : ℕ :=
  arrayDenominator (fun ij : ι × κ => A ij.1 ij.2)

def clearedMatrix (A : Matrix ι κ ℚ) : Matrix ι κ ℤ :=
  fun i j => clearedArray (fun ij : ι × κ => A ij.1 ij.2) (i, j)

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrixDenominator_pos (A : Matrix ι κ ℚ) : 0 < matrixDenominator A :=
  arrayDenominator_pos _

omit [DecidableEq ι] [DecidableEq κ] in
theorem matrixDenominator_le (A : Matrix ι κ ℚ) {H : ℕ}
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    matrixDenominator A ≤ H ^ (Fintype.card ι * Fintype.card κ) := by
  simpa only [matrixDenominator, Fintype.card_prod] using
    arrayDenominator_le (fun ij : ι × κ => A ij.1 ij.2) (fun ij => (hA ij.1 ij.2).2)

theorem clearedMatrix_cast (A : Matrix ι κ ℚ) :
    (clearedMatrix A).map (Int.castRingHom ℚ) = (matrixDenominator A : ℚ) • A := by
  ext i j
  exact clearedArray_cast (fun ij : ι × κ => A ij.1 ij.2) (i, j)

theorem integralVector_denominator_mulVec (A : Matrix ι κ ℚ) (x : κ → ℚ)
    (hx : IntegralVector x) :
    IntegralVector ((matrixDenominator A : ℚ) • (A *ᵥ x)) := by
  obtain ⟨z, hz⟩ := hx
  have hx_eq : x = fun i => (z i : ℚ) := funext hz
  refine ⟨(clearedMatrix A) *ᵥ z, fun i => ?_⟩
  rw [← Matrix.smul_mulVec, ← clearedMatrix_cast, hx_eq]
  exact ((Int.castRingHom ℚ).map_mulVec (clearedMatrix A) z i).symm

theorem exists_bounded_rational_left_inverse (B : Matrix ι κ ℚ)
    (hli : LinearIndependent ℚ B.col) {H : ℕ} (hH : 1 ≤ H)
    (hB : ∀ i j, RationalHeightLE (B i j) H) :
    ∃ C : Matrix κ ι ℚ, C * B = 1 ∧
      ∀ i j, RationalHeightLE (C i j) (rationalSolveHeight (Fintype.card κ) H) := by
  have hsurj : Function.Surjective Bᵀ.mulVec :=
    mulVec_surjective_of_independent_rows Bᵀ hli
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_section Bᵀ hsurj hH (fun i j => hB j i)
  refine ⟨Sᵀ, ?_, fun i j => hSH j i⟩
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] using
    congrArg Matrix.transpose hS

theorem rational_embedding_grid_bounds (B : Matrix ι κ ℚ) (C : Matrix κ ι ℚ)
    (hCB : C * B = 1) :
    scaledIntegerGrid (matrixDenominator B * matrixDenominator C) ⊆
      {x | IntegralVector (B *ᵥ x)} ∧
    {x | IntegralVector (B *ᵥ x)} ⊆
      denominatorGrid (matrixDenominator B * matrixDenominator C) := by
  constructor
  · rintro x ⟨z, rfl⟩
    have hz : IntegralVector (fun i => (z i : ℚ)) := ⟨z, fun _ => rfl⟩
    have h := (integralVector_denominator_mulVec B _ hz).nat_smul (matrixDenominator C)
    simpa only [Set.mem_ofPred_eq, Matrix.mulVec_smul, smul_smul, Nat.cast_mul, mul_comm] using h
  · intro x hx
    have h := (integralVector_denominator_mulVec C (B *ᵥ x) hx).nat_smul (matrixDenominator B)
    rw [Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec] at h
    simpa only [denominatorGrid, Set.mem_ofPred_eq, smul_smul, Nat.cast_mul] using h

theorem exists_bounded_subspace_grid (B : Matrix ι κ ℚ)
    (hli : LinearIndependent ℚ B.col) {H : ℕ} (hH : 1 ≤ H)
    (hB : ∀ i j, RationalHeightLE (B i j) H) :
    ∃ L : ℕ, 0 < L ∧
      L ≤ H ^ (Fintype.card ι * Fintype.card κ) *
        rationalSolveHeight (Fintype.card κ) H ^ (Fintype.card κ * Fintype.card ι) ∧
      scaledIntegerGrid L ⊆ {x | IntegralVector (B *ᵥ x)} ∧
      {x | IntegralVector (B *ᵥ x)} ⊆ denominatorGrid L := by
  obtain ⟨C, hCB, hC⟩ := exists_bounded_rational_left_inverse B hli hH hB
  exact ⟨matrixDenominator B * matrixDenominator C,
    Nat.mul_pos (matrixDenominator_pos B) (matrixDenominator_pos C),
    Nat.mul_le_mul (matrixDenominator_le B hB) (matrixDenominator_le C hC),
    rational_embedding_grid_bounds B C hCB⟩

def integerGridImage (D : Matrix κ ι ℚ) : Set (κ → ℚ) :=
  {x | ∃ z : ι → ℤ, x = D *ᵥ (fun i => (z i : ℚ))}

theorem rational_quotient_grid_bounds (D : Matrix κ ι ℚ) (S : Matrix ι κ ℚ)
    (hDS : D * S = 1) :
    scaledIntegerGrid (matrixDenominator D * matrixDenominator S) ⊆ integerGridImage D ∧
      integerGridImage D ⊆ denominatorGrid (matrixDenominator D * matrixDenominator S) := by
  constructor
  · intro x hx
    have hxS : IntegralVector (S *ᵥ x) :=
      (rational_embedding_grid_bounds S D hDS).1 (by simpa only [Nat.mul_comm] using hx)
    obtain ⟨z, hz⟩ := hxS
    refine ⟨z, ?_⟩
    rw [← funext hz, Matrix.mulVec_mulVec, hDS, Matrix.one_mulVec]
  · rintro x ⟨z, rfl⟩
    have hz : IntegralVector (fun i => (z i : ℚ)) := ⟨z, fun _ => rfl⟩
    have h := (integralVector_denominator_mulVec D _ hz).nat_smul (matrixDenominator S)
    simpa only [denominatorGrid, Set.mem_ofPred_eq, smul_smul, Nat.cast_mul, mul_comm] using h

theorem exists_bounded_quotient_grid (D : Matrix κ ι ℚ)
    (hsurj : Function.Surjective D.mulVec) {H : ℕ} (hH : 1 ≤ H)
    (hD : ∀ i j, RationalHeightLE (D i j) H) :
    ∃ L : ℕ, 0 < L ∧
      L ≤ H ^ (Fintype.card κ * Fintype.card ι) *
        rationalSolveHeight (Fintype.card κ) H ^ (Fintype.card ι * Fintype.card κ) ∧
      scaledIntegerGrid L ⊆ integerGridImage D ∧ integerGridImage D ⊆ denominatorGrid L := by
  obtain ⟨S, hDS, hS⟩ := exists_bounded_rational_section D hsurj hH hD
  exact ⟨matrixDenominator D * matrixDenominator S,
    Nat.mul_pos (matrixDenominator_pos D) (matrixDenominator_pos S),
    Nat.mul_le_mul (matrixDenominator_le D hD) (matrixDenominator_le S hS),
    rational_quotient_grid_bounds D S hDS⟩

end Erdos3

end

section

namespace Erdos3

theorem rational_grid_height_le_exp (n d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ((H ^ (n * d) * rationalSolveHeight d H ^ (d * n) : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 8) := by
  have hsolve := rationalSolveHeight_le_budget d H hp hd hH
  have hA := pow_le_pow_left₀ (Nat.cast_nonneg H) hH (n * d)
  have hC := pow_le_pow_left₀ (Nat.cast_nonneg (rationalSolveHeight d H)) hsolve (d * n)
  rw [← Real.exp_nat_mul] at hA hC
  have hlog : p + (p + 2) ^ 5 ≤ (p + 2) ^ 6 := by
    have hp5 := le_power_budget hp (by decide : 1 ≤ 5)
    calc
      _ ≤ 2 * (p + 2) ^ 5 := by linarith
      _ ≤ (p + 2) * (p + 2) ^ 5 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  push_cast
  calc
    _ ≤ Real.exp ((n * d : ℕ) * p) * Real.exp ((d * n : ℕ) * (p + 2) ^ 5) :=
      mul_le_mul hA hC (by positivity) (by positivity)
    _ = Real.exp ((n : ℝ) * d * (p + (p + 2) ^ 5)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ Real.exp ((p + 2) ^ 2 * (p + 2) ^ 6) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul _ hlog (by positivity) (by positivity)
      calc
        (n : ℝ) * d ≤ (p + 2) * (p + 2) := by gcongr <;> linarith
        _ = (p + 2) ^ 2 := by ring
    _ = _ := by rw [← pow_add]

theorem exists_subspace_grid_exp_bound {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (B : Matrix ι κ ℚ) (hli : LinearIndependent ℚ B.col)
    {H : ℕ} (hHpos : 1 ≤ H) (hB : ∀ i j, RationalHeightLE (B i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hd : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ Real.exp ((p + 2) ^ 8) ∧
      scaledIntegerGrid L ⊆ {x | IntegralVector (B.mulVec x)} ∧
      {x | IntegralVector (B.mulVec x)} ⊆ denominatorGrid L := by
  obtain ⟨L, hL, hbound, hinner, houter⟩ := exists_bounded_subspace_grid B hli hHpos hB
  refine ⟨L, hL, ?_, hinner, houter⟩
  exact (show (L : ℝ) ≤
    ((H ^ (Fintype.card ι * Fintype.card κ) *
      rationalSolveHeight (Fintype.card κ) H ^ (Fintype.card κ * Fintype.card ι) : ℕ) : ℝ) from
    by exact_mod_cast hbound).trans (rational_grid_height_le_exp _ _ _ hp hn hd hH)

theorem exists_quotient_grid_exp_bound {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (D : Matrix κ ι ℚ) (hsurj : Function.Surjective D.mulVec)
    {H : ℕ} (hHpos : 1 ≤ H) (hD : ∀ i j, RationalHeightLE (D i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hd : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ Real.exp ((p + 2) ^ 8) ∧
      scaledIntegerGrid L ⊆ integerGridImage D ∧ integerGridImage D ⊆ denominatorGrid L := by
  obtain ⟨L, hL, hbound, hinner, houter⟩ := exists_bounded_quotient_grid D hsurj hHpos hD
  refine ⟨L, hL, ?_, hinner, houter⟩
  have hcost := rational_grid_height_le_exp (Fintype.card ι) (Fintype.card κ) H hp hn hd hH
  have hbound' : (L : ℝ) ≤
      ((H ^ (Fintype.card ι * Fintype.card κ) *
        rationalSolveHeight (Fintype.card κ) H ^ (Fintype.card κ * Fintype.card ι) : ℕ) : ℝ) := by
    exact_mod_cast (by simpa only [Nat.mul_comm] using hbound)
  exact hbound'.trans hcost

end Erdos3

end

section

namespace Erdos3

theorem finite_card_rational_grid_box {ι : Type*} [Fintype ι]
    (S : Set (ι → ℚ)) (l N : ℕ) (hl : 0 < l) {B : ℝ}
    (hgrid : S ⊆ denominatorGrid l)
    (hbound : ∀ x ∈ S, ∀ i, |(x i : ℝ)| ≤ B)
    (hN : (l : ℝ) * B ≤ N) :
    S.Finite ∧ S.ncard ≤ (2 * N + 1) ^ Fintype.card ι := by
  classical
  let z : S → ι → ℤ := fun x => Classical.choose (hgrid x.property)
  have hz (x : S) (i : ι) : (l : ℚ) * x.val i = (z x i : ℚ) :=
    Classical.choose_spec (hgrid x.property) i
  have hzi (x : S) (i : ι) : z x i ∈ Set.Icc (-(N : ℤ)) N := by
    have heq : (l : ℝ) * (x.val i : ℝ) = (z x i : ℝ) := by exact_mod_cast hz x i
    have hb : |(z x i : ℝ)| ≤ (N : ℝ) := by
      rw [← heq, abs_mul, abs_of_nonneg (Nat.cast_nonneg l)]
      exact (mul_le_mul_of_nonneg_left (hbound x x.property i) (Nat.cast_nonneg l)).trans hN
    apply abs_le.mp
    exact_mod_cast hb
  let f : S → (ι → Set.Icc (-(N : ℤ)) N) := fun x i => ⟨z x i, hzi x i⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    have hi : z x i = z y i := congrArg Subtype.val (congrFun hxy i)
    apply mul_left_cancel₀ (show (l : ℚ) ≠ 0 by exact_mod_cast hl.ne')
    rw [hz, hz, hi]
  let : Finite S := Finite.of_injective f hf
  have hcardI : Fintype.card (Set.Icc (-(N : ℤ)) N) = 2 * N + 1 := by
    have h := Int.card_fintype_Icc_of_le (-(N : ℤ)) N (show -(N : ℤ) ≤ N + 1 by omega)
    omega
  refine ⟨Set.toFinite S, ?_⟩
  have hc := Nat.card_le_card_of_injective f hf
  simpa only [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun, hcardI] using hc

end Erdos3

end

section

namespace Erdos3

theorem scaledIntegerGrid_subset_of_dvd {ι : Type*} {l m : ℕ} (h : l ∣ m) :
    (scaledIntegerGrid m : Set (ι → ℚ)) ⊆ scaledIntegerGrid l := by
  obtain ⟨k, rfl⟩ := h
  rintro x ⟨z, rfl⟩
  refine ⟨fun i => (k : ℤ) * z i, ?_⟩
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  ring

theorem denominatorGrid_subset_of_dvd {ι : Type*} {l m : ℕ} (h : l ∣ m) :
    (denominatorGrid l : Set (ι → ℚ)) ⊆ denominatorGrid m := by
  obtain ⟨k, rfl⟩ := h
  intro x hx
  have hmul := IntegralVector.nat_smul hx k
  change IntegralVector (((l * k : ℕ) : ℚ) • x)
  simpa only [smul_smul, Nat.cast_mul, mul_comm] using hmul

end Erdos3

end

section

namespace Erdos3

open Topology

variable {ι : Type*}

def realIntegerGrid : Set (ι → ℝ) := Set.range (fun z : ι → ℤ => fun i => (z i : ℝ))

def realDenominatorGrid (l : ℕ) : Set (ι → ℝ) :=
  (fun x : ι → ℝ => (l : ℝ) • x) ⁻¹' realIntegerGrid

theorem isClosedEmbedding_integerVectors :
    IsClosedEmbedding (fun z : ι → ℤ => fun i => (z i : ℝ)) :=
  IsClosedEmbedding.piMap (fun _ => Real.isClosedEmbedding_intCast)

theorem isClosed_realIntegerGrid : IsClosed (realIntegerGrid : Set (ι → ℝ)) :=
  isClosedEmbedding_integerVectors.isClosed_range

theorem isClosed_realDenominatorGrid (l : ℕ) :
    IsClosed (realDenominatorGrid l : Set (ι → ℝ)) :=
  isClosed_realIntegerGrid.preimage (continuous_const_smul (l : ℝ))

theorem real_cast_mem_denominatorGrid_iff (l : ℕ) (x : ι → ℚ) :
    (fun i => (x i : ℝ)) ∈ realDenominatorGrid l ↔ x ∈ denominatorGrid l := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, fun i => ?_⟩
    have hi := (congrFun hz i).symm
    change (l : ℝ) * (x i : ℝ) = (z i : ℝ) at hi
    change (l : ℚ) * x i = (z i : ℚ)
    exact_mod_cast hi
  · rintro ⟨z, hz⟩
    refine ⟨z, funext (fun i => ?_)⟩
    have hi := hz i
    change (l : ℚ) * x i = (z i : ℚ) at hi
    change (z i : ℝ) = (l : ℝ) * (x i : ℝ)
    exact_mod_cast hi.symm

variable [Finite ι]

theorem isDiscrete_realIntegerGrid : IsDiscrete (realIntegerGrid : Set (ι → ℝ)) :=
  isClosedEmbedding_integerVectors.isEmbedding.isInducing.isDiscrete_range

theorem isDiscrete_realDenominatorGrid (l : ℕ) (hl : 0 < l) :
    IsDiscrete (realDenominatorGrid l : Set (ι → ℝ)) := by
  apply isDiscrete_realIntegerGrid.preimage (continuous_const_smul (l : ℝ)).continuousOn
  exact (Homeomorph.smulOfNeZero (α := ι → ℝ) (l : ℝ) (by exact_mod_cast hl.ne')).injective

theorem closed_discrete_of_real_grid {S : Set (ι → ℝ)} (l : ℕ) (hl : 0 < l)
    (hS : S ⊆ realDenominatorGrid l) : IsClosed S ∧ IsDiscrete S :=
  ⟨isClosed_of_subset_discrete_closed hS (isDiscrete_realDenominatorGrid l hl)
    (isClosed_realDenominatorGrid l), (isDiscrete_realDenominatorGrid l hl).mono hS⟩

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem scaled_grid_mulVec (B : Matrix ι κ ℚ) (l : ℕ) (x : κ → ℚ)
    (hx : IntegralVector (B *ᵥ x)) : B *ᵥ ((l : ℚ) • x) ∈ scaledIntegerGrid l := by
  obtain ⟨z, hz⟩ := hx
  exact ⟨z, by rw [Matrix.mulVec_smul, funext hz]⟩

theorem rational_preimage_grid_transport (B : Matrix ι κ ℚ) (C : Matrix κ ι ℚ)
    (hCB : C * B = 1) (l : ℕ) (Γ : Set (ι → ℚ))
    (hinner : scaledIntegerGrid l ⊆ Γ) (houter : Γ ⊆ denominatorGrid l) :
    scaledIntegerGrid (l * (matrixDenominator B * matrixDenominator C)) ⊆ B.mulVec ⁻¹' Γ ∧
      B.mulVec ⁻¹' Γ ⊆ denominatorGrid (l * (matrixDenominator B * matrixDenominator C)) := by
  constructor
  · rintro x ⟨z, rfl⟩
    apply hinner
    have hz : ((matrixDenominator B * matrixDenominator C : ℕ) : ℚ) •
        (fun i => (z i : ℚ)) ∈ scaledIntegerGrid (matrixDenominator B * matrixDenominator C) :=
      ⟨z, rfl⟩
    have h := scaled_grid_mulVec B l _ ((rational_embedding_grid_bounds B C hCB).1 hz)
    simpa only [smul_smul, Nat.cast_mul] using h
  · intro x hx
    have h := (integralVector_denominator_mulVec C ((l : ℚ) • (B *ᵥ x)) (houter hx)).nat_smul
      (matrixDenominator B)
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCB, Matrix.one_mulVec] at h
    simpa only [denominatorGrid, Set.mem_ofPred_eq, smul_smul, Nat.cast_mul,
      mul_assoc, mul_left_comm, mul_comm] using h

theorem rational_image_grid_transport (D : Matrix κ ι ℚ) (S : Matrix ι κ ℚ)
    (hDS : D * S = 1) (l : ℕ) (Γ : Set (ι → ℚ))
    (hinner : scaledIntegerGrid l ⊆ Γ) (houter : Γ ⊆ denominatorGrid l) :
    scaledIntegerGrid (l * (matrixDenominator D * matrixDenominator S)) ⊆ D.mulVec '' Γ ∧
      D.mulVec '' Γ ⊆ denominatorGrid (l * (matrixDenominator D * matrixDenominator S)) := by
  constructor
  · intro y hy
    have hS := (rational_preimage_grid_transport S D hDS l Γ hinner houter).1
      (by simpa only [Nat.mul_comm] using hy)
    refine ⟨S *ᵥ y, hS, ?_⟩
    rw [Matrix.mulVec_mulVec, hDS, Matrix.one_mulVec]
  · rintro y ⟨x, hx, rfl⟩
    have h := (integralVector_denominator_mulVec D ((l : ℚ) • x) (houter hx)).nat_smul
      (matrixDenominator S)
    rw [Matrix.mulVec_smul] at h
    simpa only [denominatorGrid, Set.mem_ofPred_eq, smul_smul, Nat.cast_mul,
      mul_assoc, mul_left_comm, mul_comm] using h

theorem grid_allowance_mul_le_exp {p : ℝ} (hp : 0 ≤ p) {l K : ℕ}
    (hl : (l : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp ((p + 2) ^ 8)) :
    ((l * K : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 9) := by
  calc
    _ ≤ Real.exp p * Real.exp ((p + 2) ^ 8) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hl hK (Nat.cast_nonneg _) (by positivity)
    _ = Real.exp (p + (p + 2) ^ 8) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((p + 2) ^ 9) := by
      apply Real.exp_le_exp.mpr
      have hp8 := le_power_budget hp (by decide : 1 ≤ 8)
      calc
        _ ≤ 2 * (p + 2) ^ 8 := by linarith
        _ ≤ (p + 2) * (p + 2) ^ 8 :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring

theorem exists_preimage_grid_exp_bound (B : Matrix ι κ ℚ)
    (hli : LinearIndependent ℚ B.col) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hB : ∀ i j, RationalHeightLE (B i j) H) (Γ : Set (ι → ℚ))
    (hinner : scaledIntegerGrid l ⊆ Γ) (houter : Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hd : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid L ⊆ B.mulVec ⁻¹' Γ ∧ B.mulVec ⁻¹' Γ ⊆ denominatorGrid L := by
  obtain ⟨C, hCB, hC⟩ := exists_bounded_rational_left_inverse B hli hHpos hB
  have hK : ((matrixDenominator B * matrixDenominator C : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 8) := by
    have hc := Nat.mul_le_mul (matrixDenominator_le B hB) (matrixDenominator_le C hC)
    exact (show ((matrixDenominator B * matrixDenominator C : ℕ) : ℝ) ≤
      ((H ^ (Fintype.card ι * Fintype.card κ) *
        rationalSolveHeight (Fintype.card κ) H ^ (Fintype.card κ * Fintype.card ι) : ℕ) : ℝ) from
      by exact_mod_cast hc).trans (rational_grid_height_le_exp _ _ _ hp hn hd hH)
  exact ⟨l * (matrixDenominator B * matrixDenominator C),
    Nat.mul_pos hlpos (Nat.mul_pos (matrixDenominator_pos B) (matrixDenominator_pos C)),
    grid_allowance_mul_le_exp hp hl hK, rational_preimage_grid_transport B C hCB l Γ hinner houter⟩

theorem exists_image_grid_exp_bound (D : Matrix κ ι ℚ)
    (hsurj : Function.Surjective D.mulVec) {H l : ℕ} (hHpos : 1 ≤ H) (hlpos : 0 < l)
    (hD : ∀ i j, RationalHeightLE (D i j) H) (Γ : Set (ι → ℚ))
    (hinner : scaledIntegerGrid l ⊆ Γ) (houter : Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hn : (Fintype.card ι : ℝ) ≤ p)
    (hd : (Fintype.card κ : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p)
    (hl : (l : ℝ) ≤ Real.exp p) :
    ∃ L : ℕ, 0 < L ∧ (L : ℝ) ≤ Real.exp ((p + 2) ^ 9) ∧
      scaledIntegerGrid L ⊆ D.mulVec '' Γ ∧ D.mulVec '' Γ ⊆ denominatorGrid L := by
  obtain ⟨S, hDS, hS⟩ := exists_bounded_rational_section D hsurj hHpos hD
  have hK : ((matrixDenominator D * matrixDenominator S : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 8) := by
    have hc := Nat.mul_le_mul (matrixDenominator_le D hD) (matrixDenominator_le S hS)
    have hc' : (matrixDenominator D * matrixDenominator S : ℕ) ≤
        H ^ (Fintype.card ι * Fintype.card κ) *
          rationalSolveHeight (Fintype.card κ) H ^ (Fintype.card κ * Fintype.card ι) := by
      simpa only [Nat.mul_comm] using hc
    exact (show ((matrixDenominator D * matrixDenominator S : ℕ) : ℝ) ≤
      ((H ^ (Fintype.card ι * Fintype.card κ) *
        rationalSolveHeight (Fintype.card κ) H ^ (Fintype.card κ * Fintype.card ι) : ℕ) : ℝ) from
      by exact_mod_cast hc').trans (rational_grid_height_le_exp _ _ _ hp hn hd hH)
  exact ⟨l * (matrixDenominator D * matrixDenominator S),
    Nat.mul_pos hlpos (Nat.mul_pos (matrixDenominator_pos D) (matrixDenominator_pos S)),
    grid_allowance_mul_le_exp hp hl hK, rational_image_grid_transport D S hDS l Γ hinner houter⟩

end Erdos3

end

section

namespace Erdos3

theorem grid_box_count_le_exp (C d l : ℕ) (hC : 2 ≤ C) {p : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hl : (l : ℝ) ≤ Real.exp p) :
    (((2 * ⌈(l : ℝ) * Real.exp ((p + C) ^ C)⌉₊ + 1) ^ d : ℕ) : ℝ) ≤
      Real.exp ((p + (C + 5)) ^ (C + 5)) := by
  let t := p + (C + 5 : ℕ)
  have ht : 5 ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have ht1 : 1 ≤ t := by linarith
  have hpt : p ≤ t := by dsimp [t]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C]
  have hshift : p + C ≤ t := by dsimp [t]; push_cast; linarith
  have hpT : p ≤ t ^ C := by
    apply hpt.trans
    simpa only [pow_one] using pow_le_pow_right₀ ht1 (show 1 ≤ C by omega)
  have hprod : (l : ℝ) * Real.exp ((p + C) ^ C) ≤ Real.exp (t ^ (C + 1)) := by
    calc
      _ ≤ Real.exp (t ^ C) * Real.exp (t ^ C) :=
        mul_le_mul (hl.trans (Real.exp_le_exp.mpr hpT))
          (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) hshift C))
          (by positivity) (by positivity)
      _ = Real.exp (2 * t ^ C) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t ^ C)]
  have hceil := (Nat.ceil_lt_add_one
    (show 0 ≤ (l : ℝ) * Real.exp ((p + C) ^ C) by positivity)).le
  have hone : 1 ≤ Real.exp (t ^ (C + 1)) := Real.one_le_exp (by positivity)
  have hcount : ((2 * ⌈(l : ℝ) * Real.exp ((p + C) ^ C)⌉₊ + 1 : ℕ) : ℝ) ≤
      Real.exp (t ^ (C + 2)) := by
    have hfive : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    calc
      _ ≤ 5 * Real.exp (t ^ (C + 1)) := by push_cast; linarith
      _ ≤ Real.exp 4 * Real.exp (t ^ (C + 1)) :=
        mul_le_mul_of_nonneg_right hfive (by positivity)
      _ = Real.exp (4 + t ^ (C + 1)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        rw [show C + 2 = (C + 1) + 1 by omega, pow_succ t (C + 1)]
        have hpow : 1 ≤ t ^ (C + 1) := one_le_pow₀ ht1
        nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ t ^ (C + 1))]
  rw [Nat.cast_pow]
  calc
    _ ≤ (Real.exp (t ^ (C + 2))) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount d
    _ = Real.exp ((d : ℝ) * t ^ (C + 2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (t ^ (C + 3)) := by
      apply Real.exp_le_exp.mpr
      rw [show C + 3 = (C + 2) + 1 by omega, pow_succ' t (C + 2)]
      exact mul_le_mul_of_nonneg_right (hd.trans hpt) (by positivity)
    _ ≤ Real.exp (t ^ (C + 5)) := Real.exp_le_exp.mpr (pow_le_pow_right₀ ht1 (by omega))
    _ = _ := by simp [t]

end Erdos3

end

section

namespace Erdos3

theorem finite_index_of_bounded_grid_representatives {G ι : Type*} [Group G] [Fintype ι]
    (f : G → ι → ℚ) (hf : Function.Injective f) (Γ Λ : Subgroup G)
    (l N : ℕ) (hl : 0 < l) {B : ℝ}
    (hgrid : ∀ g ∈ Γ, f g ∈ denominatorGrid l) (hN : (l : ℝ) * B ≤ N)
    (hrep : ∀ g ∈ Γ, ∃ r ∈ Γ, (∀ i, |(f r i : ℝ)| ≤ B) ∧
      ∃ γ ∈ Λ, g = r * γ) :
    (Λ.subgroupOf Γ).FiniteIndex ∧ Λ.relIndex Γ ≤ (2 * N + 1) ^ Fintype.card ι := by
  classical
  let R : Set G := {r | r ∈ Γ ∧ ∀ i, |(f r i : ℝ)| ≤ B}
  let S : Set (ι → ℚ) := f '' R
  have hS := finite_card_rational_grid_box S l N hl
    (by rintro _ ⟨r, hr, rfl⟩; exact hgrid r hr.1)
    (by rintro _ ⟨r, hr, rfl⟩ i; exact hr.2 i) hN
  let : Finite S := hS.1.to_subtype
  let fR : R → S := fun r => ⟨f r.val, ⟨r.val, r.property, rfl⟩⟩
  have hfR : Function.Injective fR := by
    intro x y hxy
    exact Subtype.ext (hf (congrArg Subtype.val hxy))
  let : Finite R := Finite.of_injective fR hfR
  let q : R → (Γ ⧸ Λ.subgroupOf Γ) := fun r => QuotientGroup.mk (⟨r.val, r.property.1⟩ : Γ)
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨r, hr, hb, γ, hγ, heq⟩ := hrep g g.property
    refine ⟨⟨r, hr, hb⟩, ?_⟩
    apply QuotientGroup.eq.mpr
    change r⁻¹ * g.val ∈ Λ
    rw [heq, inv_mul_cancel_left]
    exact hγ
  let : Finite (Γ ⧸ Λ.subgroupOf Γ) := Finite.of_surjective q hq
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  exact (Nat.card_le_card_of_surjective q hq).trans
    ((Nat.card_le_card_of_injective fR hfR).trans hS.2)

end Erdos3

end

section

namespace Erdos3

theorem grid_det_integer_multiple {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (l : ℕ)
    (hA : ∀ j, (fun i => A i j) ∈ realDenominatorGrid l) :
    ∃ z : ℤ, (l : ℝ) ^ Fintype.card ι * A.det = (z : ℝ) := by
  choose z hz using hA
  let B : Matrix ι ι ℤ := fun i j => z j i
  have he : B.map (Int.castRingHom ℝ) = (l : ℝ) • A := by
    ext i j
    exact congrFun (hz j) i
  refine ⟨B.det, ?_⟩
  rw [← Matrix.det_smul, ← he]
  exact ((Int.castRingHom ℝ).map_det B).symm

theorem one_div_pow_le_abs_grid_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (l : ℕ) (hl : 0 < l)
    (hA : ∀ j, (fun i => A i j) ∈ realDenominatorGrid l) (hne : A.det ≠ 0) :
    1 / (l : ℝ) ^ Fintype.card ι ≤ |A.det| := by
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨z, hz⟩ := grid_det_integer_multiple A l hA
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0, Int.cast_zero] at hz
    exact (mul_ne_zero (pow_ne_zero _ hlpos.ne') hne) hz
  have habs : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
  rw [← hz, abs_mul, abs_of_pos (pow_pos hlpos _)] at habs
  exact (div_le_iff₀ (pow_pos hlpos _)).mpr (by simpa only [mul_comm] using habs)

end Erdos3

end

section

namespace Erdos3

theorem realDenominatorGrid_nat_smul_iff {ι : Type*} (l m : ℕ) (x : ι → ℝ) :
    (l : ℝ) • x ∈ realDenominatorGrid m ↔ x ∈ realDenominatorGrid (m * l) := by
  change (m : ℝ) • ((l : ℝ) • x) ∈ realIntegerGrid ↔ ((m * l : ℕ) : ℝ) • x ∈ realIntegerGrid
  rw [Nat.cast_mul, mul_smul]

theorem linearMap_grid_of_integer {ι κ V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : V →ₗ[ℝ] (ι → ℝ)) (f : V →ₗ[ℝ] (κ → ℝ)) (δ : ℕ)
    (hf : ∀ x, c x ∈ realDenominatorGrid 1 → f x ∈ realDenominatorGrid δ)
    (l : ℕ) (x : V) (hx : c x ∈ realDenominatorGrid l) :
    f x ∈ realDenominatorGrid (δ * l) := by
  have hc : c ((l : ℝ) • x) ∈ realDenominatorGrid 1 := by
    rw [map_smul, realDenominatorGrid_nat_smul_iff, one_mul]
    exact hx
  have h := hf ((l : ℝ) • x) hc
  rw [map_smul, realDenominatorGrid_nat_smul_iff] at h
  exact h

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ V : Type*} [Fintype ι] [Fintype κ] [AddCommGroup V] [Module ℚ V]

noncomputable def spanningCoordinateMatrix (e : Basis ι ℚ V) (v : κ → V) : Matrix ι κ ℚ :=
  fun i j => e.repr (v j) i

theorem spanningCoordinateMatrix_mulVec (e : Basis ι ℚ V) (v : κ → V) (t : κ → ℚ) :
    e.equivFun (∑ j, t j • v j) = spanningCoordinateMatrix e v *ᵥ t := by
  ext i
  simp [spanningCoordinateMatrix, Matrix.mulVec, dotProduct, mul_comm]

noncomputable def rationalSpanGridStep (e : Basis ι ℚ V) (v : κ → V) (l : ℕ) : ℕ :=
  l * matrixDenominator (spanningCoordinateMatrix e v)

theorem rationalSpanGridStep_pos (e : Basis ι ℚ V) (v : κ → V) (l : ℕ) (hl : 0 < l) :
    0 < rationalSpanGridStep e v l :=
  Nat.mul_pos hl (matrixDenominator_pos _)

theorem rationalSpanGridStep_le (e : Basis ι ℚ V) (v : κ → V) (l : ℕ) {H : ℕ}
    (hv : ∀ i j, RationalHeightLE (e.repr (v j) i) H) :
    rationalSpanGridStep e v l ≤ l * H ^ (Fintype.card ι * Fintype.card κ) :=
  Nat.mul_le_mul_left l (matrixDenominator_le _ hv)

theorem rationalSpanGridStep_combination (e : Basis ι ℚ V) (v : κ → V) (l : ℕ) (z : κ → ℤ) :
    e.equivFun (∑ j, ((z j : ℚ) * (rationalSpanGridStep e v l : ℚ)) • v j) ∈ scaledIntegerGrid l := by
  classical
  let B := spanningCoordinateMatrix e v
  have hz : IntegralVector (fun j => (z j : ℚ)) := ⟨z, fun _ => rfl⟩
  have hB : IntegralVector (B *ᵥ ((matrixDenominator B : ℚ) • (fun j => (z j : ℚ)))) := by
    rw [Matrix.mulVec_smul]
    exact integralVector_denominator_mulVec B _ hz
  have heq : (fun j => (z j : ℚ) * (rationalSpanGridStep e v l : ℚ)) =
      (l : ℚ) • ((matrixDenominator B : ℚ) • (fun j => (z j : ℚ))) := by
    ext j
    simp only [rationalSpanGridStep, Nat.cast_mul, Pi.smul_apply, smul_eq_mul, B]
    ring
  rw [spanningCoordinateMatrix_mulVec, heq]
  exact scaled_grid_mulVec B l _ hB

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineBoxTest
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem normalizedIntervalWindow_translate (ℓ x t : ℝ) :
    normalizedIntervalWindow ℓ x t = normalizedIntervalWindow ℓ 0 (t - x) := by
  have hm : t ∈ Set.Ioc x (x + ℓ) ↔ t - x ∈ Set.Ioc 0 (0 + ℓ) := by
    simp only [Set.mem_Ioc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [normalizedIntervalWindow, intervalWindow, Set.indicator, hm]

variable {ι : Type*} [Fintype ι]

theorem boxProbabilityWindow_translate (ℓ x t : ι → ℝ) :
    boxProbabilityWindow ℓ x t = boxProbabilityWindow ℓ 0 (t - x) := by
  apply Finset.prod_congr rfl
  intro i _
  exact normalizedIntervalWindow_translate _ _ _

theorem boxAverage_eq_translate (ℓ : ι → ℝ) (g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    kernelAverage volume (boxProbabilityWindow ℓ) g x =
      ∫ u, boxProbabilityWindow ℓ 0 u * g (u + x) := by
  change (∫ t, boxProbabilityWindow ℓ x t * g t) = _
  rw [← integral_add_right_eq_self (fun t => boxProbabilityWindow ℓ x t * g t) x]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [boxProbabilityWindow_translate, add_sub_cancel_right]

noncomputable def affineBoxAverage (ℓ : ι → ℝ) (A : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (g : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ :=
  ∫ u, boxProbabilityWindow ℓ 0 u * g (x + A u)

theorem affineBoxAverage_eq (ℓ : ι → ℝ) (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (g : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    affineBoxAverage ℓ A.toContinuousLinearMap g x =
      kernelAverage volume (boxProbabilityWindow ℓ) (fun t => g (A t)) (A.symm x) := by
  rw [boxAverage_eq_translate]
  unfold affineBoxAverage
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [map_add, A.apply_symm_apply, ContinuousLinearEquiv.coe_coe, add_comm]

theorem affineBoxAverage_lipschitz [DecidableEq ι] (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℝ) (C : ℝ≥0)
    (hg : Measurable g) (hbound : ∀ t, ‖g t‖ ≤ C) :
    LipschitzWith ((C * boxWindowTranslationBound ℓ hℓ) * ‖A.symm.toContinuousLinearMap‖₊)
      (affineBoxAverage ℓ A.toContinuousLinearMap g) := by
  have h := (boxAverage_lipschitz ℓ hℓ (fun t => g (A t)) C
    (hg.comp A.continuous.measurable).aestronglyMeasurable (fun t => hbound (A t))).comp
      A.symm.toContinuousLinearMap.lipschitzWith
  have heq : (fun x => kernelAverage volume (boxProbabilityWindow ℓ)
      (fun t => g (A t)) (A.symm.toContinuousLinearMap x)) =
      affineBoxAverage ℓ A.toContinuousLinearMap g := by
    funext x
    exact (affineBoxAverage_eq ℓ A g x).symm
  change LipschitzWith _ (fun x => kernelAverage volume (boxProbabilityWindow ℓ)
    (fun t => g (A t)) (A.symm.toContinuousLinearMap x)) at h
  rw [heq] at h
  exact h

theorem affineBoxAverage_mem_Icc (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℝ) {C : ℝ}
    (hg : Measurable g) (hbound : ∀ t, g t ∈ Set.Icc (0 : ℝ) C) (x : ι → ℝ) :
    affineBoxAverage ℓ A.toContinuousLinearMap g x ∈ Set.Icc (0 : ℝ) C := by
  rw [affineBoxAverage_eq]
  exact boxAverage_mem_Icc ℓ hℓ _ (hg.comp A.continuous.measurable).aestronglyMeasurable
    (fun t => hbound (A t)) _

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {ι : Type*} [Fintype ι]

noncomputable def affineBoxIntegrand (ℓ : ι → ℝ) (A : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (g : (ι → ℝ) → ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  boxProbabilityWindow ℓ 0 p.2 * g (p.1 + A p.2)

theorem affineBoxIntegrand_integrable (ℓ : ι → ℝ) (A : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (hgi : Integrable g) :
    Integrable (affineBoxIntegrand ℓ A g) (volume.prod volume) := by
  have hm : Measurable (affineBoxIntegrand ℓ A g) :=
    ((boxProbabilityWindow_measurable ℓ 0).comp measurable_snd).mul
      (hg.comp (measurable_fst.add (A.continuous.measurable.comp measurable_snd)))
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [] with u
    exact (hgi.comp_add_right (A u)).const_mul (boxProbabilityWindow ℓ 0 u)
  · have heq (u : ι → ℝ) : (∫ x, ‖affineBoxIntegrand ℓ A g (x, u)‖) =
        ‖boxProbabilityWindow ℓ 0 u‖ * ∫ x, ‖g x‖ := by
      simp only [affineBoxIntegrand, norm_mul]
      rw [integral_const_mul, integral_add_right_eq_self (fun x => ‖g x‖) (A u)]
    simp_rw [heq]
    exact (boxProbabilityWindow_integrable ℓ 0).norm.mul_const _

theorem affineBoxAverage_integrable (ℓ : ι → ℝ) (A : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (g : (ι → ℝ) → ℝ) (hg : Measurable g) (hgi : Integrable g) :
    Integrable (affineBoxAverage ℓ A g) :=
  (affineBoxIntegrand_integrable ℓ A g hg hgi).integral_prod_left

theorem affineBoxAverage_mass (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℝ)
    (hg : Measurable g) (hgi : Integrable g) :
    (∫ x, affineBoxAverage ℓ A g x) = ∫ x, g x := by
  have hi : Integrable (Function.uncurry
      (fun x u => boxProbabilityWindow ℓ 0 u * g (x + A u))) (volume.prod volume) :=
    affineBoxIntegrand_integrable ℓ A g hg hgi
  change (∫ x, ∫ u, boxProbabilityWindow ℓ 0 u * g (x + A u)) = _
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul, integral_add_right_eq_self]
  rw [integral_mul_const, boxProbabilityWindow_mass ℓ hℓ 0, one_mul]

theorem affineBoxAverage_nonneg (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℝ)
    (hg : ∀ x, 0 ≤ g x) (x : ι → ℝ) : 0 ≤ affineBoxAverage ℓ A g x :=
  integral_nonneg (fun u => mul_nonneg (boxProbabilityWindow_nonneg ℓ hℓ 0 u) (hg _))

theorem affineBoxAverage_probability_density (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℝ)
    (hg : Measurable g) (hgi : Integrable g) (hg0 : ∀ x, 0 ≤ g x) (hgmass : (∫ x, g x) = 1) :
    (∀ x, 0 ≤ affineBoxAverage ℓ A g x) ∧ Integrable (affineBoxAverage ℓ A g) ∧
      (∫ x, affineBoxAverage ℓ A g x) = 1 :=
  ⟨affineBoxAverage_nonneg ℓ hℓ A g hg0,
    affineBoxAverage_integrable ℓ A g hg hgi, (affineBoxAverage_mass ℓ hℓ A g hg hgi).trans hgmass⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {ι : Type*} [Fintype ι]

theorem affineBoxAverage_test_integral (ℓ : ι → ℝ)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (g φ : (ι → ℝ) → ℝ)
    (hg : Measurable g) (hgi : Integrable g) (hφ : Measurable φ)
    {C : ℝ} (hφC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, affineBoxAverage ℓ A g x * φ x) =
      ∫ u, boxProbabilityWindow ℓ 0 u * ∫ y, g y * φ (y - A u) := by
  have hi : Integrable (Function.uncurry
      (fun x u => (boxProbabilityWindow ℓ 0 u * g (x + A u)) * φ x))
      (volume.prod volume) :=
    (affineBoxIntegrand_integrable ℓ A g hg hgi).mul_bdd
      (hφ.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hφC p.1))
  calc
    (∫ x, affineBoxAverage ℓ A g x * φ x) =
        ∫ x, ∫ u, (boxProbabilityWindow ℓ 0 u * g (x + A u)) * φ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_mul_const (φ x) _).symm
    _ = ∫ u, ∫ x, (boxProbabilityWindow ℓ 0 u * g (x + A u)) * φ x :=
      integral_integral_swap hi
    _ = ∫ u, boxProbabilityWindow ℓ 0 u * ∫ y, g y * φ (y - A u) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [mul_assoc, integral_const_mul]
      congr 1
      have h := integral_add_right_eq_self (μ := volume) (fun y => g y * φ (y - A u)) (A u)
      simpa only [add_sub_cancel_right] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.DerivativeGridPoints
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

variable {σ κ : Type*} [Fintype κ]

noncomputable def derivativeGridPoint (T : σ → ℝ) (scale : κ → ℝ)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ)
    (h : σ → ℤ) (r : κ → ℝ) : (σ → ℝ) × (κ → ℝ) :=
  (fun i => (h i : ℝ) / T i, fun j => scale j * (Y (fun i => (h i : ℝ)) - M *ᵥ r) j)

def derivativeGridPoints (T : σ → ℝ) (scale : κ → ℝ)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ) (l : ℕ) :
    Set ((σ → ℝ) × (κ → ℝ)) :=
  {v | ∃ h : σ → ℤ, ∃ r : κ → ℝ, r ∈ realDenominatorGrid l ∧
    v = derivativeGridPoint T scale Y M h r}

theorem derivativeGridPoint_mem (T : σ → ℝ) (scale : κ → ℝ)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ) (l : ℕ)
    (h : σ → ℤ) (r : κ → ℝ) (hr : r ∈ realDenominatorGrid l) :
    derivativeGridPoint T scale Y M h r ∈ derivativeGridPoints T scale Y M l :=
  ⟨h, r, hr, rfl⟩

theorem derivativeGridPoint_bound [Fintype σ] (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (scale : κ → ℝ) (hscale : ∀ j, 0 < scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ)
    (h : σ → ℤ) (r e : κ → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hh : ∀ i, |(h i : ℝ)| ≤ A * T i)
    (heq : Y (fun i => (h i : ℝ)) = e + M *ᵥ r)
    (he : ∀ j, |e j| ≤ B / scale j) :
    ‖derivativeGridPoint T scale Y M h r‖ ≤ max A B := by
  have hv : Y (fun i => (h i : ℝ)) - M *ᵥ r = e := by rw [heq, add_sub_cancel_right]
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (hA.trans (le_max_left _ _))).mpr
    intro i
    change ‖(h i : ℝ) / T i‖ ≤ max A B
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hT i)]
    exact ((div_le_iff₀ (hT i)).mpr (hh i)).trans (le_max_left _ _)
  · apply (pi_norm_le_iff_of_nonneg (hB.trans (le_max_right _ _))).mpr
    intro j
    change ‖scale j * (Y (fun i => (h i : ℝ)) - M *ᵥ r) j‖ ≤ max A B
    rw [hv, Real.norm_eq_abs, abs_mul, abs_of_pos (hscale j)]
    have hj : scale j * |e j| ≤ B := by
      simpa only [mul_comm] using (le_div_iff₀ (hscale j)).mp (he j)
    exact hj.trans (le_max_right _ _)

theorem derivativeGridPoint_eq_imp_shift_eq (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : κ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ)
    (h k : σ → ℤ) (r t : κ → ℝ)
    (heq : derivativeGridPoint T scale Y M h r = derivativeGridPoint T scale Y M k t) : h = k := by
  funext i
  have hi := congrArg (fun v : (σ → ℝ) × (κ → ℝ) => v.1 i * T i) heq
  simp only [derivativeGridPoint, div_mul_cancel₀ _ (hT i)] at hi
  exact_mod_cast hi

open scoped Classical in
theorem derivativeGridPoint_card (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : κ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → κ → ℝ) :
    (H.image (fun h => derivativeGridPoint T scale Y M h (r h))).card = H.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro h _ k _ heq
  exact derivativeGridPoint_eq_imp_shift_eq T hT scale Y M h k (r h) (r k) heq

open scoped Classical in
theorem derivativeGridPoint_difference_card (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : κ → ℝ) (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ)
    (H : Finset (σ → ℤ)) (h₀ : σ → ℤ) (r : (σ → ℤ) → κ → ℝ) :
    (H.image (fun h => derivativeGridPoint T scale Y M (h - h₀) (r h))).card = H.card := by
  classical
  apply Finset.card_image_iff.mpr
  intro h _ k _ heq
  have hd := derivativeGridPoint_eq_imp_shift_eq T hT scale Y M (h - h₀) (k - h₀) (r h) (r k) heq
  simpa only [sub_add_cancel] using congrArg (fun z => z + h₀) hd

theorem exists_bounded_derivativeGridPoint_family [Fintype σ]
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ) (l : ℕ)
    (H : Finset (σ → ℤ)) (h₀ : σ → ℤ) (R : ℝ)
    (hexists : ∀ h ∈ H, ∃ r : κ → ℝ, r ∈ realDenominatorGrid l ∧
      ‖derivativeGridPoint T scale Y M (h - h₀) r‖ ≤ R) :
    ∃ P : Finset ((σ → ℝ) × (κ → ℝ)), P.card = H.card ∧
      ∀ v ∈ P, v ∈ derivativeGridPoints T scale Y M l ∧ ‖v‖ ≤ R := by
  classical
  let r : (σ → ℤ) → κ → ℝ := fun h => if hh : h ∈ H then (hexists h hh).choose else 0
  have hr (h : σ → ℤ) (hh : h ∈ H) : r h ∈ realDenominatorGrid l ∧
      ‖derivativeGridPoint T scale Y M (h - h₀) (r h)‖ ≤ R := by
    simpa only [r, dite_eq_left hh] using (hexists h hh).choose_spec
  refine ⟨H.image (fun h => derivativeGridPoint T scale Y M (h - h₀) (r h)), ?_, ?_⟩
  · apply Finset.card_image_iff.mpr
    intro h _ k _ heq
    have hd := derivativeGridPoint_eq_imp_shift_eq T hT scale Y M (h - h₀) (k - h₀) (r h) (r k) heq
    simpa only [sub_add_cancel] using congrArg (fun z => z + h₀) hd
  · intro v hv
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨derivativeGridPoint_mem T scale Y M l (h - h₀) (r h) (hr h hh).1, (hr h hh).2⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FixedPartnerPower
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_large_fixed_choices {G K P : Type*} [Fintype K] [Fintype P]
    (H : Finset G) (hH : H.Nonempty) (rel : G → K → P → Prop)
    (hchoice : ∀ h ∈ H, ∀ k, ∃ p, rel h k p) {R : ℝ}
    (hcount : (Fintype.card P : ℝ) ≤ Real.exp R) :
    ∃ (q : K → P) (S : Finset G), S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-R * Fintype.card K) * H.card ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k, rel h k (q k) := by
  classical
  choose choices hchoices using hchoice
  obtain ⟨h0, hh0⟩ := hH
  have hH : H.Nonempty := ⟨h0, hh0⟩
  let code : G → (K → P) := fun h => if hh : h ∈ H then choices h hh else choices h0 hh0
  have hcode (h : G) (hh : h ∈ H) (k : K) : rel h k (code h k) := by
    simpa [code, hh] using hchoices h hh k
  have hcodeCount : (((Set.univ : Set (K → P)).ncard : ℕ) : ℝ) ≤
      Real.exp (R * Fintype.card K) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Nat.cast_pow]
    calc
      _ ≤ (Real.exp R) ^ Fintype.card K := pow_le_pow_left₀ (Nat.cast_nonneg _) hcount _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  obtain ⟨q, _, S, hsub, hSn, hconst, hsize⟩ := exists_exponential_constant_fiber
    H hH code Set.univ Set.finite_univ (fun _ _ => Set.mem_univ _) hcodeCount
  refine ⟨q, S, hsub, hSn, ?_, ?_⟩
  · simpa only [neg_mul] using hsize
  · intro h hh k
    rw [← hconst h hh]
    exact hcode h (hsub hh) k

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω]

noncomputable def functionCorrelationLinearMap (w : Ω → ℂ) : (Ω → ℂ) →ₗ[ℂ] ℂ where
  toFun v := 𝔼 x, v x * w x
  map_add' v u := by simp [Pi.add_apply, add_mul, Finset.expect_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply,
      Finset.mul_expect]

noncomputable def functionCorrelationSeminorm (w : Ω → ℂ) : Seminorm ℂ (Ω → ℂ) :=
  (normSeminorm ℂ ℂ).comp (functionCorrelationLinearMap w)

theorem functionCorrelationSeminorm_apply (w v : Ω → ℂ) :
    functionCorrelationSeminorm w v = ‖𝔼 x, v x * w x‖ := rfl

theorem functionCorrelationSeminorm_le (w v : Ω → ℂ) {M : ℝ}
    (hw : ∀ x, ‖w x‖ ≤ M) :
    functionCorrelationSeminorm w v ≤ M * (𝔼 x, ‖v x‖) := by
  rw [functionCorrelationSeminorm_apply, Finset.mul_expect]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le_expect
  intro x _
  rw [norm_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hw x) (norm_nonneg _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def weightedModelError {G I : Type*} [Fintype I]
    (c : I → ℂ) (ea : G → ℝ) (eb : I → G → ℝ) (h : G) : ℝ :=
  ea h + ∑ i, ‖c i‖ * eb i h

theorem weightedModelError_nonneg {G I : Type*} [Fintype I]
    (c : I → ℂ) (ea : G → ℝ) (eb : I → G → ℝ)
    (ha : ∀ h, 0 ≤ ea h) (hb : ∀ i h, 0 ≤ eb i h) (h : G) :
    0 ≤ weightedModelError c ea eb h := by
  exact add_nonneg (ha h) (Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (hb i h)))

theorem weightedModelError_mean_le {G I : Type*} [Fintype G] [Fintype I]
    (c : I → ℂ) (ea : G → ℝ) (eb : I → G → ℝ) {A : ℝ} {B : I → ℝ}
    (ha : (𝔼 h, ea h) ≤ A) (hb : ∀ i, (𝔼 h, eb i h) ≤ B i) :
    (𝔼 h, weightedModelError c ea eb h) ≤ A + ∑ i, ‖c i‖ * B i := by
  simp only [weightedModelError, Finset.expect_add_distrib, Finset.expect_sum_comm,
    ← Finset.mul_expect]
  exact add_le_add ha (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)))

theorem exists_large_good_error_set {G : Type*} [Fintype G] [Nonempty G]
    (H : Finset G) (err : G → ℝ) {sigma delta : ℝ} (hsigma : 0 < sigma) (hdelta : 0 < delta)
    (herr : ∀ h, 0 ≤ err h) (hH : sigma * Fintype.card G ≤ (H.card : ℝ))
    (hmean : (𝔼 h, err h) ≤ sigma * delta / 4) :
    ∃ S : Finset G, S ⊆ H ∧ S.Nonempty ∧
      sigma / 2 * Fintype.card G ≤ (S.card : ℝ) ∧ ∀ h ∈ S, err h ≤ delta / 2 := by
  classical
  let bad := H.filter (fun h => delta / 2 < err h)
  have hbadH : bad ⊆ H := Finset.filter_subset _ _
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ h, err h) ≤ sigma * delta / 4 * Fintype.card G := by
    exact (div_le_iff₀ hcard).mp (by simpa only [Fintype.expect_eq_sum_div_card] using hmean)
  have hbad : (bad.card : ℝ) * (delta / 2) ≤ sigma * delta / 4 * Fintype.card G := by
    calc
      _ = ∑ _h ∈ bad, delta / 2 := by simp
      _ ≤ ∑ h ∈ bad, err h := Finset.sum_le_sum (fun h hh => (Finset.mem_filter.mp hh).2.le)
      _ ≤ ∑ h, err h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun h _ _ => herr h)
      _ ≤ _ := hsum
  have hbadCard : (bad.card : ℝ) ≤ sigma / 2 * Fintype.card G := by
    apply (mul_le_mul_iff_left₀ (show 0 < delta / 2 by positivity)).mp
    exact hbad.trans_eq (by ring)
  have hgood : sigma / 2 * Fintype.card G ≤ ((H \ bad).card : ℝ) := by
    rw [Finset.cast_card_sdiff hbadH]
    linarith
  have hgoodPos : (0 : ℝ) < (H \ bad).card :=
    (mul_pos (by positivity) hcard).trans_le hgood
  refine ⟨H \ bad, Finset.sdiff_subset, Finset.card_pos.mp (by exact_mod_cast hgoodPos), hgood, ?_⟩
  intro h hh
  by_contra hlarge
  exact (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr
    ⟨(Finset.mem_sdiff.mp hh).1, lt_of_not_ge hlarge⟩)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_large_fixed_dependent_choices {G K : Type*} {P : K → Type*}
    [Fintype K] [∀ k, Fintype (P k)]
    (H : Finset G) (hH : H.Nonempty) (rel : ∀ (_ : G) (k : K), P k → Prop)
    (hchoice : ∀ h ∈ H, ∀ k, ∃ p, rel h k p) {R : ℝ}
    (hcount : ∀ k, (Fintype.card (P k) : ℝ) ≤ Real.exp R) :
    ∃ (q : ∀ k, P k) (S : Finset G), S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-R * Fintype.card K) * H.card ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k, rel h k (q k) := by
  classical
  choose choices hchoices using hchoice
  obtain ⟨h0, hh0⟩ := hH
  have hH : H.Nonempty := ⟨h0, hh0⟩
  let code : G → (∀ k, P k) := fun h => if hh : h ∈ H then choices h hh else choices h0 hh0
  have hcode (h : G) (hh : h ∈ H) (k : K) : rel h k (code h k) := by
    simpa [code, hh] using hchoices h hh k
  have hcodeCount : (((Set.univ : Set (∀ k, P k)).ncard : ℕ) : ℝ) ≤
      Real.exp (R * Fintype.card K) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_pi, Nat.cast_prod]
    calc
      _ ≤ ∏ _k : K, Real.exp R :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun k _ => hcount k)
      _ = (Real.exp R) ^ Fintype.card K := by simp
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  obtain ⟨q, _, S, hsub, hSn, hconst, hsize⟩ := exists_exponential_constant_fiber
    H hH code Set.univ Set.finite_univ (fun _ _ => Set.mem_univ _) hcodeCount
  refine ⟨q, S, hsub, hSn, ?_, ?_⟩
  · simpa only [neg_mul] using hsize
  · intro h hh k
    rw [← hconst h hh]
    exact hcode h (hsub hh) k

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G ι : Type*} [AddCommGroup G] [Fintype G]

noncomputable def shiftTestSeminormAt (B : G → ℂ) (T : ι → G → ℂ) (h : G) :
    Seminorm ℂ (G → ℂ) :=
  ⨆ i, functionCorrelationSeminorm (fun x => B (x + h) * T i x)

noncomputable def shiftTestingSeminorm (B : G → ℂ) (T : ι → G → ℂ) :
    Seminorm ℂ (G → ℂ) :=
  Seminorm.of (fun v => 𝔼 h, shiftTestSeminormAt B T h v)
    (fun u v => by
      rw [← Finset.expect_add_distrib]
      exact Finset.expect_le_expect (fun h _ => map_add_le_add _ _ _))
    (fun a v => by simp only [map_smul_eq_mul, Finset.mul_expect])

theorem shiftTestSeminormAt_bddAbove (B : G → ℂ) (T : ι → G → ℂ) {M : ℝ}
    (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (h : G) :
    BddAbove (Set.range fun i => functionCorrelationSeminorm (fun x => B (x + h) * T i x)) := by
  apply Seminorm.bddAbove_range_iff.mpr
  intro v
  refine ⟨M * (𝔼 x, ‖v x‖), ?_⟩
  rintro _ ⟨i, rfl⟩
  apply functionCorrelationSeminorm_le
  intro x
  rw [norm_mul]
  exact ((mul_le_mul_of_nonneg_left (hT i x) (norm_nonneg _)).trans_eq
    (mul_one _)).trans (hB _)

theorem shiftTestSeminormAt_apply (B : G → ℂ) (T : ι → G → ℂ) {M : ℝ}
    (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (h : G) (v : G → ℂ) :
    shiftTestSeminormAt B T h v = ⨆ i, ‖𝔼 x, v x * (B (x + h) * T i x)‖ := by
  simp only [shiftTestSeminormAt,
    Seminorm.iSup_apply (shiftTestSeminormAt_bddAbove B T hB hT h),
    functionCorrelationSeminorm_apply]

theorem shiftTestingSeminorm_apply (B : G → ℂ) (T : ι → G → ℂ) {M : ℝ}
    (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (v : G → ℂ) :
    shiftTestingSeminorm B T v =
      𝔼 h, ⨆ i, ‖𝔼 x, v x * (B (x + h) * T i x)‖ := by
  change (𝔼 h, shiftTestSeminormAt B T h v) = _
  simp_rw [shiftTestSeminormAt_apply B T hB hT]

theorem shiftTestingSeminorm_le [Nonempty ι]
    (B : G → ℂ) (T : ι → G → ℂ) {M : ℝ}
    (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (v : G → ℂ) :
    shiftTestingSeminorm B T v ≤ M * (𝔼 x, ‖v x‖) := by
  rw [shiftTestingSeminorm_apply B T hB hT]
  apply Finset.expect_le Finset.univ_nonempty
  intro h _
  apply ciSup_le
  intro i
  apply functionCorrelationSeminorm_le
  intro x
  rw [norm_mul]
  exact ((mul_le_mul_of_nonneg_left (hT i x) (norm_nonneg _)).trans_eq
    (mul_one _)).trans (hB _)

theorem exists_nearly_maximizing_shift_tests [Nonempty ι]
    (B : G → ℂ) (T : ι → G → ℂ) {M : ℝ}
    (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1)
    (v : G → ℂ) {eta : ℝ} (heta : 0 < eta) :
    ∃ t : G → ι, shiftTestingSeminorm B T v - eta <
      𝔼 h, ‖𝔼 x, v x * (B (x + h) * T (t h) x)‖ := by
  have hchoice (h : G) : ∃ i, shiftTestSeminormAt B T h v - eta <
      ‖𝔼 x, v x * (B (x + h) * T i x)‖ := by
    rw [shiftTestSeminormAt_apply B T hB hT]
    exact exists_lt_of_lt_ciSup (sub_lt_self _ heta)
  choose t ht using hchoice
  refine ⟨t, ?_⟩
  change (𝔼 h, shiftTestSeminormAt B T h v) - eta < _
  rw [← Fintype.expect_const (ι := G) eta, ← Finset.expect_sub_distrib]
  exact Finset.expect_lt_expect (fun h _ => (ht h).le)
    ⟨0, Finset.mem_univ _, ht 0⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem shiftTestingSeminorm_le_of_nonneg {G ι : Type*} [AddCommGroup G] [Fintype G]
    (B : G → ℂ) (T : ι → G → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (v : G → ℂ) :
    shiftTestingSeminorm B T v ≤ M * (𝔼 x, ‖v x‖) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let := h
    have hz : shiftTestingSeminorm B T v = 0 := by
      simp [shiftTestingSeminorm, shiftTestSeminormAt, Seminorm.sSup_empty]
      rfl
    rw [hz]
    exact mul_nonneg hM (Finset.expect_nonneg (fun x _ => norm_nonneg (v x)))
  | inr h =>
    let := h
    exact shiftTestingSeminorm_le B T hB hT v

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G ι : Type*} [AddCommGroup G]

def translatedTestFamily (T : ι → G → ℂ) (p : G × ι) (x : G) : ℂ := T p.2 (x + p.1)

theorem translatedTestFamily_norm_le_one (T : ι → G → ℂ)
    (hT : ∀ i x, ‖T i x‖ ≤ 1) (p : G × ι) (x : G) :
    ‖translatedTestFamily T p x‖ ≤ 1 := hT _ _

variable [Fintype G]

theorem correlation_le_shiftTestSeminormAt (B v : G → ℂ) (T : ι → G → ℂ)
    {M : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (h : G) (i : ι) :
    ‖𝔼 x, v x * (B (x + h) * T i x)‖ ≤ shiftTestSeminormAt B T h v := by
  rw [shiftTestSeminormAt_apply B T hB hT]
  exact le_ciSup (Seminorm.bddAbove_range_iff.mp
    (shiftTestSeminormAt_bddAbove B T hB hT h) v) i

theorem first_model_error_le_shiftTest (B v : G → ℂ) (T : ι → G → ℂ)
    {M : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (h : G) (i : ι) :
    ‖𝔼 x, T i x * v x * B (x + h)‖ ≤ shiftTestSeminormAt B T h v := by
  have heq : (𝔼 x, T i x * v x * B (x + h)) = 𝔼 x, v x * (B (x + h) * T i x) := by
    apply Finset.expect_congr rfl
    intro x _
    ring
  rw [heq]
  exact correlation_le_shiftTestSeminormAt B v T hB hT h i

theorem second_model_error_le_shiftTest (Q v : G → ℂ) (T : ι → G → ℂ)
    {M : ℝ} (hQ : ∀ x, ‖Q x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (h : G) (i : ι) :
    ‖𝔼 x, T i x * Q x * v (x + h)‖ ≤
      shiftTestSeminormAt Q (translatedTestFamily T) (-h) v := by
  have heq : (𝔼 x, T i x * Q x * v (x + h)) =
      𝔼 y, v y * (Q (y + -h) * translatedTestFamily T (-h, i) y) := by
    apply Fintype.expect_equiv (Equiv.addRight h)
    intro x
    simp only [Equiv.coe_addRight, translatedTestFamily, add_neg_cancel_right]
    ring
  rw [heq]
  exact correlation_le_shiftTestSeminormAt Q v (translatedTestFamily T) hQ
    (translatedTestFamily_norm_le_one T hT) (-h) (-h, i)

theorem mean_negated_shiftTest (B v : G → ℂ) (T : ι → G → ℂ) :
    (𝔼 h, shiftTestSeminormAt B T (-h) v) = shiftTestingSeminorm B T v := by
  change (𝔼 h, shiftTestSeminormAt B T (-h) v) = 𝔼 h, shiftTestSeminormAt B T h v
  apply Fintype.expect_equiv (Equiv.neg G)
  intro h
  rfl

theorem weighted_shiftTest_model_error_mean {I : Type*} [Fintype I]
    (b ea : G → ℂ) (Q eb : I → G → ℂ) (c : I → ℂ) (T : ι → G → ℂ) :
    (𝔼 h, weightedModelError c (fun h => shiftTestSeminormAt b T h ea)
      (fun i h => shiftTestSeminormAt (Q i) (translatedTestFamily T) (-h) (eb i)) h) =
      shiftTestingSeminorm b T ea + ∑ i, ‖c i‖ * shiftTestingSeminorm (Q i) (translatedTestFamily T) (eb i) := by
  simp only [weightedModelError, Finset.expect_add_distrib, Finset.expect_sum_comm,
    ← Finset.mul_expect, mean_negated_shiftTest]
  rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_model_partner {G I : Type*} {J : I → Type*}
    [AddCommGroup G] [Fintype G] [Fintype I] [∀ i, Fintype (J i)]
    (a b ea U : G → ℂ) (Q : I → G → ℂ) (R : ∀ i, J i → G → ℂ)
    (eb : I → G → ℂ) (c : I → ℂ) (d : ∀ i, J i → ℂ)
    (ha : ∀ n, a n = (∑ i, c i * Q i n) + ea n)
    (hb : ∀ i n, b n = (∑ j, d i j * R i j n) + eb i n)
    (h : G) {A C D delta : ℝ} {B : I → ℝ}
    (hdelta : 0 < delta) (hC : 0 < C) (hD : 0 < D)
    (hc : (∑ i, ‖c i‖) ≤ C) (hd : ∀ i, (∑ j, ‖d i j‖) ≤ D)
    (hfirst : ‖𝔼 n, U n * ea n * b (n + h)‖ ≤ A)
    (hsecond : ∀ i, ‖𝔼 n, U n * Q i n * eb i (n + h)‖ ≤ B i)
    (herror : A + ∑ i, ‖c i‖ * B i ≤ delta / 2)
    (hcorr : delta ≤ ‖𝔼 n, U n * a n * b (n + h)‖) :
    ∃ i j, (delta / 2) / (C * D) ≤ ‖𝔼 n, U n * Q i n * R i j (n + h)‖ := by
  apply exists_large_weighted_pair c d
    (fun i j => 𝔼 n, U n * Q i n * R i j (n + h)) (by positivity) hC hD hc hd
  have herr := (two_site_model_error_bound a b ea U Q R eb c d ha hb h hfirst hsecond).trans herror
  have htri := norm_add_le
    ((𝔼 n, U n * a n * b (n + h)) -
      (∑ i, ∑ j, (c i * d i j) * (𝔼 n, U n * Q i n * R i j (n + h))))
    (∑ i, ∑ j, (c i * d i j) * (𝔼 n, U n * Q i n * R i j (n + h)))
  rw [sub_add_cancel] at htri
  linarith

theorem exists_fixed_model_partners {G I K : Type*} {J : I → Type*}
    [AddCommGroup G] [Fintype G] [Fintype I] [∀ i, Fintype (J i)] [Fintype K]
    (H : Finset G) (a b ea : G → ℂ) (U : G → K → G → ℂ)
    (Q : I → G → ℂ) (R : ∀ i, J i → G → ℂ)
    (eb : I → G → ℂ) (c : I → ℂ) (d : ∀ i, J i → ℂ)
    (ha : ∀ n, a n = (∑ i, c i * Q i n) + ea n)
    (hb : ∀ i n, b n = (∑ j, d i j * R i j n) + eb i n)
    (A : G → ℝ) (B : I → G → ℝ) {C D delta sigma budget : ℝ}
    (hdelta : 0 < delta) (hsigma : 0 < sigma) (hC : 0 < C) (hD : 0 < D)
    (hc : (∑ i, ‖c i‖) ≤ C) (hd : ∀ i, (∑ j, ‖d i j‖) ≤ D)
    (hA : ∀ h, 0 ≤ A h) (hB : ∀ i h, 0 ≤ B i h)
    (hfirst : ∀ h ∈ H, ∀ k, ‖𝔼 n, U h k n * ea n * b (n + h)‖ ≤ A h)
    (hsecond : ∀ h ∈ H, ∀ k i, ‖𝔼 n, U h k n * Q i n * eb i (n + h)‖ ≤ B i h)
    (hmean : (𝔼 h, A h) + ∑ i, ‖c i‖ * (𝔼 h, B i h) ≤ sigma * delta / 4)
    (hH : sigma * Fintype.card G ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, ∀ k, delta ≤ ‖𝔼 n, U h k n * a n * b (n + h)‖)
    (hcount : (Fintype.card (Sigma J) : ℝ) ≤ Real.exp budget) :
    ∃ (q : K → Sigma J) (S : Finset G), S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-budget * Fintype.card K) * (sigma / 2 * Fintype.card G) ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k,
        (delta / 2) / (C * D) ≤ ‖𝔼 n, U h k n * Q (q k).1 n * R (q k).1 (q k).2 (n + h)‖ := by
  have herrMean : (𝔼 h, weightedModelError c A B h) ≤ sigma * delta / 4 :=
    (weightedModelError_mean_le c A B le_rfl (fun _ => le_rfl)).trans hmean
  obtain ⟨H', hsub, hH'n, hH'size, hgood⟩ := exists_large_good_error_set H
    (weightedModelError c A B) hsigma hdelta (weightedModelError_nonneg c A B hA hB) hH herrMean
  let rel : G → K → Sigma J → Prop := fun h k p =>
    (delta / 2) / (C * D) ≤ ‖𝔼 n, U h k n * Q p.1 n * R p.1 p.2 (n + h)‖
  have hchoice : ∀ h ∈ H', ∀ k, ∃ p, rel h k p := by
    intro h hh k
    obtain ⟨i, j, hij⟩ := exists_model_partner a b ea (U h k) Q R eb c d ha hb h
      hdelta hC hD hc hd (hfirst h (hsub hh) k) (hsecond h (hsub hh) k)
      (hgood h hh) (hcorr h (hsub hh) k)
    exact ⟨⟨i, j⟩, hij⟩
  obtain ⟨q, S, hSH', hSn, hsize, hfixed⟩ :=
    exists_large_fixed_choices H' hH'n rel hchoice hcount
  refine ⟨q, S, fun h hh => hsub (hSH' hh), hSn, ?_, hfixed⟩
  exact (mul_le_mul_of_nonneg_left hH'size (Real.exp_pos _).le).trans hsize

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_fixed_partners_of_shift_models {G I K ι : Type*} {J : I → Type*}
    [AddCommGroup G] [Fintype G] [Fintype I] [∀ i, Fintype (J i)] [Fintype K]
    (H : Finset G) (a b ea : G → ℂ) (T : ι → G → ℂ) (u : G → K → ι)
    (Q : I → G → ℂ) (R : ∀ i, J i → G → ℂ)
    (eb : I → G → ℂ) (c : I → ℂ) (d : ∀ i, J i → ℂ)
    (ha : ∀ n, a n = (∑ i, c i * Q i n) + ea n)
    (hb : ∀ i n, b n = (∑ j, d i j * R i j n) + eb i n)
    {C D delta sigma budget M : ℝ}
    (hdelta : 0 < delta) (hsigma : 0 < sigma) (hC : 0 < C) (hD : 0 < D)
    (hc : (∑ i, ‖c i‖) ≤ C) (hd : ∀ i, (∑ j, ‖d i j‖) ≤ D)
    (hT : ∀ t n, ‖T t n‖ ≤ 1) (hbcap : ∀ n, ‖b n‖ ≤ M)
    (hQ : ∀ i n, ‖Q i n‖ ≤ 1)
    (herror : shiftTestingSeminorm b T ea +
      ∑ i, ‖c i‖ * shiftTestingSeminorm (Q i) (translatedTestFamily T) (eb i) ≤ sigma * delta / 4)
    (hH : sigma * Fintype.card G ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, ∀ k, delta ≤ ‖𝔼 n, T (u h k) n * a n * b (n + h)‖)
    (hcount : (Fintype.card (Sigma J) : ℝ) ≤ Real.exp budget) :
    ∃ (q : K → Sigma J) (S : Finset G), S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-budget * Fintype.card K) * (sigma / 2 * Fintype.card G) ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k,
        (delta / 2) / (C * D) ≤
          ‖𝔼 n, T (u h k) n * Q (q k).1 n * R (q k).1 (q k).2 (n + h)‖ := by
  apply exists_fixed_model_partners H a b ea (fun h k => T (u h k)) Q R eb c d ha hb
    (fun h => shiftTestSeminormAt b T h ea)
    (fun i h => shiftTestSeminormAt (Q i) (translatedTestFamily T) (-h) (eb i))
    hdelta hsigma hC hD hc hd
  · intro h
    exact apply_nonneg _ _
  · intro i h
    exact apply_nonneg _ _
  · intro h _ k
    exact first_model_error_le_shiftTest b ea T hbcap hT h (u h k)
  · intro h _ k i
    exact second_model_error_le_shiftTest (Q i) (eb i) T (hQ i) hT h (u h k)
  · change shiftTestingSeminorm b T ea +
      ∑ i, ‖c i‖ * (𝔼 h, shiftTestSeminormAt (Q i) (translatedTestFamily T) (-h) (eb i)) ≤ _
    simpa only [mean_negated_shiftTest] using herror
  · exact hH
  · exact hcorr
  · exact hcount

theorem two_stage_model_precision_bound {G I ι : Type*}
    [AddCommGroup G] [Fintype G] [Fintype I]
    (b ea : G → ℂ) (Q eb : I → G → ℂ) (c : I → ℂ) (T : ι → G → ℂ)
    {C delta sigma : ℝ} (hC : 0 < C) (hdelta : 0 ≤ delta) (hsigma : 0 ≤ sigma)
    (hc : (∑ i, ‖c i‖) ≤ C)
    (ha : shiftTestingSeminorm b T ea ≤ sigma * delta / 8)
    (hb : ∀ i, shiftTestingSeminorm (Q i) (translatedTestFamily T) (eb i) ≤
      sigma * delta / (8 * C)) :
    shiftTestingSeminorm b T ea +
      ∑ i, ‖c i‖ * shiftTestingSeminorm (Q i) (translatedTestFamily T) (eb i) ≤ sigma * delta / 4 := by
  have hsecond : (∑ i, ‖c i‖ * shiftTestingSeminorm (Q i) (translatedTestFamily T) (eb i)) ≤
      sigma * delta / 8 := by
    calc
      _ ≤ ∑ i, ‖c i‖ * (sigma * delta / (8 * C)) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _))
      _ = (∑ i, ‖c i‖) * (sigma * delta / (8 * C)) := (Finset.sum_mul _ _ _).symm
      _ ≤ C * (sigma * delta / (8 * C)) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by field_simp
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exp_sub_two_le_quarter_exp (x : ℝ) : Real.exp (x - 2) ≤ Real.exp x / 4 := by
  have hfirst := exp_sub_one_le_half_exp (x - 1)
  have hsecond := exp_sub_one_le_half_exp x
  rw [show x - 1 - 1 = x - 2 by ring] at hfirst
  linarith

theorem exists_fixed_partners_power {G I K ι : Type*} {J : I → Type*}
    [AddCommGroup G] [Fintype G] [Fintype I] [∀ i, Fintype (J i)] [Fintype K]
    (H : Finset G) (a b ea : G → ℂ) (T : ι → G → ℂ) (u : G → K → ι)
    (Q : I → G → ℂ) (R : ∀ i, J i → G → ℂ)
    (eb : I → G → ℂ) (c : I → ℂ) (d : ∀ i, J i → ℂ)
    (ha : ∀ n, a n = (∑ i, c i * Q i n) + ea n)
    (hb : ∀ i n, b n = (∑ j, d i j * R i j n) + eb i n)
    {p q M : ℝ} (hp : 0 ≤ p) (hqp : q ≤ p) (hK : (Fintype.card K : ℝ) ≤ p)
    (hc : (∑ i, ‖c i‖) ≤ Real.exp p) (hd : ∀ i, (∑ j, ‖d i j‖) ≤ Real.exp p)
    (hT : ∀ t n, ‖T t n‖ ≤ 1) (hbcap : ∀ n, ‖b n‖ ≤ M)
    (hQ : ∀ i n, ‖Q i n‖ ≤ 1)
    (herror : shiftTestingSeminorm b T ea +
      ∑ i, ‖c i‖ * shiftTestingSeminorm (Q i) (translatedTestFamily T) (eb i) ≤ Real.exp (-(2 * q + 2)))
    (hH : Real.exp (-q) * Fintype.card G ≤ (H.card : ℝ))
    (hcorr : ∀ h ∈ H, ∀ k, Real.exp (-q) ≤ ‖𝔼 n, T (u h k) n * a n * b (n + h)‖)
    (hcount : (Fintype.card (Sigma J) : ℝ) ≤ Real.exp p) :
    ∃ (q : K → Sigma J) (S : Finset G), S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-((p + 2) ^ 2)) * Fintype.card G ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k, Real.exp (-((p + 2) ^ 2)) ≤
        ‖𝔼 n, T (u h k) n * Q (q k).1 n * R (q k).1 (q k).2 (n + h)‖ := by
  have hquarter : Real.exp (-(2 * q + 2)) ≤ Real.exp (-q) * Real.exp (-q) / 4 := by
    rw [← Real.exp_add]
    convert exp_sub_two_le_quarter_exp (-q + -q) using 1
    congr 1
    ring
  obtain ⟨choice, S, hsub, hSn, hsize, hbias⟩ := exists_fixed_partners_of_shift_models
    H a b ea T u Q R eb c d ha hb (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _) (Real.exp_pos _) hc hd hT hbcap hQ (herror.trans hquarter) hH hcorr hcount
  have hsize' : Real.exp (-((p + 2) ^ 2)) ≤
      Real.exp (-p * Fintype.card K) * (Real.exp (-q) / 2) := by
    calc
      _ ≤ Real.exp ((-p * Fintype.card K + -q) - 1) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hK hp, sq_nonneg p]
      _ ≤ Real.exp (-p * Fintype.card K + -q) / 2 := exp_sub_one_le_half_exp _
      _ = _ := by rw [Real.exp_add]; ring
  have hbias' : Real.exp (-((p + 2) ^ 2)) ≤
      (Real.exp (-q) / 2) / (Real.exp p * Real.exp p) := by
    apply (le_div_iff₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
    calc
      _ = Real.exp (-((p + 2) ^ 2) + (p + p)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-q - 1) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p])
      _ ≤ Real.exp (-q) / 2 := exp_sub_one_le_half_exp _
  refine ⟨choice, S, hsub, hSn, ?_, fun h hh k => hbias'.trans (hbias h hh k)⟩
  exact (mul_le_mul_of_nonneg_right hsize' (Nat.cast_nonneg _)).trans
    (by simpa only [mul_assoc] using hsize)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InverseSqrtMoment
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem inverse_max_le_inverse_sqrt_product {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (max a b)⁻¹ ≤ (Real.sqrt a)⁻¹ * (Real.sqrt b)⁻¹ := by
  have hs : 0 < Real.sqrt a * Real.sqrt b := mul_pos (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)
  rw [← mul_inv]
  apply (inv_le_inv₀ (lt_max_of_lt_left ha) hs).mpr
  have hm : 0 ≤ max a b := (lt_max_of_lt_left ha).le
  have hab : a * b ≤ (max a b) ^ 2 := by
    nlinarith [mul_le_mul (le_max_left a b) (le_max_right a b) hb.le hm]
  have heq : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by
    rw [mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  nlinarith

noncomputable def unitInverseSqrt (x : ℝ) : ℝ :=
  (Set.Ioc (0 : ℝ) 1).indicator (fun x => (Real.sqrt x)⁻¹) x

theorem unitInverseSqrt_eq_rpow : unitInverseSqrt =
    (Set.Ioc (0 : ℝ) 1).indicator (fun x => x ^ (-1 / 2 : ℝ)) := by
  funext x
  by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
  · simp only [unitInverseSqrt, Set.indicator_of_mem hx]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow]
  · simp only [unitInverseSqrt, Set.indicator_of_notMem hx]

theorem unitInverseSqrt_nonneg (x : ℝ) : 0 ≤ unitInverseSqrt x :=
  Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) x

theorem unitInverseSqrt_integrable : Integrable unitInverseSqrt := by
  rw [unitInverseSqrt_eq_rpow]
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
      (by norm_num : (-1 : ℝ) < -1 / 2)).1

theorem unitInverseSqrt_mass : (∫ x, unitInverseSqrt x) = 2 := by
  rw [unitInverseSqrt_eq_rpow, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  norm_num

variable {ι : Type*} [Fintype ι]

noncomputable def unitBoxInverseSqrt (x : ι → ℝ) : ℝ := ∏ i, unitInverseSqrt (x i)

theorem unitBoxInverseSqrt_integrable : Integrable (unitBoxInverseSqrt (ι := ι)) :=
  Integrable.fintype_prod (fun _ => unitInverseSqrt_integrable)

theorem unitBoxInverseSqrt_mass : (∫ x : ι → ℝ, unitBoxInverseSqrt x) = 2 ^ Fintype.card ι := by
  unfold unitBoxInverseSqrt
  rw [integral_fintype_prod_volume_eq_prod]
  simp only [unitInverseSqrt_mass, Finset.prod_const, Finset.card_univ]

theorem unitBoxInverseSqrt_eq (x : ι → ℝ) (hx : ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1) :
    unitBoxInverseSqrt x = (Real.sqrt (∏ i, x i))⁻¹ := by
  unfold unitBoxInverseSqrt
  simp only [unitInverseSqrt, Set.indicator_of_mem (hx _)]
  rw [Finset.prod_inv_distrib, Real.sqrt_prod _ (fun i _ => (hx i).1.le)]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxTestSmoothing
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def boxTestAverage (δ : ℝ) (φ : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  kernelAverage volume (boxProbabilityWindow (fun _ => δ)) φ

theorem boxTestAverage_translate (δ : ℝ) (φ : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    boxTestAverage δ φ x = ∫ u, boxProbabilityWindow (fun _ => δ) 0 u * φ (x + u) := by
  rw [boxTestAverage, boxAverage_eq_translate]
  simp only [add_comm]

noncomputable def boxTestLipschitz (δ : ℝ) (hδ : 0 < δ) : ℝ≥0 :=
  boxWindowTranslationBound (fun _ : ι => δ) (fun _ => hδ)

theorem boxTestLipschitz_coe (δ : ℝ) (hδ : 0 < δ) :
    (boxTestLipschitz (ι := ι) δ hδ : ℝ) = 2 * Fintype.card ι / δ := by
  change (∑ _ : ι, 2 / δ) = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem boxTestAverage_lipschitz [DecidableEq ι] (δ : ℝ) (hδ : 0 < δ)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    LipschitzWith (boxTestLipschitz (ι := ι) δ hδ) (boxTestAverage δ φ) := by
  have h := boxAverage_lipschitz (fun _ : ι => δ) (fun _ => hδ) φ 1
    hφ.aestronglyMeasurable hbound
  simp only [one_mul] at h
  exact h

theorem boxTestAverage_norm_le (δ : ℝ) (hδ : 0 < δ) (φ : (ι → ℝ) → ℝ)
    (hbound : ∀ x, ‖φ x‖ ≤ 1) (x : ι → ℝ) : ‖boxTestAverage δ φ x‖ ≤ 1 := by
  have hp (t : ι → ℝ) : ‖boxProbabilityWindow (fun _ => δ) x t * φ t‖ ≤
      boxProbabilityWindow (fun _ => δ) x t := by
    rw [norm_mul, Real.norm_of_nonneg (boxProbabilityWindow_nonneg _ (fun _ => hδ) _ _)]
    exact (mul_le_mul_of_nonneg_left (hbound t)
      (boxProbabilityWindow_nonneg _ (fun _ => hδ) _ _)).trans_eq (mul_one _)
  have h := norm_integral_le_of_norm_le (boxProbabilityWindow_integrable (fun _ => δ) x)
    (Filter.Eventually.of_forall hp)
  exact h.trans_eq (boxProbabilityWindow_mass _ (fun _ => hδ) x)

theorem boxProbabilityWindow_support_dist (δ : ℝ) (hδ : 0 < δ) (u : ι → ℝ)
    (hu : boxProbabilityWindow (fun _ => δ) 0 u ≠ 0) : dist u 0 ≤ δ := by
  apply (dist_pi_le_iff hδ.le).mpr
  intro i
  have hi : normalizedIntervalWindow δ 0 (u i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hu i (Finset.mem_univ i)
  have hui : u i ∈ Set.Ioc (0 : ℝ) δ := by
    by_contra hnot
    apply hi
    simp only [normalizedIntervalWindow, intervalWindow, zero_add, Set.indicator_of_notMem hnot, zero_div]
  simpa only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_pos hui.1] using hui.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.EuclideanDerivativeLattice
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def coordinateScaleEquiv {ι : Type*} (d : ι → ℝ) (hd : ∀ i, d i ≠ 0) :
    (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun x i := d i * x i
  invFun x i := x i / d i
  left_inv x := by funext i; exact mul_div_cancel_left₀ (x i) (hd i)
  right_inv x := by funext i; exact mul_div_cancel₀ (x i) (hd i)
  map_add' x y := by funext i; exact mul_add _ _ _
  map_smul' c x := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem coordinateScaleEquiv_apply {ι : Type*} (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (x : ι → ℝ) (i : ι) : coordinateScaleEquiv d hd x i = d i * x i := rfl

@[simp] theorem coordinateScaleEquiv_symm_apply {ι : Type*} (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (x : ι → ℝ) (i : ι) : (coordinateScaleEquiv d hd).symm x i = x i / d i := rfl

noncomputable def derivativeShearEquiv {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (Y : E →ₗ[ℝ] F) (A : F ≃ₗ[ℝ] F) :
    (E × F) ≃ₗ[ℝ] (E × F) where
  toFun x := (x.1, Y x.1 - A x.2)
  invFun x := (x.1, A.symm (Y x.1 - x.2))
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    refine Prod.ext ?_ ?_
    · rfl
    · change Y (x.1 + y.1) - A (x.2 + y.2) = (Y x.1 - A x.2) + (Y y.1 - A y.2)
      rw [map_add, map_add]
      abel
  map_smul' c x := by
    refine Prod.ext ?_ ?_
    · rfl
    · change Y (c • x.1) - A (c • x.2) = c • (Y x.1 - A x.2)
      rw [map_smul, map_smul, smul_sub]

@[simp] theorem derivativeShearEquiv_apply {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (Y : E →ₗ[ℝ] F) (A : F ≃ₗ[ℝ] F) (x : E × F) :
    derivativeShearEquiv Y A x = (x.1, Y x.1 - A x.2) := rfl

noncomputable def derivativeLatticeEquiv {σ κ : Type*}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) :
    ((σ → ℝ) × (κ → ℝ)) ≃ₗ[ℝ] ((σ → ℝ) × (κ → ℝ)) :=
  ((LinearEquiv.refl ℝ (σ → ℝ)).prodCongr
    (coordinateScaleEquiv (fun _ : κ => (l : ℝ)⁻¹) (fun _ => inv_ne_zero (by exact_mod_cast hl.ne')))).trans
    ((derivativeShearEquiv Y A).trans
      ((coordinateScaleEquiv (fun i => (T i)⁻¹) (fun i => inv_ne_zero (hT i))).prodCongr
        (coordinateScaleEquiv scale hscale)))

theorem derivativeLatticeEquiv_apply {σ κ : Type*}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (x : (σ → ℝ) × (κ → ℝ)) :
    derivativeLatticeEquiv T hT scale hscale Y A l hl x =
      (fun i => x.1 i / T i, fun j => scale j * (Y x.1 - A (fun k => x.2 k / l)) j) := by
  simp only [derivativeLatticeEquiv, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, derivativeShearEquiv_apply]
  refine Prod.ext ?_ ?_
  · funext i
    simp only [coordinateScaleEquiv_apply, div_eq_mul_inv, mul_comm]
  · funext j
    have he : coordinateScaleEquiv (fun _ : κ => (l : ℝ)⁻¹)
        (fun _ => inv_ne_zero (by exact_mod_cast hl.ne')) x.2 = (fun k => x.2 k / l) := by
      funext k
      simp only [coordinateScaleEquiv_apply, div_eq_mul_inv, mul_comm]
    exact congrArg (fun v : κ → ℝ => scale j * (Y x.1 - A v) j) he

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {σ κ : Type*} [Fintype σ] [Fintype κ]

noncomputable def standardProductBasis :
    Basis (σ ⊕ κ) ℝ ((σ → ℝ) × (κ → ℝ)) :=
  (Pi.basisFun ℝ σ).prod (Pi.basisFun ℝ κ)

theorem standardProductBasis_mem_iff (x : (σ → ℝ) × (κ → ℝ)) :
    x ∈ Submodule.span ℤ (Set.range (standardProductBasis (σ := σ) (κ := κ))) ↔
      x.1 ∈ realIntegerGrid ∧ x.2 ∈ realIntegerGrid := by
  rw [(standardProductBasis (σ := σ) (κ := κ)).mem_span_iff_repr_mem ℤ x]
  constructor
  · intro h
    have h₁ : ∀ i : σ, ∃ n : ℤ, (n : ℝ) = x.1 i := by
      intro i
      simpa [standardProductBasis] using h (Sum.inl i)
    have h₂ : ∀ i : κ, ∃ n : ℤ, (n : ℝ) = x.2 i := by
      intro i
      simpa [standardProductBasis] using h (Sum.inr i)
    choose a ha using h₁
    choose b hb using h₂
    exact ⟨⟨a, funext ha⟩, ⟨b, funext hb⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ i
    cases i with
    | inl i => exact ⟨a i, by simpa [standardProductBasis] using congrFun ha i⟩
    | inr i => exact ⟨b i, by simpa [standardProductBasis] using congrFun hb i⟩

variable (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
  (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (l : ℕ) (hl : 0 < l)

noncomputable def derivativeLatticeBasis : Basis (σ ⊕ κ) ℝ ((σ → ℝ) × (κ → ℝ)) :=
  standardProductBasis.map (derivativeLatticeEquiv T hT scale hscale Y A l hl)

noncomputable def derivativeLattice : Submodule ℤ ((σ → ℝ) × (κ → ℝ)) :=
  Submodule.span ℤ (Set.range (derivativeLatticeBasis T hT scale hscale Y A l hl))

instance derivativeLattice_discrete : DiscreteTopology (derivativeLattice T hT scale hscale Y A l hl) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ
    (Set.range (derivativeLatticeBasis T hT scale hscale Y A l hl))))

instance derivativeLattice_full : IsZLattice ℝ (derivativeLattice T hT scale hscale Y A l hl) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ
    (Set.range (derivativeLatticeBasis T hT scale hscale Y A l hl))))

theorem derivativeLattice_mem_iff (v : (σ → ℝ) × (κ → ℝ)) :
    v ∈ derivativeLattice T hT scale hscale Y A l hl ↔
      ∃ h : σ → ℤ, ∃ z : κ → ℤ,
        v = derivativeLatticeEquiv T hT scale hscale Y A l hl
          (fun i => (h i : ℝ), fun j => (z j : ℝ)) := by
  change v ∈ Submodule.span ℤ (Set.range
    (standardProductBasis.map (derivativeLatticeEquiv T hT scale hscale Y A l hl))) ↔ _
  rw [← ZSpan.map]
  constructor
  · rintro ⟨x, hx, hxv⟩
    obtain ⟨⟨h, hh⟩, ⟨z, hz⟩⟩ := (standardProductBasis_mem_iff x).mp hx
    have he : x = ((fun i => (h i : ℝ)), (fun j => (z j : ℝ))) := Prod.ext hh.symm hz.symm
    exact ⟨h, z, hxv.symm.trans (congrArg (derivativeLatticeEquiv T hT scale hscale Y A l hl) he)⟩
  · rintro ⟨h, z, rfl⟩
    refine ⟨((fun i => (h i : ℝ)), (fun j => (z j : ℝ))), ?_, rfl⟩
    exact (standardProductBasis_mem_iff _).mpr ⟨⟨h, rfl⟩, ⟨z, rfl⟩⟩

theorem derivativeLattice_carrier [DecidableEq κ] :
    (derivativeLattice T hT scale hscale Y A l hl : Set ((σ → ℝ) × (κ → ℝ))) =
      derivativeGridPoints T scale Y (LinearMap.toMatrix' A.toLinearMap) l := by
  ext v
  change (v ∈ derivativeLattice T hT scale hscale Y A l hl) ↔ _
  rw [derivativeLattice_mem_iff]
  have hlr : (l : ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  constructor
  · rintro ⟨h, z, rfl⟩
    refine ⟨h, (fun j => (z j : ℝ) / l), ⟨z, ?_⟩, ?_⟩
    · funext j
      change (z j : ℝ) = (l : ℝ) * ((z j : ℝ) / l)
      field_simp
    · simp only [derivativeLatticeEquiv_apply, derivativeGridPoint, LinearMap.toMatrix'_mulVec,
        LinearEquiv.coe_coe]
  · rintro ⟨h, r, ⟨z, hz⟩, hv⟩
    have hdiv : (fun j => (z j : ℝ) / l) = r := by
      funext j
      have hj : (z j : ℝ) = (l : ℝ) * r j := congrFun hz j
      rw [hj]
      field_simp
    refine ⟨h, z, hv.trans ?_⟩
    simp only [derivativeLatticeEquiv_apply, derivativeGridPoint, LinearMap.toMatrix'_mulVec, hdiv,
      LinearEquiv.coe_coe]

end Erdos3

end

section

namespace Erdos3

variable {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]

omit [DecidableEq σ] [DecidableEq κ] in
theorem derivativeGridPoint_shift_bound
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) (scale : κ → ℝ)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (M : Matrix κ κ ℝ)
    (h : σ → ℤ) (r : κ → ℝ) (R : ℝ)
    (hR : ‖derivativeGridPoint T scale Y M h r‖ ≤ R) :
    ∀ i, |(h i : ℝ)| ≤ R * T i := by
  intro i
  have hi := (norm_le_pi_norm (derivativeGridPoint T scale Y M h r).1 i).trans
    ((norm_fst_le _).trans hR)
  change ‖(h i : ℝ) / T i‖ ≤ R at hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hT i)] at hi
  exact (div_le_iff₀ (hT i)).mp hi

theorem derivativeLattice_shortSpan_projection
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
    (shortVectorSpan (derivativeLattice T (fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne')
      scale hscale Y A l hl) R).map (LinearMap.fst ℝ (σ → ℝ) (κ → ℝ)) = ⊤ := by
  let hT0 : ∀ i, 0 < T i := fun i => lt_of_lt_of_le zero_lt_one (hT i)
  let e := coordinateScaleEquiv T (fun i => (hT0 i).ne')
  let π := e.toLinearMap.comp (LinearMap.fst ℝ (σ → ℝ) (κ → ℝ))
  let Λ := derivativeLattice T (fun i => (hT0 i).ne') scale hscale Y A l hl
  have hmap : (shortVectorSpan Λ R).map π = ⊤ := by
    apply shortVectorSpan_map_eq_top_of_dense_integer_images Λ π H T R δ hT hR
      (fun h hh => derivativeGridPoint_shift_bound T hT0 scale Y _ h (r h) R (hnorm h hh))
      hdense hlarge
    intro h hh
    refine ⟨derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h),
      ?_, hnorm h hh, ?_⟩
    · change _ ∈ Λ
      rw [← SetLike.mem_coe, derivativeLattice_carrier]
      exact derivativeGridPoint_mem T scale Y _ l h (r h) (hr h hh)
    · funext i
      change T i * ((h i : ℝ) / T i) = (h i : ℝ)
      exact mul_div_cancel₀ (h i : ℝ) (hT0 i).ne'
  have hmap' : ((shortVectorSpan Λ R).map (LinearMap.fst ℝ (σ → ℝ) (κ → ℝ))).map
      e.toLinearMap = ⊤ := by
    simpa only [← Submodule.map_comp] using hmap
  exact (Submodule.map_eq_top_iff (e := e)).mp hmap'

end Erdos3

end

section

namespace Erdos3

open Module

variable {σ κ : Type*} [Fintype σ] [Fintype κ]
  (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
  (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (l : ℕ) (hl : 0 < l)

noncomputable def euclideanDerivativeLatticeBasis :
    Basis (σ ⊕ κ) ℝ (EuclideanSpace ℝ (σ ⊕ κ)) :=
  (derivativeLatticeBasis T hT scale hscale Y A l hl).map productEuclideanEquiv

noncomputable def euclideanDerivativeLattice : Submodule ℤ (EuclideanSpace ℝ (σ ⊕ κ)) :=
  Submodule.span ℤ (Set.range (euclideanDerivativeLatticeBasis T hT scale hscale Y A l hl))

instance euclideanDerivativeLattice_discrete :
    DiscreteTopology (euclideanDerivativeLattice T hT scale hscale Y A l hl) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ
    (Set.range (euclideanDerivativeLatticeBasis T hT scale hscale Y A l hl))))

instance euclideanDerivativeLattice_full :
    IsZLattice ℝ (euclideanDerivativeLattice T hT scale hscale Y A l hl) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ
    (Set.range (euclideanDerivativeLatticeBasis T hT scale hscale Y A l hl))))

theorem euclideanDerivativeLattice_mem_iff (v : EuclideanSpace ℝ (σ ⊕ κ)) :
    v ∈ euclideanDerivativeLattice T hT scale hscale Y A l hl ↔
      productEuclideanEquiv.symm v ∈ derivativeLattice T hT scale hscale Y A l hl := by
  change v ∈ Submodule.span ℤ (Set.range
    ((derivativeLatticeBasis T hT scale hscale Y A l hl).map productEuclideanEquiv)) ↔ _
  rw [← ZSpan.map]
  constructor
  · rintro ⟨x, hx, hxv⟩
    change productEuclideanEquiv x = v at hxv
    rw [← hxv, LinearEquiv.symm_apply_apply]
    exact hx
  · intro hv
    exact ⟨productEuclideanEquiv.symm v, hv, productEuclideanEquiv.apply_symm_apply v⟩

theorem productEuclideanEquiv_mem_derivativeLattice (v : (σ → ℝ) × (κ → ℝ)) :
    productEuclideanEquiv v ∈ euclideanDerivativeLattice T hT scale hscale Y A l hl ↔
      v ∈ derivativeLattice T hT scale hscale Y A l hl := by
  rw [euclideanDerivativeLattice_mem_iff, LinearEquiv.symm_apply_apply]

theorem exists_bounded_euclideanDerivativeLattice_family [DecidableEq κ]
    (R : ℝ) (P : Finset ((σ → ℝ) × (κ → ℝ)))
    (hP : ∀ v ∈ P,
      v ∈ derivativeGridPoints T scale Y (LinearMap.toMatrix' A.toLinearMap) l ∧ ‖v‖ ≤ R) :
    ∃ Q : Finset (EuclideanSpace ℝ (σ ⊕ κ)), Q.card = P.card ∧
      ∀ v ∈ Q, v ∈ euclideanDerivativeLattice T hT scale hscale Y A l hl ∧
        ‖v‖ ≤ ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R := by
  classical
  refine ⟨P.image productEuclideanEquiv, Finset.card_image_of_injective _
    productEuclideanEquiv.injective, ?_⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  constructor
  · apply (productEuclideanEquiv_mem_derivativeLattice T hT scale hscale Y A l hl w).mpr
    rw [← SetLike.mem_coe, derivativeLattice_carrier]
    exact (hP w hw).1
  · exact (productEuclideanEquiv_norm_le w).trans
      (mul_le_mul_of_nonneg_left (hP w hw).2 (Nat.cast_nonneg _))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ShiftTestingGowers
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {H Ω : Type*} [Fintype H] [Fintype Ω]

theorem square_norm_mean_eq_cross_re (v : H → ℂ) :
    ‖𝔼 h, v h‖ ^ 2 = (𝔼 h, 𝔼 k, v h * star (v k)).re := by
  rw [← Fintype.expect_mul_expect, expect_star, mul_star_re_eq_norm_sq]

theorem mean_square_family_le_cross_norm (v : H → Ω → ℂ) :
    (𝔼 x, ‖𝔼 h, v h x‖ ^ 2) ≤ 𝔼 h, 𝔼 k, ‖𝔼 x, v h x * star (v k x)‖ := by
  simp_rw [square_norm_mean_eq_cross_re]
  rw [← expect_re, Finset.expect_comm]
  have hid (h : H) :
      (𝔼 x, 𝔼 k, v h x * star (v k x)) = 𝔼 k, 𝔼 x, v h x * star (v k x) :=
    Finset.expect_comm _ _ _
  simp_rw [hid, expect_re]
  apply Finset.expect_le_expect
  intro h _
  apply Finset.expect_le_expect
  intro k _
  rw [← expect_re]
  exact Complex.re_le_norm _

theorem finite_family_cauchy_schwarz [Nonempty Ω]
    (B : Ω → ℂ) (v : H → Ω → ℂ) {M : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) :
    ‖𝔼 x, B x * (𝔼 h, v h x)‖ ^ 2 ≤
      M ^ 2 * (𝔼 h, 𝔼 k, ‖𝔼 x, v h x * star (v k x)‖) := by
  have hcs := norm_expect_mul_star_sq_le B (fun x => star (𝔼 h, v h x))
  simp only [star_star, norm_star] at hcs
  have hBM : (𝔼 x, ‖B x‖ ^ 2) ≤ M ^ 2 :=
    (Finset.expect_le_expect (fun x _ =>
      pow_le_pow_left₀ (norm_nonneg _) (hB x) 2)).trans_eq (Fintype.expect_const _)
  exact hcs.trans ((mul_le_mul_of_nonneg_right hBM
    (Finset.expect_nonneg (fun x _ => sq_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (mean_square_family_le_cross_norm v) (sq_nonneg M)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem shift_phase_average (v B : G → ℂ) (L : G → G → ℂ) (a : G → ℂ)
    (ha : ∀ h, a h * (𝔼 x, v x * (B (x + h) * L h x)) =
      (‖𝔼 x, v x * (B (x + h) * L h x)‖ : ℂ)) :
    (𝔼 y, B y * (𝔼 h, a h * v (y - h) * L h (y - h))) =
      ((𝔼 h, ‖𝔼 x, v x * (B (x + h) * L h x)‖) : ℝ) := by
  have hmove (h : G) :
      a h * (𝔼 x, v x * (B (x + h) * L h x)) =
        𝔼 y, B y * (a h * v (y - h) * L h (y - h)) := by
    rw [Finset.mul_expect]
    apply Fintype.expect_equiv (Equiv.addRight h)
    intro x
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    ring
  calc
    _ = 𝔼 h, 𝔼 y, B y * (a h * v (y - h) * L h (y - h)) := by
      simp_rw [Finset.mul_expect]
      rw [Finset.expect_comm]
    _ = 𝔼 h, a h * (𝔼 x, v x * (B (x + h) * L h x)) := by simp_rw [← hmove]
    _ = _ := by simp_rw [ha]; simp [Fintype.expect_eq_sum_div_card]

theorem shift_phase_cross_norm (v : G → ℂ) (L : G → G → ℂ) (a : G → ℂ)
    (ha : ∀ h, ‖a h‖ = 1) (h k : G) :
    ‖𝔼 y, (a h * v (y - h) * L h (y - h)) *
      star (a k * v (y - k) * L k (y - k))‖ =
    ‖𝔼 x, v x * star (v (x + h - k)) * L h x * star (L k (x + h - k))‖ := by
  have hid : (a h * star (a k)) *
      (𝔼 x, v x * star (v (x + h - k)) * L h x * star (L k (x + h - k))) =
      𝔼 y, (a h * v (y - h) * L h (y - h)) *
        star (a k * v (y - k) * L k (y - k)) := by
    rw [Finset.mul_expect]
    apply Fintype.expect_equiv (Equiv.addRight h)
    intro x
    simp only [Equiv.coe_addRight, add_sub_cancel_right, star_mul]
    ring
  rw [← hid, norm_mul, norm_mul, norm_star, ha, ha, one_mul, one_mul]

theorem shifted_test_cauchy_schwarz (v B : G → ℂ) (L : G → G → ℂ)
    {M : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) :
    (𝔼 h, ‖𝔼 x, v x * (B (x + h) * L h x)‖) ^ 2 ≤
      M ^ 2 * (𝔼 h, 𝔼 k,
        ‖𝔼 x, v x * star (v (x + h - k)) * L h x * star (L k (x + h - k))‖) := by
  have hex (h : G) := exists_complex_unit_phase (𝔼 x, v x * (B (x + h) * L h x))
  choose a ha hphase using hex
  have hcs := finite_family_cauchy_schwarz B
    (fun h y => a h * v (y - h) * L h (y - h)) hB
  rw [shift_phase_average v B L a hphase, Complex.norm_real,
    Real.norm_of_nonneg (Finset.expect_nonneg (fun h _ => norm_nonneg _))] at hcs
  simpa only [shift_phase_cross_norm v L a ha] using hcs

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finite_absolute_cauchy_schwarz {H Ω : Type*} [Fintype H] [Fintype Ω]
    [Nonempty Ω] (B : Ω → ℂ) (v : H → Ω → ℂ) {M : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) :
    (𝔼 h, ‖𝔼 x, B x * v h x‖) ^ 2 ≤
      M ^ 2 * (𝔼 h, 𝔼 k, ‖𝔼 x, v h x * star (v k x)‖) := by
  choose a ha hphase using fun h => exists_complex_unit_phase (𝔼 x, B x * v h x)
  have havg : (𝔼 x, B x * (𝔼 h, a h * v h x)) =
      ((𝔼 h, ‖𝔼 x, B x * v h x‖) : ℝ) := by
    calc
      _ = 𝔼 h, a h * (𝔼 x, B x * v h x) := by
        simp_rw [Finset.mul_expect]
        rw [Finset.expect_comm]
        apply Finset.expect_congr rfl
        intro h _
        apply Finset.expect_congr rfl
        intro x _
        ring
      _ = _ := by simp_rw [hphase]; simp [Fintype.expect_eq_sum_div_card]
  have hcross (h k : H) :
      ‖𝔼 x, (a h * v h x) * star (a k * v k x)‖ =
        ‖𝔼 x, v h x * star (v k x)‖ := by
    have hid : (𝔼 x, (a h * v h x) * star (a k * v k x)) =
        (a h * star (a k)) * (𝔼 x, v h x * star (v k x)) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      simp only [star_mul]
      ring
    rw [hid, norm_mul, norm_mul, norm_star, ha, ha, one_mul, one_mul]
  have hcs := finite_family_cauchy_schwarz B (fun h x => a h * v h x) hB
  rw [havg, Complex.norm_real,
    Real.norm_of_nonneg (Finset.expect_nonneg (fun h _ => norm_nonneg _))] at hcs
  simpa only [hcross] using hcs

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G ι : Type*} [AddCommGroup G] [Fintype G] [Nonempty ι]

theorem exists_shift_tests_of_lt_seminorm (v B : G → ℂ) (T : ι → G → ℂ)
    {M a : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1)
    (ha : 0 ≤ a) (hlt : a < shiftTestingSeminorm B T v) :
    ∃ t : G → ι, a ^ 2 ≤ M ^ 2 * (𝔼 h, 𝔼 k,
      ‖𝔼 x, v x * star (v (x + h - k)) * T (t h) x * star (T (t k) (x + h - k))‖) := by
  let eta := (shiftTestingSeminorm B T v - a) / 2
  have heta : 0 < eta := by dsimp only [eta]; linarith
  obtain ⟨t, ht⟩ := exists_nearly_maximizing_shift_tests B T hB hT v heta
  have havg : a ≤ 𝔼 h, ‖𝔼 x, v x * (B (x + h) * T (t h) x)‖ := by
    dsimp only [eta] at ht
    linarith
  exact ⟨t, (pow_le_pow_left₀ ha havg 2).trans
    (shifted_test_cauchy_schwarz v B (fun h => T (t h)) hB)⟩

theorem exists_shift_tests_of_seminorm_large (v B : G → ℂ) (T : ι → G → ℂ)
    {M tau : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1)
    (htau : 0 < tau) (hlarge : tau ≤ shiftTestingSeminorm B T v) :
    ∃ t : G → ι, tau ^ 2 / 4 ≤ M ^ 2 * (𝔼 h, 𝔼 k,
      ‖𝔼 x, v x * star (v (x + h - k)) * T (t h) x * star (T (t k) (x + h - k))‖) := by
  obtain ⟨t, ht⟩ := exists_shift_tests_of_lt_seminorm v B T hB hT
    (a := tau / 2) (by positivity) (by linarith)
  exact ⟨t, (by convert ht using 1; ring)⟩

theorem shiftTestingSeminorm_sq_le_of_cross_bound (v B : G → ℂ) (T : ι → G → ℂ)
    {M D : ℝ} (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1) (hD : 0 ≤ D)
    (hcross : ∀ t : G → ι, (𝔼 h, 𝔼 k,
      ‖𝔼 x, v x * star (v (x + h - k)) * T (t h) x * star (T (t k) (x + h - k))‖) ≤ D) :
    (shiftTestingSeminorm B T v) ^ 2 ≤ M ^ 2 * D := by
  have hroot := Real.sq_sqrt (mul_nonneg (sq_nonneg M) hD)
  have hle : shiftTestingSeminorm B T v ≤ Real.sqrt (M ^ 2 * D) := by
    by_contra h
    have hlt := lt_of_not_ge h
    let a := (shiftTestingSeminorm B T v + Real.sqrt (M ^ 2 * D)) / 2
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hasmall : a < shiftTestingSeminorm B T v := by dsimp only [a]; linarith
    obtain ⟨t, ht⟩ := exists_shift_tests_of_lt_seminorm v B T hB hT ha hasmall
    have hu := ht.trans (mul_le_mul_of_nonneg_left (hcross t) (sq_nonneg M))
    have hbig : Real.sqrt (M ^ 2 * D) < a := by dsimp only [a]; linarith
    nlinarith [Real.sqrt_nonneg (M ^ 2 * D)]
  exact (pow_le_pow_left₀ (apply_nonneg _ _) hle 2).trans_eq hroot

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G ι : Type*} [AddCommGroup G] [Fintype G]

theorem shift_derivative_correlation_le_one (v : G → ℂ) (T : ι → G → ℂ)
    (hv : ∀ x, ‖v x‖ ≤ 1) (hT : ∀ i x, ‖T i x‖ ≤ 1) (i j : ι) (h k : G) :
    ‖𝔼 x, v x * star (v (x + h - k)) * T i x * star (T j (x + h - k))‖ ≤ 1 := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  simp only [norm_mul, norm_star]
  have hpair := (mul_le_of_le_one_left (norm_nonneg _) (hv x)).trans (hv (x + h - k))
  have htriple := (mul_le_of_le_one_left (norm_nonneg _) hpair).trans (hT i x)
  exact (mul_le_of_le_one_left (norm_nonneg _) htriple).trans (hT j _)

theorem shiftTestingSeminorm_gowers_lower [Nonempty ι] (s : ℕ)
    (v B : G → ℂ) (T : ι → G → ℂ) {M tau delta gamma : ℝ}
    (hM : 0 < M) (htau : 0 < tau) (hdelta : 0 ≤ delta) (hgamma : 0 ≤ gamma)
    (hv : ∀ x, ‖v x‖ ≤ 1) (hB : ∀ x, ‖B x‖ ≤ M) (hT : ∀ i x, ‖T i x‖ ≤ 1)
    (hlarge : tau ≤ shiftTestingSeminorm B T v)
    (hdet : ∀ (i j : ι) (a : G) (f : G → ℂ), (∀ x, ‖f x‖ ≤ 1) →
      delta ≤ ‖𝔼 x, f x * T i x * star (T j (x + a))‖ → gamma ≤ gowersNorm (s + 1) f) :
    gamma ^ (2 ^ (s + 1)) * (tau ^ 2 / (4 * M ^ 2) - delta) ≤
      gowersNorm (s + 2) v ^ (2 ^ (s + 2)) := by
  obtain ⟨t, ht⟩ := exists_shift_tests_of_seminorm_large v B T hB hT htau hlarge
  let C : G → G → ℝ := fun h k =>
    ‖𝔼 x, v x * star (v (x + h - k)) * T (t h) x * star (T (t k) (x + h - k))‖
  have hmean : tau ^ 2 / (4 * M ^ 2) ≤ 𝔼 h, 𝔼 k, C h k := by
    apply (div_le_iff₀ (show 0 < 4 * M ^ 2 by positivity)).mpr
    change tau ^ 2 / 4 ≤ M ^ 2 * (𝔼 h, 𝔼 k, C h k) at ht
    nlinarith only [ht]
  apply gowersNorm_pow_lower_of_pair_detector s v C hdelta hgamma
    (fun h k => shift_derivative_correlation_le_one v T hv hT (t h) (t k) h k) hmean
  intro h k hc
  apply hdet (t h) (t k) (h - k) (multiplicativeDerivative v (h - k))
  · intro x
    simp only [multiplicativeDerivative, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv x)).trans (hv _)
  · simpa only [C, multiplicativeDerivative, ← add_sub_assoc] using hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UnitBoxAmplitude
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

def positiveUnitBox (ι : Type*) := Set.univ.pi (fun _ : ι => Set.Ioc (0 : ℝ) 1)

theorem positiveUnitBox_measurable : MeasurableSet (positiveUnitBox ι) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioc)

noncomputable def unitBoxMeasure (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  volume.restrict (positiveUnitBox ι)

instance unitBoxMeasure_probability : IsProbabilityMeasure (unitBoxMeasure ι) := by
  constructor
  simp only [unitBoxMeasure, Measure.restrict_apply_univ, positiveUnitBox, Real.volume_pi_Ioc,
    sub_zero, ENNReal.ofReal_one, Finset.prod_const_one]

theorem unitBoxMeasure_ae : ∀ᵐ x ∂unitBoxMeasure ι, ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ := volume) (positiveUnitBox_measurable (ι := ι))] with x hx
  exact fun i => hx i (Set.mem_univ i)

theorem unitBoxInverseSqrt_indicator : unitBoxInverseSqrt (ι := ι) =
    (positiveUnitBox ι).indicator (fun x => (Real.sqrt (∏ i, x i))⁻¹) := by
  funext x
  by_cases hx : x ∈ positiveUnitBox ι
  · rw [Set.indicator_of_mem hx]
    exact unitBoxInverseSqrt_eq x (fun i => hx i (Set.mem_univ i))
  · rw [Set.indicator_of_notMem hx]
    have h : ¬ ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1 := by
      intro hall
      exact hx (fun i _ => hall i)
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Set.indicator_of_notMem hi _

theorem unitBox_inverse_sqrt_integrable :
    Integrable (fun x : ι → ℝ => (Real.sqrt (∏ i, x i))⁻¹) (unitBoxMeasure ι) := by
  apply (integrable_indicator_iff positiveUnitBox_measurable).mp
  rw [← unitBoxInverseSqrt_indicator]
  exact unitBoxInverseSqrt_integrable

theorem unitBox_inverse_sqrt_mass :
    (∫ x : ι → ℝ, (Real.sqrt (∏ i, x i))⁻¹ ∂unitBoxMeasure ι) = 2 ^ Fintype.card ι := by
  rw [unitBoxMeasure, ← integral_indicator positiveUnitBox_measurable,
    ← unitBoxInverseSqrt_indicator]
  exact unitBoxInverseSqrt_mass

noncomputable def pairedAmplitude (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  max (∏ i, p.1 i) (∏ i, p.2 i)

theorem pairedAmplitude_continuous : Continuous (pairedAmplitude (ι := ι)) := by
  unfold pairedAmplitude
  fun_prop

theorem pairedAmplitude_pos_ae :
    ∀ᵐ p ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι), 0 < pairedAmplitude p := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (unitBoxMeasure_ae (ι := ι))] with p hp
  exact lt_max_of_lt_left (Finset.prod_pos (fun i _ => (hp i).1))

theorem pairedAmplitude_inverse_bound :
    ∀ᵐ p ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι),
      (pairedAmplitude p)⁻¹ ≤ (Real.sqrt (∏ i, p.1 i))⁻¹ * (Real.sqrt (∏ i, p.2 i))⁻¹ := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (unitBoxMeasure_ae (ι := ι)),
    Measure.quasiMeasurePreserving_snd.ae (unitBoxMeasure_ae (ι := ι))] with p hp hq
  exact inverse_max_le_inverse_sqrt_product (Finset.prod_pos (fun i _ => (hp i).1))
    (Finset.prod_pos (fun i _ => (hq i).1))

theorem pairedAmplitude_inverse_integrable :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) => (pairedAmplitude p)⁻¹)
      ((unitBoxMeasure ι).prod (unitBoxMeasure ι)) := by
  have hi := (unitBox_inverse_sqrt_integrable (ι := ι)).mul_prod
    (unitBox_inverse_sqrt_integrable (ι := ι))
  apply hi.mono' pairedAmplitude_continuous.measurable.inv.aestronglyMeasurable
  filter_upwards [pairedAmplitude_inverse_bound (ι := ι), pairedAmplitude_pos_ae (ι := ι)] with p hp hpos
  change ‖(pairedAmplitude p)⁻¹‖ ≤ _
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact hp

theorem pairedAmplitude_inverse_integral_le :
    (∫ p : (ι → ℝ) × (ι → ℝ), (pairedAmplitude p)⁻¹
      ∂(unitBoxMeasure ι).prod (unitBoxMeasure ι)) ≤ 4 ^ Fintype.card ι := by
  have hi := (unitBox_inverse_sqrt_integrable (ι := ι)).mul_prod
    (unitBox_inverse_sqrt_integrable (ι := ι))
  have h := integral_mono_ae (pairedAmplitude_inverse_integrable (ι := ι)) hi
    (pairedAmplitude_inverse_bound (ι := ι))
  rw [integral_prod_mul (fun x : ι → ℝ => (Real.sqrt (∏ i, x i))⁻¹)
    (fun x : ι → ℝ => (Real.sqrt (∏ i, x i))⁻¹), unitBox_inverse_sqrt_mass, ← mul_pow] at h
  norm_num only [show (2 : ℝ) * 2 = 4 by norm_num] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmoothedImageTest
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def mappedTest {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (U : Ω → X) (φ : X → ℝ) : ℝ := ∫ a, φ (U a) ∂μ

theorem mappedTest_integrable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → X) (hU : Measurable U)
    (φ : X → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    Integrable (fun a => φ (U a)) μ :=
  (integrable_const (1 : ℝ)).mono' (hφ.comp hU).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun a => hbound (U a)))

theorem mappedTest_norm_le {Ω X : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ω → X) (φ : X → ℝ)
    (hbound : ∀ x, ‖φ x‖ ≤ 1) : ‖mappedTest μ U φ‖ ≤ μ.real Set.univ := by
  have h := norm_integral_le_of_norm_le (integrable_const (1 : ℝ) (μ := μ))
    (Filter.Eventually.of_forall (fun a => hbound (U a)))
  simp only [integral_const, smul_eq_mul, mul_one] at h
  exact h

theorem mappedTest_shift_measurable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [SFinite μ] (U : Ω → (ι → ℝ)) (hU : Measurable U)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) :
    Measurable (fun z => mappedTest μ U (fun x => φ (x + z))) := by
  have hm : Measurable (fun p : Ω × (ι → ℝ) => φ (U p.1 + p.2)) :=
    hφ.comp ((hU.comp measurable_fst).add measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem coupled_mappedTest_difference {Ω X : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hmass : μ.real Set.univ ≤ 1)
    (U V : Ω → X) (hU : Measurable U) (hV : Measurable V)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : ∀ᵐ a ∂μ, dist (U a) (V a) ≤ ε)
    (φ : X → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1)
    (L : ℝ≥0) (hL : LipschitzWith L φ) :
    |mappedTest μ U φ - mappedTest μ V φ| ≤ L * ε := by
  have hiU := mappedTest_integrable μ U hU φ hφ hbound
  have hiV := mappedTest_integrable μ V hV φ hφ hbound
  have hp : ∀ᵐ a ∂μ, ‖φ (U a) - φ (V a)‖ ≤ (L : ℝ) * ε := by
    filter_upwards [hclose] with a ha
    have h := (hL.dist_le_mul (U a) (V a)).trans (mul_le_mul_of_nonneg_left ha L.coe_nonneg)
    simpa only [Real.dist_eq, Real.norm_eq_abs] using h
  have h := norm_integral_le_of_norm_le (integrable_const ((L : ℝ) * ε) (μ := μ)) hp
  rw [integral_sub hiU hiV, Real.norm_eq_abs, integral_const, smul_eq_mul] at h
  exact h.trans (by nlinarith [mul_nonneg L.coe_nonneg hε])

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

theorem mappedTest_box_average (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → (ι → ℝ)) (hU : Measurable U) (δ : ℝ)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    mappedTest μ U (boxTestAverage δ φ) =
      ∫ u, boxProbabilityWindow (fun _ => δ) 0 u * mappedTest μ U (fun x => φ (x + u)) := by
  have hi : Integrable (Function.uncurry
      (fun a u => boxProbabilityWindow (fun _ => δ) 0 u * φ (U a + u))) (μ.prod volume) :=
    ((boxProbabilityWindow_integrable (fun _ => δ) 0).comp_snd μ).mul_bdd
      (hφ.comp ((hU.comp measurable_fst).add measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound (U p.1 + p.2)))
  calc
    mappedTest μ U (boxTestAverage δ φ) =
        ∫ a, ∫ u, boxProbabilityWindow (fun _ => δ) 0 u * φ (U a + u) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with a
      exact boxTestAverage_translate δ φ (U a)
    _ = ∫ u, ∫ a, boxProbabilityWindow (fun _ => δ) 0 u * φ (U a + u) ∂μ :=
      integral_integral_swap hi
    _ = ∫ u, boxProbabilityWindow (fun _ => δ) 0 u * mappedTest μ U (fun x => φ (x + u)) := by
      apply integral_congr_ae
      filter_upwards [] with u
      exact integral_const_mul _ _

theorem mappedTest_box_error (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : Ω → (ι → ℝ)) (hU : Measurable U) (δ : ℝ) (hδ : 0 < δ) (H : ℝ≥0)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1)
    (hmove : ∀ z, |mappedTest μ U (fun x => φ (x + z)) - mappedTest μ U φ| ≤ H * dist z 0) :
    |mappedTest μ U (boxTestAverage δ φ) - mappedTest μ U φ| ≤ H * δ := by
  let k := boxProbabilityWindow (fun _ : ι => δ) 0
  let A := fun z => mappedTest μ U (fun x => φ (x + z))
  let I := mappedTest μ U φ
  have hk : Integrable k := boxProbabilityWindow_integrable _ _
  have ha : Integrable (fun u => k u * A u) := hk.mul_bdd
    (mappedTest_shift_measurable μ U hU φ hφ).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => mappedTest_norm_le μ U (fun x => φ (x + z))
      (fun x => hbound (x + z))))
  have hconst : (∫ u, k u * I) = I := by
    rw [integral_mul_const, boxProbabilityWindow_mass _ (fun _ => hδ), one_mul]
  have heq : mappedTest μ U (boxTestAverage δ φ) - I = ∫ u, k u * A u - k u * I := by
    rw [integral_sub ha (hk.mul_const I), hconst]
    rw [mappedTest_box_average μ U hU δ φ hφ hbound]
  have hpoint (u : ι → ℝ) : ‖k u * A u - k u * I‖ ≤ k u * ((H : ℝ) * δ) := by
    by_cases hzero : k u = 0
    · simp only [hzero, zero_mul, sub_self, norm_zero, le_refl]
    · have hdist := boxProbabilityWindow_support_dist δ hδ u hzero
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (boxProbabilityWindow_nonneg _ (fun _ => hδ) _ _),
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((hmove u).trans (mul_le_mul_of_nonneg_left hdist H.coe_nonneg))
        (boxProbabilityWindow_nonneg _ (fun _ => hδ) _ _)
  have h := norm_integral_le_of_norm_le (hk.mul_const ((H : ℝ) * δ)) (Filter.Eventually.of_forall hpoint)
  rw [integral_mul_const, boxProbabilityWindow_mass _ (fun _ => hδ), one_mul, Real.norm_eq_abs] at h
  rw [heq]
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DiagonalDensityTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {ι : Type*}

noncomputable def inverseJacobian (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : ℝ :=
  |LinearMap.det A.symm.toLinearEquiv.toLinearMap|

theorem inverseJacobian_pos (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : 0 < inverseJacobian A :=
  abs_pos.mpr A.symm.toLinearEquiv.isUnit_det'.ne_zero

theorem inverseJacobian_eq (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    inverseJacobian A = |LinearMap.det A.toLinearEquiv.toLinearMap|⁻¹ := by
  unfold inverseJacobian
  rw [show A.symm.toLinearEquiv = A.toLinearEquiv.symm from rfl,
    LinearEquiv.det_coe_symm, abs_inv]

variable [Fintype ι]

theorem inverse_map_volume (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    Measure.map A.symm volume = ENNReal.ofReal ((inverseJacobian A)⁻¹) • volume := by
  have h := Real.map_linearMap_volume_pi_eq_smul_volume_pi
    A.symm.toLinearEquiv.isUnit_det'.ne_zero
  simpa only [inverseJacobian, abs_inv, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv] using h

theorem integral_comp_inverse_linear (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (f : (ι → ℝ) → ℝ) :
    (∫ x, f (A.symm x)) = (inverseJacobian A)⁻¹ * ∫ x, f x := by
  have h := A.symm.toHomeomorph.measurableEmbedding.integral_map (μ := volume) f
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [inverse_map_volume, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (inverseJacobian_pos A).le)] at h
  exact h.symm

noncomputable def linearDensityPullback (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : ℝ := inverseJacobian A * f (A.symm x)

theorem linearDensityPullback_measurable (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    {f : (ι → ℝ) → ℝ} (hf : Measurable f) : Measurable (linearDensityPullback A f) :=
  measurable_const.mul (hf.comp A.symm.continuous.measurable)

omit [Fintype ι] in
theorem linearDensityPullback_nonneg (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ι → ℝ) :
    0 ≤ linearDensityPullback A f x := mul_nonneg (inverseJacobian_pos A).le (hf _)

theorem linearDensityPullback_integrable (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    {f : (ι → ℝ) → ℝ} (hf : Integrable f) : Integrable (linearDensityPullback A f) := by
  have hm : Integrable f (Measure.map A.symm volume) := by
    rw [inverse_map_volume]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (A.symm.toHomeomorph.measurableEmbedding.integrable_map_iff.mp hm).const_mul _

theorem linearDensityPullback_integral (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (f : (ι → ℝ) → ℝ) : (∫ x, linearDensityPullback A f x) = ∫ x, f x := by
  unfold linearDensityPullback
  rw [integral_const_mul, integral_comp_inverse_linear, ← mul_assoc,
    mul_inv_cancel₀ (inverseJacobian_pos A).ne', one_mul]

theorem linearDensityPullback_test_integral (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))
    (f φ : (ι → ℝ) → ℝ) :
    (∫ x, linearDensityPullback A f x * φ x) = ∫ u, f u * φ (A u) := by
  have heq (x : ι → ℝ) : linearDensityPullback A f x * φ x =
      linearDensityPullback A (fun u => f u * φ (A u)) x := by
    simp only [linearDensityPullback, A.apply_symm_apply, mul_assoc]
  simp_rw [heq]
  exact linearDensityPullback_integral A _

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def linearBoxDensity (ℓ : ι → ℝ) (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    (ι → ℝ) → ℝ := linearDensityPullback A (boxProbabilityWindow ℓ 0)

noncomputable def linearBoxDensityCap (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : ℝ≥0 :=
  ⟨inverseJacobian A * ∏ i, 1 / ℓ i,
    mul_nonneg (inverseJacobian_pos A).le
      (Finset.prod_nonneg (fun i _ => div_nonneg zero_le_one (hℓ i).le))⟩

theorem linearBoxDensity_measurable (ℓ : ι → ℝ) (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    Measurable (linearBoxDensity ℓ A) :=
  linearDensityPullback_measurable A (boxProbabilityWindow_measurable ℓ 0)

theorem linearBoxDensity_integrable (ℓ : ι → ℝ) (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    Integrable (linearBoxDensity ℓ A) :=
  linearDensityPullback_integrable A (boxProbabilityWindow_integrable ℓ 0)

theorem linearBoxDensity_mass (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : (∫ x, linearBoxDensity ℓ A x) = 1 := by
  unfold linearBoxDensity
  rw [linearDensityPullback_integral, boxProbabilityWindow_mass ℓ hℓ]

theorem linearBoxDensity_mem_Icc (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (x : ι → ℝ) :
    linearBoxDensity ℓ A x ∈ Set.Icc (0 : ℝ) (linearBoxDensityCap ℓ hℓ A) :=
  ⟨linearDensityPullback_nonneg A (boxProbabilityWindow_nonneg ℓ hℓ 0) x,
    mul_le_mul_of_nonneg_left (boxProbabilityWindow_cap ℓ hℓ 0 (A.symm x))
      (inverseJacobian_pos A).le⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, a i ≠ 0)

theorem diagonalDensityTransport_det :
    LinearMap.det (coordinateScaleEquiv a ha).toLinearMap = ∏ i, a i := by
  classical
  have hm : LinearMap.toMatrix' (coordinateScaleEquiv a ha).toLinearMap = Matrix.diagonal a := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [LinearMap.toMatrix'_apply, coordinateScaleEquiv_apply]
    · simp [LinearMap.toMatrix'_apply, coordinateScaleEquiv_apply, hij]
  rw [← LinearMap.det_toMatrix', hm, Matrix.det_diagonal]

noncomputable def diagonalDensityTransport (f : (ι → ℝ) → ℝ) : (ι → ℝ) → ℝ :=
  linearDensityPullback (coordinateScaleEquiv a ha).toContinuousLinearEquiv f

theorem diagonalDensityTransport_eq (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    diagonalDensityTransport a ha f x = |∏ i, a i|⁻¹ * f (fun i => x i / a i) := by
  unfold diagonalDensityTransport linearDensityPullback
  rw [inverseJacobian_eq]
  change |LinearMap.det (coordinateScaleEquiv a ha).toLinearMap|⁻¹ *
    f (fun i => x i / a i) = _
  rw [diagonalDensityTransport_det]

theorem diagonalDensityTransport_test_integral (f φ : (ι → ℝ) → ℝ) :
    (∫ x, diagonalDensityTransport a ha f x * φ x) =
      ∫ x, f x * φ (fun i => a i * x i) :=
  linearDensityPullback_test_integral (coordinateScaleEquiv a ha).toContinuousLinearEquiv f φ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IntegerPolynomialResidues
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerPolynomial_eval_residue {X : Type*} (p : MvPolynomial X ℤ)
    (m : ℕ) (x : X → ℤ) :
    ((MvPolynomial.eval x p : ℤ) : ZMod m) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod m)) (integerResidueMap X m x) p := by
  have heq : integerResidueMap X m x = (fun i => (x i : ZMod m)) := rfl
  rw [heq]
  simpa only [MvPolynomial.eval₂_id, RingHom.comp_id, Int.coe_castRingHom] using
    MvPolynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom (ZMod m)) x

theorem integerPolynomial_eval_congr {X : Type*} (p : MvPolynomial X ℤ)
    (m : ℕ) {x y : X → ℤ} (hxy : integerResidueMap X m x = integerResidueMap X m y) :
    ((MvPolynomial.eval x p : ℤ) : ZMod m) = ((MvPolynomial.eval y p : ℤ) : ZMod m) := by
  rw [integerPolynomial_eval_residue, integerPolynomial_eval_residue, hxy]

theorem integerPolynomial_eval_mod {X : Type*} (p : MvPolynomial X ℤ)
    (m : ℕ) {x y : X → ℤ} (hxy : ∀ i, x i % (m : ℤ) = y i % (m : ℤ)) :
    MvPolynomial.eval x p % (m : ℤ) = MvPolynomial.eval y p % (m : ℤ) :=
  (ZMod.intCast_eq_intCast_iff' _ _ m).mp
    (integerPolynomial_eval_congr p m ((integerResidueMap_eq_iff m x y).mpr hxy))

theorem integerBooleanCoefficient_residue {α : Type*} [DecidableEq α]
    (m : ℕ) (f : Finset α → ℤ) (s : Finset α) :
    ((booleanCoefficient f s : ℤ) : ZMod m) =
      booleanCoefficient (fun t => (f t : ZMod m)) s :=
  booleanCoefficient_map (Int.castRingHom (ZMod m)) f s

theorem integerBooleanCoefficient_congr {α : Type*} [DecidableEq α]
    (m : ℕ) (f g : Finset α → ℤ) (s : Finset α)
    (hfg : ∀ t ∈ s.powerset, (f t : ZMod m) = (g t : ZMod m)) :
    ((booleanCoefficient f s : ℤ) : ZMod m) = ((booleanCoefficient g s : ℤ) : ZMod m) := by
  rw [integerBooleanCoefficient_residue, integerBooleanCoefficient_residue]
  unfold booleanCoefficient
  apply Finset.sum_congr rfl
  intro t ht
  dsimp only
  rw [hfg t ht]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DenseCorrelationPairs
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_dense_level_set {H : Type*} [Fintype H] [Nonempty H]
    (f : H → ℝ) {a : ℝ} (ha : 0 ≤ a) (hf : ∀ h, f h ≤ 1) (hmean : a ≤ 𝔼 h, f h) :
    ∃ S : Finset H, a / 2 * Fintype.card H ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, a / 2 ≤ f h := by
  classical
  let S := Finset.univ.filter (fun h => a / 2 ≤ f h)
  have hpoint (h : H) : f h ≤ a / 2 + (if h ∈ S then (1 : ℝ) else 0) := by
    by_cases hs : h ∈ S
    · simp only [hs, ite_true]
      linarith [hf h]
    · simp only [hs, ite_false]
      have hsmall : f h < a / 2 := by simpa only [S, Finset.mem_filter,
        Finset.mem_univ, true_and, not_le] using hs
      linarith
  have hindicator : (𝔼 h, if h ∈ S then (1 : ℝ) else 0) =
      (S.card : ℝ) / Fintype.card H := by
    rw [Fintype.expect_eq_sum_div_card]
    simp
  have h := hmean.trans (Finset.expect_le_expect (fun h _ => hpoint h))
  rw [Finset.expect_add_distrib, Fintype.expect_const, hindicator] at h
  have hcard : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  refine ⟨S, ?_, fun h hh => (Finset.mem_filter.mp hh).2⟩
  apply (le_div_iff₀ hcard).mp
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_large_anchor_branch {I G : Type*} [Fintype I] [Fintype G] [Nonempty G]
    (anchor : I → G) (branch : I → Bool) {α : ℝ} (hα : 0 < α)
    (hsize : α * (Fintype.card G : ℝ) ^ 3 ≤ Fintype.card I) :
    ∃ (k : G) (b : Bool) (T : Finset I), T.Nonempty ∧
      α / 2 * (Fintype.card G : ℝ) ^ 2 ≤ (T.card : ℝ) ∧
      ∀ t ∈ T, anchor t = k ∧ branch t = b := by
  classical
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hb : Fintype.card (G × Bool) • (α / 2 * (Fintype.card G : ℝ) ^ 2) ≤
      (Fintype.card I : ℝ) := by
    calc
      _ = α * (Fintype.card G : ℝ) ^ 3 := by
        simp only [nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
        ring
      _ ≤ _ := hsize
  obtain ⟨⟨k, b⟩, hkb⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card
    (fun i => (anchor i, branch i)) hb
  let T := Finset.univ.filter (fun i => (anchor i, branch i) = (k, b))
  have hTsize : α / 2 * (Fintype.card G : ℝ) ^ 2 ≤ (T.card : ℝ) := hkb
  have hTpos : (0 : ℝ) < T.card := lt_of_lt_of_le (by positivity) hTsize
  refine ⟨k, b, T, Finset.card_pos.mp (by exact_mod_cast hTpos), hTsize, ?_⟩
  intro t ht
  exact Prod.mk.inj (Finset.mem_filter.mp ht).2

theorem exists_dense_first_fibers {I G : Type*} [Fintype G] [Nonempty G] [DecidableEq G]
    (T : Finset I) (a h : I → G) (hinj : Set.InjOn (fun i => (a i, h i)) (T : Set I))
    {ρ : ℝ} (hρ : 0 < ρ) (hsize : ρ * (Fintype.card G : ℝ) ^ 2 ≤ T.card) :
    ∃ A : Finset G, A.Nonempty ∧ ρ / 2 * (Fintype.card G : ℝ) ≤ (A.card : ℝ) ∧
      ∀ x ∈ A, ρ / 2 * (Fintype.card G : ℝ) ≤ ((T.filter (fun i => a i = x)).card : ℝ) := by
  classical
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  let F (x : G) := T.filter (fun i => a i = x)
  have hcard (x : G) : (F x).card ≤ Fintype.card G := by
    have hmap : Function.Injective (fun t : F x => h t.val) := by
      intro u v huv
      apply Subtype.ext
      apply hinj (Finset.mem_filter.mp u.property).1 (Finset.mem_filter.mp v.property).1
      exact Prod.ext ((Finset.mem_filter.mp u.property).2.trans (Finset.mem_filter.mp v.property).2.symm) huv
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hmap
  have hsum : ∑ x : G, (F x).card = T.card := by
    symm
    exact Finset.card_eq_sum_card_fiberwise (f := a) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  let density (x : G) := ((F x).card : ℝ) / Fintype.card G
  have hmean : ρ ≤ 𝔼 x, density x := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [density, ← Finset.sum_div, ← Nat.cast_sum, hsum]
    apply (le_div_iff₀ hN).mpr
    apply (le_div_iff₀ hN).mpr
    nlinarith only [hsize]
  have hunit (x : G) : density x ≤ 1 := by
    apply (div_le_iff₀ hN).mpr
    simpa only [one_mul] using (Nat.cast_le.mpr (hcard x) : ((F x).card : ℝ) ≤ Fintype.card G)
  obtain ⟨A, hAsize, hA⟩ := exists_dense_level_set density hρ.le hunit hmean
  have hApos : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hAsize
  refine ⟨A, Finset.card_pos.mp (by exact_mod_cast hApos), hAsize, ?_⟩
  intro x hx
  exact (le_div_iff₀ hN).mp (hA x hx)

theorem exists_dense_anchored_fibers {I G : Type*} [Fintype I] [Fintype G]
    [Nonempty G] [DecidableEq G] (a h k : I → G) (branch : I → Bool)
    (hinj : Function.Injective (fun i => (a i, h i, k i)))
    {α : ℝ} (hα : 0 < α) (hsize : α * (Fintype.card G : ℝ) ^ 3 ≤ Fintype.card I) :
    ∃ (anchor : G) (b : Bool) (T : Finset I) (A : Finset G), A.Nonempty ∧
      α / 4 * (Fintype.card G : ℝ) ≤ (A.card : ℝ) ∧
      (∀ t ∈ T, k t = anchor ∧ branch t = b) ∧
      Set.InjOn (fun i => (a i, h i)) (T : Set I) ∧
      ∀ x ∈ A, α / 4 * (Fintype.card G : ℝ) ≤ ((T.filter (fun i => a i = x)).card : ℝ) := by
  classical
  obtain ⟨anchor, b, T, _, hTsize, hT⟩ := exists_large_anchor_branch k branch hα hsize
  have hpair : Set.InjOn (fun i => (a i, h i)) (T : Set I) := by
    intro u hu v hv huv
    have hau : a u = a v := congrArg (fun z : G × G => z.1) huv
    have hhu : h u = h v := congrArg (fun z : G × G => z.2) huv
    apply hinj
    exact Prod.ext hau (Prod.ext hhu ((hT u hu).1.trans (hT v hv).1.symm))
  obtain ⟨A, hA, hAsize, hAfiber⟩ := exists_dense_first_fibers T a h hpair (by positivity) hTsize
  refine ⟨anchor, b, T, A, hA, ?_, hT, hpair, ?_⟩
  · convert hAsize using 1; ring
  · intro x hx
    convert hAfiber x hx using 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {H Ω : Type*} [Fintype H] [Fintype Ω]

theorem weighted_mean_square_eq_pair_correlation
    (p : FiniteProbabilityWeights Ω) (v : H → Ω → ℂ) :
    p.mean (fun x => ‖𝔼 h, v h x‖ ^ 2) =
      𝔼 h, 𝔼 k, (p.correlation (v h) (v k)).re := by
  have h := congrArg Complex.re (p.correlation_average_left v (fun x => 𝔼 k, v k x))
  rw [p.correlation_self, Complex.ofReal_re] at h
  simpa only [p.correlation_average_right, expect_re] using h

theorem exists_weighted_common_anchor [Nonempty H]
    (p : FiniteProbabilityWeights Ω) (v : H → Ω → ℂ) {a : ℝ}
    (ha : 0 ≤ a) (hv : ∀ h x, ‖v h x‖ ≤ 1)
    (hmean : ∀ h, a ≤ (p.complexMean (v h)).re) :
    ∃ (h₀ : H) (S : Finset H), a ^ 2 / 2 * Fintype.card H ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, a ^ 2 / 2 ≤ ‖p.correlation (v h) (v h₀)‖ := by
  have hmean' : a ≤ (p.complexMean (fun x => 𝔼 h, v h x)).re := by
    rw [p.complexMean_average, expect_re]
    exact (Fintype.expect_const a).symm.trans_le (Finset.expect_le_expect (fun h _ => hmean h))
  have hnorm := hmean'.trans (Complex.re_le_norm _)
  have henergy := (pow_le_pow_left₀ ha hnorm 2).trans
    (p.norm_complexMean_sq_le (fun x => 𝔼 h, v h x))
  rw [weighted_mean_square_eq_pair_correlation] at henergy
  rw [Finset.expect_comm] at henergy
  obtain ⟨h₀, _, hslice⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty henergy
  have hcap (h : H) : (p.correlation (v h) (v h₀)).re ≤ 1 :=
    (Complex.re_le_norm _).trans (p.norm_correlation_le_one _ _ (hv h) (hv h₀))
  obtain ⟨S, hcard, hS⟩ := exists_dense_level_set
    (fun h => (p.correlation (v h) (v h₀)).re) (sq_nonneg a) hcap hslice
  exact ⟨h₀, S, hcard, fun h hh => (hS h hh).trans (Complex.re_le_norm _)⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_common_anchor {H J : Type*} [Fintype H] [Nonempty H] [Fintype J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (v : H → ∀ j, Ω j → ℂ)
    {delta : ℝ} (hdelta : 0 < delta) (hv : ∀ h j x, ‖v h j x‖ ≤ 1)
    (hbias : ∀ h j, delta ≤ ‖(p j).complexMean (v h j)‖) :
    ∃ (h₀ : H) (S : Finset H),
      delta ^ (2 * Fintype.card J) / 2 * Fintype.card H ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ j, delta ^ (2 * Fintype.card J) / 2 ≤
        ‖(p j).correlation (v h j) (v h₀ j)‖ := by
  classical
  have hphase (h : H) (j : J) := exists_complex_unit_phase ((p j).complexMean (v h j))
  choose a ha hamean using hphase
  let V : H → (∀ j, Ω j) → ℂ := fun h x => ∏ j, a h j * v h j (x j)
  let q := FiniteProbabilityWeights.pi p
  have hV : ∀ h x, ‖V h x‖ ≤ 1 := by
    intro h x
    change ‖∏ j, a h j * v h j (x j)‖ ≤ 1
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro j _
    rw [norm_mul, ha, one_mul]
    exact hv h j (x j)
  have hmean (h : H) : delta ^ Fintype.card J ≤ (q.complexMean (V h)).re := by
    calc
      _ = ∏ _j : J, delta := by simp
      _ ≤ ∏ j, ‖(p j).complexMean (v h j)‖ :=
        Finset.prod_le_prod₀ (fun _ _ => hdelta.le) (fun coordinate _ => hbias h coordinate)
      _ = _ := by
        dsimp only [q, V]
        rw [FiniteProbabilityWeights.complexMean_pi_product p (fun j x => a h j * v h j x)]
        simp_rw [FiniteProbabilityWeights.complexMean_mul_left, hamean]
        rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hcorr (h k : H) : ‖q.correlation (V h) (V k)‖ =
      ∏ j, ‖(p j).correlation (v h j) (v k j)‖ := by
    dsimp only [q, V]
    rw [FiniteProbabilityWeights.correlation_pi_product p
      (fun j x => a h j * v h j x) (fun j x => a k j * v k j x), norm_prod]
    apply Finset.prod_congr rfl
    intro j _
    exact (p j).norm_correlation_mul_phases (v h j) (v k j) (ha h j) (ha k j)
  obtain ⟨h₀, S, hcard, hS⟩ := exists_weighted_common_anchor q V
    (pow_nonneg hdelta.le _) hV hmean
  have hpow : (delta ^ Fintype.card J) ^ 2 = delta ^ (2 * Fintype.card J) := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpow] at hcard hS
  refine ⟨h₀, S, hcard, ?_⟩
  intro h hh j
  have hprod : (∏ k, ‖(p k).correlation (v h k) (v h₀ k)‖) ≤
      ‖(p j).correlation (v h j) (v h₀ j)‖ := by
    have h := Finset.prod_le_prod_of_subset_of_le_one₀ (s := {j}) (t := Finset.univ)
      (f := fun k => ‖(p k).correlation (v h k) (v h₀ k)‖) (by simp)
      (fun k _ => norm_nonneg _) (fun k _ _ =>
        (p k).norm_correlation_le_one (v h k) (v h₀ k) (hv h k) (hv h₀ k))
    simpa only [Finset.prod_singleton] using h
  exact ((hS h hh).trans_eq (hcorr h h₀)).trans hprod

theorem exists_common_anchor_on_finset {I J : Type*} [Fintype J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] (H : Finset I) (hH : H.Nonempty)
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (v : I → ∀ j, Ω j → ℂ)
    {delta : ℝ} (hdelta : 0 < delta) (hv : ∀ h ∈ H, ∀ j x, ‖v h j x‖ ≤ 1)
    (hbias : ∀ h ∈ H, ∀ j, delta ≤ ‖(p j).complexMean (v h j)‖) :
    ∃ h₀ ∈ H, ∃ S ⊆ H,
      delta ^ (2 * Fintype.card J) / 2 * H.card ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ j, delta ^ (2 * Fintype.card J) / 2 ≤
        ‖(p j).correlation (v h j) (v h₀ j)‖ := by
  classical
  let : Nonempty H := ⟨⟨hH.choose, hH.choose_spec⟩⟩
  obtain ⟨h₀, S, hcard, hS⟩ := exists_common_anchor p (fun h : H => v h) hdelta
    (fun h => hv h h.property) (fun h => hbias h h.property)
  let S' := S.image (fun h : H => (h : I))
  have hcard' : S'.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  refine ⟨h₀, h₀.property, S', ?_, ?_, ?_⟩
  · intro h hh
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hh
    exact k.property
  · simpa only [hcard', Fintype.card_coe] using hcard
  · intro h hh j
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hh
    exact hS k hk j

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def partnerAnchorWeight {G : Type*} (U V Q : G → ℂ) (x : G) : ℂ :=
  U x * star (V x) * (Q x * star (Q x))

theorem partnerAnchorWeight_eq_norm_sq {G : Type*} (U V Q : G → ℂ) (x : G) :
    partnerAnchorWeight U V Q x = U x * star (V x) * (‖Q x‖ ^ 2 : ℝ) := by
  simp only [partnerAnchorWeight, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem partnerAnchorWeight_norm_le_one {G : Type*} (U V Q : G → ℂ)
    (hU : ∀ x, ‖U x‖ ≤ 1) (hV : ∀ x, ‖V x‖ ≤ 1) (hQ : ∀ x, ‖Q x‖ ≤ 1) (x : G) :
    ‖partnerAnchorWeight U V Q x‖ ≤ 1 := by
  simp only [partnerAnchorWeight, norm_mul, norm_star]
  have hleft := (mul_le_of_le_one_left (norm_nonneg _) (hU x)).trans (hV x)
  have hright := (mul_le_of_le_one_left (norm_nonneg _) (hQ x)).trans (hQ x)
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hleft).trans
    hright

theorem exists_fixed_partner_anchor {G K : Type*} [AddCommGroup G] [Fintype G] [Fintype K]
    (H : Finset G) (hH : H.Nonempty) (U : G → K → G → ℂ) (Q R : K → G → ℂ)
    {delta : ℝ} (hdelta : 0 < delta)
    (hU : ∀ h ∈ H, ∀ k x, ‖U h k x‖ ≤ 1)
    (hQ : ∀ k x, ‖Q k x‖ ≤ 1) (hR : ∀ k x, ‖R k x‖ ≤ 1)
    (hcorr : ∀ h ∈ H, ∀ k, delta ≤ ‖𝔼 x, U h k x * Q k x * R k (x + h)‖) :
    ∃ h0 ∈ H, ∃ S ⊆ H, S.Nonempty ∧
      delta ^ (2 * Fintype.card K) / 2 * H.card ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k, delta ^ (2 * Fintype.card K) / 2 ≤
        ‖𝔼 x, partnerAnchorWeight (U h k) (U h0 k) (Q k) x * R k (x + h) * star (R k (x + h0))‖ := by
  let v : G → K → G → ℂ := fun h k x => U h k x * Q k x * R k (x + h)
  have hv : ∀ h ∈ H, ∀ k x, ‖v h k x‖ ≤ 1 := by
    intro h hh k x
    simp only [v, norm_mul]
    have hpair := (mul_le_of_le_one_left (norm_nonneg _) (hU h hh k x)).trans (hQ k x)
    exact (mul_le_of_le_one_left (norm_nonneg _) hpair).trans (hR k (x + h))
  obtain ⟨h0, hh0, S, hsub, hsize, hanchor⟩ := exists_common_anchor_on_finset H hH
    (fun _ : K => FiniteProbabilityWeights.uniform G) v hdelta hv
    (fun h hh k => by simpa only [FiniteProbabilityWeights.uniform_complexMean] using hcorr h hh k)
  have hpos : (0 : ℝ) < S.card := by
    have hHpos : (0 : ℝ) < H.card := by exact_mod_cast hH.card_pos
    exact (mul_pos (by positivity) hHpos).trans_le hsize
  refine ⟨h0, hh0, S, hsub, Finset.card_pos.mp (by exact_mod_cast hpos), hsize, ?_⟩
  intro h hh k
  have heq : (FiniteProbabilityWeights.uniform G).correlation (v h k) (v h0 k) =
      𝔼 x, partnerAnchorWeight (U h k) (U h0 k) (Q k) x * R k (x + h) * star (R k (x + h0)) := by
    rw [FiniteProbabilityWeights.uniform_correlation]
    apply Finset.expect_congr rfl
    intro x _
    simp only [v, partnerAnchorWeight, star_mul]
    ring
  rw [← heq]
  exact hanchor h hh k

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_fixed_partner_anchor_power {G K : Type*}
    [AddCommGroup G] [Fintype G] [Fintype K]
    (H : Finset G) (hH : H.Nonempty) (U : G → K → G → ℂ) (Q R : K → G → ℂ)
    {p : ℝ} (hp : 0 ≤ p) (hK : (Fintype.card K : ℝ) ≤ p)
    (hsize : Real.exp (-p) * Fintype.card G ≤ (H.card : ℝ))
    (hU : ∀ h ∈ H, ∀ k n, ‖U h k n‖ ≤ 1)
    (hQ : ∀ k n, ‖Q k n‖ ≤ 1) (hR : ∀ k n, ‖R k n‖ ≤ 1)
    (hcorr : ∀ h ∈ H, ∀ k, Real.exp (-p) ≤ ‖𝔼 n, U h k n * Q k n * R k (n + h)‖) :
    ∃ h₀ ∈ H, ∃ S ⊆ H, S.Nonempty ∧
      Real.exp (-(2 * p ^ 2 + p + 1)) * Fintype.card G ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k, Real.exp (-(2 * p ^ 2 + p + 1)) ≤
        ‖𝔼 n, partnerAnchorWeight (U h k) (U h₀ k) (Q k) n *
          R k (n + h) * star (R k (n + h₀))‖ := by
  obtain ⟨h₀, hh₀, S, hsub, hSn, hlarge, hanchor⟩ :=
    exists_fixed_partner_anchor H hH U Q R (Real.exp_pos _) hU hQ hR hcorr
  have hweight : Real.exp (-(2 * p ^ 2 + 1)) ≤ Real.exp (-p) ^ (2 * Fintype.card K) / 2 := by
    rw [← Real.exp_nat_mul]
    calc
      _ ≤ Real.exp (((2 * Fintype.card K : ℕ) : ℝ) * -p - 1) := by
        apply Real.exp_le_exp.mpr
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hK hp]
      _ ≤ _ := exp_sub_one_le_half_exp _
  have hbias : Real.exp (-(2 * p ^ 2 + p + 1)) ≤ Real.exp (-p) ^ (2 * Fintype.card K) / 2 :=
    (Real.exp_le_exp.mpr (by linarith : -(2 * p ^ 2 + p + 1) ≤ -(2 * p ^ 2 + 1))).trans hweight
  refine ⟨h₀, hh₀, S, hsub, hSn, ?_, fun h hh k => hbias.trans (hanchor h hh k)⟩
  calc
    _ = Real.exp (-(2 * p ^ 2 + 1)) * (Real.exp (-p) * Fintype.card G) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp (-(2 * p ^ 2 + 1)) * H.card :=
      mul_le_mul_of_nonneg_left hsize (Real.exp_pos _).le
    _ ≤ (Real.exp (-p) ^ (2 * Fintype.card K) / 2) * H.card :=
      mul_le_mul_of_nonneg_right hweight (Nat.cast_nonneg _)
    _ ≤ S.card := hlarge

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_dense_correlation_pairs {I X : Type*} [Fintype I] [Nonempty I]
    [Fintype X] [Nonempty X] (B : X → ℂ) (v : I → X → ℂ) {δ : ℝ}
    (hδ : 0 < δ) (hB : ∀ x, ‖B x‖ ≤ 1) (hv : ∀ i x, ‖v i x‖ ≤ 1)
    (hcorr : ∀ i, δ ≤ ‖𝔼 x, B x * v i x‖) :
    ∃ P : Finset (I × I), P.Nonempty ∧
      δ ^ 2 / 2 * (Fintype.card I : ℝ) ^ 2 ≤ (P.card : ℝ) ∧
      ∀ t ∈ P, δ ^ 2 / 2 ≤ ‖𝔼 x, v t.1 x * star (v t.2 x)‖ := by
  have hmean : δ ≤ 𝔼 i, ‖𝔼 x, B x * v i x‖ := by
    simpa only [Fintype.expect_const] using
      Finset.expect_le_expect (s := Finset.univ) (fun i _ => hcorr i)
  have hcs := finite_absolute_cauchy_schwarz B v hB
  have hcross : δ ^ 2 ≤ 𝔼 t : I × I, ‖𝔼 x, v t.1 x * star (v t.2 x)‖ := by
    have h := (pow_le_pow_left₀ hδ.le hmean 2).trans hcs
    simpa only [one_pow, one_mul, ← Finset.univ_product_univ, Finset.expect_product] using h
  have hunit (t : I × I) : ‖𝔼 x, v t.1 x * star (v t.2 x)‖ ≤ 1 := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply (Finset.expect_le_expect _).trans_eq (Fintype.expect_const _)
    intro x _
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv t.1 x)).trans (hv t.2 x)
  obtain ⟨P, hsize, hP⟩ := exists_dense_level_set
    (fun t : I × I => ‖𝔼 x, v t.1 x * star (v t.2 x)‖) (sq_nonneg δ) hunit hcross
  have hsize' : δ ^ 2 / 2 * (Fintype.card I : ℝ) ^ 2 ≤ (P.card : ℝ) := by
    simpa only [Fintype.card_prod, Nat.cast_mul, pow_two] using hsize
  have hcard : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hsize'
  exact ⟨P, Finset.card_pos.mp (by exact_mod_cast hpos), hsize', hP⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PairedProductDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def densityMixture {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) (F : T → X → ℝ) (x : X) : ℝ := ∫ t, F t x ∂μ

theorem densityMixture_section_integrable {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) (F : T → X → ℝ) (C : T → ℝ) (hC : Integrable C μ)
    (hm : ∀ x, AEStronglyMeasurable (fun t => F t x) μ)
    (hbound : ∀ᵐ t ∂μ, ∀ x, ‖F t x‖ ≤ C t) (x : X) :
    Integrable (fun t => F t x) μ :=
  hC.mono' (hm x) (hbound.mono (fun _ ht => ht x))

theorem densityMixture_cap {T X : Type*} [MeasurableSpace T]
    (μ : Measure T) (F : T → X → ℝ) (C : T → ℝ) (hC : Integrable C μ)
    (hm : ∀ x, AEStronglyMeasurable (fun t => F t x) μ)
    (hbound : ∀ᵐ t ∂μ, ∀ x, F t x ∈ Set.Icc (0 : ℝ) (C t)) (x : X) :
    densityMixture μ F x ∈ Set.Icc (0 : ℝ) (∫ t, C t ∂μ) := by
  have hb : ∀ᵐ t ∂μ, ∀ y, ‖F t y‖ ≤ C t := hbound.mono fun t ht y => by
    rw [Real.norm_of_nonneg (ht y).1]
    exact (ht y).2
  exact ⟨integral_nonneg_of_ae (hbound.mono (fun _ ht => (ht x).1)),
    integral_mono_ae (densityMixture_section_integrable μ F C hC hm hb x) hC
      (hbound.mono (fun _ ht => (ht x).2))⟩

theorem densityMixture_lipschitz {T X : Type*} [MeasurableSpace T] [PseudoMetricSpace X]
    (μ : Measure T) (F : T → X → ℝ) (L : T → ℝ≥0)
    (hL : Integrable (fun t => (L t : ℝ)) μ)
    (hint : ∀ x, Integrable (fun t => F t x) μ)
    (hLip : ∀ᵐ t ∂μ, LipschitzWith (L t) (F t)) :
    LipschitzWith ⟨∫ t, (L t : ℝ) ∂μ, integral_nonneg (fun t => (L t).coe_nonneg)⟩
      (densityMixture μ F) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  change |(∫ t, F t x ∂μ) - ∫ t, F t y ∂μ| ≤ _
  rw [← integral_sub (hint x) (hint y)]
  have hb : ∀ᵐ t ∂μ, ‖F t x - F t y‖ ≤ (L t : ℝ) * dist x y := by
    filter_upwards [hLip] with t ht
    simpa only [Real.dist_eq, Real.norm_eq_abs] using ht.dist_le_mul x y
  have h := norm_integral_le_of_norm_le (hL.mul_const (dist x y)) hb
  rw [Real.norm_eq_abs, integral_mul_const] at h
  exact h

theorem densityMixture_joint_integrable {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure X) [IsProbabilityMeasure μ] [SFinite ν]
    (F : T → X → ℝ) (hm : Measurable (Function.uncurry F))
    (hF : ∀ᵐ t ∂μ, (∀ x, 0 ≤ F t x) ∧ Integrable (F t) ν ∧ (∫ x, F t x ∂ν) = 1) :
    Integrable (Function.uncurry F) (μ.prod ν) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨hF.mono (fun _ ht => ht.2.1), ?_⟩
  apply (integrable_const (1 : ℝ)).congr
  filter_upwards [hF] with t ht
  simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (ht.1 _)]
  exact ht.2.2.symm

theorem densityMixture_probability_density {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure X) [IsProbabilityMeasure μ] [SFinite ν]
    (F : T → X → ℝ) (hm : Measurable (Function.uncurry F))
    (hF : ∀ᵐ t ∂μ, (∀ x, 0 ≤ F t x) ∧ Integrable (F t) ν ∧ (∫ x, F t x ∂ν) = 1) :
    (∀ x, 0 ≤ densityMixture μ F x) ∧ Integrable (densityMixture μ F) ν ∧
      (∫ x, densityMixture μ F x ∂ν) = 1 := by
  have hi := densityMixture_joint_integrable μ ν F hm hF
  refine ⟨fun x => integral_nonneg_of_ae (hF.mono (fun _ ht => ht.1 x)),
    hi.integral_prod_right, ?_⟩
  change (∫ x, ∫ t, F t x ∂μ ∂ν) = 1
  rw [← integral_integral_swap hi]
  calc
    (∫ t, ∫ x, F t x ∂ν ∂μ) = ∫ _, (1 : ℝ) ∂μ :=
      integral_congr_ae (hF.mono (fun _ ht => ht.2.2))
    _ = 1 := by simp

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem densityMixture_l1_le {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure X) [SFinite μ] [SFinite ν]
    (F G : T → X → ℝ)
    (hF : Integrable (Function.uncurry F) (μ.prod ν))
    (hG : Integrable (Function.uncurry G) (μ.prod ν)) :
    (∫ x, ‖densityMixture μ F x - densityMixture μ G x‖ ∂ν) ≤
      ∫ t, ∫ x, ‖F t x - G t x‖ ∂ν ∂μ := by
  have hd : Integrable (Function.uncurry (fun t x => F t x - G t x)) (μ.prod ν) := hF.sub hG
  have hm : Integrable (fun x => densityMixture μ F x - densityMixture μ G x) ν :=
    hF.integral_prod_right.sub hG.integral_prod_right
  calc
    (∫ x, ‖densityMixture μ F x - densityMixture μ G x‖ ∂ν) ≤
        ∫ x, ∫ t, ‖F t x - G t x‖ ∂μ ∂ν := by
      apply integral_mono_ae hm.norm hd.integral_norm_prod_right
      filter_upwards [hF.prod_left_ae, hG.prod_left_ae] with x hfx hgx
      change Integrable (fun t => F t x) μ at hfx
      change Integrable (fun t => G t x) μ at hgx
      change ‖(∫ t, F t x ∂μ) - ∫ t, G t x ∂μ‖ ≤ _
      rw [← integral_sub hfx hgx]
      exact norm_integral_le_integral_norm _
    _ = ∫ t, ∫ x, ‖F t x - G t x‖ ∂ν ∂μ := (integral_integral_swap hd.norm).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem measurable_normalizedIntervalWindow {T : Type*} [MeasurableSpace T]
    (ℓ s t : T → ℝ) (hℓ : Measurable ℓ) (hs : Measurable s) (ht : Measurable t) :
    Measurable (fun u => normalizedIntervalWindow (ℓ u) (s u) (t u)) := by
  have hm : MeasurableSet {u | s u < t u ∧ t u ≤ s u + ℓ u} :=
    (measurableSet_lt hs ht).inter (measurableSet_le ht (hs.add hℓ))
  have hn : Measurable ({u | s u < t u ∧ t u ≤ s u + ℓ u}.indicator (fun _ : T => (1 : ℝ))) :=
    measurable_const.indicator hm
  exact hn.div hℓ

noncomputable def randomIntervalDensity {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (ℓ s : T → ℝ) : ℝ → ℝ :=
  densityMixture μ (fun t => normalizedIntervalWindow (ℓ t) (s t))

theorem randomIntervalDensity_cap {T : Type*} [MeasurableSpace T]
    (μ : Measure T) (ℓ s : T → ℝ) (hℓ : Measurable ℓ) (hs : Measurable s)
    (hpos : ∀ᵐ t ∂μ, 0 < ℓ t) (hi : Integrable (fun t => (ℓ t)⁻¹) μ) (x : ℝ) :
    randomIntervalDensity μ ℓ s x ∈ Set.Icc (0 : ℝ) (∫ t, (ℓ t)⁻¹ ∂μ) := by
  apply densityMixture_cap μ _ _ hi
  · intro y
    exact (measurable_normalizedIntervalWindow ℓ s (fun _ => y) hℓ hs measurable_const).aestronglyMeasurable
  · filter_upwards [hpos] with t ht
    intro y
    exact ⟨normalizedIntervalWindow_nonneg ht _ _, by simpa only [one_div] using normalizedIntervalWindow_le ht (s t) y⟩

theorem randomIntervalDensity_probability_density {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (ℓ s : T → ℝ)
    (hℓ : Measurable ℓ) (hs : Measurable s) (hpos : ∀ᵐ t ∂μ, 0 < ℓ t) :
    (∀ x, 0 ≤ randomIntervalDensity μ ℓ s x) ∧ Integrable (randomIntervalDensity μ ℓ s) ∧
      (∫ x, randomIntervalDensity μ ℓ s x) = 1 := by
  apply densityMixture_probability_density μ volume _
  · exact measurable_normalizedIntervalWindow _ _ _ (hℓ.comp measurable_fst)
      (hs.comp measurable_fst) measurable_snd
  · filter_upwards [hpos] with t ht
    exact ⟨normalizedIntervalWindow_nonneg ht _, normalizedIntervalWindow_integrable _ _,
      normalizedIntervalWindow_mass ht _⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem densityMixture_uniform_bound {T X : Type*} [MeasurableSpace T] [PseudoMetricSpace X]
    (μ : Measure T) [IsProbabilityMeasure μ] (F : T → X → ℝ) (C L : ℝ≥0)
    (hm : ∀ x, AEStronglyMeasurable (fun t => F t x) μ)
    (hF : ∀ᵐ t ∂μ, (∀ x, F t x ∈ Set.Icc (0 : ℝ) C) ∧ LipschitzWith L (F t)) :
    (∀ x, densityMixture μ F x ∈ Set.Icc (0 : ℝ) C) ∧ LipschitzWith L (densityMixture μ F) := by
  have hb : ∀ᵐ t ∂μ, ∀ x, ‖F t x‖ ≤ (C : ℝ) := by
    filter_upwards [hF] with t ht
    intro x
    rw [Real.norm_of_nonneg (ht.1 x).1]
    exact (ht.1 x).2
  have hi := densityMixture_section_integrable μ F (fun _ => (C : ℝ)) (integrable_const _) hm hb
  constructor
  · intro x
    have h := densityMixture_cap μ F (fun _ => (C : ℝ)) (integrable_const _) hm
      (hF.mono (fun _ ht => ht.1)) x
    simpa only [integral_const, probReal_univ, one_smul] using h
  · have h := densityMixture_lipschitz μ F (fun _ => L) (integrable_const _) hi
      (hF.mono (fun _ ht => ht.2))
    have heq : (⟨∫ _ : T, (L : ℝ) ∂μ, integral_nonneg (fun _ => L.coe_nonneg)⟩ : ℝ≥0) = L := by
      apply Subtype.ext
      simp
    rw [heq] at h
    exact h

theorem densityMixture_test_integral {T X : Type*} [MeasurableSpace T] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure X) [SFinite μ] [SFinite ν]
    (F : T → X → ℝ) (hF : Integrable (Function.uncurry F) (μ.prod ν))
    (φ : X → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, densityMixture μ F x * φ x ∂ν) = ∫ t, ∫ x, F t x * φ x ∂ν ∂μ := by
  have hi : Integrable (Function.uncurry (fun t x => F t x * φ x)) (μ.prod ν) :=
    hF.mul_bdd (hφ.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound p.2))
  calc
    (∫ x, densityMixture μ F x * φ x ∂ν) = ∫ x, ∫ t, F t x * φ x ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_mul_const (φ x) _).symm
    _ = ∫ t, ∫ x, F t x * φ x ∂ν ∂μ := (integral_integral_swap hi).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem densityMixture_translation_l1 {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (F : T → ℝ → ℝ)
    (hm : Measurable (Function.uncurry F))
    (hF : ∀ᵐ t ∂μ, (∀ x, 0 ≤ F t x) ∧ Integrable (F t) ∧ (∫ x, F t x) = 1)
    (D : ℝ) (hmove : ∀ᵐ t ∂μ, ∀ a b, (∫ x, |F t (x + a) - F t (x + b)|) ≤ D * |a - b|)
    (a b : ℝ) :
    (∫ x, |densityMixture μ F (x + a) - densityMixture μ F (x + b)|) ≤ D * |a - b| := by
  have hj (c : ℝ) : Integrable (Function.uncurry (fun t x => F t (x + c))) (μ.prod volume) := by
    apply densityMixture_joint_integrable μ volume _
    · exact hm.comp (measurable_fst.prodMk (measurable_snd.add_const c))
    · filter_upwards [hF] with t ht
      refine ⟨fun x => ht.1 _, ht.2.1.comp_add_right c, ?_⟩
      rw [integral_add_right_eq_self, ht.2.2]
  have h := densityMixture_l1_le μ volume _ _ (hj a) (hj b)
  simp only [Real.norm_eq_abs] at h
  apply h.trans
  have hd : Integrable (Function.uncurry (fun t x => F t (x + a) - F t (x + b)))
      (μ.prod volume) := (hj a).sub (hj b)
  have hmono := integral_mono_ae hd.integral_norm_prod_left
    (integrable_const (D * |a - b|)) (by
      filter_upwards [hmove] with t ht
      change (∫ x, ‖F t (x + a) - F t (x + b)‖) ≤ D * |a - b|
      simp only [Real.norm_eq_abs]
      exact ht a b)
  simp only [integral_const, probReal_univ, one_smul] at hmono
  exact hmono

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def unitScalarMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance unitScalarMeasure_probability : IsProbabilityMeasure unitScalarMeasure := by
  constructor
  simp [unitScalarMeasure]

theorem normalizedIntervalWindow_test_integral {ℓ : ℝ} (hℓ : 0 < ℓ) (s : ℝ) (φ : ℝ → ℝ) :
    (∫ x, normalizedIntervalWindow ℓ s x * φ x) =
      ∫ u, φ (s + ℓ * u) ∂unitScalarMeasure := by
  have heq (x : ℝ) : normalizedIntervalWindow ℓ s x * φ x =
      (Set.Ioc s (s + ℓ)).indicator φ x / ℓ := by
    by_cases hx : x ∈ Set.Ioc s (s + ℓ)
    · simp only [normalizedIntervalWindow, intervalWindow, Set.indicator_of_mem hx]
      ring
    · simp only [normalizedIntervalWindow, intervalWindow, Set.indicator_of_notMem hx, zero_div, zero_mul]
  simp_rw [heq]
  rw [integral_div, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : s ≤ s + ℓ)]
  change _ = ∫ u in Set.Ioc (0 : ℝ) 1, φ (s + ℓ * u)
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_mul φ hℓ.ne' s]
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem randomIntervalDensity_measurable {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [SFinite μ] (ℓ s : T → ℝ) (hℓ : Measurable ℓ) (hs : Measurable s) :
    Measurable (randomIntervalDensity μ ℓ s) := by
  have hm : Measurable (fun p : T × ℝ => normalizedIntervalWindow (ℓ p.1) (s p.1) p.2) :=
    measurable_normalizedIntervalWindow _ _ _ (hℓ.comp measurable_fst)
      (hs.comp measurable_fst) measurable_snd
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem randomIntervalDensity_test_integral {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] (ℓ s : T → ℝ)
    (hℓ : Measurable ℓ) (hs : Measurable s) (hpos : ∀ᵐ t ∂μ, 0 < ℓ t)
    (φ : ℝ → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, randomIntervalDensity μ ℓ s x * φ x) =
      ∫ t, ∫ u, φ (s t + ℓ t * u) ∂unitScalarMeasure ∂μ := by
  have hm : Measurable (fun p : T × ℝ => normalizedIntervalWindow (ℓ p.1) (s p.1) p.2) :=
    measurable_normalizedIntervalWindow _ _ _ (hℓ.comp measurable_fst)
      (hs.comp measurable_fst) measurable_snd
  have hd : ∀ᵐ t ∂μ, (∀ x, 0 ≤ normalizedIntervalWindow (ℓ t) (s t) x) ∧
      Integrable (normalizedIntervalWindow (ℓ t) (s t)) ∧
      (∫ x, normalizedIntervalWindow (ℓ t) (s t) x) = 1 := by
    filter_upwards [hpos] with t ht
    exact ⟨normalizedIntervalWindow_nonneg ht _, normalizedIntervalWindow_integrable _ _,
      normalizedIntervalWindow_mass ht _⟩
  have hi : Integrable (Function.uncurry
      (fun t x => normalizedIntervalWindow (ℓ t) (s t) x * φ x)) (μ.prod volume) :=
    (densityMixture_joint_integrable μ volume _ hm hd).mul_bdd
      (hφ.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound p.2))
  calc
    (∫ x, randomIntervalDensity μ ℓ s x * φ x) =
        ∫ x, ∫ t, normalizedIntervalWindow (ℓ t) (s t) x * φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_mul_const (φ x) _).symm
    _ = ∫ t, ∫ x, normalizedIntervalWindow (ℓ t) (s t) x * φ x ∂volume ∂μ :=
      (integral_integral_swap hi).symm
    _ = ∫ t, ∫ u, φ (s t + ℓ t * u) ∂unitScalarMeasure ∂μ := by
      apply integral_congr_ae
      filter_upwards [hpos] with t ht
      exact normalizedIntervalWindow_test_integral ht _ _

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def haarShiftDensity {T G : Type*} [MeasurableSpace T] [Sub G]
    (ν : Measure T) (z : T → G) (f : G → ℝ) (y : G) : ℝ :=
  densityMixture ν (fun t x => f (x - z t)) y

variable {T G : Type*} [MeasurableSpace T] [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]

theorem haarShiftDensity_measurable (ν : Measure T) [SFinite ν]
    {z : T → G} {f : G → ℝ} (hz : Measurable z) (hf : Measurable f) :
    Measurable (haarShiftDensity ν z f) := by
  have hm : Measurable (fun p : T × G => f (p.2 - z p.1)) :=
    hf.comp (measurable_snd.sub (hz.comp measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem haarShiftDensity_cap (ν : Measure T) [IsProbabilityMeasure ν]
    {z : T → G} {f : G → ℝ} (hz : Measurable z) (hf : Measurable f)
    {C : ℝ} (hcap : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (y : G) :
    haarShiftDensity ν z f y ∈ Set.Icc (0 : ℝ) C := by
  have h := densityMixture_cap ν (fun t x => f (x - z t)) (fun _ => C) (integrable_const C)
    (fun x => (hf.comp (measurable_const.sub hz)).aestronglyMeasurable)
    (ae_of_all ν (fun t x => hcap (x - z t))) y
  simpa only [haarShiftDensity, integral_const, probReal_univ, one_smul] using h

theorem haarShiftDensity_probability (μ : Measure G) [μ.IsAddLeftInvariant]
    (ν : Measure T) [IsProbabilityMeasure ν]
    {z : T → G} {f : G → ℝ} (hz : Measurable z) (hf : Measurable f)
    [SFinite μ] (hfi : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1) :
    (∀ x, 0 ≤ haarShiftDensity ν z f x) ∧ Integrable (haarShiftDensity ν z f) μ ∧
      (∫ x, haarShiftDensity ν z f x ∂μ) = 1 := by
  apply densityMixture_probability_density ν μ _
  · exact hf.comp (measurable_snd.sub (hz.comp measurable_fst))
  · exact ae_of_all ν (fun t => ⟨fun x => hf0 _, hfi.comp_sub_right (z t),
      (integral_sub_right_eq_self f (z t)).trans hmass⟩)

theorem haarShiftDensity_test_integral (μ : Measure G) [μ.IsAddLeftInvariant] [SFinite μ]
    (ν : Measure T) [IsProbabilityMeasure ν]
    {z : T → G} {f : G → ℝ} (hz : Measurable z) (hf : Measurable f)
    (hfi : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1)
    (φ : G → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, haarShiftDensity ν z f x * φ x ∂μ) =
      ∫ t, ∫ u, f u * φ (u + z t) ∂μ ∂ν := by
  have hi := densityMixture_joint_integrable ν μ (fun t x => f (x - z t))
    (hf.comp (measurable_snd.sub (hz.comp measurable_fst)))
    (ae_of_all ν (fun t => ⟨fun x => hf0 _, hfi.comp_sub_right (z t),
      (integral_sub_right_eq_self f (z t)).trans hmass⟩))
  change (∫ x, densityMixture ν (fun t y => f (y - z t)) x * φ x ∂μ) = _
  rw [densityMixture_test_integral ν μ _ hi φ hφ hbound]
  apply integral_congr_ae
  exact ae_of_all ν (fun t => by
    have he := integral_add_right_eq_self (μ := μ) (fun x => f (x - z t) * φ x) (z t)
    simpa only [add_sub_cancel_right] using he.symm)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {T : Type*} [MeasurableSpace T]

noncomputable def independentShiftDensity (μ : Measure T) (z : T → ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  densityMixture μ (fun t x => f (x - z t))

theorem independentShiftDensity_measurable (μ : Measure T) [SFinite μ]
    {z : T → ℝ} {f : ℝ → ℝ} (hz : Measurable z) (hf : Measurable f) :
    Measurable (independentShiftDensity μ z f) := by
  have hm : Measurable (fun p : T × ℝ => f (p.2 - z p.1)) :=
    hf.comp (measurable_snd.sub (hz.comp measurable_fst))
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

theorem independentShiftDensity_cap (μ : Measure T) [IsProbabilityMeasure μ]
    {z : T → ℝ} {f : ℝ → ℝ} (hz : Measurable z) (hf : Measurable f)
    {C : ℝ} (hcap : ∀ x, f x ∈ Set.Icc (0 : ℝ) C) (x : ℝ) :
    independentShiftDensity μ z f x ∈ Set.Icc (0 : ℝ) C := by
  have h := densityMixture_cap μ (fun t x => f (x - z t)) (fun _ => C) (integrable_const C)
    (fun x => (hf.comp (measurable_const.sub hz)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun t x => hcap (x - z t))) x
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

theorem independentShiftDensity_lipschitz (μ : Measure T) [IsProbabilityMeasure μ]
    {z : T → ℝ} {f : ℝ → ℝ} (hz : Measurable z) (L : ℝ≥0) (hf : LipschitzWith L f)
    {C : ℝ} (hcap : ∀ x, ‖f x‖ ≤ C) :
    LipschitzWith L (independentShiftDensity μ z f) := by
  have hi (x : ℝ) : Integrable (fun t => f (x - z t)) μ :=
    (integrable_const C).mono'
      (hf.continuous.measurable.comp (measurable_const.sub hz)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => hcap (x - z t)))
  have h := fixedKernelMixture_lipschitz μ (fun _ => (1 : ℝ)) (fun x t => f (x - z t)) L
    (integrable_const 1) (fun _ => zero_le_one) (by simp)
    (fun x => by simpa only [one_mul] using hi x) (fun t => by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [dist_sub_right] using hf.dist_le_mul (x - z t) (y - z t))
  simp only [one_mul] at h
  exact h

theorem independentShiftDensity_joint_integrable (μ : Measure T) [IsProbabilityMeasure μ]
    {z : T → ℝ} {f : ℝ → ℝ} (hz : Measurable z) (hf : Measurable f)
    (hfi : Integrable f) (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x) = 1) :
    Integrable (Function.uncurry (fun t x => f (x - z t))) (μ.prod volume) := by
  apply densityMixture_joint_integrable μ volume _
  · exact hf.comp (measurable_snd.sub (hz.comp measurable_fst))
  · filter_upwards [] with t
    exact ⟨fun x => hf0 _, hfi.comp_sub_right (z t),
      (integral_sub_right_eq_self f (z t)).trans hmass⟩

theorem independentShiftDensity_probability_density (μ : Measure T) [IsProbabilityMeasure μ]
    {z : T → ℝ} {f : ℝ → ℝ} (hz : Measurable z) (hf : Measurable f)
    (hfi : Integrable f) (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x) = 1) :
    (∀ x, 0 ≤ independentShiftDensity μ z f x) ∧ Integrable (independentShiftDensity μ z f) ∧
      (∫ x, independentShiftDensity μ z f x) = 1 := by
  apply densityMixture_probability_density μ volume _
  · exact hf.comp (measurable_snd.sub (hz.comp measurable_fst))
  · filter_upwards [] with t
    exact ⟨fun x => hf0 _, hfi.comp_sub_right (z t),
      (integral_sub_right_eq_self f (z t)).trans hmass⟩

theorem independentShiftDensity_test_integral (μ : Measure T) [IsProbabilityMeasure μ]
    {z : T → ℝ} {f : ℝ → ℝ} (hz : Measurable z) (hf : Measurable f)
    (hfi : Integrable f) (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x) = 1)
    (φ : ℝ → ℝ) (hφ : Measurable φ) {C : ℝ} (hcap : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, independentShiftDensity μ z f x * φ x) =
      ∫ t, ∫ u, f u * φ (u + z t) ∂volume ∂μ := by
  have hi : Integrable (Function.uncurry (fun t x => f (x - z t) * φ x)) (μ.prod volume) :=
    (independentShiftDensity_joint_integrable μ hz hf hfi hf0 hmass).mul_bdd
      (hφ.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hcap p.2))
  calc
    (∫ x, independentShiftDensity μ z f x * φ x) =
        ∫ x, ∫ t, f (x - z t) * φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_mul_const (φ x) _).symm
    _ = ∫ t, ∫ x, f (x - z t) * φ x ∂volume ∂μ := (integral_integral_swap hi).symm
    _ = ∫ t, ∫ u, f u * φ (u + z t) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with t
      have h := integral_add_right_eq_self (μ := volume) (fun x => f (x - z t) * φ x) (z t)
      simpa only [add_sub_cancel_right] using h.symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem densityMixture_test_integral_complex {T X : Type*}
    [MeasurableSpace T] [MeasurableSpace X]
    (μ : Measure T) (ν : Measure X) [SFinite μ] [SFinite ν]
    (F : T → X → ℝ) (hF : Integrable (Function.uncurry F) (μ.prod ν))
    (φ : X → ℂ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, (densityMixture μ F x : ℂ) * φ x ∂ν) =
      ∫ t, ∫ x, (F t x : ℂ) * φ x ∂ν ∂μ := by
  have hi : Integrable (Function.uncurry (fun t x => (F t x : ℂ) * φ x)) (μ.prod ν) :=
    hF.ofReal.mul_bdd (hφ.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hbound p.2))
  calc
    (∫ x, (densityMixture μ F x : ℂ) * φ x ∂ν) =
        ∫ x, ∫ t, (F t x : ℂ) * φ x ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_mul_const, integral_complex_ofReal]
      rfl
    _ = ∫ t, ∫ x, (F t x : ℂ) * φ x ∂ν ∂μ := (integral_integral_swap hi).symm

theorem haarShiftDensity_test_integral_complex {T G : Type*} [MeasurableSpace T]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    (μ : Measure G) [μ.IsAddLeftInvariant] [SFinite μ]
    (ν : Measure T) [IsProbabilityMeasure ν]
    {z : T → G} {f : G → ℝ} (hz : Measurable z) (hf : Measurable f)
    (hfi : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1)
    (φ : G → ℂ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, (haarShiftDensity ν z f x : ℂ) * φ x ∂μ) =
      ∫ t, ∫ u, (f u : ℂ) * φ (u + z t) ∂μ ∂ν := by
  have hi := densityMixture_joint_integrable ν μ (fun t x => f (x - z t))
    (hf.comp (measurable_snd.sub (hz.comp measurable_fst)))
    (ae_of_all ν (fun t => ⟨fun x => hf0 _, hfi.comp_sub_right (z t),
      (integral_sub_right_eq_self f (z t)).trans hmass⟩))
  change (∫ x, (densityMixture ν (fun t y => f (y - z t)) x : ℂ) * φ x ∂μ) = _
  rw [densityMixture_test_integral_complex ν μ _ hi φ hφ hbound]
  apply integral_congr_ae
  exact ae_of_all ν (fun t => by
    have he := integral_add_right_eq_self (μ := μ) (fun x => (f (x - z t) : ℂ) * φ x) (z t)
    simpa only [add_sub_cancel_right] using he.symm)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

noncomputable def pairedProductParameterMeasure (ι : Type*) [Fintype ι] :
    Measure (((ι → ℝ) × (ι → ℝ)) × ℝ) :=
  ((unitBoxMeasure ι).prod (unitBoxMeasure ι)).prod unitScalarMeasure

instance pairedProductParameterMeasure_probability :
    IsProbabilityMeasure (pairedProductParameterMeasure ι) :=
  inferInstanceAs (IsProbabilityMeasure (((unitBoxMeasure ι).prod (unitBoxMeasure ι)).prod unitScalarMeasure))

noncomputable def pairedProductWidth (p : ((ι → ℝ) × (ι → ℝ)) × ℝ) : ℝ := pairedAmplitude p.1

noncomputable def pairedProductShift (p : ((ι → ℝ) × (ι → ℝ)) × ℝ) : ℝ :=
  min (∏ i, p.1.1 i) (∏ i, p.1.2 i) * p.2

theorem pairedProductWidth_measurable : Measurable (pairedProductWidth (ι := ι)) :=
  pairedAmplitude_continuous.measurable.comp measurable_fst

theorem pairedProductShift_measurable : Measurable (pairedProductShift (ι := ι)) := by
  unfold pairedProductShift
  fun_prop

theorem pairedProductWidth_pos :
    ∀ᵐ p ∂pairedProductParameterMeasure ι, 0 < pairedProductWidth p :=
  Measure.quasiMeasurePreserving_fst.ae (pairedAmplitude_pos_ae (ι := ι))

theorem pairedProductWidth_inverse_integrable :
    Integrable (fun p => (pairedProductWidth p)⁻¹) (pairedProductParameterMeasure ι) :=
  pairedAmplitude_inverse_integrable.comp_fst unitScalarMeasure

theorem pairedProductWidth_inverse_integral_le :
    (∫ p, (pairedProductWidth p)⁻¹ ∂pairedProductParameterMeasure ι) ≤ 4 ^ Fintype.card ι := by
  change (∫ p, (pairedAmplitude p.1)⁻¹ ∂((unitBoxMeasure ι).prod (unitBoxMeasure ι)).prod unitScalarMeasure) ≤ _
  rw [integral_fun_fst (fun p : (ι → ℝ) × (ι → ℝ) => (pairedAmplitude p)⁻¹)]
  simpa using pairedAmplitude_inverse_integral_le (ι := ι)

noncomputable def pairedProductDensity (ι : Type*) [Fintype ι] : ℝ → ℝ :=
  randomIntervalDensity (pairedProductParameterMeasure ι) pairedProductWidth pairedProductShift

theorem pairedProductDensity_measurable : Measurable (pairedProductDensity ι) :=
  randomIntervalDensity_measurable _ _ _ pairedProductWidth_measurable pairedProductShift_measurable

theorem pairedProductDensity_cap (x : ℝ) :
    pairedProductDensity ι x ∈ Set.Icc (0 : ℝ) (4 ^ Fintype.card ι) := by
  have h := randomIntervalDensity_cap (pairedProductParameterMeasure ι) _ _
    pairedProductWidth_measurable pairedProductShift_measurable pairedProductWidth_pos
    pairedProductWidth_inverse_integrable x
  exact ⟨h.1, h.2.trans pairedProductWidth_inverse_integral_le⟩

theorem pairedProductDensity_probability_density :
    (∀ x, 0 ≤ pairedProductDensity ι x) ∧ Integrable (pairedProductDensity ι) ∧
      (∫ x, pairedProductDensity ι x) = 1 :=
  randomIntervalDensity_probability_density _ _ _ pairedProductWidth_measurable
    pairedProductShift_measurable pairedProductWidth_pos

theorem pairedProductDensity_test_sorted (φ : ℝ → ℝ) (hφ : Measurable φ)
    {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, pairedProductDensity ι x * φ x) =
      ∫ p, ∫ v, φ (pairedProductShift p + pairedProductWidth p * v)
        ∂unitScalarMeasure ∂pairedProductParameterMeasure ι :=
  randomIntervalDensity_test_integral _ _ _ pairedProductWidth_measurable
    pairedProductShift_measurable pairedProductWidth_pos φ hφ hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxImageComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

def ImageTranslationBound (μ : Measure Ω) (U : Ω → (ι → ℝ)) (H : ℝ≥0) : Prop :=
  ∀ (φ : (ι → ℝ) → ℝ), Measurable φ → (∀ x, ‖φ x‖ ≤ 1) → ∀ z,
    |mappedTest μ U (fun x => φ (x + z)) - mappedTest μ U φ| ≤ H * dist z 0

theorem box_image_comparison [DecidableEq ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (hmass : μ.real Set.univ ≤ 1) (U V : Ω → (ι → ℝ)) (hU : Measurable U) (hV : Measurable V)
    (H_U H_V : ℝ≥0) (hTU : ImageTranslationBound μ U H_U) (hTV : ImageTranslationBound μ V H_V)
    {ε : ℝ} (hε : 0 ≤ ε) (hclose : ∀ᵐ a ∂μ, dist (U a) (V a) ≤ ε)
    (δ : ℝ) (hδ : 0 < δ) (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    |mappedTest μ U φ - mappedTest μ V φ| ≤
      ((H_U : ℝ) + H_V) * δ + 2 * (Fintype.card ι : ℝ) * ε / δ := by
  have hu := mappedTest_box_error μ U hU δ hδ H_U φ hφ hbound (hTU φ hφ hbound)
  have hv := mappedTest_box_error μ V hV δ hδ H_V φ hφ hbound (hTV φ hφ hbound)
  have hLip := boxTestAverage_lipschitz δ hδ φ hφ hbound
  have hmid := coupled_mappedTest_difference μ hmass U V hU hV hε hclose
    (boxTestAverage δ φ) hLip.continuous.measurable (boxTestAverage_norm_le δ hδ φ hbound)
    (boxTestLipschitz (ι := ι) δ hδ) hLip
  have hu' : |mappedTest μ U φ - mappedTest μ U (boxTestAverage δ φ)| ≤ (H_U : ℝ) * δ := by
    rw [abs_sub_comm]
    exact hu
  calc
    |mappedTest μ U φ - mappedTest μ V φ| ≤
        |mappedTest μ U φ - mappedTest μ U (boxTestAverage δ φ)| +
        |mappedTest μ U (boxTestAverage δ φ) - mappedTest μ V φ| := abs_sub_le _ _ _
    _ ≤ |mappedTest μ U φ - mappedTest μ U (boxTestAverage δ φ)| +
        (|mappedTest μ U (boxTestAverage δ φ) - mappedTest μ V (boxTestAverage δ φ)| +
          |mappedTest μ V (boxTestAverage δ φ) - mappedTest μ V φ|) :=
      add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ (H_U : ℝ) * δ + ((boxTestLipschitz (ι := ι) δ hδ : ℝ) * ε + (H_V : ℝ) * δ) :=
      add_le_add hu' (add_le_add hmid hv)
    _ = ((H_U : ℝ) + H_V) * δ + 2 * (Fintype.card ι : ℝ) * ε / δ := by
      rw [boxTestLipschitz_coe]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TwoBoxSmoothingComplex
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

noncomputable def twoBoxDifferenceDensity (ℓ r : ι → ℝ)
    (A B : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : (ι → ℝ) → ℝ :=
  affineBoxAverage ℓ A.toContinuousLinearMap (linearBoxDensity r B)

theorem twoBoxDifferenceDensity_mem_Icc (ℓ r : ι → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (hr : ∀ i, 0 < r i)
    (A B : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (x : ι → ℝ) :
    twoBoxDifferenceDensity ℓ r A B x ∈ Set.Icc (0 : ℝ) (linearBoxDensityCap r hr B) :=
  affineBoxAverage_mem_Icc ℓ hℓ A _ (linearBoxDensity_measurable r B)
    (linearBoxDensity_mem_Icc r hr B) x

theorem twoBoxDifferenceDensity_lipschitz [DecidableEq ι] (ℓ r : ι → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (hr : ∀ i, 0 < r i)
    (A B : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) :
    LipschitzWith ((linearBoxDensityCap r hr B * boxWindowTranslationBound ℓ hℓ) *
      ‖A.symm.toContinuousLinearMap‖₊) (twoBoxDifferenceDensity ℓ r A B) := by
  apply affineBoxAverage_lipschitz ℓ hℓ A _ _ (linearBoxDensity_measurable r B)
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (linearBoxDensity_mem_Icc r hr B x).1]
  exact (linearBoxDensity_mem_Icc r hr B x).2

theorem twoBoxDifferenceDensity_integrable (ℓ r : ι → ℝ)
    (A B : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : Integrable (twoBoxDifferenceDensity ℓ r A B) :=
  affineBoxAverage_integrable ℓ A.toContinuousLinearMap _
    (linearBoxDensity_measurable r B) (linearBoxDensity_integrable r B)

theorem twoBoxDifferenceDensity_mass (ℓ r : ι → ℝ)
    (hℓ : ∀ i, 0 < ℓ i) (hr : ∀ i, 0 < r i)
    (A B : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) : (∫ x, twoBoxDifferenceDensity ℓ r A B x) = 1 := by
  unfold twoBoxDifferenceDensity
  rw [affineBoxAverage_mass ℓ hℓ _ _ (linearBoxDensity_measurable r B)
    (linearBoxDensity_integrable r B), linearBoxDensity_mass r hr]

theorem twoBoxDifferenceDensity_test_integral (ℓ r : ι → ℝ)
    (A B : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (φ : (ι → ℝ) → ℝ)
    (hφ : Measurable φ) {C : ℝ} (hφC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, twoBoxDifferenceDensity ℓ r A B x * φ x) =
      ∫ u, boxProbabilityWindow ℓ 0 u *
        ∫ v, boxProbabilityWindow r 0 v * φ (B v - A u) := by
  unfold twoBoxDifferenceDensity
  rw [affineBoxAverage_test_integral ℓ _ _ φ
    (linearBoxDensity_measurable r B) (linearBoxDensity_integrable r B) hφ hφC]
  apply integral_congr_ae
  filter_upwards [] with u
  congr 1
  exact linearDensityPullback_test_integral B _ (fun y => φ (y - A u))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {ι : Type*} [Fintype ι]

theorem affineBoxAverage_preserves_lipschitz (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℝ) (L : ℝ≥0)
    (hg : LipschitzWith L g) {C : ℝ} (hbound : ∀ x, ‖g x‖ ≤ C) :
    LipschitzWith L (affineBoxAverage ℓ A g) := by
  apply fixedKernelMixture_lipschitz volume (boxProbabilityWindow ℓ 0)
    (fun x u => g (x + A u)) L (boxProbabilityWindow_integrable ℓ 0)
    (boxProbabilityWindow_nonneg ℓ hℓ 0) (boxProbabilityWindow_mass ℓ hℓ 0)
  · intro x
    exact (boxProbabilityWindow_integrable ℓ 0).mul_bdd
      (hg.continuous.comp (continuous_const.add A.continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun u => hbound (x + A u)))
  · intro u
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_add_right] using hg.dist_le_mul (x + A u) (y + A u)

theorem affineBoxAverage_preserves_cap (ℓ : ι → ℝ) (hℓ : ∀ i, 0 < ℓ i)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℝ)
    (hg : Measurable g) {C : ℝ} (hbound : ∀ x, g x ∈ Set.Icc (0 : ℝ) C)
    (x : ι → ℝ) : affineBoxAverage ℓ A g x ∈ Set.Icc (0 : ℝ) C := by
  have hnorm (u) : ‖g (x + A u)‖ ≤ C := by
    rw [Real.norm_of_nonneg (hbound _).1]
    exact (hbound _).2
  have hint : Integrable (fun u => boxProbabilityWindow ℓ 0 u * g (x + A u)) :=
    (boxProbabilityWindow_integrable ℓ 0).mul_bdd
      (hg.comp (measurable_const.add A.continuous.measurable)).aestronglyMeasurable
      (Filter.Eventually.of_forall hnorm)
  refine ⟨affineBoxAverage_nonneg ℓ hℓ A g (fun y => (hbound y).1) x, ?_⟩
  have h := integral_mono hint ((boxProbabilityWindow_integrable ℓ 0).mul_const C)
    (fun u => mul_le_mul_of_nonneg_left (hbound _).2 (boxProbabilityWindow_nonneg ℓ hℓ 0 u))
  simpa only [affineBoxAverage, integral_mul_const, boxProbabilityWindow_mass ℓ hℓ 0, one_mul] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {ι : Type*} [Fintype ι]

theorem integral_comp_inverse_linear_complex
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (f : (ι → ℝ) → ℂ) :
    (∫ x, f (A.symm x)) = (((inverseJacobian A)⁻¹ : ℝ) : ℂ) * ∫ x, f x := by
  have h := A.symm.toHomeomorph.measurableEmbedding.integral_map (μ := volume) f
  simp only [ContinuousLinearEquiv.coe_toHomeomorph] at h
  rw [inverse_map_volume, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (inverseJacobian_pos A).le)] at h
  simpa only [Complex.real_smul] using h.symm

theorem linearDensityPullback_complex_test_integral
    (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (f : (ι → ℝ) → ℝ) (φ : (ι → ℝ) → ℂ) :
    (∫ x, (linearDensityPullback A f x : ℂ) * φ x) =
      ∫ u, (f u : ℂ) * φ (A u) := by
  have he (x : ι → ℝ) : (linearDensityPullback A f x : ℂ) * φ x =
      (inverseJacobian A : ℂ) *
        ((f (A.symm x) : ℂ) * φ (A (A.symm x))) := by
    simp only [linearDensityPullback, Complex.ofReal_mul, A.apply_symm_apply, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,
    integral_comp_inverse_linear_complex A (fun u => (f u : ℂ) * φ (A u)),
    ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (inverseJacobian_pos A).ne',
    Complex.ofReal_one, one_mul]

theorem affineBoxAverage_complex_test_integral (ℓ : ι → ℝ)
    (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (g : (ι → ℝ) → ℝ) (φ : (ι → ℝ) → ℂ)
    (hg : Measurable g) (hgi : Integrable g) (hφ : Measurable φ)
    {C : ℝ} (hφC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, (affineBoxAverage ℓ A g x : ℂ) * φ x) =
      ∫ u, (boxProbabilityWindow ℓ 0 u : ℂ) * ∫ y, (g y : ℂ) * φ (y - A u) := by
  have hi : Integrable (Function.uncurry
      (fun x u => ((boxProbabilityWindow ℓ 0 u * g (x + A u) : ℝ) : ℂ) * φ x))
      (volume.prod volume) :=
    (affineBoxIntegrand_integrable ℓ A g hg hgi).ofReal.mul_bdd
      (hφ.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun p => hφC p.1))
  calc
    (∫ x, (affineBoxAverage ℓ A g x : ℂ) * φ x) =
        ∫ x, ∫ u, ((boxProbabilityWindow ℓ 0 u * g (x + A u) : ℝ) : ℂ) * φ x := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_mul_const,
        integral_complex_ofReal (f := fun a => boxProbabilityWindow ℓ 0 a * g (x + A a))]
      rfl
    _ = ∫ u, ∫ x, ((boxProbabilityWindow ℓ 0 u * g (x + A u) : ℝ) : ℂ) * φ x :=
      integral_integral_swap hi
    _ = ∫ u, (boxProbabilityWindow ℓ 0 u : ℂ) * ∫ y, (g y : ℂ) * φ (y - A u) := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [Complex.ofReal_mul, mul_assoc, integral_const_mul]
      congr 1
      have h := integral_add_right_eq_self (μ := volume)
        (fun y => (g y : ℂ) * φ (y - A u)) (A u)
      simpa only [add_sub_cancel_right] using h

theorem twoBoxDifferenceDensity_complex_test_integrable (ℓ r : ι → ℝ)
    (A B : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (φ : (ι → ℝ) → ℂ)
    (hφ : Measurable φ) {C : ℝ} (hφC : ∀ x, ‖φ x‖ ≤ C) :
    Integrable (fun x => (twoBoxDifferenceDensity ℓ r A B x : ℂ) * φ x) :=
  (twoBoxDifferenceDensity_integrable ℓ r A B).ofReal.mul_bdd
    hφ.aestronglyMeasurable (Filter.Eventually.of_forall hφC)

theorem twoBoxDifferenceDensity_complex_test_integral (ℓ r : ι → ℝ)
    (A B : (ι → ℝ) ≃L[ℝ] (ι → ℝ)) (φ : (ι → ℝ) → ℂ)
    (hφ : Measurable φ) {C : ℝ} (hφC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, (twoBoxDifferenceDensity ℓ r A B x : ℂ) * φ x) =
      ∫ u, (boxProbabilityWindow ℓ 0 u : ℂ) *
        ∫ v, (boxProbabilityWindow r 0 v : ℂ) * φ (B v - A u) := by
  unfold twoBoxDifferenceDensity
  rw [affineBoxAverage_complex_test_integral ℓ _ _ φ
    (linearBoxDensity_measurable r B) (linearBoxDensity_integrable r B) hφ hφC]
  apply integral_congr_ae
  filter_upwards [] with u
  congr 1
  exact linearDensityPullback_complex_test_integral B _ (fun y => φ (y - A u))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DependentPatchValue
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

structure TriangularSlots (d : ℕ) where
  center : (Fin d → ℝ) → Fin d → ℝ
  lower : ∀ i x y, (∀ j, j < i → x j = y j) → center x i = center y i

namespace TriangularSlots

variable {d : ℕ}

def residual (A : TriangularSlots d) (b : Fin d → ℤ) : Fin d → ℝ :=
  fun i => (b i : ℝ) - A.center (fun j => (b j : ℝ)) i

theorem integer_unique (A : TriangularSlots d) {b c : Fin d → ℤ} {r t : ℝ}
    (hgap : r + t < 1)
    (hb : ∀ i, |A.residual b i| ≤ r) (hc : ∀ i, |A.residual c i| ≤ t) : b = c := by
  have hall : ∀ n : ℕ, ∀ i : Fin d, i.val = n → b i = c i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      have hcenter : A.center (fun j => (b j : ℝ)) i = A.center (fun j => (c j : ℝ)) i := by
        apply A.lower
        intro j hj
        have hjn : j.val < n := by simpa only [Fin.lt_def, ← hi] using hj
        rw [ih j.val hjn j rfl]
      have heq : ((b i - c i : ℤ) : ℝ) = A.residual b i - A.residual c i := by
        simp only [residual, Int.cast_sub, hcenter]
        ring
      have habs : |((b i - c i : ℤ) : ℝ)| < 1 := by
        rw [heq]
        exact (abs_sub _ _).trans_lt ((add_le_add (hb i) (hc i)).trans_lt hgap)
      have hl : (-1 : ℤ) < b i - c i := by exact_mod_cast (abs_lt.mp habs).1
      have hr : b i - c i < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
      omega
  exact funext (fun i => hall i.val i rfl)

end TriangularSlots

structure PatchKernel (d : ℕ) where
  value : (Fin d → ℝ) → ℝ
  nonneg : ∀ x, 0 ≤ value x
  le_one : ∀ x, value x ≤ 1
  support : ∀ x, value x ≠ 0 → ∀ i, |x i| ≤ 1 / 4
  lip : ℝ≥0
  lipschitz : LipschitzWith lip value

namespace TriangularSlots

variable {d : ℕ} (A : TriangularSlots d) (Φ : PatchKernel d)

theorem contributing_unique {b c : Fin d → ℤ}
    (hb : Φ.value (A.residual b) ≠ 0) (hc : Φ.value (A.residual c) ≠ 0) : b = c :=
  A.integer_unique (by norm_num) (Φ.support _ hb) (Φ.support _ hc)

noncomputable def patchValue : ℝ := ∑' b : Fin d → ℤ, Φ.value (A.residual b)

theorem patchValue_eq_of_nonzero {b : Fin d → ℤ} (hb : Φ.value (A.residual b) ≠ 0) :
    A.patchValue Φ = Φ.value (A.residual b) := by
  apply tsum_eq_single b
  intro c hcb
  by_contra hc
  exact hcb (A.contributing_unique Φ hc hb)

theorem patchValue_eq_zero (h : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0) :
    A.patchValue Φ = 0 := by
  simp only [patchValue, h, tsum_zero]

theorem patchValue_eq_at_residual {b : Fin d → ℤ}
    (hb : ∀ i, |A.residual b i| ≤ 1 / 4) :
    A.patchValue Φ = Φ.value (A.residual b) := by
  apply tsum_eq_single b
  intro c hcb
  by_contra hc
  exact hcb (A.integer_unique (by norm_num) (Φ.support _ hc) hb)

theorem patchValue_dist_le (Ψ : PatchKernel d) {δ : ℝ} (hδ : 0 ≤ δ)
    (herror : ∀ z, dist (Φ.value z) (Ψ.value z) ≤ δ) :
    dist (A.patchValue Φ) (A.patchValue Ψ) ≤ δ := by
  by_cases h : ∃ b : Fin d → ℤ, Φ.value (A.residual b) ≠ 0 ∨ Ψ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    have hres : ∀ i, |A.residual b i| ≤ 1 / 4 := hb.elim (Φ.support _) (Ψ.support _)
    rw [A.patchValue_eq_at_residual Φ hres, A.patchValue_eq_at_residual Ψ hres]
    exact herror _
  · have hΦ : ∀ b, Φ.value (A.residual b) = 0 := by
      intro b
      by_contra hb
      exact h ⟨b, Or.inl hb⟩
    have hΨ : ∀ b, Ψ.value (A.residual b) = 0 := by
      intro b
      by_contra hb
      exact h ⟨b, Or.inr hb⟩
    rw [A.patchValue_eq_zero Φ hΦ, A.patchValue_eq_zero Ψ hΨ, dist_self]
    exact hδ

theorem patchValue_mem_Icc : A.patchValue Φ ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ∃ b : Fin d → ℤ, Φ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    rw [A.patchValue_eq_of_nonzero Φ hb]
    exact ⟨Φ.nonneg _, Φ.le_one _⟩
  · have hz : ∀ b : Fin d → ℤ, Φ.value (A.residual b) = 0 := by simpa using h
    rw [A.patchValue_eq_zero Φ hz]
    exact ⟨le_rfl, zero_le_one⟩

end TriangularSlots

end Erdos3

end

section

namespace Erdos3.TriangularSlots

variable {d : ℕ}

theorem patchValue_dist_of_residuals_close (A B : TriangularSlots d) (Φ : PatchKernel d)
    {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1 / 4)
    (hclose : ∀ b, Φ.value (A.residual b) ≠ 0 ∨ Φ.value (B.residual b) ≠ 0 →
      dist (A.residual b) (B.residual b) ≤ ε) :
    dist (A.patchValue Φ) (B.patchValue Φ) ≤ Φ.lip * ε := by
  have hbound (b) (hb : Φ.value (A.residual b) ≠ 0 ∨ Φ.value (B.residual b) ≠ 0) :
      ∀ i, |A.residual b i| ≤ 1 / 4 + ε := by
    intro i
    rcases hb with hb | hb
    · exact (Φ.support _ hb i).trans (by linarith)
    · have hd := (dist_le_pi_dist (A.residual b) (B.residual b) i).trans
        (hclose b (Or.inr hb))
      rw [Real.dist_eq] at hd
      have htriangle : |A.residual b i| ≤
          |A.residual b i - B.residual b i| + |B.residual b i| := by
        simpa only [sub_add_cancel] using
          abs_add_le (A.residual b i - B.residual b i) (B.residual b i)
      linarith [Φ.support _ hb i]
  by_cases h : ∃ b, Φ.value (A.residual b) ≠ 0 ∨ Φ.value (B.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    have hunique (c) (hc : Φ.value (A.residual c) ≠ 0 ∨ Φ.value (B.residual c) ≠ 0) : c = b :=
      A.integer_unique (by linarith : (1 / 4 + ε) + (1 / 4 + ε) < 1) (hbound c hc) (hbound b hb)
    have hA : A.patchValue Φ = Φ.value (A.residual b) := by
      apply tsum_eq_single b
      intro c hcb
      by_contra hc
      exact hcb (hunique c (Or.inl hc))
    have hB : B.patchValue Φ = Φ.value (B.residual b) := by
      apply tsum_eq_single b
      intro c hcb
      by_contra hc
      exact hcb (hunique c (Or.inr hc))
    rw [hA, hB]
    exact (Φ.lipschitz.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (hclose b hb) Φ.lip.coe_nonneg)
  · have hA (b) : Φ.value (A.residual b) = 0 := by
      by_contra hb
      exact h ⟨b, Or.inl hb⟩
    have hB (b) : Φ.value (B.residual b) = 0 := by
      by_contra hb
      exact h ⟨b, Or.inr hb⟩
    rw [A.patchValue_eq_zero Φ hA, B.patchValue_eq_zero Φ hB, dist_self]
    exact mul_nonneg Φ.lip.coe_nonneg hε

end Erdos3.TriangularSlots

end

section

namespace Erdos3

variable {D E : ℕ}

def slotPrefix {R : Type*} (x : Fin (D + E) → R) : Fin D → R :=
  fun i => x (i.castAdd E)

def slotSuffix {R : Type*} (x : Fin (D + E) → R) : Fin E → R :=
  fun i => x (i.natAdd D)

@[simp] theorem slotPrefix_append {R : Type*} (b : Fin D → R) (c : Fin E → R) :
    slotPrefix (Fin.append b c) = b := by ext i; simp [slotPrefix]

@[simp] theorem slotSuffix_append {R : Type*} (b : Fin D → R) (c : Fin E → R) :
    slotSuffix (Fin.append b c) = c := by ext i; simp [slotSuffix]

theorem append_slotPrefix_slotSuffix {R : Type*} (x : Fin (D + E) → R) :
    Fin.append (slotPrefix x) (slotSuffix x) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [slotPrefix, slotSuffix]

namespace TriangularSlots

def append (A : TriangularSlots D) (B : (Fin D → ℝ) → TriangularSlots E) :
    TriangularSlots (D + E) where
  center x := Fin.append (A.center (slotPrefix x)) ((B (slotPrefix x)).center (slotSuffix x))
  lower i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro x y hxy
      simp only [Fin.append_left]
      apply A.lower
      intro k hkj
      exact hxy (k.castAdd E) (by simpa only [Fin.lt_def, Fin.val_castAdd] using hkj)
    · intro x y hxy
      simp only [Fin.append_right]
      have hp : slotPrefix x = slotPrefix y := by
        ext k
        exact hxy (k.castAdd E) (by simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]; omega)
      rw [hp]
      apply (B (slotPrefix y)).lower
      intro k hkj
      exact hxy (k.natAdd D) (by simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hkj)

theorem append_residual (A : TriangularSlots D) (B : (Fin D → ℝ) → TriangularSlots E)
    (b : Fin D → ℤ) (c : Fin E → ℤ) :
    (A.append B).residual (Fin.append b c) =
      Fin.append (A.residual b) ((B (fun i => (b i : ℝ))).residual c) := by
  have hp : slotPrefix (D := D) (E := E) (fun j => ((Fin.append b c j : ℤ) : ℝ)) =
      fun i => (b i : ℝ) := by ext i; simp [slotPrefix]
  have hs : slotSuffix (D := D) (E := E) (fun j => ((Fin.append b c j : ℤ) : ℝ)) =
      fun i => (c i : ℝ) := by ext i; simp [slotSuffix]
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [residual, append, hp, hs]

end TriangularSlots

theorem dist_append_same_left_le (z : Fin D → ℝ) (x y : Fin E → ℝ) :
    dist (Fin.append z x) (Fin.append z y) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simpa only [Fin.append_right] using dist_le_pi_dist x y j

theorem dist_append_same_right_le (x y : Fin D → ℝ) (z : Fin E → ℝ) :
    dist (Fin.append x z) (Fin.append y z) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using dist_le_pi_dist x y j
  · simp

namespace PatchKernel

def freeze (Φ : PatchKernel (D + E)) (z : Fin D → ℝ) : PatchKernel E where
  value y := Φ.value (Fin.append z y)
  nonneg y := Φ.nonneg _
  le_one y := Φ.le_one _
  support y hy i := by simpa using Φ.support _ hy (i.natAdd D)
  lip := Φ.lip
  lipschitz := LipschitzWith.of_dist_le_mul (fun x y =>
    (Φ.lipschitz.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_append_same_left_le z x y) Φ.lip.coe_nonneg))

theorem freeze_value_dist_le (Φ : PatchKernel (D + E)) (x y : Fin D → ℝ)
    (z : Fin E → ℝ) :
    dist ((Φ.freeze x).value z) ((Φ.freeze y).value z) ≤ Φ.lip * dist x y :=
  (Φ.lipschitz.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (dist_append_same_right_le x y z) Φ.lip.coe_nonneg)

end PatchKernel

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem rationalLiftCharacterTwistLip_le_exp {m : ℕ}
    (M : ℕ) (hM : 0 < M) (a : Fin m → ℤ) (p q : ℝ)
    (hm : (m : ℝ) ≤ Real.exp p) (ha : ∀ i, |(a i : ℝ)| ≤ Real.exp q) :
    (rationalLiftCharacterTwistLip M a : ℝ) ≤ Real.exp (p + q + 8) := by
  have hpi : 2 * Real.pi ≤ Real.exp (8 : ℝ) := by
    linarith [Real.pi_lt_four, Real.add_one_le_exp (8 : ℝ)]
  calc
    _ ≤ 2 * Real.pi * m * Real.exp q := rationalLiftCharacterTwistLip_le M hM a _ ha
    _ ≤ Real.exp 8 * Real.exp p * Real.exp q := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hpi hm (Nat.cast_nonneg m) (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem rationalLiftCharacterTwistLip_le_exp_of_dim {m : ℕ}
    (M : ℕ) (hM : 0 < M) (a : Fin m → ℤ) (p q : ℝ)
    (hm : (m : ℝ) ≤ p) (ha : ∀ i, |(a i : ℝ)| ≤ Real.exp q) :
    (rationalLiftCharacterTwistLip M a : ℝ) ≤ Real.exp (p + q + 8) :=
  rationalLiftCharacterTwistLip_le_exp M hM a p q
    (hm.trans (by linarith [Real.add_one_le_exp p])) ha

theorem rationalLift_major_product_eq {U : Type*} {m : ℕ}
    (M : ℕ) (hM : 0 < M) (a : Fin m → ℤ) (c : Fin m → ℝ)
    (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
    (A : Fin m → MvPolynomial U ℝ) (x : U → ℤ) (β : Fin m → ℤ)
    (z : ℂ) :
    (Real.fourierChar ((∑ i, (a i : ℝ) *
      (MvPolynomial.eval (fun j => (x j : ℝ)) (A i) + c i)) / (M : ℝ)) : ℂ) *
      (Ψ.value (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
      (Real.fourierChar (MvPolynomial.eval
        (fun j => ((Sum.elim x β j : ℤ) : ℝ)) F) : ℂ) * z =
    rationalLiftCharacterTwist M a c
      (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ))
      (fun i => (β i : ZMod M)) *
      (Ψ.value (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β i : ℝ)) : ℂ) *
      (Real.fourierChar (MvPolynomial.eval
        (fun j => ((Sum.elim x β j : ℤ) : ℝ)) F) : ℂ) * z := by
  rw [rationalLiftCharacterTwist_residual M hM]

theorem rationalLift_major_mean_eq {U : Type*} {m : ℕ}
    (M : ℕ) (hM : 0 < M) (a : Fin m → ℤ) (c : Fin m → ℝ)
    (S : Finset (U → ℤ)) (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
    (A : Fin m → MvPolynomial U ℝ) (β : (U → ℤ) → Fin m → ℤ)
    (R : (U → ℤ) → ℂ) :
    (𝔼 x ∈ S,
      (Real.fourierChar ((∑ i, (a i : ℝ) *
        (MvPolynomial.eval (fun j => (x j : ℝ)) (A i) + c i)) / (M : ℝ)) : ℂ) *
      (Ψ.value (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
      (Real.fourierChar (MvPolynomial.eval
        (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) * R x) =
    (𝔼 x ∈ S,
      rationalLiftCharacterTwist M a c
        (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
        (fun i => (β x i : ZMod M)) *
      (Ψ.value (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
      (Real.fourierChar (MvPolynomial.eval
        (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) * R x) := by
  apply Finset.expect_congr rfl
  intro x _
  exact rationalLift_major_product_eq M hM a c Ψ F A x (β x) (R x)

theorem rationalLift_major_correlation_data {U : Type*} {m : ℕ}
    (M : ℕ) (hM : 0 < M) (a : Fin m → ℤ) (c : Fin m → ℝ)
    (p q : ℝ) (hm : (m : ℝ) ≤ p) (ha : ∀ i, |(a i : ℝ)| ≤ Real.exp q)
    (S : Finset (U → ℤ)) (Ψ : PatchKernel m) (F : MvPolynomial (U ⊕ Fin m) ℝ)
    (A : Fin m → MvPolynomial U ℝ) (β : (U → ℤ) → Fin m → ℤ)
    (R : (U → ℤ) → ℂ) (ρ : ℝ)
    (hcorr : ρ ≤ ‖𝔼 x ∈ S,
      (Real.fourierChar ((∑ i, (a i : ℝ) *
        (MvPolynomial.eval (fun j => (x j : ℝ)) (A i) + c i)) / (M : ℝ)) : ℂ) *
      (Ψ.value (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
      (Real.fourierChar (MvPolynomial.eval
        (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) * R x‖) :
    (∀ y r, ‖rationalLiftCharacterTwist M a c y r‖ = 1) ∧
    (∀ r, LipschitzWith (rationalLiftCharacterTwistLip M a)
      (fun y => rationalLiftCharacterTwist M a c y r)) ∧
    (rationalLiftCharacterTwistLip M a : ℝ) ≤ Real.exp (p + q + 8) ∧
    ρ ≤ ‖𝔼 x ∈ S,
      rationalLiftCharacterTwist M a c
        (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ))
        (fun i => (β x i : ZMod M)) *
      (Ψ.value (fun i => MvPolynomial.eval (fun j => (x j : ℝ)) (A i) - (β x i : ℝ)) : ℂ) *
      (Real.fourierChar (MvPolynomial.eval
        (fun j => ((Sum.elim x (β x) j : ℤ) : ℝ)) F) : ℂ) * R x‖ := by
  refine ⟨rationalLiftCharacterTwist_norm M a c, rationalLiftCharacterTwist_lipschitz M a c,
    rationalLiftCharacterTwistLip_le_exp_of_dim M hM a p q hm ha, ?_⟩
  rwa [← rationalLift_major_mean_eq M hM a c S Ψ F A β R]

end Erdos3

end

section

namespace Erdos3

theorem stable_sort_symm_lt {n : ℕ} (w : Fin n → ℕ) {i j : Fin n}
    (hij : i < j) (hw : w i ≤ w j) :
    (Tuple.sort w).symm i < (Tuple.sort w).symm j := by
  by_contra h
  have hji : (Tuple.sort w).symm j < (Tuple.sort w).symm i :=
    lt_of_le_of_ne (le_of_not_gt h) (fun he => hij.ne ((Tuple.sort w).symm.injective he.symm))
  have hwji := Tuple.monotone_sort w hji.le
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hwji
  have htie := (Tuple.isStable_sort w) hji.le
    (by simpa only [Equiv.apply_symm_apply] using le_antisymm hwji hw)
  simp only [Equiv.apply_symm_apply] at htie
  exact hij.not_ge htie

structure SlotInterleaving (D E : ℕ) where
  perm : Equiv.Perm (Fin (D + E))
  left_strictMono : StrictMono (fun i : Fin D => perm.symm (i.castAdd E))
  right_strictMono : StrictMono (fun i : Fin E => perm.symm (i.natAdd D))

namespace SlotInterleaving

variable {D E : ℕ}

def left (I : SlotInterleaving D E) (i : Fin D) : Fin (D + E) :=
  I.perm.symm (i.castAdd E)

def right (I : SlotInterleaving D E) (i : Fin E) : Fin (D + E) :=
  I.perm.symm (i.natAdd D)

def fill (I : SlotInterleaving D E) {R : Type*} (x : Fin D → R) (y : Fin E → R) :
    Fin (D + E) → R := fun k => Fin.append x y (I.perm k)

@[simp] theorem fill_left (I : SlotInterleaving D E) {R : Type*}
    (x : Fin D → R) (y : Fin E → R) (i : Fin D) : I.fill x y (I.left i) = x i := by
  simp [fill, left]

@[simp] theorem fill_right (I : SlotInterleaving D E) {R : Type*}
    (x : Fin D → R) (y : Fin E → R) (i : Fin E) : I.fill x y (I.right i) = y i := by
  simp [fill, right]

theorem cases (I : SlotInterleaving D E) {p : Fin (D + E) → Prop}
    (hl : ∀ i, p (I.left i)) (hr : ∀ i, p (I.right i)) (k : Fin (D + E)) : p k := by
  rw [← I.perm.symm_apply_apply k]
  exact Fin.addCases hl hr (I.perm k)

theorem fill_restrict (I : SlotInterleaving D E) {R : Type*} (x : Fin (D + E) → R) :
    I.fill (fun i => x (I.left i)) (fun i => x (I.right i)) = x := by
  funext k
  apply I.cases (p := fun k => I.fill (fun i => x (I.left i))
    (fun i => x (I.right i)) k = x k) _ _ k <;> intro i <;> simp

def sorted (w : Fin D → ℕ) (v : Fin E → ℕ) (hw : Monotone w) (hv : Monotone v) :
    SlotInterleaving D E where
  perm := Tuple.sort (Fin.append w v)
  left_strictMono i j hij := stable_sort_symm_lt _
    (by simpa only [Fin.lt_def, Fin.val_castAdd] using hij)
    (by simpa using hw hij.le)
  right_strictMono i j hij := stable_sort_symm_lt _ (by simpa using hij)
    (by simpa using hv hij.le)

theorem sorted_weight_mono (w : Fin D → ℕ) (v : Fin E → ℕ)
    (hw : Monotone w) (hv : Monotone v) :
    Monotone ((sorted w v hw hv).fill w v) := Tuple.monotone_sort _

end SlotInterleaving

theorem dist_restrict_coordinates_le {d n : ℕ} (f : Fin d → Fin n)
    (x y : Fin n → ℝ) : dist (fun i => x (f i)) (fun i => y (f i)) ≤ dist x y := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y (f i)

end Erdos3

end

section

namespace Erdos3

namespace TriangularSlots

variable {D E : ℕ}

theorem patchValue_freeze_dist_le (A : TriangularSlots E) (Φ : PatchKernel (D + E))
    (x y : Fin D → ℝ) :
    dist (A.patchValue (Φ.freeze x)) (A.patchValue (Φ.freeze y)) ≤ Φ.lip * dist x y :=
  A.patchValue_dist_le _ _ (mul_nonneg Φ.lip.coe_nonneg dist_nonneg)
    (Φ.freeze_value_dist_le x y)

theorem contributing_prefix_eq (A : TriangularSlots D)
    (B : (Fin D → ℝ) → TriangularSlots E) (Φ : PatchKernel (D + E))
    (b : Fin D → ℤ) (hb : ∀ i, |A.residual b i| ≤ 1 / 3)
    {v : Fin (D + E) → ℤ} (hv : Φ.value ((A.append B).residual v) ≠ 0) :
    slotPrefix v = b := by
  have hr := A.append_residual B (slotPrefix v) (slotSuffix v)
  rw [append_slotPrefix_slotSuffix] at hr
  have hp : ∀ i, |A.residual (slotPrefix v) i| ≤ 1 / 4 := by
    intro i
    have h := Φ.support _ hv (i.castAdd E)
    simpa only [hr, Fin.append_left] using h
  exact A.integer_unique (by norm_num) hp hb

theorem patchValue_append_eq (A : TriangularSlots D)
    (B : (Fin D → ℝ) → TriangularSlots E) (Φ : PatchKernel (D + E))
    (b : Fin D → ℤ) (hb : ∀ i, |A.residual b i| ≤ 1 / 3) :
    (A.append B).patchValue Φ =
      (B (fun i => (b i : ℝ))).patchValue (Φ.freeze (A.residual b)) := by
  by_cases h : ∃ v : Fin (D + E) → ℤ, Φ.value ((A.append B).residual v) ≠ 0
  · obtain ⟨v, hv⟩ := h
    have hp := A.contributing_prefix_eq B Φ b hb hv
    have hvform : Fin.append b (slotSuffix v) = v := by
      rw [← hp, append_slotPrefix_slotSuffix]
    have heq : Φ.value ((A.append B).residual v) =
        (Φ.freeze (A.residual b)).value ((B (fun i => (b i : ℝ))).residual (slotSuffix v)) := by
      rw [← hvform, A.append_residual]
      simp only [slotSuffix_append]
      rfl
    rw [(A.append B).patchValue_eq_of_nonzero Φ hv,
      (B (fun i => (b i : ℝ))).patchValue_eq_of_nonzero _ (by rwa [← heq]), heq]
  · have hz : ∀ v, Φ.value ((A.append B).residual v) = 0 := by simpa using h
    have ht : ∀ c, (Φ.freeze (A.residual b)).value
        ((B (fun i => (b i : ℝ))).residual c) = 0 := by
      intro c
      have heq := hz (Fin.append b c)
      simpa only [A.append_residual, PatchKernel.freeze] using heq
    rw [(A.append B).patchValue_eq_zero Φ hz,
      (B (fun i => (b i : ℝ))).patchValue_eq_zero _ ht]

theorem patchValue_freeze_prefix (A : TriangularSlots D)
    (B : (Fin D → ℝ) → TriangularSlots E) (Φ : PatchKernel (D + E))
    (b : Fin D → ℤ) (z : Fin D → ℝ) {ε : ℝ}
    (hz : ∀ i, |z i| ≤ 1 / 4) (hε : ε < 1 / 12)
    (hclose : dist (A.residual b) z ≤ ε) :
    dist ((A.append B).patchValue Φ)
      ((B (fun i => (b i : ℝ))).patchValue (Φ.freeze z)) ≤ Φ.lip * ε := by
  have hb : ∀ i, |A.residual b i| ≤ 1 / 3 := by
    intro i
    have hcoord := (dist_le_pi_dist (A.residual b) z i).trans hclose
    rw [Real.dist_eq] at hcoord
    have htriangle : |A.residual b i| ≤ |A.residual b i - z i| + |z i| := by
      simpa only [sub_add_cancel] using abs_add_le (A.residual b i - z i) (z i)
    linarith [hz i]
  rw [A.patchValue_append_eq B Φ b hb]
  exact (patchValue_freeze_dist_le _ Φ _ _).trans
    (mul_le_mul_of_nonneg_left hclose Φ.lip.coe_nonneg)

end TriangularSlots

end Erdos3

end

section

namespace Erdos3.TriangularSlots

variable {D E d : ℕ}

@[ext] theorem ext {A B : TriangularSlots d}
    (h : ∀ x i, A.center x i = B.center x i) : A = B := by
  have hc : A.center = B.center := funext (fun x => funext (h x))
  cases A
  cases B
  cases hc
  rfl

def takePrefix (A : TriangularSlots (D + E)) : TriangularSlots D where
  center x i := A.center (Fin.append x 0) (i.castAdd E)
  lower i x y hxy := by
    apply A.lower
    intro j
    refine Fin.addCases (fun k hj => ?_) (fun k hj => ?_) j
    · simp only [Fin.append_left]
      apply hxy
      simpa only [Fin.lt_def, Fin.val_castAdd] using hj
    · simp only [Fin.append_right]

def dropPrefix (A : TriangularSlots (D + E)) (b : Fin D → ℝ) : TriangularSlots E where
  center x i := A.center (Fin.append b x) (i.natAdd D)
  lower i x y hxy := by
    apply A.lower
    intro j
    refine Fin.addCases (fun k hj => ?_) (fun k hj => ?_) j
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
      apply hxy
      simpa only [Fin.lt_def, Fin.val_natAdd, Nat.add_lt_add_iff_left] using hj

theorem append_take_drop (A : TriangularSlots (D + E)) :
    A.takePrefix.append A.dropPrefix = A := by
  apply ext
  intro x i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [append, takePrefix, Fin.append_left]
    apply A.lower
    intro k
    refine Fin.addCases (fun l hk => ?_) (fun l hk => ?_) k
    · simp [slotPrefix]
    · have hbad : D + l.val < j.val := by simpa only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] using hk
      omega
  · simp only [append, dropPrefix, Fin.append_right, append_slotPrefix_slotSuffix]

theorem takePrefix_residual (A : TriangularSlots (D + E)) (v : Fin (D + E) → ℤ) :
    A.takePrefix.residual (slotPrefix v) = slotPrefix (A.residual v) := by
  have h := A.takePrefix.append_residual A.dropPrefix (slotPrefix v) (slotSuffix v)
  rw [append_take_drop, append_slotPrefix_slotSuffix] at h
  have hp := congrArg slotPrefix h
  simpa only [slotPrefix_append] using hp.symm

end Erdos3.TriangularSlots

end

section

namespace Erdos3

variable {D E : ℕ}

namespace TriangularSlots

def interleave (A : TriangularSlots D) (B : TriangularSlots E)
    (I : SlotInterleaving D E) : TriangularSlots (D + E) where
  center x := I.fill (A.center (fun i => x (I.left i)))
    (B.center (fun i => x (I.right i)))
  lower k x y h := by
    apply I.cases (p := fun k =>
      (∀ j, j < k → x j = y j) →
      I.fill (A.center (fun i => x (I.left i))) (B.center (fun i => x (I.right i))) k =
      I.fill (A.center (fun i => y (I.left i))) (B.center (fun i => y (I.right i))) k) _ _ k h
    · intro i hi
      simp only [SlotInterleaving.fill_left]
      exact A.lower i _ _ (fun j hj => hi _ (I.left_strictMono hj))
    · intro i hi
      simp only [SlotInterleaving.fill_right]
      exact B.lower i _ _ (fun j hj => hi _ (I.right_strictMono hj))

@[simp] theorem interleave_residual_left (A : TriangularSlots D) (B : TriangularSlots E)
    (I : SlotInterleaving D E) (z : Fin (D + E) → ℤ) (i : Fin D) :
    (A.interleave B I).residual z (I.left i) = A.residual (fun j => z (I.left j)) i := by
  simp [residual, interleave]

@[simp] theorem interleave_residual_right (A : TriangularSlots D) (B : TriangularSlots E)
    (I : SlotInterleaving D E) (z : Fin (D + E) → ℤ) (i : Fin E) :
    (A.interleave B I).residual z (I.right i) = B.residual (fun j => z (I.right j)) i := by
  simp [residual, interleave]

end TriangularSlots

namespace PatchKernel

def product (Φ : PatchKernel D) (Ψ : PatchKernel E) (I : SlotInterleaving D E) :
    PatchKernel (D + E) where
  value x := Φ.value (fun i => x (I.left i)) * Ψ.value (fun i => x (I.right i))
  nonneg x := mul_nonneg (Φ.nonneg _) (Ψ.nonneg _)
  le_one x := (mul_le_of_le_one_left (Ψ.nonneg _) (Φ.le_one _)).trans (Ψ.le_one _)
  support x hx := by
    have hl := Φ.support _ (mul_ne_zero_iff.mp hx).1
    have hr := Ψ.support _ (mul_ne_zero_iff.mp hx).2
    exact I.cases hl hr
  lip := Φ.lip + Ψ.lip
  lipschitz := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let x₁ := fun i => x (I.left i)
    let x₂ := fun i => x (I.right i)
    let y₁ := fun i => y (I.left i)
    let y₂ := fun i => y (I.right i)
    have hl : dist (Φ.value x₁) (Φ.value y₁) ≤ Φ.lip * dist x y :=
      (Φ.lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_restrict_coordinates_le I.left x y) Φ.lip.coe_nonneg)
    have hr : dist (Ψ.value x₂) (Ψ.value y₂) ≤ Ψ.lip * dist x y :=
      (Ψ.lipschitz.dist_le_mul _ _).trans
        (mul_le_mul_of_nonneg_left (dist_restrict_coordinates_le I.right x y) Ψ.lip.coe_nonneg)
    have h₁ : dist (Φ.value x₁ * Ψ.value x₂) (Φ.value y₁ * Ψ.value x₂) ≤
        dist (Φ.value x₁) (Φ.value y₁) := by
      rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (Ψ.nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Ψ.le_one _)
    have h₂ : dist (Φ.value y₁ * Ψ.value x₂) (Φ.value y₁ * Ψ.value y₂) ≤
        dist (Ψ.value x₂) (Ψ.value y₂) := by
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (Φ.nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Φ.le_one _)
    exact (dist_triangle _ (Φ.value y₁ * Ψ.value x₂) _).trans
      ((add_le_add (h₁.trans hl) (h₂.trans hr)).trans_eq (by simp [add_mul]))

@[simp] theorem product_lip (Φ : PatchKernel D) (Ψ : PatchKernel E)
    (I : SlotInterleaving D E) : (Φ.product Ψ I).lip = Φ.lip + Ψ.lip := rfl

@[simp] theorem product_value_fill (Φ : PatchKernel D) (Ψ : PatchKernel E)
    (I : SlotInterleaving D E) (x : Fin D → ℝ) (y : Fin E → ℝ) :
    (Φ.product Ψ I).value (I.fill x y) = Φ.value x * Ψ.value y := by
  simp [product]

end PatchKernel

namespace TriangularSlots

theorem interleave_kernel_residual (A : TriangularSlots D) (B : TriangularSlots E)
    (Φ : PatchKernel D) (Ψ : PatchKernel E) (I : SlotInterleaving D E)
    (z : Fin (D + E) → ℤ) :
    (Φ.product Ψ I).value ((A.interleave B I).residual z) =
      Φ.value (A.residual (fun j => z (I.left j))) *
      Ψ.value (B.residual (fun j => z (I.right j))) := by
  simp [PatchKernel.product]

theorem interleave_patchValue (A : TriangularSlots D) (B : TriangularSlots E)
    (Φ : PatchKernel D) (Ψ : PatchKernel E) (I : SlotInterleaving D E) :
    (A.interleave B I).patchValue (Φ.product Ψ I) = A.patchValue Φ * B.patchValue Ψ := by
  classical
  by_cases hA : ∃ b, Φ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := hA
    by_cases hB : ∃ c, Ψ.value (B.residual c) ≠ 0
    · obtain ⟨c, hc⟩ := hB
      have hz : (Φ.product Ψ I).value ((A.interleave B I).residual (I.fill b c)) ≠ 0 := by
        simpa [interleave_kernel_residual] using mul_ne_zero hb hc
      rw [(A.interleave B I).patchValue_eq_of_nonzero _ hz,
        A.patchValue_eq_of_nonzero _ hb, B.patchValue_eq_of_nonzero _ hc]
      simp [interleave_kernel_residual]
    · have hc : ∀ c, Ψ.value (B.residual c) = 0 := by simpa using hB
      rw [B.patchValue_eq_zero _ hc, mul_zero]
      apply patchValue_eq_zero
      intro z
      rw [interleave_kernel_residual, hc, mul_zero]
  · have hb : ∀ b, Φ.value (A.residual b) = 0 := by simpa using hA
    rw [A.patchValue_eq_zero _ hb, zero_mul]
    apply patchValue_eq_zero
    intro z
    rw [interleave_kernel_residual, hb, zero_mul]

end TriangularSlots

end Erdos3

end

section

namespace Erdos3.TriangularSlots

variable {D E : ℕ}

theorem factorized_patchValue_at_lift
    (A : TriangularSlots D) (B : (Fin D → ℤ) → TriangularSlots E)
    (T : TriangularSlots (D + E)) (Φ : PatchKernel D) (Ψ : PatchKernel E)
    (K : PatchKernel (D + E)) (I : SlotInterleaving D E)
    (hterm : ∀ z, K.value (T.residual z) =
      Φ.value (A.residual (fun j => z (I.left j))) *
      Ψ.value ((B (fun j => z (I.left j))).residual (fun j => z (I.right j))))
    (b : Fin D → ℤ) (hb : ∀ i, |A.residual b i| ≤ 1 / 3) :
    T.patchValue K = Φ.value (A.residual b) * (B b).patchValue Ψ := by
  have hleft (z : Fin (D + E) → ℤ)
      (hz : Φ.value (A.residual (fun j => z (I.left j))) ≠ 0) :
      (fun j => z (I.left j)) = b :=
    A.integer_unique (by norm_num) (Φ.support _ hz) hb
  by_cases hφ : Φ.value (A.residual b) = 0
  · rw [hφ, zero_mul]
    apply T.patchValue_eq_zero K
    intro z
    rw [hterm]
    by_cases hz : Φ.value (A.residual (fun j => z (I.left j))) = 0
    · rw [hz, zero_mul]
    · rw [hleft z hz, hφ, zero_mul]
  · by_cases hc : ∃ c, Ψ.value ((B b).residual c) ≠ 0
    · obtain ⟨c, hc⟩ := hc
      have hz : K.value (T.residual (I.fill b c)) ≠ 0 := by
        simpa only [hterm, SlotInterleaving.fill_left, SlotInterleaving.fill_right] using
          mul_ne_zero hφ hc
      rw [T.patchValue_eq_of_nonzero K hz, (B b).patchValue_eq_of_nonzero Ψ hc, hterm]
      simp only [SlotInterleaving.fill_left, SlotInterleaving.fill_right]
    · have hc : ∀ c, Ψ.value ((B b).residual c) = 0 := by simpa using hc
      rw [(B b).patchValue_eq_zero Ψ hc, mul_zero]
      apply T.patchValue_eq_zero K
      intro z
      rw [hterm]
      by_cases hz : Φ.value (A.residual (fun j => z (I.left j))) = 0
      · rw [hz, zero_mul]
      · rw [hleft z hz, hc, mul_zero]

theorem factorized_patchValue
    (A : TriangularSlots D) (B : (Fin D → ℤ) → TriangularSlots E)
    (T : TriangularSlots (D + E)) (Φ : PatchKernel D) (Ψ : PatchKernel E)
    (K : PatchKernel (D + E)) (I : SlotInterleaving D E)
    (hterm : ∀ z, K.value (T.residual z) =
      Φ.value (A.residual (fun j => z (I.left j))) *
      Ψ.value ((B (fun j => z (I.left j))).residual (fun j => z (I.right j)))) :
    T.patchValue K = ∑' b, Φ.value (A.residual b) * (B b).patchValue Ψ := by
  classical
  by_cases h : ∃ b, Φ.value (A.residual b) ≠ 0
  · obtain ⟨b, hb⟩ := h
    rw [A.factorized_patchValue_at_lift B T Φ Ψ K I hterm b
      (fun i => (Φ.support _ hb i).trans (by norm_num))]
    symm
    apply tsum_eq_single b
    intro c hcb
    have hc : Φ.value (A.residual c) = 0 := by
      by_contra hc
      exact hcb (A.contributing_unique Φ hc hb)
    rw [hc, zero_mul]
  · have hzero : ∀ b, Φ.value (A.residual b) = 0 := by simpa using h
    rw [T.patchValue_eq_zero K (fun z => by rw [hterm, hzero, zero_mul])]
    simp only [hzero, zero_mul, tsum_zero]

end Erdos3.TriangularSlots

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerAffineResidues
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def integerJetMatrix {α K O J : Type*} [DecidableEq α]
    (basis : J → MvPolynomial K ℤ) (vertices : Finset α → K → ℤ)
    (rows : O → Finset α) : Matrix O J ℤ :=
  fun o j => booleanCoefficient (fun t => MvPolynomial.eval (vertices t) (basis j)) (rows o)

theorem integerJetMatrix_apply_coefficients {α K O J : Type*} [DecidableEq α] [Fintype J]
    (basis : J → MvPolynomial K ℤ) (vertices : Finset α → K → ℤ)
    (rows : O → Finset α) (c : J → ℤ) (o : O) :
    (integerJetMatrix basis vertices rows *ᵥ c) o =
      booleanCoefficient (fun t => MvPolynomial.eval (vertices t)
        (∑ j, MvPolynomial.C (c j) * basis j)) (rows o) := by
  simp only [map_sum, map_mul, MvPolynomial.eval_C,
    booleanCoefficient_sum, booleanCoefficient_const_mul]
  change (∑ j, integerJetMatrix basis vertices rows o j * c j) = _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem integerJetMatrix_residue_eq {α K O J : Type*} [DecidableEq α]
    (basis : J → MvPolynomial K ℤ) (vertices vertices' : Finset α → K → ℤ)
    (rows : O → Finset α) (m : ℕ)
    (hvertices : ∀ o t, t ∈ (rows o).powerset →
      integerResidueMap K m (vertices t) = integerResidueMap K m (vertices' t)) :
    integerResidueMatrix (integerJetMatrix basis vertices rows) m =
      integerResidueMatrix (integerJetMatrix basis vertices' rows) m := by
  ext o j
  apply integerBooleanCoefficient_congr
  intro t ht
  exact integerPolynomial_eval_congr (basis j) m (hvertices o t ht)

theorem integerJetMatrix_image_eq {α K O J : Type*} [DecidableEq α] [Fintype O] [Fintype J]
    (basis : J → MvPolynomial K ℤ) (vertices vertices' : Finset α → K → ℤ)
    (rows : O → Finset α) (m : ℕ)
    (hvertices : ∀ o t, t ∈ (rows o).powerset →
      integerResidueMap K m (vertices t) = integerResidueMap K m (vertices' t))
    (hperiod : integerScalarLattice O (m : ℤ) ≤ (integerJetMatrix basis vertices rows).mulVecLin.range)
    (hperiod' : integerScalarLattice O (m : ℤ) ≤ (integerJetMatrix basis vertices' rows).mulVecLin.range) :
    (integerJetMatrix basis vertices rows).mulVecLin.range =
      (integerJetMatrix basis vertices' rows).mulVecLin.range :=
  integerMatrixImage_eq_of_residueMatrix _ _ m hperiod hperiod'
    (integerJetMatrix_residue_eq basis vertices vertices' rows m hvertices)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerBooleanInterpolant {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℤ) (a : ℤ) (h : ℕ) (s : Finset α) : MvPolynomial K ℤ :=
  MvPolynomial.C (a ^ (h - s.card)) * ∏ r ∈ s, q r

theorem integerBooleanInterpolant_eval {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℤ) (a : ℤ) (h : ℕ) (s : Finset α) (hs : s.card ≤ h)
    (vertices : Finset α → K → ℤ)
    (hq : ∀ r t, MvPolynomial.eval (vertices t) (q r) = if r ∈ t then a else 0)
    (t : Finset α) :
    MvPolynomial.eval (vertices t) (integerBooleanInterpolant q a h s) =
      a ^ h * if s ⊆ t then 1 else 0 := by
  have hprod : (∏ r ∈ s, MvPolynomial.eval (vertices t) (q r)) =
      if s ⊆ t then a ^ s.card else 0 := by
    by_cases hst : s ⊆ t
    · rw [ite_eq_left hst]
      calc
        _ = ∏ _r ∈ s, a := Finset.prod_congr rfl (fun r hr => by rw [hq r t, ite_eq_left (hst hr)])
        _ = _ := by simp
    · rw [ite_eq_right hst]
      obtain ⟨r, hrs, hrt⟩ := Finset.not_subset.mp hst
      exact Finset.prod_eq_zero hrs (by rw [hq r t, ite_eq_right hrt])
  rw [integerBooleanInterpolant, map_mul, MvPolynomial.eval_C, map_prod, hprod]
  by_cases hst : s ⊆ t
  · simp only [ite_eq_left hst, mul_one]
    rw [← pow_add, Nat.sub_add_cancel hs]
  · simp only [ite_eq_right hst, mul_zero]

theorem integerBooleanInterpolant_jet {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℤ) (a : ℤ) (h : ℕ) (s : Finset α) (hs : s.card ≤ h)
    (vertices : Finset α → K → ℤ)
    (hq : ∀ r t, MvPolynomial.eval (vertices t) (q r) = if r ∈ t then a else 0)
    (row : Finset α) :
    booleanCoefficient (fun t => MvPolynomial.eval (vertices t)
      (integerBooleanInterpolant q a h s)) row = if row = s then a ^ h else 0 := by
  simp_rw [integerBooleanInterpolant_eval q a h s hs vertices hq]
  rw [booleanCoefficient_const_mul, booleanCoefficient_monomial]
  split_ifs <;> simp

theorem integerBooleanInterpolant_degree {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℤ) (a : ℤ) (h : ℕ) (s : Finset α) (hs : s.card ≤ h)
    (hq : ∀ r ∈ s, (q r).totalDegree ≤ 1) :
    (integerBooleanInterpolant q a h s).totalDegree ≤ h := by
  unfold integerBooleanInterpolant
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  apply (MvPolynomial.totalDegree_finsetProd s q).trans
  calc
    _ ≤ ∑ _r ∈ s, 1 := Finset.sum_le_sum hq
    _ = s.card := by simp
    _ ≤ h := hs

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def integerAffineCube {α K : Type*} (root : K → ℤ) (difference : α → K → ℤ)
    (t : Finset α) : K → ℤ := fun k => root k + ∑ r ∈ t, difference r k

noncomputable def integerAffineNumerator {K : Type*} [Fintype K]
    (root n : K → ℤ) : MvPolynomial K ℤ :=
  ∑ k, MvPolynomial.C (n k) * (MvPolynomial.X k - MvPolynomial.C (root k))

theorem integerAffineNumerator_eval {α K : Type*} [Fintype K]
    (root n : K → ℤ) (difference : α → K → ℤ) (t : Finset α) :
    MvPolynomial.eval (integerAffineCube root difference t) (integerAffineNumerator root n) =
      ∑ r ∈ t, ∑ k, n k * difference r k := by
  simp only [integerAffineNumerator, map_sum, map_mul, map_sub,
    MvPolynomial.eval_C, MvPolynomial.eval_X, integerAffineCube, add_sub_cancel_left,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem integerAffineNumerator_boolean {α K : Type*} [DecidableEq α] [Fintype K]
    (root : K → ℤ) (difference : α → K → ℤ) (n : α → K → ℤ) (a : ℤ)
    (hdual : ∀ r s, (∑ k, n r k * difference s k) = if r = s then a else 0)
    (r : α) (t : Finset α) :
    MvPolynomial.eval (integerAffineCube root difference t) (integerAffineNumerator root (n r)) =
      if r ∈ t then a else 0 := by
  rw [integerAffineNumerator_eval]
  simp only [hdual, Finset.sum_ite_eq]

theorem integerAffineNumerator_degree {K : Type*} [Fintype K] (root n : K → ℤ) :
    (integerAffineNumerator root n).totalDegree ≤ 1 := by
  unfold integerAffineNumerator
  apply MvPolynomial.totalDegree_finsetSum_le
  intro k _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)

theorem integerAffine_interpolation {α K : Type*} [DecidableEq α] [Fintype K]
    (root : K → ℤ) (difference : α → K → ℤ) (n : α → K → ℤ) (a : ℤ)
    (hdual : ∀ r s, (∑ k, n r k * difference s k) = if r = s then a else 0)
    (h : ℕ) (s : Finset α) (hs : s.card ≤ h) :
    ∃ p : MvPolynomial K ℤ, p.totalDegree ≤ h ∧ ∀ row : Finset α,
      booleanCoefficient (fun t => MvPolynomial.eval (integerAffineCube root difference t) p) row =
        if row = s then a ^ h else 0 := by
  let q := fun r => integerAffineNumerator root (n r)
  refine ⟨integerBooleanInterpolant q a h s,
    integerBooleanInterpolant_degree q a h s hs (fun r _ => integerAffineNumerator_degree root (n r)), ?_⟩
  exact integerBooleanInterpolant_jet q a h s hs (integerAffineCube root difference)
    (integerAffineNumerator_boolean root difference n a hdual)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem exists_integer_kernel_dual {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
    (D : Matrix α K ℤ) (a : ℤ) (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range) :
    ∃ n : α → K → ℤ, ∀ r s, (∑ k, n r k * D s k) = if r = s then a else 0 := by
  have hex (r : α) : ∃ n : K → ℤ, D *ᵥ n = a • Pi.single r 1 :=
    hperiod ((integerScalarLattice_mem a _).mpr ⟨Pi.single r 1, rfl⟩)
  choose n hn using hex
  refine ⟨n, fun r s => ?_⟩
  calc
    _ = (D *ᵥ n r) s := by simp [Matrix.mulVec, dotProduct, mul_comm]
    _ = (a • (Pi.single r 1 : α → ℤ)) s := congrFun (hn r) s
    _ = _ := by
      by_cases hrs : r = s
      · subst s; simp
      · simp [hrs, Ne.symm hrs]

theorem integerKernel_interpolation {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
    (D : Matrix α K ℤ) (a : ℤ) (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (root : K → ℤ) (h : ℕ) (s : Finset α) (hs : s.card ≤ h) :
    ∃ p : MvPolynomial K ℤ, p.totalDegree ≤ h ∧ ∀ row : Finset α,
      booleanCoefficient (fun t => MvPolynomial.eval (integerAffineCube root D t) p) row =
        if row = s then a ^ h else 0 := by
  obtain ⟨n, hn⟩ := exists_integer_kernel_dual D a hperiod
  exact integerAffine_interpolation root D n a hn h s hs

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def realAffineCube {α K : Type*} (root : K → ℝ) (difference : α → K → ℝ)
    (t : Finset α) : K → ℝ := fun k => root k + ∑ r ∈ t, difference r k

noncomputable def realAffineDualPolynomial {I K : Type*} [Fintype I]
    (root : K → ℝ) (selection : I → K) (n : I → ℝ) : MvPolynomial K ℝ :=
  ∑ j, MvPolynomial.C (n j) *
    (MvPolynomial.X (selection j) - MvPolynomial.C (root (selection j)))

theorem realAffineDualPolynomial_eval {α I K : Type*} [Fintype I]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : I → K)
    (n : I → ℝ) (t : Finset α) :
    MvPolynomial.eval (realAffineCube root difference t)
      (realAffineDualPolynomial root selection n) =
        ∑ r ∈ t, ∑ j, n j * difference r (selection j) := by
  simp only [realAffineDualPolynomial, map_sum, map_mul, map_sub,
    MvPolynomial.eval_C, MvPolynomial.eval_X, realAffineCube,
    add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_comm

theorem realAffineDualPolynomial_boolean {α I K : Type*}
    [DecidableEq α] [Fintype I]
    (root : K → ℝ) (difference : α → K → ℝ) (selection : I → K)
    (n : α → I → ℝ)
    (hdual : ∀ r s, (∑ j, n r j * difference s (selection j)) =
      if r = s then 1 else 0) (r : α) (t : Finset α) :
    MvPolynomial.eval (realAffineCube root difference t)
      (realAffineDualPolynomial root selection (n r)) = if r ∈ t then 1 else 0 := by
  rw [realAffineDualPolynomial_eval]
  simp only [hdual, Finset.sum_ite_eq]

theorem realAffineDualPolynomial_degree {I K : Type*} [Fintype I]
    (root : K → ℝ) (selection : I → K) (n : I → ℝ) :
    (realAffineDualPolynomial root selection n).totalDegree ≤ 1 := by
  unfold realAffineDualPolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (by simp)

theorem realPolynomialMass_neg {K : Type*} (p : MvPolynomial K ℝ) :
    realPolynomialMass (-p) = realPolynomialMass p := by
  classical
  simp [realPolynomialMass]

theorem realPolynomialMass_sub_le {K : Type*} (p q : MvPolynomial K ℝ) :
    realPolynomialMass (p - q) ≤ realPolynomialMass p + realPolynomialMass q := by
  simpa only [sub_eq_add_neg, realPolynomialMass_neg] using realPolynomialMass_add_le p (-q)

theorem realAffineDualPolynomial_mass {I K : Type*} [Fintype I]
    (root : K → ℝ) (selection : I → K) (n : I → ℝ)
    (hroot : ∀ j, |root (selection j)| ≤ 1) {V : ℝ} (hV : 0 ≤ V)
    (hn : ∀ j, |n j| ≤ V) :
    realPolynomialMass (realAffineDualPolynomial root selection n) ≤
      (Fintype.card I : ℝ) * (2 * V) := by
  unfold realAffineDualPolynomial
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : I, 2 * V := by
      apply Finset.sum_le_sum
      intro j _
      apply (realPolynomialMass_C_mul_le _ _).trans
      have hm : realPolynomialMass
          (MvPolynomial.X (selection j) - MvPolynomial.C (root (selection j))) ≤ 2 := by
        apply (realPolynomialMass_sub_le _ _).trans
        simp only [realPolynomialMass_X, realPolynomialMass_C]
        linarith [hroot j]
      calc
        _ ≤ V * 2 := mul_le_mul (hn j) hm (realPolynomialMass_nonneg _) hV
        _ = 2 * V := mul_comm _ _
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def boundedDegreeIntegerJetMatrix {α K O : Type*} [DecidableEq α] [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (h : ℕ) (rows : O → Finset α) :
    Matrix O (BoundedIntegerExponent K h) ℤ :=
  integerJetMatrix (fun e => MvPolynomial.monomial e.val 1) (integerAffineCube root D) rows

theorem boundedDegreeIntegerJetMatrix_period {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (h : ℕ) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h) :
    integerScalarLattice O (a ^ h) ≤ (boundedDegreeIntegerJetMatrix root D h rows).mulVecLin.range := by
  classical
  have hex (o : O) := integerKernel_interpolation D a hperiod root h (rows o) (hdegree o)
  choose p hp hjet using hex
  let E := boundedDegreeIntegerJetMatrix root D h rows
  have hunit (o : O) : a ^ h • Pi.single o 1 ∈ E.mulVecLin.range := by
    let c : BoundedIntegerExponent K h → ℤ := fun e => (p o).coeff e.val
    refine ⟨c, ?_⟩
    ext r
    change (integerJetMatrix (fun e : BoundedIntegerExponent K h => MvPolynomial.monomial e.val 1)
      (integerAffineCube root D) rows *ᵥ c) r = _
    rw [integerJetMatrix_apply_coefficients]
    change booleanCoefficient (fun t => MvPolynomial.eval (integerAffineCube root D t)
      (∑ e : BoundedIntegerExponent K h, MvPolynomial.C ((p o).coeff e.val) *
        MvPolynomial.monomial e.val 1)) (rows r) = _
    rw [boundedIntegerPolynomial_expansion (p o) h (hp o), hjet o]
    by_cases hro : r = o
    · subst r; simp
    · simp [hinj.eq_iff, hro]
  rintro y ⟨z, rfl⟩
  change a ^ h • z ∈ E.mulVecLin.range
  have hs : (∑ o, z o • (a ^ h • Pi.single o 1)) ∈ E.mulVecLin.range :=
    E.mulVecLin.range.sum_mem (fun o _ => E.mulVecLin.range.smul_mem (z o) (hunit o))
  convert hs using 1
  ext r
  simp [Pi.single_apply, mul_comm]

theorem boundedDegreeIntegerJetMatrix_index_le {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℕ) [NeZero a]
    (hperiod : integerScalarLattice α (a : ℤ) ≤ D.mulVecLin.range)
    (h : ℕ) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h) :
    (boundedDegreeIntegerJetMatrix root D h rows).mulVecLin.range.toAddSubgroup.index ≤
      (a ^ h) ^ Fintype.card O := by
  have hp := boundedDegreeIntegerJetMatrix_period root D (a : ℤ) hperiod h rows hinj hdegree
  rw [← Nat.cast_pow] at hp
  exact residueLatticeImage_index_le _ (a ^ h) hp

theorem integerScalarLattice_pow_le {O : Type*} [Fintype O]
    (a : ℤ) {h s : ℕ} (hh : h ≤ s) :
    integerScalarLattice O (a ^ s) ≤ integerScalarLattice O (a ^ h) := by
  rintro y ⟨z, rfl⟩
  refine ⟨a ^ (s - h) • z, ?_⟩
  change a ^ h • (a ^ (s - h) • z) = a ^ s • z
  rw [smul_smul, ← pow_add, Nat.add_sub_of_le hh]

theorem boundedDegreeIntegerJetMatrix_common_period {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (s h : ℕ) (hh : h ≤ s) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h) :
    integerScalarLattice O (a ^ s) ≤ (boundedDegreeIntegerJetMatrix root D h rows).mulVecLin.range :=
  (integerScalarLattice_pow_le a hh).trans
    (boundedDegreeIntegerJetMatrix_period root D a hperiod h rows hinj hdegree)

theorem boundedDegreeIntegerJetMatrix_residue_iff {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℕ)
    (hperiod : integerScalarLattice α (a : ℤ) ≤ D.mulVecLin.range)
    (s h : ℕ) (hh : h ≤ s) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h) (v : O → ℤ) :
    v ∈ (boundedDegreeIntegerJetMatrix root D h rows).mulVecLin.range ↔
      ∃ x : BoundedIntegerExponent K h → ZMod (a ^ s),
        integerResidueMatrix (boundedDegreeIntegerJetMatrix root D h rows) (a ^ s) *ᵥ x =
          integerResidueMap O (a ^ s) v := by
  have hp := boundedDegreeIntegerJetMatrix_common_period root D (a : ℤ) hperiod s h hh rows hinj hdegree
  rw [← Nat.cast_pow] at hp
  exact integerMatrixImage_residue_iff _ (a ^ s) hp v

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem integerAffineCube_residue_eq {α K : Type*}
    (root root' : K → ℤ) (D D' : Matrix α K ℤ) (m : ℕ)
    (hroot : integerResidueMap K m root = integerResidueMap K m root')
    (hD : integerResidueMatrix D m = integerResidueMatrix D' m) (t : Finset α) :
    integerResidueMap K m (integerAffineCube root D t) =
      integerResidueMap K m (integerAffineCube root' D' t) := by
  funext k
  change ((root k + ∑ r ∈ t, D r k : ℤ) : ZMod m) =
    ((root' k + ∑ r ∈ t, D' r k : ℤ) : ZMod m)
  push_cast
  have hk : (root k : ZMod m) = (root' k : ZMod m) := congrFun hroot k
  rw [hk]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  exact congrFun (congrFun hD r) k

theorem boundedDegreeIntegerJetMatrix_residue_eq {α K O : Type*}
    [DecidableEq α] [Fintype K]
    (root root' : K → ℤ) (D D' : Matrix α K ℤ) (h : ℕ) (rows : O → Finset α) (m : ℕ)
    (hroot : integerResidueMap K m root = integerResidueMap K m root')
    (hD : integerResidueMatrix D m = integerResidueMatrix D' m) :
    integerResidueMatrix (boundedDegreeIntegerJetMatrix root D h rows) m =
      integerResidueMatrix (boundedDegreeIntegerJetMatrix root' D' h rows) m := by
  apply integerJetMatrix_residue_eq
  intro o t _
  exact integerAffineCube_residue_eq root root' D D' m hroot hD t

theorem boundedDegreeIntegerJetMatrix_image_eq {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O]
    (root root' : K → ℤ) (D D' : Matrix α K ℤ) (a : ℕ)
    (hperiod : integerScalarLattice α (a : ℤ) ≤ D.mulVecLin.range)
    (hperiod' : integerScalarLattice α (a : ℤ) ≤ D'.mulVecLin.range)
    (s h : ℕ) (hh : h ≤ s) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h)
    (hroot : integerResidueMap K (a ^ s) root = integerResidueMap K (a ^ s) root')
    (hD : integerResidueMatrix D (a ^ s) = integerResidueMatrix D' (a ^ s)) :
    (boundedDegreeIntegerJetMatrix root D h rows).mulVecLin.range =
      (boundedDegreeIntegerJetMatrix root' D' h rows).mulVecLin.range := by
  have hp := boundedDegreeIntegerJetMatrix_common_period root D (a : ℤ) hperiod s h hh rows hinj hdegree
  have hp' := boundedDegreeIntegerJetMatrix_common_period root' D' (a : ℤ) hperiod' s h hh rows hinj hdegree
  rw [← Nat.cast_pow] at hp hp'
  exact integerMatrixImage_eq_of_residueMatrix _ _ (a ^ s) hp hp'
    (boundedDegreeIntegerJetMatrix_residue_eq root root' D D' h rows (a ^ s) hroot hD)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FrozenPartitionScore
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

noncomputable def partitionCell (cell : Ω → ι) (i : ι) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun x => cell x = i)

omit [Fintype ι] in
theorem mem_partitionCell (cell : Ω → ι) (i : ι) (x : Ω) :
    x ∈ partitionCell cell i ↔ cell x = i := by
  classical
  simp [partitionCell]

theorem sum_partitionCell (cell : Ω → ι) (f : Ω → ℝ) :
    (∑ i, ∑ x ∈ partitionCell cell i, f x) = ∑ x, f x := by
  classical
  simp only [partitionCell, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem card_partitionCell_sum (cell : Ω → ι) :
    (∑ i, ((partitionCell cell i).card : ℝ)) = (Fintype.card Ω : ℝ) := by
  simpa using sum_partitionCell cell (fun _ => 1)

omit [Fintype Ω] in
theorem score_le_frozen_on_cell (S : Finset Ω) (f B : Ω → ℝ) {b c ω : ℝ}
    (hf : ∀ x ∈ S, |f x - b| ≤ 1)
    (hclose : ∀ x ∈ S, |B x - c| ≤ ω) :
    (∑ x ∈ S, (f x - b) * B x) ≤ c * (∑ x ∈ S, (f x - b)) + ω * S.card := by
  have hpoint (x : Ω) (hx : x ∈ S) :
      (f x - b) * B x ≤ c * (f x - b) + ω := by
    have hprod : (f x - b) * (B x - c) ≤ ω := by
      calc
        _ ≤ |(f x - b) * (B x - c)| := le_abs_self _
        _ = |f x - b| * |B x - c| := abs_mul _ _
        _ ≤ 1 * ω := mul_le_mul (hf x hx) (hclose x hx) (abs_nonneg _) (by norm_num)
        _ = ω := one_mul _
    nlinarith
  calc
    _ ≤ ∑ x ∈ S, (c * (f x - b) + ω) := Finset.sum_le_sum hpoint
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

theorem exists_large_cell_positive_sum (cell : Ω → ι) (f B : Ω → ℝ) (c : ι → ℝ)
    {b ω : ℝ} (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ x, B x ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i, 0 ≤ c i)
    (hω : 0 ≤ ω) (hclose : ∀ x, |B x - c (cell x)| ≤ ω)
    (hscore : (Fintype.card ι : ℝ) * L + ω * Fintype.card Ω <
      ∑ x, (f x - b) * B x) :
    ∃ i, L ≤ ((partitionCell cell i).card : ℝ) ∧
      0 < ∑ x ∈ partitionCell cell i, (f x - b) := by
  classical
  by_contra hnone
  push Not at hnone
  have hcell (i : ι) :
      (∑ x ∈ partitionCell cell i, (f x - b) * B x) ≤
        (L : ℝ) + ω * (partitionCell cell i).card := by
    by_cases hlarge : L ≤ ((partitionCell cell i).card : ℝ)
    · have hbalanced := hnone i hlarge
      have hfreeze := score_le_frozen_on_cell (partitionCell cell i) f B (b := b) (c := c i)
        (fun x _ => abs_le.mpr ⟨by linarith [(hf x).1, hb.2], by linarith [(hf x).2, hb.1]⟩)
        (fun x hx => by simpa only [(mem_partitionCell cell i x).mp hx] using hclose x)
      have hnonpos : c i * (∑ x ∈ partitionCell cell i, (f x - b)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hc i) hbalanced
      linarith
    · have hbound : (∑ x ∈ partitionCell cell i, (f x - b) * B x) ≤
          ((partitionCell cell i).card : ℝ) := by
        calc
          _ ≤ ∑ x ∈ partitionCell cell i, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro x _
            exact ((mul_le_mul_of_nonneg_right (show f x - b ≤ 1 by linarith [(hf x).2, hb.1])
              (hB x).1).trans_eq (one_mul _)).trans (hB x).2
          _ = _ := by simp
      have hcard : ((partitionCell cell i).card : ℝ) ≤ L := le_of_lt (lt_of_not_ge hlarge)
      have herror : 0 ≤ ω * (partitionCell cell i).card := mul_nonneg hω (Nat.cast_nonneg _)
      linarith
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hcell i)
  rw [sum_partitionCell] at htotal
  have hbudget : (∑ i, ((L : ℝ) + ω * (partitionCell cell i).card)) =
      (Fintype.card ι : ℝ) * L + ω * Fintype.card Ω := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, card_partitionCell_sum]
    simp
  rw [hbudget] at htotal
  exact (not_lt_of_ge htotal) hscore

theorem exists_large_cell_density_increment (cell : Ω → ι) (f B : Ω → ℝ) (c : ι → ℝ)
    {b ω : ℝ} (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ x, B x ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i, 0 ≤ c i)
    (hω : 0 ≤ ω) (hclose : ∀ x, |B x - c (cell x)| ≤ ω)
    (hscore : (Fintype.card ι : ℝ) * L + ω * Fintype.card Ω <
      ∑ x, (f x - b) * B x) :
    ∃ i, L ≤ ((partitionCell cell i).card : ℝ) ∧
      b < 𝔼 x ∈ partitionCell cell i, f x := by
  obtain ⟨i, hlarge, hpos⟩ := exists_large_cell_positive_sum cell f B c L hL hf hb hB hc hω hclose hscore
  have hne : (partitionCell cell i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hpos
    simp at hpos
  refine ⟨i, hlarge, ?_⟩
  rw [Finset.expect_eq_sum_div_card]
  apply (lt_div_iff₀ (show (0 : ℝ) < (partitionCell cell i).card by exact_mod_cast hne.card_pos)).mpr
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hpos
  nlinarith

theorem exists_large_cell_of_normalized_score [Nonempty Ω]
    (cell : Ω → ι) (f B : Ω → ℝ) (c : ι → ℝ)
    {b ω σ : ℝ} (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ x, B x ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i, 0 ≤ c i)
    (hω : 0 ≤ ω) (hclose : ∀ x, |B x - c (cell x)| ≤ ω)
    (hscore : σ ≤ 𝔼 x, (f x - b) * B x)
    (hbudget : (Fintype.card ι : ℝ) * L / Fintype.card Ω + ω < σ) :
    ∃ i, L ≤ ((partitionCell cell i).card : ℝ) ∧
      b < 𝔼 x ∈ partitionCell cell i, f x := by
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hscore' : σ * Fintype.card Ω ≤ ∑ x, (f x - b) * B x := by
    apply (le_div_iff₀ hN).mp
    simpa only [Fintype.expect_eq_sum_div_card] using hscore
  apply exists_large_cell_density_increment cell f B c L hL hf hb hB hc hω hclose
  apply lt_of_lt_of_le _ hscore'
  calc
    _ = ((Fintype.card ι : ℝ) * L / Fintype.card Ω + ω) * Fintype.card Ω := by
      rw [add_mul, div_mul_cancel₀ _ hN.ne']
    _ < σ * Fintype.card Ω := mul_lt_mul_of_pos_right hbudget hN

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_good_partition_score {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I]
    (cell : Ω → I) (good : I → Prop) [DecidablePred good] (g : Ω → ℝ) {B τ ρ S : ℝ}
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hg : ∀ x, g x ≤ B)
    (hbad : (𝔼 x, if good (cell x) then (0 : ℝ) else 1) ≤ ρ)
    (hscore : S ≤ 𝔼 x, g x) (hbudget : τ + B * ρ < S) :
    ∃ i, good i ∧ τ < 𝔼 x ∈ partitionCell cell i, g x := by
  classical
  by_contra! hnone
  let b : Ω → ℝ := fun x => if good (cell x) then 0 else 1
  have hcell (i : I) : (∑ x ∈ partitionCell cell i, g x) ≤
      τ * (partitionCell cell i).card + B * ∑ x ∈ partitionCell cell i, b x := by
    by_cases hi : good i
    · have hb : (∑ x ∈ partitionCell cell i, b x) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        simp only [b, (mem_partitionCell _ _ _).mp hx, hi, ite_true]
      rw [hb, mul_zero, add_zero]
      have h := mul_le_mul_of_nonneg_left (hnone i hi)
        (Nat.cast_nonneg (partitionCell cell i).card : (0 : ℝ) ≤ _)
      rw [Finset.card_mul_expect] at h
      simpa only [mul_comm] using h
    · have hb : (∑ x ∈ partitionCell cell i, b x) = (partitionCell cell i).card := by
        calc
          _ = ∑ _x ∈ partitionCell cell i, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro x hx
            simp only [b, (mem_partitionCell _ _ _).mp hx, hi, ite_false]
          _ = _ := by simp
      rw [hb]
      have hs : (∑ x ∈ partitionCell cell i, g x) ≤ B * (partitionCell cell i).card := by
        calc
          _ ≤ ∑ _x ∈ partitionCell cell i, B := Finset.sum_le_sum (fun x _ => hg x)
          _ = _ := by simp [mul_comm]
      exact hs.trans (le_add_of_nonneg_left (mul_nonneg hτ (Nat.cast_nonneg _)))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset I)) => hcell i)
  rw [sum_partitionCell, Finset.sum_add_distrib, ← Finset.mul_sum, card_partitionCell_sum,
    ← Finset.mul_sum, sum_partitionCell] at hsum
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hupper : (𝔼 x, g x) ≤ τ + B * (𝔼 x, b x) := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
    apply (div_le_iff₀ hN).mpr
    convert hsum using 1
    field_simp
  have hb : (𝔼 x, b x) ≤ ρ := hbad
  have hfinal := hupper.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hB))
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_large_cell_score {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]
    (cell : Ω → ι) (g : Ω → ℝ) {σ τ L : ℝ} (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (hg : ∀ x, g x ≤ 1) (hscore : σ ≤ 𝔼 x, g x)
    (hbudget : (Fintype.card ι : ℝ) * L / Fintype.card Ω + τ < σ) :
    ∃ i, L ≤ ((partitionCell cell i).card : ℝ) ∧ τ < 𝔼 x ∈ partitionCell cell i, g x := by
  classical
  by_contra! hnone
  have hcell (i : ι) : (∑ x ∈ partitionCell cell i, g x) ≤ L + τ * (partitionCell cell i).card := by
    by_cases hlarge : L ≤ ((partitionCell cell i).card : ℝ)
    · have h := mul_le_mul_of_nonneg_left (hnone i hlarge) (Nat.cast_nonneg (partitionCell cell i).card : (0 : ℝ) ≤ _)
      rw [Finset.card_mul_expect] at h
      nlinarith
    · have hsum : (∑ x ∈ partitionCell cell i, g x) ≤ ((partitionCell cell i).card : ℝ) := by
        calc
          _ ≤ ∑ x ∈ partitionCell cell i, (1 : ℝ) := Finset.sum_le_sum fun x _ => hg x
          _ = _ := by simp
      have hnonneg := mul_nonneg hτ (Nat.cast_nonneg (partitionCell cell i).card : (0 : ℝ) ≤ _)
      linarith
  have htotal := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hcell i)
  rw [sum_partitionCell, Finset.sum_add_distrib, ← Finset.mul_sum, card_partitionCell_sum] at htotal
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htotal
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hscore' := (le_div_iff₀ hN).mp (show σ ≤ (∑ x, g x) / Fintype.card Ω by
    simpa only [Fintype.expect_eq_sum_div_card] using hscore)
  have hbudget' := mul_lt_mul_of_pos_right hbudget hN
  rw [add_mul, div_mul_cancel₀ _ hN.ne'] at hbudget'
  nlinarith

theorem weighted_score_le_of_close {f b B C ε : ℝ}
    (hf : f ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hclose : dist B C ≤ ε) : (f - b) * B ≤ (f - b) * C + ε := by
  have hf' : |f - b| ≤ 1 := abs_le.mpr ⟨by linarith [hf.1, hb.2], by linarith [hf.2, hb.1]⟩
  have hdiff : (f - b) * (B - C) ≤ ε := by
    calc
      _ ≤ |(f - b) * (B - C)| := le_abs_self _
      _ = |f - b| * |B - C| := abs_mul _ _
      _ ≤ 1 * ε := mul_le_mul hf' (by simpa only [Real.dist_eq] using hclose) (abs_nonneg _) (by norm_num)
      _ = ε := one_mul _
  nlinarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem unit_weight_score_error {a W V ε : ℝ} (ha : |a| ≤ 1) (hclose : dist W V ≤ ε) :
    a * W ≤ a * V + ε := by
  have h : a * (W - V) ≤ ε := by
    calc
      _ ≤ |a * (W - V)| := le_abs_self _
      _ = |a| * |W - V| := abs_mul _ _
      _ ≤ 1 * ε := mul_le_mul ha (by simpa only [Real.dist_eq] using hclose) (abs_nonneg _) (by norm_num)
      _ = ε := one_mul _
  nlinarith

theorem exists_good_frozen_partition_score {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I]
    (cell : Ω → I) (good : I → Prop) [DecidablePred good]
    (a W : Ω → ℝ) (V : I → Ω → ℝ) {B τ ρ ε S : ℝ}
    (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (ha : ∀ x, |a x| ≤ 1) (hW : ∀ x, a x * W x ≤ B)
    (hbad : (𝔼 x, if good (cell x) then (0 : ℝ) else 1) ≤ ρ)
    (hclose : ∀ x, dist (W x) (V (cell x) x) ≤ ε)
    (hscore : S ≤ 𝔼 x, a x * W x) (hbudget : τ + ε + B * ρ < S) :
    ∃ i, good i ∧ τ < 𝔼 x ∈ partitionCell cell i, a x * V i x := by
  obtain ⟨i, hi, hs⟩ := exists_good_partition_score cell good (fun x => a x * W x)
    hB (add_nonneg hτ hε) hW hbad hscore hbudget
  have hne : (partitionCell cell i).Nonempty := by
    by_contra hn
    have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    rw [hz, Finset.expect_empty] at hs
    linarith
  have herr : (𝔼 x ∈ partitionCell cell i, a x * W x) ≤
      (𝔼 x ∈ partitionCell cell i, a x * V i x) + ε := by
    calc
      _ ≤ 𝔼 x ∈ partitionCell cell i, (a x * V i x + ε) := by
        apply Finset.expect_le_expect
        intro x hx
        apply unit_weight_score_error (ha x)
        simpa only [(mem_partitionCell _ _ _).mp hx] using hclose x
      _ = _ := by rw [Finset.expect_add_distrib, Finset.expect_const hne]
  exact ⟨i, hi, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PivotDeterminantBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerPivot_det_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) {H : ℝ} (hA : ∀ i j, |(A i j : ℝ)| ≤ H) :
    (A.det.natAbs : ℝ) ≤ (Fintype.card I).factorial * H ^ Fintype.card I := by
  have hd : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) A).symm
  have h := matrix_det_abs_le_uniform_bound (A.map (Int.castRingHom ℝ)) hA
  rw [hd] at h
  simpa only [Nat.cast_natAbs, Int.cast_abs] using h

theorem integerPivot_polynomial_period_bound {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) {C L : ℝ} (h : ℕ)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ C * L ^ h) :
    (A.det.natAbs : ℝ) ≤
      ((Fintype.card I).factorial * C ^ Fintype.card I) * L ^ (h * Fintype.card I) := by
  have hb := integerPivot_det_bound A hA
  simpa only [mul_pow, ← pow_mul, mul_assoc] using hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RectangularCellGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

theorem rectangularLatticeCell_disjoint {I : Type*}
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) :
    Pairwise (fun k l => Disjoint (rectangularLatticeCell a S k) (rectangularLatticeCell a S l)) := by
  intro k l hkl
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact hkl (((rectangularLatticeCell_iff a S hS x k).mp hx).symm.trans
    ((rectangularLatticeCell_iff a S hS x l).mp hy))

theorem rectangularLatticePoint_mem_cell {I : Type*}
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (k : I → ℤ) :
    rectangularLatticePoint a S k ∈ rectangularLatticeCell a S k := by
  intro i _
  change ((k i : ℝ) - a i) / S i ∈
    Set.Ico (((k i : ℝ) - a i) / S i) (((k i : ℝ) + 1 - a i) / S i)
  exact ⟨le_rfl, (div_lt_div_iff_of_pos_right (hS i)).mpr (by linarith)⟩

theorem rectangularLatticeCell_point_distance {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 0 < S i) (δ : ℝ) (hδ : 0 ≤ δ)
    (hmesh : ∀ i, 1 / S i ≤ δ) (k : I → ℤ) (x : I → ℝ)
    (hx : x ∈ rectangularLatticeCell a S k) :
    ‖x - rectangularLatticePoint a S k‖ ≤ δ := by
  have h := rectangularLatticeSample_error a S hS hδ hmesh x
  have hk := (rectangularLatticeCell_iff a S hS x k).mp hx
  rw [rectangularLatticeSample, hk, norm_sub_rev] at h
  exact h

theorem integerBoxCell_unit_bound {I : Type*} (L : ℕ) (hL : 0 < L) (k : I → ℤ)
    (hk : ∀ i, -(L : ℤ) ≤ k i ∧ k i < L) (x : I → ℝ)
    (hx : x ∈ rectangularLatticeCell (fun _ => 0) (fun _ => (L : ℝ)) k) :
    ∀ i, |x i| ≤ 1 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  intro i
  have hi := hx i (Set.mem_univ i)
  change ((k i : ℝ) - 0) / (L : ℝ) ≤ x i ∧
    x i < ((k i : ℝ) + 1 - 0) / (L : ℝ) at hi
  simp only [sub_zero] at hi
  have hlo : -(L : ℝ) ≤ (k i : ℝ) := by exact_mod_cast (hk i).1
  have hhi : (k i : ℝ) + 1 ≤ L := by exact_mod_cast (show k i + 1 ≤ (L : ℤ) by have := (hk i).2; omega)
  have h1 := (div_le_iff₀ hL').mp hi.1
  have h2 := (lt_div_iff₀ hL').mp hi.2
  apply abs_le.mpr
  constructor <;> nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineLowestLayer
noncomputable section
namespace OAI

section

namespace Erdos3

namespace TriangularSlots

variable {D : ℕ}

noncomputable def affineBlock (M : Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ i j, i ≤ j → M i j = 0) (P : Fin D → ℝ) : TriangularSlots D where
  center x := P + M.mulVec (x - P)
  lower i x y hxy := by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j < i
    · simp only [Pi.sub_apply, hxy j hji]
    · simp [hM i j (le_of_not_gt hji)]

theorem affineBlock_residual (M : Matrix (Fin D) (Fin D) ℝ)
    (hM : ∀ i j, i ≤ j → M i j = 0) (P : Fin D → ℝ) (b : Fin D → ℤ) :
    (affineBlock M hM P).residual b = (1 - M).mulVec ((fun i => (b i : ℝ)) - P) := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i
  simp only [residual, affineBlock, Pi.sub_apply, Pi.add_apply]
  ring

end TriangularSlots

def shiftedIntegerBlock {T : Type*} {D : ℕ} (I : T → Fin D → ℤ)
    (t₀ : T) (b₀ : Fin D → ℤ) (t : T) : Fin D → ℤ := b₀ + I t - I t₀

@[simp] theorem shiftedIntegerBlock_at_base {T : Type*} {D : ℕ}
    (I : T → Fin D → ℤ) (t₀ : T) (b₀ : Fin D → ℤ) :
    shiftedIntegerBlock I t₀ b₀ t₀ = b₀ := by simp [shiftedIntegerBlock]

theorem affine_residual_shift_identity {T : Type*} {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
    (P : T → Fin D → ℝ) (I : T → Fin D → ℤ) (t₀ t : T) (b₀ : Fin D → ℤ) :
    (TriangularSlots.affineBlock M hM (P t)).residual (shiftedIntegerBlock I t₀ b₀ t) -
      (TriangularSlots.affineBlock M hM (P t₀)).residual b₀ =
    -(1 - M).mulVec ((P t - fun i => (I t i : ℝ)) - (P t₀ - fun i => (I t₀ i : ℝ))) := by
  rw [TriangularSlots.affineBlock_residual, TriangularSlots.affineBlock_residual,
    ← Matrix.mulVec_sub, ← Matrix.mulVec_neg]
  congr 1
  ext i
  simp only [shiftedIntegerBlock, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Int.cast_sub, Int.cast_add]
  ring

theorem affine_residual_shift_dist {T : Type*} {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
    (P : T → Fin D → ℝ) (I : T → Fin D → ℤ) (t₀ t : T) (b₀ : Fin D → ℤ) :
    dist ((TriangularSlots.affineBlock M hM (P t)).residual (shiftedIntegerBlock I t₀ b₀ t))
      ((TriangularSlots.affineBlock M hM (P t₀)).residual b₀) =
    ‖(1 - M).mulVec ((P t - fun i => (I t i : ℝ)) - (P t₀ - fun i => (I t₀ i : ℝ)))‖ := by
  rw [dist_eq_norm, affine_residual_shift_identity, norm_neg]

theorem freeze_affine_lowest_layer {T : Type*} {D E : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ∀ i j, i ≤ j → M i j = 0)
    (P : T → Fin D → ℝ) (I : T → Fin D → ℤ)
    (B : T → (Fin D → ℝ) → TriangularSlots E) (Φ : PatchKernel (D + E))
    (t₀ : T) (b₀ : Fin D → ℤ) {ε : ℝ}
    (hbase : ∀ i, |(TriangularSlots.affineBlock M hM (P t₀)).residual b₀ i| ≤ 1 / 4)
    (hε : ε < 1 / 12)
    (hosc : ∀ t, ‖(1 - M).mulVec
      ((P t - fun i => (I t i : ℝ)) - (P t₀ - fun i => (I t₀ i : ℝ)))‖ ≤ ε) :
    ∀ t, dist (((TriangularSlots.affineBlock M hM (P t)).append (B t)).patchValue Φ)
      ((B t (fun i => (shiftedIntegerBlock I t₀ b₀ t i : ℝ))).patchValue
        (Φ.freeze ((TriangularSlots.affineBlock M hM (P t₀)).residual b₀))) ≤ Φ.lip * ε := by
  intro t
  apply TriangularSlots.patchValue_freeze_prefix _ _ Φ _ _ hbase hε
  rw [affine_residual_shift_dist]
  exact hosc t

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealBooleanInterpolation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def realBooleanInterpolant {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℝ) (s : Finset α) : MvPolynomial K ℝ := ∏ r ∈ s, q r

theorem realBooleanInterpolant_eval {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℝ) (s : Finset α) (vertices : Finset α → K → ℝ)
    (hq : ∀ r t, MvPolynomial.eval (vertices t) (q r) = if r ∈ t then 1 else 0)
    (t : Finset α) :
    MvPolynomial.eval (vertices t) (realBooleanInterpolant q s) =
      if s ⊆ t then 1 else 0 := by
  rw [realBooleanInterpolant, map_prod]
  by_cases hst : s ⊆ t
  · rw [ite_eq_left hst]
    exact Finset.prod_eq_one (fun r hr => by rw [hq, ite_eq_left (hst hr)])
  · rw [ite_eq_right hst]
    obtain ⟨r, hrs, hrt⟩ := Finset.not_subset.mp hst
    exact Finset.prod_eq_zero hrs (by rw [hq, ite_eq_right hrt])

theorem realBooleanInterpolant_jet {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℝ) (s : Finset α) (vertices : Finset α → K → ℝ)
    (hq : ∀ r t, MvPolynomial.eval (vertices t) (q r) = if r ∈ t then 1 else 0)
    (row : Finset α) :
    booleanCoefficient (fun t => MvPolynomial.eval (vertices t)
      (realBooleanInterpolant q s)) row = if row = s then 1 else 0 := by
  simp_rw [realBooleanInterpolant_eval q s vertices hq]
  exact booleanCoefficient_monomial s row

theorem realBooleanInterpolant_degree {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℝ) (s : Finset α)
    (hq : ∀ r ∈ s, (q r).totalDegree ≤ 1) :
    (realBooleanInterpolant q s).totalDegree ≤ s.card := by
  apply (MvPolynomial.totalDegree_finsetProd s q).trans
  simpa using Finset.sum_le_sum hq

theorem realBooleanInterpolant_mass {α K : Type*} [DecidableEq α]
    (q : α → MvPolynomial K ℝ) (s : Finset α) {H : ℝ} (hH : 1 ≤ H)
    (hq : ∀ r ∈ s, realPolynomialMass (q r) ≤ H) {h : ℕ} (hs : s.card ≤ h) :
    realPolynomialMass (realBooleanInterpolant q s) ≤ H ^ h := by
  apply (realPolynomialMass_prod_le s q).trans
  calc
    _ ≤ ∏ _r ∈ s, H := Finset.prod_le_prod₀ (fun r _ => realPolynomialMass_nonneg (q r)) hq
    _ = H ^ s.card := by simp
    _ ≤ H ^ h := pow_le_pow_right₀ hH hs

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProgressionCoordinateResampling
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G R : Type*} [DecidableEq R] {X : G → R → Type*}

def resampleGroupCoordinates (label : G → R) (c : ∀ g r, X g r)
    (t : ∀ g, X g (label g)) : ∀ g r, X g r :=
  fun g => Function.update (c g) (label g) (t g)

@[simp] theorem resampleGroupCoordinates_selected (label : G → R)
    (c : ∀ g r, X g r) (t : ∀ g, X g (label g)) (g : G) :
    resampleGroupCoordinates label c t g (label g) = t g := by
  simp only [resampleGroupCoordinates, Function.update_self]

def groupCoordinateResamplingEquiv (label : G → R) :
    ((∀ g r, X g r) × (∀ g, X g (label g))) ≃
      ((∀ g r, X g r) × (∀ g, X g (label g))) where
  toFun p := (resampleGroupCoordinates label p.1 p.2, fun g => p.1 g (label g))
  invFun p := (resampleGroupCoordinates label p.1 p.2, fun g => p.1 g (label g))
  left_inv p := by
    apply Prod.ext
    · funext g r
      by_cases hr : r = label g
      · subst r
        simp only [resampleGroupCoordinates, Function.update_self]
      · simp only [resampleGroupCoordinates, Function.update_of_ne hr]
    · funext g
      exact resampleGroupCoordinates_selected label p.1 p.2 g
  right_inv p := by
    apply Prod.ext
    · funext g r
      by_cases hr : r = label g
      · subst r
        simp only [resampleGroupCoordinates, Function.update_self]
      · simp only [resampleGroupCoordinates, Function.update_of_ne hr]
    · funext g
      exact resampleGroupCoordinates_selected label p.1 p.2 g

theorem expect_resampleGroupCoordinates [Fintype G] [DecidableEq G] [Fintype R]
    [∀ g r, Fintype (X g r)] [∀ g r, Nonempty (X g r)]
    (label : G → R) (F : (∀ g r, X g r) → ℂ) :
    (𝔼 c : ∀ g r, X g r, 𝔼 t : ∀ g, X g (label g),
      F (resampleGroupCoordinates label c t)) = 𝔼 c : ∀ g r, X g r, F c := by
  have he := Fintype.expect_equiv (groupCoordinateResamplingEquiv (X := X) label)
    (fun p => F (resampleGroupCoordinates label p.1 p.2)) (fun p => F p.1)
    (fun _ => rfl)
  simpa only [← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const] using he

theorem exists_frozen_group_bias [Fintype G] [DecidableEq G] [Fintype R]
    [∀ g r, Fintype (X g r)] [∀ g r, Nonempty (X g r)]
    (label : G → R) (F : (∀ g r, X g r) → ℂ) {ζ : ℝ}
    (hζ : ζ ≤ ‖𝔼 c : ∀ g r, X g r, F c‖) :
    ∃ c : ∀ g r, X g r,
      ζ ≤ ‖𝔼 t : ∀ g, X g (label g), F (resampleGroupCoordinates label c t)‖ := by
  rw [← expect_resampleGroupCoordinates label F] at hζ
  have h := hζ.trans (RCLike.norm_expect_le (K := ℂ))
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty h
  exact ⟨c, hc⟩

end Erdos3

end

section

namespace Erdos3

theorem intervalCoordinates_resample {G R : Type*} [DecidableEq R]
    (N : G → R → ℕ) (u : G → R → ℝ) (label : G → R)
    (c : ∀ g r, Fin (N g r)) (t : ∀ g, Fin (N g (label g))) :
    resampleGroupCoordinates label (fun g r => u g r+((c g r).val : ℝ))
      (fun g => u g (label g)+((t g).val : ℝ)) =
        (fun g r => u g r+((resampleGroupCoordinates label c t g r).val : ℝ)) := by
  funext g r
  by_cases hr : r = label g
  · subst r
    simp [resampleGroupCoordinates]
  · simp [resampleGroupCoordinates, hr]

end Erdos3

end

section

namespace Erdos3

theorem progressionCoordinates_resample {G R : Type*} [DecidableEq R]
    (N : G → R → ℕ) (u v : G → R → ℝ) (label : G → R)
    (c : ∀ g r, Fin (N g r)) (t : ∀ g, Fin (N g (label g))) :
    resampleGroupCoordinates label (fun g r => u g r+v g r*((c g r).val : ℝ))
      (fun g => u g (label g)+v g (label g)*((t g).val : ℝ)) =
        (fun g r => u g r+v g r*((resampleGroupCoordinates label c t g r).val : ℝ)) := by
  funext g r
  by_cases hr : r = label g
  · subst r
    simp [resampleGroupCoordinates]
  · simp [resampleGroupCoordinates, hr]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ComplexPartitionMixture
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem sum_partitionCell_complex {X K : Type*} [Fintype X] [Fintype K]
    (cell : X → K) (f : X → ℂ) :
    (∑ k, ∑ x ∈ partitionCell cell k, f x) = ∑ x, f x := by
  classical
  simp only [partitionCell, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem complex_expect_partition_mixture {X K : Type*} [Fintype X] [Fintype K]
    (cell : X → K) (f : X → ℂ) :
    (𝔼 x, f x) = ∑ k, ((partitionCell cell k).card : ℂ) / Fintype.card X *
      (𝔼 x ∈ partitionCell cell k, f x) := by
  classical
  have hcell (k : K) : ((partitionCell cell k).card : ℂ) / Fintype.card X *
      (𝔼 x ∈ partitionCell cell k, f x) =
      (∑ x ∈ partitionCell cell k, f x) / Fintype.card X := by
    rw [Finset.expect_eq_sum_div_card]
    by_cases hc : (partitionCell cell k).card = 0
    · have hempty := Finset.card_eq_zero.mp hc
      simp only [hempty, Finset.card_empty, Nat.cast_zero, Finset.sum_empty, zero_div, mul_zero]
    · have hc' : ((partitionCell cell k).card : ℂ) ≠ 0 := by exact_mod_cast hc
      calc
        _ = (((partitionCell cell k).card : ℂ) / (partitionCell cell k).card) *
            ((∑ x ∈ partitionCell cell k, f x) / Fintype.card X) := by ring
        _ = _ := by rw [div_self hc', one_mul]
  simp_rw [hcell]
  rw [← Finset.sum_div, sum_partitionCell_complex, Fintype.expect_eq_sum_div_card]

theorem complex_expect_partition_count_weights {X K : Type*} [Fintype X] [Fintype K]
    (cell : X → K) (f : X → ℂ) :
    (𝔼 x, f x) = ∑ k,
      (((partitionCell cell k).card : ℝ) / (∑ j, ((partitionCell cell j).card : ℝ)) : ℂ) *
      (𝔼 x ∈ partitionCell cell k, f x) := by
  rw [card_partitionCell_sum]
  simpa only [Complex.ofReal_div, Complex.ofReal_natCast] using complex_expect_partition_mixture cell f

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PivotCoordinateChange
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ENNReal

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def pivotCoordinateChange (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) :
    ((J → ℝ) × (I → ℝ)) ≃ₜ ((J → ℝ) × (I → ℝ)) where
  toFun p := (p.1, A p.2 + B p.1)
  invFun p := (p.1, A.symm (p.2 - B p.1))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem pivotCoordinateChange_inverse_map (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) :
    Measure.map (pivotCoordinateChange A B).symm volume =
      ENNReal.ofReal ((inverseJacobian A)⁻¹) • volume := by
  have hs (y : J → ℝ) :
      Measure.map (fun x => A.symm (x - B y)) volume =
        ENNReal.ofReal ((inverseJacobian A)⁻¹) • volume := by
    have ht : Measure.map (fun x : I → ℝ => x - B y) volume = volume := by
      simpa only [sub_eq_add_neg] using (measurePreserving_add_right volume (-B y)).map_eq
    rw [show (fun x => A.symm (x - B y)) = A.symm ∘ (fun x => x - B y) from rfl,
      ← Measure.map_map A.symm.continuous.measurable (by fun_prop), ht]
    exact inverse_map_volume A
  have hp := (MeasurePreserving.id (volume : Measure (J → ℝ))).skew_product
    (g := fun y x => A.symm (x - B y)) (by fun_prop) (Filter.Eventually.of_forall hs)
  change Measure.map (fun p : (J → ℝ) × (I → ℝ) => (p.1, A.symm (p.2 - B p.1)))
    (volume.prod volume) = _
  simpa only [id_eq, Measure.prod_smul_right, Measure.volume_eq_prod] using hp.map_eq

theorem integral_comp_inverse_pivot (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f : (J → ℝ) × (I → ℝ) → ℝ) :
    (∫ p, f ((pivotCoordinateChange A B).symm p)) =
      (inverseJacobian A)⁻¹ * ∫ p, f p := by
  have h := (pivotCoordinateChange A B).symm.measurableEmbedding.integral_map
    (μ := volume) f
  rw [pivotCoordinateChange_inverse_map, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (inverseJacobian_pos A).le)] at h
  exact h.symm

noncomputable def pivotDensityPullback (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f : (J → ℝ) × (I → ℝ) → ℝ)
    (p : (J → ℝ) × (I → ℝ)) : ℝ :=
  inverseJacobian A * f ((pivotCoordinateChange A B).symm p)

theorem pivotDensityPullback_measurable (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    (hf : Measurable f) : Measurable (pivotDensityPullback A B f) :=
  measurable_const.mul (hf.comp (pivotCoordinateChange A B).symm.continuous.measurable)

theorem pivotDensityPullback_integrable (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ}
    (hf : Integrable f) : Integrable (pivotDensityPullback A B f) := by
  have hm : Integrable f (Measure.map (pivotCoordinateChange A B).symm volume) := by
    rw [pivotCoordinateChange_inverse_map]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact ((pivotCoordinateChange A B).symm.measurableEmbedding.integrable_map_iff.mp hm).const_mul _

theorem pivotDensityPullback_integral (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f : (J → ℝ) × (I → ℝ) → ℝ) :
    (∫ p, pivotDensityPullback A B f p) = ∫ p, f p := by
  unfold pivotDensityPullback
  rw [integral_const_mul, integral_comp_inverse_pivot, ← mul_assoc,
    mul_inv_cancel₀ (inverseJacobian_pos A).ne', one_mul]

theorem pivotDensityPullback_test_integral (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (B : (J → ℝ) →L[ℝ] (I → ℝ)) (f φ : (J → ℝ) × (I → ℝ) → ℝ) :
    (∫ p, pivotDensityPullback A B f p * φ p) =
      ∫ p, f p * φ ((pivotCoordinateChange A B) p) := by
  have heq (p : (J → ℝ) × (I → ℝ)) :
      pivotDensityPullback A B f p * φ p =
        pivotDensityPullback A B (fun q => f q * φ (pivotCoordinateChange A B q)) p := by
    simp only [pivotDensityPullback, Homeomorph.apply_symm_apply, mul_assoc]
  simp_rw [heq]
  exact pivotDensityPullback_integral A B _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PivotNormalizedMatrix
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def normalizedIntegerPivot (A : Matrix I I ℤ) (S P : I → ℝ) : Matrix I I ℝ :=
  Matrix.diagonal (fun i => (P i)⁻¹) * A.map (Int.castRingHom ℝ) * Matrix.diagonal S

theorem normalizedIntegerPivot_entry (A : Matrix I I ℤ) (S P : I → ℝ) (i j : I) :
    normalizedIntegerPivot A S P i j = (A i j : ℝ) * S j / P i := by
  simp only [normalizedIntegerPivot, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.map_apply, Int.coe_castRingHom, div_eq_mul_inv]
  ring

theorem normalizedIntegerPivot_abs_det (A : Matrix I I ℤ) (S P : I → ℝ)
    (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) :
    |(normalizedIntegerPivot A S P).det| =
      (A.det.natAbs : ℝ) * (∏ i, S i) / (∏ i, P i) := by
  have hprodS : 0 < ∏ i, S i := Finset.prod_pos fun i _ => hS i
  have hprodP : 0 < ∏ i, P i := Finset.prod_pos fun i _ => hP i
  have hd : (A.map (Int.castRingHom ℝ)).det = (A.det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) A).symm
  simp only [normalizedIntegerPivot, Matrix.det_mul, Matrix.det_diagonal,
    hd, Finset.prod_inv_distrib, abs_mul, abs_inv, abs_of_pos hprodS, abs_of_pos hprodP,
    Nat.cast_natAbs, Int.cast_abs, div_eq_mul_inv]
  ring

theorem normalizedIntegerPivot_det_ne_zero (A : Matrix I I ℤ) (hA : A.det ≠ 0)
    (S P : I → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i) :
    (normalizedIntegerPivot A S P).det ≠ 0 := by
  apply abs_pos.mp
  rw [normalizedIntegerPivot_abs_det A S P hS hP]
  have hq : (0 : ℝ) < A.det.natAbs := by exact_mod_cast Int.natAbs_pos.mpr hA
  exact div_pos (mul_pos hq (Finset.prod_pos fun i _ => hS i))
    (Finset.prod_pos fun i _ => hP i)

theorem pivotGrid_normalization_factor {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    (S P : I → ℝ) (hS : ∀ i, 0 < S i) (hP : ∀ i, 0 < P i)
    {m : ℤ} (hm : m ≠ 0) (hdiv : A.det ∣ m) :
    ((∏ i, P i) / (∏ i, S i)) *
        (Nat.card (integerLatticeResidue (pivotFreeLattice A B) m) : ℝ) /
        (m.natAbs : ℝ) ^ Fintype.card J =
      ((pivotFullImage A B).toAddSubgroup.index : ℝ) / |(normalizedIntegerPivot A S P).det| := by
  have hprodS : (∏ i, S i) ≠ 0 := (Finset.prod_pos fun i _ => hS i).ne'
  have hprodP : (∏ i, P i) ≠ 0 := (Finset.prod_pos fun i _ => hP i).ne'
  have hq : (A.det.natAbs : ℝ) ≠ 0 := by exact_mod_cast Int.natAbs_ne_zero.mpr hA
  have hm' : (m.natAbs : ℝ) ^ Fintype.card J ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast Int.natAbs_ne_zero.mpr hm)
  have hc : (Nat.card (integerLatticeResidue (pivotFreeLattice A B) m) : ℝ) * A.det.natAbs =
      (m.natAbs : ℝ) ^ Fintype.card J * (pivotFullImage A B).toAddSubgroup.index := by
    exact_mod_cast pivotFiberGrid_card_mul A hA B hm hdiv
  rw [normalizedIntegerPivot_abs_det A S P hS hP]
  field_simp
  nlinarith [hc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.WeightedSubstitutionSupport
noncomputable section
namespace OAI

section

namespace Erdos3

theorem aeval_monomial_weightedSupport {σ τ R : Type*} [CommRing R]
    (f : σ → MvPolynomial τ R) (w : σ → ℕ) (v : τ → ℕ)
    (hf : ∀ i, f i ∈ weightedSupportLE v (w i)) (α : σ →₀ ℕ)
    {β : τ →₀ ℕ}
    (hβ : β ∈ (MvPolynomial.aeval (R := R) f (MvPolynomial.monomial α 1)).support) :
    Finsupp.weight v β ≤ Finsupp.weight w α :=
  weightedSupportLE_aeval_monomial w v f hf α 1 hβ

end Erdos3

end

end OAI
end

