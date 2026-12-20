import Conjectures.Erdos.ProgressionsPort.G0048
import Conjectures.Erdos.ProgressionsPort.G0049

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Probability.TranslatedWeightedCubeLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem normalizedScalarCubeSourceOfWeight_mean (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) (B T : ℝ≥0) (hB : 0 < B)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
    (hZ : 1 / 2 ≤ (scalarCubeResidueWeights I L M hL m res hm hmM hsize).mean
      (fun z => w (fun i => (z i : ℝ) / L))) (f : IntegerScalarCubeBox I L → ℝ) :
    let p := scalarCubeResidueWeights I L M hL m res hm hmM hsize
    (normalizedScalarCubeSourceOfWeight I L M hL m res hm hmM hsize w B T hB hw hLip hZ).source.mean f =
      p.mean (fun z => w (fun i => (z i : ℝ) / L) * f z) /
        p.mean (fun z => w (fun i => (z i : ℝ) / L)) := by
  let p := scalarCubeResidueWeights I L M hL m res hm hmM hsize
  change (∑ z, (p.weight z * (w (fun i => (z i : ℝ) / L) /
    p.mean (fun z => w (fun i => (z i : ℝ) / L)))) * f z) = _
  simp only [FiniteProbabilityWeights.mean, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem normalizedScalarCubeSourceOfWeight_primitive (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) (B T : ℝ≥0) (hB : 0 < B)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
    (hZ : 1 / 2 ≤ (scalarCubeResidueWeights I L M hL m res hm hmM hsize).mean
      (fun z => w (fun i => (z i : ℝ) / L))) (A : ℝ≥0) :
    ScalarCubePrimitiveBudget
      (normalizedScalarCubeSourceOfWeight I L M hL m res hm hmM hsize w B T hB hw hLip hZ) A
      (scalarCubePrimitiveEnvelope I A (2 * B) (2 * T) M) :=
  scalarCubePrimitiveBudget_of_raw_bounds _ A (2 * B) (2 * T) M le_rfl le_rfl le_rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem shiftScalarCube_neg_shift {I : Type*} (c : ℤ) (x : Option I → ℤ) :
    shiftScalarCube (-c) (shiftScalarCube c x) = x := by
  funext i
  cases i <;> simp [shiftScalarCube]

noncomputable def translatedCubeWeight {I : Type*} (L : ℕ) (c : ℤ) (w : (Option I → ℝ) → ℝ)
    (y : Option I → ℤ) : ℝ := w (fun i => (shiftScalarCube (-c) y i : ℝ) / L)

theorem scalarCubeResidueWeights_translated_mean (q L M : ℕ) (c : ℤ) (hL : 0 < L)
    (m : Option (Fin q) → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card (Fin q) + 1) * M ≤ L)
    (f : (Option (Fin q) → ℤ) → ℝ) :
    (scalarCubeResidueWeights (Fin q) L M hL m (shiftScalarCubeResidues c m res) hm hmM hsize).mean
      (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
        𝔼 p : TranslatedResidueSupportedCube q L c m res, f (supportedCubeCoordinates p.val.val) := by
  exact (normalizedUniformCubeSource_mean (Fin q) L M hL m (shiftScalarCubeResidues c m res) hm hmM hsize _).symm.trans
    (normalizedUniformCubeSource_translated_mean q L M c hL m res hm hmM hsize f)

theorem normalizedWeightedCube_translated_mean (q L M : ℕ) (c : ℤ) (hL : 0 < L)
    (m : Option (Fin q) → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card (Fin q) + 1) * M ≤ L)
    (w : (Option (Fin q) → ℝ) → ℝ) (B T : ℝ≥0) (hB : 0 < B)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
    (hZ : 1 / 2 ≤ (scalarCubeResidueWeights (Fin q) L M hL m
      (shiftScalarCubeResidues c m res) hm hmM hsize).mean (fun z => w (fun i => (z i : ℝ) / L)))
    (f : (Option (Fin q) → ℤ) → ℝ) :
    (normalizedScalarCubeSourceOfWeight (Fin q) L M hL m (shiftScalarCubeResidues c m res) hm hmM hsize
      w B T hB hw hLip hZ).source.mean (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
        (𝔼 p : TranslatedResidueSupportedCube q L c m res,
          translatedCubeWeight L c w (supportedCubeCoordinates p.val.val) * f (supportedCubeCoordinates p.val.val)) /
        (𝔼 p : TranslatedResidueSupportedCube q L c m res,
          translatedCubeWeight L c w (supportedCubeCoordinates p.val.val)) := by
  apply (normalizedScalarCubeSourceOfWeight_mean (Fin q) L M hL m (shiftScalarCubeResidues c m res)
    hm hmM hsize w B T hB hw hLip hZ (fun x => f (shiftScalarCube c (fun i => (x i : ℤ))))).trans
  congr 1
  · have he := scalarCubeResidueWeights_translated_mean q L M c hL m res hm hmM hsize
      (fun y => translatedCubeWeight L c w y * f y)
    simpa only [translatedCubeWeight, shiftScalarCube_neg_shift] using he
  · have he := scalarCubeResidueWeights_translated_mean q L M c hL m res hm hmM hsize
      (translatedCubeWeight L c w)
    simpa only [translatedCubeWeight, shiftScalarCube_neg_shift] using he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedApproximationCaps
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem weightedModerateGridApproximation_norm_le_sum
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (rows : Finset (Finset I)) (offset : B → ℤ)
    (shift z : rows → ℤ) (F : Finset (rows → Fin M)) :
    ‖weightedModerateGridApproximation c s K M rows offset shift z F‖ ≤
      ((K : ℝ) / M) ^ rows.card *
        ∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖ := by
  unfold weightedModerateGridApproximation
  rw [norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ k ∈ F, ‖(∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k) *
        (rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z))‖ := norm_sum_le _ _
    _ = ∑ k ∈ F, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [norm_mul, norm_star, rectangularGridCharacter_norm, mul_one]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun _ _ _ => norm_nonneg _)

theorem weightedModerateGridApproximation_norm_le_cap
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (rows : Finset (Finset I)) (offset : B → ℤ)
    (shift z : rows → ℤ) (F : Finset (rows → Fin M)) {Q : ℝ}
    (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1)
    (hQ : (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖) ≤ Q) :
    ‖weightedModerateGridApproximation c s K M rows offset shift z F‖ ≤ Q := by
  have hQ0 : 0 ≤ Q := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hQ
  exact (weightedModerateGridApproximation_norm_le_sum c s K M rows offset shift z F).trans
    ((mul_le_mul_of_nonneg_left hQ (by positivity)).trans (mul_le_of_le_one_left hQ0 hscale))

theorem pmf_complex_average_norm_le {X : Type*} (p : PMF X) (f : X → ℂ) {Q : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ Q) : ‖∑' x, ((p x).toReal : ℂ) * f x‖ ≤ Q := by
  have hw : HasSum (fun x => (p x).toReal * Q) Q := by
    simpa only [one_mul] using (pmf_toReal_hasSum p).mul_right Q
  apply tsum_of_norm_bounded hw
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf x) ENNReal.toReal_nonneg

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerGridPlateauTransfer
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerSupportTorusFactor_margin (H : ℝ) :
    2 * H + 1 ≤ (integerSupportTorusFactor H : ℝ) := by
  have h := Nat.le_ceil H
  simp only [integerSupportTorusFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

theorem scaled_integer_support_close_buffered {J : Type*} (y z center : J → ℤ)
    {H : ℝ} {K : ℕ} (hK : 0 < K)
    (hy : ∀ j, |(y j : ℝ) - center j| ≤ H * K)
    (hz : ∀ j, |(z j : ℝ) - center j| ≤ (H + 1 / 4) * K) :
    ∀ j, |y j - z j| < (integerSupportTorusFactor H * K : ℕ) := by
  intro j
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hgap : (2 * H + 1 / 4) * K < (integerSupportTorusFactor H : ℝ) * K := by
    apply mul_lt_mul_of_pos_right _ hK'
    linarith [integerSupportTorusFactor_margin H]
  have ht : |(y j : ℝ) - z j| ≤ (2 * H + 1 / 4) * K := by
    calc
      _ = |((y j : ℝ) - center j) + (center j - z j)| := by congr 1; ring
      _ ≤ |(y j : ℝ) - center j| + |(center j : ℝ) - z j| := abs_add_le _ _
      _ ≤ H * K + (H + 1 / 4) * K :=
        add_le_add (hy j) (by simpa only [abs_sub_comm] using hz j)
      _ = _ := by ring
  have hlt := ht.trans_lt hgap
  exact_mod_cast hlt

theorem integerGridMass_eq_imageMass_on_buffered_support {X J : Type*}
    [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (center z : J → ℤ)
    {H : ℝ} {K : ℕ} (hK : 0 < K)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, |(Y x j : ℝ) - center j| ≤ H * K)
    (hz : ∀ j, |(z j : ℝ) - center j| ≤ (H + 1 / 4) * K) :
    integerGridMass p Y (integerSupportTorusFactor H * K) z = finiteImageMass p Y z := by
  apply integerGridMass_eq_imageMass
  intro x hx
  exact scaled_integer_support_close_buffered (Y x) z center hK (hY x hx) hz

end Erdos3

end

section

namespace Erdos3

open scoped Classical

theorem integerGridDensity_plateau_transfer {X J : Type*}
    [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (center z : J → ℤ)
    {H ε : ℝ} {K M : ℕ} (hH : 0 ≤ H) (hK : 0 < K)
    (hM : M = integerSupportTorusFactor H * K)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, |(Y x j : ℝ) - center j| ≤ H * K)
    (a : ℂ) (hε : 0 ≤ ε)
    (ha : ‖(integerGridDensity p Y K M z : ℂ) - a‖ ≤ ε) :
    ‖(((K : ℝ) ^ Fintype.card J * ((p.toPMF.map Y) z).toReal : ℝ) : ℂ) -
      (normalizedSupportPlateau H (fun j => ((z j : ℝ) - center j) / K) : ℂ) * a‖ ≤ ε := by
  let χ := normalizedSupportPlateau H (fun j => ((z j : ℝ) - center j) / K)
  let v : ℂ := ((K : ℝ) ^ Fintype.card J * ((p.toPMF.map Y) z).toReal : ℝ)
  have hχ := normalizedSupportPlateau_range H (fun j => ((z j : ℝ) - center j) / K)
  have hfix : (χ : ℂ) * v = v := by
    by_cases hz : ∀ j, |(z j : ℝ) - center j| ≤ H * K
    · have he : χ = 1 := normalizedSupportPlateau_grid_one hH hK center z hz
      simp only [he, Complex.ofReal_one, one_mul]
    · have he : finiteImageMass p Y z = 0 := by
        unfold finiteImageMass FiniteProbabilityWeights.mean
        apply Finset.sum_eq_zero
        intro x _
        by_cases hx : p.weight x = 0
        · simp only [hx, zero_mul]
        · have hn : Y x ≠ z := fun he => hz (he ▸ hY x hx)
          simp only [ite_eq_right hn, mul_zero]
      rw [finiteImageMass_eq_toPMF] at he
      simp only [v, he, mul_zero, Complex.ofReal_zero]
  change ‖v - (χ : ℂ) * a‖ ≤ ε
  by_cases hχ0 : χ = 0
  · have hv : v = 0 := by simpa only [hχ0, Complex.ofReal_zero, zero_mul] using hfix.symm
    simpa only [hv, hχ0, Complex.ofReal_zero, zero_mul, sub_self, norm_zero] using hε
  · have hz := normalizedSupportPlateau_grid_support hK center z hχ0
    have hd : integerGridDensity p Y K M z =
        (K : ℝ) ^ Fintype.card J * ((p.toPMF.map Y) z).toReal := by
      unfold integerGridDensity
      rw [hM, integerGridMass_eq_imageMass_on_buffered_support p Y center z hK hY hz,
        finiteImageMass_eq_toPMF]
    rw [hd] at ha
    calc
      _ = ‖(χ : ℂ) * (v - a)‖ := by rw [mul_sub, hfix]
      _ = χ * ‖v - a‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ.1]
      _ ≤ 1 * ε := mul_le_mul hχ.2 ha (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IntegralOrthogonalSection
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem ker_basis_inner_eq_orthogonal {I : Type*} [Fintype I]
    (W : Submodule ℝ E) (b : Basis I ℝ W) :
    LinearMap.ker (LinearMap.pi (fun i => innerₗ E (b i).val)) = Wᗮ := by
  have hspan : span ℝ (Set.range (fun i => (b i : E))) = W := by
    change span ℝ (Set.range (W.subtype ∘ b)) = W
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  ext x
  constructor
  · intro hx
    have hz : (LinearMap.pi (fun i => innerₗ E (b i).val)) x = 0 := hx
    have hW : W ≤ LinearMap.ker (innerₗ E x) := by
      rw [← hspan]
      apply span_le.mpr
      rintro _ ⟨i, rfl⟩
      change inner ℝ x (b i : E) = 0
      rw [real_inner_comm]
      exact congrFun hz i
    exact (W.mem_orthogonal' x).mpr (fun y hy => hW hy)
  · intro hx
    apply LinearMap.mem_ker.mpr
    ext i
    exact Submodule.inner_right_of_mem_orthogonal (b i).property hx

theorem latticeSection_orthogonal_full (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (hintegral : Λ ≤ euclideanDualLattice Λ)
    (W : Submodule ℝ E) [IsZLattice ℝ (latticeSection Λ W)] :
    IsZLattice ℝ (latticeSection Λ Wᗮ) := by
  let B := Free.chooseBasis ℤ (latticeSection Λ W)
  let b := B.ofZLatticeBasis ℝ (latticeSection Λ W)
  let π : E →ₗ[ℝ] (Free.ChooseBasisIndex ℤ (latticeSection Λ W) → ℝ) :=
    LinearMap.pi (fun i => innerₗ E (b i).val)
  have hπ : ∀ x ∈ Λ, π x ∈ realIntegerGrid := by
    intro x hx
    have h : ∀ i, ∃ n : ℤ, (n : ℝ) = π x i := by
      intro i
      have hi : (b i : E) ∈ Λ := by
        have hi₀ : (B i).val.val ∈ Λ := (B i).property
        simpa only [b, Basis.ofZLatticeBasis_apply] using hi₀
      obtain ⟨n, hn⟩ := (mem_euclideanDualLattice Λ (b i).val).mp (hintegral hi) x hx
      exact ⟨n, hn.symm⟩
    choose z hz using h
    exact ⟨z, funext hz⟩
  have hk : LinearMap.ker π = Wᗮ := ker_basis_inner_eq_orthogonal W b
  have hfull := latticeKernel_full Λ π hπ
  have hsection : IsZLattice ℝ (latticeSection Λ (LinearMap.ker π)) := hfull
  exact (congrArg (fun V : Submodule ℝ E => IsZLattice ℝ (latticeSection Λ V)) hk).mp hsection

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.SiteFourierHaarMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finiteTensorExpansion {D : Type*} [Fintype D] [DecidableEq D]
    {A Z : D → Type*} [∀ d, Fintype (A d)] (c : ∀ d, A d → ℂ)
    (ψ : ∀ d, A d → Z d → ℂ) (z : ∀ d, Z d) :
    (∏ d, ∑ a, c d a * ψ d a (z d)) =
      ∑ a : ∀ d, A d, (∏ d, c d (a d)) * (∏ d, ψ d (a d) (z d)) := by
  simp only [← Finset.prod_mul_distrib]
  exact Fintype.prod_sum (fun d a => c d a * ψ d a (z d))

theorem finiteTensorCoefficientMass {D : Type*} [Fintype D] [DecidableEq D]
    {A : D → Type*} [∀ d, Fintype (A d)] (c : ∀ d, A d → ℂ) :
    (∑ a : ∀ d, A d, ‖∏ d, c d (a d)‖) = ∏ d, ∑ a, ‖c d a‖ := by
  simp only [norm_prod]
  exact (Fintype.prod_sum (fun d a => ‖c d a‖)).symm

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

noncomputable def coefficientTorusFourierSum {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (x : CoefficientTorus (K := K) U) : ℂ := ∑ a, c a * coefficientTorusCharacter U (frequency a) x

theorem coefficientTorusFourierSum_integrable {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ] :
    Integrable (coefficientTorusFourierSum U frequency c) μ := by
  apply integrable_finsetSum
  intro a _
  exact (coefficientTorusCharacter_integrable U (frequency a) μ).const_mul (c a)

theorem coefficientTorusFourierSum_integral {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    (∫ x, coefficientTorusFourierSum U frequency c x ∂μ) =
      ∑ a, if affineCoefficientModeTrivial U (frequency a) then c a else 0 := by
  change (∫ x, ∑ a, c a * coefficientTorusCharacter U (frequency a) x ∂μ) = _
  rw [integral_finsetSum _ (fun a _ => (coefficientTorusCharacter_integrable U (frequency a) μ).const_mul (c a))]
  simp only [integral_const_mul, coefficientTorusCharacter_integral]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

def dilateCoefficientFrequency {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (q : ℕ) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) : ∀ j, (K →₀ ℕ) → J j → ℤ :=
  fun j d a => (q : ℤ) * frequency j d a

theorem coefficientArrayFunctional_dilate {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (q : ℕ) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    coefficientArrayFunctional U (dilateCoefficientFrequency q frequency) =
      (q : ℝ) • coefficientArrayFunctional U frequency := by
  apply LinearMap.ext
  intro x
  change (∑ s : CoefficientSlot K m, ∑ a,
    (dilateCoefficientFrequency q frequency s.1 s.2.val a : ℝ) * (x s).val a) =
      (q : ℝ) * (∑ s : CoefficientSlot K m, ∑ a, (frequency s.1 s.2.val a : ℝ) * (x s).val a)
  simp only [dilateCoefficientFrequency, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, mul_assoc]

theorem affineCoefficientModeTrivial_dilate_iff {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (q : ℕ) (hq : 0 < q) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    affineCoefficientModeTrivial U (dilateCoefficientFrequency q frequency) ↔
      affineCoefficientModeTrivial U frequency := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [← coefficientArrayFunctional_eq_zero_iff_trivial U (dilateCoefficientFrequency q frequency),
    ← coefficientArrayFunctional_eq_zero_iff_trivial U frequency, coefficientArrayFunctional_dilate]
  simp only [smul_eq_zero, hq0, false_or]

theorem coefficientTorusCharacter_cover {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (q : ℕ) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) (x : CoefficientTorus (K := K) U) :
    coefficientTorusCharacter U frequency (quotientIntegerCover (coefficientIntegerLattice U) q x) =
      coefficientTorusCharacter U (dilateCoefficientFrequency q frequency) x := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rw [quotientIntegerCover_mk, coefficientTorusCharacter_mk, coefficientTorusCharacter_mk,
    coefficientArrayFunctional_dilate]
  simp only [map_smul, LinearMap.smul_apply]

theorem dilateCoefficientFrequency_bound {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (q : ℕ) (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) {C : ℝ}
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C) :
    ∀ j d, d.degree ≤ j.val + 1 → ∀ a,
      |(dilateCoefficientFrequency q frequency j d a : ℝ)| ≤ (q : ℝ) * C := by
  intro j d hd a
  simp only [dilateCoefficientFrequency, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ q from Nat.cast_nonneg q)]
  exact mul_le_mul_of_nonneg_left (hbound j d hd a) (Nat.cast_nonneg q)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem coefficientTorusCharacter_norm (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (x : CoefficientTorus (K := K) U) : ‖coefficientTorusCharacter U frequency x‖ = 1 :=
  quotientLinearCharacter_norm _ _ _ _

theorem coefficientTorusFourierSum_norm_le
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (x : CoefficientTorus (K := K) U) :
    ‖coefficientTorusFourierSum U frequency c x‖ ≤ ∑ a, ‖c a‖ := by
  unfold coefficientTorusFourierSum
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  simp only [norm_mul, coefficientTorusCharacter_norm, mul_one, le_refl]

theorem coefficientDensity_cap_of_fourier
    (D : CoefficientTorus (K := K) U → ℝ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    {ε M : ℝ} (hc : (∑ a, ‖c a‖) ≤ M)
    (herr : ∀ x, ‖(D x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ ε)
    (x : CoefficientTorus (K := K) U) : D x ≤ ε + M := by
  have hnorm := norm_le_norm_sub_add (D x : ℂ) (coefficientTorusFourierSum U frequency c x)
  have hsum := (coefficientTorusFourierSum_norm_le U frequency c x).trans hc
  have hreal : D x ≤ ‖(D x : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using le_abs_self (D x)
  linarith [herr x]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {K Y : Type*} [Fintype K] [Fintype Y] {m : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (law : FiniteProbabilityWeights Y)
variable {F : Y → Type*} [∀ y, Fintype (F y)]
variable (frequency : ∀ y, F y → ∀ j, (K →₀ ℕ) → J j → ℤ)
variable (coeff : ∀ y, F y → ℂ)

theorem coefficientTorusFourierSum_mixture (z : CoefficientTorus (K := K) U) :
    coefficientTorusFourierSum U (fun a : Σ y, F y => frequency a.1 a.2)
      (fun a : Σ y, F y => (law.weight a.1 : ℂ) * coeff a.1 a.2) z =
      law.complexMean (fun y => coefficientTorusFourierSum U (frequency y) (coeff y) z) := by
  simp only [coefficientTorusFourierSum, Fintype.sum_sigma,
    FiniteProbabilityWeights.complexMean, Finset.mul_sum, mul_assoc]

omit [Fintype K] [∀ j, Fintype (J j)] in
theorem coefficientFourierMixture_mass_le {C : ℝ}
    (hcoeff : ∀ y, (∑ a, ‖coeff y a‖) ≤ C) :
    (∑ a : Σ y, F y, ‖(law.weight a.1 : ℂ) * coeff a.1 a.2‖) ≤ C := by
  simp only [Fintype.sum_sigma, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (law.nonneg _), ← Finset.mul_sum]
  exact (law.mean_mono hcoeff).trans_eq (law.mean_const C)

theorem coefficientFourierMixture_uniform_error
    (g : Y → CoefficientTorus (K := K) U → ℝ) {δ : ℝ}
    (happrox : ∀ y z, ‖(g y z : ℂ) - coefficientTorusFourierSum U (frequency y) (coeff y) z‖ ≤ δ)
    (z : CoefficientTorus (K := K) U) :
    ‖(law.mean (fun y => g y z) : ℂ) -
      coefficientTorusFourierSum U (fun a : Σ y, F y => frequency a.1 a.2)
        (fun a : Σ y, F y => (law.weight a.1 : ℂ) * coeff a.1 a.2) z‖ ≤ δ := by
  rw [coefficientTorusFourierSum_mixture, ← law.complexMean_ofReal]
  exact (law.norm_complexMean_sub_le _ _ (fun _ => δ) (fun y _ => happrox y z)).trans_eq
    (law.mean_const δ)

theorem exists_coefficientFourierMixture
    (g : Y → CoefficientTorus (K := K) U → ℝ) {C L δ : ℝ}
    (h : ∀ y, ∃ (F : Type) (inst : Fintype F), let _ := inst
      ∃ (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : F → ℂ),
        (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) ∧
        (∑ a, ‖coeff a‖) ≤ C ∧
        ∀ z, ‖(g y z : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ) :
    ∃ (F : Type) (inst : Fintype F), let _ := inst
      ∃ (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (coeff : F → ℂ),
        (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) ∧
        (∑ a, ‖coeff a‖) ≤ C ∧
        ∀ z, ‖(law.mean (fun y => g y z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ := by
  choose F inst frequency coeff hfreq hcoeff happ using h
  let _ := inst
  let e := (Fintype.equivFin (Σ y, F y)).symm
  let mixfreq := fun a : Σ y, F y => frequency a.1 a.2
  let mixcoeff := fun a : Σ y, F y => (law.weight a.1 : ℂ) * coeff a.1 a.2
  refine ⟨Fin (Fintype.card (Σ y, F y)), inferInstance, mixfreq ∘ e, mixcoeff ∘ e, ?_, ?_, ?_⟩
  · intro a j k hk t
    exact hfreq (e a).1 (e a).2 j k hk t
  · calc
      _ = ∑ a : Σ y, F y, ‖mixcoeff a‖ := e.sum_comp (fun a => ‖mixcoeff a‖)
      _ ≤ C := coefficientFourierMixture_mass_le law coeff hcoeff
  · intro z
    have heq : coefficientTorusFourierSum U (mixfreq ∘ e) (mixcoeff ∘ e) z =
        coefficientTorusFourierSum U mixfreq mixcoeff z :=
      e.sum_comp (fun a => mixcoeff a * coefficientTorusCharacter U (mixfreq a) z)
    rw [heq]
    exact coefficientFourierMixture_uniform_error U law frequency coeff g happ z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def coefficientSlotFrequency {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (frequency : ∀ s : CoefficientSlot K m, J s.1 → ℤ) :
    ∀ j, (K →₀ ℕ) → J j → ℤ := fun j d a =>
  if h : d.degree ≤ j.val + 1 then frequency ⟨j, ⟨d, h⟩⟩ a else 0

theorem coefficientSlotFrequency_apply {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (frequency : ∀ s : CoefficientSlot K m, J s.1 → ℤ)
    (s : CoefficientSlot K m) (a : J s.1) :
    coefficientSlotFrequency frequency s.1 s.2.val a = frequency s a := by
  simp only [coefficientSlotFrequency, dite_eq_left s.2.property]

theorem coefficientSlotFrequency_bound {K : Type*} {m : ℕ} {J : Fin m → Type*}
    (frequency : ∀ s : CoefficientSlot K m, J s.1 → ℤ) {C : ℝ}
    (hfrequency : ∀ s a, |(frequency s a : ℝ)| ≤ C) :
    ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(coefficientSlotFrequency frequency j d a : ℝ)| ≤ C := by
  intro j d hd a
  simpa only [coefficientSlotFrequency, dite_eq_left hd] using hfrequency ⟨j, ⟨d, hd⟩⟩ a

theorem coefficientTorusCharacter_slot_product {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : ∀ s : CoefficientSlot K m, J s.1 → ℤ) (x : CoefficientTorus (K := K) U) :
    coefficientTorusCharacter U (coefficientSlotFrequency frequency) x =
      ∏ s : CoefficientSlot K m, subspaceArrayCharacter (U s.1) (fun _ a => frequency s a)
        (coefficientCoordinateTorus U x s) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rw [coefficientTorusCharacter_mk]
  change CircleFourier.character ((∑ s : CoefficientSlot K m, ∑ a,
    (coefficientSlotFrequency frequency s.1 s.2.val a : ℝ) * (y s).val a : ℝ) :
      CircleFourier.Circle) = _
  simp only [coefficientSlotFrequency_apply]
  rw [character_real_sum]
  apply Finset.prod_congr rfl
  intro s _
  rw [coefficientCoordinateTorus_mk]
  change _ = CircleFourier.character
    ((∑ _u : Unit, ∑ a, (frequency s a : ℝ) * (y s).val a : ℝ) : CircleFourier.Circle)
  simp only [Fintype.sum_unique]

theorem coefficientTensorFourier_eq {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    {F : CoefficientSlot K m → Type*} [∀ s, Fintype (F s)]
    (frequency : ∀ s : CoefficientSlot K m, F s → J s.1 → ℤ) (c : ∀ s, F s → ℂ)
    (x : CoefficientTorus (K := K) U) :
    (∏ s : CoefficientSlot K m, ∑ a, c s a *
      subspaceArrayCharacter (U s.1) (fun _ t => frequency s a t) (coefficientCoordinateTorus U x s)) =
    coefficientTorusFourierSum U (fun a : ∀ s, F s => coefficientSlotFrequency (fun s => frequency s (a s)))
      (fun a => ∏ s, c s (a s)) x := by
  rw [finiteTensorExpansion c (fun s a y => subspaceArrayCharacter (U s.1) (fun _ t => frequency s a t) y)]
  simp only [coefficientTorusFourierSum, coefficientTorusCharacter_slot_product]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical Matrix

def sitePullbackFrequency {K S : Type*} [Fintype S] {m : ℕ} {J : Fin m → Type*}
    (site : S → K → ℤ) (b : ∀ j, Matrix S (J j) ℤ) :
    ∀ j, (K →₀ ℕ) → J j → ℤ :=
  fun j d a => ∑ s, d.prod (fun k n => site s k ^ n) * b j s a

theorem sitePullbackFrequency_matrix {K S : Type*} [Fintype S] {m : ℕ}
    {J : Fin m → Type*} (site : S → K → ℤ) (b : ∀ j, Matrix S (J j) ℤ) (j : Fin m) :
    (fun (d : BoundedCoefficientExponent K (j.val + 1)) a => (sitePullbackFrequency site b j d.val a : ℝ)) =
      (Matrix.of (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)))ᵀ *
        Matrix.of (fun s a => (b j s a : ℝ)) := by
  funext d a
  simp only [sitePullbackFrequency, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, boundedSiteMatrix, Int.cast_sum, Int.cast_mul]

theorem coefficientArrayFunctional_sitePullback {K S : Type*} [Fintype K] [Fintype S]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ)
    (b : ∀ j, Matrix S (J j) ℤ) (x : CoefficientArray (K := K) U) :
    coefficientArrayFunctional U (sitePullbackFrequency site b) x =
      ∑ j, subspaceArrayFunctional (U j) (fun s a => (b j s a : ℝ))
        (matrixModuleAction (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ))
          (coefficientLayerArray U j x)) := by
  change (∑ s : CoefficientSlot K m, ∑ a, (sitePullbackFrequency site b s.1 s.2.val a : ℝ) *
    (x s).val a) = _
  rw [show (∑ s : CoefficientSlot K m, ∑ a, (sitePullbackFrequency site b s.1 s.2.val a : ℝ) *
    (x s).val a) = ∑ j, ∑ d : BoundedCoefficientExponent K (j.val + 1), ∑ a,
      (sitePullbackFrequency site b j d.val a : ℝ) * (x ⟨j, d⟩).val a from Fintype.sum_sigma _]
  apply Finset.sum_congr rfl
  intro j _
  change subspaceArrayFunctional (U j) (fun d a => (sitePullbackFrequency site b j d.val a : ℝ))
    (coefficientLayerArray U j x) = _
  exact (congrArg (fun f => subspaceArrayFunctional (U j) f (coefficientLayerArray U j x))
    (sitePullbackFrequency_matrix site b j)).trans
      (subspaceArrayFunctional_matrix (U j)
        (Matrix.of (fun s d => (boundedSiteMatrix (j.val + 1) site s d : ℝ)))
        (Matrix.of (fun s a => (b j s a : ℝ))) (coefficientLayerArray U j x)).symm

theorem coefficientTorusCharacter_sitePullback {K S : Type*} [Fintype K] [Fintype S]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ)
    (b : ∀ j, Matrix S (J j) ℤ) (x : CoefficientTorus (K := K) U) :
    coefficientTorusCharacter U (sitePullbackFrequency site b) x =
      ∏ j, subspaceArrayCharacter (U j) (b j) (coefficientSiteTorusMap U site x j) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rw [coefficientTorusCharacter_mk, coefficientArrayFunctional_sitePullback, character_real_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [coefficientSiteTorusMap_mk, subspaceArrayCharacter_mk]

noncomputable def siteTorusFourierSum {S F : Type*} [Fintype S] [Fintype F]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (b : F → ∀ j, Matrix S (J j) ℤ) (c : F → ℂ)
    (x : SiteTorus S U) : ℂ := ∑ a, c a * ∏ j, subspaceArrayCharacter (U j) (b a j) (x j)

theorem siteTorusFourierSum_pullback {K S F : Type*} [Fintype K] [Fintype S] [Fintype F]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ)
    (b : F → ∀ j, Matrix S (J j) ℤ) (c : F → ℂ) (x : CoefficientTorus (K := K) U) :
    siteTorusFourierSum U b c (coefficientSiteTorusMap U site x) =
      coefficientTorusFourierSum U (fun a => sitePullbackFrequency site (b a)) c x := by
  simp only [siteTorusFourierSum, coefficientTorusFourierSum, coefficientTorusCharacter_sitePullback]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem coefficientTorusFourierSum_cover {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (q : ℕ) (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (x : CoefficientTorus (K := K) U) :
    coefficientTorusFourierSum U frequency c (quotientIntegerCover (coefficientIntegerLattice U) q x) =
      coefficientTorusFourierSum U (fun a => dilateCoefficientFrequency q (frequency a)) c x := by
  simp only [coefficientTorusFourierSum, coefficientTorusCharacter_cover]

theorem coefficientTorusFourierSum_cover_integral {K F : Type*} [Fintype K] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (q : ℕ) (hq : 0 < q) (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    (∫ x, coefficientTorusFourierSum U frequency c
      (quotientIntegerCover (coefficientIntegerLattice U) q x) ∂μ) =
        ∫ x, coefficientTorusFourierSum U frequency c x ∂μ := by
  simp_rw [coefficientTorusFourierSum_cover]
  rw [coefficientTorusFourierSum_integral, coefficientTorusFourierSum_integral]
  simp only [affineCoefficientModeTrivial_dilate_iff U q hq]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical

theorem siteTorusFourierSum_pullback_integrable {K S F : Type*}
    [Fintype K] [Fintype S] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (b : F → ∀ j, Matrix S (J j) ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [IsFiniteMeasure μ] :
    Integrable (fun x => siteTorusFourierSum U b c (coefficientSiteTorusMap U site x)) μ := by
  have he : (fun x => siteTorusFourierSum U b c (coefficientSiteTorusMap U site x)) =
      coefficientTorusFourierSum U (fun a => sitePullbackFrequency site (b a)) c :=
    funext (siteTorusFourierSum_pullback U site b c)
  rw [he]
  exact coefficientTorusFourierSum_integrable U _ c μ

theorem siteTorusFourierSum_haar_mean {K S F : Type*}
    [Fintype K] [Fintype S] [Fintype F] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (site : S → K → ℤ)
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (b : F → ∀ j, Matrix S (J j) ℤ) (c : F → ℂ)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] :
    (∫ x, siteTorusFourierSum U b c (coefficientSiteTorusMap U site x) ∂μ) =
      ∑ a, if affineCoefficientModeTrivial U (sitePullbackFrequency site (b a)) then c a else 0 := by
  have he : (fun x => siteTorusFourierSum U b c (coefficientSiteTorusMap U site x)) =
      coefficientTorusFourierSum U (fun a => sitePullbackFrequency site (b a)) c :=
    funext (siteTorusFourierSum_pullback U site b c)
  rw [he]
  exact coefficientTorusFourierSum_integral U _ c μ

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.UniformSlicePhaseLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def cubeRootOffset {I : Type*} (c : ℤ) : Option I → ℤ
  | none => c
  | some _ => 0

theorem affineIntegerCubeCoordinates_root {I : Type*} (c : ℤ) (x : Option I → ℤ) :
    affineIntegerCubeCoordinates (cubeRootOffset c) (fun _ => 1) x = shiftScalarCube c x := by
  funext i
  cases i <;> simp only [affineIntegerCubeCoordinates, cubeRootOffset, shiftScalarCube,
    Nat.cast_one, one_mul, zero_add]

theorem normalizedProgressionCubeSource_complexMean (q m H : ℕ) (c : ℤ)
    (hL : 0 < m * H) (hm : 0 < m) (hsize : (q + 1) * m ≤ m * H)
    (F : (Option (Fin q) → ℤ) → ℂ) :
    (normalizedProgressionCubeSource q m H c hL hm hsize).source.complexMean
      (fun x => F (affineIntegerCubeCoordinates (cubeRootOffset c) (fun _ => 1) (fun i => (x i : ℤ)))) =
        𝔼 p : SupportedCube q (integerProgressionSupport c (m : ℤ) H : Set ℤ), F (supportedCubeCoordinates p.val) := by
  simp only [affineIntegerCubeCoordinates_root]
  apply Complex.ext
  · rw [FiniteProbabilityWeights.complexMean_re, Complex.re_expect]
    exact normalizedProgressionCubeSource_mean q m H c hL hm hsize (fun x => (F x).re)
  · rw [FiniteProbabilityWeights.complexMean_im, Complex.im_expect]
    exact normalizedProgressionCubeSource_mean q m H c hL hm hsize (fun x => (F x).im)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProgressionCubeEmbedding
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem shiftScalarCubeResidues_neg_cancel {I : Type*} (c : ℤ) (m : Option I → ℕ)
    (r : ∀ i, ZMod (m i)) :
    shiftScalarCubeResidues c m (shiftScalarCubeResidues (-c) m r) = r := by
  funext i
  cases i <;> simp [shiftScalarCubeResidues]

namespace NormalizedScalarCubeSource

abbrev SliceDomain {q : ℕ} (s : NormalizedScalarCubeSource (Fin q)) (c : ℤ) :=
  TranslatedResidueSupportedCube q s.length c s.modulus (shiftScalarCubeResidues (-c) s.modulus s.residue)

theorem baseLaw_slice_mean {q : ℕ} (s : NormalizedScalarCubeSource (Fin q)) (c : ℤ)
    (f : (Option (Fin q) → ℤ) → ℝ) :
    s.baseLaw.mean (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
      𝔼 p : s.SliceDomain c, f (supportedCubeCoordinates p.val.val) := by
  have he := scalarCubeResidueWeights_translated_mean q s.length s.modulusBound c s.length_pos s.modulus
    (shiftScalarCubeResidues (-c) s.modulus s.residue) s.modulus_pos s.modulus_le s.size f
  simpa only [shiftScalarCubeResidues_neg_cancel, baseLaw] using he

noncomputable def sliceDensity {q : ℕ} (s : NormalizedScalarCubeSource (Fin q)) (c : ℤ)
    (p : s.SliceDomain c) : ℝ :=
  translatedCubeWeight s.length c s.weight (supportedCubeCoordinates p.val.val)

theorem sliceDensity_nonneg {q : ℕ} (s : NormalizedScalarCubeSource (Fin q)) (c : ℤ)
    (p : s.SliceDomain c) : 0 ≤ s.sliceDensity c p := (s.weight_range _).1

theorem sliceDensity_mean_one {q : ℕ} (s : NormalizedScalarCubeSource (Fin q)) (c : ℤ) :
    (𝔼 p : s.SliceDomain c, s.sliceDensity c p) = 1 := by
  have he := s.baseLaw_slice_mean c (translatedCubeWeight s.length c s.weight)
  simpa only [translatedCubeWeight, shiftScalarCube_neg_shift, baseLaw, s.normalized, sliceDensity] using he.symm

noncomputable def sliceWeights {q : ℕ} (s : NormalizedScalarCubeSource (Fin q)) (c : ℤ) :
    FiniteProbabilityWeights (s.SliceDomain c) :=
  FiniteProbabilityWeights.ofDensity (s.sliceDensity c) (s.sliceDensity_nonneg c) (s.sliceDensity_mean_one c)

theorem source_slice_mean {q : ℕ} (s : NormalizedScalarCubeSource (Fin q)) (c : ℤ)
    (f : (Option (Fin q) → ℤ) → ℝ) :
    s.source.mean (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
      (s.sliceWeights c).mean (fun p => f (supportedCubeCoordinates p.val.val)) := by
  apply (FiniteProbabilityWeights.reweight_mean s.baseLaw
    (fun z => s.weight (fun i => (z i : ℝ) / s.length))
    (fun z => (s.weight_range (fun i => (z i : ℝ) / s.length)).1) s.normalized
    (fun x => f (shiftScalarCube c (fun i => (x i : ℤ))))).trans
  rw [sliceWeights, FiniteProbabilityWeights.ofDensity_mean]
  have he := s.baseLaw_slice_mean c (fun y => translatedCubeWeight s.length c s.weight y * f y)
  simpa only [sliceDensity, translatedCubeWeight, shiftScalarCube_neg_shift] using he

theorem source_slice_complexMean {q : ℕ} (s : NormalizedScalarCubeSource (Fin q)) (c : ℤ)
    (f : (Option (Fin q) → ℤ) → ℂ) :
    s.source.complexMean (fun x => f (shiftScalarCube c (fun i => (x i : ℤ)))) =
      (s.sliceWeights c).complexMean (fun p => f (supportedCubeCoordinates p.val.val)) := by
  apply Complex.ext
  · rw [FiniteProbabilityWeights.complexMean_re, FiniteProbabilityWeights.complexMean_re]
    exact s.source_slice_mean c (fun x => (f x).re)
  · rw [FiniteProbabilityWeights.complexMean_im, FiniteProbabilityWeights.complexMean_im]
    exact s.source_slice_mean c (fun x => (f x).im)

end NormalizedScalarCubeSource

end Erdos3

end

section

namespace Erdos3

structure FiniteCubeSlice (q : ℕ) where
  length : ℕ
  root : ℤ
  modulus : Option (Fin q) → ℕ
  residue : ∀ i, ZMod (modulus i)

namespace FiniteCubeSlice

abbrev Domain {q : ℕ} (s : FiniteCubeSlice q) :=
  TranslatedResidueSupportedCube q s.length s.root s.modulus s.residue

def coordinates {q : ℕ} (s : FiniteCubeSlice q) (x : s.Domain) : Option (Fin q) → ℤ :=
  supportedCubeCoordinates x.val.val

def radius {q : ℕ} (s : FiniteCubeSlice q) : ℕ := s.root.natAbs + s.length

theorem coordinates_abs_le {q : ℕ} (s : FiniteCubeSlice q) (x : s.Domain) (i : Option (Fin q)) :
    |s.coordinates x i| ≤ (s.radius : ℤ) := by
  have hb : s.root ≤ x.val.val.2 ∧ x.val.val.2 < s.root + s.length := x.val.base_mem
  rw [radius, Nat.cast_add, Int.natCast_natAbs]
  cases i with
  | none =>
      change |x.val.val.2| ≤ _
      have hd : |x.val.val.2 - s.root| ≤ (s.length : ℤ) := by
        rw [abs_le]
        constructor <;> omega
      calc
        _ = |s.root + (x.val.val.2 - s.root)| := by congr 1; ring
        _ ≤ |s.root| + |x.val.val.2 - s.root| := abs_add_le _ _
        _ ≤ _ := add_le_add le_rfl hd
  | some i =>
      have ha : s.root ≤ x.val.val.2 + x.val.val.1 i ∧
          x.val.val.2 + x.val.val.1 i < s.root + s.length := x.val.axis_mem i
      change |x.val.val.1 i| ≤ _
      have hd : |x.val.val.1 i| ≤ (s.length : ℤ) := by
        rw [abs_le]
        constructor <;> omega
      exact hd.trans (le_add_of_nonneg_left (abs_nonneg _))

theorem radius_relative {q : ℕ} (s : FiniteCubeSlice q) {O : ℝ}
    (hroot : |(s.root : ℝ)| ≤ O * s.length) :
    (s.radius : ℝ) ≤ (O + 1) * s.length := by
  simp only [radius, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
  nlinarith

end FiniteCubeSlice

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def cubeSliceEmbedding {q : ℕ} (s : FiniteCubeSlice q) (P : Set ℤ)
    (hP : Set.Ico s.root (s.root + s.length) ⊆ P) : s.Domain ↪ SupportedCube q P where
  toFun x := ⟨x.val.val, fun ω => hP (x.val.property ω)⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : SupportedCube q P => z.val) h

theorem cubeSliceEmbedding_coordinates {q : ℕ} (s : FiniteCubeSlice q) (P : Set ℤ)
    (hP : Set.Ico s.root (s.root + s.length) ⊆ P) (x : s.Domain) :
    supportedCubeCoordinates (cubeSliceEmbedding s P hP x).val = s.coordinates x := rfl

noncomputable def cubeSliceEvent {q : ℕ} (s : FiniteCubeSlice q) (P : Set ℤ) [Finite P] :
    Finset (SupportedCube q P) :=
  Finset.univ.filter (fun x =>
    (∀ ω : Fin q → Bool, x.val.2 + cubeShift x.val.1 ω ∈ Set.Ico s.root (s.root + s.length)) ∧
    ∀ i, ((supportedCubeCoordinates x.val i : ℤ) : ZMod (s.modulus i)) = s.residue i)

theorem cubeSliceEmbedding_range {q : ℕ} (s : FiniteCubeSlice q) (P : Set ℤ) [Finite P]
    (hP : Set.Ico s.root (s.root + s.length) ⊆ P) :
    finiteEmbeddingRange (cubeSliceEmbedding s P hP) = cubeSliceEvent s P := by
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
    subst x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.val.property, y.property⟩
  · intro hx
    obtain ⟨hvertices, hres⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_map.mpr ⟨⟨⟨x.val, hvertices⟩, hres⟩, Finset.mem_univ _, ?_⟩
    apply Subtype.ext
    rfl

noncomputable def conditionCubeSlice {q : ℕ} (s : FiniteCubeSlice q) (P : Set ℤ) [Finite P]
    (hP : Set.Ico s.root (s.root + s.length) ⊆ P)
    (w : (Option (Fin q) → ℤ) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : 0 < ∑ x : s.Domain, w (s.coordinates x)) : FiniteProbabilityWeights (SupportedCube q P) :=
  FiniteProbabilityWeights.conditionAlongEmbedding (fun x => w (supportedCubeCoordinates x.val))
    (fun x => hw (supportedCubeCoordinates x.val)) (cubeSliceEmbedding s P hP) hmass

theorem conditionCubeSlice_complexMean {q : ℕ} (s : FiniteCubeSlice q) (P : Set ℤ) [Finite P]
    (hP : Set.Ico s.root (s.root + s.length) ⊆ P)
    (w : (Option (Fin q) → ℤ) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hmass : 0 < ∑ x : s.Domain, w (s.coordinates x)) (f : (Option (Fin q) → ℤ) → ℂ) :
    (conditionCubeSlice s P hP w hw hmass).complexMean (fun x => f (supportedCubeCoordinates x.val)) =
      (FiniteProbabilityWeights.ofPositiveWeights (fun x : s.Domain => w (s.coordinates x))
        (fun x => hw (s.coordinates x)) hmass).complexMean (fun x => f (s.coordinates x)) :=
  FiniteProbabilityWeights.conditionAlongEmbedding_complexMean _ _ (cubeSliceEmbedding s P hP)
    hmass (fun x => f (supportedCubeCoordinates x.val))

theorem uniform_condition_cubeSlice_mean {q : ℕ} (s : FiniteCubeSlice q) (P : Set ℤ) [Finite P]
    [Nonempty (SupportedCube q P)] (hP : Set.Ico s.root (s.root + s.length) ⊆ P)
    (hmass : 0 < (FiniteProbabilityWeights.uniform (SupportedCube q P)).mass
      (finiteEmbeddingRange (cubeSliceEmbedding s P hP))) (f : (Option (Fin q) → ℤ) → ℝ) :
    ((FiniteProbabilityWeights.uniform (SupportedCube q P)).condition
      (finiteEmbeddingRange (cubeSliceEmbedding s P hP)) hmass).mean
        (fun x => f (supportedCubeCoordinates x.val)) = 𝔼 x : s.Domain, f (s.coordinates x) := by
  refine (FiniteProbabilityWeights.uniform_condition_embedding_mean (cubeSliceEmbedding s P hP)
    hmass (fun x : SupportedCube q P => f (supportedCubeCoordinates x.val))).trans ?_
  apply Finset.expect_congr
  · apply Finset.ext
    intro x
    exact ⟨fun _ => Finset.mem_univ x, fun _ => Finset.mem_univ x⟩
  · intro x _
    rfl

end Erdos3

end

section

namespace Erdos3

namespace FiniteCubeSlice

def domainEquiv {q : ℕ} {s t : FiniteCubeSlice q} (h : s = t) : s.Domain ≃ t.Domain :=
  Equiv.cast (congrArg (fun u : FiniteCubeSlice q => u.Domain) h)

theorem coordinates_domainEquiv {q : ℕ} {s t : FiniteCubeSlice q} (h : s = t) (x : s.Domain) :
    t.coordinates (domainEquiv h x) = s.coordinates x := by
  cases h
  rfl

end FiniteCubeSlice

namespace FiniteCoefficientSlice

def domainEquiv {s t : FiniteCoefficientSlice} (h : s = t) : s.Domain ≃ t.Domain :=
  Equiv.cast (congrArg (fun u : FiniteCoefficientSlice => u.Domain) h)

theorem value_domainEquiv {s t : FiniteCoefficientSlice} (h : s = t) (x : s.Domain) :
    t.value (domainEquiv h x) = s.value x := by
  cases h
  rfl

theorem index_domainEquiv {s t : FiniteCoefficientSlice} (h : s = t) (x : s.Domain) :
    (domainEquiv h x).val = x.val := by
  cases h
  rfl

end FiniteCoefficientSlice

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

structure RetainedCubeSlice (q M : ℕ) (B T η : ℝ≥0) where
  length : ℕ
  root : ℤ
  modulus : Option (Fin q) → ℕ
  residue : ∀ i, ZMod (modulus i)
  modulus_pos : ∀ i, 0 < modulus i
  modulus_le : ∀ i, modulus i ≤ M
  weight : (Option (Fin q) → ℝ) → ℝ
  weight_range : ∀ x, 0 ≤ weight x ∧ weight x ≤ B
  weight_lipschitz : LipschitzWith T weight
  mean_lower : (η : ℝ) ≤
    𝔼 x : TranslatedResidueSupportedCube q length root modulus (shiftScalarCubeResidues (-root) modulus residue),
      translatedCubeWeight length root weight (supportedCubeCoordinates x.val.val)

namespace RetainedCubeSlice

variable {q M : ℕ} {B T η : ℝ≥0} (s : RetainedCubeSlice q M B T η)

def finiteSlice : FiniteCubeSlice q where
  length := s.length
  root := s.root
  modulus := s.modulus
  residue := shiftScalarCubeResidues (-s.root) s.modulus s.residue

abbrev Domain := s.finiteSlice.Domain

noncomputable def sliceWeight (x : s.Domain) : ℝ :=
  translatedCubeWeight s.length s.root s.weight (s.finiteSlice.coordinates x)

theorem sliceWeight_nonneg (x : s.Domain) : 0 ≤ s.sliceWeight x := (s.weight_range _).1

theorem total_pos (hη : 0 < η) : 0 < ∑ x, s.sliceWeight x :=
  FiniteProbabilityWeights.sum_pos_of_expect_pos _ ((show (0 : ℝ) < η from hη).trans_le s.mean_lower)

noncomputable def law (hη : 0 < η) : FiniteProbabilityWeights s.Domain :=
  FiniteProbabilityWeights.ofPositiveWeights s.sliceWeight s.sliceWeight_nonneg (s.total_pos hη)

theorem length_pos_of_size (hsize : (q + 1) * M ≤ s.length) : 0 < s.length := by
  have hM : 0 < M := (s.modulus_pos none).trans_le (s.modulus_le none)
  exact (Nat.mul_pos (by omega : 0 < q + 1) hM).trans_le hsize

noncomputable def normalizer (hsize : (q + 1) * M ≤ s.length) : ℝ :=
  (scalarCubeResidueWeights (Fin q) s.length M (s.length_pos_of_size hsize) s.modulus s.residue
    s.modulus_pos s.modulus_le (by simpa only [Fintype.card_fin] using hsize)).mean
    (fun z => s.weight (fun i => (z i : ℝ) / s.length))

theorem normalizer_eq_mean (hsize : (q + 1) * M ≤ s.length) :
    s.normalizer hsize = 𝔼 x : s.Domain, s.sliceWeight x := by
  have he := scalarCubeResidueWeights_translated_mean q s.length M s.root (s.length_pos_of_size hsize)
    s.modulus (shiftScalarCubeResidues (-s.root) s.modulus s.residue)
    s.modulus_pos s.modulus_le (by simpa only [Fintype.card_fin] using hsize)
    (translatedCubeWeight s.length s.root s.weight)
  simp only [shiftScalarCubeResidues_neg_cancel, translatedCubeWeight, shiftScalarCube_neg_shift] at he
  apply he.trans
  apply Finset.expect_congr
  · apply congrArg (fun f : Fintype s.Domain => @Finset.univ _ f)
    exact Subsingleton.elim _ _
  · intro x _
    rfl

theorem normalizer_lower (hsize : (q + 1) * M ≤ s.length) : (η : ℝ) ≤ s.normalizer hsize := by
  rw [s.normalizer_eq_mean]
  exact s.mean_lower

noncomputable def normalized (hB : 0 < B) (hη : 0 < η) (hsize : (q + 1) * M ≤ s.length) :
    NormalizedScalarCubeSource (Fin q) :=
  normalizedScalarCubeSourceOfMeanLower (Fin q) s.length M (s.length_pos_of_size hsize)
    s.modulus s.residue s.modulus_pos s.modulus_le (by simpa only [Fintype.card_fin] using hsize)
    s.weight B T η hB hη s.weight_range s.weight_lipschitz (s.normalizer_lower hsize)

theorem normalized_sliceDensity (hB : 0 < B) (hη : 0 < η) (hsize : (q + 1) * M ≤ s.length)
    (x : s.Domain) :
    (s.normalized hB hη hsize).sliceDensity s.root x = s.sliceWeight x / s.normalizer hsize := rfl

theorem normalized_sliceWeights (hB : 0 < B) (hη : 0 < η) (hsize : (q + 1) * M ≤ s.length) :
    (s.normalized hB hη hsize).sliceWeights s.root = s.law hη := by
  have hZ : 0 < s.normalizer hsize := (show (0 : ℝ) < η from hη).trans_le (s.normalizer_lower hsize)
  exact FiniteProbabilityWeights.ofDensity_div_eq_ofPositiveWeights s.sliceWeight s.sliceWeight_nonneg
    (s.total_pos hη) hZ ((s.normalized hB hη hsize).sliceDensity_mean_one s.root)

end RetainedCubeSlice

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal Classical

structure SmoothCubeSlice (q M : ℕ) (B T : ℝ≥0) where
  length : ℕ
  root : ℤ
  modulus : Option (Fin q) → ℕ
  residue : ∀ i, ZMod (modulus i)
  modulus_pos : ∀ i, 0 < modulus i
  modulus_le : ∀ i, modulus i ≤ M
  weight : (Option (Fin q) → ℝ) → ℝ
  weight_range : ∀ x, 0 ≤ weight x ∧ weight x ≤ B
  weight_lipschitz : LipschitzWith T weight
  weight_integral : ∫ x, weight x ∂scalarCubeMeasure (Fin q) = 1

namespace SmoothCubeSlice

variable {q M : ℕ} {B T : ℝ≥0} (s : SmoothCubeSlice q M B T)

def finiteSlice : FiniteCubeSlice q where
  length := s.length
  root := s.root
  modulus := s.modulus
  residue := shiftScalarCubeResidues (-s.root) s.modulus s.residue

abbrev Domain := s.finiteSlice.Domain

noncomputable def sliceWeight (x : s.Domain) : ℝ :=
  translatedCubeWeight s.length s.root s.weight (s.finiteSlice.coordinates x)

theorem sliceWeight_nonneg (x : s.Domain) : 0 ≤ s.sliceWeight x := (s.weight_range _).1

noncomputable def law (hmass : 0 < ∑ x, s.sliceWeight x) : FiniteProbabilityWeights s.Domain :=
  FiniteProbabilityWeights.ofPositiveWeights s.sliceWeight s.sliceWeight_nonneg hmass

noncomputable def longNormalizer (h : scalarCubeNormalizationThreshold (Fin q) M B T ≤ s.length) : ℝ :=
  (scalarCubeResidueWeights (Fin q) s.length M (scalarCubeNormalizationThreshold_spec (Fin q) h).1
    s.modulus s.residue s.modulus_pos s.modulus_le
    (scalarCubeNormalizationThreshold_spec (Fin q) h).2.1).mean
    (fun z => s.weight (fun i => (z i : ℝ) / s.length))

theorem longNormalizer_bounds (h : scalarCubeNormalizationThreshold (Fin q) M B T ≤ s.length) :
    1 / 2 ≤ s.longNormalizer h ∧ s.longNormalizer h ≤ 3 / 2 :=
  scalarCube_weight_normalizer_of_threshold (Fin q) s.length M s.modulus s.residue
    s.modulus_pos s.modulus_le s.weight s.weight_range s.weight_lipschitz s.weight_integral h

theorem longNormalizer_eq_expect (h : scalarCubeNormalizationThreshold (Fin q) M B T ≤ s.length) :
    s.longNormalizer h = 𝔼 x : s.Domain, s.sliceWeight x := by
  have he := scalarCubeResidueWeights_translated_mean q s.length M s.root
    (scalarCubeNormalizationThreshold_spec (Fin q) h).1 s.modulus
    (shiftScalarCubeResidues (-s.root) s.modulus s.residue) s.modulus_pos s.modulus_le
    (scalarCubeNormalizationThreshold_spec (Fin q) h).2.1
    (translatedCubeWeight s.length s.root s.weight)
  simp only [shiftScalarCubeResidues_neg_cancel, translatedCubeWeight, shiftScalarCube_neg_shift] at he
  apply he.trans
  apply Finset.expect_congr
  · apply Finset.ext
    intro x
    exact ⟨fun _ => Finset.mem_univ x, fun _ => Finset.mem_univ x⟩
  · intro x _
    rfl

theorem long_total_pos (h : scalarCubeNormalizationThreshold (Fin q) M B T ≤ s.length) :
    0 < ∑ x, s.sliceWeight x := by
  apply FiniteProbabilityWeights.sum_pos_of_expect_pos
  rw [← s.longNormalizer_eq_expect h]
  have hb := (s.longNormalizer_bounds h).1
  linarith

noncomputable def normalized (hB : 0 < B)
    (h : scalarCubeNormalizationThreshold (Fin q) M B T ≤ s.length) : NormalizedScalarCubeSource (Fin q) :=
  normalizedScalarCubeSourceOfThreshold (Fin q) s.length M s.modulus s.residue
    s.modulus_pos s.modulus_le s.weight B T hB s.weight_range s.weight_lipschitz s.weight_integral h

theorem normalized_sliceDensity (hB : 0 < B)
    (h : scalarCubeNormalizationThreshold (Fin q) M B T ≤ s.length) (x : s.Domain) :
    (s.normalized hB h).sliceDensity s.root x = s.sliceWeight x / s.longNormalizer h := rfl

theorem normalized_sliceWeights (hB : 0 < B)
    (h : scalarCubeNormalizationThreshold (Fin q) M B T ≤ s.length)
    (hmass : 0 < ∑ x, s.sliceWeight x) : (s.normalized hB h).sliceWeights s.root = s.law hmass := by
  have hZ : 0 < s.longNormalizer h := by have hb := (s.longNormalizer_bounds h).1; linarith
  exact FiniteProbabilityWeights.ofDensity_div_eq_ofPositiveWeights s.sliceWeight s.sliceWeight_nonneg
    hmass hZ ((s.normalized hB h).sliceDensity_mean_one s.root)

end SmoothCubeSlice

end Erdos3

end

section

namespace Erdos3

def supportedCubeInclusion {q : ℕ} {P Q : Set ℤ} (h : Q ⊆ P) :
    SupportedCube q Q ↪ SupportedCube q P where
  toFun x := ⟨x.val, fun ω => h (x.property ω)⟩
  inj' := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : SupportedCube q P => z.val) he)

def progressionCubeSlice (q m H : ℕ) (c : ℤ) : FiniteCubeSlice q where
  length := m * H
  root := c
  modulus := fun _ => m
  residue := progressionCubeResidues q m c

noncomputable def progressionCubeSliceEmbedding (q m H : ℕ) (c : ℤ) (hm : 0 < m)
    (P : Set ℤ) (hP : (integerProgressionSupport c (m : ℤ) H : Set ℤ) ⊆ P) :
    (progressionCubeSlice q m H c).Domain ↪ SupportedCube q P :=
  (progressionResidueSupportedCubeEquiv q m H c hm).symm.toEmbedding.trans (supportedCubeInclusion hP)

theorem progressionCubeSliceEmbedding_coordinates (q m H : ℕ) (c : ℤ) (hm : 0 < m)
    (P : Set ℤ) (hP : (integerProgressionSupport c (m : ℤ) H : Set ℤ) ⊆ P)
    (x : (progressionCubeSlice q m H c).Domain) :
    supportedCubeCoordinates (progressionCubeSliceEmbedding q m H c hm P hP x).val =
      (progressionCubeSlice q m H c).coordinates x := rfl

theorem progressionCubeSliceEmbedding_range (q m H : ℕ) (c : ℤ) (hm : 0 < m)
    (P : Set ℤ) [Finite P] (hP : (integerProgressionSupport c (m : ℤ) H : Set ℤ) ⊆ P) :
    finiteEmbeddingRange (progressionCubeSliceEmbedding q m H c hm P hP) =
      Finset.univ.filter (fun x => ∀ ω : Fin q → Bool,
        x.val.2 + cubeShift x.val.1 ω ∈ integerProgressionSupport c (m : ℤ) H) := by
  classical
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
    subst x
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ((progressionResidueSupportedCubeEquiv q m H c hm).symm y).property⟩
  · intro hx
    let y : SupportedCube q (integerProgressionSupport c (m : ℤ) H : Set ℤ) :=
      ⟨x.val, (Finset.mem_filter.mp hx).2⟩
    refine Finset.mem_map.mpr ⟨progressionResidueSupportedCubeEquiv q m H c hm y, Finset.mem_univ _, ?_⟩
    change supportedCubeInclusion hP
      ((progressionResidueSupportedCubeEquiv q m H c hm).symm
        (progressionResidueSupportedCubeEquiv q m H c hm y)) = x
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.JointGridAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

instance oddTorusFactor_neZero (Q : ℕ) : NeZero (2 * Q + 1) := ⟨by omega⟩

theorem jointImageMass_eq_grid_product {D : Type*} [Fintype D] [DecidableEq D]
    {X J : D → Type*} [∀ d, Fintype (X d)] [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → J d → ℤ)
    (H : D → ℝ) (K : D → ℕ) (hK : ∀ d, 0 < K d) (hH : ∀ d, 0 ≤ H d)
    (center z : ∀ d, J d → ℤ)
    (hY : ∀ d x, (p d).weight x ≠ 0 → ∀ j, |(Y d x j : ℝ) - center d j| ≤ H d * K d)
    (hz : ∀ d, centeredFundamentalBox (commonSupportRadius H) (K d) (center d) (z d)) :
    (∏ d, (K d : ℝ) ^ Fintype.card (J d)) *
      finiteImageMass (FiniteProbabilityWeights.pi p) (fun x d => Y d (x d)) z =
        ∏ d, integerGridDensity (p d) (Y d) (K d) ((2 * commonSupportRadius H + 1) * K d) (z d) := by
  rw [scaledImageMass_pi]
  apply Finset.prod_congr rfl
  intro d _
  exact (integerGridDensity_eq_imageMass_on_centered_box (p d) (Y d) (center d) (z d)
    (hK d) (commonSupportRadius_le H hH d) (hY d) (hz d)).symm

theorem jointImageMass_at_representatives {D : Type*} [Fintype D] [DecidableEq D]
    {X J : D → Type*} [∀ d, Fintype (X d)] [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → J d → ℤ)
    (H : D → ℝ) (K : D → ℕ) (hK : ∀ d, 0 < K d) (hH : ∀ d, 0 ≤ H d)
    (center : ∀ d, J d → ℤ)
    (hY : ∀ d x, (p d).weight x ≠ 0 → ∀ j, |(Y d x j : ℝ) - center d j| ≤ H d * K d)
    (r : ∀ d, J d → ZMod ((2 * commonSupportRadius H + 1) * K d)) :
    (∏ d, (K d : ℝ) ^ Fintype.card (J d)) * finiteImageMass (FiniteProbabilityWeights.pi p)
      (fun x d => Y d (x d)) (fun d => centeredGridRepresentative (commonSupportRadius H) (K d) (center d) (r d)) =
        ∏ d, integerGridDensity (p d) (Y d) (K d) ((2 * commonSupportRadius H + 1) * K d)
          (centeredGridRepresentative (commonSupportRadius H) (K d) (center d) (r d)) :=
  jointImageMass_eq_grid_product p Y H K hK hH center _ hY
    (fun d => centeredGridRepresentative_mem _ _ (hK d) _ _)

theorem jointGridDensity_total {D : Type*} [Fintype D] [DecidableEq D]
    {X J : D → Type*} [∀ d, Fintype (X d)] [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → J d → ℤ)
    (Q : ℕ) (K : D → ℕ) [∀ d, NeZero (K d)] (center : ∀ d, J d → ℤ) :
    (∑ r : ∀ d, J d → ZMod ((2 * Q + 1) * K d), ∏ d,
      integerGridDensity (p d) (Y d) (K d) ((2 * Q + 1) * K d)
        (centeredGridRepresentative Q (K d) (center d) (r d))) =
      ∏ d, (K d : ℝ) ^ Fintype.card (J d) := by
  rw [← Fintype.prod_sum (fun d (r : J d → ZMod ((2 * Q + 1) * K d)) =>
    integerGridDensity (p d) (Y d) (K d) ((2 * Q + 1) * K d)
      (centeredGridRepresentative Q (K d) (center d) r))]
  apply Finset.prod_congr rfl
  intro d _
  exact integerGridDensity_total (p d) (Y d) (K d) ((2 * Q + 1) * K d) _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def jointGridAxisTolerance (d : ℕ) (C ε : ℝ) : ℝ := ε / (d * C ^ d + 1)

theorem jointGridAxisTolerance_spec (d : ℕ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    0 < jointGridAxisTolerance d C ε ∧ jointGridAxisTolerance d C ε ≤ ε ∧
      d * jointGridAxisTolerance d C ε * C ^ d ≤ ε := by
  have ha : 0 ≤ (d : ℝ) * C ^ d := by positivity
  have hp : 0 < (d : ℝ) * C ^ d + 1 := by linarith
  have hpos : 0 < jointGridAxisTolerance d C ε := div_pos hε hp
  refine ⟨hpos, div_le_self hε.le (by linarith), ?_⟩
  have he : ((d : ℝ) * C ^ d + 1) * jointGridAxisTolerance d C ε = ε := by
    unfold jointGridAxisTolerance
    field_simp
  nlinarith only [he, hpos]

theorem joint_integer_density_approximation {D : Type*} [Fintype D] [DecidableEq D]
    {X J : D → Type*} [∀ d, Fintype (X d)] [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → J d → ℤ)
    (H : D → ℝ) (K : D → ℕ) (hK : ∀ d, 0 < K d) (hH : ∀ d, 0 ≤ H d)
    (center z : ∀ d, J d → ℤ)
    (hY : ∀ d x, (p d).weight x ≠ 0 → ∀ j, |(Y d x j : ℝ) - center d j| ≤ H d * K d)
    (hz : ∀ d, centeredFundamentalBox (commonSupportRadius H) (K d) (center d) (z d))
    (f : D → ℂ) {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε)
    (hcap : ∀ d, ‖(integerGridDensity (p d) (Y d) (K d)
      ((2 * commonSupportRadius H + 1) * K d) (z d) : ℂ)‖ ≤ C)
    (hfcap : ∀ d, ‖f d‖ ≤ C)
    (herror : ∀ d, ‖(integerGridDensity (p d) (Y d) (K d)
      ((2 * commonSupportRadius H + 1) * K d) (z d) : ℂ) - f d‖ ≤
        jointGridAxisTolerance (Fintype.card D) C ε) :
    ‖(((∏ d, (K d : ℝ) ^ Fintype.card (J d)) *
      finiteImageMass (FiniteProbabilityWeights.pi p) (fun x d => Y d (x d)) z : ℝ) : ℂ) - ∏ d, f d‖ ≤ ε := by
  have hid (d) := integerGridDensity_eq_imageMass_on_centered_box (p d) (Y d) (center d) (z d)
    (hK d) (commonSupportRadius_le H hH d) (hY d) (hz d)
  have hs := jointGridAxisTolerance_spec (Fintype.card D) (le_trans (by norm_num) hC) hε
  have ht := scaledImageMass_pi_approximation p Y z (fun d => (K d : ℝ) ^ Fintype.card (J d))
    f hC hs.1.le (fun d => by simpa only [hid d] using hcap d) hfcap
    (fun d => by simpa only [hid d] using herror d)
  exact ht.trans hs.2.2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.WeightedPlateauMixture
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

variable {T J : Type*} [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
variable [Fintype J]

theorem rationalGridPhase_sub (D : ℕ) [NeZero D] (a u v : J → ℤ) :
    rationalGridPhase D a (integerGridResidue D (u - v)) =
      rationalGridPhase D a (integerGridResidue D u) *
        star (rationalGridPhase D a (integerGridResidue D v)) := by
  unfold rationalGridPhase integerGridResidue
  simp only [Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib, map_sub]
  rw [sub_eq_add_neg, CircleFourier.character_add, CircleFourier.character_neg]

noncomputable def plateauModeMixture (p : PMF T) (H : ℝ) (D K : ℕ) [NeZero D]
    (a : J → ℤ) (ω : J → ℝ) (shift : T → J → ℤ) (x : J → ℝ) : ℂ :=
  ∫ t, rationalGridPhase D a (integerGridResidue D (shift t)) *
    plateauFourierMode H (fun j => -ω j) (x - fun j => (shift t j : ℝ) / K) ∂p.toMeasure

omit [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T] in
theorem plateauModeMixture_integrand_norm (H : ℝ) (D K : ℕ) [NeZero D]
    (a : J → ℤ) (ω : J → ℝ) (shift : T → J → ℤ) (x : J → ℝ) (t : T) :
    ‖rationalGridPhase D a (integerGridResidue D (shift t)) *
      plateauFourierMode H (fun j => -ω j) (x - fun j => (shift t j : ℝ) / K)‖ ≤ 1 := by
  rw [norm_mul, rationalGridPhase_norm, one_mul]
  exact plateauFourierMode_norm _ _ _

omit [Countable T] [MeasurableSingletonClass T] in
theorem plateauModeMixture_norm (p : PMF T) (H : ℝ) (D K : ℕ) [NeZero D]
    (a : J → ℤ) (ω : J → ℝ) (shift : T → J → ℤ) (x : J → ℝ) :
    ‖plateauModeMixture p H D K a ω shift x‖ ≤ 1 := by
  simpa only [plateauModeMixture, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (ae_of_all p.toMeasure (plateauModeMixture_integrand_norm H D K a ω shift x))

theorem plateauModeMixture_lipschitz (p : PMF T) (H : ℝ) (D K : ℕ) [NeZero D]
    (a : J → ℤ) (ω : J → ℝ) (shift : T → J → ℤ) (W : ℝ≥0)
    (hW : ∀ j, |ω j| ≤ W) :
    LipschitzWith (CircleFourier.characterLipConstant * (Fintype.card J * W) + 4)
      (plateauModeMixture p H D K a ω shift) := by
  apply pmf_integral_lipschitz p _ _
    (fun t x => plateauModeMixture_integrand_norm H D K a ω shift x t)
  intro t
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← mul_sub, norm_mul, rationalGridPhase_norm, one_mul]
  have h := (plateauFourierMode_lipschitz H (fun j => -ω j) W
    (fun j => by simpa only [abs_neg] using hW j)).dist_le_mul
      (x - fun j => (shift t j : ℝ) / K) (y - fun j => (shift t j : ℝ) / K)
  have he : (x - fun j => (shift t j : ℝ) / K) -
      (y - fun j => (shift t j : ℝ) / K) = x - y := by abel
  simpa only [dist_eq_norm, he] using h

omit [Countable T] [MeasurableSingletonClass T] in
theorem plateauModeMixture_grid_factor (p : PMF T) (H : ℝ) (D K : ℕ) [NeZero D]
    (a : J → ℤ) (ω : J → ℝ) (shift : T → J → ℤ) (z : J → ℤ) :
    (∫ t, rationalGridPhase D a (integerGridResidue D (shift t - z)) *
      plateauFourierMode H (fun j => -ω j)
        (fun j => ((z j : ℝ) - shift t j) / K) ∂p.toMeasure) =
      star (rationalGridPhase D a (integerGridResidue D z)) *
        plateauModeMixture p H D K a ω shift (fun j => (z j : ℝ) / K) := by
  unfold plateauModeMixture
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by
    have he : (fun j => ((z j : ℝ) - shift t j) / K) =
        (fun j => (z j : ℝ) / K) - (fun j => (shift t j : ℝ) / K) := by
      funext j
      exact sub_div _ _ _
    dsimp only
    rw [rationalGridPhase_sub, he]
    ring)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {n K M : ℕ} [NeZero M]
variable (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
variable (offset : B → ℤ)

omit [DecidableEq B] in
noncomputable def weightedModeratePlateauApproximation (K : ℕ) (H : ℝ)
    (rows : Finset (Finset I)) (shift z : rows → ℤ) (F : Finset (rows → Fin M)) : ℂ :=
  (normalizedSupportPlateau H (fun t => ((z t : ℝ) - shift t) / K) : ℂ) *
    weightedModerateGridApproximation c s K M rows offset shift z F

omit [NeZero M] in
theorem weightedModerateGridDensity_eq_pmf_buffered
    {A : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hvol : ∀ b, (|(offset b : ℝ)| + (c b).length) *
      (∏ v, ((s b v).length : ℝ)) ≤ A * K)
    (hM : M = blockTorusFactor (Fintype.card I) n (Fintype.card B) A * K)
    (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n)
    (shift z : rows → ℤ) (μ : PMF (rows → ℤ))
    (hμ : (weightedModerateIntegerProductSource c s).toPMF.map
      (weightedModerateIntegerJetSum c s rows offset shift) = μ)
    (hz : ∀ t, |(z t : ℝ) - shift t| ≤
      (blockJetScaleBound (Fintype.card I) n (Fintype.card B) A + 1 / 4) * K) :
    integerGridDensity (weightedModerateIntegerProductSource c s)
      (weightedModerateIntegerJetSum c s rows offset shift) K M z =
        (K : ℝ) ^ rows.card * (μ z).toReal := by
  unfold integerGridDensity
  rw [hM, blockTorusFactor, integerGridMass_eq_imageMass_on_buffered_support
    (weightedModerateIntegerProductSource c s) (weightedModerateIntegerJetSum c s rows offset shift)
    shift z hK (fun x _ => weightedModerateIntegerJetSum_scale_bound c s offset hA
      (Nat.cast_nonneg K) hvol rows hrows shift x) hz,
    finiteImageMass_eq_toPMF, hμ, Fintype.card_coe]

theorem weightedModeratePointMass_error_plateau
    {A : ℝ} (hA : 0 ≤ A) (hK : 0 < K)
    (hvol : ∀ b, (|(offset b : ℝ)| + (c b).length) *
      (∏ v, ((s b v).length : ℝ)) ≤ A * K)
    (hM : M = blockTorusFactor (Fintype.card I) n (Fintype.card B) A * K)
    (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n)
    (shift z : rows → ℤ) (μ : PMF (rows → ℤ))
    (hμ : (weightedModerateIntegerProductSource c s).toPMF.map
      (weightedModerateIntegerJetSum c s rows offset shift) = μ)
    (F : Finset (rows → Fin M)) {ε : ℝ} (hε : 0 ≤ ε)
    (htail : spectrumTail F (fun k =>
      ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖) ≤ ε) :
    ‖(((K : ℝ) ^ rows.card * (μ z).toReal : ℝ) : ℂ) -
      weightedModeratePlateauApproximation c s offset K
        (blockJetScaleBound (Fintype.card I) n (Fintype.card B) A) rows shift z F‖ ≤ ε := by
  let H := blockJetScaleBound (Fintype.card I) n (Fintype.card B) A
  let χ := normalizedSupportPlateau H (fun t => ((z t : ℝ) - shift t) / K)
  let v : ℂ := ((K : ℝ) ^ rows.card * (μ z).toReal : ℝ)
  have hχ := normalizedSupportPlateau_range H (fun t => ((z t : ℝ) - shift t) / K)
  have hfix : (χ : ℂ) * v = v := by
    by_cases hz : ∀ t, |(z t : ℝ) - shift t| ≤ H * K
    · have hχ1 : χ = 1 := normalizedSupportPlateau_grid_one
        (blockJetScaleBound_nonneg _ _ _ hA) hK shift z hz
      simp only [hχ1, Complex.ofReal_one, one_mul]
    · have hz0 := weightedModeratePMF_zero_off_scaled_support c s offset hA hvol
        rows hrows shift z μ hμ hz
      simp only [v, hz0, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
  change ‖v - (χ : ℂ) * weightedModerateGridApproximation c s K M rows offset shift z F‖ ≤ ε
  by_cases hχ0 : χ = 0
  · have hv : v = 0 := by simpa only [hχ0, Complex.ofReal_zero, zero_mul] using hfix.symm
    simpa only [hv, hχ0, Complex.ofReal_zero, zero_mul, sub_self, norm_zero] using hε
  · have hz := normalizedSupportPlateau_grid_support hK shift z hχ0
    have hd := weightedModerateGridDensity_eq_pmf_buffered c s offset hA hK hvol hM
      rows hrows shift z μ hμ hz
    have he := weightedModerateGridDensity_error_of_tail c s K M rows offset F htail shift z
    rw [hd] at he
    have hscale : ((K : ℝ) / M) ^ rows.card ≤ 1 := by
      rw [hM, Nat.cast_mul]
      exact grid_scale_factor_le_one _ K rows.card (blockTorusFactor_pos _ _ _ _) hK
    have hv : ‖v - weightedModerateGridApproximation c s K M rows offset shift z F‖ ≤ ε :=
      he.trans (mul_le_of_le_one_left hε hscale)
    calc
      _ = ‖(χ : ℂ) * (v - weightedModerateGridApproximation c s K M rows offset shift z F)‖ := by
        rw [mul_sub, hfix]
      _ = χ * ‖v - weightedModerateGridApproximation c s K M rows offset shift z F‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ.1]
      _ ≤ 1 * ε := mul_le_mul hχ.2 hv (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε

omit [DecidableEq B] in
theorem weightedModeratePlateauApproximation_norm_le_cap (H : ℝ)
    (rows : Finset (Finset I)) (shift z : rows → ℤ) (F : Finset (rows → Fin M)) {Q : ℝ}
    (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1)
    (hQ : (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖) ≤ Q) :
    ‖weightedModeratePlateauApproximation c s offset K H rows shift z F‖ ≤ Q := by
  have hb := weightedModerateGridApproximation_norm_le_cap c s K M rows offset shift z F hscale hQ
  have hχ := normalizedSupportPlateau_range H (fun t => ((z t : ℝ) - shift t) / K)
  unfold weightedModeratePlateauApproximation
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ.1]
  exact (mul_le_mul_of_nonneg_left hb hχ.1).trans
    (mul_le_of_le_one_left ((norm_nonneg _).trans hb) hχ.2)

omit [DecidableEq B] in
theorem weightedModeratePlateauApproximation_split {D : ℕ} [NeZero D]
    (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I)) (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) (a : (rows → Fin M) → rows → ℤ)
    (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D + ω k t / K) :
    weightedModeratePlateauApproximation c s offset K H rows shift z F =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k) *
          (rationalGridPhase D (a k) (integerGridResidue D (shift - z)) *
            plateauFourierMode H (fun t => -ω k t) (fun t => ((z t : ℝ) - shift t) / K)) := by
  unfold weightedModeratePlateauApproximation weightedModerateGridApproximation
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← plateau_grid_character_split H hK k (a k) (ω k) (hfreq k hk) shift z]
  ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {B I T : Type*} [Fintype B] [Fintype I] [DecidableEq I]
variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
variable {n K M : ℕ} [NeZero M]
variable (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
variable (offset : B → ℤ)

theorem weightedModeratePlateauApproximation_split_periods
    (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I)) (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K) :
    weightedModeratePlateauApproximation c s offset K H rows shift z F =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k) *
          (rationalGridPhase (D k) (a k) (integerGridResidue (D k) (shift - z)) *
            plateauFourierMode H (fun t => -ω k t) (fun t => ((z t : ℝ) - shift t) / K)) := by
  unfold weightedModeratePlateauApproximation weightedModerateGridApproximation
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← plateau_grid_character_split H hK k (a k) (ω k) (hfreq k hk) shift z]
  ring

theorem weightedModeratePlateauMixture_expansion
    (p : PMF T) (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I))
    (shift : T → rows → ℤ) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K) :
    (∫ v, weightedModeratePlateauApproximation c s offset K H rows (shift v) z F ∂p.toMeasure) =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k) *
          (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
            plateauModeMixture p H (D k) K (a k) (ω k) shift (fun t => (z t : ℝ) / K)) := by
  simp_rw [weightedModeratePlateauApproximation_split_periods c s offset hK H rows _ z F D a ω hfreq]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, plateauModeMixture_grid_factor]
  · intro k _
    apply Integrable.const_mul
    apply pmf_integrable_of_norm_le p _ (B := 1)
    intro v
    rw [norm_mul, rationalGridPhase_norm, one_mul]
    exact plateauFourierMode_norm _ _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.StandardLatticeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

variable {J : Type*} [Fintype J]

noncomputable def projectedIntegerLattice (W : Submodule ℝ (EuclideanSpace ℝ J)) :
    Submodule ℤ Wᗮ := orthogonalLatticeImage (standardEuclideanLattice J) Wᗮ

noncomputable def projectedIntegerGenerator (W : Submodule ℝ (EuclideanSpace ℝ J)) (i : J) : Wᗮ :=
  Wᗮ.orthogonalProjectionOnto (EuclideanSpace.basisFun J ℝ i)

theorem projectedIntegerGenerator_mem (W : Submodule ℝ (EuclideanSpace ℝ J)) (i : J) :
    projectedIntegerGenerator W i ∈ projectedIntegerLattice W := by
  refine ⟨EuclideanSpace.basisFun J ℝ i, ?_, rfl⟩
  exact subset_span (Set.mem_range_self i)

theorem projectedIntegerGenerator_norm_le (W : Submodule ℝ (EuclideanSpace ℝ J)) (i : J) :
    ‖projectedIntegerGenerator W i‖ ≤ 1 := by
  have h := Wᗮ.norm_orthogonalProjectionOnto_apply_le (EuclideanSpace.basisFun J ℝ i)
  simpa only [projectedIntegerGenerator, OrthonormalBasis.norm_eq_one] using h

theorem projectedIntegerGenerator_span (W : Submodule ℝ (EuclideanSpace ℝ J)) :
    span ℝ (Set.range (projectedIntegerGenerator W)) = ⊤ := by
  change span ℝ (Set.range (Wᗮ.orthogonalProjectionOnto.toLinearMap ∘
    (EuclideanSpace.basisFun J ℝ).toBasis)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  intro w
  refine ⟨w.val, ?_⟩
  apply Subtype.ext
  exact Wᗮ.starProjection_eq_self_iff.mpr w.property

theorem projectedIntegerGenerator_integer_span (W : Submodule ℝ (EuclideanSpace ℝ J)) :
    span ℤ (Set.range (projectedIntegerGenerator W)) = projectedIntegerLattice W := by
  rw [projectedIntegerLattice, orthogonalLatticeImage, standardEuclideanLattice,
    Submodule.map_span, ← Set.range_comp]
  rfl

theorem standardLatticeSection_full_of_integral_span (W : Submodule ℝ (EuclideanSpace ℝ J))
    (hspan : span ℝ {x : W | ∀ i, ∃ n : ℤ, x.val i = n} = ⊤) :
    IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W) := by
  constructor
  convert hspan using 1
  congr 1
  ext x
  change (x.val ∈ standardEuclideanLattice J) ↔ _
  rw [mem_standardEuclideanLattice]
  simp only [Set.mem_ofPred_eq, eq_comm]

instance projectedIntegerLattice_discrete (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)] :
    DiscreteTopology (projectedIntegerLattice W) := by
  let : IsZLattice ℝ (latticeSection (standardEuclideanLattice J) Wᗮ) :=
    latticeSection_orthogonal_full (standardEuclideanLattice J)
      (by rw [standardEuclideanLattice_self_dual]) W
  let : IsZLattice ℝ (latticeSection (euclideanDualLattice (standardEuclideanLattice J)) Wᗮ) := by
    constructor
    change span ℝ {x : Wᗮ | x.val ∈ euclideanDualLattice (standardEuclideanLattice J)} = ⊤
    rw [standardEuclideanLattice_self_dual]
    exact IsZLattice.span_top (K := ℝ) (L := latticeSection (standardEuclideanLattice J) Wᗮ)
  exact orthogonalLatticeImage_discrete (standardEuclideanLattice J) Wᗮ

instance projectedIntegerLattice_full (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)] :
    IsZLattice ℝ (projectedIntegerLattice W) := by
  let : DiscreteTopology (orthogonalLatticeImage (standardEuclideanLattice J) Wᗮ) :=
    projectedIntegerLattice_discrete W
  exact orthogonalLatticeImage_full (standardEuclideanLattice J) Wᗮ

end Erdos3

end

section

namespace Erdos3

open Module Submodule MeasureTheory

theorem standardEuclideanLattice_covolume (J : Type*) [Fintype J] :
    ZLattice.covolume (standardEuclideanLattice J) = 1 := by
  classical
  let b := EuclideanSpace.basisFun J ℝ
  have hg : Matrix.gram ℝ b.toBasis = 1 :=
    Matrix.gram_eq_one_iff_orthonormal.mpr b.orthonormal
  have hs := zspan_covolume_sq_eq_det_gram_fintype b.toBasis
  rw [hg, Matrix.det_one] at hs
  have hp := ZLattice.covolume_pos (standardEuclideanLattice J) volume
  change ZLattice.covolume (standardEuclideanLattice J) ^ 2 = 1 at hs
  nlinarith

theorem projectedIntegerLattice_covolume {J : Type*} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)] :
    ZLattice.covolume (latticeSection (standardEuclideanLattice J) W) *
      ZLattice.covolume (projectedIntegerLattice W) = 1 := by
  have hW : Wᗮᗮ = W := W.orthogonal_orthogonal
  let : DiscreteTopology (orthogonalLatticeImage (standardEuclideanLattice J) Wᗮ) :=
    projectedIntegerLattice_discrete W
  let : IsZLattice ℝ (orthogonalLatticeImage (standardEuclideanLattice J) Wᗮ) :=
    projectedIntegerLattice_full W
  let : IsZLattice ℝ (latticeSection (standardEuclideanLattice J) Wᗮᗮ) :=
    (congrArg (fun V : Submodule ℝ (EuclideanSpace ℝ J) =>
      IsZLattice ℝ (latticeSection (standardEuclideanLattice J) V)) hW).mpr inferInstance
  have h := orthogonalLattice_covolume (standardEuclideanLattice J) Wᗮ
  have hc := congrArg (fun V : Submodule ℝ (EuclideanSpace ℝ J) =>
    ZLattice.covolume (latticeSection (standardEuclideanLattice J) V)) hW
  rw [hc, standardEuclideanLattice_covolume] at h
  exact h.symm

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped Matrix NNReal

variable {J R I : Type*} [Fintype J] [Fintype R]

noncomputable def rationalKernelAxisBound (Q : Matrix R J ℚ) (H : ℕ) : ℝ :=
  (matrixDenominator Q : ℝ) * (((Fintype.card J : ℝ) + 1) * ((H : ℝ) + 1))

theorem projectedIntegerLattice_norm_inv_le_of_rational_kernel
    (Q : Matrix R J ℚ) (W : Submodule ℝ (J → ℝ))
    (hW : LinearMap.ker (Matrix.mulVecLin (fun r j => (Q r j : ℝ))) = W)
    {H : ℕ} (hQ : ∀ r j, RationalHeightLE (Q r j) H)
    {z : (euclideanSubspace W)ᗮ}
    (hz : z ∈ projectedIntegerLattice (euclideanSubspace W)) (hne : z ≠ 0) :
    ‖z‖⁻¹ ≤ rationalKernelAxisBound Q H := by
  classical
  obtain ⟨x, hx, hxz⟩ := hz
  change (euclideanSubspace W)ᗮ.orthogonalProjectionOnto x = z at hxz
  let y : EuclideanSpace ℝ J := x - z.val
  have hy : y ∈ euclideanSubspace W := by
    have h := (euclideanSubspace W)ᗮ.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal] at h
    simpa only [Submodule.starProjection_apply, hxz] using h
  have hQy : (fun r j => (Q r j : ℝ)) *ᵥ WithLp.ofLp y = 0 := by
    change WithLp.ofLp y ∈ W at hy
    rw [← hW] at hy
    exact hy
  have hxgrid : WithLp.ofLp x ∈ realDenominatorGrid 1 := by
    choose a ha using (mem_standardEuclideanLattice J x).mp hx
    refine ⟨a, ?_⟩
    ext j
    simpa only [Pi.smul_apply, Nat.cast_one, one_smul] using ha j
  have hQx : (fun r j => (Q r j : ℝ)) *ᵥ WithLp.ofLp x ≠ 0 := by
    intro hzero
    have hxW : x ∈ euclideanSubspace W := by
      change WithLp.ofLp x ∈ W
      rw [← hW]
      exact hzero
    have hproj : (euclideanSubspace W)ᗮ.orthogonalProjectionOnto x = 0 :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
        ((euclideanSubspace W).le_orthogonal_orthogonal hxW)
    exact hne (hxz.symm.trans hproj)
  have hsep : 1 ≤ rationalKernelAxisBound Q H *
      dist (WithLp.ofLp x) (WithLp.ofLp y) := by
    by_contra! hsmall
    apply hQx
    apply rational_matrix_kernel_separation Q (H : ℝ≥0)
      (fun r j => (hQ r j).abs_real_le) 1 (by decide)
      (WithLp.ofLp x) (WithLp.ofLp y) hxgrid hQy
    simpa only [Nat.mul_one, rationalKernelAxisBound, NNReal.coe_natCast] using hsmall
  have hdist : dist (WithLp.ofLp x) (WithLp.ofLp y) ≤ ‖z‖ := by
    rw [dist_eq_norm]
    have he : WithLp.ofLp x - WithLp.ofLp y = WithLp.ofLp z.val := by
      ext j
      change x j - (x j - z.val j) = z.val j
      ring
    rw [he]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
      (fun j => PiLp.norm_apply_le z.val j)
  have hbound : 1 ≤ rationalKernelAxisBound Q H * ‖z‖ :=
    hsep.trans (mul_le_mul_of_nonneg_left hdist (by
      unfold rationalKernelAxisBound
      positivity))
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hne)).mpr hbound

theorem basisAxisScale_le_of_rational_kernel
    (Q : Matrix R J ℚ) (W : Submodule ℝ (J → ℝ))
    (hW : LinearMap.ker (Matrix.mulVecLin (fun r j => (Q r j : ℝ))) = W)
    {H : ℕ} (hQ : ∀ r j, RationalHeightLE (Q r j) H)
    (b : Basis I ℝ (euclideanSubspace W)ᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice (euclideanSubspace W))
    (i : I) :
    basisAxisScale b i ≤ ⌈rationalKernelAxisBound Q H⌉₊ := by
  apply Nat.ceil_mono
  apply projectedIntegerLattice_norm_inv_le_of_rational_kernel Q W hW hQ
  · rw [← hb]
    exact subset_span (Set.mem_range_self i)
  · exact b.ne_zero i

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped BigOperators Matrix

theorem exists_bounded_integral_span_of_rational_range
    {J C : Type*} [Fintype J] [Fintype C]
    (B : Matrix J C ℚ) (W : Submodule ℝ (J → ℝ))
    (hW : LinearMap.range (Matrix.of (fun i j => (B i j : ℝ))).mulVecLin = W)
    {H : ℕ} (hB : ∀ i j, RationalHeightLE (B i j) H) :
    ∃ v : C → euclideanSubspace W,
      span ℝ (Set.range v) = ⊤ ∧
      (∀ j, v j ∈ latticeSection (standardEuclideanLattice J) (euclideanSubspace W)) ∧
      ∀ j, ‖v j‖ ≤ (Fintype.card J : ℝ) * H ^ (Fintype.card J * Fintype.card C) := by
  classical
  obtain ⟨D, hD, _, z, hz, hzH⟩ :=
    exists_bounded_integer_array (fun ij : J × C => B ij.1 ij.2) (fun ij => hB ij.1 ij.2)
  have hDr : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hzr (i : J) (j : C) : (z (i, j) : ℝ) = (D : ℝ) * (B i j : ℝ) := by
    exact_mod_cast hz (i, j)
  have hcol (j : C) : (fun i => (B i j : ℝ)) ∈ W := by
    rw [← hW, Matrix.range_mulVecLin]
    exact subset_span ⟨j, rfl⟩
  have hmem (j : C) : WithLp.toLp 2 (fun i => (z (i, j) : ℝ)) ∈ euclideanSubspace W := by
    change (fun i => (z (i, j) : ℝ)) ∈ W
    have he : (fun i => (z (i, j) : ℝ)) = (D : ℝ) • (fun i => (B i j : ℝ)) :=
      funext (fun i => hzr i j)
    rw [he]
    exact W.smul_mem (D : ℝ) (hcol j)
  let v : C → euclideanSubspace W := fun j => ⟨WithLp.toLp 2 (fun i => (z (i, j) : ℝ)), hmem j⟩
  refine ⟨v, ?_, ?_, ?_⟩
  · apply top_unique
    intro x _
    have hx : WithLp.ofLp x.val ∈ W := x.property
    obtain ⟨y, hy⟩ := hW.ge hx
    have heq : x = ∑ j, (y j / D) • v j := by
      apply Subtype.ext
      ext i
      have hi := congrFun hy i
      change (∑ j, (B i j : ℝ) * y j) = x.val i at hi
      simp only [v, Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hi]
      apply Finset.sum_congr rfl
      intro j _
      rw [hzr]
      field_simp
    rw [heq]
    exact sum_mem (fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩))
  · intro j
    change (v j).val ∈ standardEuclideanLattice J
    exact (mem_standardEuclideanLattice J _).mpr (fun i => ⟨z (i, j), rfl⟩)
  · intro j
    calc
      ‖v j‖ ≤ ∑ i, |(z (i, j) : ℝ)| := euclidean_norm_le_sum_abs (v j).val
      _ ≤ ∑ _ : J, (H : ℝ) ^ (Fintype.card J * Fintype.card C) := by
        apply Finset.sum_le_sum
        intro i _
        have hb := hzH (i, j)
        rw [Fintype.card_prod] at hb
        have hr : |z (i, j)| ≤ (H ^ (Fintype.card J * Fintype.card C) : ℕ) := by
          simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr hb)
        exact_mod_cast hr
      _ = _ := by simp

theorem rationalRangeLattice_full
    {J C : Type*} [Fintype J] [Fintype C]
    (B : Matrix J C ℚ) (W : Submodule ℝ (J → ℝ))
    (hW : LinearMap.range (Matrix.of (fun i j => (B i j : ℝ))).mulVecLin = W)
    {H : ℕ} (hB : ∀ i j, RationalHeightLE (B i j) H) :
    IsZLattice ℝ (latticeSection (standardEuclideanLattice J) (euclideanSubspace W)) := by
  obtain ⟨v, hv, hmem, _⟩ := exists_bounded_integral_span_of_rational_range B W hW hB
  constructor
  apply top_unique
  rw [← hv]
  apply span_mono
  rintro _ ⟨j, rfl⟩
  exact hmem j

theorem jointRationalSpaceLattice_full
    {J C V : Type*} [Fintype J] [Fintype C] [Fintype V]
    (B : Matrix J C ℚ) (A : Matrix V J ℚ) {H R : ℕ}
    (hH : 1 ≤ H) (hR : 1 ≤ R)
    (hB : ∀ i j, RationalHeightLE (B i j) H) (hA : ∀ v j, RationalHeightLE (A v j) R) :
    IsZLattice ℝ (latticeSection (standardEuclideanLattice J)
      (euclideanSubspace (VectorPolynomial.jointRationalSpace B A))) := by
  obtain ⟨P, hP, hW⟩ := VectorPolynomial.exists_jointRationalSpace_generators B A hH hR hB hA
  exact rationalRangeLattice_full P _ hW hP

end Erdos3

end

section

namespace Erdos3

open Module Submodule BohrLattice.MinkowskiSecondBox
open scoped BigOperators

theorem exists_short_projected_integer_basis {J : Type*} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)] :
    let n := finrank ℝ Wᗮ
    ∃ b : Basis (Fin n) ℝ Wᗮ,
      span ℤ (Set.range b) = projectedIntegerLattice W ∧
      (∏ i, ‖b i‖) ≤ (n : ℝ) ^ n * minkowskiSecondConstant n *
        ZLattice.covolume (projectedIntegerLattice W) ∧
      ∀ i, ‖b i‖ ≤ (n : ℝ) * n.factorial * minkowskiSecondConstant n := by
  simpa only [mul_one] using exists_short_euclidean_lattice_basis
    (projectedIntegerLattice W) (stdOrthonormalBasis ℝ Wᗮ) (projectedIntegerGenerator W)
    (projectedIntegerGenerator_span W) (projectedIntegerGenerator_mem W)
    (projectedIntegerGenerator_norm_le W)

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped Matrix

variable {D I J : Type*} [Fintype D] [Fintype I] [Fintype J]

noncomputable def standardLatticeIntegerLift (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W) :
    (J → ℤ) →ₗ[ℤ] standardEuclideanLattice D :=
  latticeIntegerLift (standardEuclideanLattice D) W
    (integerBasisOfReal (projectedIntegerLattice W) bP hP)

theorem standardLatticeIntegerLift_projection (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W) (z : J → ℤ) :
    Wᗮ.orthogonalProjectionOnto (standardLatticeIntegerLift W bP hP z).val =
      bP.equivFun.symm (fun j => (z j : ℝ)) := by
  have h := latticeIntegerLift_projection (standardEuclideanLattice D) W
    (integerBasisOfReal (projectedIntegerLattice W) bP hP) z
  exact h.trans (integerBasisOfReal_synthesis (projectedIntegerLattice W) bP hP z)

noncomputable def standardLatticeCoordinates (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W) :
    (D → ℤ) ≃ₗ[ℤ] (J ⊕ I → ℤ) :=
  (standardEuclideanLinearEquiv D).trans
    ((latticeSignedCoordinates (standardEuclideanLattice D) W bW
      (integerBasisOfReal (projectedIntegerLattice W) bP hP)).trans
      (LinearEquiv.sumArrowLequivProdArrow J I ℤ ℤ).symm)

theorem standardLatticeCoordinates_reconstruction (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W) (β : D → ℤ) :
    (standardEuclideanPoint D β).val +
        (standardLatticeIntegerLift W bP hP
          (fun j => standardLatticeCoordinates W bW bP hP β (Sum.inl j))).val =
      (bW.equivFun.symm (fun i => standardLatticeCoordinates W bW bP hP β (Sum.inr i))).val.val := by
  rw [← standardEuclideanLinearEquiv_eq_point]
  exact latticeSignedCoordinates_reconstruction (standardEuclideanLattice D) W bW
    (integerBasisOfReal (projectedIntegerLattice W) bP hP) (standardEuclideanLinearEquiv D β)

theorem standardLatticeCoordinates_projection (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W) (β : D → ℤ) :
    Wᗮ.orthogonalProjectionOnto (standardEuclideanPoint D β).val =
      -bP.equivFun.symm (fun j => (standardLatticeCoordinates W bW bP hP β (Sum.inl j) : ℝ)) := by
  have h := congrArg Wᗮ.orthogonalProjectionOnto
    (standardLatticeCoordinates_reconstruction W bW bP hP β)
  rw [map_add, standardLatticeIntegerLift_projection,
    W.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (bW.equivFun.symm (fun i => standardLatticeCoordinates W bW bP hP β (Sum.inr i))).val.property] at h
  exact eq_neg_of_add_eq_zero_left h

theorem standardLatticeCoordinates_residue [DecidableEq D]
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W)
    (M : ℕ) [NeZero M] :
    ∃ A : Matrix (J ⊕ I) D ℤ,
      (∀ i j, 0 ≤ A i j ∧ A i j < M) ∧
      ∀ β, integerResidueMap (J ⊕ I) M (standardLatticeCoordinates W bW bP hP β) =
        integerResidueMatrix A M *ᵥ integerResidueMap D M β :=
  exists_bounded_integerMap_residue_matrix (standardLatticeCoordinates W bW bP hP).toLinearMap M

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.WeightedSliceFamilyLaw
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem complexMean_pi_transport {n : ℕ} {X Y Z : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (p : ∀ i, FiniteProbabilityWeights (X i)) (q : ∀ i, FiniteProbabilityWeights (Y i))
    (F : ∀ i, X i → Z i) (G : ∀ i, Y i → Z i)
    (h : ∀ i (f : Z i → ℂ), (p i).complexMean (fun x => f (F i x)) =
      (q i).complexMean (fun y => f (G i y))) (f : (∀ i, Z i) → ℂ) :
    (pi p).complexMean (fun x => f (fun i => F i (x i))) =
      (pi q).complexMean (fun y => f (fun i => G i (y i))) := by
  induction n with
  | zero =>
      rw [complexMean_empty_tuple, complexMean_empty_tuple]
      congr 1
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      rw [complexMean_pi_fin_cons, complexMean_pi_fin_cons]
      simp only [dependent_fin_cons_map]
      calc
        _ = (p 0).complexMean (fun a => (pi (fun i : Fin n => q i.succ)).complexMean
            (fun y => f (Fin.cons (F 0 a) (fun i => G i.succ (y i))))) := by
          congr 1
          funext a
          exact ih (fun i => p i.succ) (fun i => q i.succ)
            (fun i => F i.succ) (fun i => G i.succ) (fun i => h i.succ) (fun z => f (Fin.cons (F 0 a) z))
        _ = _ := h 0 (fun z => (pi (fun i : Fin n => q i.succ)).complexMean
          (fun y => f (Fin.cons z (fun i => G i.succ (y i)))))

theorem mean_pi_transport {n : ℕ} {X Y Z : Fin n → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (p : ∀ i, FiniteProbabilityWeights (X i)) (q : ∀ i, FiniteProbabilityWeights (Y i))
    (F : ∀ i, X i → Z i) (G : ∀ i, Y i → Z i)
    (h : ∀ i (f : Z i → ℂ), (p i).complexMean (fun x => f (F i x)) =
      (q i).complexMean (fun y => f (G i y))) (f : (∀ i, Z i) → ℝ) :
    (pi p).mean (fun x => f (fun i => F i (x i))) =
      (pi q).mean (fun y => f (fun i => G i (y i))) := by
  have he := congrArg Complex.re (complexMean_pi_transport p q F G h (fun z => (f z : ℂ)))
  simpa only [complexMean_re, Complex.ofReal_re] using he

theorem complexMean_pi_transport_fintype {I : Type*} [Fintype I] [DecidableEq I]
    {X Y Z : I → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (p : ∀ i, FiniteProbabilityWeights (X i)) (q : ∀ i, FiniteProbabilityWeights (Y i))
    (F : ∀ i, X i → Z i) (G : ∀ i, Y i → Z i)
    (h : ∀ i (f : Z i → ℂ), (p i).complexMean (fun x => f (F i x)) =
      (q i).complexMean (fun y => f (G i y))) (f : (∀ i, Z i) → ℂ) :
    (pi p).complexMean (fun x => f (fun i => F i (x i))) =
      (pi q).complexMean (fun y => f (fun i => G i (y i))) := by
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let f' : (∀ j, Z (e j)) → ℂ := fun z => f ((Equiv.piCongrLeft Z e) z)
  have hp := productComplexMean_reindex p e
    (fun x => f' (fun j => F (e j) (x j)))
  have hq := productComplexMean_reindex q e
    (fun x => f' (fun j => G (e j) (x j)))
  have ht := complexMean_pi_transport (fun j => p (e j)) (fun j => q (e j))
    (fun j => F (e j)) (fun j => G (e j)) (fun j => h (e j)) f'
  have hcomp (z : ∀ i, Z i) : f' (fun j => z (e j)) = f z := by
    change f ((Equiv.piCongrLeft Z e) ((Equiv.piCongrLeft Z e).symm z)) = f z
    rw [Equiv.apply_symm_apply]
  calc
    _ = (pi p).complexMean (fun x => f' (fun j => F (e j) (x (e j)))) := by
      congr 1
      funext x
      exact (hcomp (fun i => F i (x i))).symm
    _ = (pi q).complexMean (fun x => f' (fun j => G (e j) (x (e j)))) :=
      hp.trans (ht.trans hq.symm)
    _ = _ := by
      congr 1
      funext x
      exact hcomp (fun i => G i (x i))

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

theorem finiteImageMass_eq_of_complexMean {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Z]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) (F : X → Z) (G : Y → Z)
    (h : ∀ f : Z → ℂ, p.complexMean (fun x => f (F x)) = q.complexMean (fun y => f (G y))) (z : Z) :
    finiteImageMass p F z = finiteImageMass q G z := by
  have he := congrArg Complex.re (h (fun t => if t = z then 1 else 0))
  simpa only [FiniteProbabilityWeights.complexMean_re, apply_ite, Complex.one_re, Complex.zero_re,
    finiteImageMass] using he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def zeroScalarCubeIntervalEquiv (α : Type*) [Fintype α]
    [DecidableEq α] [IsEmpty α] (L : ℕ) :
    ↥(integerScalarCubeSet α L) ≃ ↥(Finset.Ico (0 : ℤ) (L : ℤ)) where
  toFun x := by
    have h0 := ((mem_integerScalarCubeSet L x.val).mp x.property) ∅
    simp only [integerScalarCubeValue, Finset.sum_empty, add_zero] at h0
    exact ⟨x.val none, Finset.mem_Ico.mpr h0⟩
  invFun z := by
    have hz := Finset.mem_Ico.mp z.property
    let x : IntegerScalarCubeBox α L := fun _ =>
      ⟨z.val, Finset.mem_Ico.mpr ⟨by omega, hz.2⟩⟩
    refine ⟨x, (mem_integerScalarCubeSet L x).mpr ?_⟩
    intro t
    have ht : t = ∅ := Subsingleton.elim _ _
    simpa only [ht, integerScalarCubeValue, Finset.sum_empty, add_zero] using hz
  left_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    cases i with
    | none => rfl
    | some a => exact isEmptyElim a
  right_inv z := by apply Subtype.ext; rfl

theorem integerScalarCubeWeights_zero_mean (α : Type*) [Fintype α]
    [DecidableEq α] [IsEmpty α] (L : ℕ) (hL : 0 < L) (f : ℤ → ℝ) :
    (integerScalarCubeWeights α L hL).mean (fun x => f (x none : ℤ)) =
      (intervalUniformWeights 0 (L : ℤ) (by exact_mod_cast hL)).mean
        (fun x => f x.val) := by
  rw [integerScalarCubeWeights_mean, intervalUniformWeights_mean]
  exact Fintype.expect_equiv (zeroScalarCubeIntervalEquiv α L) _ _ (fun _ => rfl)

theorem integerScalarCubeWeights_zero_complexMean (α : Type*) [Fintype α]
    [DecidableEq α] [IsEmpty α] (L : ℕ) (hL : 0 < L) (f : ℤ → ℂ) :
    (integerScalarCubeWeights α L hL).complexMean (fun x => f (x none : ℤ)) =
      (intervalUniformWeights 0 (L : ℤ) (by exact_mod_cast hL)).complexMean
        (fun x => f x.val) := by
  apply Complex.ext
  · simpa only [FiniteProbabilityWeights.complexMean_re] using
      integerScalarCubeWeights_zero_mean α L hL (fun x => (f x).re)
  · simpa only [FiniteProbabilityWeights.complexMean_im] using
      integerScalarCubeWeights_zero_mean α L hL (fun x => (f x).im)

variable {D α : Type*} [Fintype D] [DecidableEq D]
variable [Fintype α] [DecidableEq α] [IsEmpty α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)

omit [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] in

theorem principalTupleIntegers_zero (y : PrincipalIntegerTuples B h α L)
    (a : JointBlockParameter B h α) :
    principalTupleIntegers y a = (y ⟨a.1, a.2.1, a.2.2.1⟩ none : ℤ) := by
  unfold principalTupleIntegers
  have ha : a.2.2.2 = none := by
    cases ha : a.2.2.2 with
    | none => rfl
    | some x => exact isEmptyElim x
  rw [ha]

theorem principalTupleWeights_zero_complexMean (f : (PrincipalTupleIndex B h → ℤ) → ℂ) :
    (principalTupleWeights (α := α) B h L hL).complexMean
      (fun y => f (fun j => (y j none : ℤ))) =
      (integerBoxUniformWeights (fun _ => 0) (fun j => (L j : ℤ))
        (fun j => by exact_mod_cast hL j)).complexMean
        (fun y => f (fun j => (y j : ℤ))) := by
  exact FiniteProbabilityWeights.complexMean_pi_transport_fintype
    (fun j => integerScalarCubeWeights α (L j) (hL j))
    (fun j => intervalUniformWeights 0 (L j : ℤ) (by exact_mod_cast hL j))
    (fun _ x => (x none : ℤ)) (fun _ x => (x : ℤ))
    (fun j g => integerScalarCubeWeights_zero_complexMean α (L j) (hL j) g) f

theorem principalTupleWeights_zero_mean (f : (PrincipalTupleIndex B h → ℤ) → ℝ) :
    (principalTupleWeights (α := α) B h L hL).mean
      (fun y => f (fun j => (y j none : ℤ))) =
      (integerBoxUniformWeights (fun _ => 0) (fun j => (L j : ℤ))
        (fun j => by exact_mod_cast hL j)).mean
        (fun y => f (fun j => (y j : ℤ))) := by
  have he := congrArg Complex.re
    (principalTupleWeights_zero_complexMean (α := α) B h L hL (fun z => (f z : ℂ)))
  simpa only [FiniteProbabilityWeights.complexMean_re, Complex.ofReal_re] using he

theorem principalTupleWeights_zero_law :
    (principalTupleWeights (α := α) B h L hL).toPMF.map
      (fun y => fun j => (y j none : ℤ)) =
      (integerBoxUniformWeights (fun _ => 0) (fun j => (L j : ℤ))
        (fun j => by exact_mod_cast hL j)).toPMF.map
        (fun y => fun j => (y j : ℤ)) := by
  ext z
  apply ENNReal.ofReal_toReal (PMF.apply_ne_top _ _) |>.symm.trans
  apply Eq.trans _ (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))
  congr 1
  rw [FiniteProbabilityWeights.toPMF_map_toReal,
    FiniteProbabilityWeights.toPMF_map_toReal]
  exact principalTupleWeights_zero_mean (α := α) B h L hL
    (fun y => @ite ℝ (y = z) (Classical.propDecidable _) 1 0)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem progressionSupportedCube_nonempty (q m H : ℕ) (c : ℤ) (hL : 0 < m * H) (hm : 0 < m) :
    Nonempty (SupportedCube q (integerProgressionSupport c (m : ℤ) H : Set ℤ)) := by
  have hc : c ∈ integerProgressionSupport c (m : ℤ) H := by
    apply (mem_integerProgressionSupport_iff c m H hm c).mpr
    refine ⟨le_rfl, ?_, rfl⟩
    have hL' : (0 : ℤ) < (m * H : ℕ) := by exact_mod_cast hL
    omega
  refine ⟨⟨(fun _ => 0, c), fun ω => ?_⟩⟩
  simpa only [cubeShift, ite_self, Finset.sum_const_zero, add_zero, Finset.mem_coe] using hc

noncomputable def uniformProgressionCubeWeights (q m H : ℕ) (c : ℤ) (hL : 0 < m * H) (hm : 0 < m) :
    FiniteProbabilityWeights (SupportedCube q (integerProgressionSupport c (m : ℤ) H : Set ℤ)) := by
  letI := progressionSupportedCube_nonempty q m H c hL hm
  exact FiniteProbabilityWeights.uniform _

theorem uniformProgressionCubeWeights_complexMean (q m H : ℕ) (c : ℤ) (hL : 0 < m * H) (hm : 0 < m)
    (F : SupportedCube q (integerProgressionSupport c (m : ℤ) H : Set ℤ) → ℂ) :
    (uniformProgressionCubeWeights q m H c hL hm).complexMean F = 𝔼 x, F x := by
  let := progressionSupportedCube_nonempty q m H c hL hm
  exact FiniteProbabilityWeights.uniform_complexMean F

theorem progressionCubeFamily_complexMean {g : ℕ} (q : ℕ) (m H : Fin g → ℕ) (c : Fin g → ℤ)
    (hL : ∀ j, 0 < m j * H j) (hm : ∀ j, 0 < m j) (hsize : ∀ j, (q + 1) * m j ≤ m j * H j)
    (F : (Fin g → Option (Fin q) → ℤ) → ℂ) :
    (FiniteProbabilityWeights.pi (fun j =>
      (normalizedProgressionCubeSource q (m j) (H j) (c j) (hL j) (hm j) (hsize j)).source)).complexMean
        (fun x => F (fun j => affineIntegerCubeCoordinates (cubeRootOffset (c j)) (fun _ => 1)
          (fun i => (x j i : ℤ)))) =
    (FiniteProbabilityWeights.pi (fun j =>
      uniformProgressionCubeWeights q (m j) (H j) (c j) (hL j) (hm j))).complexMean
        (fun x => F (fun j => supportedCubeCoordinates (x j).val)) := by
  refine FiniteProbabilityWeights.complexMean_pi_transport
    (fun j => (normalizedProgressionCubeSource q (m j) (H j) (c j) (hL j) (hm j) (hsize j)).source)
    (fun j => uniformProgressionCubeWeights q (m j) (H j) (c j) (hL j) (hm j))
    (fun j x => affineIntegerCubeCoordinates (cubeRootOffset (c j)) (fun _ => 1) (fun i => (x i : ℤ)))
    (fun _ x => supportedCubeCoordinates x.val) ?_ F
  intro j f
  rw [uniformProgressionCubeWeights_complexMean]
  exact normalizedProgressionCubeSource_complexMean q (m j) (H j) (c j) (hL j) (hm j) (hsize j) f

theorem progressionCubeBlocks_complexMean {b g : ℕ} (q : ℕ)
    (m H : Fin b → Fin g → ℕ) (c : Fin b → Fin g → ℤ)
    (hL : ∀ a j, 0 < m a j * H a j) (hm : ∀ a j, 0 < m a j)
    (hsize : ∀ a j, (q + 1) * m a j ≤ m a j * H a j)
    (F : (Fin b → Fin g → Option (Fin q) → ℤ) → ℂ) :
    (FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi (fun j =>
      (normalizedProgressionCubeSource q (m a j) (H a j) (c a j) (hL a j) (hm a j) (hsize a j)).source))).complexMean
        (fun x => F (fun a j => affineIntegerCubeCoordinates (cubeRootOffset (c a j)) (fun _ => 1)
          (fun i => (x a j i : ℤ)))) =
    (FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi (fun j =>
      uniformProgressionCubeWeights q (m a j) (H a j) (c a j) (hL a j) (hm a j)))).complexMean
        (fun x => F (fun a j => supportedCubeCoordinates (x a j).val)) := by
  refine FiniteProbabilityWeights.complexMean_pi_transport
    (fun a => FiniteProbabilityWeights.pi (fun j =>
      (normalizedProgressionCubeSource q (m a j) (H a j) (c a j) (hL a j) (hm a j) (hsize a j)).source))
    (fun a => FiniteProbabilityWeights.pi (fun j =>
      uniformProgressionCubeWeights q (m a j) (H a j) (c a j) (hL a j) (hm a j)))
    (fun a x j => affineIntegerCubeCoordinates (cubeRootOffset (c a j)) (fun _ => 1) (fun i => (x j i : ℤ)))
    (fun _ x j => supportedCubeCoordinates (x j).val) ?_ F
  intro a f
  exact progressionCubeFamily_complexMean q (m a) (H a) (c a) (hL a) (hm a) (hsize a) f

theorem progressionCubeBlocks_imageMass {b g : ℕ} {Z : Type*} [DecidableEq Z] (q : ℕ)
    (m H : Fin b → Fin g → ℕ) (c : Fin b → Fin g → ℤ)
    (hL : ∀ a j, 0 < m a j * H a j) (hm : ∀ a j, 0 < m a j)
    (hsize : ∀ a j, (q + 1) * m a j ≤ m a j * H a j)
    (Y : (Fin b → Fin g → Option (Fin q) → ℤ) → Z) (z : Z) :
    finiteImageMass
      (FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi (fun j =>
        (normalizedProgressionCubeSource q (m a j) (H a j) (c a j) (hL a j) (hm a j) (hsize a j)).source)))
      (fun x => Y (fun a j => affineIntegerCubeCoordinates (cubeRootOffset (c a j)) (fun _ => 1)
        (fun i => (x a j i : ℤ)))) z =
    finiteImageMass
      (FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi (fun j =>
        uniformProgressionCubeWeights q (m a j) (H a j) (c a j) (hL a j) (hm a j))))
      (fun x => Y (fun a j => supportedCubeCoordinates (x a j).val)) z := by
  apply finiteImageMass_eq_of_complexMean
  intro f
  exact progressionCubeBlocks_complexMean q m H c hL hm hsize (fun x => f (Y x))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem weightedSliceFamily_complexMean {g q : ℕ}
    (s : Fin g → NormalizedScalarCubeSource (Fin q)) (root : Fin g → ℤ)
    (F : (Fin g → Option (Fin q) → ℤ) → ℂ) :
    (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
        (fun x => F (fun j => shiftScalarCube (root j) (fun i => (x j i : ℤ)))) =
      (FiniteProbabilityWeights.pi (fun j => (s j).sliceWeights (root j))).complexMean
        (fun x => F (fun j => supportedCubeCoordinates (x j).val.val)) := by
  exact FiniteProbabilityWeights.complexMean_pi_transport
    (fun j => (s j).source) (fun j => (s j).sliceWeights (root j))
    (fun j x => shiftScalarCube (root j) (fun i => (x i : ℤ)))
    (fun _ x => supportedCubeCoordinates x.val.val)
    (fun j f => (s j).source_slice_complexMean (root j) f) F

theorem weightedSliceBlocks_complexMean {b g q : ℕ}
    (s : Fin b → Fin g → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin g → ℤ)
    (F : (Fin b → Fin g → Option (Fin q) → ℤ) → ℂ) :
    (FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi (fun j => (s a j).source))).complexMean
        (fun x => F (fun a j => shiftScalarCube (root a j) (fun i => (x a j i : ℤ)))) =
      (FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi
        (fun j => (s a j).sliceWeights (root a j)))).complexMean
        (fun x => F (fun a j => supportedCubeCoordinates (x a j).val.val)) := by
  exact FiniteProbabilityWeights.complexMean_pi_transport
    (fun a => FiniteProbabilityWeights.pi (fun j => (s a j).source))
    (fun a => FiniteProbabilityWeights.pi (fun j => (s a j).sliceWeights (root a j)))
    (fun a x j => shiftScalarCube (root a j) (fun i => (x j i : ℤ)))
    (fun _ x j => supportedCubeCoordinates (x j).val.val)
    (fun a f => weightedSliceFamily_complexMean (s a) (root a) f) F

noncomputable def moderateSliceWeights {g q : ℕ} (c : NormalizedScalarCubeSource Empty)
    (s : Fin g → NormalizedScalarCubeSource (Fin q)) (root : Fin g → ℤ) :
    FiniteProbabilityWeights (c.CoefficientDomain × (∀ j, (s j).SliceDomain (root j))) :=
  c.coefficientWeights.prod (FiniteProbabilityWeights.pi (fun j => (s j).sliceWeights (root j)))

theorem moderateSlice_complexMean {g q : ℕ} (c : NormalizedScalarCubeSource Empty)
    (s : Fin g → NormalizedScalarCubeSource (Fin q)) (root : Fin g → ℤ)
    (F : (ℤ × (Fin g → Option (Fin q) → ℤ)) → ℂ) :
    (c.source.prod (FiniteProbabilityWeights.pi (fun j => (s j).source))).complexMean
        (fun x => F ((x.1 none : ℤ), fun j => shiftScalarCube (root j) (fun i => (x.2 j i : ℤ)))) =
      (moderateSliceWeights c s root).complexMean
        (fun x => F ((x.1 : ℤ), fun j => supportedCubeCoordinates (x.2 j).val.val)) := by
  rw [moderateSliceWeights, FiniteProbabilityWeights.complexMean_prod, FiniteProbabilityWeights.complexMean_prod]
  calc
    _ = c.source.complexMean (fun z =>
        (FiniteProbabilityWeights.pi (fun j => (s j).sliceWeights (root j))).complexMean
          (fun y => F ((z none : ℤ), fun j => supportedCubeCoordinates (y j).val.val))) := by
      congr 1
      funext z
      exact weightedSliceFamily_complexMean s root (fun y => F ((z none : ℤ), y))
    _ = _ := c.source_coefficient_complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (s j).sliceWeights (root j))).complexMean
        (fun y => F (z, fun j => supportedCubeCoordinates (y j).val.val)))

theorem moderateSliceBlocks_complexMean {b g q : ℕ} (c : Fin b → NormalizedScalarCubeSource Empty)
    (s : Fin b → Fin g → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin g → ℤ)
    (F : (Fin b → ℤ × (Fin g → Option (Fin q) → ℤ)) → ℂ) :
    (FiniteProbabilityWeights.pi (fun a => (c a).source.prod
      (FiniteProbabilityWeights.pi (fun j => (s a j).source)))).complexMean
        (fun x => F (fun a => ((x a).1 none, fun j => shiftScalarCube (root a j) (fun i => ((x a).2 j i : ℤ))))) =
      (FiniteProbabilityWeights.pi (fun a => moderateSliceWeights (c a) (s a) (root a))).complexMean
        (fun x => F (fun a => (((x a).1 : ℤ), fun j => supportedCubeCoordinates ((x a).2 j).val.val))) := by
  exact FiniteProbabilityWeights.complexMean_pi_transport
    (fun a => (c a).source.prod (FiniteProbabilityWeights.pi (fun j => (s a j).source)))
    (fun a => moderateSliceWeights (c a) (s a) (root a))
    (fun a x => ((x.1 none : ℤ), fun j => shiftScalarCube (root a j) (fun i => (x.2 j i : ℤ))))
    (fun _ x => ((x.1 : ℤ), fun j => supportedCubeCoordinates (x.2 j).val.val))
    (fun a f => moderateSlice_complexMean (c a) (s a) (root a) f) F

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AffineUniformSpectrum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem affine_weightedCube_uniform_spectrum {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℝ) (v : B → Fin (n + 1) → Option I → ℕ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U) (hlen : ∀ b j, L ≤ (s b j).length)
    (hv : ∀ b j i, 0 < v b j i) (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (M t : ℕ) (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ∏ j, ((s b j).length : ℝ) ≤ V) :
    let ζ := uniformBlockRetainedBias n J.card t U V W ε
    let S := uniformBlockSpectrumCover J M n U V L ζ
    spectrumTail S (fun k => ‖∏ b, affineWeightedCubeGridCoefficient (s b) (u b) (v b) M J k‖) ≤ ε ∧
      (∑ k, ‖∏ b, affineWeightedCubeGridCoefficient (s b) (u b) (v b) M J k‖) ≤
        uniformSpectrumAbsoluteCap n J.card t U V W := by
  let c b := affineWeightedCubeGridCoefficient (s b) (u b) (v b) M J
  have hminor : ∀ δ, 0 < δ → δ ≤ 1 → majorArcLengthConstant n U / δ ^ majorArcLengthExponent n ≤ L →
      ∀ b k, k ∉ polynomialGridCover J M (majorArcCoverConstant n (Fintype.card J) U V)
        (majorArcCoverExponent n (Fintype.card J)) δ → ‖c b k‖ ≤ δ := by
    intro δ hδ hδ1 hlength b k hk
    apply le_of_lt (lt_of_not_ge (fun hh => hk ?_))
    simpa only [Fintype.card_coe] using affineWeightedCubeGridCoefficient_mem_cover (s b) A hA (h b)
      hV hδ hδ1 (fun j => hlength.trans (hlen b j)) (u b) (v b) (hv b) (hstride b)
      hM (hscale b) J hJ k hh
  have hB' : uniformSpectrumBlockCount n (Fintype.card J) t ≤ Fintype.card B := by simpa only [Fintype.card_coe] using hB
  have hsize' : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t := by simpa only [Fintype.card_coe] using hsize
  obtain ⟨hζ, hζ1, hacc⟩ := uniformBlockRetainedBias_spec n (Fintype.card J) t hU hW hε
  constructor
  · simpa only [c, Fintype.card_coe] using uniformBlockSpectrum_tail M n t c hU hV hW hL
      hζ hζ1 hε.le hB' hsize' hminor hacc
  · simpa only [c, Fintype.card_coe] using uniformBlockSpectrum_absolute_cap M n t c hU hV hW hL
      hB' hsize' (fun b k => affineWeightedCubeGridCoefficient_norm_le_one (s b) (u b) (v b) M J k) hminor

theorem affine_weightedModerate_uniform_spectrum {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (shift : B → ℝ) (stride : B → ℕ) (u : B → Fin n → Option I → ℝ) (v : B → Fin n → Option I → ℕ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε)
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U) (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hclen : ∀ b, L ≤ (c b).length) (hlen : ∀ b j, L ≤ (s b j).length)
    (ht : ∀ b, 0 < stride b) (hv : ∀ b j i, 0 < v b j i)
    (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (hcoeff : ∀ b, ((stride b * (c b).modulus none : ℕ) : ℝ) ≤ U)
    (M t : ℕ) (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ((((stride b * (c b).modulus none : ℕ) : ℝ) * (c b).length) *
      ∏ j, ((s b j).length : ℝ)) ≤ V) :
    let ζ := uniformBlockRetainedBias n J.card t U V W ε
    let S := uniformBlockSpectrumCover J M n U V L ζ
    spectrumTail S (fun k => ‖∏ b, affineWeightedModerateGridCoefficient (c b) (s b) (shift b) (stride b) (u b) (v b) M J k‖) ≤ ε ∧
      (∑ k, ‖∏ b, affineWeightedModerateGridCoefficient (c b) (s b) (shift b) (stride b) (u b) (v b) M J k‖) ≤
        uniformSpectrumAbsoluteCap n J.card t U V W := by
  let f b := affineWeightedModerateGridCoefficient (c b) (s b) (shift b) (stride b) (u b) (v b) M J
  have hminor : ∀ δ, 0 < δ → δ ≤ 1 → majorArcLengthConstant n U / δ ^ majorArcLengthExponent n ≤ L →
      ∀ b k, k ∉ polynomialGridCover J M (majorArcCoverConstant n (Fintype.card J) U V)
        (majorArcCoverExponent n (Fintype.card J)) δ → ‖f b k‖ ≤ δ := by
    intro δ hδ hδ1 hlength b k hk
    apply le_of_lt (lt_of_not_ge (fun hh => hk ?_))
    simpa only [Fintype.card_coe] using affineWeightedModerateGridCoefficient_mem_cover (c b) (s b) A hA
      (hc b) (h b) hV hδ hδ1 (hlength.trans (hclen b)) (fun j => hlength.trans (hlen b j))
      (shift b) (stride b) (ht b) (u b) (v b) (hv b) (hstride b) (hcoeff b) hM (hscale b) J hJ k hh
  have hB' : uniformSpectrumBlockCount n (Fintype.card J) t ≤ Fintype.card B := by simpa only [Fintype.card_coe] using hB
  have hsize' : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t := by simpa only [Fintype.card_coe] using hsize
  obtain ⟨hζ, hζ1, hacc⟩ := uniformBlockRetainedBias_spec n (Fintype.card J) t hU hW hε
  constructor
  · simpa only [f, Fintype.card_coe] using uniformBlockSpectrum_tail M n t f hU hV hW hL
      hζ hζ1 hε.le hB' hsize' hminor hacc
  · simpa only [f, Fintype.card_coe] using uniformBlockSpectrum_absolute_cap M n t f hU hV hW hL hB' hsize'
      (fun b k => affineWeightedModerateGridCoefficient_norm_le_one (c b) (s b) (shift b) (stride b) (u b) (v b) M J k) hminor

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteWeightedExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def jointRetainedExpansion {D : Type*} [Fintype D] [DecidableEq D]
    {A Z : D → Type*} (S : ∀ d, Finset (A d)) (c : ∀ d, A d → ℂ)
    (ψ : ∀ d, A d → Z d → ℂ) (z : ∀ d, Z d) : ℂ :=
  ∑ a : ∀ d, S d, (∏ d, c d (a d)) * ∏ d, ψ d (a d) (z d)

theorem jointRetainedExpansion_eq_product {D : Type*} [Fintype D] [DecidableEq D]
    {A Z : D → Type*} (S : ∀ d, Finset (A d)) (c : ∀ d, A d → ℂ)
    (ψ : ∀ d, A d → Z d → ℂ) (z : ∀ d, Z d) :
    jointRetainedExpansion S c ψ z = ∏ d, ∑ a ∈ S d, c d a * ψ d a (z d) := by
  rw [jointRetainedExpansion, ← finiteTensorExpansion
    (fun d (a : S d) => c d a) (fun d (a : S d) z => ψ d a z) z]
  apply Finset.prod_congr rfl
  intro d _
  exact Finset.sum_coe_sort (S d) (fun a => c d a * ψ d a (z d))

theorem jointRetainedExpansion_count {D : Type*} [Fintype D] [DecidableEq D]
    {A : D → Type*} (S : ∀ d, Finset (A d)) :
    Fintype.card (∀ d, S d) = ∏ d, (S d).card := by
  simp only [Fintype.card_pi, Fintype.card_coe]

theorem jointRetainedExpansion_coefficient_mass {D : Type*} [Fintype D] [DecidableEq D]
    {A : D → Type*} (S : ∀ d, Finset (A d)) (c : ∀ d, A d → ℂ) :
    (∑ a : ∀ d, S d, ‖∏ d, c d (a d)‖) = ∏ d, ∑ a ∈ S d, ‖c d a‖ := by
  rw [finiteTensorCoefficientMass (fun d (a : S d) => c d a)]
  apply Finset.prod_congr rfl
  intro d _
  exact Finset.sum_coe_sort (S d) (fun a => ‖c d a‖)

theorem jointRetainedExpansion_mass_bound {D : Type*} [Fintype D] [DecidableEq D]
    {A : D → Type*} (S : ∀ d, Finset (A d)) (c : ∀ d, A d → ℂ) {C : ℝ}
    (hC : ∀ d, (∑ a ∈ S d, ‖c d a‖) ≤ C) :
    (∑ a : ∀ d, S d, ‖∏ d, c d (a d)‖) ≤ C ^ Fintype.card D := by
  rw [jointRetainedExpansion_coefficient_mass]
  calc
    _ ≤ ∏ _d : D, C := Finset.prod_le_prod₀ (fun d _ => Finset.sum_nonneg (fun a _ => norm_nonneg _))
      (fun d _ => hC d)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]

theorem retainedExpansion_norm_bound {A Z : Type*} (S : Finset A) (c : A → ℂ)
    (ψ : A → Z → ℂ) (z : Z) {C : ℝ} (hc : (∑ a ∈ S, ‖c a‖) ≤ C)
    (hψ : ∀ a ∈ S, ‖ψ a z‖ ≤ 1) : ‖∑ a ∈ S, c a * ψ a z‖ ≤ C := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ hc
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hψ a ha)

theorem joint_retained_integer_approximation {D : Type*} [Fintype D] [DecidableEq D]
    {X J A : D → Type*} [∀ d, Fintype (X d)] [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → J d → ℤ)
    (H : D → ℝ) (K : D → ℕ) (hK : ∀ d, 0 < K d) (hH : ∀ d, 0 ≤ H d)
    (center z : ∀ d, J d → ℤ)
    (hY : ∀ d x, (p d).weight x ≠ 0 → ∀ j, |(Y d x j : ℝ) - center d j| ≤ H d * K d)
    (hz : ∀ d, centeredFundamentalBox (commonSupportRadius H) (K d) (center d) (z d))
    (S : ∀ d, Finset (A d)) (c : ∀ d, A d → ℂ) (ψ : ∀ d, A d → (J d → ℤ) → ℂ)
    {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε)
    (hcap : ∀ d, ‖(integerGridDensity (p d) (Y d) (K d)
      ((2 * commonSupportRadius H + 1) * K d) (z d) : ℂ)‖ ≤ C)
    (hc : ∀ d, (∑ a ∈ S d, ‖c d a‖) ≤ C) (hψ : ∀ d a, a ∈ S d → ‖ψ d a (z d)‖ ≤ 1)
    (herror : ∀ d, ‖(integerGridDensity (p d) (Y d) (K d)
      ((2 * commonSupportRadius H + 1) * K d) (z d) : ℂ) -
        ∑ a ∈ S d, c d a * ψ d a (z d)‖ ≤ jointGridAxisTolerance (Fintype.card D) C ε) :
    ‖(((∏ d, (K d : ℝ) ^ Fintype.card (J d)) *
      finiteImageMass (FiniteProbabilityWeights.pi p) (fun x d => Y d (x d)) z : ℝ) : ℂ) -
        jointRetainedExpansion S c ψ z‖ ≤ ε := by
  rw [jointRetainedExpansion_eq_product]
  exact joint_integer_density_approximation p Y H K hK hH center z hY hz
    (fun d => ∑ a ∈ S d, c d a * ψ d a (z d)) hC hε hcap
    (fun d => retainedExpansion_norm_bound (S d) (c d) (ψ d) (z d) (hc d) (hψ d)) herror

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_weighted_mixture_sub_le {R : Type*} [Fintype R]
    (w : R → ℝ) (a b : R → ℂ) (ε : R → ℝ) (hw : ∀ r, 0 ≤ w r)
    (he : ∀ r, ‖a r - b r‖ ≤ ε r) :
    ‖(∑ r, (w r : ℂ) * a r) - (∑ r, (w r : ℂ) * b r)‖ ≤ ∑ r, w r * ε r := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw r)]
  exact mul_le_mul_of_nonneg_left (he r) (hw r)

theorem norm_weighted_mixture_sub_le_uniform {R : Type*} [Fintype R]
    (w : R → ℝ) (a b : R → ℂ) {ε : ℝ} (hw : ∀ r, 0 ≤ w r)
    (hmass : ∑ r, w r ≤ 1) (hε : 0 ≤ ε) (he : ∀ r, ‖a r - b r‖ ≤ ε) :
    ‖(∑ r, (w r : ℂ) * a r) - (∑ r, (w r : ℂ) * b r)‖ ≤ ε := by
  apply (norm_weighted_mixture_sub_le w a b (fun _ => ε) hw he).trans
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hε hmass

noncomputable def weightedMixtureExpansion {R Z : Type*} [Fintype R]
    {A : R → Type*} [∀ r, Fintype (A r)]
    (w : R → ℝ) (c : ∀ r, A r → ℂ) (ψ : ∀ r, A r → Z → ℂ) (z : Z) : ℂ :=
  ∑ t : Σ r, A r, ((w t.1 : ℂ) * c t.1 t.2) * ψ t.1 t.2 z

theorem weightedMixtureExpansion_eq_sum {R Z : Type*} [Fintype R]
    {A : R → Type*} [∀ r, Fintype (A r)]
    (w : R → ℝ) (c : ∀ r, A r → ℂ) (ψ : ∀ r, A r → Z → ℂ) (z : Z) :
    weightedMixtureExpansion w c ψ z = ∑ r, (w r : ℂ) * ∑ a, c r a * ψ r a z := by
  simp only [weightedMixtureExpansion, Fintype.sum_sigma, Finset.mul_sum, mul_assoc]

theorem weightedMixtureExpansion_coefficient_mass {R : Type*} [Fintype R]
    {A : R → Type*} [∀ r, Fintype (A r)]
    (w : R → ℝ) (c : ∀ r, A r → ℂ) (hw : ∀ r, 0 ≤ w r) :
    (∑ t : Σ r, A r, ‖(w t.1 : ℂ) * c t.1 t.2‖) = ∑ r, w r * ∑ a, ‖c r a‖ := by
  simp only [Fintype.sum_sigma, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw _), Finset.mul_sum]

theorem weightedMixtureExpansion_mass_le {R : Type*} [Fintype R]
    {A : R → Type*} [∀ r, Fintype (A r)]
    (w : R → ℝ) (c : ∀ r, A r → ℂ) (hw : ∀ r, 0 ≤ w r)
    (hmass : ∑ r, w r ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ r, (∑ a, ‖c r a‖) ≤ C) :
    (∑ t : Σ r, A r, ‖(w t.1 : ℂ) * c t.1 t.2‖) ≤ C := by
  rw [weightedMixtureExpansion_coefficient_mass w c hw]
  calc
    _ ≤ ∑ r, w r * C := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hc r) (hw r))
    _ = (∑ r, w r) * C := (Finset.sum_mul _ _ _).symm
    _ ≤ C := mul_le_of_le_one_left hC hmass

theorem weightedMixtureExpansion_card_le {R : Type*} [Fintype R]
    (A : R → Type*) [∀ r, Fintype (A r)] (B : R → ℝ)
    (hB : ∀ r, (Fintype.card (A r) : ℝ) ≤ B r) :
    (Fintype.card (Σ r, A r) : ℝ) ≤ ∑ r, B r := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  exact Finset.sum_le_sum (fun r _ => hB r)

theorem weightedMixtureExpansion_approximation {R Z : Type*} [Fintype R]
    {A : R → Type*} [∀ r, Fintype (A r)]
    (w : R → ℝ) (c : ∀ r, A r → ℂ) (ψ : ∀ r, A r → Z → ℂ)
    (f : R → Z → ℂ) (z : Z) {ε : ℝ} (hw : ∀ r, 0 ≤ w r)
    (hmass : ∑ r, w r ≤ 1) (hε : 0 ≤ ε)
    (he : ∀ r, ‖f r z - ∑ a, c r a * ψ r a z‖ ≤ ε) :
    ‖(∑ r, (w r : ℂ) * f r z) - weightedMixtureExpansion w c ψ z‖ ≤ ε := by
  rw [weightedMixtureExpansion_eq_sum]
  exact norm_weighted_mixture_sub_le_uniform w (fun r => f r z)
    (fun r => ∑ a, c r a * ψ r a z) hw hmass hε he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedCubePlateau
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

instance blockTorusFactor_neZero (q h b : ℕ) (A : ℝ) : NeZero (blockTorusFactor q h b A) :=
  ⟨(blockTorusFactor_pos q h b A).ne'⟩

theorem exists_scaled_grid_minimum {J : Type*} [Fintype J] [Nonempty J]
    (length : J → ℕ) (hpos : ∀ j, 0 < length j) {K R : ℕ} {E : ℝ} (p d : ℕ)
    (hpower : ∀ j, (K : ℝ) ≤ E * (length j : ℝ) ^ p) :
    ∃ m : ℕ, 0 < m ∧ (∀ j, m ≤ length j) ∧
      ((R * K : ℕ) : ℝ) ^ d ≤ ((R : ℝ) * E) ^ d * (m : ℝ) ^ (p * d) := by
  obtain ⟨m, hm, hmin, hKm⟩ := exists_minimum_side_power length hpos hpower
  refine ⟨m, hm, hmin, ?_⟩
  exact grid_size_power_bound (Nat.cast_nonneg R) (Nat.cast_nonneg (R * K))
    (by simp only [Nat.cast_mul, le_refl]) hKm

theorem weightedModerate_physical_volume_lower {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    {K D : ℝ} (hD : 0 ≤ D) (hlower : K ≤ D * ((c.length : ℝ) * ∏ j, ((s j).length : ℝ))) :
    K ≤ D * (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) := by
  have hm : (1 : ℝ) ≤ c.modulus none := by exact_mod_cast c.modulus_pos none
  apply hlower.trans
  apply mul_le_mul_of_nonneg_left _ hD
  have hp : 0 ≤ (c.length : ℝ) * ∏ j, ((s j).length : ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_right hm hp
  simpa only [one_mul, mul_assoc] using hh

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem weightedCube_side_powers {B I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I) {K D T : ℝ} (hD : 0 ≤ D)
    (hlower : ∀ b, K ≤ D * ∏ j, ((s b j).length : ℝ))
    (hbalance : ∀ b i j, ((s b i).length : ℝ) ≤ T * (s b j).length) :
    ∀ b j, K ≤ (D * T ^ (n + 1)) * ((s b j).length : ℝ) ^ (n + 1) := by
  intro b j
  simpa only [Fintype.card_fin] using balanced_product_side_power
    (fun i => ((s b i).length : ℝ)) hD (fun i => Nat.cast_nonneg _) (hlower b) j
    (fun i => hbalance b i j)

theorem moderate_sliced_side_powers {A L K T x c : ℝ} {C D h : ℕ}
    (hA : 1 ≤ A) (hL : 1 ≤ L) (hD : 0 < D) (hh : 0 < h)
    (hscale : K ≤ L ^ C) (hrange : L ≤ A ^ D) (hcoefficient : A ^ h ≤ K / L ^ h)
    (hx : L ≤ T * x) (hc : K / L ^ h ≤ T * c) :
    K ≤ T ^ (D * C) * x ^ (D * C) ∧ K ≤ T ^ (D * C) * c ^ (D * C) := by
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  have hA0 : 0 ≤ A := le_trans (by norm_num) hA
  have hcoef0 : 0 ≤ K / L ^ h := (pow_nonneg hA0 h).trans hcoefficient
  have hpower : C ≤ D * C := by nlinarith
  have hvec : K ≤ L ^ (D * C) := hscale.trans (pow_le_pow_right₀ hL hpower)
  have hcoef := moderate_coefficient_side_power hA hL0 hh hscale hrange hcoefficient
  constructor
  · simpa only [one_mul] using side_power_after_width_loss
      (by norm_num : (0 : ℝ) ≤ 1) hL0 (by simpa only [one_mul] using hvec) hx
  · simpa only [one_mul] using side_power_after_width_loss
      (by norm_num : (0 : ℝ) ≤ 1) hcoef0 (by simpa only [one_mul] using hcoef) hc

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

theorem blockJetScaleBound_buffer_le_double (q h b : ℕ) (hb : 0 < b) :
    blockJetScaleBound q h b 1 + 1 / 4 ≤ blockJetScaleBound q h b 2 := by
  have hn : 1 ≤ b * 2 ^ h * (q + 1) ^ h := Nat.succ_le_of_lt (by positivity)
  have hr : (1 : ℝ) ≤ (b : ℝ) * 2 ^ h * ((q + 1 : ℕ) : ℝ) ^ h := by exact_mod_cast hn
  unfold blockJetScaleBound
  linarith only [hr]

variable {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
variable {n K M : ℕ} [NeZero M]
variable (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)

noncomputable def weightedCubePlateauApproximation (K : ℕ) (H : ℝ)
    (rows : Finset (Finset I)) (shift z : rows → ℤ) (F : Finset (rows → Fin M)) : ℂ :=
  (normalizedSupportPlateau H (fun t => ((z t : ℝ) - shift t) / K) : ℂ) *
    weightedCubeGridApproximation s K M rows shift z F

omit [NeZero M] in
theorem weightedCubePMF_zero_off_scaled_support [DecidableEq B]
    {V : ℝ} (hV : 0 ≤ V)
    (hvol : ∀ b, (∏ v, ((s b v).length : ℝ)) ≤ V * K)
    (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n + 1)
    (shift z : rows → ℤ) (μ : PMF (rows → ℤ))
    (hμ : (weightedCubeIntegerSource s).toPMF.map (weightedCubeIntegerJetSum s rows shift) = μ)
    (hz : ¬∀ t, |(z t : ℝ) - shift t| ≤
      blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) V * K) : μ z = 0 := by
  rw [← hμ]
  apply pmf_map_zero_off_range
  rintro ⟨x, hx⟩
  apply hz
  intro t
  rw [← hx]
  exact weightedCubeIntegerJetSum_scale_bound s hV (Nat.cast_nonneg K)
    hvol rows hrows shift x t

theorem weightedCubePlateauApproximation_error [DecidableEq B]
    {V : ℝ} (hV : 0 ≤ V) (hK : 0 < K)
    (hvol : ∀ b, (∏ v, ((s b v).length : ℝ)) ≤ V * K)
    (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n + 1)
    (shift z : rows → ℤ) (μ : PMF (rows → ℤ))
    (hμ : (weightedCubeIntegerSource s).toPMF.map (weightedCubeIntegerJetSum s rows shift) = μ)
    (F : Finset (rows → Fin M)) {ε : ℝ} (hε : 0 ≤ ε)
    (he : (∀ t, |(z t : ℝ) - shift t| ≤
        (blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) V + 1 / 4) * K) →
      ‖(((K : ℝ) ^ rows.card * (μ z).toReal : ℝ) : ℂ) -
        weightedCubeGridApproximation s K M rows shift z F‖ ≤ ε) :
    ‖(((K : ℝ) ^ rows.card * (μ z).toReal : ℝ) : ℂ) -
      weightedCubePlateauApproximation s K
        (blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) V) rows shift z F‖ ≤ ε := by
  let H := blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) V
  let χ := normalizedSupportPlateau H (fun t => ((z t : ℝ) - shift t) / K)
  let v : ℂ := ((K : ℝ) ^ rows.card * (μ z).toReal : ℝ)
  have hχ := normalizedSupportPlateau_range H (fun t => ((z t : ℝ) - shift t) / K)
  have hfix : (χ : ℂ) * v = v := by
    by_cases hz : ∀ t, |(z t : ℝ) - shift t| ≤ H * K
    · have hχ1 : χ = 1 := normalizedSupportPlateau_grid_one
        (blockJetScaleBound_nonneg _ _ _ hV) hK shift z hz
      simp only [hχ1, Complex.ofReal_one, one_mul]
    · have hzero := weightedCubePMF_zero_off_scaled_support s hV hvol rows hrows shift z μ hμ hz
      simp only [v, hzero, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
  change ‖v - (χ : ℂ) * weightedCubeGridApproximation s K M rows shift z F‖ ≤ ε
  by_cases hχ0 : χ = 0
  · have hv : v = 0 := by simpa only [hχ0, Complex.ofReal_zero, zero_mul] using hfix.symm
    simpa only [hv, hχ0, Complex.ofReal_zero, zero_mul, sub_self, norm_zero] using hε
  · have hv := he (normalizedSupportPlateau_grid_support hK shift z hχ0)
    calc
      _ = ‖(χ : ℂ) * (v - weightedCubeGridApproximation s K M rows shift z F)‖ := by
        rw [mul_sub, hfix]
      _ = χ * ‖v - weightedCubeGridApproximation s K M rows shift z F‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hχ.1]
      _ ≤ 1 * ε := mul_le_mul hχ.2 hv (norm_nonneg _) zero_le_one
      _ = ε := one_mul ε

theorem weightedCubePlateauApproximation_norm_le (H : ℝ)
    (rows : Finset (Finset I)) (shift z : rows → ℤ) (F : Finset (rows → Fin M)) {C : ℝ}
    (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1)
    (hcap : (∑ k, ‖∏ b, weightedCubeGridCoefficient (s b) M rows k‖) ≤ C) :
    ‖weightedCubePlateauApproximation s K H rows shift z F‖ ≤ C := by
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  have hsum : ‖∑ k ∈ F, (∏ b, weightedCubeGridCoefficient (s b) M rows k) *
      (rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z))‖ ≤ C := by
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, norm_star, rectangularGridCharacter_norm, mul_one]
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans hcap
  have hχ := normalizedSupportPlateau_range H (fun t => ((z t : ℝ) - shift t) / K)
  unfold weightedCubePlateauApproximation weightedCubeGridApproximation
  rw [norm_mul, norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg hχ.1]
  exact (mul_le_mul hχ.2 (mul_le_mul hscale hsum (norm_nonneg _) zero_le_one)
    (by positivity) zero_le_one).trans_eq (by simp)

theorem weightedCubePlateauApproximation_split
    (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I)) (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K) :
    weightedCubePlateauApproximation s K H rows shift z F =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, weightedCubeGridCoefficient (s b) M rows k) *
          (rationalGridPhase (D k) (a k) (integerGridResidue (D k) (shift - z)) *
            plateauFourierMode H (fun t => -ω k t) (fun t => ((z t : ℝ) - shift t) / K)) := by
  unfold weightedCubePlateauApproximation weightedCubeGridApproximation
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← plateau_grid_character_split H hK k (a k) (ω k) (hfreq k hk) shift z]
  ring

theorem weightedCubePlateauMixture_expansion
    {T : Type*} [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : PMF T) (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I))
    (shift : T → rows → ℤ) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K) :
    (∫ v, weightedCubePlateauApproximation s K H rows (shift v) z F ∂p.toMeasure) =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, weightedCubeGridCoefficient (s b) M rows k) *
          (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
            plateauModeMixture p H (D k) K (a k) (ω k) shift (fun t => (z t : ℝ) / K)) := by
  simp_rw [weightedCubePlateauApproximation_split s hK H rows _ z F D a ω hfreq]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, plateauModeMixture_grid_factor]
  · intro k _
    apply Integrable.const_mul
    apply pmf_integrable_of_norm_le p _ (B := 1)
    intro v
    rw [norm_mul, rationalGridPhase_norm, one_mul]
    exact plateauFourierMode_norm _ _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearLiftSheetCompatibility
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

theorem latticeSheetQuotient_eq_of_lift {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) (W : Submodule ℝ E) (z : orthogonalLatticeImage Λ Wᗮ)
    (ell : Λ) (hell : Wᗮ.orthogonalProjectionOnto ell.val = z.val) (u : W) :
    latticeSheetQuotient Λ W z u =
      QuotientAddGroup.mk (u - W.orthogonalProjectionOnto ell.val) := by
  have hz : Wᗮ.orthogonalProjectionOnto (ell.val - (projectedLatticeLift Λ W z).val) = 0 := by
    rw [map_sub, hell, projectedLatticeLift_projection, sub_self]
  have hs := W.starProjection_add_starProjection_orthogonal
    (ell.val - (projectedLatticeLift Λ W z).val)
  change (W.orthogonalProjectionOnto (ell.val - (projectedLatticeLift Λ W z).val)).val +
    (Wᗮ.orthogonalProjectionOnto (ell.val - (projectedLatticeLift Λ W z).val)).val = _ at hs
  rw [hz, Submodule.coe_zero, add_zero, map_sub, Submodule.coe_sub] at hs
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change ((u - projectedLatticeShift Λ W z) - (u - W.orthogonalProjectionOnto ell.val)).val ∈ Λ
  have he : ((u - projectedLatticeShift Λ W z) - (u - W.orthogonalProjectionOnto ell.val)).val =
      ell.val - (projectedLatticeLift Λ W z).val := by
    change u.val - (W.orthogonalProjectionOnto (projectedLatticeLift Λ W z).val).val -
      (u.val - (W.orthogonalProjectionOnto ell.val).val) = _
    calc
      _ = (W.orthogonalProjectionOnto ell.val).val -
          (W.orthogonalProjectionOnto (projectedLatticeLift Λ W z).val).val := by abel
      _ = _ := hs
  rw [he]
  exact Λ.sub_mem ell.property (projectedLatticeLift Λ W z).property

theorem standardLatticeIntegerLift_sheet {D J : Type*} [Fintype D] [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (bP : Basis J ℝ Wᗮ)
    (hP : span ℤ (Set.range bP) = projectedIntegerLattice W) (z : J → ℤ) (u : W) :
    latticeSheetQuotient (standardEuclideanLattice D) W
      (latticeBasisEquiv (projectedIntegerLattice W) bP hP z) u =
      QuotientAddGroup.mk (u - W.orthogonalProjectionOnto (standardLatticeIntegerLift W bP hP z).val) := by
  apply latticeSheetQuotient_eq_of_lift
  exact (standardLatticeIntegerLift_projection W bP hP z).trans
    (latticeBasisEquiv_synthesis (projectedIntegerLattice W) bP hP z).symm

theorem standardLatticeCoordinates_transverse_of_projection {D I J : Type*}
    [Fintype D] [Fintype I] [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    (bW : Basis I ℤ (latticeSection (standardEuclideanLattice D) W))
    (bP : Basis J ℝ Wᗮ) (hP : span ℤ (Set.range bP) = projectedIntegerLattice W)
    (β : D → ℤ) (z : J → ℤ)
    (hβ : Wᗮ.orthogonalProjectionOnto (standardEuclideanPoint D β).val =
      -bP.equivFun.symm (fun j => (z j : ℝ))) :
    (fun j => standardLatticeCoordinates W bW bP hP β (Sum.inl j)) = z := by
  have h := (standardLatticeCoordinates_projection W bW bP hP β).symm.trans hβ
  have hs := neg_injective h
  funext j
  have he := congrArg (fun x => bP.equivFun x j) hs
  simp only [LinearEquiv.apply_symm_apply] at he
  exact Int.cast_injective (α := ℝ) he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedSmallLiftHaar
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module

theorem smallLift_haar_formula {J : Type*} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)]
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice J) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {Ω : Set (EuclideanSpace ℝ J)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox J) :
    μ (latticeSmallLiftRegion (standardEuclideanLattice J) W Ω) =
      (∑' z : orthogonalLatticeImage (standardEuclideanLattice J) Wᗮ,
        volume {u : W | latticeSheetPoint W z.val u ∈ Ω}) /
          ENNReal.ofReal (ZLattice.covolume (latticeSection (standardEuclideanLattice J) W)) := by
  rw [latticeSmallLiftRegion_eq_sheets]
  apply lattice_sheet_haar_formula (standardEuclideanLattice J) W
    (Free.chooseBasis ℤ (latticeSection (standardEuclideanLattice J) W)) μ hΩm
  intro x hx y hy hxy
  exact standardLatticeSmallBox_separates J (hΩ hx) (hΩ hy) hxy

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped ENNReal

theorem smallLiftRegion_measurable {J : Type*} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    {Ω : Set (EuclideanSpace ℝ J)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox J) :
    MeasurableSet (latticeSmallLiftRegion (standardEuclideanLattice J) W Ω) := by
  let : Countable (orthogonalLatticeImage (standardEuclideanLattice J) Wᗮ) :=
    (orthogonalLatticeProjection_surjective (standardEuclideanLattice J) Wᗮ).countable
  let : DiscreteTopology (latticeSection (standardEuclideanLattice J) W).toAddSubgroup :=
    latticeSection_discrete (standardEuclideanLattice J) W
  let : IsClosed ((latticeSection (standardEuclideanLattice J) W).toAddSubgroup : Set W) :=
    AddSubgroup.isClosed_of_discreteTopology
  rw [latticeSmallLiftRegion_eq_sheets]
  apply MeasurableSet.iUnion
  intro z
  have hm : MeasurableSet {u : W | latticeSheetPoint W z.val u ∈ Ω} :=
    hΩm.preimage (continuous_subtype_val.add continuous_const).measurable
  have hq : Continuous (latticeSheetQuotient (standardEuclideanLattice J) W z) :=
    continuous_quotient_mk'.comp (continuous_id.sub continuous_const)
  apply hm.image_of_continuousOn_injOn hq.continuousOn
  intro u hu v hv he
  exact (latticeSheetQuotient_injective_on_region (standardEuclideanLattice J) W
    (fun x hx y hy hxy => standardLatticeSmallBox_separates J (hΩ hx) (hΩ hy) hxy)
    hu hv he).2

theorem normalized_smallLift_haar_formula {J : Type*} {n : ℕ} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice J) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {Ω : Set (EuclideanSpace ℝ J)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox J) :
    μ (latticeSmallLiftRegion (standardEuclideanLattice J) W Ω) =
      (∑' z : Fin n → ℤ, volume {u : W |
        (normalizedOrthogonalChart W b).symm
          (u, fun i => (z i : ℝ) / (basisAxisScale b i : ℝ)) ∈ Ω}) /
        ENNReal.ofReal (ZLattice.covolume (latticeSection (standardEuclideanLattice J) W)) := by
  have h := smallLift_haar_formula W μ hΩm hΩ
  have hs := normalizedLatticeSheet_tsum_volume W (projectedIntegerLattice W) b hb Ω
  change (∑' z : orthogonalLatticeImage (standardEuclideanLattice J) Wᗮ,
    volume {u : W | latticeSheetPoint W z.val u ∈ Ω}) = _ at hs
  rw [hs] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedSliceIntegerImage
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def integerGridApproximation {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (K M : ℕ) [NeZero M]
    (S : Finset (J → Fin M)) (z : J → ℤ) : ℂ :=
  ((K : ℂ) / M) ^ Fintype.card J * ∑ k ∈ S, integerGridCoefficient p Y M k * star (rectangularGridCharacter M k z)

theorem affine_weightedCube_grid_density {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U) (hlen : ∀ b j, L ≤ (s b j).length)
    (hv : ∀ b j i, 0 < v b j i) (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (K M t : ℕ) [NeZero M] (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t) (hscale : ∀ b, (M : ℝ) / ∏ j, ((s b j).length : ℝ) ≤ V) :
    let ζ := uniformBlockRetainedBias n J.card t U V W ε
    let S := uniformBlockSpectrumCover J M n U V L ζ
    ∀ shift z, ‖(integerGridDensity (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s u v J shift)
      K M z : ℂ) - integerGridApproximation (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s u v J shift)
        K M S z‖ ≤ ((K : ℝ) / M) ^ J.card * ε := by
  dsimp only
  have ht := (affine_weightedCube_uniform_spectrum s (fun b j i => (u b j i : ℝ)) v A hA hU hV hW hL hε
    h hlen hv hstride M t (Nat.pos_of_ne_zero (NeZero.ne M)) J hJ hB hsize hscale).1
  intro shift z
  have he := integerGridDensity_truncation (weightedCubeIntegerSource s)
    (affineWeightedCubeIntegerSum s u v J shift) K M
      (uniformBlockSpectrumCover J M n U V L (uniformBlockRetainedBias n J.card t U V W ε)) z
  have htail : spectrumTail (uniformBlockSpectrumCover J M n U V L
      (uniformBlockRetainedBias n J.card t U V W ε))
      (fun k => ‖integerGridCoefficient (weightedCubeIntegerSource s)
        (affineWeightedCubeIntegerSum s u v J shift) M k‖) ≤ ε := by
    simpa only [affineWeightedCubeIntegerSum_coefficient, norm_mul, rectangularGridCharacter_norm, one_mul] using ht
  simpa only [integerGridApproximation, Fintype.card_coe] using
    he.trans (mul_le_mul_of_nonneg_left htail (by positivity))

theorem affine_weightedModerate_grid_density {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (stride : B → ℕ) (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε)
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U) (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hclen : ∀ b, L ≤ (c b).length) (hlen : ∀ b j, L ≤ (s b j).length)
    (ht : ∀ b, 0 < stride b) (hv : ∀ b j i, 0 < v b j i)
    (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (hcoeff : ∀ b, ((stride b * (c b).modulus none : ℕ) : ℝ) ≤ U)
    (K M t : ℕ) [NeZero M] (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ((((stride b * (c b).modulus none : ℕ) : ℝ) * (c b).length) *
      ∏ j, ((s b j).length : ℝ)) ≤ V) :
    let ζ := uniformBlockRetainedBias n J.card t U V W ε
    let S := uniformBlockSpectrumCover J M n U V L ζ
    ∀ shift z, ‖(integerGridDensity (weightedModerateIntegerProductSource c s)
      (affineWeightedModerateIntegerSum c s offset stride u v J shift) K M z : ℂ) -
        integerGridApproximation (weightedModerateIntegerProductSource c s)
          (affineWeightedModerateIntegerSum c s offset stride u v J shift) K M S z‖ ≤ ((K : ℝ) / M) ^ J.card * ε := by
  dsimp only
  have htail := (affine_weightedModerate_uniform_spectrum c s (fun b => (offset b : ℝ)) stride
    (fun b j i => (u b j i : ℝ)) v A hA hU hV hW hL hε hc h hclen hlen ht hv hstride hcoeff M t
    (Nat.pos_of_ne_zero (NeZero.ne M)) J hJ hB hsize hscale).1
  intro shift z
  have he := integerGridDensity_truncation (weightedModerateIntegerProductSource c s)
    (affineWeightedModerateIntegerSum c s offset stride u v J shift) K M
      (uniformBlockSpectrumCover J M n U V L (uniformBlockRetainedBias n J.card t U V W ε)) z
  have hb : spectrumTail (uniformBlockSpectrumCover J M n U V L
      (uniformBlockRetainedBias n J.card t U V W ε))
      (fun k => ‖integerGridCoefficient (weightedModerateIntegerProductSource c s)
        (affineWeightedModerateIntegerSum c s offset stride u v J shift) M k‖) ≤ ε := by
    simpa only [affineWeightedModerateIntegerSum_coefficient, norm_mul, rectangularGridCharacter_norm, one_mul] using htail
  simpa only [integerGridApproximation, Fintype.card_coe] using
    he.trans (mul_le_mul_of_nonneg_left hb (by positivity))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical

variable {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {n K M : ℕ} [NeZero M]
variable (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
variable (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)

noncomputable def affineCubePlateauApproximation (K : ℕ) (H : ℝ)
    (rows : Finset (Finset I)) (shift z : rows → ℤ) (F : Finset (rows → Fin M)) : ℂ :=
  (normalizedSupportPlateau H (fun t => ((z t : ℝ) - shift t) / K) : ℂ) *
    integerGridApproximation (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s u v rows shift) K M F z

theorem affineCubePlateauApproximation_split
    (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I)) (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K) :
    affineCubePlateauApproximation s u v K H rows shift z F =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, affineWeightedCubeGridCoefficient (s b) (fun j i => (u b j i : ℝ)) (v b) M rows k) *
          (rationalGridPhase (D k) (a k) (integerGridResidue (D k) (shift - z)) *
            plateauFourierMode H (fun t => -ω k t) (fun t => ((z t : ℝ) - shift t) / K)) := by
  unfold affineCubePlateauApproximation integerGridApproximation
  simp only [Fintype.card_coe, affineWeightedCubeIntegerSum_coefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← plateau_grid_character_split H hK k (a k) (ω k) (hfreq k hk) shift z]
  ring

theorem affineCubePlateauMixture_expansion
    {T : Type*} [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (p : PMF T) (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I))
    (shift : T → rows → ℤ) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K) :
    (∫ zeta, affineCubePlateauApproximation s u v K H rows (shift zeta) z F ∂p.toMeasure) =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, affineWeightedCubeGridCoefficient (s b) (fun j i => (u b j i : ℝ)) (v b) M rows k) *
          (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
            plateauModeMixture p H (D k) K (a k) (ω k) shift (fun t => (z t : ℝ) / K)) := by
  simp_rw [affineCubePlateauApproximation_split s u v hK H rows _ z F D a ω hfreq]
  rw [integral_const_mul, integral_finsetSum]
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul, plateauModeMixture_grid_factor]
  · intro k _
    apply Integrable.const_mul
    apply pmf_integrable_of_norm_le p _ (B := 1)
    intro zeta
    rw [norm_mul, rationalGridPhase_norm, one_mul]
    exact plateauFourierMode_norm _ _ _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem affine_weightedCube_fundamental_approximation {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] {n K Q : ℕ} [NeZero K]
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U) (hlen : ∀ b j, L ≤ (s b j).length)
    (hv : ∀ b j i, 0 < v b j i) (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (t : ℕ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hQ : ∀ S : J, affineWeightedCubeJetBound s u v S ≤ (Q : ℤ) * K)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (((2 * Q + 1) * K : ℕ) : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (((2 * Q + 1) * K : ℕ) : ℝ) / ∏ j, ((s b j).length : ℝ) ≤ V) :
    let ζ := uniformBlockRetainedBias n J.card t U V W ε
    let S := uniformBlockSpectrumCover J ((2 * Q + 1) * K) n U V L ζ
    ∀ center z : J → ℤ, centeredFundamentalBox Q K center z →
      ‖(((K : ℝ) ^ J.card * finiteImageMass (weightedCubeIntegerSource s)
        (affineWeightedCubeIntegerSum s u v J center) z : ℝ) : ℂ) -
          integerGridApproximation (weightedCubeIntegerSource s)
            (affineWeightedCubeIntegerSum s u v J center) K ((2 * Q + 1) * K) S z‖ ≤ ε := by
  dsimp only
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hd := affine_weightedCube_grid_density s u v A hA hU hV hW hL hε h hlen hv hstride
    K ((2 * Q + 1) * K) t J hJ hB hsize hscale
  intro center z hz
  have he : integerGridDensity (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s u v J center)
      K ((2 * Q + 1) * K) z = (K : ℝ) ^ J.card * finiteImageMass (weightedCubeIntegerSource s)
        (affineWeightedCubeIntegerSum s u v J center) z := by
    unfold integerGridDensity
    rw [affineWeightedCube_mass_on_fundamental_box s u v hK J hQ center z hz, Fintype.card_coe]
  have ht := hd center z
  rw [he] at ht
  apply ht.trans
  have hf := mul_le_mul_of_nonneg_right (grid_scale_factor_le_one (2 * Q + 1) K J.card (by omega) hK) hε.le
  simpa only [Nat.cast_mul, one_mul] using hf

theorem affine_weightedModerate_fundamental_approximation {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] {n K Q : ℕ} [NeZero K]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (stride : B → ℕ) (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε)
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U) (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hclen : ∀ b, L ≤ (c b).length) (hlen : ∀ b j, L ≤ (s b j).length)
    (ht : ∀ b, 0 < stride b) (hv : ∀ b j i, 0 < v b j i)
    (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (hcoeff : ∀ b, ((stride b * (c b).modulus none : ℕ) : ℝ) ≤ U)
    (t : ℕ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hQ : ∀ S : J, affineWeightedModerateJetBound c s offset stride u v S ≤ (Q : ℤ) * K)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (((2 * Q + 1) * K : ℕ) : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (((2 * Q + 1) * K : ℕ) : ℝ) /
      ((((stride b * (c b).modulus none : ℕ) : ℝ) * (c b).length) * ∏ j, ((s b j).length : ℝ)) ≤ V) :
    let ζ := uniformBlockRetainedBias n J.card t U V W ε
    let S := uniformBlockSpectrumCover J ((2 * Q + 1) * K) n U V L ζ
    ∀ center z : J → ℤ, centeredFundamentalBox Q K center z →
      ‖(((K : ℝ) ^ J.card * finiteImageMass (weightedModerateIntegerProductSource c s)
        (affineWeightedModerateIntegerSum c s offset stride u v J center) z : ℝ) : ℂ) -
          integerGridApproximation (weightedModerateIntegerProductSource c s)
            (affineWeightedModerateIntegerSum c s offset stride u v J center)
              K ((2 * Q + 1) * K) S z‖ ≤ ε := by
  dsimp only
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hd := affine_weightedModerate_grid_density c s offset stride u v A hA hU hV hW hL hε
    hc h hclen hlen ht hv hstride hcoeff K ((2 * Q + 1) * K) t J hJ hB hsize hscale
  intro center z hz
  have he : integerGridDensity (weightedModerateIntegerProductSource c s)
      (affineWeightedModerateIntegerSum c s offset stride u v J center) K ((2 * Q + 1) * K) z =
        (K : ℝ) ^ J.card * finiteImageMass (weightedModerateIntegerProductSource c s)
          (affineWeightedModerateIntegerSum c s offset stride u v J center) z := by
    unfold integerGridDensity
    rw [affineWeightedModerate_mass_on_fundamental_box c s offset stride u v hK J hQ center z hz,
      Fintype.card_coe]
  have he' := hd center z
  rw [he] at he'
  apply he'.trans
  have hf := mul_le_mul_of_nonneg_right (grid_scale_factor_le_one (2 * Q + 1) K J.card (by omega) hK) hε.le
  simpa only [Nat.cast_mul, one_mul] using hf

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def integerRetainedCoefficient {X J : Type*} [Fintype X] [Fintype J]
    [DecidableEq J] (p : FiniteProbabilityWeights X) (Y : X → J → ℤ)
    (K M : ℕ) [NeZero M] (k : J → Fin M) : ℂ :=
  ((K : ℂ) / M) ^ Fintype.card J * integerGridCoefficient p Y M k

theorem integerRetainedCoefficient_norm {X J : Type*} [Fintype X] [Fintype J]
    [DecidableEq J] (p : FiniteProbabilityWeights X) (Y : X → J → ℤ)
    (K M : ℕ) [NeZero M] (k : J → Fin M) :
    ‖integerRetainedCoefficient p Y K M k‖ =
      ((K : ℝ) / M) ^ Fintype.card J * ‖integerGridCoefficient p Y M k‖ := by
  simp only [integerRetainedCoefficient, norm_mul, norm_pow, norm_div, Complex.norm_natCast]

theorem integerGridApproximation_eq_sum {X J : Type*} [Fintype X] [Fintype J]
    [DecidableEq J] (p : FiniteProbabilityWeights X) (Y : X → J → ℤ)
    (K M : ℕ) [NeZero M] (S : Finset (J → Fin M)) (z : J → ℤ) :
    integerGridApproximation p Y K M S z =
      ∑ k ∈ S, integerRetainedCoefficient p Y K M k * star (rectangularGridCharacter M k z) := by
  simp only [integerGridApproximation, integerRetainedCoefficient, Finset.mul_sum, mul_assoc]

theorem integerRetainedCoefficient_mass {X J : Type*} [Fintype X] [Fintype J]
    [DecidableEq J] (p : FiniteProbabilityWeights X) (Y : X → J → ℤ)
    (K M : ℕ) [NeZero M] (S : Finset (J → Fin M)) {C : ℝ}
    (hC : (∑ k, ‖integerGridCoefficient p Y M k‖) ≤ C) :
    (∑ k ∈ S, ‖integerRetainedCoefficient p Y K M k‖) ≤ ((K : ℝ) / M) ^ Fintype.card J * C := by
  classical
  simp only [integerRetainedCoefficient_norm, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Finset.sum_le_univ_sum_of_nonneg (s := S) (fun _ => norm_nonneg _)).trans hC

theorem integerRetainedCoefficient_mass_le {X J : Type*} [Fintype X] [Fintype J]
    [DecidableEq J] (p : FiniteProbabilityWeights X) (Y : X → J → ℤ)
    (K M : ℕ) [NeZero M] (S : Finset (J → Fin M)) {C : ℝ} (hKM : K ≤ M)
    (hC : (∑ k, ‖integerGridCoefficient p Y M k‖) ≤ C) :
    (∑ k ∈ S, ‖integerRetainedCoefficient p Y K M k‖) ≤ C := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hratio : (K : ℝ) / M ≤ 1 := (div_le_one hM).mpr (by exact_mod_cast hKM)
  have hpow : ((K : ℝ) / M) ^ Fintype.card J ≤ 1 := pow_le_one₀ (by positivity) hratio
  have hnonneg : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hC
  exact (integerRetainedCoefficient_mass p Y K M S hC).trans (mul_le_of_le_one_left hnonneg hpow)

theorem integerGridApproximation_norm_le {X J : Type*} [Fintype X] [Fintype J]
    [DecidableEq J] (p : FiniteProbabilityWeights X) (Y : X → J → ℤ)
    (K M : ℕ) [NeZero M] (S : Finset (J → Fin M)) (z : J → ℤ) {C : ℝ} (hKM : K ≤ M)
    (hC : (∑ k, ‖integerGridCoefficient p Y M k‖) ≤ C) :
    ‖integerGridApproximation p Y K M S z‖ ≤ C := by
  rw [integerGridApproximation_eq_sum]
  exact retainedExpansion_norm_bound S (integerRetainedCoefficient p Y K M)
    (fun k w => star (rectangularGridCharacter M k w)) z
    (integerRetainedCoefficient_mass_le p Y K M S hKM hC)
    (fun k _ => by rw [norm_star, rectangularGridCharacter_norm])

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def progressionCubeSources {b g : ℕ} (q : ℕ)
    (m H : Fin b → Fin g → ℕ) (c : Fin b → Fin g → ℤ)
    (hL : ∀ a j, 0 < m a j * H a j) (hm : ∀ a j, 0 < m a j)
    (hsize : ∀ a j, (q + 1) * m a j ≤ m a j * H a j) :
    Fin b → Fin g → NormalizedScalarCubeSource (Fin q) :=
  fun a j => normalizedProgressionCubeSource q (m a j) (H a j) (c a j) (hL a j) (hm a j) (hsize a j)

noncomputable def progressionCubeBlockWeights {b g : ℕ} (q : ℕ)
    (m H : Fin b → Fin g → ℕ) (c : Fin b → Fin g → ℤ)
    (hL : ∀ a j, 0 < m a j * H a j) (hm : ∀ a j, 0 < m a j) :
    FiniteProbabilityWeights (∀ a j, SupportedCube q (integerProgressionSupport (c a j) (m a j : ℤ) (H a j) : Set ℤ)) :=
  FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi (fun j =>
    uniformProgressionCubeWeights q (m a j) (H a j) (c a j) (hL a j) (hm a j)))

noncomputable def progressionCubeIntegerSum {b g : ℕ} (q : ℕ)
    (m H : Fin b → Fin g → ℕ) (c : Fin b → Fin g → ℤ)
    (J : Finset (Finset (Fin q))) (center : J → ℤ)
    (x : ∀ a j, SupportedCube q (integerProgressionSupport (c a j) (m a j : ℤ) (H a j) : Set ℤ)) : J → ℤ :=
  center + ∑ a, fun Z : J => integerBooleanBlockJet (fun j => supportedCubeCoordinates (x a j).val) Z

theorem progressionCubeIntegerSum_mass {b n : ℕ} (q : ℕ)
    (m H : Fin b → Fin (n + 1) → ℕ) (c : Fin b → Fin (n + 1) → ℤ)
    (hL : ∀ a j, 0 < m a j * H a j) (hm : ∀ a j, 0 < m a j)
    (hsize : ∀ a j, (q + 1) * m a j ≤ m a j * H a j)
    (J : Finset (Finset (Fin q))) (center z : J → ℤ) :
    finiteImageMass (weightedCubeIntegerSource (progressionCubeSources q m H c hL hm hsize))
      (affineWeightedCubeIntegerSum (progressionCubeSources q m H c hL hm hsize)
        (fun a j => cubeRootOffset (c a j)) (fun _ _ _ => 1) J center) z =
      finiteImageMass (progressionCubeBlockWeights q m H c hL hm) (progressionCubeIntegerSum q m H c J center) z := by
  exact progressionCubeBlocks_imageMass q m H c hL hm hsize
    (fun x => center + ∑ a, fun Z : J => integerBooleanBlockJet (x a) Z) z

theorem progressionCubeIntegerSum_coefficient {b n : ℕ} (q : ℕ)
    (m H : Fin b → Fin (n + 1) → ℕ) (c : Fin b → Fin (n + 1) → ℤ)
    (hL : ∀ a j, 0 < m a j * H a j) (hm : ∀ a j, 0 < m a j)
    (hsize : ∀ a j, (q + 1) * m a j ≤ m a j * H a j)
    (J : Finset (Finset (Fin q))) (center : J → ℤ) (M : ℕ) [NeZero M] (k : J → Fin M) :
    integerGridCoefficient (weightedCubeIntegerSource (progressionCubeSources q m H c hL hm hsize))
      (affineWeightedCubeIntegerSum (progressionCubeSources q m H c hL hm hsize)
        (fun a j => cubeRootOffset (c a j)) (fun _ _ _ => 1) J center) M k =
      integerGridCoefficient (progressionCubeBlockWeights q m H c hL hm)
        (progressionCubeIntegerSum q m H c J center) M k := by
  exact progressionCubeBlocks_complexMean q m H c hL hm hsize
    (fun x => rectangularGridCharacter M k (center + ∑ a, fun Z : J => integerBooleanBlockJet (x a) Z))

theorem progressionCubeIntegerSum_approximation {b n : ℕ} (q : ℕ)
    (m H : Fin b → Fin (n + 1) → ℕ) (c : Fin b → Fin (n + 1) → ℤ)
    (hL : ∀ a j, 0 < m a j * H a j) (hm : ∀ a j, 0 < m a j)
    (hsize : ∀ a j, (q + 1) * m a j ≤ m a j * H a j)
    (J : Finset (Finset (Fin q))) (center z : J → ℤ) (K M : ℕ) [NeZero M] (S : Finset (J → Fin M)) :
    integerGridApproximation (weightedCubeIntegerSource (progressionCubeSources q m H c hL hm hsize))
      (affineWeightedCubeIntegerSum (progressionCubeSources q m H c hL hm hsize)
        (fun a j => cubeRootOffset (c a j)) (fun _ _ _ => 1) J center) K M S z =
      integerGridApproximation (progressionCubeBlockWeights q m H c hL hm)
        (progressionCubeIntegerSum q m H c J center) K M S z := by
  unfold integerGridApproximation
  simp only [progressionCubeIntegerSum_coefficient]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def weightedSliceIntegerSource {b g q : ℕ}
    (s : Fin b → Fin g → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin g → ℤ) :
    FiniteProbabilityWeights (∀ a j, (s a j).SliceDomain (root a j)) :=
  FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi (fun j => (s a j).sliceWeights (root a j)))

noncomputable def weightedSliceIntegerSum {b g q : ℕ}
    (s : Fin b → Fin g → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin g → ℤ)
    (J : Finset (Finset (Fin q))) (center : J → ℤ) (x : ∀ a j, (s a j).SliceDomain (root a j)) : J → ℤ :=
  center + ∑ a, fun Z : J => integerBooleanBlockJet (fun j => supportedCubeCoordinates (x a j).val.val) Z

theorem weightedSliceIntegerSum_complexMean {b n q : ℕ}
    (s : Fin b → Fin (n + 1) → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin (n + 1) → ℤ)
    (J : Finset (Finset (Fin q))) (center : J → ℤ) (f : (J → ℤ) → ℂ) :
    (weightedCubeIntegerSource s).complexMean (fun x => f (affineWeightedCubeIntegerSum s
      (fun a j => cubeRootOffset (root a j)) (fun _ _ _ => 1) J center x)) =
      (weightedSliceIntegerSource s root).complexMean (fun x => f (weightedSliceIntegerSum s root J center x)) := by
  have he := weightedSliceBlocks_complexMean s root
    (fun x => f (center + ∑ a, fun Z : J => integerBooleanBlockJet (x a) Z))
  unfold weightedCubeIntegerSource affineWeightedCubeIntegerSum affineWeightedCubeIntegerBlock
    weightedSliceIntegerSource weightedSliceIntegerSum
  simpa only [affineIntegerCubeCoordinates_root] using he

theorem weightedSliceIntegerSum_mass {b n q : ℕ}
    (s : Fin b → Fin (n + 1) → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin (n + 1) → ℤ)
    (J : Finset (Finset (Fin q))) (center z : J → ℤ) :
    finiteImageMass (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s
      (fun a j => cubeRootOffset (root a j)) (fun _ _ _ => 1) J center) z =
      finiteImageMass (weightedSliceIntegerSource s root) (weightedSliceIntegerSum s root J center) z :=
  finiteImageMass_eq_of_complexMean _ _ _ _ (weightedSliceIntegerSum_complexMean s root J center) z

theorem weightedSliceIntegerSum_coefficient {b n q : ℕ}
    (s : Fin b → Fin (n + 1) → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin (n + 1) → ℤ)
    (J : Finset (Finset (Fin q))) (center : J → ℤ) (M : ℕ) [NeZero M] (k : J → Fin M) :
    integerGridCoefficient (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s
      (fun a j => cubeRootOffset (root a j)) (fun _ _ _ => 1) J center) M k =
      integerGridCoefficient (weightedSliceIntegerSource s root) (weightedSliceIntegerSum s root J center) M k :=
  weightedSliceIntegerSum_complexMean s root J center (rectangularGridCharacter M k)

theorem weightedSliceIntegerSum_approximation {b n q : ℕ}
    (s : Fin b → Fin (n + 1) → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin (n + 1) → ℤ)
    (J : Finset (Finset (Fin q))) (center z : J → ℤ) (K M : ℕ) [NeZero M] (S : Finset (J → Fin M)) :
    integerGridApproximation (weightedCubeIntegerSource s) (affineWeightedCubeIntegerSum s
      (fun a j => cubeRootOffset (root a j)) (fun _ _ _ => 1) J center) K M S z =
      integerGridApproximation (weightedSliceIntegerSource s root) (weightedSliceIntegerSum s root J center) K M S z := by
  unfold integerGridApproximation
  simp only [weightedSliceIntegerSum_coefficient]

noncomputable def moderateSliceIntegerSource {b g q : ℕ} (c : Fin b → NormalizedScalarCubeSource Empty)
    (s : Fin b → Fin g → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin g → ℤ) :
    FiniteProbabilityWeights (∀ a, (c a).CoefficientDomain × (∀ j, (s a j).SliceDomain (root a j))) :=
  FiniteProbabilityWeights.pi (fun a => moderateSliceWeights (c a) (s a) (root a))

noncomputable def moderateSliceIntegerSum {b g q : ℕ} (c : Fin b → NormalizedScalarCubeSource Empty)
    (s : Fin b → Fin g → NormalizedScalarCubeSource (Fin q)) (offset : Fin b → ℤ) (stride : Fin b → ℕ)
    (root : Fin b → Fin g → ℤ) (J : Finset (Finset (Fin q))) (center : J → ℤ)
    (x : ∀ a, (c a).CoefficientDomain × (∀ j, (s a j).SliceDomain (root a j))) : J → ℤ :=
  center + ∑ a, fun Z : J => (offset a + (stride a : ℤ) * (x a).1) *
    integerBooleanBlockJet (fun j => supportedCubeCoordinates ((x a).2 j).val.val) Z

theorem moderateSliceIntegerSum_complexMean {b n q : ℕ} (c : Fin b → NormalizedScalarCubeSource Empty)
    (s : Fin b → Fin n → NormalizedScalarCubeSource (Fin q)) (offset : Fin b → ℤ) (stride : Fin b → ℕ)
    (root : Fin b → Fin n → ℤ) (J : Finset (Finset (Fin q))) (center : J → ℤ) (f : (J → ℤ) → ℂ) :
    (weightedModerateIntegerProductSource c s).complexMean (fun x => f (affineWeightedModerateIntegerSum c s
      offset stride (fun a j => cubeRootOffset (root a j)) (fun _ _ _ => 1) J center x)) =
      (moderateSliceIntegerSource c s root).complexMean
        (fun x => f (moderateSliceIntegerSum c s offset stride root J center x)) := by
  have he := moderateSliceBlocks_complexMean c s root (fun x => f (center + ∑ a,
    fun Z : J => (offset a + (stride a : ℤ) * (x a).1) * integerBooleanBlockJet (x a).2 Z))
  unfold weightedModerateIntegerProductSource weightedModerateIntegerSource
    affineWeightedModerateIntegerSum affineWeightedModerateIntegerBlock moderateSliceIntegerSource moderateSliceIntegerSum
  simpa only [affineIntegerCubeCoordinates_root] using he

theorem moderateSliceIntegerSum_mass {b n q : ℕ} (c : Fin b → NormalizedScalarCubeSource Empty)
    (s : Fin b → Fin n → NormalizedScalarCubeSource (Fin q)) (offset : Fin b → ℤ) (stride : Fin b → ℕ)
    (root : Fin b → Fin n → ℤ) (J : Finset (Finset (Fin q))) (center z : J → ℤ) :
    finiteImageMass (weightedModerateIntegerProductSource c s) (affineWeightedModerateIntegerSum c s offset stride
      (fun a j => cubeRootOffset (root a j)) (fun _ _ _ => 1) J center) z =
      finiteImageMass (moderateSliceIntegerSource c s root) (moderateSliceIntegerSum c s offset stride root J center) z :=
  finiteImageMass_eq_of_complexMean _ _ _ _ (moderateSliceIntegerSum_complexMean c s offset stride root J center) z

theorem moderateSliceIntegerSum_coefficient {b n q : ℕ} (c : Fin b → NormalizedScalarCubeSource Empty)
    (s : Fin b → Fin n → NormalizedScalarCubeSource (Fin q)) (offset : Fin b → ℤ) (stride : Fin b → ℕ)
    (root : Fin b → Fin n → ℤ) (J : Finset (Finset (Fin q))) (center : J → ℤ)
    (M : ℕ) [NeZero M] (k : J → Fin M) :
    integerGridCoefficient (weightedModerateIntegerProductSource c s) (affineWeightedModerateIntegerSum c s offset stride
      (fun a j => cubeRootOffset (root a j)) (fun _ _ _ => 1) J center) M k =
      integerGridCoefficient (moderateSliceIntegerSource c s root)
        (moderateSliceIntegerSum c s offset stride root J center) M k :=
  moderateSliceIntegerSum_complexMean c s offset stride root J center (rectangularGridCharacter M k)

theorem moderateSliceIntegerSum_approximation {b n q : ℕ} (c : Fin b → NormalizedScalarCubeSource Empty)
    (s : Fin b → Fin n → NormalizedScalarCubeSource (Fin q)) (offset : Fin b → ℤ) (stride : Fin b → ℕ)
    (root : Fin b → Fin n → ℤ) (J : Finset (Finset (Fin q))) (center z : J → ℤ)
    (K M : ℕ) [NeZero M] (S : Finset (J → Fin M)) :
    integerGridApproximation (weightedModerateIntegerProductSource c s) (affineWeightedModerateIntegerSum c s offset stride
      (fun a j => cubeRootOffset (root a j)) (fun _ _ _ => 1) J center) K M S z =
      integerGridApproximation (moderateSliceIntegerSource c s root)
        (moderateSliceIntegerSum c s offset stride root J center) K M S z := by
  unfold integerGridApproximation
  simp only [moderateSliceIntegerSum_coefficient]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AffineTorusGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def affineTorusRadius (q g b : ℕ) (C V : ℝ) : ℕ :=
  ⌈affineBlockScaleBound q g b C V⌉₊

noncomputable def affineTorusFactor (q g b : ℕ) (C V : ℝ) : ℕ :=
  2 * affineTorusRadius q g b C V + 1

theorem affineTorusFactor_pos (q g b : ℕ) (C V : ℝ) : 0 < affineTorusFactor q g b C V := by
  unfold affineTorusFactor
  omega

instance affineTorusFactor_neZero (q g b : ℕ) (C V : ℝ) : NeZero (affineTorusFactor q g b C V) :=
  ⟨(affineTorusFactor_pos q g b C V).ne'⟩

theorem affineTorusFactor_le (q g b : ℕ) {C V : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) :
    (affineTorusFactor q g b C V : ℝ) ≤ 2 * affineBlockScaleBound q g b C V + 3 := by
  exact integerSupportTorusFactor_upper (affineBlockScaleBound_nonneg q g b hC hV)

theorem affineWeightedCube_bound_le_torus {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n K : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    {C V : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ b j i, |(u b j i : ℝ)| + (v b j i : ℝ) * (s b j).length ≤ C * (s b j).length)
    (hvol : ∀ b, (∏ j, ((s b j).length : ℝ)) ≤ V * K)
    (S : Finset I) (hS : S.card ≤ n + 1) :
    affineWeightedCubeJetBound s u v S ≤
      (affineTorusRadius (Fintype.card I) (n + 1) (Fintype.card B) C V : ℤ) * K := by
  have h := (affineWeightedCubeJetBound_le_scale s u v hC hcoord hvol S hS).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg K))
  exact_mod_cast h

theorem affineWeightedModerate_bound_le_torus {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n K : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (offset : B → ℤ) (stride : B → ℕ) (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    {C V : ℝ} (hC : 0 ≤ C)
    (hcoord : ∀ b j i, |(u b j i : ℝ)| + (v b j i : ℝ) * (s b j).length ≤ C * (s b j).length)
    (hvol : ∀ b, (|(offset b : ℝ)| + (stride b : ℝ) * (c b).length) *
      (∏ j, ((s b j).length : ℝ)) ≤ V * K)
    (S : Finset I) (hS : S.card ≤ n) :
    affineWeightedModerateJetBound c s offset stride u v S ≤
      (affineTorusRadius (Fintype.card I) n (Fintype.card B) C V : ℤ) * K := by
  have h := (affineWeightedModerateJetBound_le_scale c s offset stride u v hC
    hcoord hvol S hS).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg K))
  exact_mod_cast h

theorem affineModerate_physical_volume_lower {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    {t : ℕ} (ht : 0 < t) {K D : ℝ} (hD : 0 ≤ D)
    (hlower : K ≤ D * ((c.length : ℝ) * ∏ j, ((s j).length : ℝ))) :
    K ≤ D * ((((t * c.modulus none : ℕ) : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) := by
  have hm : (1 : ℝ) ≤ (t * c.modulus none : ℕ) := by exact_mod_cast Nat.mul_pos ht (c.modulus_pos none)
  apply hlower.trans
  apply mul_le_mul_of_nonneg_left _ hD
  have hp : 0 ≤ (c.length : ℝ) * ∏ j, ((s j).length : ℝ) := by positivity
  simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hm hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ProjectedAxisBudgets
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory BohrLattice.MinkowskiSecondBox
open scoped BigOperators

noncomputable def projectedAxisNormBudget (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * n.factorial * minkowskiSecondConstant n

noncomputable def projectedAxisDefectBudget (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ n * minkowskiSecondConstant n

theorem projectedAxisNormBudget_pos (n : ℕ) : 0 < projectedAxisNormBudget n := by
  unfold projectedAxisNormBudget minkowskiSecondConstant
  positivity

theorem projectedAxisDefectBudget_pos (n : ℕ) : 0 < projectedAxisDefectBudget n := by
  unfold projectedAxisDefectBudget minkowskiSecondConstant
  positivity

theorem exists_projected_basis_with_axis_budgets {J : Type*} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)] :
    let n := finrank ℝ Wᗮ
    ∃ b : Basis (Fin n) ℝ Wᗮ,
      span ℤ (Set.range b) = projectedIntegerLattice W ∧
      (∏ i, ‖b i‖) ≤ projectedAxisDefectBudget n * ZLattice.covolume (projectedIntegerLattice W) ∧
      ∀ i, ‖b i‖ ≤ projectedAxisNormBudget n := by
  let n := finrank ℝ Wᗮ
  obtain ⟨b, hb, hprod, hnorm⟩ := exists_short_projected_integer_basis W
  have hpow : (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) n
  have hC := minkowskiSecondConstant_nonneg n
  refine ⟨b, hb, ?_, ?_⟩
  · exact hprod.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow hC)
      (ZLattice.covolume_pos (projectedIntegerLattice W) volume).le)
  · intro i
    exact (hnorm i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)) hC)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedCoefficientSmallSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module _root_.Set
open scoped ENNReal

variable {E T I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] [Fintype I]

noncomputable def translatedQuotientChart (Λ : Submodule ℤ E) (v : T → E)
    (x : E × T) : E ⧸ Λ.toAddSubgroup := QuotientAddGroup.mk (x.1 - v x.2)

theorem translatedQuotientChart_measurable (Λ : Submodule ℤ E) (v : T → E) :
    Measurable (translatedQuotientChart Λ v) := by
  have hq : Measurable (QuotientAddGroup.mk : E → E ⧸ Λ.toAddSubgroup) := measurable_quotient_mk''
  exact hq.comp (measurable_fst.sub ((measurable_of_countable v).comp measurable_snd))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace T] [MeasurableSingletonClass T] [Countable T] in
theorem translatedQuotientChart_image (Λ : Submodule ℤ E) (v : T → E) (S : Set (E × T)) :
    translatedQuotientChart Λ v '' S =
      ⋃ t, (fun x => (QuotientAddGroup.mk (x - v t) : E ⧸ Λ.toAddSubgroup)) ''
        ((fun x => (x, t)) ⁻¹' S) := by
  ext q
  constructor
  · rintro ⟨⟨x, t⟩, hx, rfl⟩
    exact mem_iUnion.mpr ⟨t, x, hx, rfl⟩
  · intro h
    obtain ⟨t, x, hx, rfl⟩ := mem_iUnion.mp h
    exact ⟨(x,t), hx, rfl⟩

omit [MeasurableSingletonClass T] in
theorem translatedQuotientChart_measurable_image (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (v : T → E) {S : Set (E × T)} (hS : MeasurableSet S)
    (hinj : InjOn (translatedQuotientChart Λ v) S) :
    MeasurableSet (translatedQuotientChart Λ v '' S) := by
  let : IsClosed (Λ.toAddSubgroup : Set E) := AddSubgroup.isClosed_of_discreteTopology
  rw [translatedQuotientChart_image]
  apply MeasurableSet.iUnion
  intro t
  have hq : Continuous (fun x : E => (QuotientAddGroup.mk (x - v t) : E ⧸ Λ.toAddSubgroup)) :=
    continuous_quotient_mk'.comp (continuous_id.sub continuous_const)
  apply (hS.preimage (measurable_id.prodMk measurable_const)).image_of_continuousOn_injOn
    hq.continuousOn
  intro x hx y hy he
  exact congrArg Prod.fst (hinj hx hy he)

theorem translatedQuotientChart_haar_image (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis I ℤ Λ)
    (μ : Measure (E ⧸ Λ.toAddSubgroup)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (v : T → E) {S : Set (E × T)} (hS : MeasurableSet S)
    (hinj : InjOn (translatedQuotientChart Λ v) S) :
    μ (translatedQuotientChart Λ v '' S) =
      (volume.prod (Measure.count : Measure T)) S / ENNReal.ofReal (ZLattice.covolume Λ) := by
  rw [translatedQuotientChart_image, Measure.prod_apply_symm hS, lintegral_count]
  apply lattice_quotient_haar_countable_sheets Λ b μ v
  · intro t
    exact hS.preimage (measurable_id.prodMk measurable_const)
  · intro t x hx y hy he
    exact congrArg Prod.fst (hinj hx hy he)
  · intro s t hst
    apply Set.disjoint_left.mpr
    rintro q ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact hst (congrArg Prod.snd (hinj hx hy he.symm))

theorem translatedQuotientChart_map_restrict (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (b : Basis I ℤ Λ)
    (μ : Measure (E ⧸ Λ.toAddSubgroup)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (v : T → E) {S : Set (E × T)} (hS : MeasurableSet S)
    (hinj : InjOn (translatedQuotientChart Λ v) S) :
    Measure.map (translatedQuotientChart Λ v) ((volume.prod (Measure.count : Measure T)).restrict S) =
      ENNReal.ofReal (ZLattice.covolume Λ) • μ.restrict (translatedQuotientChart Λ v '' S) := by
  have hq := translatedQuotientChart_measurable Λ v
  ext B hB
  rw [Measure.map_apply hq hB, Measure.restrict_apply (hB.preimage hq),
    Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul]
  have hm := (hB.preimage hq).inter hS
  have hi := hinj.mono (inter_subset_right : (translatedQuotientChart Λ v ⁻¹' B ∩ S) ⊆ S)
  have he := translatedQuotientChart_haar_image Λ b μ v hm hi
  have hs : translatedQuotientChart Λ v '' (translatedQuotientChart Λ v ⁻¹' B ∩ S) =
      B ∩ translatedQuotientChart Λ v '' S := by
    ext q
    constructor
    · rintro ⟨x, ⟨hx, hxs⟩, rfl⟩
      exact ⟨hx, x, hxs, rfl⟩
    · rintro ⟨hqB, x, hxS, rfl⟩
      exact ⟨x, ⟨hqB, hxS⟩, rfl⟩
  have hc : ENNReal.ofReal (ZLattice.covolume Λ) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos Λ volume)).ne'
  have hx := (ENNReal.eq_div_iff hc ENNReal.ofReal_ne_top).mp he
  rw [hs] at hx
  exact hx.symm

theorem translatedQuotientChart_embedding (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (v : T → E) {S : Set (E × T)} (hS : MeasurableSet S)
    (hinj : InjOn (translatedQuotientChart Λ v) S) :
    MeasurableEmbedding (fun x : S => translatedQuotientChart Λ v x.val) := by
  refine ⟨fun x y he => Subtype.ext (hinj x.property y.property he),
    (translatedQuotientChart_measurable Λ v).comp measurable_subtype_coe, ?_⟩
  intro A hA
  have hm := (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hA
  have hi := hinj.mono (show ((↑) : S → E × T) '' A ⊆ S by rintro x ⟨y, hy, rfl⟩; exact y.property)
  have he := translatedQuotientChart_measurable_image Λ v hm hi
  simpa only [image_image] using he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule _root_.Set

variable {D : Type*} [Fintype D] {n : ℕ}

noncomputable def normalizedLatticePoint (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (x : W × (Fin n → ℤ)) : EuclideanSpace ℝ D :=
  (normalizedOrthogonalChart W b).symm (x.1, fun i => (x.2 i : ℝ) / (basisAxisScale b i : ℝ))

theorem normalizedLatticePoint_continuous (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) : Continuous (normalizedLatticePoint W b) := by
  unfold normalizedLatticePoint
  fun_prop

noncomputable def normalizedLatticeQuotient (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W) :
    W × (Fin n → ℤ) → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup :=
  translatedQuotientChart (latticeSection (standardEuclideanLattice D) W)
    (fun z => projectedLatticeShift (standardEuclideanLattice D) W
      (latticeBasisEquiv (projectedIntegerLattice W) b hb z))

theorem normalizedLatticeQuotient_measurable (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W) :
    Measurable (normalizedLatticeQuotient W b hb) := translatedQuotientChart_measurable _ _

theorem normalizedLatticePoint_eq_sheet (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (x : W × (Fin n → ℤ)) : normalizedLatticePoint W b x =
      latticeSheetPoint W (latticeBasisEquiv (projectedIntegerLattice W) b hb x.2).val x.1 :=
  (normalizedLatticeSheet_point W (projectedIntegerLattice W) b hb x.2 x.1).symm

theorem normalizedLatticeQuotient_injOn (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    {Ω : Set (EuclideanSpace ℝ D)} (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    Set.InjOn (normalizedLatticeQuotient W b hb) (normalizedLatticePoint W b ⁻¹' Ω) := by
  intro x hx y hy he
  have hx' : latticeSheetPoint W (latticeBasisEquiv (projectedIntegerLattice W) b hb x.2).val x.1 ∈ Ω := by
    rw [← normalizedLatticePoint_eq_sheet W b hb]
    exact hx
  have hy' : latticeSheetPoint W (latticeBasisEquiv (projectedIntegerLattice W) b hb y.2).val y.1 ∈ Ω := by
    rw [← normalizedLatticePoint_eq_sheet W b hb]
    exact hy
  have h := latticeSheetQuotient_injective_on_region (standardEuclideanLattice D) W
    (fun a ha c hc hac => standardLatticeSmallBox_separates D (hΩ ha) (hΩ hc) hac) hx' hy' he
  exact Prod.ext h.2 ((latticeBasisEquiv (projectedIntegerLattice W) b hb).injective h.1)

theorem normalizedLatticeQuotient_embedding (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    MeasurableEmbedding
      (fun x : normalizedLatticePoint W b ⁻¹' Ω => normalizedLatticeQuotient W b hb x.val) :=
  translatedQuotientChart_embedding _ _ (hΩm.preimage (normalizedLatticePoint_continuous W b).measurable)
    (normalizedLatticeQuotient_injOn W b hb hΩ)

theorem normalizedLatticeQuotient_map_restrict (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    Measure.map (normalizedLatticeQuotient W b hb)
      ((volume.prod (Measure.count : Measure (Fin n → ℤ))).restrict
        (normalizedLatticePoint W b ⁻¹' Ω)) =
      ENNReal.ofReal (ZLattice.covolume (latticeSection (standardEuclideanLattice D) W)) •
        μ.restrict (normalizedLatticeQuotient W b hb '' (normalizedLatticePoint W b ⁻¹' Ω)) :=
  translatedQuotientChart_map_restrict _ (Free.chooseBasis ℤ _) μ _
    (hΩm.preimage (normalizedLatticePoint_continuous W b).measurable)
    (normalizedLatticeQuotient_injOn W b hb hΩ)

end Erdos3

end

section

namespace Erdos3

open Module Submodule _root_.Set

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}

theorem basisAxisScale_cast_pos {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Basis J ℝ E) (j : J) : (0 : ℝ) < basisAxisScale b j :=
  Nat.cast_pos.mpr (basisAxisScale_pos b j)

noncomputable def latticeConstantMass (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (δ : Fin n → ℝ) (hδ : ∀ j, 0 < δ j) : Fin n → PMF ℤ :=
  fun j => constantIntegerPMF (basisAxisScale b j) (δ j) (basisAxisScale_cast_pos b j) (hδ j)

theorem constantCoefficient_chart_support (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (e : OrthonormalBasis I ℝ W)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (δ : Fin n → ℝ) (hδ : ∀ j, 0 < δ j)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ p, ‖(normalizedOrthogonalChart W b).symm p‖ ≤ C * ‖p‖)
    (hwR : ∀ i, w i ≤ R) (hδR : ∀ j, δ j ≤ R)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    {x : (I → ℝ) × (Fin n → ℤ)}
    (hx : mixedCoefficientDensity (fun _ => 0) w (latticeConstantMass W b δ hδ) x ≠ 0) :
    normalizedLatticePoint W b (orthonormalMixedChart e x) ∈ standardLatticeSmallBox D := by
  have h := constantCoefficientDensity_buffer w hw (fun j => (basisAxisScale b j : ℝ)) δ
    (basisAxisScale_cast_pos b) hδ hR hwR hδR hx
  have hu : ‖x.1‖ ≤ R := h.1.trans (by linarith)
  have hz : ‖fun j => (x.2 j : ℝ) / (basisAxisScale b j : ℝ)‖ ≤ R := h.2.trans (by linarith)
  have he : ‖orthonormalChart e x.1‖ ≤ (Fintype.card I : ℝ) * R :=
    (orthonormalChart_norm_le e x.1).trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  have hp : ‖(orthonormalChart e x.1, fun j => (x.2 j : ℝ) / (basisAxisScale b j : ℝ))‖ ≤
      ((Fintype.card I : ℝ) + 1) * R := by
    rw [Prod.norm_def]
    apply max_le
    · nlinarith
    · have ha : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
      nlinarith
  have hn : ‖normalizedLatticePoint W b (orthonormalMixedChart e x)‖ ≤ 1 / 4 := by
    change ‖(normalizedOrthogonalChart W b).symm
      (orthonormalChart e x.1, fun j => (x.2 j : ℝ) / (basisAxisScale b j : ℝ))‖ ≤ _
    calc
      _ ≤ C * ‖(orthonormalChart e x.1, fun j => (x.2 j : ℝ) / (basisAxisScale b j : ℝ))‖ := hchart _
      _ ≤ C * (((Fintype.card I : ℝ) + 1) * R) := mul_le_mul_of_nonneg_left hp hC
      _ ≤ 1 / 4 := by simpa only [mul_assoc] using hsmall
  intro j
  have hj := PiLp.norm_apply_le (normalizedLatticePoint W b (orthonormalMixedChart e x)) j
  rw [Real.norm_eq_abs] at hj
  exact (hj.trans hn).trans_lt (by norm_num)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule

variable {D : Type*} [Fintype D] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)

noncomputable def normalizedChartReference (Ω : Set (EuclideanSpace ℝ D)) :
    Measure (W × (Fin n → ℤ)) :=
  (ENNReal.ofReal (ZLattice.covolume (latticeSection (standardEuclideanLattice D) W)))⁻¹ •
    (volume.prod (Measure.count : Measure (Fin n → ℤ))).restrict
      (normalizedLatticePoint W b ⁻¹' Ω)

def normalizedChartRegion (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (Ω : Set (EuclideanSpace ℝ D)) :
    Set (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) :=
  normalizedLatticeQuotient W b hb '' (normalizedLatticePoint W b ⁻¹' Ω)

theorem normalizedChartRegion_measurable
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    MeasurableSet (normalizedChartRegion W b hb Ω) := by
  have he := normalizedLatticeQuotient_embedding W b hb hΩm hΩ
  have hr : Set.range (fun x : normalizedLatticePoint W b ⁻¹' Ω =>
      normalizedLatticeQuotient W b hb x.val) = normalizedChartRegion W b hb Ω := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  rw [← hr]
  exact he.measurableSet_range

variable [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
variable [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem normalizedChartReference_map
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    (normalizedChartReference W b Ω).map (normalizedLatticeQuotient W b hb) =
      μ.restrict (normalizedChartRegion W b hb Ω) := by
  have hc : ENNReal.ofReal (ZLattice.covolume
      (latticeSection (standardEuclideanLattice D) W)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (ZLattice.covolume_pos _ volume)).ne'
  rw [normalizedChartReference,
    Measure.map_smul _ (normalizedLatticeQuotient_measurable W b hb).aemeasurable,
    normalizedLatticeQuotient_map_restrict W b hb μ hΩm hΩ, smul_smul,
    ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_smul]
  rfl

include hb μ in
theorem normalizedChartReference_finite
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω)
    (hΩ : Ω ⊆ standardLatticeSmallBox D) :
    IsFiniteMeasure (normalizedChartReference W b Ω) := by
  have : IsFiniteMeasure ((normalizedChartReference W b Ω).map
      (normalizedLatticeQuotient W b hb)) := by
    rw [normalizedChartReference_map W b hb μ hΩm hΩ]
    infer_instance
  exact Measure.isFiniteMeasure_of_map (normalizedLatticeQuotient_measurable W b hb).aemeasurable

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped BigOperators

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)

theorem normalizedLatticeQuotient_linear_lift (x : W × (Fin n → ℤ)) :
    normalizedLatticeQuotient W b hb x =
      QuotientAddGroup.mk (x.1 - W.orthogonalProjectionOnto
        (standardLatticeIntegerLift W b hb x.2).val) :=
  standardLatticeIntegerLift_sheet W b hb x.2 x.1

noncomputable def normalizedLatticeQuotientHom :
    W × (Fin n → ℤ) →+
      W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup where
  toFun := normalizedLatticeQuotient W b hb
  map_zero' := by
    rw [normalizedLatticeQuotient_linear_lift]
    simp
  map_add' x y := by
    simp only [normalizedLatticeQuotient_linear_lift, Prod.fst_add, Prod.snd_add,
      map_add, Submodule.coe_add]
    change QuotientAddGroup.mk' _ (x.1 + y.1 -
      (W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb x.2).val +
        W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb y.2).val)) = _
    rw [show x.1 + y.1 -
        (W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb x.2).val +
          W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb y.2).val) =
        (x.1 - W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb x.2).val) +
          (y.1 - W.orthogonalProjectionOnto (standardLatticeIntegerLift W b hb y.2).val) by abel,
      map_add]
    rfl

theorem normalizedLatticeQuotient_sum_zsmul {S : Type*} (s : Finset S)
    (a : S → ℤ) (x : S → W × (Fin n → ℤ)) :
    normalizedLatticeQuotient W b hb (∑ i ∈ s, a i • x i) =
      ∑ i ∈ s, a i • normalizedLatticeQuotient W b hb (x i) := by
  change normalizedLatticeQuotientHom W b hb _ = _
  simp only [map_sum, map_zsmul, normalizedLatticeQuotientHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]

noncomputable def normalizedLatticePointHom :
    W × (Fin n → ℤ) →+ EuclideanSpace ℝ D where
  toFun := normalizedLatticePoint W b
  map_zero' := by
    simp [normalizedLatticePoint]
    rfl
  map_add' x y := by
    unfold normalizedLatticePoint
    rw [← map_add]
    congr 1
    ext i
    · rfl
    · simp [add_div]

theorem normalizedLatticePoint_sum_zsmul {S : Type*} (s : Finset S)
    (a : S → ℤ) (x : S → W × (Fin n → ℤ)) :
    normalizedLatticePoint W b (∑ i ∈ s, a i • x i) =
      ∑ i ∈ s, a i • normalizedLatticePoint W b (x i) := by
  change normalizedLatticePointHom W b _ = _
  simp only [map_sum, map_zsmul, normalizedLatticePointHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]

noncomputable def orthonormalMixedChartHom (o : OrthonormalBasis I ℝ W) :
    ((I → ℝ) × (Fin n → ℤ)) →+ (W × (Fin n → ℤ)) where
  toFun := orthonormalMixedChart o
  map_zero' := by
    change (orthonormalChart o 0, (0 : Fin n → ℤ)) = 0
    simp
  map_add' x y := by
    change (orthonormalChart o (x.1 + y.1), x.2 + y.2) =
      (orthonormalChart o x.1, x.2) + (orthonormalChart o y.1, y.2)
    simp only [map_add, Prod.mk_add_mk]

theorem orthonormalMixedChart_sum_zsmul (o : OrthonormalBasis I ℝ W)
    {S : Type*} (s : Finset S) (a : S → ℤ)
    (x : S → (I → ℝ) × (Fin n → ℤ)) :
    orthonormalMixedChart o (∑ i ∈ s, a i • x i) =
      ∑ i ∈ s, a i • orthonormalMixedChart o (x i) := by
  change orthonormalMixedChartHom W o _ = _
  simp only [map_sum, map_zsmul, orthonormalMixedChartHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped BigOperators

theorem affineProbabilityProfile_abs_le (c : ℝ) {w x : ℝ} (hw : 0 < w)
    (hx : affineProbabilityProfile c w x ≠ 0) : |x| ≤ |c| + w := by
  have hb := affineProbabilityProfile_support c hw hx
  have ht := abs_add_le (x - c) c
  rw [sub_add_cancel] at ht
  linarith

theorem normalizedMixedPoint_small {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ) (o : OrthonormalBasis I ℝ W)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ p, ‖(normalizedOrthogonalChart W b).symm p‖ ≤ C * ‖p‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (x : (I → ℝ) × (Fin n → ℤ))
    (hu : ∀ i, |x.1 i| ≤ R) (hz : ∀ i, |(x.2 i : ℝ) / basisAxisScale b i| ≤ R) :
    normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D := by
  have hu' : ‖x.1‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr (by simpa only [Real.norm_eq_abs] using hu)
  have hz' : ‖fun i => (x.2 i : ℝ) / basisAxisScale b i‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg hR).mpr (by simpa only [Real.norm_eq_abs] using hz)
  have ho : ‖orthonormalChart o x.1‖ ≤ (Fintype.card I : ℝ) * R :=
    (orthonormalChart_norm_le o x.1).trans (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _))
  have hp : ‖(orthonormalChart o x.1, fun i => (x.2 i : ℝ) / basisAxisScale b i)‖ ≤
      ((Fintype.card I : ℝ) + 1) * R := by
    rw [Prod.norm_def]
    apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have hn : ‖normalizedLatticePoint W b (orthonormalMixedChart o x)‖ ≤ 1 / 4 := by
    apply (hchart _).trans
    exact (mul_le_mul_of_nonneg_left hp hC).trans (by simpa only [mul_assoc] using hsmall)
  intro d
  have hd := PiLp.norm_apply_le (normalizedLatticePoint W b (orthonormalMixedChart o x)) d
  rw [Real.norm_eq_abs] at hd
  exact (hd.trans hn).trans_lt (by norm_num)

theorem mixedCoefficient_small_support {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ) (o : OrthonormalBasis I ℝ W)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ p, ‖(normalizedOrthogonalChart W b).symm p‖ ≤ C * ‖p‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (hcw : ∀ i, |c i| + w i ≤ R) (p : Fin n → PMF ℤ)
    (hp : ∀ i k, k ∈ (p i).support → |(k : ℝ) / basisAxisScale b i| ≤ R)
    (x : (I → ℝ) × (Fin n → ℤ)) (hx : mixedCoefficientDensity c w p x ≠ 0) :
    normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D := by
  have hs := (mixedCoefficientDensity_support c w p x).mp hx
  exact normalizedMixedPoint_small W b o hC hR hchart hsmall x
    (fun i => (affineProbabilityProfile_abs_le _ (hw i) (hs.1 i)).trans (hcw i))
    (fun i => hp i _ (hs.2 i))

theorem mixedCoefficientDensity_width_cap {I Z : Type*} [Fintype I] [Fintype Z]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : Z → PMF ℤ) (x : (I → ℝ) × (Z → ℤ)) :
    mixedCoefficientDensity c w p x ≤ profileWidthFactor w := by
  have hprod : (∏ z, (p z (x.2 z)).toReal) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => ENNReal.toReal_nonneg)
    intro z _
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top ((p z).coe_le_one (x.2 z))
  have hf : affineProductProfile c w x.1 ≤ profileWidthFactor w :=
    (le_abs_self _).trans (affineProductProfile_norm_le c w hw x.1)
  exact (mul_le_of_le_one_right (affineProductProfile_nonneg c w hw x.1) hprod).trans hf

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteCubeBlockLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

abbrev CubeSliceBlockDomain {b g q : ℕ} (s : Fin b → Fin g → FiniteCubeSlice q) (C : Type*) :=
  C × (∀ a j, (s a j).Domain)

noncomputable def cubeSliceBlockWeights {b g q : ℕ} {C : Type*} [Fintype C]
    (s : Fin b → Fin g → FiniteCubeSlice q) (w : CubeSliceBlockDomain s C → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) : FiniteProbabilityWeights (CubeSliceBlockDomain s C) :=
  FiniteProbabilityWeights.ofPositiveWeights w hw hmass

noncomputable def cubeSliceBlockSum {b g q : ℕ} {C : Type*}
    (s : Fin b → Fin g → FiniteCubeSlice q) (coeff : C → Fin b → ℤ)
    (J : Finset (Finset (Fin q))) (center : J → ℤ) (x : CubeSliceBlockDomain s C) : J → ℤ :=
  center + ∑ a, fun Z : J => coeff x.1 a *
    integerBooleanBlockJet (fun j => (s a j).coordinates (x.2 a j)) Z

theorem cubeSliceBlock_complexMean {b g q : ℕ} {C : Type*} [Fintype C]
    (s : Fin b → Fin g → FiniteCubeSlice q) (w : CubeSliceBlockDomain s C → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (coeff : C → Fin b → ℤ)
    (J : Finset (Finset (Fin q))) (center : J → ℤ) (f : (J → ℤ) → ℂ) :
    (cubeSliceBlockWeights s w hw hmass).complexMean (fun x => f (cubeSliceBlockSum s coeff J center x)) =
      (∑ x, (w x : ℂ) * f (cubeSliceBlockSum s coeff J center x)) / ((∑ x, w x : ℝ) : ℂ) :=
  FiniteProbabilityWeights.ofPositiveWeights_complexMean w hw hmass _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineModerateGeometricApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def affinePrimitiveEnvelope (I : Type*) [Fintype I]
    (A B T : ℝ≥0) (M V : ℕ) : ℝ :=
  max 1 (max (scalarCubePrimitiveEnvelope I A B T M)
    (max (scalarCubePrimitiveEnvelope Empty A B T M) ((V * M : ℕ) : ℝ)))

theorem affinePrimitiveEnvelope_one_le (I : Type*) [Fintype I] (A B T : ℝ≥0) (M V : ℕ) :
    1 ≤ affinePrimitiveEnvelope I A B T M V := le_max_left _ _

theorem affinePrimitiveEnvelope_vector (I : Type*) [Fintype I] [DecidableEq I]
    (s : NormalizedScalarCubeSource I) (A B T : ℝ≥0) (M V : ℕ)
    (hM : s.modulusBound ≤ M) (hB : s.weightBound ≤ B) (hT : s.weightLipschitz ≤ T) :
    ScalarCubePrimitiveBudget s A (affinePrimitiveEnvelope I A B T M V) :=
  (scalarCubePrimitiveBudget_of_raw_bounds s A B T M hM hB hT).mono
    ((le_max_left _ _).trans (le_max_right _ _))

theorem affinePrimitiveEnvelope_coefficient (I : Type*) [Fintype I]
    (s : NormalizedScalarCubeSource Empty) (A B T : ℝ≥0) (M V : ℕ)
    (hM : s.modulusBound ≤ M) (hB : s.weightBound ≤ B) (hT : s.weightLipschitz ≤ T) :
    ScalarCubePrimitiveBudget s A (affinePrimitiveEnvelope I A B T M V) :=
  (scalarCubePrimitiveBudget_of_raw_bounds s A B T M hM hB hT).mono
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem affinePrimitiveEnvelope_stride (I : Type*) [Fintype I] (A B T : ℝ≥0) (M V : ℕ)
    {v m : ℕ} (hv : v ≤ V) (hm : m ≤ M) :
    ((v * m : ℕ) : ℝ) ≤ affinePrimitiveEnvelope I A B T M V := by
  have hvm : ((v * m : ℕ) : ℝ) ≤ ((V * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul hv hm
  exact hvm.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem affineCube_geometric_approximation {B I : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n K : ℕ} [NeZero K] (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (A W T : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (M V : ℕ)
    (hM : ∀ b j, (s b j).modulusBound ≤ M) (hW : ∀ b j, (s b j).weightBound ≤ W)
    (hT : ∀ b j, (s b j).weightLipschitz ≤ T) (hv : ∀ b j i, 0 < v b j i)
    (hvV : ∀ b j i, v b j i ≤ V) {C F D E ε : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcoord : ∀ b j i, |(u b j i : ℝ)| + (v b j i : ℝ) * (s b j).length ≤ C * (s b j).length)
    (hupper : ∀ b, (∏ j, ((s b j).length : ℝ)) ≤ F * K)
    (hlower : ∀ b, (K : ℝ) ≤ D * ∏ j, ((s b j).length : ℝ))
    (p : ℕ) (hpower : ∀ b j, (K : ℝ) ≤ E * ((s b j).length : ℝ) ^ p)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card (p * J.card) ≤ Fintype.card B) :
    let U := affinePrimitiveEnvelope I A W T M V
    let Q := affineTorusRadius (Fintype.card I) (n + 1) (Fintype.card B) C F
    let R := affineTorusFactor (Fintype.card I) (n + 1) (Fintype.card B) C F
    let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
    ∃ S : Finset (J → Fin (R * K)),
      (S.card : ℝ) ≤ uniformSpectrumSizeConstant n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) /
          ε ^ max (majorArcSpectrumExponent n J.card) (majorArcLengthExponent n * (p * J.card)) ∧
      (∑ k, ‖∏ b, affineWeightedCubeGridCoefficient (s b) (fun j i => (u b j i : ℝ)) (v b) (R * K) J k‖) ≤
        uniformSpectrumAbsoluteCap n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ∧
      (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ uniformCharacterDenominatorBound n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ζ ∧
        ∃ (a : J → ℤ) (ξ : J → ℝ),
          (∀ Z, |ξ Z| ≤ 2 * majorArcCoverConstant n J.card U ((R : ℝ) * D) / ζ ^ majorArcCoverExponent n J.card) ∧
          ∀ Z, ((k Z).val : ℝ) / (R * K) = (a Z : ℝ) / d + ξ Z / K) ∧
      ∀ center z : J → ℤ, centeredFundamentalBox Q K center z →
        ‖(((K : ℝ) ^ J.card * finiteImageMass (weightedCubeIntegerSource s)
            (affineWeightedCubeIntegerSum s u v J center) z : ℝ) : ℂ) -
          integerGridApproximation (weightedCubeIntegerSource s)
            (affineWeightedCubeIntegerSum s u v J center) K (R * K) S z‖ ≤ ε := by
  let U := affinePrimitiveEnvelope I A W T M V
  let Q := affineTorusRadius (Fintype.card I) (n + 1) (Fintype.card B) C F
  let R := affineTorusFactor (Fintype.card I) (n + 1) (Fintype.card B) C F
  have hU : 1 ≤ U := affinePrimitiveEnvelope_one_le I A W T M V
  have h (b) (j) : ScalarCubePrimitiveBudget (s b j) A U :=
    affinePrimitiveEnvelope_vector I (s b j) A W T M V (hM b j) (hW b j) (hT b j)
  have hstride (b) (j) (i) : ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U :=
    affinePrimitiveEnvelope_stride I A W T M V (hvV b j i) ((s b j).modulus_le i |>.trans (hM b j))
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hR : 0 < R := affineTorusFactor_pos _ _ _ _ _
  obtain ⟨m, hm, hmin, hsize⟩ := exists_scaled_grid_minimum
    (fun x : B × Fin (n + 1) => (s x.1 x.2).length)
    (fun x => (s x.1 x.2).length_pos) (R := R) p J.card (fun x => hpower x.1 x.2)
  have hVD : 0 ≤ (R : ℝ) * D := by positivity
  have hWE : 0 ≤ ((R : ℝ) * E) ^ J.card := by positivity
  have hscale (b : B) : ((R * K : ℕ) : ℝ) / ∏ j, ((s b j).length : ℝ) ≤ (R : ℝ) * D := by
    have hp : 0 < ∏ j, ((s b j).length : ℝ) :=
      Finset.prod_pos (fun j _ => by exact_mod_cast (s b j).length_pos)
    simpa only [Nat.cast_mul] using scaled_grid_volume_bound (Nat.cast_nonneg R) hp (hlower b)
  let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
  let S := uniformBlockSpectrumCover J (R * K) n U ((R : ℝ) * D) (m : ℝ) ζ
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · simpa only [S, ζ, Fintype.card_coe] using uniformBlockSpectrumCover_polynomial_card
      J (R * K) n (p * J.card) hU hVD hWE (Nat.cast_nonneg m) hε hε1
      (by simpa only [Fintype.card_coe] using hsize)
  · exact (affine_weightedCube_uniform_spectrum s (fun b j i => (u b j i : ℝ)) v A hA hU hVD hWE
      (Nat.cast_nonneg m) hε h (fun b j => by exact_mod_cast hmin (b, j)) hv hstride
      (R * K) (p * J.card) (Nat.mul_pos hR hK) J hJ hB hsize hscale).2
  · intro k hk
    obtain ⟨hζ, hζ1, _⟩ := uniformBlockRetainedBias_spec n J.card (p * J.card) hU hWE hε
    obtain ⟨d, hd, hdb, a, ξ, hξ, he⟩ := uniformBlockSpectrumCover_character (Nat.mul_pos hR hK)
      n (p * J.card) hU hVD hWE (Nat.cast_nonneg m) hζ hζ1
      (by simpa only [Fintype.card_coe] using hsize) k hk
    obtain ⟨ρ, hρ, hρe⟩ := grid_character_rescale hR k a ξ hξ (by simpa only [Nat.cast_mul] using he)
    refine ⟨d, hd, ?_, a, ρ, ?_, hρe⟩
    · simpa only [Fintype.card_coe] using hdb
    · simpa only [Fintype.card_coe] using hρ
  · exact affine_weightedCube_fundamental_approximation s u v A hA hU hVD hWE (Nat.cast_nonneg m) hε
      h (fun b j => by exact_mod_cast hmin (b, j)) hv hstride (p * J.card) J hJ
      (fun Z => affineWeightedCube_bound_le_torus s u v hC hcoord hupper Z (hJ Z Z.property))
      hB hsize hscale

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem affineModerate_geometric_approximation {B I : Type*}
    [Fintype B] [Nonempty B] [DecidableEq B] [Fintype I] [DecidableEq I]
    {n K : ℕ} [NeZero K] (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (offset : B → ℤ) (stride : B → ℕ)
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (A W T : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (M V : ℕ)
    (hcM : ∀ b, (c b).modulusBound ≤ M) (hcW : ∀ b, (c b).weightBound ≤ W)
    (hcT : ∀ b, (c b).weightLipschitz ≤ T)
    (hM : ∀ b j, (s b j).modulusBound ≤ M) (hW : ∀ b j, (s b j).weightBound ≤ W)
    (hT : ∀ b j, (s b j).weightLipschitz ≤ T) (hv : ∀ b j i, 0 < v b j i)
    (hvV : ∀ b j i, v b j i ≤ V) (ht : ∀ b, 0 < stride b) (htV : ∀ b, stride b ≤ V)
    {C F D E ε : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hcoord : ∀ b j i, |(u b j i : ℝ)| + (v b j i : ℝ) * (s b j).length ≤ C * (s b j).length)
    (hupper : ∀ b, (|(offset b : ℝ)| + (stride b : ℝ) * (c b).length) *
      (∏ j, ((s b j).length : ℝ)) ≤ F * K)
    (hlower : ∀ b, (K : ℝ) ≤ D * ((c b).length * ∏ j, ((s b j).length : ℝ)))
    (p : ℕ) (hpower : ∀ b j, (K : ℝ) ≤ E * ((s b j).length : ℝ) ^ p)
    (hcpower : ∀ b, (K : ℝ) ≤ E * ((c b).length : ℝ) ^ p)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hB : uniformSpectrumBlockCount n J.card (p * J.card) ≤ Fintype.card B) :
    let U := affinePrimitiveEnvelope I A W T M V
    let Q := affineTorusRadius (Fintype.card I) n (Fintype.card B) C F
    let R := affineTorusFactor (Fintype.card I) n (Fintype.card B) C F
    let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
    ∃ S : Finset (J → Fin (R * K)),
      (S.card : ℝ) ≤ uniformSpectrumSizeConstant n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) /
          ε ^ max (majorArcSpectrumExponent n J.card) (majorArcLengthExponent n * (p * J.card)) ∧
      (∑ k, ‖∏ b, affineWeightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) (stride b)
        (fun j i => (u b j i : ℝ)) (v b) (R * K) J k‖) ≤
          uniformSpectrumAbsoluteCap n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ∧
      (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ uniformCharacterDenominatorBound n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ζ ∧
        ∃ (a : J → ℤ) (ξ : J → ℝ),
          (∀ Z, |ξ Z| ≤ 2 * majorArcCoverConstant n J.card U ((R : ℝ) * D) / ζ ^ majorArcCoverExponent n J.card) ∧
          ∀ Z, ((k Z).val : ℝ) / (R * K) = (a Z : ℝ) / d + ξ Z / K) ∧
      ∀ center z : J → ℤ, centeredFundamentalBox Q K center z →
        ‖(((K : ℝ) ^ J.card * finiteImageMass (weightedModerateIntegerProductSource c s)
            (affineWeightedModerateIntegerSum c s offset stride u v J center) z : ℝ) : ℂ) -
          integerGridApproximation (weightedModerateIntegerProductSource c s)
            (affineWeightedModerateIntegerSum c s offset stride u v J center) K (R * K) S z‖ ≤ ε := by
  let U := affinePrimitiveEnvelope I A W T M V
  let R := affineTorusFactor (Fintype.card I) n (Fintype.card B) C F
  have hU : 1 ≤ U := affinePrimitiveEnvelope_one_le I A W T M V
  have hc (b) : ScalarCubePrimitiveBudget (c b) A U :=
    affinePrimitiveEnvelope_coefficient I (c b) A W T M V (hcM b) (hcW b) (hcT b)
  have h (b) (j) : ScalarCubePrimitiveBudget (s b j) A U :=
    affinePrimitiveEnvelope_vector I (s b j) A W T M V (hM b j) (hW b j) (hT b j)
  have hstride (b) (j) (i) : ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U :=
    affinePrimitiveEnvelope_stride I A W T M V (hvV b j i) ((s b j).modulus_le i |>.trans (hM b j))
  have hcoeff (b) : ((stride b * (c b).modulus none : ℕ) : ℝ) ≤ U :=
    affinePrimitiveEnvelope_stride I A W T M V (htV b) ((c b).modulus_le none |>.trans (hcM b))
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hR : 0 < R := affineTorusFactor_pos _ _ _ _ _
  let length (x : B × Option (Fin n)) : ℕ := x.2.elim (c x.1).length (fun j => (s x.1 j).length)
  have hpos (x : B × Option (Fin n)) : 0 < length x := by
    rcases x with ⟨b, _ | j⟩
    · exact (c b).length_pos
    · exact (s b j).length_pos
  have hpow (x : B × Option (Fin n)) : (K : ℝ) ≤ E * (length x : ℝ) ^ p := by
    rcases x with ⟨b, _ | j⟩
    · exact hcpower b
    · exact hpower b j
  obtain ⟨m, hm, hmin, hsize⟩ := exists_scaled_grid_minimum length hpos (R := R) p J.card hpow
  have hVD : 0 ≤ (R : ℝ) * D := by positivity
  have hWE : 0 ≤ ((R : ℝ) * E) ^ J.card := by positivity
  have hscale (b : B) : ((R * K : ℕ) : ℝ) /
      ((((stride b * (c b).modulus none : ℕ) : ℝ) * (c b).length) * ∏ j, ((s b j).length : ℝ)) ≤
        (R : ℝ) * D := by
    have hp : 0 < (((stride b * (c b).modulus none : ℕ) : ℝ) * (c b).length) *
        ∏ j, ((s b j).length : ℝ) := by
      apply mul_pos
      · exact mul_pos (by exact_mod_cast Nat.mul_pos (ht b) ((c b).modulus_pos none))
          (by exact_mod_cast (c b).length_pos)
      · exact Finset.prod_pos (fun j _ => by exact_mod_cast (s b j).length_pos)
    simpa only [Nat.cast_mul] using scaled_grid_volume_bound (Nat.cast_nonneg R) hp
      (affineModerate_physical_volume_lower (c b) (s b) (ht b) hD (hlower b))
  let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
  let S := uniformBlockSpectrumCover J (R * K) n U ((R : ℝ) * D) (m : ℝ) ζ
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · simpa only [S, ζ, Fintype.card_coe] using uniformBlockSpectrumCover_polynomial_card
      J (R * K) n (p * J.card) hU hVD hWE (Nat.cast_nonneg m) hε hε1
      (by simpa only [Fintype.card_coe] using hsize)
  · exact (affine_weightedModerate_uniform_spectrum c s (fun b => (offset b : ℝ)) stride
      (fun b j i => (u b j i : ℝ)) v A hA hU hVD hWE (Nat.cast_nonneg m) hε hc h
      (fun b => by exact_mod_cast hmin (b, none)) (fun b j => by exact_mod_cast hmin (b, some j))
      ht hv hstride hcoeff (R * K) (p * J.card) (Nat.mul_pos hR hK) J hJ hB hsize hscale).2
  · intro k hk
    obtain ⟨hζ, hζ1, _⟩ := uniformBlockRetainedBias_spec n J.card (p * J.card) hU hWE hε
    obtain ⟨d, hd, hdb, a, ξ, hξ, he⟩ := uniformBlockSpectrumCover_character (Nat.mul_pos hR hK)
      n (p * J.card) hU hVD hWE (Nat.cast_nonneg m) hζ hζ1
      (by simpa only [Fintype.card_coe] using hsize) k hk
    obtain ⟨ρ, hρ, hρe⟩ := grid_character_rescale hR k a ξ hξ (by simpa only [Nat.cast_mul] using he)
    refine ⟨d, hd, ?_, a, ρ, ?_, hρe⟩
    · simpa only [Fintype.card_coe] using hdb
    · simpa only [Fintype.card_coe] using hρ
  · exact affine_weightedModerate_fundamental_approximation c s offset stride u v A hA hU hVD hWE
      (Nat.cast_nonneg m) hε hc h (fun b => by exact_mod_cast hmin (b, none))
      (fun b j => by exact_mod_cast hmin (b, some j)) ht hv hstride hcoeff (p * J.card) J hJ
      (fun Z => affineWeightedModerate_bound_le_torus c s offset stride u v hC hcoord hupper Z (hJ Z Z.property))
      hB hsize hscale

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.QuantitativeProjectedChart
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped BigOperators

theorem exists_normalized_projected_chart {J : Type*} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)] :
    let n := finrank ℝ Wᗮ
    let B := projectedAxisNormBudget n
    let D := projectedAxisDefectBudget n
    ∃ b : Basis (Fin n) ℝ Wᗮ,
      span ℤ (Set.range b) = projectedIntegerLattice W ∧
      (∀ i, 0 < basisAxisScale b i) ∧
      (∀ i, 1 ≤ ‖normalizedAxisBasis b i‖ ∧ ‖normalizedAxisBasis b i‖ ≤ B + 1) ∧
      (∀ x, ‖normalizedOrthogonalChart W b x‖ ≤
        (1 + (n : ℝ) * n.factorial * (B + 1) ^ (n - 1) * D) * ‖x‖) ∧
      (∀ p, ‖(normalizedOrthogonalChart W b).symm p‖ ≤ (1 + (n : ℝ) * (B + 1)) * ‖p‖) ∧
      1 / ((n.factorial : ℝ) * (B + 1) ^ n) ≤
        ZLattice.covolume (latticeSection (standardEuclideanLattice J) W) /
          (∏ i, (basisAxisScale b i : ℝ)) ∧
      ZLattice.covolume (latticeSection (standardEuclideanLattice J) W) /
          (∏ i, (basisAxisScale b i : ℝ)) ≤ D := by
  let n := finrank ℝ Wᗮ
  let o := stdOrthonormalBasis ℝ Wᗮ
  obtain ⟨b, hspan, hprod, hnorm⟩ := exists_projected_basis_with_axis_budgets W
  have hprod' : (∏ i, ‖b i‖) ≤ projectedAxisDefectBudget n *
      ZLattice.covolume (span ℤ (Set.range b)) := by
    rw [hspan]
    exact hprod
  have hpair : ZLattice.covolume (latticeSection (standardEuclideanLattice J) W) *
      ZLattice.covolume (span ℤ (Set.range b)) = 1 := by
    rw [hspan]
    exact projectedIntegerLattice_covolume W
  refine ⟨b, hspan, basisAxisScale_pos b, normalizedAxisBasis_norm_bounds b hnorm,
    ?_, ?_, ?_⟩
  · exact normalizedOrthogonalChart_norm_le W b o (projectedAxisNormBudget_pos n).le
      (projectedAxisDefectBudget_pos n) hnorm hprod'
  · exact normalizedOrthogonalChart_symm_norm_le W b (projectedAxisNormBudget_pos n).le hnorm
  · exact normalizedAxisBasis_covolume_ratio_bounds o b (projectedAxisDefectBudget_pos n)
      hnorm hprod' hpair

end Erdos3

end

section

namespace Erdos3

theorem projectedAxisNormBudget_le_exp (n : ℕ) :
    projectedAxisNormBudget n ≤ Real.exp (4 * ((n : ℝ) + 1) ^ 2) := by
  have hn := Real.add_one_le_exp (n : ℝ)
  have hf := factorial_le_exp_sq n
  have hm := BohrProgression.minkowskiSecondConstant_le_exp n
  have hm0 := BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant_nonneg n
  unfold projectedAxisNormBudget
  calc
    _ ≤ Real.exp n * Real.exp ((n : ℝ) ^ 2) * Real.exp (2 * (n : ℝ) ^ 2) := by
      gcongr
    _ = Real.exp ((n : ℝ) + (n : ℝ) ^ 2 + 2 * (n : ℝ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem projectedAxisDefectBudget_le_exp (n : ℕ) :
    projectedAxisDefectBudget n ≤ Real.exp (4 * ((n : ℝ) + 1) ^ 2) := by
  have hn := Real.add_one_le_exp (n : ℝ)
  have hm := BohrProgression.minkowskiSecondConstant_le_exp n
  have hm0 := BohrLattice.MinkowskiSecondBox.minkowskiSecondConstant_nonneg n
  unfold projectedAxisDefectBudget
  calc
    _ ≤ (Real.exp n) ^ n * Real.exp (2 * (n : ℝ) ^ 2) := by gcongr
    _ = Real.exp ((n : ℝ) * n + 2 * (n : ℝ) ^ 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem projectedAxisNormBudget_add_one_le_exp (n : ℕ) :
    projectedAxisNormBudget n + 1 ≤ Real.exp (5 * ((n : ℝ) + 1) ^ 2) := by
  have h := one_add_le_exp_succ (by positivity : 0 ≤ 4 * ((n : ℝ) + 1) ^ 2)
    (projectedAxisNormBudget_le_exp n)
  calc
    _ ≤ Real.exp (4 * ((n : ℝ) + 1) ^ 2 + 1) := by simpa only [add_comm] using h
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem projectedChart_forwardBudget_le_exp (n : ℕ) :
    1 + (n : ℝ) * n.factorial * (projectedAxisNormBudget n + 1) ^ (n - 1) *
      projectedAxisDefectBudget n ≤ Real.exp (20 * ((n : ℝ) + 1) ^ 3) := by
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hf := factorial_le_exp_sq n
  have hb := projectedAxisNormBudget_add_one_le_exp n
  have hd := projectedAxisDefectBudget_le_exp n
  have hd0 := (projectedAxisDefectBudget_pos n).le
  have hb0 := (projectedAxisNormBudget_pos n).le
  have hp : (projectedAxisNormBudget n + 1) ^ (n - 1) ≤
      (projectedAxisNormBudget n + 1) ^ n :=
    pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
  have hterm : (n : ℝ) * n.factorial * (projectedAxisNormBudget n + 1) ^ (n - 1) *
      projectedAxisDefectBudget n ≤
      Real.exp ((n : ℝ) + (n : ℝ) ^ 2 + n * (5 * ((n : ℝ) + 1) ^ 2) +
        4 * ((n : ℝ) + 1) ^ 2) := by
    calc
      _ ≤ (n : ℝ) * n.factorial * (projectedAxisNormBudget n + 1) ^ n *
          projectedAxisDefectBudget n := by gcongr
      _ ≤ Real.exp n * Real.exp ((n : ℝ) ^ 2) *
          (Real.exp (5 * ((n : ℝ) + 1) ^ 2)) ^ n *
          Real.exp (4 * ((n : ℝ) + 1) ^ 2) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  apply (one_add_le_exp_succ (by positivity) hterm).trans
  apply Real.exp_le_exp.mpr
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  nlinarith

theorem projectedChart_inverseBudget_le_exp (n : ℕ) :
    1 + (n : ℝ) * (projectedAxisNormBudget n + 1) ≤
      Real.exp (20 * ((n : ℝ) + 1) ^ 3) := by
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hb := projectedAxisNormBudget_add_one_le_exp n
  have hb0 := (projectedAxisNormBudget_pos n).le
  have hterm : (n : ℝ) * (projectedAxisNormBudget n + 1) ≤
      Real.exp ((n : ℝ) + 5 * ((n : ℝ) + 1) ^ 2) := by
    calc
      _ ≤ Real.exp n * Real.exp (5 * ((n : ℝ) + 1) ^ 2) := by gcongr
      _ = _ := (Real.exp_add _ _).symm
  apply (one_add_le_exp_succ (by positivity) hterm).trans
  apply Real.exp_le_exp.mpr
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  nlinarith

theorem projectedChart_volumeBudget_le_exp (n : ℕ) :
    (n.factorial : ℝ) * (projectedAxisNormBudget n + 1) ^ n ≤
      Real.exp (20 * ((n : ℝ) + 1) ^ 3) := by
  have hf := factorial_le_exp_sq n
  have hb := projectedAxisNormBudget_add_one_le_exp n
  have hb0 := (projectedAxisNormBudget_pos n).le
  calc
    _ ≤ Real.exp ((n : ℝ) ^ 2) * (Real.exp (5 * ((n : ℝ) + 1) ^ 2)) ^ n := by gcongr
    _ = Real.exp ((n : ℝ) ^ 2 + n * (5 * ((n : ℝ) + 1) ^ 2)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hn0 := Nat.cast_nonneg (α := ℝ) n
      have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
      nlinarith

theorem projectedChart_defectBudget_le_exp (n : ℕ) :
    projectedAxisDefectBudget n ≤ Real.exp (20 * ((n : ℝ) + 1) ^ 3) := by
  apply (projectedAxisDefectBudget_le_exp n).trans
  apply Real.exp_le_exp.mpr
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have hn3 : 0 ≤ (n : ℝ) ^ 3 := by positivity
  nlinarith

end Erdos3

end

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped BigOperators

theorem exists_quantitative_projected_chart {J : Type*} [Fintype J]
    (W : Submodule ℝ (EuclideanSpace ℝ J))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice J) W)] :
    let n := finrank ℝ Wᗮ
    let C : ℝ := 20 * ((n : ℝ) + 1) ^ 3
    ∃ b : Basis (Fin n) ℝ Wᗮ,
      span ℤ (Set.range b) = projectedIntegerLattice W ∧
      (∀ i, 0 < basisAxisScale b i) ∧
      (∀ x, ‖normalizedOrthogonalChart W b x‖ ≤ Real.exp C * ‖x‖) ∧
      (∀ p, ‖(normalizedOrthogonalChart W b).symm p‖ ≤ Real.exp C * ‖p‖) ∧
      Real.exp (-C) ≤
        ZLattice.covolume (latticeSection (standardEuclideanLattice J) W) /
          (∏ i, (basisAxisScale b i : ℝ)) ∧
      ZLattice.covolume (latticeSection (standardEuclideanLattice J) W) /
          (∏ i, (basisAxisScale b i : ℝ)) ≤ Real.exp C := by
  let n := finrank ℝ Wᗮ
  obtain ⟨b, hspan, hK, _, hf, hi, hvlo, hvhi⟩ := exists_normalized_projected_chart W
  refine ⟨b, hspan, hK, ?_, ?_, ?_, ?_⟩
  · intro x
    exact (hf x).trans (mul_le_mul_of_nonneg_right (projectedChart_forwardBudget_le_exp n)
      (norm_nonneg x))
  · intro p
    exact (hi p).trans (mul_le_mul_of_nonneg_right (projectedChart_inverseBudget_le_exp n)
      (norm_nonneg p))
  · apply le_trans _ hvlo
    rw [Real.exp_neg, one_div]
    apply (inv_le_inv₀ (Real.exp_pos _) _).2
    · exact projectedChart_volumeBudget_le_exp n
    · have hB := projectedAxisNormBudget_pos n
      positivity
  · exact hvhi.trans (projectedChart_defectBudget_le_exp n)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MixedPolynomialChart
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule

variable {D I J V : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}

noncomputable def mixedPolynomialPoint (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (o : OrthonormalBasis I ℝ W) (e : J → V →₀ ℕ)
    (a : I → J → ℝ) (z : Fin n → J → ℤ) (x : V → ℝ) : EuclideanSpace ℝ D :=
  (normalizedOrthogonalChart W b).symm
    (orthonormalChart o (fun i => MvPolynomial.eval x (monomialArrayPolynomial e (a i))),
      fun i => MvPolynomial.eval x
        (monomialArrayPolynomial e (fun j => (z i j : ℝ) / basisAxisScale b i)))

theorem mixedPolynomialPoint_small (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (o : OrthonormalBasis I ℝ W) (e : J → V →₀ ℕ)
    (a : I → J → ℝ) (z : Fin n → J → ℤ) (x : V → ℝ) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ p, ‖(normalizedOrthogonalChart W b).symm p‖ ≤ C * ‖p‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (ha : ∀ i, |MvPolynomial.eval x (monomialArrayPolynomial e (a i))| ≤ R)
    (hz : ∀ i, |MvPolynomial.eval x
      (monomialArrayPolynomial e (fun j => (z i j : ℝ) / basisAxisScale b i))| ≤ R) :
    mixedPolynomialPoint W b o e a z x ∈ standardLatticeSmallBox D := by
  let u : I → ℝ := fun i => MvPolynomial.eval x (monomialArrayPolynomial e (a i))
  let v : Fin n → ℝ := fun i => MvPolynomial.eval x
    (monomialArrayPolynomial e (fun j => (z i j : ℝ) / basisAxisScale b i))
  have hu : ‖u‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr (by simpa only [Real.norm_eq_abs] using ha)
  have hv : ‖v‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr (by simpa only [Real.norm_eq_abs] using hz)
  have ho : ‖orthonormalChart o u‖ ≤ (Fintype.card I : ℝ) * R :=
    (orthonormalChart_norm_le o u).trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  have hp : ‖(orthonormalChart o u, v)‖ ≤ ((Fintype.card I : ℝ) + 1) * R := by
    rw [Prod.norm_def]
    apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have hn : ‖mixedPolynomialPoint W b o e a z x‖ ≤ 1 / 4 := by
    apply (hchart (orthonormalChart o u, v)).trans
    exact (mul_le_mul_of_nonneg_left hp hC).trans (by simpa only [mul_assoc] using hsmall)
  intro d
  have hd := PiLp.norm_apply_le (mixedPolynomialPoint W b o e a z x) d
  rw [Real.norm_eq_abs] at hd
  exact (hd.trans hn).trans_lt (by norm_num)

theorem mixedPolynomialPoint_integer (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (o : OrthonormalBasis I ℝ W) (e : J → V →₀ ℕ)
    (a : I → J → ℝ) (z : Fin n → J → ℤ) (x : V → ℤ) :
    mixedPolynomialPoint W b o e a z (fun v => (x v : ℝ)) =
      normalizedLatticePoint W b (orthonormalMixedChart o
        (fun i => MvPolynomial.eval (fun v => (x v : ℝ)) (monomialArrayPolynomial e (a i)),
          fun i => MvPolynomial.eval x (integerMonomialArrayPolynomial e (z i)))) := by
  unfold mixedPolynomialPoint
  simp_rw [integerMonomialArrayPolynomial_normalized_eval]
  rfl

noncomputable def independentPolynomialLaw (μ : I → Measure (J → ℝ))
    (ν : Fin n → Measure (J → ℤ)) : Measure ((I → J → ℝ) × (Fin n → J → ℤ)) :=
  (Measure.pi μ).prod (Measure.pi ν)

omit [Fintype D] [Fintype J] in
theorem independentPolynomialLaw_probability (μ : I → Measure (J → ℝ))
    (ν : Fin n → Measure (J → ℤ)) [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (independentPolynomialLaw μ ν) := by
  unfold independentPolynomialLaw
  infer_instance

theorem independentPolynomialLaw_ae_chart (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (o : OrthonormalBasis I ℝ W) (e : J → V →₀ ℕ) (T : V → ℝ)
    (μ : I → Measure (J → ℝ)) (ν : Fin n → Measure (J → ℤ))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ p, ‖(normalizedOrthogonalChart W b).symm p‖ ≤ C * ‖p‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (hμ : ∀ i, ∀ᵐ a ∂μ i, ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) →
      |MvPolynomial.eval x (monomialArrayPolynomial e a)| ≤ R)
    (hν : ∀ i, ∀ᵐ z ∂ν i, ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) →
      |MvPolynomial.eval x (monomialArrayPolynomial e (fun j => (z j : ℝ) / basisAxisScale b i))| ≤ R) :
    ∀ᵐ p ∂independentPolynomialLaw μ ν, ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) →
      mixedPolynomialPoint W b o e p.1 p.2 x ∈ standardLatticeSmallBox D := by
  have hu := finiteProduct_coordinates_ae μ _ hμ
  have hz := finiteProduct_coordinates_ae ν _ hν
  have hu' := (measurePreserving_fst (μ := Measure.pi μ) (ν := Measure.pi ν)).quasiMeasurePreserving.ae hu
  have hz' := (measurePreserving_snd (μ := Measure.pi μ) (ν := Measure.pi ν)).quasiMeasurePreserving.ae hz
  filter_upwards [hu', hz'] with p hp hq
  intro x hx
  exact mixedPolynomialPoint_small W b o e p.1 p.2 x hC hR hchart hsmall
    (fun i => hp i x hx) (fun i => hq i x hx)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteCubeBlockBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def cubeSliceBlockBound {b g q : ℕ} {C : Type*}
    (s : Fin b → Fin g → FiniteCubeSlice q) (coeff : C → Fin b → ℤ) (c : C) (S : Finset (Fin q)) : ℤ :=
  ∑ a, |coeff c a| * (2 : ℤ) ^ S.card * ∏ j, ((q + 1 : ℕ) : ℤ) * (s a j).radius

theorem cubeSliceBlockSum_bound {b g q : ℕ} {C : Type*}
    (s : Fin b → Fin g → FiniteCubeSlice q) (coeff : C → Fin b → ℤ)
    (J : Finset (Finset (Fin q))) (center : J → ℤ) (x : CubeSliceBlockDomain s C) (S : J) :
    |cubeSliceBlockSum s coeff J center x S - center S| ≤ cubeSliceBlockBound s coeff x.1 S := by
  simp only [cubeSliceBlockSum, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [Fintype.card_fin] using integerBooleanBlockJet_bound
    (fun j => (s a j).coordinates (x.2 a j)) (fun j => (s a j).radius)
    (fun j i => (s a j).coordinates_abs_le (x.2 a j) i) S.val

theorem cubeSliceBlockBound_le_scale {b g q : ℕ} {C : Type*}
    (s : Fin b → Fin g → FiniteCubeSlice q) (coeff : C → Fin b → ℤ) (c : C)
    (H : Fin b → ℝ) {R F K : ℝ} (hR : 0 ≤ R)
    (hcoeff : ∀ a, |(coeff c a : ℝ)| ≤ H a)
    (hradius : ∀ a j, ((s a j).radius : ℝ) ≤ R * (s a j).length)
    (hvolume : ∀ a, H a * ∏ j, ((s a j).length : ℝ) ≤ F * K)
    (S : Finset (Fin q)) (hS : S.card ≤ g) :
    (cubeSliceBlockBound s coeff c S : ℝ) ≤ blockJetScaleBound q g b (R ^ g * F) * K := by
  simp only [cubeSliceBlockBound, Int.cast_sum, Int.cast_mul, Int.cast_abs, Int.cast_pow,
    Int.cast_ofNat, Int.cast_prod, Int.cast_natCast, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ ∑ _a : Fin b, (2 : ℝ) ^ g * ((q + 1 : ℕ) : ℝ) ^ g * (R ^ g * (F * K)) := by
      apply Finset.sum_le_sum
      intro a _
      have hp : (∏ j, ((s a j).radius : ℝ)) ≤ R ^ g * ∏ j, ((s a j).length : ℝ) := by
        calc
          _ ≤ ∏ j, R * ((s a j).length : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => hradius a j)
          _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hc : |(coeff c a : ℝ)| * (∏ j, ((s a j).radius : ℝ)) ≤ R ^ g * (F * K) := by
        calc
          _ ≤ H a * (R ^ g * ∏ j, ((s a j).length : ℝ)) :=
            mul_le_mul (hcoeff a) hp (by positivity) ((abs_nonneg _).trans (hcoeff a))
          _ = R ^ g * (H a * ∏ j, ((s a j).length : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hvolume a) (pow_nonneg hR _)
      have ht := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS)
        (show 0 ≤ ((q + 1 : ℕ) : ℝ) ^ g by positivity)
      have he := mul_le_mul ht hc (by positivity : 0 ≤ |(coeff c a : ℝ)| * ∏ j, ((s a j).radius : ℝ))
        (by positivity : 0 ≤ (2 : ℝ) ^ g * ((q + 1 : ℕ) : ℝ) ^ g)
      convert he using 1
      ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, blockJetScaleBound]; ring

theorem cubeSliceBlockSum_scale_bound {b g q K : ℕ} {C : Type*}
    (s : Fin b → Fin g → FiniteCubeSlice q) (coeff : C → Fin b → ℤ) (H : Fin b → ℝ)
    {O F : ℝ} (hO : 0 ≤ O) (hcoeff : ∀ c a, |(coeff c a : ℝ)| ≤ H a)
    (hroot : ∀ a j, |((s a j).root : ℝ)| ≤ O * (s a j).length)
    (hvolume : ∀ a, H a * ∏ j, ((s a j).length : ℝ) ≤ F * K)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ g)
    (center : J → ℤ) (x : CubeSliceBlockDomain s C) (S : J) :
    |(cubeSliceBlockSum s coeff J center x S : ℝ) - center S| ≤
      blockJetScaleBound q g b ((O + 1) ^ g * F) * K := by
  have hb : |(cubeSliceBlockSum s coeff J center x S : ℝ) - center S| ≤
      (cubeSliceBlockBound s coeff x.1 S : ℝ) := by exact_mod_cast cubeSliceBlockSum_bound s coeff J center x S
  exact hb.trans (cubeSliceBlockBound_le_scale s coeff x.1 H (by linarith : 0 ≤ O + 1)
    (hcoeff x.1) (fun a j => (s a j).radius_relative (hroot a j)) hvolume S (hJ S S.property))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ModerateSliceGeometricApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem cubeRootOffset_relative_bound {I : Type*} {O : ℝ} (hO : 0 ≤ O)
    (c : ℤ) (L : ℕ) (hc : |(c : ℝ)| ≤ O * L) (i : Option I) :
    |(cubeRootOffset c i : ℝ)| + ((1 : ℕ) : ℝ) * L ≤ (O + 1) * L := by
  cases i with
  | none =>
      simp only [cubeRootOffset, Nat.cast_one, one_mul]
      nlinarith
  | some i =>
      simp only [cubeRootOffset, Int.cast_zero, abs_zero, Nat.cast_one, one_mul, zero_add]
      have he := mul_nonneg hO (Nat.cast_nonneg (α := ℝ) L)
      nlinarith

theorem weightedSlice_geometric_approximation {b n q K : ℕ} [NeZero b] [NeZero K]
    (s : Fin b → Fin (n + 1) → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin (n + 1) → ℤ)
    (A W T : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (M : ℕ)
    (hM : ∀ a j, (s a j).modulusBound ≤ M) (hW : ∀ a j, (s a j).weightBound ≤ W)
    (hT : ∀ a j, (s a j).weightLipschitz ≤ T) {O F D E ε : ℝ}
    (hO : 0 ≤ O) (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hroot : ∀ a j, |(root a j : ℝ)| ≤ O * (s a j).length)
    (hupper : ∀ a, (∏ j, ((s a j).length : ℝ)) ≤ F * K)
    (hlower : ∀ a, (K : ℝ) ≤ D * ∏ j, ((s a j).length : ℝ))
    (p : ℕ) (hpower : ∀ a j, (K : ℝ) ≤ E * ((s a j).length : ℝ) ^ p)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card (p * J.card) ≤ b) :
    let U := affinePrimitiveEnvelope (Fin q) A W T M 1
    let Q := affineTorusRadius (Fintype.card (Fin q)) (n + 1) (Fintype.card (Fin b)) (O + 1) F
    let R := affineTorusFactor (Fintype.card (Fin q)) (n + 1) (Fintype.card (Fin b)) (O + 1) F
    let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
    ∃ S : Finset (J → Fin (R * K)),
      (S.card : ℝ) ≤ uniformSpectrumSizeConstant n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) /
          ε ^ max (majorArcSpectrumExponent n J.card) (majorArcLengthExponent n * (p * J.card)) ∧
      (∀ center : J → ℤ, (∑ k, ‖integerGridCoefficient (weightedSliceIntegerSource s root)
          (weightedSliceIntegerSum s root J center) (R * K) k‖) ≤
        uniformSpectrumAbsoluteCap n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card)) ∧
      (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ uniformCharacterDenominatorBound n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ζ ∧
        ∃ (a : J → ℤ) (ξ : J → ℝ),
          (∀ Z, |ξ Z| ≤ 2 * majorArcCoverConstant n J.card U ((R : ℝ) * D) / ζ ^ majorArcCoverExponent n J.card) ∧
          ∀ Z, ((k Z).val : ℝ) / (R * K) = (a Z : ℝ) / d + ξ Z / K) ∧
      ∀ center z : J → ℤ, centeredFundamentalBox Q K center z →
        ‖(((K : ℝ) ^ J.card * finiteImageMass (weightedSliceIntegerSource s root)
            (weightedSliceIntegerSum s root J center) z : ℝ) : ℂ) -
          integerGridApproximation (weightedSliceIntegerSource s root)
            (weightedSliceIntegerSum s root J center) K (R * K) S z‖ ≤ ε := by
  let u (a : Fin b) (j : Fin (n + 1)) := cubeRootOffset (root a j) (I := Fin q)
  let R := affineTorusFactor (Fintype.card (Fin q)) (n + 1) (Fintype.card (Fin b)) (O + 1) F
  have he := affineCube_geometric_approximation s u (fun _ _ _ => 1) A W T hA M 1 hM hW hT
    (fun _ _ _ => by omega) (fun _ _ _ => le_rfl) (by linarith : 0 ≤ O + 1) hD hE hε hε1
    (fun a j i => cubeRootOffset_relative_bound hO (root a j) (s a j).length (hroot a j) i)
    hupper hlower p hpower J hJ (by simpa only [Fintype.card_fin] using hB)
  dsimp only at he
  obtain ⟨S, hS, hcap, hchar, happ⟩ := he
  refine ⟨S, hS, ?_, hchar, ?_⟩
  · intro center
    apply le_trans ?_ hcap
    apply Finset.sum_le_sum
    intro k _
    have heq := weightedSliceIntegerSum_coefficient s root J center (R * K) k
    rw [affineWeightedCubeIntegerSum_coefficient] at heq
    have hn := congrArg norm heq
    simpa only [norm_mul, rectangularGridCharacter_norm, one_mul] using hn.symm.le
  · intro center z hz
    simpa only [u, weightedSliceIntegerSum_mass, weightedSliceIntegerSum_approximation] using happ center z hz

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem moderateSlice_geometric_approximation {b n q K : ℕ} [NeZero b] [NeZero K]
    (c : Fin b → NormalizedScalarCubeSource Empty)
    (s : Fin b → Fin n → NormalizedScalarCubeSource (Fin q))
    (offset : Fin b → ℤ) (stride : Fin b → ℕ) (root : Fin b → Fin n → ℤ)
    (A W T : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (M V : ℕ) (hV : 1 ≤ V)
    (hcM : ∀ a, (c a).modulusBound ≤ M) (hcW : ∀ a, (c a).weightBound ≤ W)
    (hcT : ∀ a, (c a).weightLipschitz ≤ T)
    (hM : ∀ a j, (s a j).modulusBound ≤ M) (hW : ∀ a j, (s a j).weightBound ≤ W)
    (hT : ∀ a j, (s a j).weightLipschitz ≤ T) (ht : ∀ a, 0 < stride a) (htV : ∀ a, stride a ≤ V)
    {O F D E ε : ℝ} (hO : 0 ≤ O) (hD : 0 ≤ D) (hE : 0 ≤ E) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hroot : ∀ a j, |(root a j : ℝ)| ≤ O * (s a j).length)
    (hupper : ∀ a, (|(offset a : ℝ)| + (stride a : ℝ) * (c a).length) *
      (∏ j, ((s a j).length : ℝ)) ≤ F * K)
    (hlower : ∀ a, (K : ℝ) ≤ D * ((c a).length * ∏ j, ((s a j).length : ℝ)))
    (p : ℕ) (hpower : ∀ a j, (K : ℝ) ≤ E * ((s a j).length : ℝ) ^ p)
    (hcpower : ∀ a, (K : ℝ) ≤ E * ((c a).length : ℝ) ^ p)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hB : uniformSpectrumBlockCount n J.card (p * J.card) ≤ b) :
    let U := affinePrimitiveEnvelope (Fin q) A W T M V
    let Q := affineTorusRadius (Fintype.card (Fin q)) n (Fintype.card (Fin b)) (O + 1) F
    let R := affineTorusFactor (Fintype.card (Fin q)) n (Fintype.card (Fin b)) (O + 1) F
    let ζ := uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
    ∃ S : Finset (J → Fin (R * K)),
      (S.card : ℝ) ≤ uniformSpectrumSizeConstant n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) /
          ε ^ max (majorArcSpectrumExponent n J.card) (majorArcLengthExponent n * (p * J.card)) ∧
      (∀ center : J → ℤ, (∑ k, ‖integerGridCoefficient (moderateSliceIntegerSource c s root)
          (moderateSliceIntegerSum c s offset stride root J center) (R * K) k‖) ≤
        uniformSpectrumAbsoluteCap n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card)) ∧
      (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ uniformCharacterDenominatorBound n J.card (p * J.card)
        U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ζ ∧
        ∃ (a : J → ℤ) (ξ : J → ℝ),
          (∀ Z, |ξ Z| ≤ 2 * majorArcCoverConstant n J.card U ((R : ℝ) * D) / ζ ^ majorArcCoverExponent n J.card) ∧
          ∀ Z, ((k Z).val : ℝ) / (R * K) = (a Z : ℝ) / d + ξ Z / K) ∧
      ∀ center z : J → ℤ, centeredFundamentalBox Q K center z →
        ‖(((K : ℝ) ^ J.card * finiteImageMass (moderateSliceIntegerSource c s root)
            (moderateSliceIntegerSum c s offset stride root J center) z : ℝ) : ℂ) -
          integerGridApproximation (moderateSliceIntegerSource c s root)
            (moderateSliceIntegerSum c s offset stride root J center) K (R * K) S z‖ ≤ ε := by
  let u (a : Fin b) (j : Fin n) := cubeRootOffset (root a j) (I := Fin q)
  let R := affineTorusFactor (Fintype.card (Fin q)) n (Fintype.card (Fin b)) (O + 1) F
  have he := affineModerate_geometric_approximation c s offset stride u (fun _ _ _ => 1) A W T hA M V
    hcM hcW hcT hM hW hT (fun _ _ _ => by omega) (fun _ _ _ => hV) ht htV
    (by linarith : 0 ≤ O + 1) hD hE hε hε1
    (fun a j i => cubeRootOffset_relative_bound hO (root a j) (s a j).length (hroot a j) i)
    hupper hlower p hpower hcpower J hJ (by simpa only [Fintype.card_fin] using hB)
  dsimp only at he
  obtain ⟨S, hS, hcap, hchar, happ⟩ := he
  refine ⟨S, hS, ?_, hchar, ?_⟩
  · intro center
    apply le_trans ?_ hcap
    apply Finset.sum_le_sum
    intro k _
    have heq := moderateSliceIntegerSum_coefficient c s offset stride root J center (R * K) k
    rw [affineWeightedModerateIntegerSum_coefficient] at heq
    have hn := congrArg norm heq
    simpa only [norm_mul, rectangularGridCharacter_norm, one_mul] using hn.symm.le
  · intro center z hz
    simpa only [u, moderateSliceIntegerSum_mass, moderateSliceIntegerSum_approximation] using happ center z hz

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ScaledArrayLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule _root_.Set

variable {D : Type*} [Fintype D] {n : ℕ}

noncomputable def normalizedQuotientDensity (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (Ω : Set (EuclideanSpace ℝ D)) (f : W × (Fin n → ℤ) → ℝ) :
    (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ :=
  restrictedChartDensity (normalizedLatticeQuotient W b hb) (normalizedLatticePoint W b ⁻¹' Ω)
    (ZLattice.covolume (latticeSection (standardEuclideanLattice D) W)) f

theorem normalizedQuotientDensity_apply (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    {Ω : Set (EuclideanSpace ℝ D)} (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (f : W × (Fin n → ℤ) → ℝ) {x : W × (Fin n → ℤ)} (hx : normalizedLatticePoint W b x ∈ Ω) :
    normalizedQuotientDensity W b hb Ω f (normalizedLatticeQuotient W b hb x) =
      ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) * f x :=
  restrictedChartDensity_apply _ _ _ _ (normalizedLatticeQuotient_injOn W b hb hΩ) hx

theorem normalizedQuotientDensity_measurable (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (f : W × (Fin n → ℤ) → ℝ) (hf : Measurable f) :
    Measurable (normalizedQuotientDensity W b hb Ω f) :=
  embeddingDensity_measurable _ (normalizedLatticeQuotient_embedding W b hb hΩm hΩ) _ _
    (hf.comp measurable_subtype_coe)

theorem normalizedQuotientDensity_nonneg (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (f : W × (Fin n → ℤ) → ℝ) (hf : ∀ x, 0 ≤ f x) (y) :
    0 ≤ normalizedQuotientDensity W b hb Ω f y :=
  embeddingDensity_nonneg _ (normalizedLatticeQuotient_embedding W b hb hΩm hΩ).injective
    (ZLattice.covolume_pos (latticeSection (standardEuclideanLattice D) W) volume).le _
    (fun x => hf x.val) y

theorem normalizedQuotientDensity_bound (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (f : W × (Fin n → ℤ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ x, ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) * f x ≤ B) (y) :
    normalizedQuotientDensity W b hb Ω f y ≤ B :=
  embeddingDensity_bound _ (normalizedLatticeQuotient_embedding W b hb hΩm hΩ).injective hB _
    (fun x => hf x.val) y

theorem normalizedQuotientDensity_law (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (f : W × (Fin n → ℤ) → ℝ) (hf : ∀ x, normalizedLatticePoint W b x ∉ Ω → f x = 0) :
    Measure.map (normalizedLatticeQuotient W b hb)
      (realDensityMeasure (volume.prod (Measure.count : Measure (Fin n → ℤ))) f) =
      realDensityMeasure μ (normalizedQuotientDensity W b hb Ω f) :=
  restrictedChartDensity_law _ (normalizedLatticeQuotient_measurable W b hb)
    (hΩm.preimage (normalizedLatticePoint_continuous W b).measurable)
    (normalizedLatticeQuotient_embedding W b hb hΩm hΩ) _ μ
    (ZLattice.covolume_pos (latticeSection (standardEuclideanLattice D) W) volume).le
    (normalizedLatticeQuotient_map_restrict W b hb μ hΩm hΩ) f hf

end Erdos3

end

section

namespace Erdos3

open Module Submodule _root_.Set

theorem restrictedChartDensity_recover {X Y : Type*} (q : X → Y) (S : Set X)
    (c : ℝ) (f : X → ℝ) (hinj : Set.InjOn q S) {y : Y}
    (hy : restrictedChartDensity q S c f y ≠ 0) :
    ∃ x, x ∈ S ∧ q x = y ∧ f x ≠ 0 := by
  have hm : y ∈ q '' S := by
    by_contra hn
    exact hy (restrictedChartDensity_zero q S c f hn)
  obtain ⟨x, hx, rfl⟩ := hm
  refine ⟨x, hx, rfl, ?_⟩
  rw [restrictedChartDensity_apply q S c f hinj hx] at hy
  exact (mul_ne_zero_iff.mp hy).2

theorem restrictedChartDensity_nonzero_iff {X Y : Type*} (q : X → Y) (S : Set X)
    (c : ℝ) (hc : c ≠ 0) (f : X → ℝ) (hinj : Set.InjOn q S) (y : Y) :
    restrictedChartDensity q S c f y ≠ 0 ↔ ∃ x, x ∈ S ∧ q x = y ∧ f x ≠ 0 := by
  constructor
  · exact restrictedChartDensity_recover q S c f hinj
  · rintro ⟨x, hx, rfl, hf⟩
    rw [restrictedChartDensity_apply q S c f hinj hx]
    exact mul_ne_zero hc hf

theorem normalizedQuotientDensity_recover {D : Type*} [Fintype D] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    {Ω : Set (EuclideanSpace ℝ D)} (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (f : W × (Fin n → ℤ) → ℝ)
    {y : W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup}
    (hy : normalizedQuotientDensity W b hb Ω f y ≠ 0) :
    ∃ x, normalizedLatticePoint W b x ∈ Ω ∧ normalizedLatticeQuotient W b hb x = y ∧ f x ≠ 0 :=
  restrictedChartDensity_recover _ _ _ _ (normalizedLatticeQuotient_injOn W b hb hΩ) hy

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule _root_.Set

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}

theorem mixedCoefficient_quotient_law (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (e : OrthonormalBasis I ℝ W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : (Fin n) → PMF ℤ)
    (hsupport : ∀ x, mixedCoefficientDensity c w p x ≠ 0 →
      normalizedLatticePoint W b (orthonormalMixedChart e x) ∈ Ω) :
    Measure.map (fun x => normalizedLatticeQuotient W b hb (orthonormalMixedChart e x))
      (mixedCoefficientLaw c w p) =
      realDensityMeasure μ (normalizedQuotientDensity W b hb Ω (orthonormalMixedDensity e c w p)) := by
  change Measure.map (normalizedLatticeQuotient W b hb ∘ orthonormalMixedChart e)
    (mixedCoefficientLaw c w p) = _
  rw [← Measure.map_map (normalizedLatticeQuotient_measurable W b hb) (orthonormalMixedChart e).measurable,
    orthonormalMixedDensity_law e c w hw p]
  apply normalizedQuotientDensity_law W b hb μ hΩm hΩ
  intro x hx
  by_contra hf
  have h := hsupport ((orthonormalMixedChart e).symm x) hf
  rw [(orthonormalMixedChart e).apply_symm_apply] at h
  exact hx h

theorem mixedCoefficient_quotient_density (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (e : OrthonormalBasis I ℝ W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {Ω : Set (EuclideanSpace ℝ D)} (hΩm : MeasurableSet Ω) (hΩ : Ω ⊆ standardLatticeSmallBox D)
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : (Fin n) → PMF ℤ)
    (hsupport : ∀ x, mixedCoefficientDensity c w p x ≠ 0 →
      normalizedLatticePoint W b (orthonormalMixedChart e x) ∈ Ω)
    {B : ℝ} (hB : 0 ≤ B)
    (hcap : ∀ x, ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
      mixedCoefficientDensity c w p x ≤ B) :
    ∃ F : (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ,
      Measurable F ∧ (∀ y, 0 ≤ F y ∧ F y ≤ B) ∧ Integrable F μ ∧ (∫ y, F y ∂μ) = 1 ∧
      Measure.map (fun x => normalizedLatticeQuotient W b hb (orthonormalMixedChart e x))
        (mixedCoefficientLaw c w p) = realDensityMeasure μ F ∧
      ∀ x, mixedCoefficientDensity c w p x ≠ 0 →
        F (normalizedLatticeQuotient W b hb (orthonormalMixedChart e x)) =
          ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
            mixedCoefficientDensity c w p x := by
  let F := normalizedQuotientDensity W b hb Ω (orthonormalMixedDensity e c w p)
  have hFm : Measurable F := normalizedQuotientDensity_measurable W b hb hΩm hΩ _
    (orthonormalMixedDensity_measurable e c w p)
  have hF0 : ∀ y, 0 ≤ F y := normalizedQuotientDensity_nonneg W b hb hΩm hΩ _
    (orthonormalMixedDensity_nonneg e c w hw p)
  have hFB : ∀ y, F y ≤ B := normalizedQuotientDensity_bound W b hb hΩm hΩ _ hB
    (fun x => hcap ((orthonormalMixedChart e).symm x))
  have hlaw := mixedCoefficient_quotient_law W b hb e μ hΩm hΩ c w hw p hsupport
  let : IsProbabilityMeasure (mixedCoefficientLaw c w p) := mixedCoefficientLaw_probability c w hw p
  have hprob : IsProbabilityMeasure (realDensityMeasure μ F) := by
    rw [← hlaw]
    infer_instance
  let : IsProbabilityMeasure (realDensityMeasure μ F) := hprob
  obtain ⟨hFi, hFmass⟩ := boundedDensity_mass μ F hFm hF0 hFB
  refine ⟨F, hFm, fun y => ⟨hF0 y, hFB y⟩, hFi, hFmass, hlaw, ?_⟩
  intro x hx
  have h := normalizedQuotientDensity_apply W b hb hΩ (orthonormalMixedDensity e c w p) (hsupport x hx)
  simpa only [orthonormalMixedDensity, MeasurableEquiv.symm_apply_apply] using h

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule _root_.Set

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W)

noncomputable def canonicalMixedDensity (c w : I → ℝ) (p : Fin n → PMF ℤ) :
    (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ :=
  normalizedQuotientDensity W b hb (standardLatticeSmallBox D) (orthonormalMixedDensity o c w p)

theorem canonicalMixedDensity_measurable (c w : I → ℝ) (p : Fin n → PMF ℤ) :
    Measurable (canonicalMixedDensity W b hb o c w p) :=
  normalizedQuotientDensity_measurable W b hb (standardLatticeSmallBox_isOpen D).measurableSet
    (Subset.rfl) _ (orthonormalMixedDensity_measurable o c w p)

theorem canonicalMixedDensity_apply (c w : I → ℝ) (p : Fin n → PMF ℤ)
    {x : (I → ℝ) × (Fin n → ℤ)}
    (hx : normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D) :
    canonicalMixedDensity W b hb o c w p (normalizedLatticeQuotient W b hb (orthonormalMixedChart o x)) =
      ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) * mixedCoefficientDensity c w p x := by
  exact (normalizedQuotientDensity_apply W b hb (Subset.rfl) (orthonormalMixedDensity o c w p) hx).trans
    (by simp only [orthonormalMixedDensity, MeasurableEquiv.symm_apply_apply])

theorem canonicalMixedDensity_recover (c w : I → ℝ) (p : Fin n → PMF ℤ)
    {y : W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup}
    (hy : canonicalMixedDensity W b hb o c w p y ≠ 0) :
    ∃ x : (I → ℝ) × (Fin n → ℤ),
      normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D ∧
      normalizedLatticeQuotient W b hb (orthonormalMixedChart o x) = y ∧
      mixedCoefficientDensity c w p x ≠ 0 := by
  obtain ⟨x, hx, hq, hf⟩ := normalizedQuotientDensity_recover W b hb (Subset.rfl)
    (orthonormalMixedDensity o c w p) hy
  refine ⟨(orthonormalMixedChart o).symm x, ?_, ?_, hf⟩
  · simpa only [MeasurableEquiv.apply_symm_apply] using hx
  · simpa only [MeasurableEquiv.apply_symm_apply] using hq

theorem canonicalMixedDensity_nonneg
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : Fin n → PMF ℤ) (y) :
    0 ≤ canonicalMixedDensity W b hb o c w p y :=
  normalizedQuotientDensity_nonneg W b hb (standardLatticeSmallBox_isOpen D).measurableSet
    (Subset.rfl) _ (orthonormalMixedDensity_nonneg o c w hw p) y

theorem canonicalMixedDensity_bound
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : Fin n → PMF ℤ) (y) :
    canonicalMixedDensity W b hb o c w p y ≤
      ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) * profileWidthFactor w := by
  have hv := (ZLattice.covolume_pos (latticeSection (standardEuclideanLattice D) W) volume).le
  exact normalizedQuotientDensity_bound W b hb (standardLatticeSmallBox_isOpen D).measurableSet
    (Subset.rfl) _ (mul_nonneg hv (profileWidthFactor_pos w hw).le)
    (fun x => mul_le_mul_of_nonneg_left (mixedCoefficientDensity_width_cap c w hw p ((orthonormalMixedChart o).symm x)) hv) y

theorem canonicalMixedDensity_law
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : Fin n → PMF ℤ)
    (hs : ∀ x, mixedCoefficientDensity c w p x ≠ 0 →
      normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D) :
    Measure.map (fun x => normalizedLatticeQuotient W b hb (orthonormalMixedChart o x))
      (mixedCoefficientLaw c w p) = realDensityMeasure μ (canonicalMixedDensity W b hb o c w p) :=
  mixedCoefficient_quotient_law W b hb o μ (standardLatticeSmallBox_isOpen D).measurableSet
    (Subset.rfl) c w hw p hs

theorem canonicalMixedDensity_mass
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (p : Fin n → PMF ℤ)
    (hs : ∀ x, mixedCoefficientDensity c w p x ≠ 0 →
      normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D) :
    Integrable (canonicalMixedDensity W b hb o c w p) μ ∧
      (∫ y, canonicalMixedDensity W b hb o c w p y ∂μ) = 1 := by
  have hlaw := canonicalMixedDensity_law W b hb o μ c w hw p hs
  let : IsProbabilityMeasure (mixedCoefficientLaw c w p) := mixedCoefficientLaw_probability c w hw p
  let : IsProbabilityMeasure (realDensityMeasure μ (canonicalMixedDensity W b hb o c w p)) := by
    rw [← hlaw]
    infer_instance
  exact boundedDensity_mass μ _ (canonicalMixedDensity_measurable W b hb o c w p)
    (canonicalMixedDensity_nonneg W b hb o c w hw p) (canonicalMixedDensity_bound W b hb o c w hw p)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}

theorem constantCoefficient_quotient_density (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (e : OrthonormalBasis I ℝ W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (δ : Fin n → ℝ) (hδ : ∀ j, 0 < δ j)
    {C R B : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hchart : ∀ p, ‖(normalizedOrthogonalChart W b).symm p‖ ≤ C * ‖p‖)
    (hwR : ∀ i, w i ≤ R) (hδR : ∀ j, δ j ≤ R)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (hvolume : ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) ≤
      B * ∏ j, (basisAxisScale b j : ℝ)) :
    ∃ F : (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ,
      Measurable F ∧
      (∀ y, 0 ≤ F y ∧ F y ≤ B * profileWidthFactor w *
        ∏ j, (8 * (probabilityProfileLipschitz : ℝ) / δ j)) ∧
      Integrable F μ ∧ (∫ y, F y ∂μ) = 1 ∧
      Measure.map (fun x => normalizedLatticeQuotient W b hb (orthonormalMixedChart e x))
        (mixedCoefficientLaw (fun _ => 0) w (latticeConstantMass W b δ hδ)) = realDensityMeasure μ F ∧
      ∀ x, mixedCoefficientDensity (fun _ => 0) w (latticeConstantMass W b δ hδ) x ≠ 0 →
        F (normalizedLatticeQuotient W b hb (orthonormalMixedChart e x)) =
          ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
            mixedCoefficientDensity (fun _ => 0) w (latticeConstantMass W b δ hδ) x := by
  apply mixedCoefficient_quotient_density W b hb e μ
    (standardLatticeSmallBox_isOpen D).measurableSet (Subset.rfl) (fun _ => 0) w hw
    (latticeConstantMass W b δ hδ)
  · intro x hx
    exact constantCoefficient_chart_support W b e w hw δ hδ hC hR hchart hwR hδR hsmall hx
  · exact mul_nonneg (mul_nonneg hB (profileWidthFactor_pos w hw).le)
      (Finset.prod_nonneg (fun j _ => div_nonneg (by positivity) (hδ j).le))
  · intro x
    exact constantCoefficientDensity_cap w hw (fun j => (basisAxisScale b j : ℝ)) δ
      (basisAxisScale_cast_pos b) hδ hB hvolume x

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators

variable {D I J : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}

noncomputable def mixedArrayQuotient (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (o : OrthonormalBasis I ℝ W) (x : (I → J → ℝ) × (Fin n → J → ℤ)) :
    J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup :=
  fun j => normalizedLatticeQuotient W b hb (orthonormalMixedChart o (mixedArrayRegroup I (Fin n) J x j))

omit [Fintype J] in
theorem mixedArrayQuotient_measurable (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (o : OrthonormalBasis I ℝ W) : Measurable (mixedArrayQuotient (J := J) W b hb o) := by
  apply Measurable.of_eval
  intro j
  exact (normalizedLatticeQuotient_measurable W b hb).comp
    ((orthonormalMixedChart o).measurable.comp
      ((measurable_pi_apply j).comp (mixedArrayRegroup I (Fin n) J).measurable))

theorem mixedArray_quotient_density (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (o : OrthonormalBasis I ℝ W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Fin n → J → PMF ℤ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (hcw : ∀ i j, |c i j| + w i j ≤ R)
    (hp : ∀ i j k, k ∈ (p i j).support → |(k : ℝ) / basisAxisScale b i| ≤ R) :
    ∃ F : (J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ,
      Measurable F ∧
      (∀ y, 0 ≤ F y ∧ F y ≤ ∏ j, ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
        profileWidthFactor (fun i => w i j)) ∧
      Integrable F (Measure.pi (fun _ : J => μ)) ∧
      (∫ y, F y ∂Measure.pi (fun _ : J => μ)) = 1 ∧
      Measure.map (mixedArrayQuotient W b hb o) (mixedScalarArrayLaw c w p) =
        realDensityMeasure (Measure.pi (fun _ : J => μ)) F ∧
      ∀ x, (∀ j, mixedCoefficientDensity (fun i => c i j) (fun i => w i j) (fun i => p i j)
          (mixedArrayRegroup I (Fin n) J x j) ≠ 0) →
        F (mixedArrayQuotient W b hb o x) =
          ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) ^ Fintype.card J *
            ∏ j, mixedCoefficientDensity (fun i => c i j) (fun i => w i j) (fun i => p i j)
              (mixedArrayRegroup I (Fin n) J x j) := by
  classical
  have hv := (ZLattice.covolume_pos (latticeSection (standardEuclideanLattice D) W) volume).le
  have hs (j : J) := mixedCoefficient_quotient_density W b hb o μ
    (standardLatticeSmallBox_isOpen D).measurableSet (Subset.rfl)
    (fun i => c i j) (fun i => w i j) (fun i => hw i j) (fun i => p i j)
    (mixedCoefficient_small_support W b o hC hR hchart hsmall _ _ (fun i => hw i j)
      (fun i => hcw i j) _ (fun i k hk => hp i j k hk))
    (mul_nonneg hv (profileWidthFactor_pos _ (fun i => hw i j)).le)
    (fun x => mul_le_mul_of_nonneg_left
      (mixedCoefficientDensity_width_cap _ _ (fun i => hw i j) _ x) hv)
  choose f hfm hfB hfi hf1 hflaw hfval using hs
  let F := fun y : J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup =>
    ∏ j, f j (y j)
  have hFm : Measurable F := Finset.measurable_prod _ (fun j _ => (hfm j).comp (measurable_pi_apply j))
  have hFi : Integrable F (Measure.pi (fun _ : J => μ)) := Integrable.fintype_prod_dep hfi
  refine ⟨F, hFm, ?_, hFi, ?_, ?_, ?_⟩
  · intro y
    exact ⟨Finset.prod_nonneg (fun j _ => (hfB j (y j)).1),
      Finset.prod_le_prod₀ (fun j _ => (hfB j (y j)).1) (fun j _ => (hfB j (y j)).2)⟩
  · change (∫ y, (∏ j, f j (y j)) ∂Measure.pi (fun _ : J => μ)) = 1
    rw [integral_fintype_prod_eq_prod]
    simp only [hf1, Finset.prod_const_one]
  · let q := fun x => normalizedLatticeQuotient W b hb (orthonormalMixedChart o x)
    have hq : Measurable q := (normalizedLatticeQuotient_measurable W b hb).comp (orthonormalMixedChart o).measurable
    have hqa : Measurable (fun x : J → (I → ℝ) × (Fin n → ℤ) => fun j => q (x j)) :=
      Measurable.of_eval (fun coordinate => hq.comp (measurable_pi_apply coordinate))
    have houtput : ∀ j, SigmaFinite
        (Measure.map q (mixedCoefficientLaw (fun i => c i j) (fun i => w i j) (fun i => p i j))) := by
      intro j
      rw [show Measure.map q (mixedCoefficientLaw (fun i => c i j) (fun i => w i j) (fun i => p i j)) =
        realDensityMeasure μ (f j) from hflaw j]
      let : IsFiniteMeasure (realDensityMeasure μ (f j)) :=
        realDensityMeasure_finite μ (f j) (hfi j) (fun y => (hfB j y).1)
      exact IsFiniteMeasure.toSigmaFinite _
    change Measure.map ((fun x j => q (x j)) ∘ mixedArrayRegroup I (Fin n) J) (mixedScalarArrayLaw c w p) = _
    rw [← Measure.map_map hqa (mixedArrayRegroup I (Fin n) J).measurable, mixedScalarArrayLaw_regroup c w hw p]
    rw [Measure.pi_map_pi
      (μ := fun j : J => mixedCoefficientLaw (fun i => c i j) (fun i => w i j) (fun i => p i j))
      (f := fun _ : J => q) (hμ := houtput) (fun _ => hq.aemeasurable)]
    simp_rw [show ∀ j, Measure.map q (mixedCoefficientLaw (fun i => c i j) (fun i => w i j) (fun i => p i j)) =
      realDensityMeasure μ (f j) from hflaw]
    exact realDensityMeasure_pi (fun _ : J => μ) f hfi (fun j y => (hfB j y).1)
  · intro x hx
    change (∏ j, f j (normalizedLatticeQuotient W b hb (orthonormalMixedChart o (mixedArrayRegroup I (Fin n) J x j)))) = _
    simp_rw [hfval _ _ (hx _)]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators

noncomputable def constantChartDistortion (n : ℕ) : ℝ := Real.exp (20 * ((n : ℝ) + 1) ^ 3)

noncomputable def constantChartWidth (a n : ℕ) : ℝ :=
  1 / (8 * constantChartDistortion n * ((a : ℝ) + 1))

theorem constantChartWidth_pos (a n : ℕ) : 0 < constantChartWidth a n := by
  unfold constantChartWidth constantChartDistortion
  positivity

theorem constantChartWidth_small (a n : ℕ) :
    constantChartDistortion n * ((a : ℝ) + 1) * constantChartWidth a n ≤ 1 / 4 := by
  have hC : constantChartDistortion n ≠ 0 := Real.exp_ne_zero _
  have ha : (a : ℝ) + 1 ≠ 0 := by positivity
  calc
    constantChartDistortion n * ((a : ℝ) + 1) * constantChartWidth a n = 1 / 8 := by
      unfold constantChartWidth
      field_simp [hC, ha]
    _ ≤ 1 / 4 := by norm_num

noncomputable def constantChartDensityCap (a n : ℕ) : ℝ :=
  constantChartDistortion n * (constantChartWidth a n)⁻¹ ^ a *
    (8 * (probabilityProfileLipschitz : ℝ) / constantChartWidth a n) ^ n

theorem constantChartDensityCap_nonneg (a n : ℕ) : 0 ≤ constantChartDensityCap a n := by
  unfold constantChartDensityCap constantChartDistortion
  have hR := constantChartWidth_pos a n
  positivity

theorem exists_uniform_constant_quotient_density {D I : Type*} [Fintype D] [Fintype I]
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (e : OrthonormalBasis I ℝ W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    let a := Fintype.card I
    let n := finrank ℝ Wᗮ
    let R := constantChartWidth a n
    ∃ (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
      (F : (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ),
      Measurable F ∧ (∀ y, 0 ≤ F y ∧ F y ≤ constantChartDensityCap a n) ∧
      Integrable F μ ∧ (∫ y, F y ∂μ) = 1 ∧
      Measure.map (fun x => normalizedLatticeQuotient W b hb (orthonormalMixedChart e x))
        (mixedCoefficientLaw (fun _ => 0) (fun _ => R)
          (latticeConstantMass W b (fun _ => R) (fun _ => constantChartWidth_pos a n))) =
        realDensityMeasure μ F ∧
      ∀ x, mixedCoefficientDensity (fun _ => 0) (fun _ => R)
          (latticeConstantMass W b (fun _ => R) (fun _ => constantChartWidth_pos a n)) x ≠ 0 →
        F (normalizedLatticeQuotient W b hb (orthonormalMixedChart e x)) =
          ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
            mixedCoefficientDensity (fun _ => 0) (fun _ => R)
              (latticeConstantMass W b (fun _ => R) (fun _ => constantChartWidth_pos a n)) x := by
  dsimp only
  let a := Fintype.card I
  let n := finrank ℝ Wᗮ
  let C := constantChartDistortion n
  let R := constantChartWidth a n
  have hR : 0 < R := constantChartWidth_pos a n
  have hC : 0 < C := Real.exp_pos _
  obtain ⟨b, hb, _, _, hi, _, hv⟩ := exists_quantitative_projected_chart W
  have hvol : ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) ≤
      C * ∏ j, (basisAxisScale b j : ℝ) :=
    (div_le_iff₀ (Finset.prod_pos (fun j _ => basisAxisScale_cast_pos b j))).mp hv
  obtain ⟨F, hFm, hFB, hFi, hFmass, hFlaw, hFvalue⟩ := constantCoefficient_quotient_density W b hb e μ
    (fun _ => R) (fun _ => hR) (fun _ => R) (fun _ => hR) hC.le hR.le hC.le hi
    (fun _ => le_rfl) (fun _ => le_rfl) (constantChartWidth_small a n) hvol
  refine ⟨b, hb, F, hFm, ?_, hFi, hFmass, hFlaw, hFvalue⟩
  intro y
  simpa only [profileWidthFactor, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    constantChartDensityCap] using hFB y

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule

theorem scaledCoefficientDensity_product_law {J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (c w : J → ℝ) (hw : ∀ j, 0 < w j) :
    realDensityMeasure volume (scaledCoefficientDensity e T c w) =
      Measure.pi (fun j => affineCoefficientMeasure (c j / monomialScale T (e j))
        (w j / monomialScale T (e j))) := by
  symm
  exact independentCoordinateDensity_measure
    (fun j => affineProbabilityProfile (c j / monomialScale T (e j)) (w j / monomialScale T (e j)))
    (fun j => affineProbabilityProfile_integrable _ (div_pos (hw j) (monomialScale_pos T hT (e j))))
    (fun j => affineProbabilityProfile_nonneg _ (div_pos (hw j) (monomialScale_pos T hT (e j))))
    (fun j => affineProbabilityProfile_integral _ (div_pos (hw j) (monomialScale_pos T hT (e j))))

theorem scaledArrayLaw_rows {I J V : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v)
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Fin n → J → PMF ℤ) :
    independentPolynomialLaw
      (fun i => realDensityMeasure volume (scaledCoefficientDensity e T (c i) (w i)))
      (fun i => Measure.pi (fun j => (p i j).toMeasure)) =
    mixedScalarArrayLaw (fun i j => c i j / monomialScale T (e j))
      (fun i j => w i j / monomialScale T (e j)) p := by
  unfold independentPolynomialLaw mixedScalarArrayLaw
  simp_rw [scaledCoefficientDensity_product_law e T hT _ _ (hw _)]

theorem scaledProfile_div_bound {c w S R : ℝ} (hw : 0 ≤ w) (hS : 1 ≤ S) (hb : |c| + w ≤ R) :
    |c / S| + w / S ≤ R := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  rw [abs_div, abs_of_pos hS0, ← add_div]
  apply (div_le_self (add_nonneg (abs_nonneg _) hw) hS).trans hb

theorem scaledAbs_le_of_bound {a S R : ℝ} (hS : 1 ≤ S) (hb : |a| * S ≤ R) : |a| ≤ R := by
  calc
    |a| = |a| * 1 := (mul_one _).symm
    _ ≤ |a| * S := mul_le_mul_of_nonneg_left hS (abs_nonneg a)
    _ ≤ R := hb

theorem scaledArray_quotient_density {D I J V : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D))
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (b : Basis (Fin n) ℝ Wᗮ) (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (o : OrthonormalBasis I ℝ W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 1 ≤ T v)
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Fin n → J → PMF ℤ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (hcw : ∀ i j, |c i j| + w i j ≤ R)
    (hp : ∀ i j k, k ∈ (p i j).support →
      |(k : ℝ) / basisAxisScale b i| * monomialScale T (e j) ≤ R) :
    ∃ F : (J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ,
      Measurable F ∧ (∀ y, 0 ≤ F y) ∧ Integrable F (Measure.pi (fun _ : J => μ)) ∧
      (∫ y, F y ∂Measure.pi (fun _ : J => μ)) = 1 ∧
      Measure.map (mixedArrayQuotient W b hb o)
        (independentPolynomialLaw
          (fun i => realDensityMeasure volume (scaledCoefficientDensity e T (c i) (w i)))
          (fun i => Measure.pi (fun j => (p i j).toMeasure))) =
        realDensityMeasure (Measure.pi (fun _ : J => μ)) F := by
  have hT0 : ∀ v, 0 < T v := fun v => lt_of_lt_of_le zero_lt_one (hT v)
  obtain ⟨F, hFm, hFB, hFi, hF1, hFlaw, _⟩ := mixedArray_quotient_density W b hb o μ
    (fun i j => c i j / monomialScale T (e j)) (fun i j => w i j / monomialScale T (e j))
    (fun i j => div_pos (hw i j) (monomialScale_pos T hT0 (e j))) p hC hR hchart hsmall
    (fun i j => scaledProfile_div_bound (hw i j).le (one_le_monomialScale T hT (e j)) (hcw i j))
    (fun i j k hk => scaledAbs_le_of_bound (one_le_monomialScale T hT (e j)) (hp i j k hk))
  refine ⟨F, hFm, fun y => (hFB y).1, hFi, hF1, ?_⟩
  rw [scaledArrayLaw_rows e T hT0 c w hw p]
  exact hFlaw

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientProductHaar
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

theorem coefficientCoordinateTorus_measurePreserving {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [∀ s : CoefficientSlot K m, MeasurableSpace (SubspaceArrayTorus Unit (U s.1))]
    [∀ s : CoefficientSlot K m, BorelSpace (SubspaceArrayTorus Unit (U s.1))]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ s : CoefficientSlot K m, Measure (SubspaceArrayTorus Unit (U s.1)))
    [∀ s, (ν s).IsAddLeftInvariant] [∀ s, IsProbabilityMeasure (ν s)] :
    MeasurePreserving (coefficientCoordinateTorus U) μ (Measure.pi ν) := by
  let _ := coefficientCoordinateTori_compact (K := K) U
  let _ : μ.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := μ) Set.univ isCompact_univ (by simp) }
  let _ : (Measure.pi ν).IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := Measure.pi ν) Set.univ isCompact_univ (by simp) }
  exact AddMonoidHom.measurePreserving (coefficientCoordinateTorus_continuous U)
    (coefficientCoordinateTorus_surjective U) (by simp)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoefficientCoordinateEquiv
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {K : Type*} {m : ℕ} {J : Fin m → Type*}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

theorem coefficientCoordinateTorus_injective :
    Function.Injective (coefficientCoordinateTorus (K := K) U) := by
  intro x y h
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) y
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  intro s i
  have hs := QuotientAddGroup.eq_iff_sub_mem.mp (congrFun h s)
  exact hs () i

noncomputable def coefficientCoordinateEquiv :
    CoefficientTorus (K := K) U ≃+ CoefficientCoordinateTori (K := K) U :=
  AddEquiv.ofBijective (coefficientCoordinateTorus U)
    ⟨coefficientCoordinateTorus_injective U, coefficientCoordinateTorus_surjective U⟩

theorem coefficientCoordinateEquiv_apply (x : CoefficientTorus (K := K) U) :
    coefficientCoordinateEquiv U x = coefficientCoordinateTorus U x := rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SmoothModerateBlockLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

abbrev SmoothCubeBlockDomain {b g q M : ℕ} {B T : ℝ≥0}
    (s : Fin b → Fin g → SmoothCubeSlice q M B T) := ∀ a j, (s a j).Domain

noncomputable def smoothCubeBlockSource {b g q M : ℕ} {B T : ℝ≥0}
    (s : Fin b → Fin g → SmoothCubeSlice q M B T)
    (hmass : ∀ a j, 0 < ∑ x, (s a j).sliceWeight x) : FiniteProbabilityWeights (SmoothCubeBlockDomain s) :=
  FiniteProbabilityWeights.pi (fun a => FiniteProbabilityWeights.pi (fun j => (s a j).law (hmass a j)))

noncomputable def smoothCubeBlockSum {b g q M : ℕ} {B T : ℝ≥0}
    (s : Fin b → Fin g → SmoothCubeSlice q M B T) (J : Finset (Finset (Fin q)))
    (center : J → ℤ) (x : SmoothCubeBlockDomain s) : J → ℤ :=
  center + ∑ a, fun Z : J => integerBooleanBlockJet (fun j => (s a j).finiteSlice.coordinates (x a j)) Z

theorem smoothCubeBlockSource_normalized {b g q M : ℕ} {B T : ℝ≥0}
    (s : Fin b → Fin g → SmoothCubeSlice q M B T)
    (hmass : ∀ a j, 0 < ∑ x, (s a j).sliceWeight x) (hB : 0 < B)
    (hlong : ∀ a j, scalarCubeNormalizationThreshold (Fin q) M B T ≤ (s a j).length) :
    weightedSliceIntegerSource (fun a j => (s a j).normalized hB (hlong a j))
      (fun a j => (s a j).root) = smoothCubeBlockSource s hmass := by
  unfold weightedSliceIntegerSource smoothCubeBlockSource
  congr 1
  funext a
  congr 1
  funext j
  exact (s a j).normalized_sliceWeights hB (hlong a j) (hmass a j)

theorem smoothCubeBlockSum_normalized {b g q M : ℕ} {B T : ℝ≥0}
    (s : Fin b → Fin g → SmoothCubeSlice q M B T) (hB : 0 < B)
    (hlong : ∀ a j, scalarCubeNormalizationThreshold (Fin q) M B T ≤ (s a j).length)
    (J : Finset (Finset (Fin q))) :
    weightedSliceIntegerSum (fun a j => (s a j).normalized hB (hlong a j))
      (fun a j => (s a j).root) J = smoothCubeBlockSum s J := rfl

theorem smoothCubeBlockSum_support {b g q M K : ℕ} {B T : ℝ≥0}
    (s : Fin b → Fin g → SmoothCubeSlice q M B T) {O F : ℝ} (hO : 0 ≤ O)
    (hroot : ∀ a j, |((s a j).root : ℝ)| ≤ O * (s a j).length)
    (hupper : ∀ a, (∏ j, ((s a j).length : ℝ)) ≤ F * K)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ g)
    (center : J → ℤ) (x : SmoothCubeBlockDomain s) (Z : J) :
    |(smoothCubeBlockSum s J center x Z : ℝ) - center Z| ≤
      (affineTorusRadius q g b (O + 1) F : ℝ) * K := by
  let fs := fun a j => (s a j).finiteSlice
  let coeff := fun (_ : Unit) (_ : Fin b) => (1 : ℤ)
  have hradius (a : Fin b) (j : Fin g) :
      ((fs a j).radius : ℝ) ≤ (((q + 1 : ℕ) : ℝ) * (O + 1)) * (fs a j).length := by
    apply ((s a j).finiteSlice.radius_relative (hroot a j)).trans
    have hq : (1 : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le q))
    have h := mul_le_mul_of_nonneg_right hq
      (show 0 ≤ (O + 1) * (fs a j).length by positivity)
    simpa only [one_mul, mul_assoc] using h
  have hbound := cubeSliceBlockSum_bound fs coeff J center ((), x) Z
  have hscale := cubeSliceBlockBound_le_scale fs coeff () (fun _ => 1)
    (show 0 ≤ ((q + 1 : ℕ) : ℝ) * (O + 1) by positivity)
    (fun _ => by norm_num [coeff]) hradius
    (fun a => by simpa only [one_mul, fs, SmoothCubeSlice.finiteSlice] using hupper a)
    Z (hJ Z Z.property)
  have hraw : |(smoothCubeBlockSum s J center x Z : ℝ) - center Z| ≤
      (cubeSliceBlockBound fs coeff () Z : ℝ) := by
    exact_mod_cast (show |smoothCubeBlockSum s J center x Z - center Z| ≤
      cubeSliceBlockBound fs coeff () Z from by
        simpa only [cubeSliceBlockSum, coeff, one_mul, smoothCubeBlockSum, fs] using hbound)
  exact (hraw.trans hscale).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg K))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

abbrev SmoothModerateBlockDomain {b g q M : ℕ} {B T : ℝ≥0}
    (c : Fin b → SmoothCoefficientSlice M B T) (s : Fin b → Fin g → SmoothCubeSlice q M B T) :=
  ∀ a, (c a).Domain × (∀ j, (s a j).Domain)

noncomputable def smoothModerateBlockSource {b g q M : ℕ} {B T : ℝ≥0}
    (c : Fin b → SmoothCoefficientSlice M B T) (s : Fin b → Fin g → SmoothCubeSlice q M B T)
    (hcmass : ∀ a, 0 < ∑ x, (c a).sliceWeight x) (hmass : ∀ a j, 0 < ∑ x, (s a j).sliceWeight x) :
    FiniteProbabilityWeights (SmoothModerateBlockDomain c s) :=
  FiniteProbabilityWeights.pi (fun a => ((c a).law (hcmass a)).prod
    (FiniteProbabilityWeights.pi (fun j => (s a j).law (hmass a j))))

noncomputable def smoothModerateBlockSum {b g q M : ℕ} {B T : ℝ≥0}
    (c : Fin b → SmoothCoefficientSlice M B T) (s : Fin b → Fin g → SmoothCubeSlice q M B T)
    (offset : Fin b → ℤ) (stride : Fin b → ℕ) (J : Finset (Finset (Fin q)))
    (center : J → ℤ) (x : SmoothModerateBlockDomain c s) : J → ℤ :=
  center + ∑ a, fun Z : J => (offset a + (stride a : ℤ) * (x a).1.val) *
    integerBooleanBlockJet (fun j => (s a j).finiteSlice.coordinates ((x a).2 j)) Z

theorem smoothModerateBlockSource_normalized {b g q M : ℕ} {B T : ℝ≥0}
    (c : Fin b → SmoothCoefficientSlice M B T) (s : Fin b → Fin g → SmoothCubeSlice q M B T)
    (hcmass : ∀ a, 0 < ∑ x, (c a).sliceWeight x) (hmass : ∀ a j, 0 < ∑ x, (s a j).sliceWeight x)
    (hB : 0 < B) (hclong : ∀ a, scalarCubeNormalizationThreshold Empty M B T ≤ (c a).length)
    (hlong : ∀ a j, scalarCubeNormalizationThreshold (Fin q) M B T ≤ (s a j).length) :
    moderateSliceIntegerSource (fun a => (c a).normalized hB (hclong a))
      (fun a j => (s a j).normalized hB (hlong a j)) (fun a j => (s a j).root) =
        smoothModerateBlockSource c s hcmass hmass := by
  unfold moderateSliceIntegerSource smoothModerateBlockSource
  congr 1
  funext a
  unfold moderateSliceWeights
  apply congrArg₂ FiniteProbabilityWeights.prod
  · exact (c a).normalized_coefficientWeights hB (hclong a) (hcmass a)
  · congr 1
    funext j
    exact (s a j).normalized_sliceWeights hB (hlong a j) (hmass a j)

theorem smoothModerateBlockSum_normalized {b g q M : ℕ} {B T : ℝ≥0}
    (c : Fin b → SmoothCoefficientSlice M B T) (s : Fin b → Fin g → SmoothCubeSlice q M B T)
    (hB : 0 < B) (hclong : ∀ a, scalarCubeNormalizationThreshold Empty M B T ≤ (c a).length)
    (hlong : ∀ a j, scalarCubeNormalizationThreshold (Fin q) M B T ≤ (s a j).length)
    (offset : Fin b → ℤ) (stride : Fin b → ℕ) (J : Finset (Finset (Fin q))) :
    moderateSliceIntegerSum (fun a => (c a).normalized hB (hclong a))
      (fun a j => (s a j).normalized hB (hlong a j)) offset stride (fun a j => (s a j).root) J =
        smoothModerateBlockSum c s offset stride J := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModerateSliceTensorApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem jointRetainedExpansion_card_le_product {D : Type*} [Fintype D] [DecidableEq D]
    {A : D → Type*} (S : ∀ d, Finset (A d)) (B : D → ℝ)
    (hB : ∀ d, ((S d).card : ℝ) ≤ B d) :
    (Fintype.card (∀ d, S d) : ℝ) ≤ ∏ d, B d := by
  rw [jointRetainedExpansion_count, Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hB d)

theorem independentPeriodTensor_coefficient_mass {D : Type*} [Fintype D] [DecidableEq D]
    {X J : D → Type*} [∀ d, Fintype (X d)] [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → J d → ℤ)
    (K M : D → ℕ) [∀ d, NeZero (M d)] (S : ∀ d, Finset (J d → Fin (M d)))
    {C : ℝ} (hKM : ∀ d, K d ≤ M d)
    (hcap : ∀ d, (∑ k, ‖integerGridCoefficient (p d) (Y d) (M d) k‖) ≤ C) :
    (∑ a : ∀ d, S d, ‖∏ d, integerRetainedCoefficient (p d) (Y d) (K d) (M d) (a d)‖) ≤
      C ^ Fintype.card D := by
  apply jointRetainedExpansion_mass_bound
  intro d
  exact integerRetainedCoefficient_mass_le (p d) (Y d) (K d) (M d) (S d) (hKM d) (hcap d)

theorem independentPeriodTensor_approximation {D : Type*} [Fintype D] [DecidableEq D]
    {X J : D → Type*} [∀ d, Fintype (X d)] [∀ d, Fintype (J d)] [∀ d, DecidableEq (J d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (Y : ∀ d, X d → J d → ℤ)
    (K M : D → ℕ) [∀ d, NeZero (M d)] (S : ∀ d, Finset (J d → Fin (M d)))
    (z : ∀ d, J d → ℤ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hKM : ∀ d, K d ≤ M d)
    (hcap : ∀ d, (∑ k, ‖integerGridCoefficient (p d) (Y d) (M d) k‖) ≤ C)
    (herr : ∀ d, ‖(((K d : ℝ) ^ Fintype.card (J d) *
        finiteImageMass (p d) (Y d) (z d) : ℝ) : ℂ) -
      integerGridApproximation (p d) (Y d) (K d) (M d) (S d) (z d)‖ ≤
        jointGridAxisTolerance (Fintype.card D) (C + 1) ε) :
    ‖(((∏ d, (K d : ℝ) ^ Fintype.card (J d)) *
      finiteImageMass (FiniteProbabilityWeights.pi p) (fun x d => Y d (x d)) z : ℝ) : ℂ) -
        jointRetainedExpansion S (fun d => integerRetainedCoefficient (p d) (Y d) (K d) (M d))
          (fun d k w => star (rectangularGridCharacter (M d) k w)) z‖ ≤ ε := by
  have hC1 : 1 ≤ C + 1 := by linarith
  have hs := jointGridAxisTolerance_spec (Fintype.card D) (by linarith : 0 ≤ C + 1) hε
  have happ (d) := integerGridApproximation_norm_le (p d) (Y d) (K d) (M d) (S d)
    (z d) (hKM d) (hcap d)
  have hexact (d) : ‖(((K d : ℝ) ^ Fintype.card (J d) *
      finiteImageMass (p d) (Y d) (z d) : ℝ) : ℂ)‖ ≤ C + 1 := by
    let f := integerGridApproximation (p d) (Y d) (K d) (M d) (S d) (z d)
    let a : ℂ := ((K d : ℝ) ^ Fintype.card (J d) * finiteImageMass (p d) (Y d) (z d) : ℝ)
    change ‖a‖ ≤ C + 1
    calc
      ‖a‖ = ‖(a - f) + f‖ := by rw [sub_add_cancel]
      _ ≤ ‖a - f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ jointGridAxisTolerance (Fintype.card D) (C + 1) ε + C := add_le_add (herr d) (happ d)
      _ ≤ C + 1 := by linarith [hs.2.1]
  rw [jointRetainedExpansion_eq_product]
  simp_rw [← integerGridApproximation_eq_sum]
  exact (scaledImageMass_pi_approximation p Y z (fun d => (K d : ℝ) ^ Fintype.card (J d))
    (fun d => integerGridApproximation (p d) (Y d) (K d) (M d) (S d) (z d))
    hC1 hs.1.le hexact (fun d => (happ d).trans (by linarith)) herr).trans hs.2.2

noncomputable def finiteFamilyCap {D : Type*} [Fintype D] (C : D → ℝ) : ℝ :=
  ∑ d, max 0 (C d)

theorem finiteFamilyCap_nonneg {D : Type*} [Fintype D] (C : D → ℝ) : 0 ≤ finiteFamilyCap C :=
  Finset.sum_nonneg (fun _d _ => le_max_left _ _)

theorem le_finiteFamilyCap {D : Type*} [Fintype D] (C : D → ℝ) (d : D) : C d ≤ finiteFamilyCap C := by
  classical
  exact (le_max_right _ _).trans (Finset.single_le_sum (fun e _ => le_max_left 0 (C e)) (Finset.mem_univ d))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedSliceTensor_approximation {D : Type*} [Fintype D] [DecidableEq D]
    (b n q K : D → ℕ) [∀ d, NeZero (b d)] [∀ d, NeZero (K d)]
    (s : ∀ d, Fin (b d) → Fin (n d + 1) → NormalizedScalarCubeSource (Fin (q d)))
    (root : ∀ d, Fin (b d) → Fin (n d + 1) → ℤ)
    (A W T : D → ℝ≥0) (hA : ∀ d, LipschitzWith (A d) Real.smoothTransition) (M : D → ℕ)
    (hM : ∀ d a j, (s d a j).modulusBound ≤ M d)
    (hW : ∀ d a j, (s d a j).weightBound ≤ W d)
    (hT : ∀ d a j, (s d a j).weightLipschitz ≤ T d) (O F V E : D → ℝ)
    (hO : ∀ d, 0 ≤ O d) (hV : ∀ d, 0 ≤ V d) (hE : ∀ d, 0 ≤ E d)
    (hroot : ∀ d a j, |(root d a j : ℝ)| ≤ O d * (s d a j).length)
    (hupper : ∀ d a, (∏ j, ((s d a j).length : ℝ)) ≤ F d * K d)
    (hlower : ∀ d a, (K d : ℝ) ≤ V d * ∏ j, ((s d a j).length : ℝ))
    (p : D → ℕ) (hpower : ∀ d a j, (K d : ℝ) ≤ E d * ((s d a j).length : ℝ) ^ p d)
    (J : ∀ d, Finset (Finset (Fin (q d)))) (hJ : ∀ d S, S ∈ J d → S.card ≤ n d + 1)
    (hB : ∀ d, uniformSpectrumBlockCount (n d) (J d).card (p d * (J d).card) ≤ b d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let U := fun d => affinePrimitiveEnvelope (Fin (q d)) (A d) (W d) (T d) (M d) 1
    let Q := fun d => affineTorusRadius (Fintype.card (Fin (q d))) (n d + 1)
      (Fintype.card (Fin (b d))) (O d + 1) (F d)
    let R := fun d => affineTorusFactor (Fintype.card (Fin (q d))) (n d + 1)
      (Fintype.card (Fin (b d))) (O d + 1) (F d)
    let C := finiteFamilyCap (fun d => uniformSpectrumAbsoluteCap (n d) (J d).card
      (p d * (J d).card) (U d) ((R d : ℝ) * V d) (((R d : ℝ) * E d) ^ (J d).card))
    let δ := jointGridAxisTolerance (Fintype.card D) (C + 1) ε
    let ζ := fun d => uniformBlockRetainedBias (n d) (J d).card (p d * (J d).card)
      (U d) ((R d : ℝ) * V d) (((R d : ℝ) * E d) ^ (J d).card) δ
    ∃ S : ∀ d, Finset (J d → Fin (R d * K d)),
      (Fintype.card (∀ d, S d) : ℝ) ≤ ∏ d,
        uniformSpectrumSizeConstant (n d) (J d).card (p d * (J d).card)
          (U d) ((R d : ℝ) * V d) (((R d : ℝ) * E d) ^ (J d).card) /
            δ ^ max (majorArcSpectrumExponent (n d) (J d).card)
              (majorArcLengthExponent (n d) * (p d * (J d).card)) ∧
      (∀ center : ∀ d, J d → ℤ,
        (∑ a : ∀ d, S d, ‖∏ d, integerRetainedCoefficient
          (weightedSliceIntegerSource (s d) (root d))
          (weightedSliceIntegerSum (s d) (root d) (J d) (center d)) (K d) (R d * K d) (a d)‖) ≤
          C ^ Fintype.card D) ∧
      (∀ d k, k ∈ S d → ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ uniformCharacterDenominatorBound
        (n d) (J d).card (p d * (J d).card) (U d) ((R d : ℝ) * V d)
          (((R d : ℝ) * E d) ^ (J d).card) (ζ d) ∧
        ∃ (a : J d → ℤ) (ξ : J d → ℝ),
          (∀ Z, |ξ Z| ≤ 2 * majorArcCoverConstant (n d) (J d).card (U d) ((R d : ℝ) * V d) /
            (ζ d) ^ majorArcCoverExponent (n d) (J d).card) ∧
          ∀ Z, ((k Z).val : ℝ) / (R d * K d) = (a Z : ℝ) / m + ξ Z / K d) ∧
      ∀ center z : ∀ d, J d → ℤ,
        (∀ d, centeredFundamentalBox (Q d) (K d) (center d) (z d)) →
        ‖(((∏ d, (K d : ℝ) ^ (J d).card) *
          finiteImageMass (FiniteProbabilityWeights.pi (fun d => weightedSliceIntegerSource (s d) (root d)))
            (fun x d => weightedSliceIntegerSum (s d) (root d) (J d) (center d) (x d)) z : ℝ) : ℂ) -
          jointRetainedExpansion S
            (fun d => integerRetainedCoefficient (weightedSliceIntegerSource (s d) (root d))
              (weightedSliceIntegerSum (s d) (root d) (J d) (center d)) (K d) (R d * K d))
            (fun d k w => star (rectangularGridCharacter (R d * K d) k w)) z‖ ≤ ε := by
  dsimp only
  let U := fun d => affinePrimitiveEnvelope (Fin (q d)) (A d) (W d) (T d) (M d) 1
  let R := fun d => affineTorusFactor (Fintype.card (Fin (q d))) (n d + 1)
    (Fintype.card (Fin (b d))) (O d + 1) (F d)
  let cap := fun d => uniformSpectrumAbsoluteCap (n d) (J d).card (p d * (J d).card)
    (U d) ((R d : ℝ) * V d) (((R d : ℝ) * E d) ^ (J d).card)
  let C := finiteFamilyCap cap
  let δ := jointGridAxisTolerance (Fintype.card D) (C + 1) ε
  have hC : 0 ≤ C := finiteFamilyCap_nonneg cap
  have hδ := jointGridAxisTolerance_spec (Fintype.card D) (by linarith : 0 ≤ C + 1) hε
  have hi (d : D) := weightedSlice_geometric_approximation (s d) (root d) (A d) (W d) (T d)
    (hA d) (M d) (hM d) (hW d) (hT d) (hO d) (hV d) (hE d) hδ.1 (hδ.2.1.trans hε1)
    (hroot d) (hupper d) (hlower d) (p d) (hpower d) (J d) (hJ d) (hB d)
  dsimp only at hi
  choose S hcard hcap hchar happ using hi
  have hKM (d : D) : K d ≤ R d * K d := by
    have hR := affineTorusFactor_pos (Fintype.card (Fin (q d))) (n d + 1)
      (Fintype.card (Fin (b d))) (O d + 1) (F d)
    exact Nat.le_mul_of_pos_left (K d) hR
  have hcapC (center : ∀ d, J d → ℤ) (d : D) :
      (∑ k, ‖integerGridCoefficient (weightedSliceIntegerSource (s d) (root d))
        (weightedSliceIntegerSum (s d) (root d) (J d) (center d)) (R d * K d) k‖) ≤ C :=
    (hcap d (center d)).trans (le_finiteFamilyCap cap d)
  refine ⟨S, jointRetainedExpansion_card_le_product S _ hcard, ?_, hchar, ?_⟩
  · intro center
    exact independentPeriodTensor_coefficient_mass
      (fun d => weightedSliceIntegerSource (s d) (root d))
      (fun d => weightedSliceIntegerSum (s d) (root d) (J d) (center d))
      K (fun d => R d * K d) S hKM (hcapC center)
  · intro center z hz
    simpa only [Fintype.card_coe] using independentPeriodTensor_approximation
      (fun d => weightedSliceIntegerSource (s d) (root d))
      (fun d => weightedSliceIntegerSum (s d) (root d) (J d) (center d))
      K (fun d => R d * K d) S z hC hε hε1 hKM (hcapC center)
      (fun d => by simpa only [Fintype.card_coe] using happ d (center d) (z d) (hz d))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem moderateSliceTensor_approximation {D : Type*} [Fintype D] [DecidableEq D]
    (b n q K : D → ℕ) [∀ d, NeZero (b d)] [∀ d, NeZero (K d)]
    (c : ∀ d, Fin (b d) → NormalizedScalarCubeSource Empty)
    (s : ∀ d, Fin (b d) → Fin (n d) → NormalizedScalarCubeSource (Fin (q d)))
    (offset : ∀ d, Fin (b d) → ℤ) (stride : ∀ d, Fin (b d) → ℕ)
    (root : ∀ d, Fin (b d) → Fin (n d) → ℤ)
    (A W T : D → ℝ≥0) (hA : ∀ d, LipschitzWith (A d) Real.smoothTransition) (M V : D → ℕ) (hV : ∀ d, 1 ≤ V d)
    (hcM : ∀ d a, (c d a).modulusBound ≤ M d)
    (hcW : ∀ d a, (c d a).weightBound ≤ W d)
    (hcT : ∀ d a, (c d a).weightLipschitz ≤ T d)
    (hM : ∀ d a j, (s d a j).modulusBound ≤ M d)
    (hW : ∀ d a j, (s d a j).weightBound ≤ W d)
    (hT : ∀ d a j, (s d a j).weightLipschitz ≤ T d)
    (ht : ∀ d a, 0 < stride d a) (htV : ∀ d a, stride d a ≤ V d) (O F H E : D → ℝ)
    (hO : ∀ d, 0 ≤ O d) (hH : ∀ d, 0 ≤ H d) (hE : ∀ d, 0 ≤ E d)
    (hroot : ∀ d a j, |(root d a j : ℝ)| ≤ O d * (s d a j).length)
    (hupper : ∀ d a, (|(offset d a : ℝ)| + (stride d a : ℝ) * (c d a).length) *
      (∏ j, ((s d a j).length : ℝ)) ≤ F d * K d)
    (hlower : ∀ d a, (K d : ℝ) ≤ H d * ((c d a).length * ∏ j, ((s d a j).length : ℝ)))
    (p : D → ℕ) (hpower : ∀ d a j, (K d : ℝ) ≤ E d * ((s d a j).length : ℝ) ^ p d)
    (hcpower : ∀ d a, (K d : ℝ) ≤ E d * ((c d a).length : ℝ) ^ p d)
    (J : ∀ d, Finset (Finset (Fin (q d)))) (hJ : ∀ d S, S ∈ J d → S.card ≤ n d)
    (hB : ∀ d, uniformSpectrumBlockCount (n d) (J d).card (p d * (J d).card) ≤ b d)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let U := fun d => affinePrimitiveEnvelope (Fin (q d)) (A d) (W d) (T d) (M d) (V d)
    let Q := fun d => affineTorusRadius (Fintype.card (Fin (q d))) (n d)
      (Fintype.card (Fin (b d))) (O d + 1) (F d)
    let R := fun d => affineTorusFactor (Fintype.card (Fin (q d))) (n d)
      (Fintype.card (Fin (b d))) (O d + 1) (F d)
    let C := finiteFamilyCap (fun d => uniformSpectrumAbsoluteCap (n d) (J d).card
      (p d * (J d).card) (U d) ((R d : ℝ) * H d) (((R d : ℝ) * E d) ^ (J d).card))
    let δ := jointGridAxisTolerance (Fintype.card D) (C + 1) ε
    let ζ := fun d => uniformBlockRetainedBias (n d) (J d).card (p d * (J d).card)
      (U d) ((R d : ℝ) * H d) (((R d : ℝ) * E d) ^ (J d).card) δ
    ∃ S : ∀ d, Finset (J d → Fin (R d * K d)),
      (Fintype.card (∀ d, S d) : ℝ) ≤ ∏ d,
        uniformSpectrumSizeConstant (n d) (J d).card (p d * (J d).card)
          (U d) ((R d : ℝ) * H d) (((R d : ℝ) * E d) ^ (J d).card) /
            δ ^ max (majorArcSpectrumExponent (n d) (J d).card)
              (majorArcLengthExponent (n d) * (p d * (J d).card)) ∧
      (∀ center : ∀ d, J d → ℤ,
        (∑ a : ∀ d, S d, ‖∏ d, integerRetainedCoefficient
          (moderateSliceIntegerSource (c d) (s d) (root d))
          (moderateSliceIntegerSum (c d) (s d) (offset d) (stride d) (root d) (J d) (center d)) (K d) (R d * K d) (a d)‖) ≤
          C ^ Fintype.card D) ∧
      (∀ d k, k ∈ S d → ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ uniformCharacterDenominatorBound
        (n d) (J d).card (p d * (J d).card) (U d) ((R d : ℝ) * H d)
          (((R d : ℝ) * E d) ^ (J d).card) (ζ d) ∧
        ∃ (a : J d → ℤ) (ξ : J d → ℝ),
          (∀ Z, |ξ Z| ≤ 2 * majorArcCoverConstant (n d) (J d).card (U d) ((R d : ℝ) * H d) /
            (ζ d) ^ majorArcCoverExponent (n d) (J d).card) ∧
          ∀ Z, ((k Z).val : ℝ) / (R d * K d) = (a Z : ℝ) / m + ξ Z / K d) ∧
      ∀ center z : ∀ d, J d → ℤ,
        (∀ d, centeredFundamentalBox (Q d) (K d) (center d) (z d)) →
        ‖(((∏ d, (K d : ℝ) ^ (J d).card) *
          finiteImageMass (FiniteProbabilityWeights.pi (fun d => moderateSliceIntegerSource (c d) (s d) (root d)))
            (fun x d => moderateSliceIntegerSum (c d) (s d) (offset d) (stride d) (root d) (J d) (center d) (x d)) z : ℝ) : ℂ) -
          jointRetainedExpansion S
            (fun d => integerRetainedCoefficient (moderateSliceIntegerSource (c d) (s d) (root d))
              (moderateSliceIntegerSum (c d) (s d) (offset d) (stride d) (root d) (J d) (center d)) (K d) (R d * K d))
            (fun d k w => star (rectangularGridCharacter (R d * K d) k w)) z‖ ≤ ε := by
  dsimp only
  let U := fun d => affinePrimitiveEnvelope (Fin (q d)) (A d) (W d) (T d) (M d) (V d)
  let R := fun d => affineTorusFactor (Fintype.card (Fin (q d))) (n d)
    (Fintype.card (Fin (b d))) (O d + 1) (F d)
  let cap := fun d => uniformSpectrumAbsoluteCap (n d) (J d).card (p d * (J d).card)
    (U d) ((R d : ℝ) * H d) (((R d : ℝ) * E d) ^ (J d).card)
  let C := finiteFamilyCap cap
  let δ := jointGridAxisTolerance (Fintype.card D) (C + 1) ε
  have hC : 0 ≤ C := finiteFamilyCap_nonneg cap
  have hδ := jointGridAxisTolerance_spec (Fintype.card D) (by linarith : 0 ≤ C + 1) hε
  have hi (d : D) := moderateSlice_geometric_approximation (c d) (s d) (offset d) (stride d)
    (root d) (A d) (W d) (T d) (hA d) (M d) (V d) (hV d) (hcM d) (hcW d) (hcT d)
    (hM d) (hW d) (hT d) (ht d) (htV d) (hO d) (hH d) (hE d) hδ.1 (hδ.2.1.trans hε1)
    (hroot d) (hupper d) (hlower d) (p d) (hpower d) (hcpower d) (J d) (hJ d) (hB d)
  dsimp only at hi
  choose S hcard hcap hchar happ using hi
  have hKM (d : D) : K d ≤ R d * K d := by
    have hR := affineTorusFactor_pos (Fintype.card (Fin (q d))) (n d)
      (Fintype.card (Fin (b d))) (O d + 1) (F d)
    exact Nat.le_mul_of_pos_left (K d) hR
  have hcapC (center : ∀ d, J d → ℤ) (d : D) :
      (∑ k, ‖integerGridCoefficient (moderateSliceIntegerSource (c d) (s d) (root d))
        (moderateSliceIntegerSum (c d) (s d) (offset d) (stride d) (root d) (J d) (center d)) (R d * K d) k‖) ≤ C :=
    (hcap d (center d)).trans (le_finiteFamilyCap cap d)
  refine ⟨S, jointRetainedExpansion_card_le_product S _ hcard, ?_, hchar, ?_⟩
  · intro center
    exact independentPeriodTensor_coefficient_mass
      (fun d => moderateSliceIntegerSource (c d) (s d) (root d))
      (fun d => moderateSliceIntegerSum (c d) (s d) (offset d) (stride d) (root d) (J d) (center d))
      K (fun d => R d * K d) S hKM (hcapC center)
  · intro center z hz
    simpa only [Fintype.card_coe] using independentPeriodTensor_approximation
      (fun d => moderateSliceIntegerSource (c d) (s d) (root d))
      (fun d => moderateSliceIntegerSum (c d) (s d) (offset d) (stride d) (root d) (J d) (center d))
      K (fun d => R d * K d) S z hC hε hε1 hKM (hcapC center)
      (fun d => by simpa only [Fintype.card_coe] using happ d (center d) (z d) (hz d))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedArraySourceSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule _root_.Set
open scoped BigOperators

def mixedArraySupported {I Z J : Type*} [Fintype I] [Fintype Z]
    (c w : I → J → ℝ) (p : Z → J → PMF ℤ) (x : (I → J → ℝ) × (Z → J → ℤ)) : Prop :=
  ∀ j, mixedCoefficientDensity (fun i => c i j) (fun i => w i j) (fun z => p z j)
    (mixedArrayRegroup I Z J x j) ≠ 0

theorem mixedArraySupported_iff_rows {I Z J : Type*} [Fintype I] [Fintype Z] [Fintype J]
    (c w : I → J → ℝ) (p : Z → J → PMF ℤ) (x : (I → J → ℝ) × (Z → J → ℤ)) :
    mixedArraySupported c w p x ↔
      (∀ i, affineProductProfile (c i) (w i) (x.1 i) ≠ 0) ∧
      (∀ z j, x.2 z j ∈ (p z j).support) := by
  classical
  constructor
  · intro hx
    have hs (j) := (mixedCoefficientDensity_support (fun i => c i j) (fun i => w i j)
      (fun z => p z j) (mixedArrayRegroup I Z J x j)).mp (hx j)
    refine ⟨?_, fun z j => (hs j).2 z⟩
    intro i
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact (hs j).1 i
  · rintro ⟨hc, hp⟩ j
    apply (mixedCoefficientDensity_support _ _ _ _).mpr
    refine ⟨?_, fun z => hp z j⟩
    intro i
    exact (Finset.prod_ne_zero_iff.mp (hc i)) j (Finset.mem_univ j)

def mixedArrayInChart {D I J : Type*} [Fintype D] [Fintype I] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    (o : OrthonormalBasis I ℝ W) (x : (I → J → ℝ) × (Fin n → J → ℤ)) : Prop :=
  ∀ j, normalizedLatticePoint W b (orthonormalMixedChart o (mixedArrayRegroup I (Fin n) J x j)) ∈
    standardLatticeSmallBox D

theorem mixedArrayQuotient_injOn_chart {D I J : Type*} [Fintype D] [Fintype I] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W) :
    Set.InjOn (mixedArrayQuotient (J := J) W b hb o) {x | mixedArrayInChart W b o x} := by
  intro x hx y hy he
  apply (mixedArrayRegroup I (Fin n) J).injective
  funext j
  apply (orthonormalMixedChart o).injective
  exact normalizedLatticeQuotient_injOn W b hb (Subset.rfl) (hx j) (hy j) (congrFun he j)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem mixedScalarArrayLaw_support {I Z J : Type*} [Fintype I] [Fintype Z] [Fintype J]
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Z → J → PMF ℤ) :
    ∀ᵐ x ∂mixedScalarArrayLaw c w p, mixedArraySupported c w p x := by
  let μ := fun j => mixedCoefficientLaw (fun i => c i j) (fun i => w i j) (fun z => p z j)
  let : ∀ j, IsProbabilityMeasure (μ j) := fun j =>
    mixedCoefficientLaw_probability _ _ (fun i => hw i j) _
  have h (j) : ∀ᵐ x ∂μ j,
      mixedCoefficientDensity (fun i => c i j) (fun i => w i j) (fun z => p z j) x ≠ 0 := by
    dsimp only [μ]
    rw [mixedCoefficientLaw_density _ _ (fun i => hw i j)]
    apply realDensityMeasure_ae_of_support
    · exact ((affineProductProfile_contDiff (fun i => c i j)
        (fun i => w i j)).continuous.measurable.comp measurable_fst).mul
        ((measurable_of_countable (fun z : Z → ℤ => ∏ i, (p i j (z i)).toReal)).comp measurable_snd)
    · exact fun _ hx => hx
  have hall : ∀ᵐ x ∂Measure.pi μ, ∀ j,
      mixedCoefficientDensity (fun i => c i j) (fun i => w i j) (fun z => p z j) (x j) ≠ 0 :=
    ae_all_iff.mpr (fun j => (Measure.quasiMeasurePreserving_eval μ j).ae (h j))
  rw [show Measure.pi μ = (mixedScalarArrayLaw c w p).map (mixedArrayRegroup I Z J) from
    (mixedScalarArrayLaw_regroup c w hw p).symm] at hall
  exact ae_of_ae_map (mixedArrayRegroup I Z J).measurable.aemeasurable hall

end Erdos3

end

end OAI
end

