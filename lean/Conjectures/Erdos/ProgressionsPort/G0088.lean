import Conjectures.Erdos.ProgressionsPort.G0083
import Conjectures.Erdos.ProgressionsPort.G0084

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.AllocatedNaturalChartScale
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*}
variable {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R : Fin m → ℝ} (hR : ∀ j, 0 < R j) (j : Fin m) (i : Fin (n j))

local notation "scale" => allocatedPrincipalGridScale (G := G) B U basis (R := R) j i
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

include hR in
theorem allocatedPrincipalGridScale_pos_of_radius : 0 < scale := by
  apply Nat.ceil_pos.mpr
  exact mul_pos (principalProfileSize_pos (hR j) _)
    (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))

noncomputable def allocatedPrincipalChartRatio : ℝ :=
  (basisAxisScale (basis j) i : ℝ) / scale

include hR in
theorem allocatedPrincipalChartRatio_pos :
    0 < allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i := by
  exact div_pos (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
    (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U basis hR j i))

include hR in
theorem allocatedPrincipalChartRatio_le :
    allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i ≤
      8 * ((Finset.card (layerIntegerPrincipalSlots (G := G) B j i) : ℝ) + 1) / R j := by
  have hN : (0 : ℝ) < scale :=
    Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U basis hR j i)
  have hg : 0 < gamma := principalProfileSize_pos (hR j) _
  have hlow : gamma * (basisAxisScale (basis j) i : ℝ) ≤ scale := Nat.le_ceil _
  calc
    _ ≤ 1 / gamma := (div_le_div_iff₀ hN hg).mpr (by nlinarith)
    _ = _ := by
      unfold principalProfileSize
      field_simp

theorem allocatedPrincipalChartRatio_coordinate (z : ℝ) :
    allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i *
        (z / basisAxisScale (basis j) i) = z / scale :=
  grid_rescale_coordinate (Nat.cast_ne_zero.mpr (basisAxisScale_pos (basis j) i).ne') _ _

include hR in
theorem allocatedPrincipalChartRatio_density_error (d : ℕ) (f g : ℂ) {ε : ℝ}
    (he : ‖(scale : ℂ) ^ d * f - g‖ ≤ ε) :
    ‖(basisAxisScale (basis j) i : ℂ) ^ d * f -
        (allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i : ℂ) ^ d * g‖ ≤
      allocatedPrincipalChartRatio (G := G) B U basis (R := R) j i ^ d * ε := by
  exact grid_normalization_error (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr (allocatedPrincipalGridScale_pos_of_radius B U basis hR j i)) d f g he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFrozenGridLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)

def AllocatedFrozenSupported (a : AllocatedFrozenCoefficients B U b S) : Prop :=
  ∀ (j : Fin m) (i : Fin (n j)) (hi : grid ⟨j, Sum.inr i⟩) d,
    a ⟨⟨j, Sum.inr i⟩, hi⟩ d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S j i d).support

theorem allocatedFrozenCoefficientSource_supported :
    ∀ᵐ a ∂allocatedFrozenCoefficientSource B U b hR hσ S,
      AllocatedFrozenSupported B U b hR hσ S a := by
  classical
  let : ∀ a, IsProbabilityMeasure (allocatedCoefficientAxisLaw B U b hR hσ S a) :=
    allocatedCoefficientAxisLaw_probability B U b hR hσ S
  apply ae_all_iff.mpr
  intro j
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro hi
  have hrow : ∀ᵐ a ∂allocatedCoefficientAxisLaw B U b hR hσ S ⟨j, Sum.inr i⟩,
      ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S j i d).support := by
    change ∀ᵐ a ∂Measure.pi (fun d => (allocatedLayerIntegerPMFs B U b hR hσ S j i d).toMeasure), _
    exact ae_all_iff.mpr (fun d => (Measure.quasiMeasurePreserving_eval _ d).ae (pmf_support_ae _))
  exact (Measure.quasiMeasurePreserving_eval
    (fun a : {a // grid a} => allocatedCoefficientAxisLaw B U b hR hσ S a.val)
    ⟨⟨j, Sum.inr i⟩, hi⟩).ae hrow

abbrev AllocatedFrozenJetRows (O : Fin m → Type*) :=
  ∀ a : {a // grid a}, CoefficientJetAxisRow O a.val

variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v w : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} (rows : ∀ j, O j → Finset α)

noncomputable def allocatedFrozenJetMap (a : AllocatedFrozenCoefficients B U b S) :
    AllocatedFrozenJetRows B U b S O :=
  fun i => coefficientJetAxisMap (allocatedPartitionedJetMatrix B U b S x u v rows) i.val (a i)

theorem allocatedFrozenJetMap_measurable [∀ j, Fintype (O j)] :
    Measurable (allocatedFrozenJetMap B U b S x u v rows) :=
  Measurable.of_eval (fun i =>
    (coefficientJetAxisMap_measurable (allocatedPartitionedJetMatrix B U b S x u v rows) i.val).comp
      (measurable_pi_apply i))

theorem allocatedFrozenJetMap_eq_of_supported (a : AllocatedFrozenCoefficients B U b S)
    (ha : AllocatedFrozenSupported B U b hR hσ S a) :
    allocatedFrozenJetMap B U b S x u v rows a = allocatedFrozenJetMap B U b S x u w rows a := by
  funext i
  rcases i with ⟨⟨j, i | i⟩, hi⟩
  · exact False.elim hi
  · exact allocatedGridAxis_jet_frozen B U b S hR hσ j i hi
      (a ⟨⟨j, Sum.inr i⟩, hi⟩) (ha j i hi) (fun g t => (g, t))
      (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
      (principalTupleIntegers v) (principalTupleIntegers w) (rows j)

theorem allocatedFrozenJetMap_ae_eq :
    allocatedFrozenJetMap B U b S x u v rows =ᵐ[allocatedFrozenCoefficientSource B U b hR hσ S]
      allocatedFrozenJetMap B U b S x u w rows :=
  (allocatedFrozenCoefficientSource_supported B U b hR hσ S).mono (fun a ha =>
    allocatedFrozenJetMap_eq_of_supported B U b hR hσ S x u v w rows a ha)

theorem allocatedPhysicalJet_grid_reconstruct
    (a₀ : AllocatedFrozenCoefficients B U b S) (a₁ : AllocatedLongCoefficients B U b S)
    (i : {a // grid a}) :
    coefficientJetAxisEquiv O I n
      (canonicalCoefficientJetArrays
        (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) rows
        ((allocatedCoefficientSplit B U b S).symm (a₀, a₁))) i.val =
      allocatedFrozenJetMap B U b S x u v rows a₀ i := by
  rw [canonicalCoefficientJetArrays_axis]
  have hm : (fun j => boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v))
      (j.val + 1) (rows j)) = allocatedPartitionedJetMatrix B U b S x u v rows :=
    funext (fun j => (allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j).symm)
  have hc : coefficientAxisEquiv (LayerSamplerVariables G I n B) I n
      ((allocatedCoefficientSplit B U b S).symm (a₀, a₁)) i.val = a₀ i :=
    coefficientAxisSplitEquiv_symm_left grid a₀ a₁ i
  rw [hm, hc]
  rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OriginalDiagonalComparison
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def originalDiagonalCorrection
    (F : (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
      (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
      (Fin 2 → ℤ) → ℂ)
    (a : Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim)
    (i : Fin W.outputDim) (c : Fin W.quadraticRoot.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∑ b : Fin 2 → Fin W.quadraticRoot.outputDim,
    (W.eval i x * star (tensorVector W.quadraticRoot.eval 2 b x)) * F a (b 0, b 1, c) x

theorem originalDiagonalCorrection_pointwise_error {N : ℕ} [NeZero N]
    (F : (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
      (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
      (Fin 2 → ℤ) → ℂ)
    (a : Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim)
    (i : Fin W.outputDim) (c : Fin W.quadraticRoot.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.quadraticRoot.cyclicDiagonalDerivative a x *
        (W.eval i (fun k => ((x k).val : ℤ)) * W.quadraticRoot.eval c (fun _ => ((x 0).val : ℤ))) -
      W.originalDiagonalCorrection F a i c (fun k => ((x k).val : ℤ))‖ ≤
      ∑ b : Fin 2 → Fin W.quadraticRoot.outputDim,
        ‖W.quadraticRoot.cyclicDiagonalDerivative a x *
            star (W.quadraticRoot.quadraticSquareTriple (b 0, b 1, c) (fun k => ((x k).val : ℤ))) -
          F a (b 0, b 1, c) (fun k => ((x k).val : ℤ))‖ := by
  let z : Fin 2 → ℤ := fun k => ((x k).val : ℤ)
  let R := W.quadraticRoot
  let D := R.cyclicDiagonalDerivative a x
  let T := tensorVector R.eval 2
  have hunit := tensorVector_unit R.eval R.unit_eval 2 z
  have hres := complex_unit_vector_resolution (fun b => T b z) hunit (W.eval i z)
  have hin : correlationInput (z 0) (z 1) = z := by funext k; fin_cases k <;> rfl
  have ht (b : Fin 2 → Fin R.outputDim) :
      star (R.quadraticSquareTriple (b 0, b 1, c) z) = T b z * R.eval c (fun _ => z 0) := by
    simp only [quadraticSquareTriple, star_star, hin, T, tensorVector, Fin.prod_univ_two]
  have heq : D * (W.eval i z * R.eval c (fun _ => z 0)) =
      ∑ b : Fin 2 → Fin R.outputDim,
        (W.eval i z * star (T b z)) * (D * star (R.quadraticSquareTriple (b 0, b 1, c) z)) := by
    calc
      _ = D * ((∑ b, (W.eval i z * star (T b z)) * T b z) * R.eval c (fun _ => z 0)) := by rw [← hres]
      _ = _ := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        rw [ht]
        ring
  change ‖D * (W.eval i z * R.eval c (fun _ => z 0)) - W.originalDiagonalCorrection F a i c z‖ ≤ _
  rw [heq, originalDiagonalCorrection, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro b _
  rw [← mul_sub, norm_mul]
  have hc : ‖W.eval i z * star (T b z)‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    apply (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval i z)).trans
    dsimp [T, tensorVector]
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k _ => R.norm_eval (b k) z)
  exact mul_le_of_le_one_left (norm_nonneg _) hc

theorem originalDiagonalCorrection_mean_error {N : ℕ} [NeZero N]
    (F : (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
      (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
      (Fin 2 → ℤ) → ℂ) {ε : ℝ}
    (herr : ∀ a b, (𝔼 x : Fin 2 → ZMod N,
      ‖W.quadraticRoot.cyclicDiagonalDerivative a x *
          star (W.quadraticRoot.quadraticSquareTriple b (fun k => ((x k).val : ℤ))) -
        F a b (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a : Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim)
    (i : Fin W.outputDim) (c : Fin W.quadraticRoot.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.quadraticRoot.cyclicDiagonalDerivative a x *
          (W.eval i (fun k => ((x k).val : ℤ)) * W.quadraticRoot.eval c (fun _ => ((x 0).val : ℤ))) -
        W.originalDiagonalCorrection F a i c (fun k => ((x k).val : ℤ))‖) ≤
      (W.quadraticRoot.outputDim : ℝ) ^ 2 * ε := by
  have hm := Finset.expect_le_expect (s := Finset.univ)
    (fun (x : Fin 2 → ZMod N) _ => W.originalDiagonalCorrection_pointwise_error F a i c x)
  rw [Finset.expect_sum_comm] at hm
  apply hm.trans
  calc
    _ ≤ ∑ _b : Fin 2 → Fin W.quadraticRoot.outputDim, ε :=
      Finset.sum_le_sum (fun b _ => herr a (b 0, b 1, c))
    _ = _ := by simp

theorem exists_originalDiagonalCorrection_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p), 0 ≤ q →
      ∀ F : (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
        (Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim × Fin W.quadraticRoot.outputDim) →
        (Fin 2 → ℤ) → ℂ,
      (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (F a b))) →
      ∀ a i c, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C)
        (W.originalDiagonalCorrection F a i c)) := by
  obtain ⟨A, _, hequiv⟩ := exists_explicit_quadratic_root_equivalence
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + X + 3 * (X + 1) + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C B) ^ B + 6 * (X + 1))
  refine ⟨C, hC, ?_⟩
  intro p q W hq F hF a i c
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q
  let t := (v + A) ^ A + v + 3 * (v + 1) + 2
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hqr : q ≤ t := by
    have hh : 0 ≤ (v + A) ^ A := by positivity
    dsimp [v] at hh
    dsimp [t, v]
    linarith
  have hAr : (p + A) ^ A ≤ t := by
    apply (pow_le_pow_left₀ (by positivity) (show p + A ≤ v + A by dsimp [v]; linarith) A).trans
    dsimp [t]
    linarith
  have hcost : (t + B) ^ B + 6 * (v + 1) ≤ (p + q + C) ^ C := by
    simpa [T, X, t, v, Polynomial.eval₂_pow] using hbudget v hv
  have hterm (b : Fin 2 → Fin W.quadraticRoot.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((t + B) ^ B)
        (fun x => (W.eval i x * star (tensorVector W.quadraticRoot.eval 2 b x)) * F a (b 0, b 1, c) x)) :=
    hmul ht ((Classical.choice ((hequiv W).expansion i b)).mono hAr)
      ((Classical.choice (hF a (b 0, b 1, c))).mono hqr)
  have hcard : (Fintype.card (Fin 2 → Fin W.quadraticRoot.outputDim) : ℝ) ≤ Real.exp (6 * (v + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp (tensorPowerBudget 2 p) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) W.quadraticRoot.output_bound _
      _ = Real.exp (2 * tensorPowerBudget 2 p) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (tensorPowerBudget 2 p) 2).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        norm_num [tensorPowerBudget]
        dsimp [v]
        linarith
  have hcoeff : (∑ _ : Fin 2 → Fin W.quadraticRoot.outputDim, ‖(1 : ℂ)‖) ≤ Real.exp (6 * (v + 1)) := by
    simpa using hcard
  have E := (NativeIntegerExpansion.weightedSum (fun b => Classical.choice (hterm b))
    (fun _ => (1 : ℂ)) (by positivity : 0 ≤ 6 * (v + 1)) hcard hcoeff).mono hcost
  refine ⟨?_⟩
  change NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C)
    (fun x => W.originalDiagonalCorrection F a i c x)
  simpa only [originalDiagonalCorrection, one_mul] using E

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedFrozenJetDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem integerMatrixRealDensity_affine_continuous {O J : Type*}
    [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
    (A : Matrix O J ℤ) (s : O ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (c w : J → ℝ) (hw : ∀ j, 0 < w j) :
    Continuous (integerMatrixRealDensity A s hA (affineProductProfile c w)) := by
  let D := (∑ j, (w j)⁻¹) + 1
  have hD : 0 < D := by
    have h := Finset.sum_nonneg (s := Finset.univ) (fun j _ => (inv_pos.mpr (hw j)).le)
    dsimp [D]
    linarith
  let δ : ℝ≥0 := ⟨D⁻¹, (inv_pos.mpr hD).le⟩
  have hδ : 0 < δ := inv_pos.mpr hD
  have hwidth (j) : (δ : ℝ) ≤ w j := by
    have hj : (w j)⁻¹ ≤ D :=
      (Finset.single_le_sum (fun k _ => (inv_pos.mpr (hw k)).le) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_right zero_le_one)
    change D⁻¹ ≤ w j
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (hw j)) hj
  let R : ℝ≥0 := ⟨∑ j, (|c j| + w j),
    Finset.sum_nonneg (fun j _ => add_nonneg (abs_nonneg _) (hw j).le)⟩
  have hR (j) : |c j| + w j ≤ (R : ℝ) :=
    Finset.single_le_sum (fun k _ => add_nonneg (abs_nonneg _) (hw k).le) (Finset.mem_univ j)
  exact (pivotOutputDensity_lipschitz _ _ R _
    (selectedCoefficientProfile_lipschitz s (affineProductProfile_lipschitz c w hδ hwidth))
    (selectedCoefficientProfile_zero_outside s
      (affineProductProfile_zero_outside c w hw R.coe_nonneg hR))).continuous

theorem mixedArrayImageDensity_continuous {I Z O J : Type*}
    [Fintype I] [Fintype Z] [Fintype O] [DecidableEq O] [Fintype J] [DecidableEq J]
    (A : Matrix O J ℤ) (s : O ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Z → J → PMF ℤ) :
    Continuous (mixedArrayImageDensity A s hA c w p) := by
  apply Continuous.mul
  · apply continuous_finsetProd
    intro i _
    exact (integerMatrixRealDensity_affine_continuous A s hA (c i) (w i) (hw i)).comp
      ((continuous_apply i).comp continuous_fst)
  · exact (continuous_of_discreteTopology (f := fun z : Z → O → ℤ =>
      ∏ i, (integerMatrixImagePMF A (p i) (z i)).toReal)).comp continuous_snd

namespace VectorPolynomial

variable {α K : Type*} [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (pivot : ∀ j, O j ↪ BoundedCoefficientExponent K (j.val + 1))
variable (hpivot : ∀ j, ((boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).submatrix
  id (pivot j)).det ≠ 0)
variable (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (hw : ∀ j i e, 0 < w j i e)
variable (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)

include hw in
theorem canonicalCoefficientJetImageDensity_continuous :
    Continuous (canonicalCoefficientJetImageDensity root A rows pivot hpivot c w p) := by
  apply continuous_finsetProd
  intro j _
  exact (mixedArrayImageDensity_continuous _ (pivot j) (hpivot j) (c j) (w j) (hw j) (p j)).comp
    (continuous_apply j)

include hw in
theorem canonicalCoveredArrayDensity_continuous
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (d : ℕ) [NeZero d] :
    Continuous (canonicalCoveredArrayDensity (B := B) U root A rows pivot hpivot c w p d) := by
  apply Continuous.div_const
  exact ((canonicalCoefficientJetImageDensity_continuous root A rows pivot hpivot c w hw p).comp
    continuous_fst).mul ((continuous_of_discreteTopology (f := coefficientDeckJetDensity
      (B := B) root A rows d)).comp continuous_snd)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)

include hR hσ in
theorem allocatedContinuousKernelDensity_output_continuous (j : Fin m) (i : I j)
    (s : O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id s).det ≠ 0)
    (hσ1 : σ j ≤ 1)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) :
    Continuous (allocatedContinuousKernelDensity B U b S j i x u (rows j) s hA y) := by
  let reindex := allocatedKernelCoefficientEquiv (G := G) B j
  let δ : ℝ≥0 := ⟨allocatedUnitProfileWidth (R j) (σ j)
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))),
    (allocatedUnitProfileWidth_pos (hR j) (hσ j) _).le⟩
  have hδ : 0 < δ := allocatedUnitProfileWidth_pos (hR j) (hσ j) _
  unfold allocatedContinuousKernelDensity
  exact (affineSelectedJetDensity_output_lipschitz s _ _ _ _ _ _ _ _
    (fun t => allocatedContinuousProfileWidths_pos B hR hσ j i (reindex t)) hδ
    (fun t => allocatedContinuousProfileWidths_floor B hR j i (reindex (.inl t)))
    ⟨R j, (hR j).le⟩
    (fun t => allocatedContinuousProfile_bound B hR hσ j i hσ1 (reindex t)) y).continuous

include hR hσ in
theorem allocatedPhysicalRealJetDensity_eq (j : Fin m) (i : I j)
    (s : O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id s).det ≠ 0)
    (pivot : O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ((boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).submatrix id pivot).det ≠ 0)
    (hσ1 : σ j ≤ 1) :
    integerMatrixRealDensity (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)) pivot hpivot
      (affineProductProfile (allocatedLayerCenters B U b S j i) (allocatedLayerWidths B U b S j i)) =
    allocatedContinuousKernelDensity B U b S j i x u (rows j) s hA
      (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v) := by
  have hw := allocatedLayerWidths_pos B U b hR hσ S j i
  apply continuousDensity_eq_of_measure_eq
    (integerMatrixRealDensity_affine_continuous _ pivot hpivot _ _ hw)
    (allocatedContinuousKernelDensity_output_continuous B U b hR hσ S x u rows j i s hA hσ1 _)
    (integerMatrixRealDensity_nonneg _ pivot hpivot (affineProductProfile_nonneg _ _ hw))
    (allocatedContinuousKernelDensity_probability_data B U b hR hσ S j i x u (rows j) s hA hσ1 _).1
  have hfull := integerMatrixRealDensity_affine_law
    (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)) pivot hpivot
    (allocatedLayerCenters B U b S j i) (allocatedLayerWidths B U b S j i) hw
  change (allocatedCoefficientAxisLaw B U b hR hσ S ⟨j, Sum.inl i⟩).map
    (fun a => (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).map (Int.cast : ℤ → ℝ) *ᵥ a) = _ at hfull
  have hpart := allocatedContinuousKernel_image_law B U b hR hσ S j i x u (rows j) s hA hσ1 v
  change (allocatedCoefficientAxisLaw B U b hR hσ S ⟨j, Sum.inl i⟩).map
    (fun a => (allocatedPartitionedJetMatrix B U b S x u v rows j).map (Int.cast : ℤ → ℝ) *ᵥ a) = _ at hpart
  rw [allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j] at hpart
  exact hfull.symm.trans hpart

omit [Fintype α] [∀ j, DecidableEq (O j)] in
theorem allocatedPhysicalIntegerJetPMF_eq (j : Fin m) (i : Fin (n j))
    (hσ1 : σ j ≤ 1) (hlong : S.value ^ (layerTailDegree m + 1) < basisAxisScale (b j) i) :
    integerMatrixImagePMF (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j))
      (allocatedLayerIntegerPMFs B U b hR hσ S j i) =
    allocatedIntegerKernelPMF B U b hR hσ S x u v rows j i hσ1 hlong := by
  apply PMF.toMeasure_injective
  rw [← integerMatrixImagePMF_law]
  change (allocatedCoefficientAxisLaw B U b hR hσ S ⟨j, Sum.inr i⟩).map
    (fun a => boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j) *ᵥ a) = _
  rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j]
  exact allocatedIntegerKernelPMF_law B U b hR hσ S x u v rows j i hσ1 hlong

omit [Fintype α] [∀ j, DecidableEq (O j)] in
theorem allocatedPhysicalGridJetPMF_eq
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (j : Fin m) (i : Fin (n j)) (hgrid : grid ⟨j, Sum.inr i⟩) :
    integerMatrixImagePMF (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j))
      (allocatedLayerIntegerPMFs B U b hR hσ S j i) =
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)) (j.val + 1) (rows j))
      (allocatedLayerIntegerPMFs B U b hR hσ S j i) := by
  apply PMF.toMeasure_injective
  rw [← integerMatrixImagePMF_law, ← integerMatrixImagePMF_law,
    ← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j,
    ← allocatedPartitionedJetMatrix_eq_physical B U b S x u v₀ rows j]
  apply Measure.map_congr
  have hs : ∀ᵐ a ∂Measure.pi (fun d => (allocatedLayerIntegerPMFs B U b hR hσ S j i d).toMeasure),
      ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S j i d).support :=
    ae_all_iff.mpr (fun d => (Measure.quasiMeasurePreserving_eval _ d).ae (pmf_support_ae _))
  filter_upwards [hs] with a ha
  exact allocatedGridAxis_jet_frozen B U b S hR hσ j i hgrid a ha (fun g t => (g, t))
    (Sum.elim (fun gt : G × Option α => (x gt.1 gt.2 : ℤ)) (principalTupleIntegers u))
    (principalTupleIntegers v) (principalTupleIntegers v₀) (rows j)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "axis" => coefficientJetAxisEquiv O I n

noncomputable def allocatedGridJetFactor :
    ∀ a : {a // grid a}, CoefficientJetAxisRow O a.val → ℝ
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, _⟩ => fun z =>
      (integerMatrixImagePMF (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j))
        (allocatedLayerIntegerPMFs B U b hR hσ S j i) z).toReal

noncomputable def allocatedGridJetDensity (z : AllocatedFrozenJetRows B U b S O) : ℝ :=
  ∏ a, allocatedGridJetFactor B U b hR hσ S x u v rows a (z a)

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedGridJetFactor_mem_Icc (a : {a // grid a}) (z : CoefficientJetAxisRow O a.val) :
    allocatedGridJetFactor B U b hR hσ S x u v rows a z ∈ Set.Icc (0 : ℝ) 1 := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact (ENNReal.toReal_mono ENNReal.one_ne_top ((integerMatrixImagePMF
      (boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j))
      (allocatedLayerIntegerPMFs B U b hR hσ S j i)).coe_le_one z)).trans_eq ENNReal.toReal_one

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedGridJetDensity_mem_Icc (z : AllocatedFrozenJetRows B U b S O) :
    allocatedGridJetDensity B U b hR hσ S x u v rows z ∈ Set.Icc (0 : ℝ) 1 := by
  have h := allocatedGridJetFactor_mem_Icc B U b hR hσ S x u v rows
  exact ⟨Finset.prod_nonneg (fun a _ => (h a (z a)).1),
    Finset.prod_le_one₀ (fun a _ => (h a (z a)).1) (fun a _ => (h a (z a)).2)⟩

omit [Fintype α] in
theorem allocatedPhysicalGridDensityFactor_eq
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (pivot : ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ∀ j, ((boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).submatrix id (pivot j)).det ≠ 0)
    (a : {a // grid a}) (z : CoefficientJetAxisRow O a.val) :
    coefficientJetDensityFactor (fun j => boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j))
      pivot hpivot (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
      (allocatedLayerIntegerPMFs B U b hR hσ S) a.val z =
    allocatedGridJetFactor B U b hR hσ S x u v₀ rows a z := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · simp only [coefficientJetDensityFactor, allocatedGridJetFactor]
    exact congrArg (fun p : PMF (O j → ℤ) => (p z).toReal)
      (allocatedPhysicalGridJetPMF_eq B U b hR hσ S x u v rows v₀ j i ha)

theorem allocatedPhysicalLongDensityFactor_eq
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (pivot : ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ∀ j, ((boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).submatrix id (pivot j)).det ≠ 0)
    (hσ1 : ∀ j, σ j ≤ 1) (a : {a // ¬grid a}) :
    coefficientJetDensityFactor (fun j => boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j))
      pivot hpivot (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
      (allocatedLayerIntegerPMFs B U b hR hσ S) a.val =
    allocatedLongJetFactor B U b hR hσ S x u v rows s hA hσ1 a := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · dsimp only [coefficientJetDensityFactor, allocatedLongJetFactor, CoefficientJetAxisRow]
    have heq := allocatedPhysicalRealJetDensity_eq B U b hR hσ S x u v rows j i
      (s j) (hA j) (pivot j) (hpivot j) (hσ1 j)
    convert heq using 3
  · funext z
    simp only [coefficientJetDensityFactor, allocatedLongJetFactor]
    exact congrArg (fun p : PMF (O j → ℤ) => (p z).toReal)
      (allocatedPhysicalIntegerJetPMF_eq B U b hR hσ S x u v rows j i (hσ1 j) (Nat.lt_of_not_ge ha))

theorem allocatedPhysicalMixedDensity_factorization
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
    (pivot : ∀ j, O j ↪ BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))
    (hpivot : ∀ j, ((boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)).submatrix id (pivot j)).det ≠ 0)
    (hσ1 : ∀ j, σ j ≤ 1)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) :
    canonicalCoefficientJetImageDensity root dirs rows pivot hpivot
      (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
      (allocatedLayerIntegerPMFs B U b hR hσ S) z =
    allocatedGridJetDensity B U b hR hσ S x u v₀ rows (fun a => axis z a.val) *
      allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 (fun a => axis z a.val) := by
  rw [canonicalCoefficientJetImageDensity_axis_product]
  rw [← Fintype.prod_subtype_mul_prod_subtype grid]
  apply congrArg₂ (fun a b : ℝ => a * b)
  · exact Finset.prod_congr rfl (fun a _ =>
      allocatedPhysicalGridDensityFactor_eq B U b hR hσ S x u v rows v₀ pivot hpivot a _)
  · exact Finset.prod_congr rfl (fun a _ =>
      congrFun (allocatedPhysicalLongDensityFactor_eq B U b hR hσ S x u v rows s hA pivot hpivot hσ1 a) _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

noncomputable def allocatedFrozenJetReference : Measure (AllocatedFrozenJetRows B U b S O) :=
  Measure.pi (fun a : {a // allocatedGridAxis (I := I) U b S.value a} =>
    coefficientJetAxisReference O a.val)

instance allocatedFrozenJetReference_sigmaFinite : SigmaFinite (allocatedFrozenJetReference B U b S O) := by
  unfold allocatedFrozenJetReference
  infer_instance

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable (rows : ∀ j, O j → Finset α)

theorem allocatedGridJetFactor_probability_data
    (a : {a // allocatedGridAxis (I := I) U b S.value a}) :
    Integrable (allocatedGridJetFactor B U b hR hσ S x u v rows a)
      (coefficientJetAxisReference O a.val) ∧
    (∫ z, allocatedGridJetFactor B U b hR hσ S x u v rows a z
      ∂coefficientJetAxisReference O a.val) = 1 := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · change Integrable _ (Measure.count : Measure (O j → ℤ)) ∧
      (∫ z : O j → ℤ, _ ∂Measure.count) = 1
    exact ⟨pmf_real_integrable _, pmf_real_integral_count _⟩

theorem allocatedGridJetFactor_law
    (a : {a // allocatedGridAxis (I := I) U b S.value a}) :
    (allocatedCoefficientAxisLaw B U b hR hσ S a.val).map
      (coefficientJetAxisMap (allocatedPartitionedJetMatrix B U b S x u v rows) a.val) =
      realDensityMeasure (coefficientJetAxisReference O a.val)
        (allocatedGridJetFactor B U b hR hσ S x u v rows a) := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · change (Measure.pi (fun e => (allocatedLayerIntegerPMFs B U b hR hσ S j i e).toMeasure)).map
        (fun c => allocatedPartitionedJetMatrix B U b S x u v rows j *ᵥ c) =
      realDensityMeasure Measure.count (fun z =>
        (integerMatrixImagePMF _ (allocatedLayerIntegerPMFs B U b hR hσ S j i) z).toReal)
    rw [← pmf_realDensity_count, allocatedPartitionedJetMatrix_eq_physical]
    exact integerMatrixImagePMF_law _ _

theorem allocatedGridJetDensity_probability_data :
    Integrable (allocatedGridJetDensity B U b hR hσ S x u v rows)
      (allocatedFrozenJetReference B U b S O) ∧
    (∫ z, allocatedGridJetDensity B U b hR hσ S x u v rows z
      ∂allocatedFrozenJetReference B U b S O) = 1 := by
  have hp := allocatedGridJetFactor_probability_data B U b S O hR hσ x u v rows
  refine ⟨Integrable.fintype_prod_dep (fun a => (hp a).1), ?_⟩
  change (∫ z, (∏ a, allocatedGridJetFactor B U b hR hσ S x u v rows a (z a))
    ∂Measure.pi (fun a : {a // allocatedGridAxis (I := I) U b S.value a} =>
      coefficientJetAxisReference O a.val)) = 1
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one (fun a _ => (hp a).2)

theorem allocatedGridJetDensity_law :
    (allocatedFrozenCoefficientSource B U b hR hσ S).map
      (allocatedFrozenJetMap B U b S x u v rows) =
      realDensityMeasure (allocatedFrozenJetReference B U b S O)
        (allocatedGridJetDensity B U b hR hσ S x u v rows) := by
  let : ∀ a : {a // allocatedGridAxis (I := I) U b S.value a},
      IsProbabilityMeasure (allocatedCoefficientAxisLaw B U b hR hσ S a.val) :=
    fun a => allocatedCoefficientAxisLaw_probability B U b hR hσ S a.val
  unfold allocatedFrozenCoefficientSource allocatedFrozenJetMap
  rw [Measure.pi_map_pi (fun a =>
    (coefficientJetAxisMap_measurable (allocatedPartitionedJetMatrix B U b S x u v rows) a.val).aemeasurable)]
  simp_rw [allocatedGridJetFactor_law B U b S O hR hσ x u v rows]
  exact realDensityMeasure_pi _ _
    (fun a => (allocatedGridJetFactor_probability_data B U b S O hR hσ x u v rows a).1)
    (fun a z => (allocatedGridJetFactor_mem_Icc B U b hR hσ S x u v rows a z).1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedFixedPositiveDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped BigOperators NNReal

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable (o : OrthonormalBasis I ℝ W)

theorem canonicalMixedDensity_continuous_of_ambient
    (c w : I → ℝ) (f : Fin n → ℝ → ℝ) (p : Fin n → PMF ℤ)
    (hf : ∀ i (k : ℤ), f i ((k : ℝ) / basisAxisScale b i) =
      basisAxisScale b i * (p i k).toReal)
    (hs : ∀ x, mixedCoefficientDensity c w p x ≠ 0 → ∀ d,
      |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤ 1 / 4)
    (hc : Continuous (canonicalAmbientTorusDensity W b o c w f)) :
    Continuous (canonicalMixedDensity W b hb o c w p) := by
  apply (QuotientAddGroup.isQuotientMap_mk
    (latticeSection (standardEuclideanLattice D) W).toAddSubgroup).continuous_iff.mpr
  have hlift : Continuous (fun u : W => fun i => (u.val i : UnitAddCircle)) := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  have he : canonicalMixedDensity W b hb o c w p ∘ QuotientAddGroup.mk =
      fun u : W => canonicalAmbientTorusDensity W b o c w f
        (fun i => (u.val i : UnitAddCircle)) := by
    funext u
    exact (canonicalAmbientTorusDensity_eq W b hb o c w f p hf hs u).symm
  rw [he]
  exact hc.comp hlift

theorem canonicalMixedDensity_continuous
    (c w : I → ℝ) (f : Fin n → ℝ → ℝ) (p : Fin n → PMF ℤ)
    (hf : ∀ i (k : ℤ), f i ((k : ℝ) / basisAxisScale b i) =
      basisAxisScale b i * (p i k).toReal)
    (hs : ∀ x, mixedCoefficientDensity c w p x ≠ 0 → ∀ d,
      |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤ 1 / 4)
    {M L C V : ℝ≥0}
    (hM : ∀ x, 0 ≤ mixedDensityInterpolation c w f x ∧
      mixedDensityInterpolation c w f x ≤ M)
    (hL : LipschitzWith L (mixedDensityInterpolation c w f))
    (hC : ∀ x, ‖normalizedOrthogonalChart W b x‖ ≤ C * ‖x‖)
    (hV : 0 ≤ mixedDensityCovolumeRatio W b ∧ mixedDensityCovolumeRatio W b ≤ V) :
    Continuous (canonicalMixedDensity W b hb o c w p) :=
  canonicalMixedDensity_continuous_of_ambient W b hb o c w f p hf hs
    (canonicalAmbientTorusDensity_bounds W b o c w f hM hL hC hV).2.continuous

theorem canonicalArrayDensity_continuous {J : Type*} [Fintype J]
    (c w : I → J → ℝ) (f : J → Fin n → ℝ → ℝ) (p : Fin n → J → PMF ℤ)
    (hf : ∀ j i (k : ℤ), f j i ((k : ℝ) / basisAxisScale b i) =
      basisAxisScale b i * (p i j k).toReal)
    (hs : ∀ j x, mixedCoefficientDensity (fun i => c i j) (fun i => w i j)
      (fun i => p i j) x ≠ 0 → ∀ d,
        |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤ 1 / 4)
    (hc : ∀ j, Continuous
      (canonicalAmbientTorusDensity W b o (fun i => c i j) (fun i => w i j) (f j))) :
    Continuous (canonicalArrayDensity W b hb o c w p) := by
  apply continuous_finsetProd
  intro j _
  exact (canonicalMixedDensity_continuous_of_ambient W b hb o _ _ (f j) _
    (hf j) (hs j) (hc j)).comp (continuous_apply j)

end Erdos3

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators

theorem canonicalCoefficientDensity_continuous
    {K : Type*} [Fintype K] {m : ℕ} {J I : Fin m → Type*}
    [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (f : ∀ j : Fin m, BoundedCoefficientExponent K (j.val + 1) → Fin (n j) → ℝ → ℝ)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (hf : ∀ j e i (k : ℤ), f j e i ((k : ℝ) / basisAxisScale (b j) i) =
      basisAxisScale (b j) i * (p j i e k).toReal)
    (hs : ∀ j e x, mixedCoefficientDensity (fun i => c j i e) (fun i => w j i e)
      (fun i => p j i e) x ≠ 0 → ∀ d,
        |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (orthonormalMixedChart (o j) x) d| ≤ 1 / 4)
    (hc : ∀ j e, Continuous (canonicalAmbientTorusDensity
      (euclideanSubspace (U j)) (b j) (o j) (fun i => c j i e) (fun i => w j i e) (f j e))) :
    Continuous (canonicalCoefficientDensity U b hb o c w p) := by
  apply continuous_finsetProd
  intro j _
  exact (canonicalArrayDensity_continuous _ (b j) (hb j) (o j) (c j) (w j) (f j) (p j)
    (hf j) (hs j) (hc j)).comp
      ((continuous_apply j).comp (euclideanCoefficientEquiv_continuous U))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
variable (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
variable (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
variable (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)

include hC hV hσ1 Cinv hCinv hchart hsmall

theorem allocatedCoefficientDensity_continuous :
    Continuous (allocatedCoefficientDensity B U b hb o hR hσ S) := by
  apply canonicalCoefficientDensity_continuous U b hb o
    (allocatedLayerCenters B U b S) (allocatedLayerWidths B U b S)
    (fun j e i => allocatedLayerIntegerInterpolation B U b S j i e)
    (allocatedLayerIntegerPMFs B U b hR hσ S)
    (fun j e i => (allocatedLayerIntegerInterpolation_spec B U b S hR hσ j i e).1)
    (allocatedLayerColumns_quarter_support B U b hR hσ S o hσ1 Cinv hCinv hchart hsmall)
  intro j e
  exact (allocatedAmbientFactor_bounds B U b S o C V hC hV hR hσ ⟨j, e⟩).2.continuous

theorem allocatedCoefficientDensity_bounds :
    ∀ x, allocatedCoefficientDensity B U b hb o hR hσ S x ∈
      Set.Icc (0 : ℝ) ((allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)) := by
  intro x
  rw [← allocatedCoefficientAmbientDensity_eq B U b hb o S hR hσ hσ1 Cinv hCinv hchart hsmall x]
  exact (allocatedCoefficientAmbientDensity_bounds B U b o S C V hC hV hR hσ).1 _

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

include ν in
theorem allocatedCoefficientDensity_positive_spec :
    Continuous (allocatedCoefficientDensity B U b hb o hR hσ S) ∧
      (∀ x, allocatedCoefficientDensity B U b hb o hR hσ S x ∈
        Set.Icc (0 : ℝ) ((allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
          Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m))) ∧
      Integrable (allocatedCoefficientDensity B U b hb o hR hσ S) μ ∧
      (∫ x, allocatedCoefficientDensity B U b hb o hR hσ S x ∂μ) = 1 ∧
      (allocatedCoefficientSource B U b hR hσ S).map (canonicalCoefficientSample U b hb o) =
        realDensityMeasure μ (allocatedCoefficientDensity B U b hb o hR hσ S) := by
  have h := allocatedCoefficientDensity_spec B U b hb o hR hσ S hσ1 Cinv hCinv hchart hsmall μ ν
  exact ⟨allocatedCoefficientDensity_continuous B U b hb o hR hσ S C V hC hV
      hσ1 Cinv hCinv hchart hsmall,
    allocatedCoefficientDensity_bounds B U b hb o hR hσ S C V hC hV
      hσ1 Cinv hCinv hchart hsmall, h.2.2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule MeasureTheory VectorPolynomial
open scoped Classical NNReal

theorem exists_allocated_covered_euclidean_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧
    ∀ {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    (root : LayerSamplerVariables G I n B → ℤ)
    (difference : Fin q → LayerSamplerVariables G I n B → ℤ) {P : ℝ}, 0 ≤ P →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P →
    (∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ Real.exp P) →
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
      ∀ (a : ℤ), a ≠ 0 →
      integerScalarLattice (Fin q) a ≤ (Matrix.of difference).mulVecLin.range →
      ∀ {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
      [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
      [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
      [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
      [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
      [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
      (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
      (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
      (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
      {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
      (S : LayerSamplerScale (G := G) B U b R σ) (C V : Fin m → ℝ≥0)
      (_ : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
      (_ : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
        mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
      (_ : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_ : ∀ j, 0 ≤ Cinv j)
      (_ : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
      (_ : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
      (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
      [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
      (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
      let D := allocatedCoefficientDensity B U b hb o hR hσ S
      let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
        Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
      let F := euclideanCoefficientJetMap U root (Matrix.of difference)
        (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
      let cover := quotientIntegerCover (coefficientIntegerLattice U) d
      let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
      ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
        Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) cap) ∧ Integrable f ξ ∧
        (∫ z, f z ∂ξ) = 1 ∧
        (realDensityMeasure μ (fun x => D (cover x))).map F = realDensityMeasure ξ f ∧
        ∀ {X T : Type*} [Fintype T]
          (frequency : T → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
          (c : T → ℂ) {η : ℝ},
          (∀ x, ‖coefficientTorusFourierSum U frequency c x - (D x : ℂ)‖ ≤ η) →
          ∀ (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
          (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
          ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j)
            (v : Option (LayerSamplerVariables G I n B) → X → ℝ),
            ‖affineCubeFourierProjection U root difference frequency p c v -
              (f (F (affineCoefficientCoverSample U p hm d v)) : ℂ)‖ ≤ η := by
  obtain ⟨A, hA, hcover⟩ := exists_affine_covered_euclidean_density m q
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ root difference P hP hK hsite
  obtain ⟨d, hd, hdb, hcover⟩ := hcover root difference hP hK hsite
  refine ⟨d, hd, hdb, ?_⟩
  intro a ha hperiod J _ U _ _ _ _ _ _ b hb o R σ hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
  have hs := allocatedCoefficientDensity_positive_spec B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall μ ν
  exact hcover a ha hperiod U μ ν _ hs.1 hs.2.1 hs.2.2.2.1

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
variable (hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
variable (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ Cinv j * ‖x‖)
variable (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)

include hC hV hσ1 hCinv hchart hsmall in
theorem allocatedCoefficientDensity_fixedScale_le_exp
    {P : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hSP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (x : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
    allocatedCoefficientDensity B U b hb o hR hσ S x ≤
      Real.exp (allocatedFourierLogBudget m P) := by
  have hcap := (allocatedCoefficientDensity_bounds B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall x).2
  have hbudget := allocatedCoefficient_fourier_input_budget B R σ S.value S.positive C V
    hP hm hK hR hσ hRP hσP hcount hI hn hJ hAP hSP hCP hVP
  exact hcap.trans hbudget.2.2.1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped Classical NNReal

theorem exists_allocated_fixed_positive_density (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let root := allocatedPhysicalCubeRoot B U b S c x y
    let dirs := allocatedPhysicalCubeDirections B U b S x y
    let F := euclideanCoefficientJetMap U root dirs
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
      Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) cap) ∧ Integrable f ξ ∧
      (∫ z, f z ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun z => density (cover z))).map F = realDensityMeasure ξ f ∧
      ∀ {X T : Type*} [Fintype T]
        (frequency : T → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ)
        (coeff : T → ℂ) {η : ℝ},
        (∀ z, ‖coefficientTorusFourierSum U frequency coeff z - (density z : ℂ)‖ ≤ η) →
        ∀ (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
        (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
        ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (v : Option (LayerSamplerVariables G I n B) → X → ℝ),
          ‖affineCubeFourierProjection U root dirs frequency p coeff v -
            (f (F (affineCoefficientCoverSample U p hm d v)) : ℂ)‖ ≤ η := by
  obtain ⟨A₀, _, hcover⟩ := exists_fixed_kernel_euclidean_density m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget ((X + C (q + 2 + A₀)) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  let Q := P + (q + 2 : ℕ)
  have hPQ : P ≤ Q := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hbound : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [Q, Polynomial.eval₂_pow, Nat.cast_add, add_assoc] using hbudget P hP
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  obtain ⟨d, hd, hdb, hcover⟩ := hcover (fun g => c (.inl g) + (x g none : ℤ))
    (fun i g => (x g (some i) : ℤ)) (a : ℤ) (by exact_mod_cast ha.ne') hperiod hQ (hG.trans hPQ)
    (kernelCubeBox_site_le_exp (fun g => c (.inl g)) x hc hL)
  refine ⟨d, hd, hdb.trans (Real.exp_le_exp.mpr hbound), ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
  have hs := allocatedCoefficientDensity_positive_spec B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall μ ν
  exact hcover (allocatedPhysicalCubeRoot B U b S c x y) (allocatedPhysicalCubeDirections B U b S x y)
    Sum.inl (fun _ => rfl) (fun _ _ => rfl) U μ ν _ hs.1 hs.2.1 hs.2.2.2.1

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFrozenBlockPMF
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b S.value

noncomputable def allocatedFrozenBlockPMF :
    ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val)
  | ⟨⟨_, .inl _⟩, ha⟩ => False.elim ha
  | ⟨⟨j, .inr i⟩, ha⟩ =>
      (independentProductPMF (allocatedLayerIntegerPMFs B U b hR hσ S j i)).map
        (fun c t => booleanCoefficient (fun _ => c (constantCoefficientSlot _ _)) (rows j t) +
          ∑ q : B ⟨j, Sum.inr i⟩,
            c (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ q) *
              integerBooleanBlockJet
                (fun v r => (u ⟨⟨⟨j, Sum.inr i⟩, ha⟩, q, v⟩ r : ℤ)) (rows j t))

omit [∀ j, Fintype (O j)] in
theorem allocatedGridJetFactor_frozen_blocks
    (x : G → IntegerScalarCubeBox α S.value)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U b S))
    (a : {a // grid a}) (z : CoefficientJetAxisRow O a.val) :
    allocatedGridJetFactor B U b hR hσ S x u v rows a z =
      (allocatedFrozenBlockPMF B U b hR hσ S u rows a z).toReal := by
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · exact False.elim ha
  · have h := allocatedPhysicalGridJetPMF_blocks B U b hR hσ S j i ha x
      (principalAxisJoin grid u v) (rows j)
    have hjoin (q : B ⟨j, Sum.inr i⟩) (w : Fin (j.val + 1)) :
        principalAxisJoin grid u v ⟨⟨j, Sum.inr i⟩, q, w⟩ =
          u ⟨⟨⟨j, Sum.inr i⟩, ha⟩, q, w⟩ := by
      exact congrFun (principalAxisRestrict_join_left grid u v) ⟨⟨⟨j, Sum.inr i⟩, ha⟩, q, w⟩
    unfold allocatedGridJetFactor allocatedFrozenBlockPMF
    apply congrArg (fun p : PMF (O j → ℤ) => (p z).toReal)
    rw [h]
    congr 1
    funext c t
    apply congrArg (fun a : ℤ =>
      booleanCoefficient (fun _ => c (constantCoefficientSlot _ _)) (rows j t) + a)
    apply Finset.sum_congr rfl
    intro q _
    apply congrArg (fun a : ℤ => c (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ q) * a)
    apply congrArg (fun w => integerBooleanBlockJet w (rows j t))
    funext w r
    exact congrArg (fun y => (y r : ℤ)) (hjoin q w)

omit [∀ j, Fintype (O j)] in
theorem allocatedGridJetDensity_frozen_blocks
    (x : G → IntegerScalarCubeBox α S.value)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U b S))
    (z : AllocatedFrozenJetRows B U b S O) :
    allocatedGridJetDensity B U b hR hσ S x u v rows z =
      ∏ a, (allocatedFrozenBlockPMF B U b hR hσ S u rows a (z a)).toReal := by
  unfold allocatedGridJetDensity
  exact Finset.prod_congr rfl (fun a _ =>
    allocatedGridJetFactor_frozen_blocks B U b hR hσ S u rows x v a (z a))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedJetFourierData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem sitePullbackFrequency_unit_bound {K S : Type*} [Fintype S] {m : ℕ}
    {J : Fin m → Type*} (site : S → K → ℤ) (b : ∀ j, Matrix S (J j) ℤ)
    (hsite : ∀ s k, |(site s k : ℝ)| ≤ 1) {B : ℝ}
    (hb : ∀ j s a, |(b j s a : ℝ)| ≤ B)
    (j : Fin m) (e : K →₀ ℕ) (a : J j) :
    |(sitePullbackFrequency site b j e a : ℝ)| ≤ Fintype.card S * B := by
  have hmon (s : S) : |((e.prod (fun k n => site s k ^ n) : ℤ) : ℝ)| ≤ 1 := by
    simp only [Finsupp.prod, Int.cast_prod, Int.cast_pow, Finset.abs_prod, abs_pow]
    exact Finset.prod_le_one₀ (fun k _ => pow_nonneg (abs_nonneg _) _)
      (fun k _ => pow_le_one₀ (abs_nonneg _) (hsite s k))
  simp only [sitePullbackFrequency, Int.cast_sum, Int.cast_mul]
  calc
    _ ≤ ∑ s, |((e.prod (fun k n => site s k ^ n) : ℤ) : ℝ) * (b j s a : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : S, B := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_mul]
      exact (mul_le_mul (hmon s) (hb j s a) (abs_nonneg _) (by norm_num)).trans_eq (one_mul B)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Erdos3.VectorPolynomial

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators Classical

theorem standardPhysicalSite_bound {q : ℕ} (s : Finset (Fin q)) (i : Fin q) :
    |(standardPhysicalSite s i : ℝ)| ≤ 1 := by
  by_cases hi : i ∈ s <;> simp [standardPhysicalSite, integerAffineCube, Matrix.one_apply, hi]

theorem standardSiteFrequency_bound {m q : ℕ} {J : Fin m → Type*}
    (b : ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) {B : ℝ}
    (hb : ∀ j s a, |(b j s a : ℝ)| ≤ B) (j : Fin m) (e : Fin q →₀ ℕ) (a : J j) :
    |(sitePullbackFrequency standardPhysicalSite b j e a : ℝ)| ≤ (2 : ℝ) ^ q * B := by
  simpa only [Fintype.card_finset, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
    sitePullbackFrequency_unit_bound standardPhysicalSite b standardPhysicalSite_bound hb j e a

noncomputable def retainedSiteCoefficient {K F : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ) (a : F) : ℂ :=
  if affineCubeModeFactors U root difference (frequency a) then c a else 0

theorem retainedSiteCoefficient_norm_sum {K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ) :
    (∑ a, ‖retainedSiteCoefficient U root difference frequency c a‖) ≤ ∑ a, ‖c a‖ := by
  apply Finset.sum_le_sum
  intro a _
  unfold retainedSiteCoefficient
  split_ifs <;> simp

theorem retainedSiteFourierSum_standard {K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (y : CoefficientTorus (K := Fin q) U) :
    retainedSiteFourierSum U root difference frequency b c
        (coefficientSiteTorusMap U standardPhysicalSite y) =
      coefficientTorusFourierSum U (fun a => sitePullbackFrequency standardPhysicalSite (b a))
        (retainedSiteCoefficient U root difference frequency c) y := by
  rw [← siteTorusFourierSum_pullback]
  unfold retainedSiteFourierSum siteTorusFourierSum retainedSiteCoefficient
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> simp

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem sampled_density_standard_fourier {K F : Type*} [Fintype K] [Fintype F] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (difference : Fin q → K → ℤ) (d : ℕ) (hd : 0 < d)
    (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice (Fin q) a ≤ (Matrix.of difference).mulVecLin.range)
    (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ)
    (rows : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ) (c : F → ℂ)
    (g : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    {η : ℝ}
    (happrox : ∀ (p : ∀ j, VectorPolynomial K ℝ (J j → ℝ)),
      (∀ j, DegreeLE (1 : K → ℕ) (j.val + 1) (p j)) →
      ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j) (z : Option K → K → ℝ),
        ‖retainedSiteFourierSum U root difference frequency rows c
            (affineCoveredSiteSample U root difference d p hm z) -
          (g (euclideanCoefficientJetMap U root (Matrix.of difference)
            (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
            (affineCoefficientCoverSample U p hm d z)) : ℂ)‖ ≤ η)
    (y : CoefficientTorus (K := Fin q) U) :
    ‖(g (standardPhysicalJetMap U y) : ℂ) -
      coefficientTorusFourierSum U (fun i => sitePullbackFrequency standardPhysicalSite (rows i))
        (retainedSiteCoefficient U root difference frequency c) y‖ ≤ η := by
  have hglobal := sampled_jet_approximation_global U root difference d hd
    (retainedSiteFourierSum U root difference frequency rows c) g happrox
  have h := standard_jet_site_approximation U root (Matrix.of difference) a ha hperiod
    (retainedSiteFourierSum U root difference frequency rows c) g hglobal y
  rw [retainedSiteFourierSum_standard] at h
  rw [norm_sub_rev]
  exact h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped Classical NNReal

theorem exists_allocated_fixed_positive_fourier (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let root := allocatedPhysicalCubeRoot B U b S c x y
    let dirs := allocatedPhysicalCubeDirections B U b S x y
    let F := euclideanCoefficientJetMap U root dirs
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
      Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) cap) ∧ Integrable f ξ ∧
      (∫ z, f z ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun z => density (cover z))).map F = realDensityMeasure ξ f ∧
      ∀ {T : Type*} [Fintype T]
        (frequency : T → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ) {L : ℝ}, 0 ≤ L →
        (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) →
        ∃ rows : T → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
          (∀ a j s t, |(rows a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A) * L) ∧
          ∀ {X : Type*} (coeff : T → ℂ) {η : ℝ},
            (∀ z, ‖coefficientTorusFourierSum U frequency coeff z - (density z : ℂ)‖ ≤ η) →
            ∀ (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
            (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j)) →
            ∀ (hm : ∀ j e, coefficients (p j) e ∈ U j)
              (v : Option (LayerSamplerVariables G I n B) → X → ℝ),
              ‖retainedSiteFourierSum U root dirs frequency rows coeff
                  (affineCoveredSiteSample U root dirs d p hm v) -
                (f (F (affineCoefficientCoverSample U p hm d v)) : ℂ)‖ ≤ η := by
  obtain ⟨A₀, _, hcover⟩ := exists_fixed_kernel_euclidean_density_fourier m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget ((X + C (q + 2 + A₀)) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  let Q := P + (q + 2 : ℕ)
  have hPQ : P ≤ Q := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hbound : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [Q, Polynomial.eval₂_pow, Nat.cast_add, add_assoc] using hbudget P hP
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  obtain ⟨d, hd, hdb, hcover⟩ := hcover (fun g => c (.inl g) + (x g none : ℤ))
    (fun i g => (x g (some i) : ℤ)) (a : ℤ) (by exact_mod_cast ha.ne') hperiod hQ (hG.trans hPQ)
    (kernelCubeBox_site_le_exp (fun g => c (.inl g)) x hc hL)
  refine ⟨d, hd, hdb.trans (Real.exp_le_exp.mpr hbound), ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
  have hs := allocatedCoefficientDensity_positive_spec B U b hb o hR hσ S C V hC hV
    hσ1 Cinv hCinv hchart hsmall μ ν
  intro density cap root dirs F cover ξ
  obtain ⟨f, hfc, hfb, hfi, hfm, hflaw, hf⟩ := hcover (allocatedPhysicalCubeRoot B U b S c x y) (allocatedPhysicalCubeDirections B U b S x y)
    Sum.inl (fun _ => rfl) (fun _ _ => rfl) U μ ν _ hs.1 hs.2.1 hs.2.2.2.1
  refine ⟨f, hfc, hfb, hfi, hfm, hflaw, ?_⟩
  intro T _ frequency L hL hfrequency
  obtain ⟨rows, hrows, happ⟩ := hf frequency hL hfrequency
  refine ⟨rows, ?_, happ⟩
  intro a j s t
  exact (hrows a j s t).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbound) hL)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_uniform_jet_fourier (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let root := allocatedPhysicalCubeRoot B U b S c x y
    let dirs := allocatedPhysicalCubeDirections B U b S x y
    let F := euclideanCoefficientJetMap U root dirs
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
      Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) cap) ∧ Integrable f ξ ∧
      (∫ z, f z ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun z => density (cover z))).map F = realDensityMeasure ξ f ∧
      ∀ {T : Type*} [Fintype T]
        (frequency : T → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ) {L : ℝ}, 0 ≤ L →
        (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ L) →
        ∃ frequency' : T → ∀ j, (Fin q →₀ ℕ) → J j → ℤ,
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t,
            |(frequency' a j e t : ℝ)| ≤ (2 : ℝ) ^ q * (Real.exp ((P + A) ^ A) * L)) ∧
          ∀ (coeff : T → ℂ) {η : ℝ},
            (∀ z, ‖coefficientTorusFourierSum U frequency coeff z - (density z : ℂ)‖ ≤ η) →
            ∃ coeff' : T → ℂ, (∑ a, ‖coeff' a‖) ≤ ∑ a, ‖coeff a‖ ∧
              ∀ z : CoefficientTorus (K := Fin q) U,
                ‖(f (standardPhysicalJetMap U z) : ℂ) -
                  coefficientTorusFourierSum U frequency' coeff' z‖ ≤ η := by
  obtain ⟨A, hA, hsource⟩ := exists_allocated_fixed_positive_fourier m q
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  obtain ⟨d, hd, hdb, hsource⟩ := hsource B U b S c x hP hG hc hL hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap root dirs F cover ξ
  obtain ⟨f, hfc, hfb, hfi, hfm, hflaw, hf⟩ :=
    hsource y hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨f, hfc, hfb, hfi, hfm, hflaw, ?_⟩
  intro T _ frequency L hL hfrequency
  obtain ⟨rows, hrows, happ⟩ := hf frequency hL hfrequency
  refine ⟨fun a => sitePullbackFrequency standardPhysicalSite (rows a), ?_, ?_⟩
  · intro a j e _ t
    exact standardSiteFrequency_bound (rows a) (hrows a) j e t
  intro coeff η happrox
  refine ⟨retainedSiteCoefficient U root dirs frequency coeff,
    retainedSiteCoefficient_norm_sum U root dirs frequency coeff, ?_⟩
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  have hdirs : integerScalarLattice (Fin q) (a : ℤ) ≤ dirs.mulVecLin.range :=
    hperiod.trans (integerPeriod_range_le_of_columns (scalarCubeDifferenceMatrix x) dirs Sum.inl
      (fun _ _ => rfl))
  intro z
  exact sampled_density_standard_fourier U root dirs d hd (a : ℤ)
    (by exact_mod_cast ha.ne') hdirs frequency rows coeff f (happ coeff happrox) z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel Module Submodule MeasureTheory Polynomial
open scoped BigOperators Classical NNReal

theorem exists_allocated_jet_fourier_data (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U b S))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (SiteTorus (Finset (Fin q)) U)] [BorelSpace (SiteTorus (Finset (Fin q)) U)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)
    (_hσ1 : ∀ j, σ j ≤ 1) (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)],
    let density := allocatedCoefficientDensity B U b hb o hR hσ S
    let cap := (allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m)
    let root := allocatedPhysicalCubeRoot B U b S c x y
    let dirs := allocatedPhysicalCubeDirections B U b S x y
    let F := euclideanCoefficientJetMap U root dirs
      (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
    let cover := quotientIntegerCover (coefficientIntegerLattice U) d
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet (Fin q) (j.val + 1) => ν j))
    ∃ f : EuclideanJetLayers U (fun j => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ,
      Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) cap) ∧ Integrable f ξ ∧
      (∫ z, f z ∂ξ) = 1 ∧
      (realDensityMeasure μ (fun z => density (cover z))).map F = realDensityMeasure ξ f ∧
      ∀ (_hm : (m : ℝ) ≤ P)
        (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
        (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
        (_hcount : ∀ j : Fin m,
          (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
        (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
        (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
        (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
        (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
        {δ : ℝ} (_hδ : 0 < δ) (_hδP : δ⁻¹ ≤ Real.exp P),
        let Q := allocatedJetFourierBudget m q A P
        ∃ (Index : Type) (inst : Fintype Index), letI := inst
        ∃ (frequency : Index → ∀ j, (Fin q →₀ ℕ) → J j → ℤ) (coeff : Index → ℂ),
          (∀ a j e, e.degree ≤ j.val + 1 → ∀ t, |(frequency a j e t : ℝ)| ≤ Real.exp Q) ∧
          (∑ a, ‖coeff a‖) ≤ Real.exp Q ∧
          ∀ z : CoefficientTorus (K := Fin q) U,
            ‖(f (standardPhysicalJetMap U z) : ℂ) - coefficientTorusFourierSum U frequency coeff z‖ ≤ δ := by
  obtain ⟨A, hA, hsource⟩ := exists_allocated_uniform_jet_fourier m q
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U b R σ S c x P hP hG hc hL M hperiod
  obtain ⟨d, hd, hdb, hsource⟩ := hsource B U b S c x hP hG hc hL hperiod
  refine ⟨d, hd, hdb, ?_⟩
  intro y _ _ _ _ _ _ hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ _ _ ν _ _
    density cap root dirs F cover ξ
  obtain ⟨f, hfc, hfb, hfi, hfm, hflaw, hfourier⟩ :=
    hsource y hb o hR hσ C V hC hV hσ1 Cinv hCinv hchart hsmall μ ν
  refine ⟨f, hfc, hfb, hfi, hfm, hflaw, ?_⟩
  intro hm hK hRP hσP hcount hI hn hJ hAP hCP hVP δ hδ hδP Q
  obtain ⟨Index, inst, frequency, coeff, _, hfreq, hcoeff, herr⟩ :=
    exists_allocated_coefficient_uniform_fourier B U b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall hP hm hK hRP hσP hcount hI hn hJ
      hAP hL hCP hVP hδ hδP
  let _ := inst
  obtain ⟨frequency', hfreq', hnext⟩ := hfourier frequency (Real.exp_pos _).le hfreq
  obtain ⟨coeff', hcoeff', happ⟩ := hnext coeff (fun z => by rw [norm_sub_rev]; exact herr z)
  have hbudget := allocatedJetFourierBudget_dominates m q A hP
  refine ⟨Index, inst, frequency', coeff', ?_, ?_, happ⟩
  · intro a j e he t
    exact (hfreq' a j e he t).trans hbudget.2.1
  · exact hcoeff'.trans (hcoeff.trans hbudget.2.2)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeIteratedDifferencing
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem mean_row_correlation_sq_le_derivative_correlation {H G : Type*}
    [Fintype H] [Nonempty H] [AddCommGroup G] [Fintype G]
    (f g : H → G → ℂ) :
    (𝔼 h, ‖𝔼 n, f h n * star (g h n)‖) ^ 2 ≤
      𝔼 k, 𝔼 h, ‖𝔼 n, multiplicativeDerivative (f h) k n *
        star (multiplicativeDerivative (g h) k n)‖ := by
  let F (h : H) (n : G) := f h n * star (g h n)
  have hid (h : H) :
      (𝔼 k, 𝔼 n, multiplicativeDerivative (f h) k n *
        star (multiplicativeDerivative (g h) k n)).re =
          ‖𝔼 n, f h n * star (g h n)‖ ^ 2 := by
    have heq (k n : G) : crossDerivative (F h) (F h) k n =
        multiplicativeDerivative (f h) k n * star (multiplicativeDerivative (g h) k n) := by
      simp only [crossDerivative, multiplicativeDerivative, F, star_mul, star_star]
      ring
    have hh := congrArg Complex.re (expect_crossDerivative (F h) (F h))
    simpa only [heq, mul_star_re_eq_norm_sq, F] using hh
  have hrow (h : H) : ‖𝔼 n, f h n * star (g h n)‖ ^ 2 ≤
      𝔼 k, ‖𝔼 n, multiplicativeDerivative (f h) k n *
        star (multiplicativeDerivative (g h) k n)‖ := by
    rw [← hid h, expect_re]
    exact Finset.expect_le_expect (fun k _ => Complex.re_le_norm _)
  calc
    _ ≤ 𝔼 h, ‖𝔼 n, f h n * star (g h n)‖ ^ 2 := expect_square_le _
    _ ≤ 𝔼 h, 𝔼 k, ‖𝔼 n, multiplicativeDerivative (f h) k n *
        star (multiplicativeDerivative (g h) k n)‖ :=
      Finset.expect_le_expect (fun h _ => hrow h)
    _ = _ := Finset.expect_comm _ _ _

theorem mean_row_correlation_sq_le_approximated_derivatives {H G : Type*}
    [Fintype H] [Nonempty H] [AddCommGroup G] [Fintype G]
    (f g : H → G → ℂ) (K : G → H → G → ℂ) (hf : ∀ h n, ‖f h n‖ ≤ 1)
    {ε : ℝ} (herr : ∀ k h, (𝔼 n, ‖multiplicativeDerivative (g h) k n - K k h n‖) ≤ ε) :
    (𝔼 h, ‖𝔼 n, f h n * star (g h n)‖) ^ 2 ≤
      (𝔼 k, 𝔼 h, ‖𝔼 n, multiplicativeDerivative (f h) k n * star (K k h n)‖) + ε := by
  have hrow (k : G) (h : H) :
      ‖𝔼 n, multiplicativeDerivative (f h) k n * star (multiplicativeDerivative (g h) k n)‖ ≤
        ‖𝔼 n, multiplicativeDerivative (f h) k n * star (K k h n)‖ + ε := by
    have hfn (n : G) : ‖multiplicativeDerivative (f h) k n‖ ≤ 1 := by
      rw [multiplicativeDerivative, norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf h n)).trans (hf h (n + k))
    have he := (norm_correlation_sub_le_mean (multiplicativeDerivative (f h) k)
      (multiplicativeDerivative (g h) k) (K k h) hfn).trans (herr k h)
    have ht := norm_le_norm_add_norm_sub
      (𝔼 n, multiplicativeDerivative (f h) k n * star (K k h n))
      (𝔼 n, multiplicativeDerivative (f h) k n * star (multiplicativeDerivative (g h) k n))
    rw [norm_sub_rev] at ht
    linarith
  apply (mean_row_correlation_sq_le_derivative_correlation f g).trans
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun k _ =>
    Finset.expect_le_expect (s := Finset.univ) (fun h _ => hrow k h))
  simpa only [Finset.expect_add_distrib, Fintype.expect_const] using hm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mean_mul_error_le_separate {X : Type*} [Fintype X]
    (u v U V : X → ℂ) {B ε δ : ℝ} (hB : 0 ≤ B)
    (hv : ∀ x, ‖v x‖ ≤ 1) (hU : ∀ x, ‖U x‖ ≤ B)
    (huerr : (𝔼 x, ‖u x - U x‖) ≤ ε) (hverr : (𝔼 x, ‖v x - V x‖) ≤ δ) :
    (𝔼 x, ‖u x * v x - U x * V x‖) ≤ ε + B * δ := by
  have hpoint (x : X) :
      ‖u x * v x - U x * V x‖ ≤ ‖u x - U x‖ + B * ‖v x - V x‖ := by
    calc
      _ = ‖(u x - U x) * v x + U x * (v x - V x)‖ := by congr 1; ring
      _ ≤ ‖u x - U x‖ * ‖v x‖ + ‖U x‖ * ‖v x - V x‖ := by
        simpa only [norm_mul] using norm_add_le ((u x - U x) * v x) (U x * (v x - V x))
      _ ≤ _ := add_le_add (mul_le_of_le_one_right (norm_nonneg _) (hv x))
        (mul_le_mul_of_nonneg_right (hU x) (norm_nonneg _))
  calc
    _ ≤ 𝔼 x, (‖u x - U x‖ + B * ‖v x - V x‖) :=
      Finset.expect_le_expect (fun x _ => hpoint x)
    _ = (𝔼 x, ‖u x - U x‖) + B * (𝔼 x, ‖v x - V x‖) := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    _ ≤ _ := add_le_add huerr (mul_le_mul_of_nonneg_left hverr hB)

theorem mean_row_correlation_sq_le_product_derivatives {H G : Type*}
    [Fintype H] [Nonempty H] [AddCommGroup G] [Fintype G]
    (f u v : H → G → ℂ) (U V : G → H → G → ℂ) {B ε δ : ℝ}
    (hf : ∀ h n, ‖f h n‖ ≤ 1) (hv : ∀ h n, ‖v h n‖ ≤ 1) (hB : 0 ≤ B)
    (hU : ∀ k h n, ‖U k h n‖ ≤ B)
    (huerr : ∀ k h, (𝔼 n, ‖multiplicativeDerivative (u h) k n - U k h n‖) ≤ ε)
    (hverr : ∀ k h, (𝔼 n, ‖multiplicativeDerivative (v h) k n - V k h n‖) ≤ δ) :
    (𝔼 h, ‖𝔼 n, f h n * star (u h n * v h n)‖) ^ 2 ≤
      (𝔼 k, 𝔼 h, ‖𝔼 n, multiplicativeDerivative (f h) k n * star (U k h n * V k h n)‖) +
        (ε + B * δ) := by
  apply mean_row_correlation_sq_le_approximated_derivatives f
    (fun h n => u h n * v h n) (fun k h n => U k h n * V k h n) hf
  intro k h
  have heq : multiplicativeDerivative (fun n => u h n * v h n) k =
      fun n => multiplicativeDerivative (u h) k n * multiplicativeDerivative (v h) k n := by
    funext n
    simp only [multiplicativeDerivative, star_mul]
    ring
  rw [heq]
  apply mean_mul_error_le_separate _ _ _ _ hB _ (hU k h) (huerr k h) (hverr k h)
  intro n
  simp only [multiplicativeDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hv h n)).trans (hv h (n + k))

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct BigOperators

theorem exists_cyclic_second_difference_models_degree (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {I : Type*} [Fintype I]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) {p e : ℝ}
      (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I p)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : Fin 2 => 1)),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card I : ℝ) ≤ Real.exp p → 0 ≤ e →
      ∀ {N : ℕ} [NeZero N], Real.exp (e + 16) ≤ (N : ℝ) →
      ∀ (i j : I) (k : ZMod N), ∃ K : (Fin 2 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s ((p + e + C) ^ C) K) ∧
        ∀ h : ℤ, (𝔼 n : ZMod N,
          ‖cyclicSecondDifference (V.test g i).eval (V.test g j).eval k h n -
            K ![h, (n.val : ℤ)]‖) ≤ Real.exp (-e) := by
  obtain ⟨A, _, htranslate⟩ := exists_integer_translation_equivalence_budget s
  obtain ⟨B, _, happrox⟩ := exists_cyclicSecondDifference_approximation_degree s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ d D p e V g hp hD hI he N _ hN i j k
  let r := (p + A) ^ A
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hmodels (t : ℤ) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s r
      (integerSecondDifference (V.test g i).eval (V.test g j).eval t)) := by
    have E := (htranslate D V g hp hD hI 0 ![0, t]).expansion i j
    change Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s r
      (fun x => (V.test g i).eval (x + 0) * star ((V.test g j).eval (x + ![0, t])))) at E
    have hshift (x : Fin 2 → ℤ) : x + ![0, t] = ![x 0, x 1 + t] := by
      funext a
      fin_cases a <;> simp
    change Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s r
      (fun x => (V.test g i).eval x * star ((V.test g j).eval ![x 0, x 1 + t])))
    simpa only [add_zero, hshift] using E
  have hcost : (r + e + B) ^ B ≤ (p + e + C) ^ C := by
    have hbase : r ≤ (p + e + A) ^ A := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hb : ((p + e + A) ^ A + (p + e) + B) ^ B ≤ (p + e + C) ^ C := by
      simpa [X, Polynomial.eval₂_pow] using hbudget (p + e) (by linarith)
    exact (pow_le_pow_left₀ (by positivity) (by linarith) B).trans hb
  obtain ⟨K, ⟨E⟩, herr⟩ := happrox hr he hN (V.test g i).eval (V.test g j).eval
    (fun x => (V.test g i).norm_eval_le x) (fun x => (V.test g j).norm_eval_le x) hmodels k
  exact ⟨K, ⟨E.mono hcost⟩, herr⟩

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators

theorem exists_differenced_rows_degree (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (T : D.Niltest (fun _ : Fin 2 => 1)) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
      ∀ {N : ℕ} [NeZero N], Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ZMod N → ℂ, (∀ h n, ‖f h n‖ ≤ 1) →
      Real.exp (-p) ≤ (𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
        f h n * star (T.eval ![(h.val : ℤ), (n.val : ℤ)])‖) →
      ∃ K : ZMod N → (Fin 2 → ℤ) → ℂ,
        (∀ k, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s ((p + C) ^ C) (K k))) ∧
        Real.exp (-((p + C) ^ C)) ≤ (𝔼 k : ZMod N, 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
          multiplicativeDerivative (f h) k n * star (K k ![(h.val : ℤ), (n.val : ℤ)])‖) := by
  obtain ⟨A, _, hunit⟩ := exists_unit_vertical_mean_row_model (s + 1)
  obtain ⟨B, _, hcyclic⟩ := UnitVerticalObservable.exists_cyclic_second_difference_models_degree s hs
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((3 * Q + 2 + Polynomial.C B) ^ B + 3 * Q + 20)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D T p hp hT N _ hN f hf hcorr
  classical
  let q := (p + A) ^ A
  let e := 2 * q + 2
  let r := (3 * q + 2 + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : r + 3 * q + 20 ≤ (p + C) ^ C := by
    simpa [X, Q, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := by linarith
  have heC : e ≤ (p + C) ^ C := by dsimp [e]; linarith
  have hN' : Real.exp (e + 16) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (by dsimp [e]; linarith)).trans hN
  obtain ⟨m, _, hmcard, V, hD, hVcorr⟩ := hunit D T hp hT
    (fun h n : ZMod N => ![(h.val : ℤ), (n.val : ℤ)]) f hf hcorr
  have hcard : (Fintype.card (Fin (m + 1)) : ℝ) ≤ Real.exp q := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hmcard
  have hmodels (k : ZMod N) : ∃ K : (Fin 2 → ℤ) → ℂ,
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s r K) ∧
      ∀ h : ℤ, (𝔼 n : ZMod N,
        ‖cyclicSecondDifference (V.test T.orbit 0).eval (V.test T.orbit 0).eval k h n -
          K ![h, (n.val : ℤ)]‖) ≤ Real.exp (-e) := by
    have hh := hcyclic D V T.orbit hq hD hcard he hN' 0 0 k
    have hbudgeteq : ((p + A) ^ A + e + B) ^ B = r := by
      change (q + e + B) ^ B = (3 * q + 2 + B) ^ B
      congr 1
      dsimp [e]
      ring
    simpa only [hbudgeteq] using hh
  choose K hK herror using hmodels
  let g (h n : ZMod N) := (V.test T.orbit 0).eval ![(h.val : ℤ), (n.val : ℤ)]
  have hd := mean_row_correlation_sq_le_approximated_derivatives f g
    (fun k h n => K k ![(h.val : ℤ), (n.val : ℤ)]) hf
    (ε := Real.exp (-e)) (by
      intro k h
      simpa only [g, multiplicativeDerivative, cyclicSecondDifference] using herror k h.val)
  have hlarge : Real.exp (-(2 * q)) ≤
      (𝔼 k : ZMod N, 𝔼 h : ZMod N, ‖𝔼 n : ZMod N,
        multiplicativeDerivative (f h) k n * star (K k ![(h.val : ℤ), (n.val : ℤ)])‖) +
          Real.exp (-e) := by
    have hsquare := (pow_le_pow_left₀ (Real.exp_nonneg (-q)) hVcorr 2).trans hd
    have hexp : Real.exp (-q) ^ 2 = Real.exp (-(2 * q)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rwa [hexp] at hsquare
  have htwo : 2 * Real.exp (-e) ≤ Real.exp (-(2 * q)) := by
    calc
      _ ≤ Real.exp 2 * Real.exp (-e) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [e]; ring
  refine ⟨K, fun k => ⟨(Classical.choice (hK k)).mono hrC⟩, ?_⟩
  apply (Real.exp_le_exp.mpr (neg_le_neg heC)).trans
  linarith

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_differenced_scalar_expansions (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
      (T : D.Niltest (fun _ : Unit => 1)) {p : ℝ}, 0 ≤ p → T.ComplexityLE p →
      ∀ {N : ℕ} [NeZero N], Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 n, f n * star (T.evalCyclic N (fun _ => n))‖ →
      ∃ K : ZMod N → (Unit → ℤ) → ℂ,
        (∀ k, Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) s ((p + C) ^ C) (K k))) ∧
        Real.exp (-((p + C) ^ C)) ≤ (𝔼 k : ZMod N, ‖𝔼 n : ZMod N,
          multiplicativeDerivative f k n * star (K k (fun _ => (n.val : ℤ)))‖) := by
  obtain ⟨A, _, hunit⟩ := RationalFilteredNilmanifold.exists_unit_vertical_mean_row_model (s + 1)
  obtain ⟨B, _, hcyclic⟩ :=
    RationalFilteredNilmanifold.UnitVerticalObservable.exists_cyclic_second_difference_models_degree s hs
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((3 * Q + 2 + Polynomial.C B) ^ B + 3 * Q + 20)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D T p hp hT N _ hN f hf hcorr
  classical
  let projection : Unit → ((Fin 2 → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let U := T.linearPullbackHom projection
  have hU (n : ZMod N) : U.eval ![0, (n.val : ℤ)] = T.evalCyclic N (fun _ => n) := by
    rw [RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom]
    rfl
  let q := (p + A) ^ A
  let e := 2 * q + 2
  let r := (3 * q + 2 + B) ^ B
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have he : 0 ≤ e := by dsimp [e]; linarith
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have htotal : r + 3 * q + 20 ≤ (p + C) ^ C := by
    simpa [X, Q, q, r, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := by linarith
  have heC : e ≤ (p + C) ^ C := by dsimp [e]; linarith
  have hN' : Real.exp (e + 16) ≤ (N : ℝ) :=
    (Real.exp_le_exp.mpr (by dsimp [e]; linarith)).trans hN
  obtain ⟨m, _, hmcard, V, hD, hVcorr⟩ := hunit D U hp hT
    (fun (_ : Unit) (n : ZMod N) => ![0, (n.val : ℤ)]) (fun _ => f) (fun _ => hf)
    (by simpa only [hU, Fintype.expect_const] using hcorr)
  have hcard : (Fintype.card (Fin (m + 1)) : ℝ) ≤ Real.exp q := by
    simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hmcard
  have hmodels (k : ZMod N) : ∃ K : (Fin 2 → ℤ) → ℂ,
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s r K) ∧
      (𝔼 n : ZMod N, ‖cyclicSecondDifference (V.test U.orbit 0).eval
        (V.test U.orbit 0).eval k 0 n - K ![0, (n.val : ℤ)]‖) ≤ Real.exp (-e) := by
    obtain ⟨K, hK, herr⟩ := hcyclic D V U.orbit hq hD hcard he hN' 0 0 k
    have hbudgeteq : ((p + A) ^ A + e + B) ^ B = r := by
      change (q + e + B) ^ B = (3 * q + 2 + B) ^ B
      congr 1
      dsimp [e]
      ring
    exact ⟨K, by simpa only [hbudgeteq] using hK, herr 0⟩
  choose K hK herror using hmodels
  let embedding : Fin 2 → ((Unit → ℤ) →+ ℤ) := fun j =>
    if j = 0 then 0 else
      { toFun := fun x => x (), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hemb (x : Unit → ℤ) : (fun j => embedding j x) = ![0, x ()] := by
    funext j
    fin_cases j <;> simp [embedding]
  let g (n : ZMod N) := (V.test U.orbit 0).eval ![0, (n.val : ℤ)]
  have hc : Real.exp (-q) ≤ ‖𝔼 n : ZMod N, f n * star (g n)‖ := by
    simpa only [Fintype.expect_const] using hVcorr
  have hd := mean_row_correlation_sq_le_approximated_derivatives
    (fun _ : Unit => f) (fun _ : Unit => g)
    (fun k _ n => K k ![0, (n.val : ℤ)]) (fun _ => hf)
    (ε := Real.exp (-e)) (by
      intro k _
      simpa only [g, multiplicativeDerivative, cyclicSecondDifference] using herror k)
  simp only [Fintype.expect_const] at hd
  have hlarge : Real.exp (-(2 * q)) ≤
      (𝔼 k : ZMod N, ‖𝔼 n : ZMod N,
        multiplicativeDerivative f k n * star (K k ![0, (n.val : ℤ)])‖) + Real.exp (-e) := by
    have hsq := (pow_le_pow_left₀ (Real.exp_nonneg (-q)) hc 2).trans hd
    have hexp : Real.exp (-q) ^ 2 = Real.exp (-(2 * q)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rwa [hexp] at hsq
  have htwo : 2 * Real.exp (-e) ≤ Real.exp (-(2 * q)) := by
    calc
      _ ≤ Real.exp 2 * Real.exp (-e) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (2 : ℝ)]) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [e]; ring
  refine ⟨fun k x => K k ![0, x ()], ?_, ?_⟩
  · intro k
    have E := ((Classical.choice (hK k)).linearPullbackHom embedding).mono hrC
    simpa only [hemb] using (show Nonempty _ from ⟨E⟩)
  · apply (Real.exp_le_exp.mpr (neg_le_neg heC)).trans
    linarith

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_many_native_derivative_correlations (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ n, ‖f n‖ ≤ 1) →
      Nonempty (NativeVectorCorrelation (s + 1) N p (fun _ : Unit => f)) →
      ∃ H : Finset (ZMod N), H.Nonempty ∧ Real.exp (-((p + C) ^ C)) * N ≤ (H.card : ℝ) ∧
        ∀ h ∈ H, Nonempty (NativeVectorCorrelation s N ((p + C) ^ C)
          (fun _ : Unit => multiplicativeDerivative f h)) := by
  obtain ⟨A, _, hdifference⟩ := exists_differenced_scalar_expansions s hs
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (4 * Q + 2)
  refine ⟨C, hC, ?_⟩
  intro N _ p hp hN f hf ⟨V⟩
  classical
  let q := (p + A) ^ A
  let t := 3 * q + 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htotal : 4 * q + 2 ≤ (p + C) ^ C := by
    simpa [X, Q, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith
  have htC : t ≤ (p + C) ^ C := by dsimp [t]; linarith
  have htqC : t + q ≤ (p + C) ^ C := by dsimp [t]; linarith
  obtain ⟨K, hK, hmean⟩ := hdifference V.model V.test hp V.complexity
    ((Real.exp_le_exp.mpr hqC).trans hN) f hf V.correlation
  let c (k : ZMod N) := ‖𝔼 n : ZMod N,
    multiplicativeDerivative f k n * star (K k (fun _ => (n.val : ℤ)))‖
  let z (k : ZMod N) := Real.exp (-(2 * q)) * c k
  have hcap (k : ZMod N) : c k ≤ Real.exp (2 * q) := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (multiplicativeDerivative_norm_le_one f hf k n)).trans
        ((Classical.choice (hK k)).norm_eval_le _)
  have hzcap (k : ZMod N) : z k ≤ 1 := by
    calc
      _ ≤ Real.exp (-(2 * q)) * Real.exp (2 * q) :=
        mul_le_mul_of_nonneg_left (hcap k) (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hzmean : Real.exp (-(3 * q)) ≤ 𝔼 k, z k := by
    change Real.exp (-(3 * q)) ≤ 𝔼 k, Real.exp (-(2 * q)) * c k
    rw [← Finset.mul_expect]
    have heq : Real.exp (-(3 * q)) = Real.exp (-(2 * q)) * Real.exp (-q) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hmean (Real.exp_nonneg _)
  obtain ⟨H, hHsize, hHcorr⟩ :=
    exists_dense_level_set z (Real.exp_nonneg (-(3 * q))) hzcap hzmean
  have hhalf : Real.exp (-t) ≤ Real.exp (-(3 * q)) / 2 := by
    apply (Real.exp_le_exp.mpr (by dsimp [t]; linarith : -t ≤ -(3 * q) - 1)).trans
    exact exp_sub_one_le_half_exp (-(3 * q))
  have hdense : Real.exp (-t) * N ≤ (H.card : ℝ) := by
    simpa only [ZMod.card] using
      (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (Fintype.card (ZMod N)))).trans hHsize
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hH : H.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < Real.exp (-t) * (N : ℝ)) hdense
  refine ⟨H, hH, (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg htC)) (Nat.cast_nonneg N)).trans hdense, ?_⟩
  intro k hk
  have hzle : z k ≤ c k := mul_le_of_le_one_left (norm_nonneg _)
    (Real.exp_le_one_iff.mpr (by linarith))
  have hc : Real.exp (-t) ≤ c k := hhalf.trans ((hHcorr k hk).trans hzle)
  let E := Classical.choice (hK k)
  obtain ⟨i, hi⟩ := E.select_sample_correlation Finset.univ (fun (n : ZMod N) (_ : Unit) => (n.val : ℤ))
    (multiplicativeDerivative f k) hc
  exact ⟨{
    L := E.L i
    dim := E.dim i
    model := E.model i
    test := E.test i
    complexity := (E.complexity i).mono hqC
    coordinate := ()
    correlation := (Real.exp_le_exp.mpr (neg_le_neg htqC)).trans hi }⟩

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct BigOperators

theorem exists_univariate_cyclic_difference_models (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {I : Type*} [Fintype I]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) {p e : ℝ}
      (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I p)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card I : ℝ) ≤ Real.exp p → 0 ≤ e →
      ∀ {N : ℕ} [NeZero N], Real.exp (e + 16) ≤ (N : ℝ) →
      ∀ (i j : I) (k : ZMod N), ∃ K : (Unit → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) s ((p + e + C) ^ C) K) ∧
        (𝔼 n : ZMod N,
          ‖(V.test g i).eval (fun _ => (n.val : ℤ)) *
              star ((V.test g j).eval (fun _ => ((n + k).val : ℤ))) -
            K (fun _ => (n.val : ℤ))‖) ≤ Real.exp (-e) := by
  obtain ⟨C, hC, htwo⟩ := exists_cyclic_second_difference_models_degree s hs
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ d D p e V g hp hD hI he N _ hN i j k
  let A : Unit → ((Fin 2 → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let g₂ := ((V.test g i).linearPullbackHom A).orbit
  have heval (l : I) (x : Fin 2 → ℤ) :
      (V.test g₂ l).eval x = (V.test g l).eval (fun _ => x 1) := by
    change ((V.test g l).linearPullbackHom A).eval x = _
    exact (V.test g l).eval_linearPullbackHom A x
  obtain ⟨K, ⟨E⟩, herr⟩ := htwo D V g₂ hp hD hI he hN i j k
  let B : Fin 2 → ((Unit → ℤ) →+ ℤ) :=
    ![0, { toFun := fun x => x (), map_zero' := rfl, map_add' := fun _ _ => rfl }]
  have hB (x : Unit → ℤ) : (fun l => B l x) = ![0, x ()] := by
    funext l
    fin_cases l <;> rfl
  refine ⟨fun x => K ![0, x ()], ?_, ?_⟩
  · exact ⟨by simpa only [hB] using E.linearPullbackHom B⟩
  · simpa only [cyclicSecondDifference, heval, Matrix.cons_val_one, Matrix.cons_val_zero] using herr 0

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_iterated_native_derivative_correlations (k d : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {N : ℕ} [NeZero N] {p : ℝ}, 0 ≤ p →
      Real.exp ((p + C) ^ C) ≤ (N : ℝ) →
      ∀ f : ZMod N → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      Nonempty (NativeVectorCorrelation (k + d) N p (fun _ : Unit => f)) →
      ∃ Q : Finset (Fin d → ZMod N), Q.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * (N : ℝ) ^ d ≤ (Q.card : ℝ) ∧
        ∀ u ∈ Q, Nonempty (NativeVectorCorrelation k N ((p + C) ^ C)
          (fun _ : Unit => cubeProduct f (List.ofFn u))) := by
  induction d with
  | zero =>
    refine ⟨2, le_rfl, ?_⟩
    intro N _ p hp _ f _ ⟨V⟩
    classical
    have hq : 0 ≤ (p + 2) ^ 2 := sq_nonneg _
    have hpq : p ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
    refine ⟨Finset.univ, Finset.univ_nonempty, ?_, ?_⟩
    · simpa using (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq))
    · intro u _
      have hfun : (fun _ : Unit => cubeProduct f (List.ofFn u)) = (fun _ : Unit => f) := by
        funext _ x
        simp only [List.ofFn_zero, cubeProduct_nil]
      rw [hfun]
      exact ⟨V.mono hpq⟩
  | succ d ih =>
    obtain ⟨a, _, hstep⟩ := exists_many_native_derivative_correlations (k + d) (by omega)
    obtain ⟨b, _, hiter⟩ := ih
    let X : Polynomial ℕ := Polynomial.X
    let P := (X + Polynomial.C a) ^ a
    let R := (P + Polynomial.C b) ^ b
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + R)
    refine ⟨C, hC, ?_⟩
    intro N _ p hp hN f hf hc
    classical
    let q := (p + a) ^ a
    let r := (q + b) ^ b
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hsum : q + r ≤ (p + C) ^ C := by
      simpa [X, P, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
    have hqC : q ≤ (p + C) ^ C := by linarith
    have hrC : r ≤ (p + C) ^ C := by linarith
    obtain ⟨H, hH, hHdense, hHcorr⟩ := hstep hp ((Real.exp_le_exp.mpr hqC).trans hN)
      f hf (by simpa only [Nat.add_assoc] using hc)
    have hdata (h : H) := hiter hq ((Real.exp_le_exp.mpr hrC).trans hN)
      (multiplicativeDerivative f h.val) (multiplicativeDerivative_norm_le_one f hf h.val)
      (hHcorr h.val h.property)
    choose K _hK hKdense hKcorr using hdata
    obtain ⟨Q, hQdense, hQmem⟩ := dense_tuple_fibers d H K (Real.exp_nonneg (-r))
      (by simpa only [ZMod.card] using hHdense)
      (fun h => by simpa only [ZMod.card] using hKdense h)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hQ : Q.Nonempty := by
      apply Finset.card_pos.mp
      exact_mod_cast lt_of_lt_of_le
        (by positivity : 0 < Real.exp (-q) * Real.exp (-r) * (Fintype.card (ZMod N) : ℝ) ^ (d + 1)) hQdense
    refine ⟨Q, hQ, ?_, ?_⟩
    · have heq : Real.exp (-(q + r)) = Real.exp (-q) * Real.exp (-r) := by rw [neg_add, Real.exp_add]
      have hsmall := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (neg_le_neg hsum)) (pow_nonneg (Nat.cast_nonneg N) (d + 1))
      rw [heq] at hsmall
      exact hsmall.trans (by simpa only [ZMod.card] using hQdense)
    · intro u hu
      obtain ⟨h, hh, htail⟩ := (hQmem u).mp hu
      have hlist : List.ofFn u = h.val :: List.ofFn (Fin.tail u) := by
        rw [List.ofFn_succ, ← hh]
        rfl
      obtain ⟨V⟩ := hKcorr h (Fin.tail u) htail
      have hfun : (fun _ : Unit => cubeProduct f (List.ofFn u)) =
          (fun _ : Unit => cubeProduct (multiplicativeDerivative f h.val)
            (List.ofFn (Fin.tail u))) := by
        funext _ x
        rw [hlist, cubeProduct_cons_eq_derivative]
      rw [hfun]
      exact ⟨V.mono hrC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedApproximationError
noncomputable section
namespace OAI

section

namespace Erdos3

theorem allocated_native_approximation_error
    {u p Q P K cap tau ε : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hcap : 0 ≤ cap)
    (hKP : K ≤ Real.exp p) (hcapP : cap ≤ Real.exp p)
    (htau : tau ≤ Real.exp (-(u + 3)))
    (hP : u + 2 * p + Q + 30 ≤ P)
    (hε : ε ≤ 6 * positiveProjectionAccuracy P) :
    2 * tau + 2 * K * (cap + 2 / Real.exp (-Q)) * ε ≤ Real.exp (-u) := by
  have hP0 : 0 ≤ P := by linarith
  have hεP : ε ≤ 2 * Real.exp (-P) := by
    have h := (positiveProjectionAccuracy_mass_bound hP0).1
    linarith
  have hcapQ : cap + 2 / Real.exp (-Q) ≤ 3 * Real.exp (p + Q) := by
    have h1 := Real.exp_le_exp.mpr (le_add_of_nonneg_right hQ : p ≤ p + Q)
    have h2 := Real.exp_le_exp.mpr (le_add_of_nonneg_left hp : Q ≤ p + Q)
    simp only [Real.exp_neg, div_eq_mul_inv, inv_inv]
    linarith
  have htail : 2 * K * (cap + 2 / Real.exp (-Q)) * ε ≤
      12 * Real.exp (2 * p + Q - P) := by
    calc
      _ ≤ 2 * K * (cap + 2 / Real.exp (-Q)) * (2 * Real.exp (-P)) :=
        mul_le_mul_of_nonneg_left hεP (by positivity)
      _ ≤ 2 * Real.exp p * (3 * Real.exp (p + Q)) * (2 * Real.exp (-P)) := by
        gcongr
      _ = 12 * (Real.exp p * Real.exp (p + Q) * Real.exp (-P)) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have h3 : 2 * Real.exp (-3 : ℝ) ≤ 1 / 2 := by
    have he : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    calc
      _ = 2 / Real.exp 3 := by rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ 2 / (4 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he
      _ = _ := by norm_num
  have h30 : 12 * Real.exp (-30 : ℝ) ≤ 1 / 2 := by
    have he : (24 : ℝ) ≤ Real.exp 30 := by linarith [Real.add_one_le_exp (30 : ℝ)]
    calc
      _ = 12 / Real.exp 30 := by rw [Real.exp_neg, div_eq_mul_inv]
      _ ≤ 12 / (24 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) he
      _ = _ := by norm_num
  have hsmall : 2 * tau ≤ Real.exp (-u) / 2 := by
    calc
      _ ≤ 2 * Real.exp (-(u + 3)) := mul_le_mul_of_nonneg_left htau (by norm_num)
      _ = Real.exp (-u) * (2 * Real.exp (-3)) := by rw [neg_add, Real.exp_add]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg (-u))]
  have htail' : 2 * K * (cap + 2 / Real.exp (-Q)) * ε ≤ Real.exp (-u) / 2 := by
    apply htail.trans
    calc
      _ ≤ 12 * Real.exp (-u - 30) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ = Real.exp (-u) * (12 * Real.exp (-30)) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h30 (Real.exp_nonneg (-u))]
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrescribedSquareImagePartition
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_specified_square_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d dV : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      (V : RationalFilteredNilmanifold D.filtration.squareLieSubalgebra s dV) {p : ℝ},
      2 ≤ p → D.GeometryComplexityLE p → V.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight ((pi (fun _ : Bool => D)).basis.repr
        (D.filtration.squarePairMap (V.basis j)) i) ≤ p) →
      ∃ (Δ : Bool → Subgroup D.filtration.Group) (l : Bool → ℕ)
        (hl : ∀ i, 0 < l i)
        (hlin : ∀ i, scaledIntegerGrid (l i) ⊆ bchSubgroupCoordinates D.basis (Δ i))
        (hlout : ∀ i, bchSubgroupCoordinates D.basis (Δ i) ⊆ denominatorGrid (l i)),
        let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
        (∀ i, Δ i ≤ D.lattice ∧ ((Δ i).subgroupOf D.lattice).Characteristic ∧
          ((Δ i).subgroupOf D.lattice).Normal ∧ ((Δ i).subgroupOf D.lattice).FiniteIndex ∧
          ((Δ i).relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
        letI : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
        letI := V.metricSpace
        ∀ ε γ : D.RealGroup, γ ∈ D.realLattice →
          (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 2) ^ k)) →
          ∀ a b c d : D.RealGroup, ∀ u v : D.filtration.squareFiltration.realification.Group,
            D.filtration.realSquareFstHom u = ε⁻¹ * a * γ⁻¹ →
            D.filtration.realSquareSndHom u = b →
            D.filtration.realSquareFstHom v = ε⁻¹ * c * γ⁻¹ →
            D.filtration.realSquareSndHom v = d →
            ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ Real.exp (-((p + C) ^ C)) →
              dist (QuotientGroup.mk a : (E true).Space) (QuotientGroup.mk c) ≤ ρ →
              dist (QuotientGroup.mk b : (E false).Space) (QuotientGroup.mk d) ≤ ρ →
              dist (QuotientGroup.mk u : V.Space) (QuotientGroup.mk v) ≤
                Real.exp ((p + C) ^ C) * ρ := by
  obtain ⟨A, _, hrecovery⟩ := exists_factorwise_subgroup_recovery s k
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 2) ^ 2 + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + (R + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d dV _ _ _ _ D _ _ _ _ V p hp hD hV hmatrix
  have hp0 : 0 ≤ p := by linarith
  let D₂ := fun _ : Bool => D
  let : FiniteDimensional ℚ (Bool → L) := (productFinBasis D₂).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (Bool → L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (Bool → L)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (Bool → L)) := realification_moduleTopology_t2 (productFinBasis D₂)
  let r := p + (p + 2) ^ 2 + 2
  have hpr : p ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + 2)]
  have hrr : (p + 2) ^ 2 ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hp0.trans hpr
  have hbool : (Fintype.card Bool : ℝ) ≤ p := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp
  have hprod := (pi_geometry D₂ hp0 hbool (fun _ => hD)).mono (pi D₂) hrr
  obtain ⟨Δ, l, hl, hlin, hlout, hindex, hE, _, hrecover⟩ :=
    hrecovery D₂ V D.filtration.squarePairMap D.filtration.squarePairMap_injective
      hr (hbool.trans hpr) (fun _ => hD.mono D hpr) hprod (hV.mono V hpr)
      (fun i j => (hmatrix i j).trans hpr)
      1 (by decide) (by simpa only [Nat.cast_one] using Real.one_le_exp hr)
  let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
  have hsum : r + (r + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp0
  have hAC : (r + A) ^ A ≤ (p + C) ^ C := (le_add_of_nonneg_left hr).trans hsum
  refine ⟨Δ, l, hl, hlin, hlout, ?_, fun i => (hE i).mono (E i) hAC, ?_⟩
  · intro i
    rcases hindex i with ⟨hle, hchar, hnormal, hfinite, hbound⟩
    exact ⟨hle, hchar, hnormal, hfinite, hbound.trans (Real.exp_le_exp.mpr hAC)⟩
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  let := V.metricSpace
  dsimp only
  intro ε γ hγ hε a b c d u v huf hus hvf hvs ρ hρ hsmall hfirst hsecond
  let e := realBCHPiEquiv (fun _ : Bool => D.filtration)
  let K := e.symm (fun flag => cond flag γ 1)
  let B := e.symm (fun flag => cond flag ε⁻¹ 1)
  let P := e.symm (fun flag => cond flag a b)
  let Q := e.symm (fun flag => cond flag c d)
  have hK : K ∈ (pi D₂).realLattice := by
    apply pi_symm_mem_realLattice D₂
    intro flag
    cases flag
    · exact D.realLattice.one_mem
    · exact hγ
  have hgrid : ((pi D₂).basis.baseChange ℝ).equivFun (1 : (pi D₂).RealGroup).coord ∈
      realDenominatorGrid 1 := by
    refine ⟨fun _ => 0, ?_⟩
    simp only [coord_one, map_zero, Nat.cast_one, one_smul, Int.cast_zero, Pi.zero_def]
  have hB : ∀ i, |((pi D₂).basis.baseChange ℝ).repr B.coord i| ≤ Real.exp ((r + 2) ^ k) := by
    intro i
    exact (D.squareNormalizer_coordinate_bound ε (Real.exp_pos _).le hε i).trans
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith) k))
  have hu : B * P * (K⁻¹ * 1) = D.filtration.realSquarePairHom u := by
    simpa only [mul_one] using D.filtration.realSquarePairHom_normalization ε γ a b u huf hus
  have hv : B * Q * (K⁻¹ * 1) = D.filtration.realSquarePairHom v := by
    simpa only [mul_one] using D.filtration.realSquarePairHom_normalization ε γ c d v hvf hvs
  have hnear : ρ ≤ Real.exp (-((r + A) ^ A)) :=
    hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg hAC))
  have hP (flag : Bool) : productProjectionHom D₂ flag P = cond flag a b :=
    productProjectionHom_pi_symm D₂ (fun flag => cond flag a b) flag
  have hQ (flag : Bool) : productProjectionHom D₂ flag Q = cond flag c d :=
    productProjectionHom_pi_symm D₂ (fun flag => cond flag c d) flag
  have hinput : ∀ i, dist (QuotientGroup.mk (productProjectionHom D₂ i P) : (E i).Space)
      (QuotientGroup.mk (productProjectionHom D₂ i Q)) ≤ ρ := by
    intro flag
    rw [hP, hQ]
    cases flag
    · exact hsecond
    · exact hfirst
  have hd := hrecover K hK 1 hgrid B B P Q u v hB hu hv ρ hρ hnear hinput
    (fun _ => by simpa only [dist_self] using hρ)
  exact hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hAC) hρ)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

def SquareImageRecoverySpec (s t k C : ℕ) : Prop :=
    ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d dV dQ : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      (V : RationalFilteredNilmanifold D.filtration.squareLieSubalgebra s dV)
      (Q : RationalFilteredNilmanifold M t dQ)
      (φ : D.filtration.squareLieSubalgebra →ₗ⁅ℚ⁆ M) {p : ℝ},
      2 ≤ p → D.GeometryComplexityLE p → V.GeometryComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight ((pi (fun _ : Bool => D)).basis.repr
        (D.filtration.squarePairMap (V.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr (φ (V.basis j)) i) ≤ p) →
      ∃ (Δ : Bool → Subgroup D.filtration.Group) (l : Bool → ℕ)
        (hl : ∀ i, 0 < l i)
        (hlin : ∀ i, scaledIntegerGrid (l i) ⊆ bchSubgroupCoordinates D.basis (Δ i))
        (hlout : ∀ i, bchSubgroupCoordinates D.basis (Δ i) ⊆ denominatorGrid (l i)),
        let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
        (∀ i, Δ i ≤ D.lattice ∧ ((Δ i).subgroupOf D.lattice).Characteristic ∧
          ((Δ i).subgroupOf D.lattice).Normal ∧ ((Δ i).subgroupOf D.lattice).FiniteIndex ∧
          ((Δ i).relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
        letI : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
        letI := Q.metricSpace
        let ψ := realificationMap (hnil := D.filtration.squareFiltration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) φ
        ∀ ε γ : D.RealGroup, γ ∈ D.realLattice →
          (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 2) ^ k)) →
          ∀ a b c d : D.RealGroup, ∀ u v : D.filtration.squareFiltration.realification.Group,
            D.filtration.realSquareFstHom u = ε⁻¹ * a * γ⁻¹ →
            D.filtration.realSquareSndHom u = b →
            D.filtration.realSquareFstHom v = ε⁻¹ * c * γ⁻¹ →
            D.filtration.realSquareSndHom v = d →
            ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ Real.exp (-((p + C) ^ C)) →
              dist (QuotientGroup.mk a : (E true).Space) (QuotientGroup.mk c) ≤ ρ →
              dist (QuotientGroup.mk b : (E false).Space) (QuotientGroup.mk d) ≤ ρ →
              dist (QuotientGroup.mk (ψ u) : Q.Space) (QuotientGroup.mk (ψ v)) ≤
                Real.exp ((p + C) ^ C) * ρ

theorem exists_square_image_recovery (s t k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ SquareImageRecoverySpec.{u, v} s t k C := by
  obtain ⟨A, _, hsource⟩ := exists_native_source_cover
  obtain ⟨B, _, hrecovery⟩ := exists_specified_square_recovery s k
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (R + (R + Polynomial.C B) ^ B + (R + 3) ^ 2)
  refine ⟨C, hC, ?_⟩
  dsimp only [SquareImageRecoverySpec]
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d dV dQ D _ _ _ _ V Q φ p hp hD hV hQ hpair hφ
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨Λ, _, _, _, _, _, m, hm, hin, hout, hVc, hmap⟩ := hsource V Q φ hp0 hV hQ hφ
  let V' := V.withLattice Λ m hm hin hout
  let r := p + (p + A) ^ A
  have hpr : p ≤ r := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hr : 0 ≤ r := hp0.trans hpr
  have hAr : (p + A) ^ A ≤ r := le_add_of_nonneg_left hp0
  have hVr : V'.GeometryComplexityLE r := hVc.mono V' hAr
  obtain ⟨Δ, l, hl, hlin, hlout, hindex, hE, hrecover⟩ :=
    hrecovery D V' (hp.trans hpr) (hD.mono D hpr) hVr (fun i j => (hpair i j).trans hpr)
  let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
  have htotal : r + (r + B) ^ B + (r + 3) ^ 2 ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp0
  have hBC : (r + B) ^ B ≤ (p + C) ^ C := by nlinarith [sq_nonneg (r + 3)]
  have hsum : (r + 3) ^ 2 + (r + B) ^ B ≤ (p + C) ^ C := by linarith
  refine ⟨Δ, l, hl, hlin, hlout, ?_, fun i => (hE i).mono (E i) hBC, ?_⟩
  · intro i
    obtain ⟨hle, hchar, hnormal, hfinite, hbound⟩ := hindex i
    exact ⟨hle, hchar, hnormal, hfinite, hbound.trans (Real.exp_le_exp.mpr hBC)⟩
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  let := Q.metricSpace
  let := V'.metricSpace
  intro ε γ hγ hε a b c d u v huf hus hvf hvs ρ hρ hsmall hfirst hsecond
  have hεr : ∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((r + 2) ^ k) := by
    intro i
    exact (hε i).trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith : p + 2 ≤ r + 2) k))
  have hsquare := hrecover ε γ hγ hεr a b c d u v huf hus hvf hvs ρ hρ
    (hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg hBC))) hfirst hsecond
  have hprojection := nativeMap_dist_le V' Q φ hmap hr hVr (hQ.mono Q hpr)
    (fun i j => (hφ i j).trans hpr) u v
  apply hprojection.trans
  calc
    _ ≤ Real.exp ((r + 3) ^ 2) * (Real.exp ((r + B) ^ B) * ρ) :=
      mul_le_mul_of_nonneg_left hsquare (Real.exp_pos _).le
    _ = Real.exp ((r + 3) ^ 2 + (r + B) ^ B) * ρ := by rw [← mul_assoc, ← Real.exp_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum) hρ

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

def PrescribedSquareImagePartitionSpec (s t k₀ a C : ℕ) : Prop :=
    ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d dV dQ : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      (V : RationalFilteredNilmanifold D.filtration.squareLieSubalgebra s dV)
      (Q : RationalFilteredNilmanifold M t dQ)
      (φ : D.filtration.squareLieSubalgebra →ₗ⁅ℚ⁆ M)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      (c : ℤ) (q N : ℕ) [NeZero q] [NeZero N] {p ε : ℝ},
      1 ≤ s → 2 ≤ p → D.GeometryComplexityLE p → V.GeometryComplexityLE p →
      Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight ((pi (fun _ : Bool => D)).basis.repr
        (D.filtration.squarePairMap (V.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr (φ (V.basis j)) i) ≤ p) →
      (q : ℝ) ≤ Real.exp p → 0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ 1 / δ ≤ Real.exp ((p + C) ^ C) ∧
        ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
          (Fintype.card ((Fin n × ZMod q) × Fin k) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ A : ((Fin n × ZMod q) × Fin k) → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            (∀ j x, 0 < A j x → (x.val : ZMod q) = j.1.2) ∧
            (∀ j x y, 0 < A j x → 0 < A j y →
              dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ δ) ∧
            (∀ h : ZMod N, ((cyclicWrapExceptional h δ).card : ℝ) / N ≤ 6 * δ + 3 / N) ∧
            letI := Q.metricSpace
            let ψ := realificationMap (hnil := D.filtration.squareFiltration.lowerCentralSeries_eq_bot)
              (hM := Q.filtration.lowerCentralSeries_eq_bot) φ
            ∀ (h : ZMod N) (branch : Fin 2) (η γ : D.RealGroup)
              (rSq : D.filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1)),
                γ ∈ D.realLattice →
                (∀ i, |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp ((p + 2) ^ k₀)) →
                (∀ z : Unit → ℤ,
                  D.filtration.realSquareFstHom
                    (D.filtration.squareFiltration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) z rSq) =
                      η⁻¹ * D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                        (z + fun _ => (h.val : ℤ) - (branch.val : ℤ) * N) g * γ⁻¹ ∧
                  D.filtration.realSquareSndHom
                    (D.filtration.squareFiltration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) z rSq) =
                      D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                        (z + fun _ => c) g) →
                ∀ i j x y,
                  x ∉ cyclicWrapExceptional h δ → y ∉ cyclicWrapExceptional h δ →
                  0 < A i x * A j (x + h) → 0 < A i y * A j (y + h) →
                  dist (QuotientGroup.mk (ψ
                      (D.filtration.squareFiltration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) rSq)) : Q.Space)
                    (QuotientGroup.mk (ψ
                      (D.filtration.squareFiltration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) (fun _ => (y.val : ℤ)) rSq))) ≤ ε

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_prescribed_square_image_partition (s t k₀ a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ PrescribedSquareImagePartitionSpec s t k₀ a C := by
  obtain ⟨R, _, hrec⟩ := exists_square_image_recovery.{0, 0} s t k₀
  let B : ℕ := Classical.choose (exists_anchored_observation_partition s 1)
  have hpartition := @(Classical.choose_spec (exists_anchored_observation_partition s 1)).2
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C R) ^ R
  let T := X + U + (X + 2) ^ a + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  dsimp only [PrescribedSquareImagePartitionSpec]
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d dV dQ D _ _ _ _ V Q φ g c q N _ _ p ε
    hs hp hD hV hQ hpair hφ hq hε hε1 hεinv
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨Δ, l, hl, hlin, hlout, _, hE, hrecover⟩ := hrec D V Q φ hp hD hV hQ hpair hφ
  let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
  let r := (p + R) ^ R
  let K := (p + 2) ^ a
  let u := p + r + K + 2
  let δ := ε * Real.exp (-r)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpu : p ≤ u := by dsimp [u]; linarith
  have hru : r ≤ u := by dsimp [u]; linarith
  have hku : K + r ≤ u := by dsimp [u]; linarith
  have hu : 0 ≤ u := hp0.trans hpu
  obtain ⟨hδ, hδε, hδsmall, hδerror, hδinv⟩ := recovery_precision_bounds hr hε hε1 hεinv
  have htotal : u + (u + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, U, T, r, K, u, Polynomial.eval₂_pow] using hbudget p hp0
  have hcost : (u + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hu).trans htotal
  have huC : u ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans htotal
  have hrC : r ≤ (p + C) ^ C := hru.trans huC
  let E' : Unit → Bool → RationalFilteredNilmanifold L s d := fun _ => E
  let g' : ∀ i b, (E' i b).filtration.realification.PolynomialOrbit (fun _ : Unit => 1) :=
    fun _ _ => g
  have hδinverse : 1 / δ ≤ Real.exp ((u + 2) ^ 1) := by
    apply hδinv.trans (Real.exp_le_exp.mpr _)
    rw [pow_one]
    linarith
  obtain ⟨n, k, hn, hk, hcount, A, hA, hsum, hres, hcircle, hexception, hanchor, hmove⟩ :=
    hpartition E' g' (fun _ => c) q N hs hu
      (by simpa only [Fintype.card_unit, Nat.cast_one] using
        ((by linarith : 1 ≤ p).trans hpu))
      (fun _ b => (hE b).mono (E b) hru)
      (hq.trans (Real.exp_le_exp.mpr hpu)) hδ hδinverse
  refine ⟨δ, hδ, hδε, hδinv.trans (Real.exp_le_exp.mpr (hku.trans huC)),
    n, k, hn, hk, hcount.trans (Real.exp_le_exp.mpr hcost), A,
    fun j => (hA j).mono le_rfl hcost, hsum, hres, hcircle, hexception, ?_⟩
  let : ∀ b, MetricSpace (E b).Space := fun b => (E b).metricSpace
  let := Q.metricSpace
  intro h branch η γ rSq hγ hη hnorm i j x y hx hy hxy hyy
  have hpositive (z : ZMod N) (hz : 0 < A i z * A j (z + h)) : 0 < A i z := by
    rcases mul_pos_iff.mp hz with hz | hz
    · exact hz.1
    · linarith [((hA i).unit_interval z).1]
  have hfirst := hmove h branch i j x y hx hy hxy hyy ()
  change dist ((E true).integerOrbitPoint g ((x.val : ℤ) + h.val - (branch.val : ℤ) * N))
    ((E true).integerOrbitPoint g ((y.val : ℤ) + h.val - (branch.val : ℤ) * N)) ≤ δ at hfirst
  have hsecond := hanchor i x y (hpositive x hxy) (hpositive y hyy) ()
  change dist ((E false).integerOrbitPoint g ((x.val : ℤ) + c))
    ((E false).integerOrbitPoint g ((y.val : ℤ) + c)) ≤ δ at hsecond
  have hbound := hrecover η γ hγ hη
    (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      ((fun _ => (x.val : ℤ)) + fun _ => (h.val : ℤ) - (branch.val : ℤ) * N) g)
    (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      ((fun _ => (x.val : ℤ)) + fun _ => c) g)
    (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      ((fun _ => (y.val : ℤ)) + fun _ => (h.val : ℤ) - (branch.val : ℤ) * N) g)
    (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
      ((fun _ => (y.val : ℤ)) + fun _ => c) g)
    (D.filtration.squareFiltration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) rSq)
    (D.filtration.squareFiltration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => (y.val : ℤ)) rSq)
    (hnorm (fun _ => (x.val : ℤ))).1 (hnorm (fun _ => (x.val : ℤ))).2
    (hnorm (fun _ => (y.val : ℤ))).1 (hnorm (fun _ => (y.val : ℤ))).2 δ hδ.le hδsmall
    (by
      change dist ((E true).integerOrbitPoint g ((x.val : ℤ) + ((h.val : ℤ) - (branch.val : ℤ) * N)))
        ((E true).integerOrbitPoint g ((y.val : ℤ) + ((h.val : ℤ) - (branch.val : ℤ) * N))) ≤ δ
      simpa only [add_sub_assoc] using hfirst)
    hsecond
  exact hδerror ▸ hbound

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SquareImagePathRecovery
noncomputable section
namespace OAI

section

universe u v w

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

def SquareImagePathRecoverySpec (s t C : ℕ) : Prop :=
    ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d dV dQ : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      (V : RationalFilteredNilmanifold D.filtration.squareLieSubalgebra s dV)
      (Q : RationalFilteredNilmanifold M t dQ)
      (φ : D.filtration.squareLieSubalgebra →ₗ⁅ℚ⁆ M) {p : ℝ},
      2 ≤ p → D.GeometryComplexityLE p → V.GeometryComplexityLE p → Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight ((pi (fun _ : Bool => D)).basis.repr
        (D.filtration.squarePairMap (V.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr (φ (V.basis j)) i) ≤ p) →
      ∃ (Δ : Bool → Subgroup D.filtration.Group) (l : Bool → ℕ)
        (hl : ∀ i, 0 < l i)
        (hlin : ∀ i, scaledIntegerGrid (l i) ⊆ bchSubgroupCoordinates D.basis (Δ i))
        (hlout : ∀ i, bchSubgroupCoordinates D.basis (Δ i) ⊆ denominatorGrid (l i)),
        let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
        (∀ i, Δ i ≤ D.lattice ∧ ((Δ i).subgroupOf D.lattice).Characteristic ∧
          ((Δ i).subgroupOf D.lattice).Normal ∧ ((Δ i).subgroupOf D.lattice).FiniteIndex ∧
          ((Δ i).relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        (∀ i, (E i).GeometryComplexityLE ((p + C) ^ C)) ∧
        letI : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
        letI := Q.metricSpace
        let ψ := realificationMap (hnil := D.filtration.squareFiltration.lowerCentralSeries_eq_bot)
          (hM := Q.filtration.lowerCentralSeries_eq_bot) φ
        ∀ {σ : Type w} (ω : σ → ℕ), (∀ i, 0 < ω i) →
          ∀ (g : D.filtration.realification.PolynomialOrbit ω) (a b : σ → ℤ),
          ∃ (η γ : D.RealGroup) (rSq : D.filtration.squareFiltration.realification.PolynomialOrbit ω),
            γ ∈ D.realLattice ∧
            (∀ i, |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
            (∀ x : σ → ℤ,
              D.filtration.realSquareFstHom
                (D.filtration.squareFiltration.realification.polynomialOrbitEval ω x rSq) =
                  η⁻¹ * D.filtration.realification.polynomialOrbitEval ω (x + a) g * γ⁻¹ ∧
              D.filtration.realSquareSndHom
                (D.filtration.squareFiltration.realification.polynomialOrbitEval ω x rSq) =
                  D.filtration.realification.polynomialOrbitEval ω (x + b) g) ∧
            ∀ (x y : σ → ℤ) (ρ : ℝ), 0 ≤ ρ → ρ ≤ Real.exp (-((p + C) ^ C)) →
              dist (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval ω (x + a) g) :
                (E true).Space)
                (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval ω (y + a) g)) ≤ ρ →
              dist (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval ω (x + b) g) :
                (E false).Space)
                (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval ω (y + b) g)) ≤ ρ →
              dist (QuotientGroup.mk (ψ
                  (D.filtration.squareFiltration.realification.polynomialOrbitEval ω x rSq)) : Q.Space)
                (QuotientGroup.mk (ψ
                  (D.filtration.squareFiltration.realification.polynomialOrbitEval ω y rSq))) ≤
                    Real.exp ((p + C) ^ C) * ρ

theorem exists_square_image_path_recovery (s t : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ SquareImagePathRecoverySpec.{u, v, w} s t C := by
  obtain ⟨A, _, hnorm⟩ := exists_native_two_shift_normalization s
  obtain ⟨B, _, hrec⟩ := exists_square_image_recovery s t A
  let X : Polynomial ℕ := Polynomial.X
  let R := X + Polynomial.C A + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((R + Polynomial.C B) ^ B + (X + 1 + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  dsimp only [SquareImagePathRecoverySpec]
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d dV dQ D _ _ _ _ V Q φ p hp hD hV hQ hpair hφ
  have hp0 : 0 ≤ p := by linarith
  let r := p + A + 1
  have hpr : p ≤ r := by
    have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    dsimp [r]
    linarith
  obtain ⟨Δ, l, hl, hlin, hlout, hindex, hE, hrecover⟩ :=
    hrec D V Q φ (hp.trans hpr) (hD.mono D hpr) (hV.mono V hpr) (hQ.mono Q hpr)
      (fun i j => (hpair i j).trans hpr) (fun i j => (hφ i j).trans hpr)
  let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
  have hsum : (r + B) ^ B + (p + 1 + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, R, r, Polynomial.eval₂_pow] using hbudget p hp0
  have hBC : (r + B) ^ B ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans hsum
  have hAC : (p + 1 + A) ^ A ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (pow_nonneg (by dsimp [r]; positivity) _)).trans hsum
  refine ⟨Δ, l, hl, hlin, hlout, ?_, fun i => (hE i).mono (E i) hBC, ?_⟩
  · intro i
    obtain ⟨hle, hchar, hnormal, hfinite, hbound⟩ := hindex i
    exact ⟨hle, hchar, hnormal, hfinite, hbound.trans (Real.exp_le_exp.mpr hBC)⟩
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  let := Q.metricSpace
  intro σ ω hω g a b
  obtain ⟨η, γ, hγ, hη, rSq, hnorm⟩ := hnorm D hp0 hD ω hω a b g
  refine ⟨η, γ, rSq, hγ, fun i => (hη i).trans (Real.exp_le_exp.mpr hAC), hnorm, ?_⟩
  intro x y ρ hρ hsmall hfirst hsecond
  have hηr : ∀ i, |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp ((r + 2) ^ A) := by
    intro i
    apply (hη i).trans
    apply Real.exp_le_exp.mpr
    apply pow_le_pow_left₀ (by positivity) _ A
    dsimp [r]
    linarith
  have hd := hrecover η γ hγ hηr
    (D.filtration.realification.polynomialOrbitEval ω (x + a) g)
    (D.filtration.realification.polynomialOrbitEval ω (x + b) g)
    (D.filtration.realification.polynomialOrbitEval ω (y + a) g)
    (D.filtration.realification.polynomialOrbitEval ω (y + b) g)
    (D.filtration.squareFiltration.realification.polynomialOrbitEval ω x rSq)
    (D.filtration.squareFiltration.realification.polynomialOrbitEval ω y rSq)
    (hnorm x).1 (hnorm x).2 (hnorm y).1 (hnorm y).2 ρ hρ
    (hsmall.trans (Real.exp_le_exp.mpr (neg_le_neg hBC))) hfirst hsecond
  exact hd.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hBC) hρ)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AnchoredSquareImagePartition
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

def AnchoredSquareImagePartitionSpec (s t a C : ℕ) : Prop :=
    ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d dV dQ : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      (V : RationalFilteredNilmanifold D.filtration.squareLieSubalgebra s dV)
      (Q : RationalFilteredNilmanifold M t dQ)
      (φ : D.filtration.squareLieSubalgebra →ₗ⁅ℚ⁆ M)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
      (c : ℤ) (q N : ℕ) [NeZero q] [NeZero N] {p ε : ℝ},
      1 ≤ s → 2 ≤ p → D.GeometryComplexityLE p → V.GeometryComplexityLE p →
      Q.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight ((pi (fun _ : Bool => D)).basis.repr
        (D.filtration.squarePairMap (V.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (Q.basis.repr (φ (V.basis j)) i) ≤ p) →
      (q : ℝ) ≤ Real.exp p → 0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ 1 / δ ≤ Real.exp ((p + C) ^ C) ∧
        ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
          (Fintype.card ((Fin n × ZMod q) × Fin k) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ A : ((Fin n × ZMod q) × Fin k) → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} s N ((p + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            (∀ j x, 0 < A j x → (x.val : ZMod q) = j.1.2) ∧
            (∀ j x y, 0 < A j x → 0 < A j y →
              dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ δ) ∧
            (∀ h : ZMod N, ((cyclicWrapExceptional h δ).card : ℝ) / N ≤ 6 * δ + 3 / N) ∧
            letI := Q.metricSpace
            let ψ := realificationMap (hnil := D.filtration.squareFiltration.lowerCentralSeries_eq_bot)
              (hM := Q.filtration.lowerCentralSeries_eq_bot) φ
            ∀ (h : ZMod N) (branch : Fin 2),
              ∃ (η γ : D.RealGroup)
                (rSq : D.filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1)),
                γ ∈ D.realLattice ∧
                (∀ i, |(D.basis.baseChange ℝ).repr η.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
                (∀ z : Unit → ℤ,
                  D.filtration.realSquareFstHom
                    (D.filtration.squareFiltration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) z rSq) =
                      η⁻¹ * D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                        (z + fun _ => (h.val : ℤ) - (branch.val : ℤ) * N) g * γ⁻¹ ∧
                  D.filtration.realSquareSndHom
                    (D.filtration.squareFiltration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) z rSq) =
                      D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                        (z + fun _ => c) g) ∧
                ∀ i j x y,
                  x ∉ cyclicWrapExceptional h δ → y ∉ cyclicWrapExceptional h δ →
                  0 < A i x * A j (x + h) → 0 < A i y * A j (y + h) →
                  dist (QuotientGroup.mk (ψ
                      (D.filtration.squareFiltration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) rSq)) : Q.Space)
                    (QuotientGroup.mk (ψ
                      (D.filtration.squareFiltration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) (fun _ => (y.val : ℤ)) rSq))) ≤ ε

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_anchored_square_image_partition (s t a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ AnchoredSquareImagePartitionSpec s t a C := by
  obtain ⟨R, _, hrec⟩ := exists_square_image_path_recovery.{0, 0, 0} s t
  let B : ℕ := Classical.choose (exists_anchored_observation_partition s 1)
  have hpartition := @(Classical.choose_spec (exists_anchored_observation_partition s 1)).2
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C R) ^ R
  let T := X + U + (X + 2) ^ a + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  dsimp only [AnchoredSquareImagePartitionSpec]
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d dV dQ D _ _ _ _ V Q φ g c q N _ _ p ε
    hs hp hD hV hQ hpair hφ hq hε hε1 hεinv
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨Δ, l, hl, hlin, hlout, _, hE, hpaths⟩ := hrec D V Q φ hp hD hV hQ hpair hφ
  let E := fun i => D.withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i)
  let r := (p + R) ^ R
  let K := (p + 2) ^ a
  let u := p + r + K + 2
  let δ := ε * Real.exp (-r)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpu : p ≤ u := by dsimp [u]; linarith
  have hru : r ≤ u := by dsimp [u]; linarith
  have hku : K + r ≤ u := by dsimp [u]; linarith
  have hu : 0 ≤ u := hp0.trans hpu
  obtain ⟨hδ, hδε, hδsmall, hδerror, hδinv⟩ := recovery_precision_bounds hr hε hε1 hεinv
  have htotal : u + (u + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, U, T, r, K, u, Polynomial.eval₂_pow] using hbudget p hp0
  have hcost : (u + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left hu).trans htotal
  have huC : u ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans htotal
  have hrC : r ≤ (p + C) ^ C := hru.trans huC
  let E' : Unit → Bool → RationalFilteredNilmanifold L s d := fun _ => E
  let g' : ∀ i b, (E' i b).filtration.realification.PolynomialOrbit (fun _ : Unit => 1) :=
    fun _ _ => g
  have hδinverse : 1 / δ ≤ Real.exp ((u + 2) ^ 1) := by
    apply hδinv.trans (Real.exp_le_exp.mpr _)
    rw [pow_one]
    linarith
  obtain ⟨n, k, hn, hk, hcount, A, hA, hsum, hres, hcircle, hexception, hanchor, hmove⟩ :=
    hpartition E' g' (fun _ => c) q N hs hu
      (by simpa only [Fintype.card_unit, Nat.cast_one] using
        ((by linarith : 1 ≤ p).trans hpu))
      (fun _ b => (hE b).mono (E b) hru)
      (hq.trans (Real.exp_le_exp.mpr hpu)) hδ hδinverse
  refine ⟨δ, hδ, hδε, hδinv.trans (Real.exp_le_exp.mpr (hku.trans huC)),
    n, k, hn, hk, hcount.trans (Real.exp_le_exp.mpr hcost), A,
    fun j => (hA j).mono le_rfl hcost, hsum, hres, hcircle, hexception, ?_⟩
  let : ∀ b, MetricSpace (E b).Space := fun b => (E b).metricSpace
  let := Q.metricSpace
  intro h branch
  obtain ⟨η, γ, rSq, hγ, hη, hnorm, hrecover⟩ := hpaths (fun _ : Unit => 1)
    (fun _ => Nat.zero_lt_one) g (fun _ => (h.val : ℤ) - (branch.val : ℤ) * N) (fun _ => c)
  refine ⟨η, γ, rSq, hγ, fun i => (hη i).trans (Real.exp_le_exp.mpr hrC), hnorm, ?_⟩
  intro i j x y hx hy hxy hyy
  have hpositive (z : ZMod N) (hz : 0 < A i z * A j (z + h)) : 0 < A i z := by
    rcases mul_pos_iff.mp hz with hz | hz
    · exact hz.1
    · linarith [((hA i).unit_interval z).1]
  have hfirst := hmove h branch i j x y hx hy hxy hyy ()
  change dist ((E true).integerOrbitPoint g ((x.val : ℤ) + h.val - (branch.val : ℤ) * N))
    ((E true).integerOrbitPoint g ((y.val : ℤ) + h.val - (branch.val : ℤ) * N)) ≤ δ at hfirst
  have hsecond := hanchor i x y (hpositive x hxy) (hpositive y hyy) ()
  change dist ((E false).integerOrbitPoint g ((x.val : ℤ) + c))
    ((E false).integerOrbitPoint g ((y.val : ℤ) + c)) ≤ δ at hsecond
  have hbound := hrecover (fun _ => (x.val : ℤ)) (fun _ => (y.val : ℤ)) δ hδ.le hδsmall
    (by
      change dist ((E true).integerOrbitPoint g ((x.val : ℤ) + ((h.val : ℤ) - (branch.val : ℤ) * N)))
        ((E true).integerOrbitPoint g ((y.val : ℤ) + ((h.val : ℤ) - (branch.val : ℤ) * N))) ≤ δ
      simpa only [add_sub_assoc] using hfirst)
    hsecond
  exact hδerror ▸ hbound

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CoveredAnchoredSquareNiltests
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

def CoveredAnchoredSquareNiltestsSpec (s a C : ℕ) : Prop :=
    ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d)
      [TopologicalSpace (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)))]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)))]
      [T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
        D.filtration.squareFiltration.layerIdeal (s + 1)))]
      (b : Basis (Fin m) ℚ L) (v : Fin m → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ v i}))
      (M : ℕ) (hM : 0 < M)
      (hin : scaledIntegerGrid M ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis b v (hF 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b v (hF 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid M),
      let V := D.filtration.squareFiltration.ofAdaptedBasis
        (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
        (D.filtration.squareFinBasis_layers b v hF)
        (D.filtration.squareLattice D.lattice) M hM hin hout
      let Q := D.filtration.squareFiltration.topQuotientModel
        (D.filtration.squareFinBasis b v (hF 2)) (squareFinWeight v)
        (D.filtration.squareFinBasis_layers b v hF)
        (D.filtration.squareLattice D.lattice) M hM hin hout
      ∀ (Λ : Subgroup Q.filtration.Group) (hΛ : Λ ≤ Q.lattice) (l : ℕ) (hl : 0 < l)
        (hlin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates Q.basis Λ)
        (hlout : bchSubgroupCoordinates Q.basis Λ ⊆ denominatorGrid l),
      let Q' := Q.withLattice Λ l hl hlin hlout
      ∀ (T : D.Niltest (fun _ : Unit => 1)) (c : ℤ) (q N : ℕ) [NeZero q] [NeZero N] {p ε : ℝ},
      2 ≤ p → T.ComplexityLE p → V.GeometryComplexityLE p → Q'.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p) →
      (q : ℝ) ≤ Real.exp p → 0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ 1 / δ ≤ Real.exp ((p + C) ^ C) ∧
        ∃ n k : ℕ, 0 < n ∧ 0 < k ∧
          (Fintype.card ((Fin n × ZMod q) × Fin k) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ A : ((Fin n × ZMod q) × Fin k) → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} (s + 1) N ((p + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            (∀ j x, 0 < A j x → (x.val : ZMod q) = j.1.2) ∧
            (∀ j x y, 0 < A j x → 0 < A j y →
              dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ δ) ∧
            (∀ h : ZMod N, ((cyclicWrapExceptional h δ).card : ℝ) / N ≤ 6 * δ + 3 / N) ∧
            letI := Q'.metricSpace
            ∀ χ : D.RealGroup → CircleFourier.Circle,
              (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
                T.observable (z • x) = CircleFourier.character (χ z) * T.observable x) →
              ∀ (h : ZMod N) (branch : Fin 2), ∃ S : Q.Niltest (fun _ : Unit => 1),
                S.normBound = T.normBound ^ 2 ∧ S.ComplexityLE ((p + C) ^ C) ∧
                (∀ z : Unit → ℤ, S.eval z =
                  T.eval (z + fun _ => (h.val : ℤ) - (branch.val : ℤ) * N) *
                    star (T.eval (z + fun _ => c))) ∧
                let S' := S.onSublattice Λ l hl hlin hlout hΛ
                S'.ComplexityLE ((p + C) ^ C) ∧
                (∀ z : Unit → ℤ, S'.eval z = S.eval z) ∧
                ∀ i j x y,
                  x ∉ cyclicWrapExceptional h δ → y ∉ cyclicWrapExceptional h δ →
                  0 < A i x * A j (x + h) → 0 < A i y * A j (y + h) →
                  dist (Q'.cyclicOrbitPoint S'.orbit N (fun _ : Unit => x))
                    (Q'.cyclicOrbitPoint S'.orbit N (fun _ : Unit => y)) ≤ ε

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_covered_anchored_square_niltests (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CoveredAnchoredSquareNiltestsSpec s a C := by
  obtain ⟨B, _, hpartition⟩ := exists_anchored_square_image_partition (s + 1) s a
  let R : ℕ := Classical.choose (exists_specified_square_niltest.{0, 0} s)
  have hconstruct := @(Classical.choose_spec (exists_specified_square_niltest.{0, 0} s)).2
  let X : Polynomial ℕ := Polynomial.X
  let P := X + 2
  let U := P + (P + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C R) ^ R)
  refine ⟨C, hC, ?_⟩
  dsimp only [CoveredAnchoredSquareNiltestsSpec]
  intro L _ _ d m _ _ _ _ D _ _ _ _ _ _ _ _ b v hF M hM hin hout
    Λ hΛ l hl hlin hlout T c q N _ _ p ε hp hT hV hQ' hb hq hε hε1 hεinv
  let bs := D.filtration.squareFinBasis b v (hF 2)
  let vs := squareFinWeight v
  let hls := D.filtration.squareFinBasis_layers b v hF
  let V := D.filtration.squareFiltration.ofAdaptedBasis bs vs hls
    (D.filtration.squareLattice D.lattice) M hM hin hout
  let Q := D.filtration.squareFiltration.topQuotientModel bs vs hls
    (D.filtration.squareLattice D.lattice) M hM hin hout
  let Q' := Q.withLattice Λ l hl hlin hlout
  let φ := lieQuotientMap (D.filtration.squareFiltration.layerIdeal (s + 1))
  have hp0 : 0 ≤ p := by linarith
  let r := p + 2
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hp0.trans hpr
  have hpair : ∀ i j, rationalLogHeight ((pi (fun _ : Bool => D)).basis.repr
      (D.filtration.squarePairMap (V.basis j)) i) ≤ r := by
    intro i j
    exact (D.squarePairMap_matrix_logHeight b v (hF 2) hp0 (fun i j => hb j i) i j).trans
      (by dsimp [r]; linarith)
  have hφ : ∀ i j, rationalLogHeight (Q'.basis.repr (φ (V.basis j)) i) ≤ r := by
    intro i j
    apply rationalLogHeight_le_of_height
      (quotientFinBasis_projection_height bs (D.filtration.squareFiltration.layerIdeal (s + 1))
        {i | s + 1 ≤ vs i} (hls (s + 1)) j i)
    simpa only [Nat.cast_one] using Real.one_le_exp hr
  obtain ⟨δ, hδ, hδε, hδinv, n, k, hn, hk, hcount, A, hA, hsum, hres, hcircle,
      hexception, hblocks⟩ :=
    hpartition D V Q' φ T.orbit c q N (by omega) (hp.trans hpr)
      (hT.1.mono D hpr) (hV.mono V hpr) (hQ'.mono Q' hpr) hpair hφ
      (hq.trans (Real.exp_le_exp.mpr hpr)) hε hε1
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2)
          (by linarith : p + 2 ≤ r + 2) a)))
  let u := r + (r + B) ^ B
  have hru : r ≤ u := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hu : 0 ≤ u := hr.trans hru
  have hBu : (r + B) ^ B ≤ u := le_add_of_nonneg_left hr
  have htotal : u + (u + R) ^ R ≤ (p + C) ^ C := by
    simpa [X, P, U, r, u, Polynomial.eval₂_pow] using hbudget p hp0
  have huC : u ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans htotal
  have hBC : (r + B) ^ B ≤ (p + C) ^ C := hBu.trans huC
  have hRC : (u + R) ^ R ≤ (p + C) ^ C := (le_add_of_nonneg_left hu).trans htotal
  have hpu : p ≤ u := hpr.trans hru
  refine ⟨δ, hδ, hδε, hδinv.trans (Real.exp_le_exp.mpr hBC), n, k, hn, hk,
    hcount.trans (Real.exp_le_exp.mpr hBC), A, fun j => (hA j).mono le_rfl hBC,
    hsum, hres, hcircle, hexception, ?_⟩
  let := Q'.metricSpace
  intro χ hvert h branch
  obtain ⟨η, γ, rSq, hγ, hη, hnorm, hcell⟩ := hblocks h branch
  obtain ⟨S, horbit, _, hSNorm, hSComplexity, hSval⟩ :=
    hconstruct D b v hF M hM hin hout T hu (hT.mono hpu) (hV.mono V hpu)
      (fun i j => (hb i j).trans hpu) η
      (fun i => (hη i).trans (Real.exp_le_exp.mpr hBu)) rSq χ hvert
  have hSC : S.ComplexityLE ((p + C) ^ C) := hSComplexity.mono hRC
  refine ⟨S, hSNorm, hSC, ?_,
    S.onSublattice_complexity Λ l hl hlin hlout hΛ hSC (hQ'.mono Q' (hpu.trans huC)),
    S.onSublattice_eval Λ l hl hlin hlout hΛ, ?_⟩
  · intro z
    exact (hSval z).trans (D.filtration.realSquareObservable_recovers_product D.lattice η γ
      (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (z + fun _ => (h.val : ℤ) - (branch.val : ℤ) * N) T.orbit)
      (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
        (z + fun _ => c) T.orbit) hγ T.observable
      (D.filtration.squareFiltration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) z rSq) (hnorm z).1 (hnorm z).2)
  · intro i j x y hx hy hxy hyy
    have hpoint (z : ZMod N) :
        Q'.cyclicOrbitPoint (S.onSublattice Λ l hl hlin hlout hΛ).orbit N (fun _ : Unit => z) =
          QuotientGroup.mk (realificationMap
            (hnil := D.filtration.squareFiltration.lowerCentralSeries_eq_bot)
            (hM := Q'.filtration.lowerCentralSeries_eq_bot) φ
            (D.filtration.squareFiltration.realification.polynomialOrbitEval
              (fun _ : Unit => 1) (fun _ => (z.val : ℤ)) rSq)) := by
      apply (congrArg (fun g => Q'.cyclicOrbitPoint g N (fun _ : Unit => z)) horbit).trans
      exact congrArg (fun g : Q'.RealGroup => (QuotientGroup.mk g : Q'.Space))
        (D.filtration.squareFiltration.realQuotientPolynomialOrbit_eval
          (D.filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl rSq
          (fun _ : Unit => (z.val : ℤ)))
    exact (congrArg₂ (fun u v : Q'.Space => dist u v) (hpoint x) (hpoint y)).trans_le
      (hcell i j x y hx hy hxy hyy)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CoveredSamplerGlobalDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical Matrix

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (pivot : ∀ j, O j ↪ BoundedCoefficientExponent K (j.val + 1))
variable (hpivot : ∀ j, ((boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).submatrix
  id (pivot j)).det ≠ 0)
variable (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
variable (hΩo : ∀ j t, IsOpen (Ω j t))
variable (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))
variable (hw : ∀ j i e, 0 < w j i e)
variable (hs : ∀ j x, mixedArraySupported (c j) (w j) (p j) x → ∀ t,
  normalizedLatticePoint (euclideanSubspace (U j)) (b j)
    (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _
      (mixedArrayIntegerImage (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) x) t)) ∈ Ω j t)

include hΩo hΩ hw hs in
theorem canonicalCoefficientDeckSample_density_pointwise
    (g : EuclideanJetLayers U O → ℝ) (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    (hlaw : ((Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).prod
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
      (fun x => euclideanCoefficientJetMap U root A rows
        (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2)) =
      realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) g)
    (x : ((∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)))
    (hx : mixedCoveredJetCoordinates U o d x ∈ coveredJetSourceRegion U b d Ω) :
    g (coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d x)) =
      canonicalCoveredArrayDensity U root A rows pivot hpivot c w p d x := by
  let e := mixedCoveredJetEquiv (O := O) (B := B) (n := n) U o d
  let density := canonicalCoveredArrayDensity (B := B) U root A rows pivot hpivot c w p d
  let S := coveredJetSourceRegion (B := B) U b d Ω
  have hS : IsOpen S := coveredJetSourceRegion_isOpen U b d Ω hΩo
  have hmeas (j) (t) := (hΩo j t).measurableSet
  have hlaw' := canonicalCoefficientDeckSample_haar_density U root A rows pivot hpivot c w p
    o b d Ω hb bW ν hw hmeas hΩ hs
  have hrestriction :
      restrictedChartDensity (coveredJetChart U b hb bW d) S 1
        (fun y => canonicalSupportedArrayDensity U root A rows pivot hpivot c w p o b d Ω (e.symm y)) =
      restrictedChartDensity (coveredJetChart U b hb bW d) S 1 (density ∘ e.symm) := by
    unfold restrictedChartDensity
    congr 1
    funext y
    apply Set.indicator_of_mem
    change e (e.symm y.val) ∈ S
    simpa only [MeasurableEquiv.apply_symm_apply] using y.property
  have hmeasure : realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) g =
      realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))
        (restrictedChartDensity (coveredJetChart U b hb bW d) S 1 (density ∘ e.symm)) := by
    rw [← hrestriction]
    exact hlaw.symm.trans hlaw'
  have hd : Continuous density := canonicalCoveredArrayDensity_continuous root A rows pivot hpivot c w hw p U d
  have hd0 (z) : 0 ≤ density z :=
    div_nonneg (mul_nonneg (canonicalCoefficientJetImageDensity_nonneg root A rows pivot hpivot c w hw p z.1)
      (coefficientDeckJetDensity_nonneg root A rows d z.2)) (coveredJetArrayScale_pos U).le
  let : (coveredJetReference (O := O) (B := B) (n := n) U d).IsOpenPosMeasure :=
    coveredJetReference_isOpenPosMeasure U d
  have he := continuousDensity_open_chart (coveredJetReference U d)
    (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j)))
    (coveredJetChart U b hb bW d) (coveredJetChart_continuous U b hb bW d) hS
    (coveredJetChart_embedding U b hb bW d Ω hmeas hΩ)
    (coveredJetChart_reference_map U b hb bW d ν Ω hmeas hΩ)
    (density ∘ e.symm) (hd.comp (mixedCoveredJetEquiv_symm_continuous U o d))
    (fun z => hd0 _) g hg hg0 hmeasure (show e x ∈ S from hx)
  simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at he
  simpa only [e, mixedCoveredJetEquiv_apply, density] using he

variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]

include hΩo hΩ hw hs in
theorem coefficientCoveredDensity_pointwise
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (hinput : ∀ j e x, mixedCoefficientDensity (fun i => c j i e) (fun i => w j i e)
      (fun i => p j i e) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j))
    (g : EuclideanJetLayers U O → ℝ) (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    (hlaw : (realDensityMeasure μ (fun y => canonicalCoefficientDensity U b hb o c w p
      (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d y))).map
      (euclideanCoefficientJetMap U root A rows) =
      realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) g)
    (x : ((∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ)) ×
      (∀ j, O j → B j → ZMod d)))
    (hx : mixedCoveredJetCoordinates U o d x ∈ coveredJetSourceRegion U b d Ω) :
    g (coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d x)) =
      canonicalCoveredArrayDensity U root A rows pivot hpivot c w p d x := by
  apply canonicalCoefficientDeckSample_density_pointwise U root A rows pivot hpivot c w p o b hb bW d ν
    Ω hΩo hΩ hw hs g hg hg0 _ x hx
  change ((Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).prod
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
    (euclideanCoefficientJetMap U root A rows ∘
      fun x : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d =>
        canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2) = _
  rw [← Measure.map_map (euclideanCoefficientJetMap_continuous U root A rows).measurable
    (canonicalCoefficientDeckSample_measurable U bW b hb o d),
    canonicalCoefficientDeckSample_law U bW b hb o μ ν c w p hw hinput d]
  exact hlaw

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical

theorem euclideanJetHaar_isOpenPosMeasure {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)] :
    (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))).IsOpenPosMeasure := by
  let : ∀ j, CompactSpace (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) :=
    fun j => latticeQuotient_compact _
  let : ∀ j, (ν j).IsOpenPosMeasure := fun j =>
    isOpenPosMeasure_of_addLeftInvariant_of_compact (μ := ν j) Set.univ isCompact_univ (by simp)
  let : ∀ j, SigmaFinite (ν j) := fun j => inferInstance
  let : ∀ j, (Measure.pi (fun _ : O j => ν j)).IsOpenPosMeasure := fun j => inferInstance
  let : ∀ j, SigmaFinite (Measure.pi (fun _ : O j => ν j)) := fun j => inferInstance
  infer_instance

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {O J I B : Fin m → Type*}
variable [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
variable (root : K → ℤ) (A : Matrix α K ℤ) (rows : ∀ j, O j → Finset α)
variable (pivot : ∀ j, O j ↪ BoundedCoefficientExponent K (j.val + 1))
variable (hpivot : ∀ j, ((boundedCoefficientJetMatrix root A (j.val + 1) (rows j)).submatrix
  id (pivot j)).det ≠ 0)
variable (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

theorem coefficientCoveredDensity_global
    (Ψ Ω : ∀ j, O j → Set (EuclideanSpace ℝ (J j)))
    (hΨ : ∀ j t, IsCompact (Ψ j t)) (hΩo : ∀ j t, IsOpen (Ω j t))
    (hΨΩ : ∀ j t, Ψ j t ⊆ Ω j t) (hΩ : ∀ j t, Ω j t ⊆ standardLatticeSmallBox (J j))
    (hw : ∀ j i e, 0 < w j i e)
    (hinput : ∀ j e x, mixedCoefficientDensity (fun i => c j i e) (fun i => w j i e)
      (fun i => p j i e) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j))
    (hs : ∀ j x, mixedArraySupported (c j) (w j) (p j) x → ∀ t,
      normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) (mixedArrayRegroup _ _ _
          (mixedArrayIntegerImage (boundedCoefficientJetMatrix root A (j.val + 1) (rows j)) x) t)) ∈ Ψ j t)
    (g : EuclideanJetLayers U O → ℝ) (hg : Continuous g) (hg0 : ∀ z, 0 ≤ g z)
    (hlaw : (realDensityMeasure μ (fun y => canonicalCoefficientDensity U b hb o c w p
      (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d y))).map
      (euclideanCoefficientJetMap U root A rows) =
      realDensityMeasure (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) g) :
    (∀ x, mixedCoveredJetCoordinates U o d x ∈ coveredJetSourceRegion U b d Ω →
      g (coveredJetChart U b hb bW d (mixedCoveredJetCoordinates U o d x)) =
        canonicalCoveredArrayDensity U root A rows pivot hpivot c w p d x) ∧
    (∀ z ∉ coveredJetChart U b hb bW d '' coveredJetSourceRegion U b d Ψ, g z = 0) := by
  constructor
  · exact fun x hx => coefficientCoveredDensity_pointwise U root A rows pivot hpivot c w p o b hb bW d ν
      Ω hΩo hΩ hw (fun j a ha t => hΨΩ j t (hs j a ha t)) μ hinput g hg hg0 hlaw x hx
  · let ξ := Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
    let S := coveredJetSourceRegion (B := B) U b d Ψ
    let q := coveredJetChart (O := O) U b hb bW d
    let density := canonicalCoveredArrayDensity (B := B) U root A rows pivot hpivot c w p d
    let : ξ.IsOpenPosMeasure := euclideanJetHaar_isOpenPosMeasure U ν
    have hcompact : IsCompact (q '' S) :=
      (coveredJetSourceRegion_isCompact U b d Ψ hΨ).image (coveredJetChart_continuous U b hb bW d)
    have hdeck : ((Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).prod
        (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
        (fun x => euclideanCoefficientJetMap U root A rows
          (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2)) =
        realDensityMeasure ξ g := by
      change ((Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))).prod
        (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
        (euclideanCoefficientJetMap U root A rows ∘
          fun x : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d =>
            canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2) = _
      rw [← Measure.map_map (euclideanCoefficientJetMap_continuous U root A rows).measurable
        (canonicalCoefficientDeckSample_measurable U bW b hb o d),
        canonicalCoefficientDeckSample_law U bW b hb o μ ν c w p hw hinput d]
      exact hlaw
    have harray : realDensityMeasure ξ g =
        (realDensityMeasure (coveredJetArrayReference U d) density).map
          (fun x => q (mixedCoveredJetCoordinates U o d x)) :=
      hdeck.symm.trans (canonicalCoefficientDeckSample_array_density U root A rows pivot hpivot c w p o b hb bW hw d)
    apply continuousDensity_zero_off_closed ξ g hg hg0 hcompact.isClosed
    rw [harray]
    apply (ae_map_iff ((coveredJetChart_continuous U b hb bW d).measurable.comp
      (mixedCoveredJetCoordinates_measurable U o d)).aemeasurable hcompact.isClosed.measurableSet).mpr
    filter_upwards [canonicalCoveredArrayDensity_support U root A rows pivot hpivot c w p o b d Ψ
      hw (fun j t => (hΨ j t).isClosed.measurableSet) hs] with x hx
    exact ⟨mixedCoveredJetCoordinates U o d x, hx, rfl⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SlowResidueRecovery
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_residue_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L M : Type*} [Fintype σ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) (w : σ → ℕ), (∀ i, 0 < w i) → ∀ {p : ℝ},
      0 ≤ p → (Fintype.card σ : ℝ) ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ P m : ℕ, 0 < P ∧ 0 < m ∧
        (P : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
          (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
          (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ (N : ℕ) (hN : 0 < N)
            (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
            (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
            let Q := D.withLattice Λ N hN hin hout
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            letI := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot)
              (E.basis.baseChange ℝ)
            letI := Q.metricSpace
            letI := E.metricSpace
            let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
              (hM := E.filtration.lowerCentralSeries_eq_bot) φ
            ∀ R : (E.filtration.realification.adaptedPolynomialFiltration w).Group,
              E.filtration.PolynomialRationalGrid E.basis w q R →
              ∃ z : (σ → ZMod P) → E.RealGroup,
                (∀ c, (∀ i, |(E.basis.baseChange ℝ).repr (z c).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
                  (E.basis.baseChange ℝ).equivFun (z c).coord ∈ realDenominatorGrid m) ∧
                ∀ κ : D.RealGroup, κ ∈ D.realLattice →
                  ∀ a b r f : (σ → ℤ) → D.RealGroup,
                    (∀ x, a x * b x * r x * κ = f x) →
                    (∀ x, ψ (r x) = E.filtration.adaptedPolynomialRealValueHom w
                      (fun i => (x i : ℝ)) R) →
                    (∀ x, (QuotientGroup.mk (ψ (b x)) : E.Space) =
                      QuotientGroup.mk ((ψ (a x))⁻¹ * ψ (f x) * (ψ κ)⁻¹ *
                        (z (fun i => (x i : ZMod P)))⁻¹)) ∧
                    ∀ x y, (fun i => (x i : ZMod P)) = (fun i => (y i : ZMod P)) →
                      (∀ i, |(E.basis.baseChange ℝ).repr ((ψ (a x))⁻¹).coord i| ≤
                        Real.exp ((p + 2) ^ k)) →
                      dist (QuotientGroup.mk (ψ (b x)) : E.Space) (QuotientGroup.mk (ψ (b y))) ≤
                        Real.exp ((p + C) ^ C) * dist (QuotientGroup.mk (f x) : Q.Space)
                          (QuotientGroup.mk (f y)) + dist (ψ (a x))⁻¹ (ψ (a y))⁻¹ := by
  obtain ⟨A, _, hresidue⟩ := exists_native_residue_representatives s
  obtain ⟨B, _, hrecovery⟩ := exists_uniform_left_class_recovery s k
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + Polynomial.C A) ^ A
  let U := T + (T + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget U
  refine ⟨C, hC, ?_⟩
  intro σ L M _ _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ w hw p hp hσ hD hE hφ q hq hqp
  obtain ⟨P, m, hP, hm, hPb, hmb, hrepresentatives⟩ := hresidue E w hw p hp hE hσ q hq hqp
  let t := p + (p + A) ^ A
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hAt : (p + A) ^ A ≤ t := le_add_of_nonneg_left hp
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ, hmetric⟩ :=
    hrecovery D E φ ht (hD.mono D hpt) (hE.mono E hpt) (fun i j => (hφ i j).trans hpt)
      m hm (hmb.trans (Real.exp_le_exp.mpr hAt))
  let Q := D.withLattice Λ N hN hin hout
  let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ
  have hsum : t + (t + B) ^ B ≤ (p + C) ^ C := by
    simpa [U, T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have htC : t ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans hsum
  have hcost : (t + B) ^ B ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  refine ⟨P, m, hP, hm, hPb.trans (Real.exp_le_exp.mpr (hAt.trans htC)),
    hmb.trans (Real.exp_le_exp.mpr (hAt.trans htC)), Λ, hΛ, hchar, hnormal, hfinite,
    hindex.trans (Real.exp_le_exp.mpr hcost), N, hN, hin, hout, hQ.mono Q hcost, ?_⟩
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := Q.metricSpace
  let := E.metricSpace
  dsimp only
  intro R hR
  obtain ⟨_, z, hz, hclasses⟩ := hrepresentatives R hR
  refine ⟨z, fun c => ⟨fun i => ((hz c).2.2.1 i).trans
    (Real.exp_le_exp.mpr (hAt.trans htC)), (hz c).2.2.2⟩, ?_⟩
  intro κ hκ a b r f hfactor hvalue
  have hleft (x : σ → ℤ) : ∃ γ ∈ E.realLattice, ψ (r x) = γ * z (fun i => (x i : ZMod P)) := by
    obtain ⟨γ, hγ, heq⟩ := (hclasses x).2
    exact ⟨γ, hγ, (hvalue x).trans heq⟩
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨γ, hγ, heq⟩ := hleft x
    exact recover_mapped_middle_coset_of_left_class ψ E.realLattice
      (a x) (b x) (r x) κ (f x) _ γ (hfactor x) hγ heq
  · intro x y hxy ha
    have hy : ∃ γ ∈ E.realLattice, ψ (r y) = γ * z (fun i => (x i : ZMod P)) := by
      rw [hxy]
      exact hleft y
    have ha' : ∀ i, |(E.basis.baseChange ℝ).repr ((ψ (a x))⁻¹).coord i| ≤ Real.exp ((t + 2) ^ k) :=
      fun i => (ha i).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k))
    have hdist := hmetric κ hκ (z (fun i => (x i : ZMod P))) ((hz _).2.2.2)
      (a x) (a y) (b x) (b y) (r x) (r y) (f x) (f y) (hfactor x) (hfactor y) (hleft x) hy ha'
    exact hdist.trans (add_le_add
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hcost) dist_nonneg) le_rfl)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_slow_residue_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L M : Type*} [Fintype σ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) (w : σ → ℕ), (∀ i, 0 < w i) → ∀ {p : ℝ},
      0 ≤ p → (Fintype.card σ : ℝ) ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ P m : ℕ, 0 < P ∧ 0 < m ∧
        (P : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
          (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
          (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ (N : ℕ) (hN : 0 < N)
            (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
            (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
            let Q := D.withLattice Λ N hN hin hout
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            letI := Q.metricSpace
            letI := E.metricSpace
            let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
              (hM := E.filtration.lowerCentralSeries_eq_bot) φ
            ∀ R : (E.filtration.realification.adaptedPolynomialFiltration w).Group,
              E.filtration.PolynomialRationalGrid E.basis w q R →
              ∃ z : (σ → ZMod P) → E.RealGroup,
                (∀ c, (∀ i, |(E.basis.baseChange ℝ).repr (z c).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
                  (E.basis.baseChange ℝ).equivFun (z c).coord ∈ realDenominatorGrid m) ∧
                ∀ κ : D.RealGroup, κ ∈ D.realLattice →
                  ∀ a b r f : (σ → ℤ) → D.RealGroup,
                    (∀ x, a x * b x * r x * κ = f x) →
                    (∀ x, ψ (r x) = E.filtration.adaptedPolynomialRealValueHom w
                      (fun i => (x i : ℝ)) R) →
                    (∀ x, (QuotientGroup.mk (ψ (b x)) : E.Space) =
                      QuotientGroup.mk ((ψ (a x))⁻¹ * ψ (f x) * (ψ κ)⁻¹ *
                        (z (fun i => (x i : ZMod P)))⁻¹)) ∧
                    ∀ (T : σ → ℝ), (∀ i, 0 < T i) →
                      ∀ S : (E.filtration.realification.adaptedPolynomialFiltration w).Group,
                        E.filtration.PolynomialSlowBound E.basis w T (Real.exp ((p + 2) ^ k)) S →
                        (∀ x, ψ (a x) = E.filtration.adaptedPolynomialRealValueHom w
                          (fun i => (x i : ℝ)) S) →
                        ∀ x y, (fun i => (x i : ZMod P)) = (fun i => (y i : ZMod P)) →
                          ∀ δ : ℝ, 0 ≤ δ →
                            (∀ i, |(x i : ℝ)| ≤ T i) → (∀ i, |(y i : ℝ)| ≤ T i) →
                            (∀ i, |(x i : ℝ) - (y i : ℝ)| ≤ T i * δ) →
                            dist (QuotientGroup.mk (ψ (b x)) : E.Space) (QuotientGroup.mk (ψ (b y))) ≤
                              Real.exp ((p + C) ^ C) *
                                (dist (QuotientGroup.mk (f x) : Q.Space) (QuotientGroup.mk (f y)) + δ) := by
  obtain ⟨A, _, hslow⟩ := exists_slow_inverse_control s k
  obtain ⟨B, _, hresidue⟩ := exists_uniform_residue_recovery s A
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C B) ^ B + (X + 2) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget U
  refine ⟨C, hC, ?_⟩
  intro σ L M _ _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ w hw p hp hσ hD hE hφ q hq hqp
  obtain ⟨P, m, hP, hm, hPb, hmb, Λ, hΛ, hchar, hnormal, hfinite, hindex,
    N, hN, hin, hout, hQ, hrecover⟩ := hresidue D E φ w hw hp hσ hD hE hφ q hq hqp
  let Q := D.withLattice Λ N hN hin hout
  let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ
  have hsum : (p + B) ^ B + (p + 2) ^ A ≤ (p + C) ^ C := by
    simpa [U, X, Polynomial.eval₂_pow] using hbudget p hp
  have hBC : (p + B) ^ B ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans hsum
  have hAC : (p + 2) ^ A ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (pow_nonneg (by positivity) _)).trans hsum
  refine ⟨P, m, hP, hm, hPb.trans (Real.exp_le_exp.mpr hBC), hmb.trans (Real.exp_le_exp.mpr hBC),
    Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hBC),
    N, hN, hin, hout, hQ.mono Q hBC, ?_⟩
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := Q.metricSpace
  let := E.metricSpace
  dsimp only
  intro R hR
  obtain ⟨z, hz, heval⟩ := hrecover R hR
  refine ⟨z, fun c => ⟨fun i => ((hz c).1 i).trans (Real.exp_le_exp.mpr hBC), (hz c).2⟩, ?_⟩
  intro κ hκ a b r f hfactor hvalue
  obtain ⟨hexact, hmove⟩ := heval κ hκ a b r f hfactor hvalue
  refine ⟨hexact, ?_⟩
  intro T hT S hS hslowvalue x y hxy δ hδ hx hy hdelta
  obtain ⟨hcoords, hdist⟩ := hslow E w hw p hp hE hσ T hT S hS
  have hleft : ∀ i, |(E.basis.baseChange ℝ).repr ((ψ (a x))⁻¹).coord i| ≤ Real.exp ((p + 2) ^ A) := by
    rw [hslowvalue x]
    exact hcoords (fun i => (x i : ℝ)) hx
  have hinverse : dist (ψ (a x))⁻¹ (ψ (a y))⁻¹ ≤ Real.exp ((p + 2) ^ A) * δ := by
    rw [hslowvalue x, hslowvalue y]
    exact hdist _ _ δ hδ hx hy hdelta
  apply (hmove x y hxy hleft).trans
  calc
    _ ≤ Real.exp ((p + B) ^ B) *
        dist (QuotientGroup.mk (f x) : Q.Space) (QuotientGroup.mk (f y)) +
          Real.exp ((p + 2) ^ A) * δ := add_le_add le_rfl hinverse
    _ ≤ Real.exp ((p + C) ^ C) *
        dist (QuotientGroup.mk (f x) : Q.Space) (QuotientGroup.mk (f y)) +
          Real.exp ((p + C) ^ C) * δ :=
      add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hBC) dist_nonneg)
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hAC) hδ)
    _ = _ := (mul_add _ _ _).symm

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrescribedCoveredInputPartition
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

def PrescribedCoveredInputPartitionSpec (s k₀ a C : ℕ) : Prop :=
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d m : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {K : κ → Type} [∀ j, LieRing (K j)] [∀ j, LieAlgebra ℚ (K j)] {e : κ → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] K j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] K j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] K j)] [∀ j, T2Space (ℝ ⊗[ℚ] K j)]
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i))
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      (b : ∀ i, Basis (Fin (m i)) ℚ (L i)) (v : ∀ i, Fin (m i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ (b i '' {k | j ≤ v i k}))
      (M : ι → ℕ) (hM : ∀ i, 0 < M i)
      (hin : ∀ i, scaledIntegerGrid (M i) ⊆ bchSubgroupCoordinates
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) ((D i).filtration.squareLattice (D i).lattice))
      (hout : ∀ i, bchSubgroupCoordinates ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2))
        ((D i).filtration.squareLattice (D i).lattice) ⊆ denominatorGrid (M i)),
      let V := fun i => (D i).filtration.squareFiltration.ofAdaptedBasis
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      ∀ (Λ : ∀ i, Subgroup (Q i).filtration.Group) (_hΛ : ∀ i, Λ i ≤ (Q i).lattice)
        (l : ι → ℕ) (hl : ∀ i, 0 < l i)
        (hlin : ∀ i, scaledIntegerGrid (l i) ⊆ bchSubgroupCoordinates (Q i).basis (Λ i))
        (hlout : ∀ i, bchSubgroupCoordinates (Q i).basis (Λ i) ⊆ denominatorGrid (l i)),
      let Q' := fun i => (Q i).withLattice (Λ i) (l i) (hl i) (hlin i) (hlout i)
      ∀ (E : ∀ j, RationalFilteredNilmanifold (K j) s (e j))
        (g : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (g₀ : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)) (c : ι → ℤ)
        (q N : ℕ) [NeZero q] [NeZero N] {p ε : ℝ},
      2 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (∀ i, (V i).GeometryComplexityLE p) →
      (∀ i, (Q' i).GeometryComplexityLE p) →
      (∀ i j k, rationalLogHeight ((D i).basis.repr (b i j) k) ≤ p) →
      (∀ j, (E j).GeometryComplexityLE p) → (q : ℝ) ≤ Real.exp p →
      0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
      let Z := sumFactors E Q'
      let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1))
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
      letI := realification_moduleTopology_t2 (pi Z).basis
      letI := (pi Z).metricSpace
      ∃ (I : Type) (inst : Fintype I), letI := inst;
        (Fintype.card I : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (A : I → ZMod N → ℝ) (label : I → ZMod q),
          (∀ j, PositiveCyclicNiltest.{0} (s + 1) N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (∀ j x, 0 < A j x → (x.val : ZMod q) = label j) ∧
          (∀ j x y, 0 < A j x → 0 < A j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ε) ∧
          ∀ (h : ZMod N) (branch : ι → Fin 2) (η γ : ∀ i, (D i).RealGroup)
            (rSq : ∀ i, (D i).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1))
            (qSq : ∀ i, (Q i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
            (∀ i, γ i ∈ (D i).realLattice) →
            (∀ i b, |((D i).basis.baseChange ℝ).repr (η i).coord b| ≤ Real.exp ((p + 2) ^ k₀)) →
            (∀ i (z : Unit → ℤ),
              (D i).filtration.realSquareFstHom
                ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) z (rSq i)) =
                  (η i)⁻¹ * (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                    (z + fun _ => (h.val : ℤ) - ((branch i).val : ℤ) * N) (g₀ i) * (γ i)⁻¹ ∧
              (D i).filtration.realSquareSndHom
                ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) z (rSq i)) =
                  (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                    (z + fun _ => c i) (g₀ i)) →
            (∀ i, qSq i = (D i).filtration.squareFiltration.realQuotientPolynomialOrbit
              ((D i).filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl (rSq i)) →
            let G := piRealOrbit (fun i => (Z i).filtration) (sumOrbits E Q' g qSq)
            ∀ j b x y,
              x ∉ cyclicWrapExceptional h ε → y ∉ cyclicWrapExceptional h ε →
              0 < A j x * A b (x + h) → 0 < A j y * A b (y + h) →
              dist ((pi Z).cyclicOrbitPoint G N (fun _ : Unit => x))
                ((pi Z).cyclicOrbitPoint G N (fun _ : Unit => y)) ≤
                  Real.exp ((2 * p + 4) ^ 4) * ε

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_prescribed_covered_input_partition (s k₀ a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ PrescribedCoveredInputPartitionSpec s k₀ a C := by
  obtain ⟨J, _, hsingle⟩ := exists_prescribed_square_image_partition (s + 1) s k₀ a
  obtain ⟨R, _, hcommon⟩ := exists_common_positive_partition_refinement a
  obtain ⟨H, _, hrefine⟩ := exists_fixed_observation_refinement s a
  let X : Polynomial ℕ := Polynomial.X
  let R₀ := X + 2
  let U₀ := R₀ + (R₀ + Polynomial.C J) ^ J + 2
  let V₀ := U₀ + (U₀ + Polynomial.C R) ^ R
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (V₀ + (V₀ + Polynomial.C H) ^ H)
  refine ⟨C, hC, ?_⟩
  dsimp only [PrescribedCoveredInputPartitionSpec]
  intro ι κ _ _ _ _ L _ _ d m _ _ _ _ K _ _ e _ _ _ _ D _ _ _ _ _ _ _ _
    b v hF M hM hin hout Λ hΛ l hl hlin hlout E g g₀ c q N _ _ p ε
    hp hι hκ hD hV hQ' hb hE hq hε hε1 hεinv
  classical
  let V := fun i => (D i).filtration.squareFiltration.ofAdaptedBasis
    ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
    ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
    ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
  let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
    ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
    ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
    ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
  let Q' := fun i => (Q i).withLattice (Λ i) (l i) (hl i) (hlin i) (hlout i)
  let Z := sumFactors E Q'
  let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
    (D i).filtration.squareFiltration.layerIdeal (s + 1))
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let := realification_moduleTopology_t2 (pi Z).basis
  let := (pi Z).metricSpace
  have hp0 : 0 ≤ p := by linarith
  let r := p + 2
  let u := r + (r + J) ^ J + 2
  let w := u + (u + R) ^ R
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hp0.trans hpr
  have hru : r ≤ u := by
    have hn : 0 ≤ (r + J) ^ J := by positivity
    dsimp [u]
    linarith
  have hJu : (r + J) ^ J ≤ u := by dsimp [u]; linarith
  have hu : 0 ≤ u := hr.trans hru
  have huw : u ≤ w := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hRw : (u + R) ^ R ≤ w := le_add_of_nonneg_left hu
  have hw : 0 ≤ w := hu.trans huw
  have hpu : p ≤ u := hpr.trans hru
  have hpw : p ≤ w := hpu.trans huw
  have hcomplex : (w + H) ^ H ≤ (p + C) ^ C := by
    have hh : w + (w + H) ^ H ≤ (p + C) ^ C := by
      simpa [V₀, U₀, R₀, X, r, u, w, Polynomial.eval₂_pow] using hbudget p hp0
    linarith
  let φ := fun i => lieQuotientMap ((D i).filtration.squareFiltration.layerIdeal (s + 1))
  have hpair (i : ι) : ∀ j k, rationalLogHeight ((pi (fun _ : Bool => D i)).basis.repr
      ((D i).filtration.squarePairMap ((V i).basis k)) j) ≤ r := by
    intro j k
    exact ((D i).squarePairMap_matrix_logHeight (b i) (v i) (hF i 2) hp0
      (fun j k => hb i k j) j k).trans (by dsimp [r]; linarith)
  have hφ (i : ι) : ∀ j k, rationalLogHeight ((Q' i).basis.repr (φ i ((V i).basis k)) j) ≤ r := by
    intro j k
    apply rationalLogHeight_le_of_height
      (quotientFinBasis_projection_height ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2))
        ((D i).filtration.squareFiltration.layerIdeal (s + 1))
        {j | s + 1 ≤ squareFinWeight (v i) j}
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i) (s + 1)) k j)
    simpa only [Nat.cast_one] using Real.one_le_exp hr
  choose δ _ hδε _ n k _ _ hcount A₀ hA₀ hsum₀ _ _ _ hblocks using fun i =>
    hsingle (D i) (V i) (Q' i) (φ i) (g₀ i) (c i) q N (by omega) (hp.trans hpr)
      ((hD i).mono _ hpr) ((hV i).mono _ hpr) ((hQ' i).mono _ hpr) (hpair i) (hφ i)
      (hq.trans (Real.exp_le_exp.mpr hpr)) hε hε1
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) a)))
  obtain ⟨r₀, _, hWcount, A₁, hA₁, hA₁sum, hA₁res, hA₁circle, _, _, hA₁support⟩ :=
    hcommon (q := q) A₀ (by omega) hu (hι.trans hpu)
      (fun i => (hcount i).trans (Real.exp_le_exp.mpr hJu))
      (fun i j => (hA₀ i j).mono le_rfl hJu) hsum₀
      (hq.trans (Real.exp_le_exp.mpr hpu)) hε
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) a)))
  obtain ⟨t₁, _, hUcount, A, hA, hAsum, hAsupport, hApairs, hobs⟩ :=
    hrefine E g A₁ (by omega) hw (hκ.trans hpw)
      (fun i => (hE i).mono _ hpw) (hWcount.trans (Real.exp_le_exp.mpr hRw))
      (fun j => (hA₁ j).mono le_rfl hRw) hA₁sum hε
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) a)))
  let I := ((((∀ i, (Fin (n i) × ZMod q) × Fin (k i)) × ZMod q) × Fin r₀) × Fin t₁)
  refine ⟨I, inferInstance, hUcount.trans (Real.exp_le_exp.mpr hcomplex), A,
    (fun j => j.1.1.2), fun j => (hA j).mono le_rfl hcomplex, hAsum,
    fun j x hx => hA₁res j.1 x (hAsupport j x hx),
    fun j x y hx hy => hA₁circle j.1 x y (hAsupport j x hx) (hAsupport j y hy), ?_⟩
  let : ∀ i, MetricSpace (Q' i).Space := fun i => (Q' i).metricSpace
  let : ∀ i, MetricSpace (E i).Space := fun i => (E i).metricSpace
  intro h branch η γ rSq qSq hγ hη hnorm hqSq
  have hcell (i : ι) (j b : I) (x y : ZMod N)
      (hx : x ∉ cyclicWrapExceptional h ε) (hy : y ∉ cyclicWrapExceptional h ε)
      (hAx : 0 < A j x * A b (x + h)) (hAy : 0 < A j y * A b (y + h)) :
      dist ((Q' i).cyclicOrbitPoint (qSq i) N (fun _ : Unit => x))
        ((Q' i).cyclicOrbitPoint (qSq i) N (fun _ : Unit => y)) ≤ ε := by
    have hηr (b) : |((D i).basis.baseChange ℝ).repr (η i).coord b| ≤ Real.exp ((r + 2) ^ k₀) :=
      (hη i b).trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) k₀))
    have hbound := hblocks i h (branch i) (η i) (γ i) (rSq i) (hγ i) hηr (hnorm i)
      (j.1.1.1 i) (b.1.1.1 i) x y
      (fun hbad => hx (cyclicWrapExceptional_mono h (hδε i) hbad))
      (fun hbad => hy (cyclicWrapExceptional_mono h (hδε i) hbad))
      (hA₁support h j.1 b.1 x (hApairs h j b x hAx) i)
      (hA₁support h j.1 b.1 y (hApairs h j b y hAy) i)
    have hpoint (z : ZMod N) : (Q' i).cyclicOrbitPoint (qSq i) N (fun _ : Unit => z) =
        QuotientGroup.mk (realificationMap
          (hnil := (D i).filtration.squareFiltration.lowerCentralSeries_eq_bot)
          (hM := (Q' i).filtration.lowerCentralSeries_eq_bot) (φ i)
          ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
            (fun _ : Unit => 1) (fun _ => (z.val : ℤ)) (rSq i))) := by
      apply (congrArg (fun g => (Q' i).cyclicOrbitPoint g N (fun _ : Unit => z)) (hqSq i)).trans
      exact congrArg (QuotientGroup.mk : (Q' i).RealGroup → (Q' i).Space)
        ((D i).filtration.squareFiltration.realQuotientPolynomialOrbit_eval
          ((D i).filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl (rSq i)
          (fun _ => (z.val : ℤ)))
    exact (congrArg₂ (fun x y : (Q' i).Space => dist x y) (hpoint x) (hpoint y)).trans_le hbound
  intro j b x y hx hy hAx hAy
  have hpositive (z : ZMod N) (hz : 0 < A j z * A b (z + h)) : 0 < A j z := by
    rcases mul_pos_iff.mp hz with hz | hz
    · exact hz.1
    · linarith [((hA j).unit_interval z).1]
  let : ∀ i, MetricSpace (Z i).Space := fun i => (Z i).metricSpace
  have hinputs : ∀ i, dist ((Z i).cyclicOrbitPoint (sumOrbits E Q' g qSq i) N (fun _ : Unit => x))
      ((Z i).cyclicOrbitPoint (sumOrbits E Q' g qSq i) N (fun _ : Unit => y)) ≤ ε := by
    intro i
    cases i with
    | inl i => exact hobs j x y (hpositive x hAx) (hpositive y hAy) i
    | inr i => exact hcell i j b x y hx hy hAx hAy
  have hcountZ : (Fintype.card (κ ⊕ ι) : ℝ) ≤ 2 * p := by
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith
  have hZgeom (i : κ ⊕ ι) : (Z i).GeometryComplexityLE (2 * p) := by
    cases i with
    | inl i => exact (hE i).mono _ (by linarith)
    | inr i => exact (hQ' i).mono _ (by linarith)
  exact pi_cyclicOrbitPoint_dist_le_exp Z (sumOrbits E Q' g qSq) N
    (fun _ : Unit => x) (fun _ : Unit => y) (by positivity : (0 : ℝ) ≤ 2 * p)
    hcountZ (fun i => (hZgeom i).1) hε.le hinputs

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrescribedComplementInputPartition
noncomputable section
namespace OAI


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

def CoveredAnchoredInputPartitionSpec (s a C : ℕ) : Prop :=
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d m : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {K : κ → Type} [∀ j, LieRing (K j)] [∀ j, LieAlgebra ℚ (K j)] {e : κ → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] K j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] K j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] K j)] [∀ j, T2Space (ℝ ⊗[ℚ] K j)]
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i))
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      (b : ∀ i, Basis (Fin (m i)) ℚ (L i)) (v : ∀ i, Fin (m i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ (b i '' {k | j ≤ v i k}))
      (M : ι → ℕ) (hM : ∀ i, 0 < M i)
      (hin : ∀ i, scaledIntegerGrid (M i) ⊆ bchSubgroupCoordinates
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) ((D i).filtration.squareLattice (D i).lattice))
      (hout : ∀ i, bchSubgroupCoordinates ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2))
        ((D i).filtration.squareLattice (D i).lattice) ⊆ denominatorGrid (M i)),
      let V := fun i => (D i).filtration.squareFiltration.ofAdaptedBasis
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      ∀ (Λ : ∀ i, Subgroup (Q i).filtration.Group) (hΛ : ∀ i, Λ i ≤ (Q i).lattice)
        (l : ι → ℕ) (hl : ∀ i, 0 < l i)
        (hlin : ∀ i, scaledIntegerGrid (l i) ⊆ bchSubgroupCoordinates (Q i).basis (Λ i))
        (hlout : ∀ i, bchSubgroupCoordinates (Q i).basis (Λ i) ⊆ denominatorGrid (l i)),
      let Q' := fun i => (Q i).withLattice (Λ i) (l i) (hl i) (hlin i) (hlout i)
      ∀ (E : ∀ j, RationalFilteredNilmanifold (K j) s (e j))
        (g : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (T : ∀ i, (D i).Niltest (fun _ : Unit => 1)) (c : ι → ℤ)
        (q N : ℕ) [NeZero q] [NeZero N] {p ε : ℝ},
      2 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i, (T i).ComplexityLE p) → (∀ i, (V i).GeometryComplexityLE p) →
      (∀ i, (Q' i).GeometryComplexityLE p) →
      (∀ i j k, rationalLogHeight ((D i).basis.repr (b i j) k) ≤ p) →
      (∀ j, (E j).GeometryComplexityLE p) → (q : ℝ) ≤ Real.exp p →
      0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
      ∃ n k : ι → ℕ, (∀ i, 0 < n i ∧ 0 < k i) ∧
        ∃ r t : ℕ, 0 < r ∧ 0 < t ∧
          (Fintype.card ((((∀ i, (Fin (n i) × ZMod q) × Fin (k i)) × ZMod q) × Fin r) × Fin t) : ℝ)
            ≤ Real.exp ((p + C) ^ C) ∧
          ∃ A : ((((∀ i, (Fin (n i) × ZMod q) × Fin (k i)) × ZMod q) × Fin r) × Fin t) → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} (s + 1) N ((p + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            (∀ j x, 0 < A j x → (x.val : ZMod q) = j.1.1.2) ∧
            (∀ j x y, 0 < A j x → 0 < A j y →
              dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ε) ∧
            (∀ h : ZMod N, ((cyclicWrapExceptional h ε).card : ℝ) / N ≤ 6 * ε + 3 / N) ∧
            (pi (sumFactors E Q')).GeometryComplexityLE ((2 * p + 2) ^ 2) ∧
            letI : ∀ i, MetricSpace (Q' i).Space := fun i => (Q' i).metricSpace
            letI : ∀ j, MetricSpace (E j).Space := fun j => (E j).metricSpace
            (∀ j x y, 0 < A j x → 0 < A j y → ∀ z,
              dist ((E z).cyclicOrbitPoint (g z) N (fun _ : Unit => x))
                ((E z).cyclicOrbitPoint (g z) N (fun _ : Unit => y)) ≤ ε) ∧
            ∀ χ : ∀ i, (D i).RealGroup → CircleFourier.Circle,
              (∀ i, ∀ z ∈ (D i).filtration.realification.subgroup (s + 1), ∀ x,
                (T i).observable (z • x) = CircleFourier.character (χ i z) * (T i).observable x) →
              ∀ (h : ZMod N) (branch : ι → Fin 2),
                ∃ S : ∀ i, (Q i).Niltest (fun _ : Unit => 1),
                  (∀ i, (S i).normBound = (T i).normBound ^ 2) ∧
                  (∀ i, (S i).ComplexityLE ((p + C) ^ C)) ∧
                  (∀ i (z : Unit → ℤ), (S i).eval z =
                    (T i).eval (z + fun _ => (h.val : ℤ) - ((branch i).val : ℤ) * N) *
                      star ((T i).eval (z + fun _ => c i))) ∧
                  let S' := fun i => (S i).onSublattice (Λ i) (l i) (hl i) (hlin i) (hlout i) (hΛ i)
                  (∀ i, (S' i).ComplexityLE ((p + C) ^ C)) ∧
                  (∀ i z, (S' i).eval z = (S i).eval z) ∧
                  (∀ i j b x y,
                    x ∉ cyclicWrapExceptional h ε → y ∉ cyclicWrapExceptional h ε →
                    0 < A j x * A b (x + h) → 0 < A j y * A b (y + h) →
                    dist ((Q' i).cyclicOrbitPoint (S' i).orbit N (fun _ : Unit => x))
                      ((Q' i).cyclicOrbitPoint (S' i).orbit N (fun _ : Unit => y)) ≤ ε) ∧
                  let Z := sumFactors E Q'
                  letI : FiniteDimensional ℚ (∀ i, sumLieSpace K
                    (fun j => (D j).filtration.squareLieSubalgebra ⧸
                      (D j).filtration.squareFiltration.layerIdeal (s + 1)) i) :=
                    (productFinBasis Z).finiteDimensional_of_finite
                  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, sumLieSpace K
                    (fun j => (D j).filtration.squareLieSubalgebra ⧸
                      (D j).filtration.squareFiltration.layerIdeal (s + 1)) i))
                  letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, sumLieSpace K
                    (fun j => (D j).filtration.squareLieSubalgebra ⧸
                      (D j).filtration.squareFiltration.layerIdeal (s + 1)) i)) :=
                    IsModuleTopology.isTopologicalAddGroup ℝ _
                  letI : T2Space (ℝ ⊗[ℚ] (∀ i, sumLieSpace K
                    (fun j => (D j).filtration.squareLieSubalgebra ⧸
                      (D j).filtration.squareFiltration.layerIdeal (s + 1)) i)) :=
                    realification_moduleTopology_t2 (productFinBasis Z)
                  letI := (pi Z).metricSpace
                  let G := piRealOrbit (fun i => (Z i).filtration)
                    (sumOrbits E Q' g (fun i => (S' i).orbit))
                  ∀ j b x y,
                    x ∉ cyclicWrapExceptional h ε → y ∉ cyclicWrapExceptional h ε →
                    0 < A j x * A b (x + h) → 0 < A j y * A b (y + h) →
                    dist ((pi Z).cyclicOrbitPoint G N (fun _ : Unit => x))
                      ((pi Z).cyclicOrbitPoint G N (fun _ : Unit => y)) ≤
                        Real.exp ((2 * p + 4) ^ 4) * ε ∧
                    ∀ (Γ : Subgroup (pi Z).filtration.Group) (mΓ : ℕ) (hmΓ : 0 < mΓ)
                      (hinΓ : scaledIntegerGrid mΓ ⊆ bchSubgroupCoordinates (pi Z).basis Γ)
                      (houtΓ : bchSubgroupCoordinates (pi Z).basis Γ ⊆ denominatorGrid mΓ),
                      (pi Z).lattice ≤ Γ →
                      let W := (pi Z).withLattice Γ mΓ hmΓ hinΓ houtΓ
                      letI := W.metricSpace
                      dist (W.cyclicOrbitPoint G N (fun _ : Unit => x))
                        (W.cyclicOrbitPoint G N (fun _ : Unit => y)) ≤
                          Real.exp ((2 * p + 4) ^ 4) * ε

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

theorem exists_covered_anchored_input_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CoveredAnchoredInputPartitionSpec s a C := by
  obtain ⟨B, _, hsingle⟩ := exists_covered_anchored_square_niltests s a
  obtain ⟨R, _, hcommon⟩ := exists_common_positive_partition_refinement a
  obtain ⟨J, _, hrefine⟩ := exists_fixed_observation_refinement s a
  let X : Polynomial ℕ := Polynomial.X
  let P := 2 * X + (X + Polynomial.C B) ^ B + 2
  let U := P + (P + Polynomial.C R) ^ R
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C J) ^ J)
  refine ⟨C, hC, ?_⟩
  dsimp only [CoveredAnchoredInputPartitionSpec]
  intro ι κ _ _ _ _ L _ _ d m _ _ _ _ K _ _ e _ _ _ _ D _ _ _ _ _ _ _ _
    b v hF M hM hin hout Λ hΛ l hl hlin hlout E g T c q N _ _ p ε
    hp hι hκ hT hV hQ' hb hE hq hε hε1 hεinv
  let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
    ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
    ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
    ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
  let Q' := fun i => (Q i).withLattice (Λ i) (l i) (hl i) (hlin i) (hlout i)
  have hp0 : 0 ≤ p := by linarith
  let r := 2 * p + (p + B) ^ B + 2
  have hB0 : 0 ≤ (p + B) ^ B := by positivity
  have hpr : p ≤ r := by dsimp [r]; linarith
  have hr : 0 ≤ r := hp0.trans hpr
  have hBr : (p + B) ^ B ≤ r := by dsimp [r]; linarith
  let u := r + (r + R) ^ R
  have hru : r ≤ u := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hu : 0 ≤ u := hr.trans hru
  have hRu : (r + R) ^ R ≤ u := le_add_of_nonneg_left hr
  have hpu : p ≤ u := hpr.trans hru
  have htotal : u + (u + J) ^ J ≤ (p + C) ^ C := by
    simpa [X, P, U, r, u, Polynomial.eval₂_pow] using hbudget p hp0
  have huC : u ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (by positivity) _)).trans htotal
  have hBC : (p + B) ^ B ≤ (p + C) ^ C := hBr.trans (hru.trans huC)
  have hJC : (u + J) ^ J ≤ (p + C) ^ C := (le_add_of_nonneg_left hu).trans htotal
  choose δ _hδ hδε _hδinv n k hn hk hcount A hA hsum _hres _hcircle _hbad hblocks using
    fun i => hsingle (D i) (b i) (v i) (hF i) (M i) (hM i) (hin i) (hout i)
      (Λ i) (hΛ i) (l i) (hl i) (hlin i) (hlout i) (T i) (c i) q N
      hp (hT i) (hV i) (hQ' i) (hb i) hq hε hε1 hεinv
  obtain ⟨r₀, hr₀, hWcount, W, hW, hWsum, hWres, hWcircle, hWbad, _, hWsupport⟩ :=
    hcommon (q := q) A (by omega) hr (hι.trans hpr)
      (fun i => (hcount i).trans (Real.exp_le_exp.mpr hBr))
      (fun i j => (hA i j).mono le_rfl hBr) hsum
      (hq.trans (Real.exp_le_exp.mpr hpr)) hε
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2)
          (by linarith : p + 2 ≤ r + 2) a)))
  obtain ⟨t₀, ht₀, hUcount, U₀, hU, hUsum, hUsupport, hUpairs, hobs⟩ :=
    hrefine E g W (by omega) hu (hκ.trans hpu)
      (fun j => (hE j).mono (E j) hpu) (hWcount.trans (Real.exp_le_exp.mpr hRu))
      (fun j => (hW j).mono le_rfl hRu) hWsum hε
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2)
          (by linarith : p + 2 ≤ u + 2) a)))
  let Z := sumFactors E Q'
  have h2p : 0 ≤ 2 * p := by positivity
  have hp2p : p ≤ 2 * p := by linarith
  have hcardZ : (Fintype.card (κ ⊕ ι) : ℝ) ≤ 2 * p := by
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith
  have hZ : ∀ i, (Z i).GeometryComplexityLE (2 * p) := by
    intro i
    cases i with
    | inl i => exact (hE i).mono (E i) hp2p
    | inr i => exact (hQ' i).mono (Q' i) hp2p
  refine ⟨n, k, fun i => ⟨hn i, hk i⟩, r₀, t₀, hr₀, ht₀,
    hUcount.trans (Real.exp_le_exp.mpr hJC), U₀, fun j => (hU j).mono le_rfl hJC, hUsum,
    fun j x hx => hWres j.1 x (hUsupport j x hx),
    fun j x y hx hy => hWcircle j.1 x y (hUsupport j x hx) (hUsupport j y hy),
    hWbad, pi_geometry Z h2p hcardZ hZ, ?_⟩
  let : ∀ i, MetricSpace (Q' i).Space := fun i => (Q' i).metricSpace
  let : ∀ j, MetricSpace (E j).Space := fun j => (E j).metricSpace
  refine ⟨hobs, ?_⟩
  intro χ hvert h branch
  choose S hSnorm hScomplexity hSeval hS'complexity hS'eval hScell using
    fun i => hblocks i (χ i) (hvert i) h (branch i)
  let S' := fun i => (S i).onSublattice (Λ i) (l i) (hl i) (hlin i) (hlout i) (hΛ i)
  have hcell i j b x y (hx : x ∉ cyclicWrapExceptional h ε) (hy : y ∉ cyclicWrapExceptional h ε)
      (hUx : 0 < U₀ j x * U₀ b (x + h)) (hUy : 0 < U₀ j y * U₀ b (y + h)) :
      dist ((Q' i).cyclicOrbitPoint (S' i).orbit N (fun _ : Unit => x))
        ((Q' i).cyclicOrbitPoint (S' i).orbit N (fun _ : Unit => y)) ≤ ε :=
    hScell i (j.1.1.1 i) (b.1.1.1 i) x y
      (fun hbad => hx (cyclicWrapExceptional_mono h (hδε i) hbad))
      (fun hbad => hy (cyclicWrapExceptional_mono h (hδε i) hbad))
      (hWsupport h j.1 b.1 x (hUpairs h j b x hUx) i)
      (hWsupport h j.1 b.1 y (hUpairs h j b y hUy) i)
  refine ⟨S, hSnorm, fun i => (hScomplexity i).mono hBC, hSeval,
    fun i => (hS'complexity i).mono hBC, hS'eval, hcell, ?_⟩
  let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
    (D i).filtration.squareFiltration.layerIdeal (s + 1))
  let : FiniteDimensional ℚ (∀ i, KL i) := (productFinBasis Z).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, KL i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, KL i)) := realification_moduleTopology_t2 (productFinBasis Z)
  let := (pi Z).metricSpace
  let : ∀ i, MetricSpace (Z i).Space := fun i => (Z i).metricSpace
  intro j b x y hx hy hUx hUy
  have hpositive j b x (hh : 0 < U₀ j x * U₀ b (x + h)) : 0 < U₀ j x := by
    rcases mul_pos_iff.mp hh with hh | hh
    · exact hh.1
    · linarith [((hU j).unit_interval x).1]
  have hinputs : ∀ i,
      dist ((Z i).cyclicOrbitPoint (sumOrbits E Q' g (fun j => (S' j).orbit) i) N (fun _ : Unit => x))
        ((Z i).cyclicOrbitPoint (sumOrbits E Q' g (fun j => (S' j).orbit) i) N (fun _ : Unit => y)) ≤ ε := by
    intro i
    cases i with
    | inl i => exact hobs j x y (hpositive j b x hUx) (hpositive j b y hUy) i
    | inr i => exact hcell i j b x y hx hy hUx hUy
  have hprod := pi_cyclicOrbitPoint_dist_le_exp Z (sumOrbits E Q' g (fun i => (S' i).orbit)) N
    (fun _ : Unit => x) (fun _ : Unit => y) h2p hcardZ (fun i => (hZ i).1) hε.le hinputs
  refine ⟨hprod, ?_⟩
  intro Γ mΓ hmΓ hinΓ houtΓ hΓ
  exact (largerLattice_cyclicOrbitPoint_dist_le (pi Z) Γ mΓ hmΓ hinΓ houtΓ hΓ
    (piRealOrbit (fun i => (Z i).filtration) (sumOrbits E Q' g (fun i => (S' i).orbit)))
    N (fun _ : Unit => x) (fun _ : Unit => y)).trans hprod

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

def AmbientAnchoredInputPartitionSpec (s a B C : ℕ) : Prop :=
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d m : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {K : κ → Type} [∀ j, LieRing (K j)] [∀ j, LieAlgebra ℚ (K j)] {e : κ → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] K j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] K j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] K j)] [∀ j, T2Space (ℝ ⊗[ℚ] K j)]
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i))
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      (b : ∀ i, Basis (Fin (m i)) ℚ (L i)) (v : ∀ i, Fin (m i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ (b i '' {k | j ≤ v i k}))
      (M : ι → ℕ) (hM : ∀ i, 0 < M i)
      (hin : ∀ i, scaledIntegerGrid (M i) ⊆ bchSubgroupCoordinates
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) ((D i).filtration.squareLattice (D i).lattice))
      (hout : ∀ i, bchSubgroupCoordinates ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2))
        ((D i).filtration.squareLattice (D i).lattice) ⊆ denominatorGrid (M i)),
      let V := fun i => (D i).filtration.squareFiltration.ofAdaptedBasis
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      ∀ E : ∀ j, RationalFilteredNilmanifold (K j) s (e j),
      let Z := sumFactors E Q
      ∀ (Γ : Subgroup (pi Z).filtration.Group) (mΓ : ℕ) (hmΓ : 0 < mΓ)
        (hinΓ : scaledIntegerGrid mΓ ⊆ bchSubgroupCoordinates (pi Z).basis Γ)
        (houtΓ : bchSubgroupCoordinates (pi Z).basis Γ ⊆ denominatorGrid mΓ),
      let W := (pi Z).withLattice Γ mΓ hmΓ hinΓ houtΓ
      let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1))
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
      letI := realification_moduleTopology_t2 (pi Z).basis
      letI := W.metricSpace
      ∀ (g : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (T : ∀ i, (D i).Niltest (fun _ : Unit => 1)) (c : ι → ℤ)
        (q N : ℕ) [NeZero q] [NeZero N] {p ε : ℝ},
      2 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i, (T i).ComplexityLE p) → (∀ i, (V i).GeometryComplexityLE p) →
      (∀ i j k, rationalLogHeight ((D i).basis.repr (b i j) k) ≤ p) →
      (∀ j, (E j).GeometryComplexityLE p) → (mΓ : ℝ) ≤ Real.exp p → (q : ℝ) ≤ Real.exp p →
      0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
      ∃ (I : Type) (inst : Fintype I), letI := inst;
        (Fintype.card I : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (A : I → ZMod N → ℝ) (label : I → ZMod q),
          (∀ j, PositiveCyclicNiltest.{0} (s + 1) N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (∀ j x, 0 < A j x → (x.val : ZMod q) = label j) ∧
          (∀ j x y, 0 < A j x → 0 < A j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ε) ∧
          ∀ χ : ∀ i, (D i).RealGroup → CircleFourier.Circle,
            (∀ i, ∀ z ∈ (D i).filtration.realification.subgroup (s + 1), ∀ x,
              (T i).observable (z • x) = CircleFourier.character (χ i z) * (T i).observable x) →
            ∀ (h : ZMod N) (branch : ι → Fin 2),
              ∃ S : ∀ i, (Q i).Niltest (fun _ : Unit => 1),
                (∀ i, (S i).normBound = (T i).normBound ^ 2) ∧
                (∀ i, (S i).ComplexityLE ((p + C) ^ C)) ∧
                (∀ i (z : Unit → ℤ), (S i).eval z =
                  (T i).eval (z + fun _ => (h.val : ℤ) - ((branch i).val : ℤ) * N) *
                    star ((T i).eval (z + fun _ => c i))) ∧
                let G := piRealOrbit (fun i => (Z i).filtration)
                  (sumOrbits E Q g (fun i => (S i).orbit))
                ∀ j b x y,
                  x ∉ cyclicWrapExceptional h ε → y ∉ cyclicWrapExceptional h ε →
                  0 < A j x * A b (x + h) → 0 < A j y * A b (y + h) →
                  dist (W.cyclicOrbitPoint G N (fun _ : Unit => x))
                    (W.cyclicOrbitPoint G N (fun _ : Unit => y)) ≤
                      Real.exp ((p + B) ^ B) * ε

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

theorem exists_ambient_anchored_input_partition (s : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ a : ℕ, ∃ C : ℕ, 2 ≤ C ∧ AmbientAnchoredInputPartitionSpec s a B C := by
  obtain ⟨F, _, hcover⟩ := exists_native_factorwise_covers
  let X : Polynomial ℕ := Polynomial.X
  let T₀ := X + (2 * X + Polynomial.C F) ^ F
  obtain ⟨B, hB, hmetricBudget⟩ := exists_natPolynomial_eval_budget (T₀ + (2 * T₀ + 4) ^ 4)
  refine ⟨B, hB, ?_⟩
  intro a
  obtain ⟨J, _, hpartition⟩ := exists_covered_anchored_input_partition s a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T₀ + (T₀ + Polynomial.C J) ^ J)
  refine ⟨C, hC, ?_⟩
  dsimp only [AmbientAnchoredInputPartitionSpec]
  intro ι κ _ _ _ _ L _ _ d m _ _ _ _ K _ _ e _ _ _ _ D _ _ _ _ _ _ _ _
    b v hF M hM hin hout E Γ mΓ hmΓ hinΓ houtΓ g T c q N _ _ p ε
    hp hι hκ hT hV hb hE hmΓb hq hε hε1 hεinv
  classical
  let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
    ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
    ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
    ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
  let Z := sumFactors E Q
  let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
    (D i).filtration.squareFiltration.layerIdeal (s + 1))
  let W := (pi Z).withLattice Γ mΓ hmΓ hinΓ houtΓ
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let := realification_moduleTopology_t2 (pi Z).basis
  let := W.metricSpace
  have hp0 : 0 ≤ p := by linarith
  have hp2p : p ≤ 2 * p := by linarith
  have hQ (i : ι) : (Q i).GeometryComplexityLE p :=
    (D i).filtration.squareFiltration.topQuotientModel_geometry _ _ _ _ _ _ _ _ hp0 (hV i)
  have hZ (i : κ ⊕ ι) : (Z i).GeometryComplexityLE (2 * p) := by
    cases i with
    | inl i => exact (hE i).mono _ hp2p
    | inr i => exact (hQ i).mono _ hp2p
  have hcard : (Fintype.card (κ ⊕ ι) : ℝ) ≤ 2 * p := by
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith
  obtain ⟨Δ, l, hl, hlin, hlout, hindex, hgeom, _, hsub⟩ :=
    hcover Z Γ mΓ hmΓ hinΓ (by positivity) hcard hZ
      (hmΓb.trans (Real.exp_le_exp.mpr hp2p))
  let E' := fun i => (E i).withLattice (Δ (.inl i)) (l (.inl i)) (hl (.inl i))
    (hlin (.inl i)) (hlout (.inl i))
  let Q' := fun i => (Q i).withLattice (Δ (.inr i)) (l (.inr i)) (hl (.inr i))
    (hlin (.inr i)) (hlout (.inr i))
  let Z' := sumFactors E' Q'
  have hZ' : Z' = fun i => (Z i).withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i) := by
    funext i
    cases i <;> rfl
  have hsub' : (pi Z').lattice ≤ Γ := by
    rw [hZ']
    exact hsub
  have hbase : (pi Z').basis = W.basis :=
    pi_basis_eq_of_basis_eq Z' Z (by intro i; cases i <;> rfl)
  let t := p + (2 * p + F) ^ F
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp0.trans hpt
  have hFt : (2 * p + F) ^ F ≤ t := le_add_of_nonneg_left hp0
  have hcomplex : (t + J) ^ J ≤ (p + C) ^ C := by
    have hh : t + (t + J) ^ J ≤ (p + C) ^ C := by
      simpa [T₀, X, t, Polynomial.eval₂_pow] using hbudget p hp0
    linarith
  have hmetric : (2 * t + 4) ^ 4 ≤ (p + B) ^ B := by
    have hh : t + (2 * t + 4) ^ 4 ≤ (p + B) ^ B := by
      simpa [T₀, X, t, Polynomial.eval₂_pow] using hmetricBudget p hp0
    linarith
  have hΛ (i : ι) : Δ (.inr i) ≤ (Q i).lattice := (hindex (.inr i)).1
  have hE' (i : κ) : (E' i).GeometryComplexityLE t := (hgeom (.inl i)).mono _ hFt
  have hQ' (i : ι) : (Q' i).GeometryComplexityLE t := (hgeom (.inr i)).mono _ hFt
  obtain ⟨n, k, _, r₀, t₁, _, _, hcount, A, hA, hsum, hres, hcircle, _, _, hfixed, hshifts⟩ :=
    hpartition D b v hF M hM hin hout (fun i => Δ (.inr i)) hΛ
      (fun i => l (.inr i)) (fun i => hl (.inr i))
      (fun i => hlin (.inr i)) (fun i => hlout (.inr i)) E' g T c q N
      (hp.trans hpt) (hι.trans hpt) (hκ.trans hpt) (fun i => (hT i).mono hpt)
      (fun i => (hV i).mono _ hpt) hQ' (fun i j k => (hb i j k).trans hpt)
      hE' (hq.trans (Real.exp_le_exp.mpr hpt)) hε hε1
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) a)))
  let I := ((((∀ i, (Fin (n i) × ZMod q) × Fin (k i)) × ZMod q) × Fin r₀) × Fin t₁)
  refine ⟨I, inferInstance, hcount.trans (Real.exp_le_exp.mpr hcomplex), A,
    (fun j => j.1.1.2), fun j => (hA j).mono le_rfl hcomplex, hsum, hres, hcircle, ?_⟩
  intro χ hvert h branch
  obtain ⟨S, hSnorm, hScomplex, hSeval, _, _, _, hglobal⟩ := hshifts χ hvert h branch
  refine ⟨S, hSnorm, fun i => (hScomplex i).mono hcomplex, hSeval, ?_⟩
  let S' := fun i => (S i).onSublattice (Δ (.inr i)) (l (.inr i)) (hl (.inr i))
    (hlin (.inr i)) (hlout (.inr i)) (hΛ i)
  let G := piRealOrbit (fun i => (Z i).filtration) (sumOrbits E Q g (fun i => (S i).orbit))
  let G' := piRealOrbit (fun i => (Z' i).filtration) (sumOrbits E' Q' g (fun i => (S' i).orbit))
  let := (pi Z').metricSpace
  have heval (x : Unit → ℤ) :
      (pi Z).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x G =
        (pi Z').filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x G' :=
    piRealOrbit_eval_eq_of_log_eq (fun i => (Z i).filtration) (fun i => (Z' i).filtration)
      (sumOrbits E Q g (fun i => (S i).orbit)) (sumOrbits E' Q' g (fun i => (S' i).orbit))
      (by intro i; cases i <;> rfl) x
  have hpoint (x : ZMod N) : W.cyclicOrbitPoint G N (fun _ : Unit => x) =
      (QuotientGroup.mk ((pi Z').filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) G') : W.Space) :=
    congrArg (QuotientGroup.mk : W.RealGroup → W.Space) (heval (fun _ => (x.val : ℤ)))
  intro j b x y hx hy hAx hAy
  have hprod := (hglobal j b x y hx hy hAx hAy).1
  have hproject := (sublatticeProjection_lipschitz W (pi Z') hsub' hbase).dist_le_mul
    ((pi Z').cyclicOrbitPoint G' N (fun _ : Unit => x))
    ((pi Z').cyclicOrbitPoint G' N (fun _ : Unit => y))
  change dist (QuotientGroup.mk ((pi Z').filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) G') : W.Space)
    (QuotientGroup.mk ((pi Z').filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => (y.val : ℤ)) G')) ≤
      (1 : ℝ) * dist ((pi Z').cyclicOrbitPoint G' N (fun _ : Unit => x))
        ((pi Z').cyclicOrbitPoint G' N (fun _ : Unit => y)) at hproject
  have hdist := congrArg₂ (dist : W.Space → W.Space → ℝ) (hpoint x) (hpoint y)
  exact ((hdist.le.trans (hproject.trans_eq (one_mul _))).trans hprod).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmetric) hε.le)

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

def PrescribedAmbientInputPartitionSpec (s k₀ a B C : ℕ) : Prop :=
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d m : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {K : κ → Type} [∀ j, LieRing (K j)] [∀ j, LieAlgebra ℚ (K j)] {e : κ → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] K j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] K j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] K j)] [∀ j, T2Space (ℝ ⊗[ℚ] K j)]
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i))
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      (b : ∀ i, Basis (Fin (m i)) ℚ (L i)) (v : ∀ i, Fin (m i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ (b i '' {k | j ≤ v i k}))
      (M : ι → ℕ) (hM : ∀ i, 0 < M i)
      (hin : ∀ i, scaledIntegerGrid (M i) ⊆ bchSubgroupCoordinates
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) ((D i).filtration.squareLattice (D i).lattice))
      (hout : ∀ i, bchSubgroupCoordinates ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2))
        ((D i).filtration.squareLattice (D i).lattice) ⊆ denominatorGrid (M i)),
      let V := fun i => (D i).filtration.squareFiltration.ofAdaptedBasis
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      ∀ E : ∀ j, RationalFilteredNilmanifold (K j) s (e j),
      let Z := sumFactors E Q
      ∀ (Γ : Subgroup (pi Z).filtration.Group) (mΓ : ℕ) (hmΓ : 0 < mΓ)
        (hinΓ : scaledIntegerGrid mΓ ⊆ bchSubgroupCoordinates (pi Z).basis Γ)
        (houtΓ : bchSubgroupCoordinates (pi Z).basis Γ ⊆ denominatorGrid mΓ),
      let W := (pi Z).withLattice Γ mΓ hmΓ hinΓ houtΓ
      let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1))
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
      letI := realification_moduleTopology_t2 (pi Z).basis
      letI := W.metricSpace
      ∀ (g : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (g₀ : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)) (c : ι → ℤ)
        (q N : ℕ) [NeZero q] [NeZero N] {p ε : ℝ},
      2 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (∀ i, (V i).GeometryComplexityLE p) →
      (∀ i j k, rationalLogHeight ((D i).basis.repr (b i j) k) ≤ p) →
      (∀ j, (E j).GeometryComplexityLE p) → (mΓ : ℝ) ≤ Real.exp p → (q : ℝ) ≤ Real.exp p →
      0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
      ∃ (I : Type) (inst : Fintype I), letI := inst;
        (Fintype.card I : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (A : I → ZMod N → ℝ) (label : I → ZMod q),
          (∀ j, PositiveCyclicNiltest.{0} (s + 1) N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (∀ j x, 0 < A j x → (x.val : ZMod q) = label j) ∧
          (∀ j x y, 0 < A j x → 0 < A j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ε) ∧
          ∀ (h : ZMod N) (branch : ι → Fin 2) (η γ : ∀ i, (D i).RealGroup)
            (rSq : ∀ i, (D i).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1))
            (qSq : ∀ i, (Q i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
            (∀ i, γ i ∈ (D i).realLattice) →
            (∀ i b, |((D i).basis.baseChange ℝ).repr (η i).coord b| ≤ Real.exp ((p + 2) ^ k₀)) →
            (∀ i (z : Unit → ℤ),
              (D i).filtration.realSquareFstHom
                ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) z (rSq i)) =
                  (η i)⁻¹ * (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                    (z + fun _ => (h.val : ℤ) - ((branch i).val : ℤ) * N) (g₀ i) * (γ i)⁻¹ ∧
              (D i).filtration.realSquareSndHom
                ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) z (rSq i)) =
                  (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                    (z + fun _ => c i) (g₀ i)) →
            (∀ i, qSq i = (D i).filtration.squareFiltration.realQuotientPolynomialOrbit
              ((D i).filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl (rSq i)) →
            let G := piRealOrbit (fun i => (Z i).filtration) (sumOrbits E Q g qSq)
            ∀ j b x y,
              x ∉ cyclicWrapExceptional h ε → y ∉ cyclicWrapExceptional h ε →
              0 < A j x * A b (x + h) → 0 < A j y * A b (y + h) →
              dist (W.cyclicOrbitPoint G N (fun _ : Unit => x))
                (W.cyclicOrbitPoint G N (fun _ : Unit => y)) ≤
                  Real.exp ((p + B) ^ B) * ε

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

theorem exists_prescribed_ambient_input_partition (s : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ k₀ a : ℕ, ∃ C : ℕ, 2 ≤ C ∧ PrescribedAmbientInputPartitionSpec s k₀ a B C := by
  obtain ⟨F, _, hcover⟩ := exists_native_factorwise_covers
  let X : Polynomial ℕ := Polynomial.X
  let T₀ := X + (2 * X + Polynomial.C F) ^ F
  obtain ⟨B, hB, hmetricBudget⟩ := exists_natPolynomial_eval_budget (T₀ + (2 * T₀ + 4) ^ 4)
  refine ⟨B, hB, ?_⟩
  intro k₀ a
  obtain ⟨J, _, hpartition⟩ := exists_prescribed_covered_input_partition s k₀ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T₀ + (T₀ + Polynomial.C J) ^ J)
  refine ⟨C, hC, ?_⟩
  dsimp only [PrescribedAmbientInputPartitionSpec]
  intro ι κ _ _ _ _ L _ _ d m _ _ _ _ K _ _ e _ _ _ _ D _ _ _ _ _ _ _ _
    b v hF M hM hin hout E Γ mΓ hmΓ hinΓ houtΓ g g₀ c q N _ _ p ε
    hp hι hκ hD hV hb hE hmΓb hq hε hε1 hεinv
  classical
  let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
    ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
    ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
    ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
  let Z := sumFactors E Q
  let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
    (D i).filtration.squareFiltration.layerIdeal (s + 1))
  let W := (pi Z).withLattice Γ mΓ hmΓ hinΓ houtΓ
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let := realification_moduleTopology_t2 (pi Z).basis
  let := W.metricSpace
  have hp0 : 0 ≤ p := by linarith
  have hp2p : p ≤ 2 * p := by linarith
  have hQ (i : ι) : (Q i).GeometryComplexityLE p :=
    (D i).filtration.squareFiltration.topQuotientModel_geometry _ _ _ _ _ _ _ _ hp0 (hV i)
  have hZ (i : κ ⊕ ι) : (Z i).GeometryComplexityLE (2 * p) := by
    cases i with
    | inl i => exact (hE i).mono _ hp2p
    | inr i => exact (hQ i).mono _ hp2p
  have hcard : (Fintype.card (κ ⊕ ι) : ℝ) ≤ 2 * p := by
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith
  obtain ⟨Δ, l, hl, hlin, hlout, hindex, hgeom, _, hsub⟩ :=
    hcover Z Γ mΓ hmΓ hinΓ (by positivity) hcard hZ
      (hmΓb.trans (Real.exp_le_exp.mpr hp2p))
  let E' := fun i => (E i).withLattice (Δ (.inl i)) (l (.inl i)) (hl (.inl i))
    (hlin (.inl i)) (hlout (.inl i))
  let Q' := fun i => (Q i).withLattice (Δ (.inr i)) (l (.inr i)) (hl (.inr i))
    (hlin (.inr i)) (hlout (.inr i))
  let Z' := sumFactors E' Q'
  have hZ' : Z' = fun i => (Z i).withLattice (Δ i) (l i) (hl i) (hlin i) (hlout i) := by
    funext i
    cases i <;> rfl
  have hsub' : (pi Z').lattice ≤ Γ := by
    rw [hZ']
    exact hsub
  have hbase : (pi Z').basis = W.basis :=
    pi_basis_eq_of_basis_eq Z' Z (by intro i; cases i <;> rfl)
  let t := p + (2 * p + F) ^ F
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have ht : 0 ≤ t := hp0.trans hpt
  have hFt : (2 * p + F) ^ F ≤ t := le_add_of_nonneg_left hp0
  have hcomplex : (t + J) ^ J ≤ (p + C) ^ C := by
    have hh : t + (t + J) ^ J ≤ (p + C) ^ C := by
      simpa [T₀, X, t, Polynomial.eval₂_pow] using hbudget p hp0
    linarith
  have hmetric : (2 * t + 4) ^ 4 ≤ (p + B) ^ B := by
    have hh : t + (2 * t + 4) ^ 4 ≤ (p + B) ^ B := by
      simpa [T₀, X, t, Polynomial.eval₂_pow] using hmetricBudget p hp0
    linarith
  have hΛ (i : ι) : Δ (.inr i) ≤ (Q i).lattice := (hindex (.inr i)).1
  have hE' (i : κ) : (E' i).GeometryComplexityLE t := (hgeom (.inl i)).mono _ hFt
  have hQ' (i : ι) : (Q' i).GeometryComplexityLE t := (hgeom (.inr i)).mono _ hFt
  obtain ⟨I, inst, hcount, A, label, hA, hsum, hres, hcircle, hshifts⟩ :=
    hpartition D b v hF M hM hin hout (fun i => Δ (.inr i)) hΛ
      (fun i => l (.inr i)) (fun i => hl (.inr i))
      (fun i => hlin (.inr i)) (fun i => hlout (.inr i)) E' g g₀ c q N
      (hp.trans hpt) (hι.trans hpt) (hκ.trans hpt) (fun i => (hD i).mono _ hpt)
      (fun i => (hV i).mono _ hpt) hQ' (fun i j k => (hb i j k).trans hpt)
      hE' (hq.trans (Real.exp_le_exp.mpr hpt)) hε hε1
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) a)))
  let := inst
  refine ⟨I, inst, hcount.trans (Real.exp_le_exp.mpr hcomplex), A,
    label, fun j => (hA j).mono le_rfl hcomplex, hsum, hres, hcircle, ?_⟩
  intro h branch η γ rSq qSq hγ hη hnorm hqSq
  have hηt (i : ι) (j) : |((D i).basis.baseChange ℝ).repr (η i).coord j| ≤
      Real.exp ((t + 2) ^ k₀) :=
    (hη i j).trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) k₀))
  have hglobal := hshifts h branch η γ rSq qSq hγ hηt hnorm hqSq
  let G := piRealOrbit (fun i => (Z i).filtration) (sumOrbits E Q g qSq)
  let G' := piRealOrbit (fun i => (Z' i).filtration) (sumOrbits E' Q' g qSq)
  let := (pi Z').metricSpace
  have heval (x : Unit → ℤ) :
      (pi Z).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x G =
        (pi Z').filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x G' :=
    piRealOrbit_eval_eq_of_log_eq (fun i => (Z i).filtration) (fun i => (Z' i).filtration)
      (sumOrbits E Q g qSq) (sumOrbits E' Q' g qSq)
      (by intro i; cases i <;> rfl) x
  have hpoint (x : ZMod N) : W.cyclicOrbitPoint G N (fun _ : Unit => x) =
      (QuotientGroup.mk ((pi Z').filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) G') : W.Space) :=
    congrArg (QuotientGroup.mk : W.RealGroup → W.Space) (heval (fun _ => (x.val : ℤ)))
  intro j b x y hx hy hAx hAy
  have hprod := hglobal j b x y hx hy hAx hAy
  have hproject := (sublatticeProjection_lipschitz W (pi Z') hsub' hbase).dist_le_mul
    ((pi Z').cyclicOrbitPoint G' N (fun _ : Unit => x))
    ((pi Z').cyclicOrbitPoint G' N (fun _ : Unit => y))
  change dist (QuotientGroup.mk ((pi Z').filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) G') : W.Space)
    (QuotientGroup.mk ((pi Z').filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => (y.val : ℤ)) G')) ≤
      (1 : ℝ) * dist ((pi Z').cyclicOrbitPoint G' N (fun _ : Unit => x))
        ((pi Z').cyclicOrbitPoint G' N (fun _ : Unit => y)) at hproject
  have hdist := congrArg₂ (dist : W.Space → W.Space → ℝ) (hpoint x) (hpoint y)
  exact ((hdist.le.trans (hproject.trans_eq (one_mul _))).trans hprod).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmetric) hε.le)

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct

def PrescribedComplementInputPartitionSpec (s k₀ a B C : ℕ) : Prop :=
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d m : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {K : κ → Type} [∀ j, LieRing (K j)] [∀ j, LieAlgebra ℚ (K j)] {e : κ → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] K j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] K j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] K j)] [∀ j, T2Space (ℝ ⊗[ℚ] K j)]
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i))
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1)))]
      (b : ∀ i, Basis (Fin (m i)) ℚ (L i)) (v : ∀ i, Fin (m i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j = Submodule.span ℚ (b i '' {k | j ≤ v i k}))
      (M : ι → ℕ) (hM : ∀ i, 0 < M i)
      (hin : ∀ i, scaledIntegerGrid (M i) ⊆ bchSubgroupCoordinates
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) ((D i).filtration.squareLattice (D i).lattice))
      (hout : ∀ i, bchSubgroupCoordinates ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2))
        ((D i).filtration.squareLattice (D i).lattice) ⊆ denominatorGrid (M i)),
      let V := fun i => (D i).filtration.squareFiltration.ofAdaptedBasis
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
        ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
        ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
        ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
      ∀ E : ∀ j, RationalFilteredNilmanifold (K j) s (e j),
      let Z := sumFactors E Q
      ∀ {L₀ : Type} [LieRing L₀] [LieAlgebra ℚ L₀] {d₀ : ℕ}
        (D₀ : RationalFilteredNilmanifold L₀ s d₀),
      let Z₀ := pi (optionComplementFactors D₀ Z)
      ∀ (Γ : Subgroup Z₀.filtration.Group) (mΓ : ℕ) (hmΓ : 0 < mΓ)
        (hinΓ : scaledIntegerGrid mΓ ⊆ bchSubgroupCoordinates Z₀.basis Γ)
        (houtΓ : bchSubgroupCoordinates Z₀.basis Γ ⊆ denominatorGrid mΓ),
      let W := Z₀.withLattice Γ mΓ hmΓ hinΓ houtΓ
      let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal (s + 1))
      let KC := ∀ j : {j : Option (κ ⊕ ι) // j ≠ none}, optionLieSpace L₀ KL j.val
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] KC)
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] KC)
      letI := realification_moduleTopology_t2 Z₀.basis
      letI := W.metricSpace
      ∀ (g : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
        (g₀ : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)) (c : ι → ℤ)
        (q N : ℕ) [NeZero q] [NeZero N] {p ε : ℝ},
      2 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (∀ i, (V i).GeometryComplexityLE p) →
      (∀ i j k, rationalLogHeight ((D i).basis.repr (b i j) k) ≤ p) →
      (∀ j, (E j).GeometryComplexityLE p) → W.GeometryComplexityLE p → (q : ℝ) ≤ Real.exp p →
      0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
      ∃ (I : Type) (inst : Fintype I), letI := inst;
        (Fintype.card I : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (A : I → ZMod N → ℝ) (label : I → ZMod q),
          (∀ j, PositiveCyclicNiltest.{0} (s + 1) N ((p + C) ^ C) (A j)) ∧
          (∀ x, ∑ j, A j x = 1) ∧
          (∀ j x, 0 < A j x → (x.val : ZMod q) = label j) ∧
          (∀ j x y, 0 < A j x → 0 < A j y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ε) ∧
          ∀ (h : ZMod N) (branch : ι → Fin 2) (η γ : ∀ i, (D i).RealGroup)
            (rSq : ∀ i, (D i).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1))
            (qSq : ∀ i, (Q i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
            (∀ i, γ i ∈ (D i).realLattice) →
            (∀ i b, |((D i).basis.baseChange ℝ).repr (η i).coord b| ≤ Real.exp ((p + 2) ^ k₀)) →
            (∀ i (z : Unit → ℤ),
              (D i).filtration.realSquareFstHom
                ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) z (rSq i)) =
                  (η i)⁻¹ * (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                    (z + fun _ => (h.val : ℤ) - ((branch i).val : ℤ) * N) (g₀ i) * (γ i)⁻¹ ∧
              (D i).filtration.realSquareSndHom
                ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                  (fun _ : Unit => 1) z (rSq i)) =
                  (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                    (z + fun _ => c i) (g₀ i)) →
            (∀ i, qSq i = (D i).filtration.squareFiltration.realQuotientPolynomialOrbit
              ((D i).filtration.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl (rSq i)) →
            let G := piRealOrbit (fun i => ((optionComplementFactors D₀ Z) i).filtration)
              (optionComplementOrbits D₀ Z (sumOrbits E Q g qSq))
            ∀ j b x y,
              x ∉ cyclicWrapExceptional h ε → y ∉ cyclicWrapExceptional h ε →
              0 < A j x * A b (x + h) → 0 < A j y * A b (y + h) →
              dist (W.cyclicOrbitPoint G N (fun _ : Unit => x))
                (W.cyclicOrbitPoint G N (fun _ : Unit => y)) ≤
                  Real.exp ((p + B) ^ B) * ε

end Erdos3.RationalFilteredNilmanifold


namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup NilpotentLieFiltration
open scoped TensorProduct

theorem exists_prescribed_complement_input_partition (s : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ k₀ a : ℕ, ∃ C : ℕ, 2 ≤ C ∧
      PrescribedComplementInputPartitionSpec s k₀ a B C := by
  obtain ⟨F, _, hcover⟩ := exists_option_complement_cover
  obtain ⟨B₀, _, hpartition⟩ := exists_prescribed_ambient_input_partition s
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (2 * X + 2) ^ 2
  let U := T + (T + Polynomial.C F) ^ F
  obtain ⟨B, hB, hmetricBudget⟩ :=
    exists_natPolynomial_eval_budget ((T + Polynomial.C F) ^ F + (U + Polynomial.C B₀) ^ B₀)
  refine ⟨B, hB, ?_⟩
  intro k₀ a
  obtain ⟨J, _, hpartition⟩ := hpartition k₀ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C J) ^ J)
  refine ⟨C, hC, ?_⟩
  dsimp only [PrescribedComplementInputPartitionSpec]
  intro ι κ _ _ _ _ L _ _ d m _ _ _ _ K _ _ e _ _ _ _ D _ _ _ _ _ _ _ _
    b v hF M hM hin hout E L₀ _ _ d₀ D₀ Λ n hn hnin hnout g g₀ c q N _ _ p ε
    hp hι hκ hD hV hb hE htarget hq hε hε1 hεinv
  classical
  let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
    ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
    ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
    ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
  let Z := sumFactors E Q
  let Z₀ := pi (optionComplementFactors D₀ Z)
  let W := Z₀.withLattice Λ n hn hnin hnout
  let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
    (D i).filtration.squareFiltration.layerIdeal (s + 1))
  let KC := ∀ j : {j : Option (κ ⊕ ι) // j ≠ none}, optionLieSpace L₀ KL j.val
  let := moduleTopology ℝ (ℝ ⊗[ℚ] KC)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] KC)
  let := realification_moduleTopology_t2 Z₀.basis
  let := W.metricSpace
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i, KL i))
  let := realification_moduleTopology_t2 (pi Z).basis
  have hp0 : 0 ≤ p := by linarith
  have hp2p : p ≤ 2 * p := by linarith
  have hQ (i : ι) : (Q i).GeometryComplexityLE p :=
    (D i).filtration.squareFiltration.topQuotientModel_geometry _ _ _ _ _ _ _ _ hp0 (hV i)
  have hZ (i : κ ⊕ ι) : (Z i).GeometryComplexityLE (2 * p) := by
    cases i with
    | inl i => exact (hE i).mono _ hp2p
    | inr i => exact (hQ i).mono _ hp2p
  have hcard : (Fintype.card (κ ⊕ ι) : ℝ) ≤ 2 * p := by
    simp only [Fintype.card_sum, Nat.cast_add]
    linarith
  have hprod := pi_geometry Z (p := 2 * p) (by positivity) hcard hZ
  let t := p + (2 * p + 2) ^ 2
  have hpt : p ≤ t := le_add_of_nonneg_right (sq_nonneg _)
  have ht : 0 ≤ t := hp0.trans hpt
  have hprodT : (2 * p + 2) ^ 2 ≤ t := le_add_of_nonneg_left hp0
  obtain ⟨Γ, _, _, _, _, _, l, hl, hlin, hlout, hsource, _, htransfer⟩ :=
    hcover D₀ Z Λ n hn hnin hnout ht (hprod.mono _ hprodT) (htarget.mono W hpt)
  let V := (pi Z).withLattice Γ l hl hlin hlout
  let u := t + (t + F) ^ F
  have htu : t ≤ u := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hpu : p ≤ u := hpt.trans htu
  have hu : 0 ≤ u := hp0.trans hpu
  have hFu : (t + F) ^ F ≤ u := le_add_of_nonneg_left ht
  have hlbound : (l : ℝ) ≤ Real.exp u := hsource.2.1.trans (Real.exp_le_exp.mpr hFu)
  have hcomplex : (u + J) ^ J ≤ (p + C) ^ C := by
    have hh : u + (u + J) ^ J ≤ (p + C) ^ C := by
      simpa [T, U, X, t, u, Polynomial.eval₂_pow] using hbudget p hp0
    linarith
  have hmetric : (t + F) ^ F + (u + B₀) ^ B₀ ≤ (p + B) ^ B := by
    simpa [T, U, X, t, u, Polynomial.eval₂_pow] using hmetricBudget p hp0
  obtain ⟨I, inst, hcount, A, label, hA, hsum, hres, hcircle, hshifts⟩ :=
    hpartition D b v hF M hM hin hout E Γ l hl hlin hlout g g₀ c q N
      (hp.trans hpu) (hι.trans hpu) (hκ.trans hpu) (fun i => (hD i).mono _ hpu)
      (fun i => (hV i).mono _ hpu) (fun i j k => (hb i j k).trans hpu)
      (fun j => (hE j).mono _ hpu) hlbound (hq.trans (Real.exp_le_exp.mpr hpu))
      hε hε1 (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) a)))
  let := inst
  refine ⟨I, inst, hcount.trans (Real.exp_le_exp.mpr hcomplex), A, label,
    fun j => (hA j).mono le_rfl hcomplex, hsum, hres, hcircle, ?_⟩
  intro h branch η γ rSq qSq hγ hη hnorm hqSq
  have hηu (i : ι) (j) : |((D i).basis.baseChange ℝ).repr (η i).coord j| ≤
      Real.exp ((u + 2) ^ k₀) :=
    (hη i j).trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) k₀))
  have hglobal := hshifts h branch η γ rSq qSq hγ hηu hnorm hqSq
  let := V.metricSpace
  intro j k x y hx hy hAx hAy
  have hsmall := hglobal j k x y hx hy hAx hAy
  have hmap := htransfer (sumOrbits E Q g qSq)
    (fun _ : Unit => (x.val : ℤ)) (fun _ : Unit => (y.val : ℤ))
  calc
    _ ≤ Real.exp ((t + F) ^ F) *
        dist (V.cyclicOrbitPoint (piRealOrbit (fun i => (Z i).filtration)
          (sumOrbits E Q g qSq)) N (fun _ : Unit => x))
          (V.cyclicOrbitPoint (piRealOrbit (fun i => (Z i).filtration)
            (sumOrbits E Q g qSq)) N (fun _ : Unit => y)) := hmap
    _ ≤ Real.exp ((t + F) ^ F) * (Real.exp ((u + B₀) ^ B₀) * ε) :=
      mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
    _ = Real.exp ((t + F) ^ F + (u + B₀) ^ B₀) * ε := by rw [Real.exp_add, mul_assoc]
    _ ≤ Real.exp ((p + B) ^ B) * ε :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hmetric) hε.le

end Erdos3.RationalFilteredNilmanifold

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PhysicalActiveIdealSite
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

variable {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z]
  [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  (h : D → ℕ) (P : D → Prop) [DecidablePred P]
  (sets : ∀ d : {d // ¬P d}, O d.val → Finset α)

noncomputable def activeAveragedIdealSiteFunction (δ : ℝ≥0) (x : Finset α → D → ℝ) : ℂ :=
  activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
    (booleanSiteJets sets (fun s d => x s d.val))

omit [Fintype Z] in
theorem activeAveragedIdealSiteFunction_bound (δ : ℝ≥0) (hδ : 0 < δ)
    (x : Finset α → D → ℝ) :
    ‖activeAveragedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets δ x‖ ≤
      (δ⁻¹ ^ Fintype.card (Σ d : {d // ¬P d}, O d.val) : ℝ≥0) := by
  have hx := (activeAveragedProfileIdeal_spec (G := G) (B := B) Z h P sets δ hδ).1
    (booleanSiteJets sets (fun s d => x s d.val))
  simpa only [activeAveragedIdealSiteFunction, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx.1] using hx.2

omit [Fintype Z] in
theorem activeAveragedIdealSiteFunction_lipschitz (δ : ℝ≥0) (hδ : 0 < δ) :
    LipschitzWith
      (affineProductProfileLip (Σ d : {d // ¬P d}, O d.val) δ * (2 : ℝ≥0)^Fintype.card α)
      (activeAveragedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets δ) := by
  have hrestrict : LipschitzWith 1
      (fun x : Finset α → D → ℝ => fun s (d : {d // ¬P d}) => x s d.val) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro s
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro d
    exact (dist_le_pi_dist (x s) (y s) d.val).trans (dist_le_pi_dist x y s)
  have hi := (activeAveragedProfileIdeal_spec (G := G) (B := B) Z h P sets δ hδ).2.1
  change LipschitzWith _ (fun x : Finset α → D → ℝ =>
    (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
      (booleanSiteJets sets (fun s d => x s d.val)) : ℂ))
  simpa only [one_mul, mul_one, Function.comp_def] using
    Complex.isometry_ofReal.lipschitzWith.comp
      (hi.comp ((booleanSiteJets_lipschitz sets).comp hrestrict))

omit [Fintype Z] in
theorem exists_active_ideal_site_approximation (δ : ℝ≥0) (hδ : 0 < δ)
    {R ε p : ℝ} (hR : 0 < R) (hε : 0 < ε) (hp : 0 ≤ p)
    (hRp : R ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) p
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4*Q+8) ∧
      ∃ (a : (Finset α × D → Fin n) → ℂ)
        (f : (Finset α × D → Fin n) → Finset α → (D → ℝ) → ℂ),
        (∑ k, ‖a k‖) ≤ Real.exp ((Fintype.card (Finset α)*Fintype.card D : ℕ)*(4*Q+8)+Q) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith ⟨Real.exp (Fintype.card D+6*Q+12), Real.exp_nonneg _⟩ (f k s)) ∧
        ∀ x : Finset α → D → ℝ, (∀ s d, |x s d| ≤ R) →
          ‖(activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
              (booleanSiteJets sets (fun s d => x s d.val)) : ℂ) -
            ∑ k, a k*∏ s, f k s (x s)‖ ≤ ε := by
  intro Q
  have hcard : Fintype.card (Σ d : {d // ¬P d}, O d.val) ≤ Fintype.card (Σ d, O d) := by
    apply Fintype.card_le_of_injective (fun a : (Σ d : {d // ¬P d}, O d.val) =>
      (⟨a.1.val, a.2⟩ : Σ d, O d))
    rintro ⟨⟨a, ha⟩, x⟩ ⟨⟨b, hb⟩, y⟩ heq
    cases heq
    rfl
  have hcardR : (Fintype.card (Σ d : {d // ¬P d}, O d.val) : ℝ) ≤
      Fintype.card (Σ d, O d) := by exact_mod_cast hcard
  have hQle : idealSiteLogBudget (Fintype.card (Σ d : {d // ¬P d}, O d.val))
      (Fintype.card α) p ≤ Q := by
    dsimp only [Q, idealSiteLogBudget, affineProfileLogBound]
    gcongr
  have hb := idealSiteLogBudget_bounds (Fintype.card (Σ d, O d)) (Fintype.card α) hp
  have hprof := idealSiteProfile_bounds (Σ d : {d // ¬P d}, O d.val)
    (Fintype.card α) δ hδ hp hδp
  exact exists_grouped_site_approximation
    (activeAveragedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets δ)
    (δ⁻¹ ^ Fintype.card (Σ d : {d // ¬P d}, O d.val))
    (affineProductProfileLip (Σ d : {d // ¬P d}, O d.val) δ * (2 : ℝ≥0)^Fintype.card α)
    (activeAveragedIdealSiteFunction_bound h P sets δ hδ)
    (activeAveragedIdealSiteFunction_lipschitz h P sets δ hδ)
    hR hε hb.1 (hRp.trans (Real.exp_le_exp.mpr hb.2.1))
    (hprof.1.trans (Real.exp_le_exp.mpr hQle))
    (hprof.2.trans (Real.exp_le_exp.mpr hQle))
    (hεp.trans (Real.exp_le_exp.mpr hb.2.1))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {D G α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
  (Z : Type*) {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
  (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
  (R : D → ℝ) (hR : ∀ d, 0 < R d)

noncomputable def physicalActiveProfileIdeal (δ : ℝ≥0) : ((Σ d, O d) → ℝ) → ℝ :=
  diagonalDensityTransport (fun o => R o.1.val) (fun o => (hR o.1.val).ne')
    (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ)

theorem physicalActiveProfileIdeal_eq (δ : ℝ≥0) (v : (Σ d, O d) → ℝ) :
    physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v =
      (∏ o : Σ d, O d, R o.1.val)⁻¹ *
        activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
          (fun o => v o / R o.1.val) := by
  rw [physicalActiveProfileIdeal, diagonalDensityTransport_eq,
    abs_of_pos (Finset.prod_pos (fun o _ => hR o.1.val))]

theorem physicalActiveProfileIdeal_measurable (δ : ℝ≥0) :
    Measurable (physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ) :=
  linearDensityPullback_measurable _
    (activeAveragedProfileIdeal_measurable (G := G) (B := B) Z h P sets δ)

theorem physicalActiveProfileIdeal_probability (δ : ℝ≥0) (hδ : 0 < δ) :
    (∀ v, 0 ≤ physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v) ∧
    Integrable (physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ) ∧
    (∫ v, physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v) = 1 := by
  obtain ⟨hb, _, hi, hint⟩ := activeAveragedProfileIdeal_spec (G := G) (B := B) Z h P sets δ hδ
  refine ⟨linearDensityPullback_nonneg _ (fun v => (hb v).1),
    linearDensityPullback_integrable _ hi, ?_⟩
  change (∫ v, linearDensityPullback _ _ v) = 1
  rw [linearDensityPullback_integral, hint]

theorem physicalActiveProfileIdeal_test_integral (δ : ℝ≥0) (f : ((Σ d, O d) → ℝ) → ℝ) :
    (∫ v, physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v * f v) =
      ∫ v, activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ v *
        f (fun o => R o.1.val * v o) :=
  diagonalDensityTransport_test_integral _ _ _ f

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_buffered_active_ideal_site_approximation
    {D G Z α U : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    [PseudoMetricSpace U] {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α)
    (δ : ℝ≥0) (hδ : 0 < δ)
    {R ε p : ℝ} (hR : 0 < R) (hε : 0 < ε) (hp : 0 ≤ p)
    (hRp : R ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p)
    (y : Finset α → U → D → ℝ) (χ : Finset α → U → ℂ) {L C : ℝ≥0}
    (hy : ∀ s, LipschitzWith L (y s)) (hχ : ∀ s, LipschitzWith C (χ s))
    (hχ1 : ∀ s u, ‖χ s u‖ ≤ 1) (hsupport : ∀ s u, χ s u ≠ 0 → ∀ d, |y s u d| ≤ R) :
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) p
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      ∃ (a : (Finset α × D → Fin n) → ℂ) (f : (Finset α × D → Fin n) → Finset α → U → ℂ),
        (∑ k, ‖a k‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8) + Q) ∧
        (∀ k s u, ‖f k s u‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (⟨Real.exp (Fintype.card D + 6 * Q + 12), Real.exp_nonneg _⟩ * L + C) (f k s)) ∧
        ∀ u : Finset α → U,
          ‖(∏ s, χ s (u s)) * (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
              (booleanSiteJets sets (fun s d => y s (u s) d.val)) : ℂ) -
            ∑ k, a k * ∏ s, f k s (u s)‖ ≤ ε := by
  obtain ⟨n, hn, a, f, ha, hf, hLip, herr⟩ :=
    exists_active_ideal_site_approximation (G := G) (Z := Z) (B := B) h P sets δ hδ hR hε hp hRp hεp hδp
  dsimp only
  refine ⟨n, hn, a, bufferedSiteFactor y χ f, ha, ?_, ?_, ?_⟩
  · exact bufferedSiteFactor_bound y χ f hχ1 hf
  · exact bufferedSiteFactor_lipschitz y χ f hy hχ hLip hχ1 hf
  · intro u
    exact bufferedSiteExpansion_error y χ
      (activeAveragedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets δ)
      a f hε.le hχ1 hsupport herr u

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {D G α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
  (Z : Type*) {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
  (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
  (R : D → ℝ) (hR : ∀ d, 0 < R d)

theorem physicalActiveProfileIdeal_bound (δ : ℝ≥0) (hδ : 0 < δ) (v : (Σ d, O d) → ℝ) :
    |physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v| ≤
      (∏ o : Σ d, O d, R o.1.val)⁻¹ * (δ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0) := by
  have hp := (activeAveragedProfileIdeal_spec (G := G) (B := B) Z h P sets δ hδ).1
    (fun o => v o / R o.1.val)
  have hJ : 0 ≤ (∏ o : Σ d, O d, R o.1.val)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg (fun o _ => (hR o.1.val).le))
  rw [physicalActiveProfileIdeal_eq, abs_mul, abs_of_nonneg hJ, abs_of_nonneg hp.1]
  exact mul_le_mul_of_nonneg_left hp.2 hJ

theorem physicalActiveProfileIdeal_lipschitz (δ : ℝ≥0) (hδ : 0 < δ)
    (M : ℝ≥0) (hInv : ∀ d, (R d)⁻¹ ≤ M) :
    LipschitzWith (‖(∏ o : Σ d, O d, R o.1.val)⁻¹‖₊ *
      (affineProductProfileLip (Σ d, O d) δ * M))
      (physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ) := by
  have hs : LipschitzWith M
      (fun v : (Σ d, O d) → ℝ => fun o => v o / R o.1.val) := by
    have hc := coordinateScale_lipschitz (fun o : Σ d, O d => (R o.1.val)⁻¹)
      (fun o => (abs_of_pos (inv_pos.mpr (hR o.1.val))).le.trans (hInv o.1.val))
    simpa only [div_eq_mul_inv, mul_comm] using hc
  have hi := ((activeAveragedProfileIdeal_spec (G := G) (B := B) Z h P sets δ hδ).2.1).comp hs
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [Real.dist_eq, physicalActiveProfileIdeal_eq, ← mul_sub, abs_mul]
  simpa only [Function.comp_def, Real.dist_eq, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
    using mul_le_mul_of_nonneg_left (hi.dist_le_mul v w)
      (abs_nonneg ((∏ o : Σ d, O d, R o.1.val)⁻¹))

theorem physicalActiveProfileIdeal_zero_outside [Fintype Z] {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (δ : ℝ≥0) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (M : ℝ≥0) (hRM : ∀ d, R d ≤ M)
    (v : (Σ d, O d) → ℝ)
    (hv : (M : ℝ) * (partitionedIdealRadius α degree + 1) < ‖v‖) :
    physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ v = 0 := by
  let w : (Σ d, O d) → ℝ := fun o => v o / R o.1.val
  have hrec : (fun o => R o.1.val * w o) = v := by
    funext o
    exact mul_div_cancel₀ (v o) (hR o.1.val).ne'
  have hs := coordinateScale_lipschitz (fun o : Σ d, O d => R o.1.val)
    (fun o => (abs_of_pos (hR o.1.val)).le.trans (hRM o.1.val))
  have hnorm : ‖v‖ ≤ (M : ℝ) * ‖w‖ := by
    have hh := hs.dist_le_mul w 0
    simp only [Pi.zero_apply, mul_zero] at hh
    change dist (fun o => R o.1.val * w o) 0 ≤ (M : ℝ) * dist w 0 at hh
    simpa only [hrec, dist_zero_right] using hh
  have hw : partitionedIdealRadius α degree + 1 < ‖w‖ := by
    apply lt_of_not_ge
    intro hw
    exact (not_lt_of_ge (hnorm.trans (mul_le_mul_of_nonneg_left hw M.coe_nonneg))) hv
  rw [physicalActiveProfileIdeal_eq,
    activeAveragedProfileIdeal_zero_outside Z h P sets hdegree δ hδ hδ1 w hw, mul_zero]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem booleanSiteJets_axis_mul {D α : Type*} [DecidableEq α]
    {O : D → Type*} (sets : ∀ d, O d → Finset α) (R : D → ℝ)
    (x : Finset α → D → ℝ) :
    booleanSiteJets sets (fun s d => R d * x s d) =
      fun o => R o.1 * booleanSiteJets sets x o := by
  funext o
  exact booleanCoefficient_const_mul (sets o.1 o.2) (R o.1) (fun s => x s o.1)

theorem physicalActiveProfileIdeal_normalized_sites
    {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α)
    (R : D → ℝ) (hR : ∀ d, 0 < R d) (δ : ℝ≥0) (x : Finset α → D → ℝ) :
    (∏ o : (Σ d : {d // ¬P d}, O d.val), R o.1.val) *
      physicalActiveProfileIdeal (G := G) (B := B) Z h P sets R hR δ
        (booleanSiteJets sets (fun s d => R d.val * x s d.val)) =
      activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
        (booleanSiteJets sets (fun s d => x s d.val)) := by
  have hJ : 0 < ∏ o : (Σ d : {d // ¬P d}, O d.val), R o.1.val :=
    Finset.prod_pos (fun o _ => hR o.1.val)
  rw [booleanSiteJets_axis_mul, physicalActiveProfileIdeal_eq]
  have hdiv : (fun o : (Σ d : {d // ¬P d}, O d.val) =>
      R o.1.val * booleanSiteJets sets (fun s d => x s d.val) o / R o.1.val) =
      booleanSiteJets sets (fun s d => x s d.val) := by
    funext o
    exact mul_div_cancel_left₀ _ (hR o.1.val).ne'
  rw [hdiv, ← mul_assoc, mul_inv_cancel₀ hJ.ne', one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_masked_active_ideal_site_approximation
    {D G Z α U R₀ : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    [PseudoMetricSpace U] [Fintype R₀]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α) (δ : ℝ≥0) (hδ : 0 < δ)
    {R ε p q : ℝ} (hR : 0 < R) (hε : 0 < ε) (hp : 0 ≤ p)
    (hRp : R ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p)
    (y : Finset α → U → D → ℝ) (χ : Finset α → U → ℂ) {L C : ℝ≥0}
    (hy : ∀ s, LipschitzWith L (y s)) (hχ : ∀ s, LipschitzWith C (χ s))
    (hχ1 : ∀ s u, ‖χ s u‖ ≤ 1) (hsupport : ∀ s u, χ s u ≠ 0 → ∀ d, |y s u d| ≤ R)
    (label : Finset α → U → R₀) (mask : (Finset α → R₀) → ℂ)
    (hresidue : (Fintype.card R₀ : ℝ) ≤ Real.exp q) (hmask : ∀ r, ‖mask r‖ ≤ Real.exp q) :
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) p
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      ∃ (a : (Finset α × D → Fin n) → ℂ) (f : (Finset α × D → Fin n) → Finset α → U → ℂ),
        (∑ r : Finset α → R₀, ∑ k, ‖mask r * a k‖) ≤
          Real.exp (Fintype.card (Finset α) * q + q +
            ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8) + Q)) ∧
        (∀ k s u, ‖f k s u‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (⟨Real.exp (Fintype.card D + 6 * Q + 12), Real.exp_nonneg _⟩ * L + C) (f k s)) ∧
        (∀ r k s u, ‖maskedSiteFactor label r f k s u‖ ≤ 1) ∧
        ∀ u : Finset α → U,
          ‖mask (fun s => label s (u s)) * ((∏ s, χ s (u s)) *
              (activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ
                (booleanSiteJets sets (fun s d => y s (u s) d.val)) : ℂ)) -
            ∑ r : Finset α → R₀, ∑ k, (mask r * a k) * ∏ s, maskedSiteFactor label r f k s (u s)‖ ≤
              Real.exp q * ε := by
  obtain ⟨n, hn, a, f, ha, hf, hLip, herr⟩ :=
    exists_buffered_active_ideal_site_approximation (G := G) (Z := Z) (B := B) h P sets δ hδ
      hR hε hp hRp hεp hδp y χ hy hχ hχ1 hsupport
  dsimp only
  refine ⟨n, hn, a, f, ?_, hf, hLip, ?_, ?_⟩
  · exact maskedSiteExpansion_coefficient_le_exp mask a hresidue hmask ha
  · exact fun r k s u => maskedSiteFactor_bound label r f hf k s u
  · intro u
    exact maskedSiteExpansion_error label mask
      (fun u => (∏ s, χ s (u s)) *
        activeAveragedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets δ (fun s => y s (u s)))
      a f (Real.exp_nonneg q) hmask herr u

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem inverseProduct_norm_le_exp {Q : Type*} [Fintype Q]
    (R : Q → ℝ) (hR : ∀ q, 0 ≤ R q) {p : ℝ}
    (hRi : ∀ q, (R q)⁻¹ ≤ Real.exp p) :
    ‖(∏ q, R q)⁻¹‖ ≤ Real.exp ((Fintype.card Q : ℝ) * p) := by
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Finset.prod_nonneg (fun q _ => hR q))),
    ← Finset.prod_inv_distrib]
  calc
    _ ≤ ∏ _q : Q, Real.exp p :=
      Finset.prod_le_prod₀ (fun q _ => inv_nonneg.mpr (hR q)) (fun q _ => hRi q)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]

theorem diagonalProfileLip_le_exp {Q : Type*} [Fintype Q]
    (R : Q → ℝ) (hR : ∀ q, 0 ≤ R q) {D p e : ℝ} {δ : ℝ≥0}
    (hp : 0 ≤ p) (he : 0 ≤ e)
    (hcard : (Fintype.card Q : ℝ) ≤ D)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ D)
    (hRi : ∀ q, (R q)⁻¹ ≤ Real.exp p) (hδ : (δ : ℝ)⁻¹ ≤ Real.exp e) :
    (‖(∏ q, R q)⁻¹‖₊ *
      (affineProductProfileLip Q δ * NNReal.mk (Real.exp p) (Real.exp_pos p).le) : ℝ≥0) ≤
      Real.exp (D * p + 2 * D + (D + 1) * e + p) := by
  have hJ : ‖(∏ q, R q)⁻¹‖ ≤ Real.exp (D * p) :=
    (inverseProduct_norm_le_exp R hR hRi).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcard hp))
  have hL : (affineProductProfileLip Q δ : ℝ) ≤ Real.exp (2 * D + (D + 1) * e) := by
    apply (affineProductProfileLip_le_exp Q hδ).trans
    apply Real.exp_le_exp.mpr
    unfold affineProfileLogBound
    nlinarith
  simp only [NNReal.coe_mul, NNReal.coe_mk, coe_nnnorm]
  calc
    _ ≤ Real.exp (D * p) * (Real.exp (2 * D + (D + 1) * e) * Real.exp p) := by
      gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem partitionedIdealRadius_add_one_le_exp (α : Type*) [Fintype α] (degree : ℕ) :
    partitionedIdealRadius α degree + 1 ≤
      Real.exp (((degree : ℝ) + 1) * (Fintype.card α : ℝ) + 2) := by
  let n : ℝ := Fintype.card α
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpow : (2 : ℝ) ^ Fintype.card α ≤ Real.exp n := by
    calc
      _ ≤ (Real.exp 1) ^ Fintype.card α := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; simp only [mul_one, n]
  have hbase : n + 1 ≤ Real.exp n := Real.add_one_le_exp n
  have hmain : (2 : ℝ) ^ Fintype.card α * (n + 1) ^ degree ≤
      Real.exp (((degree : ℝ) + 1) * n) := by
    calc
      _ ≤ Real.exp n * (Real.exp n) ^ degree := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hone : 1 ≤ Real.exp (((degree : ℝ) + 1) * n) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc
    _ ≤ 3 * Real.exp (((degree : ℝ) + 1) * n) := by
      unfold partitionedIdealRadius
      change 1 / 4 + 2 ^ Fintype.card α * (n + 1) ^ degree + 1 ≤ _
      linarith
    _ ≤ Real.exp 2 * Real.exp (((degree : ℝ) + 1) * n) :=
      mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_masked_physical_active_ideal_site_approximation
    {D G Z α U R₀ : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    [PseudoMetricSpace U] [Fintype R₀]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α) (δ : ℝ≥0) (hδ : 0 < δ)
    (scale : D → ℝ) (hscale : ∀ d, 0 < scale d)
    {R ε p q : ℝ} (hR : 0 < R) (hε : 0 < ε) (hp : 0 ≤ p)
    (hRp : R ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p)
    (y : Finset α → U → D → ℝ) (χ : Finset α → U → ℂ) {L C : ℝ≥0}
    (hy : ∀ s, LipschitzWith L (y s)) (hχ : ∀ s, LipschitzWith C (χ s))
    (hχ1 : ∀ s u, ‖χ s u‖ ≤ 1) (hsupport : ∀ s u, χ s u ≠ 0 → ∀ d, |y s u d| ≤ R)
    (label : Finset α → U → R₀) (mask : (Finset α → R₀) → ℂ)
    (hresidue : (Fintype.card R₀ : ℝ) ≤ Real.exp q) (hmask : ∀ r, ‖mask r‖ ≤ Real.exp q) :
    let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) p
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * Q + 8) ∧
      (Fintype.card ((Finset α → R₀) × (Finset α × D → Fin n)) : ℝ) ≤
        Real.exp (Fintype.card (Finset α) * q +
          (Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8)) ∧
      ∃ (a : (Finset α × D → Fin n) → ℂ) (f : (Finset α × D → Fin n) → Finset α → U → ℂ),
        (∑ r : Finset α → R₀, ∑ k, ‖mask r * a k‖) ≤
          Real.exp (Fintype.card (Finset α) * q + q +
            ((Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8) + Q)) ∧
        (∀ k s u, ‖f k s u‖ ≤ 1) ∧
        (∀ k s, LipschitzWith (⟨Real.exp (Fintype.card D + 6 * Q + 12), Real.exp_nonneg _⟩ * L + C) (f k s)) ∧
        (∀ r k s u, ‖maskedSiteFactor label r f k s u‖ ≤ 1) ∧
        ∀ u : Finset α → U,
          ‖mask (fun s => label s (u s)) * ((∏ s, χ s (u s)) *
              (((∏ o : (Σ d : {d // ¬P d}, O d.val), scale o.1.val : ℝ) : ℂ) *
                (physicalActiveProfileIdeal (G := G) (B := B) Z h P sets scale hscale δ
                  (booleanSiteJets sets (fun s d => scale d.val * y s (u s) d.val)) : ℂ))) -
            ∑ r : Finset α → R₀, ∑ k, (mask r * a k) * ∏ s, maskedSiteFactor label r f k s (u s)‖ ≤
              Real.exp q * ε ∧
          ‖mask (fun s => label s (u s)) * ((∏ s, χ s (u s)) *
              (physicalActiveProfileIdeal (G := G) (B := B) Z h P sets scale hscale δ
                (booleanSiteJets sets (fun s d => scale d.val * y s (u s) d.val)) : ℂ)) -
            (∑ r : Finset α → R₀, ∑ k, (mask r * a k) * ∏ s, maskedSiteFactor label r f k s (u s)) /
              ((∏ o : (Σ d : {d // ¬P d}, O d.val), scale o.1.val : ℝ) : ℂ)‖ ≤
            (Real.exp q * ε) / (∏ o : (Σ d : {d // ¬P d}, O d.val), scale o.1.val) := by
  obtain ⟨n, hn, a, f, ha, hf, hLip, hmf, herr⟩ :=
    exists_masked_active_ideal_site_approximation (G := G) (Z := Z) (B := B) h P sets δ hδ
      hR hε hp hRp hεp hδp y χ hy hχ hχ1 hsupport label mask hresidue hmask
  let Q := idealSiteLogBudget (Fintype.card (Σ d, O d)) (Fintype.card α) p
  have hcard : (Fintype.card ((Finset α → R₀) × (Finset α × D → Fin n)) : ℝ) ≤
      Real.exp (Fintype.card (Finset α) * q +
        (Fintype.card (Finset α) * Fintype.card D : ℕ) * (4 * Q + 8)) := by
    have hc : (Fintype.card ((Finset α → R₀) × (Finset α × D → Fin n)) : ℝ) =
        (Fintype.card R₀ : ℝ) ^ Fintype.card (Finset α) *
          (n : ℝ) ^ (Fintype.card (Finset α) * Fintype.card D) := by simp
    rw [hc]
    calc
      _ ≤ (Real.exp q) ^ Fintype.card (Finset α) *
          (Real.exp (4 * Q + 8)) ^ (Fintype.card (Finset α) * Fintype.card D) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
  dsimp only
  refine ⟨n, hn, hcard, a, f, ha, hf, hLip, hmf, ?_⟩
  intro u
  have hnrm := physicalActiveProfileIdeal_normalized_sites (G := G) (Z := Z) (B := B)
    h P sets scale hscale δ (fun s => y s (u s))
  have hc := congrArg Complex.ofReal hnrm
  simp only [Complex.ofReal_mul] at hc
  have htarget :
      ‖mask (fun s => label s (u s)) * ((∏ s, χ s (u s)) *
          (((∏ o : (Σ d : {d // ¬P d}, O d.val), scale o.1.val : ℝ) : ℂ) *
            (physicalActiveProfileIdeal (G := G) (B := B) Z h P sets scale hscale δ
              (booleanSiteJets sets (fun s d => scale d.val * y s (u s) d.val)) : ℂ))) -
        ∑ r : Finset α → R₀, ∑ k, (mask r * a k) * ∏ s, maskedSiteFactor label r f k s (u s)‖ ≤
        Real.exp q * ε := by
    rw [hc]
    exact herr u
  refine ⟨htarget, ?_⟩
  let J : ℝ := ∏ o : (Σ d : {d // ¬P d}, O d.val), scale o.1.val
  let z : ℂ := mask (fun s => label s (u s)) * ((∏ s, χ s (u s)) *
    (physicalActiveProfileIdeal (G := G) (B := B) Z h P sets scale hscale δ
      (booleanSiteJets sets (fun s d => scale d.val * y s (u s) d.val)) : ℂ))
  let F : ℂ := ∑ r : Finset α → R₀, ∑ k, (mask r * a k) * ∏ s, maskedSiteFactor label r f k s (u s)
  have hJ : 0 < J := Finset.prod_pos (fun o _ => hscale o.1.val)
  have hJC : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
  have hmult : ‖(J : ℂ) * z - F‖ ≤ Real.exp q * ε := by
    convert htarget using 1
    congr 1
    dsimp only [J, z, F]
    ring
  change ‖z - F / (J : ℂ)‖ ≤ (Real.exp q * ε) / J
  calc
    _ = ‖((J : ℂ) * z - F) / (J : ℂ)‖ := by
      congr 1
      field_simp [hJC]
    _ = ‖(J : ℂ) * z - F‖ / J := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hJ]
    _ ≤ _ := div_le_div_of_nonneg_right hmult hJ.le

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SelectedCenteredJointSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem selectedJointFiniteLaw_support {B K I : Type*} [Fintype K] [Fintype I]
    (A : Finset B) (hA : A.Nonempty)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (D : B → (K × I → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
    (hD : 0 < selectedJointDensityMass A modulus T W D)
    (z : A × rectangularWeightIndices 0 W 1)
    (hz : 0 < (selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).weight z) :
    columnResiduePattern modulus z.2.val ∈ T ∧ 0 < D z.1.val z.2.val := by
  rw [selectedJointFiniteLaw_weight] at hz
  constructor
  · by_contra h
    rw [selectedResidueSmoothPMF_toReal, selectedResidueSmoothWeight, ite_eq_right h] at hz
    simp only [zero_div, mul_zero, zero_mul] at hz
    exact (lt_irrefl 0) hz
  · apply lt_of_le_of_ne (hD0 _ _)
    intro he
    rw [← he] at hz
    simp only [mul_zero, zero_div] at hz
    exact (lt_irrefl 0) hz

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped Classical

theorem selectedCenteredJointFiniteLaw_ae_support
    {C B K I : Type*} [MeasurableSpace C] [Fintype K] [Fintype I]
    (μ : Measure C) (A : Finset B) (hA : A.Nonempty)
    (modulus : I → ℕ) (cells : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells W z)
    (D : C → B → (K × I → ℤ) → ℝ)
    (hD0 : ∀ c a z, 0 ≤ D c a z)
    (hD : ∀ c, 0 < selectedJointDensityMass A modulus cells W (D c))
    [MeasurableSpace (A × rectangularWeightIndices 0 W 1)]
    [MeasurableSingletonClass (A × rectangularWeightIndices 0 W 1)]
    (hweight : ∀ z, Measurable (fun c =>
      (selectedJointFiniteLaw A hA modulus cells W hW hZ (D c) (hD0 c) (hD c)).weight z)) :
    ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ
      (fun c => selectedJointFiniteLaw A hA modulus cells W hW hZ (D c) (hD0 c) (hD c)),
      columnResiduePattern modulus z.2.2.val ∈ cells ∧
      0 < D z.1 z.2.1.val z.2.2.val := by
  apply (centeredFiniteProbabilityMeasure_ae_positive_weight μ
    (fun c => selectedJointFiniteLaw A hA modulus cells W hW hZ (D c) (hD0 c) (hD c))
    hweight).mono
  intro z hz
  exact selectedJointFiniteLaw_support A hA modulus cells W hW hZ
    (D z.1) (hD0 z.1) (hD z.1) z.2 hz

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedJointLifts
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G V : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

theorem translatedSelectedPhysicalDensity_lifts
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (p : ∀ j, VectorPolynomial V ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : V → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) (c : ∀ j, U j)
    (hc : center = -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
      (constantCoefficientArray U (fun s => c s.1))))
    (z : Option (LayerSamplerVariables G I n B) × V → ℤ)
    (hz : translatedSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ center p hm z ≠ 0) :
    HasQuarterAffinePolynomialLifts p (fun j => (c j).val) (fun k v => (z (k,v) : ℝ))
      (layerSamplerBox B U b (selectedLayerSamplerScale B U b R σ hR hσ L₀)) := by
  apply allocatedAffineDensity_quarter_lifts B U b hb o hR hσ
    (selectedLayerSamplerScale B U b R σ hR hσ L₀) p hm c hσ1 C hC hchart hsmall hp
  change selectedCoefficientDensity B U b hb o R σ hR hσ L₀
    (centeredAffineCoefficientTorus U p hm c (fun k v => (z (k,v) : ℝ))) ≠ 0
  rw [centeredAffineCoefficientTorus_eq_subtractive, ← hc]
  exact hz

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)

noncomputable def jointSelectedPhysicalDensity
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) (a : X → ℤ) :
    (Option (LayerSamplerVariables G I n B) × X → ℤ) → ℝ :=
  translatedSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ (coefficientConstantCenter U center)
    (fun j => translate (fun i => (a i : ℝ)) (p j))
    (fun j => coefficients_translate_mem (U j) (fun i => (a i : ℝ)) (p j) (hm j))

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

omit [Fintype X] in
theorem jointSelectedPhysicalDensity_nonneg
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) (a : X → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    0 ≤ jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm center a z :=
  translatedSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ _ _ _ _

theorem exists_selectedJointFiniteLaw_lifts
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (A : Finset (X → ℤ)) (hA : A.Nonempty)
    (modulus : X → ℕ) (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X modulus))
    (W : Option (LayerSamplerVariables G I n B) × X → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (hD : 0 < selectedJointDensityMass A modulus T W
      (jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm center)) :
    ∃ c : ∀ j, U j, coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))) ∧
      ∀ z : A × rectangularWeightIndices 0 W 1,
        0 < (selectedJointFiniteLaw A hA modulus T W hW hZ
          (jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm center)
          (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ p hm center) hD).weight z →
        HasQuarterAffinePolynomialLifts p (fun j => (c j).val)
          (fun k i => (jointIntegerFrame (z.1.val,z.2.val) k i : ℝ))
          (layerSamplerBox B U b (selectedLayerSamplerScale B U b R σ hR hσ L₀)) := by
  obtain ⟨c, hc⟩ := exists_subtractive_constant_center U center
  refine ⟨c, hc, ?_⟩
  intro z hz
  have hd := (selectedJointFiniteLaw_support A hA modulus T W hW hZ
    (jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm center)
    (jointSelectedPhysicalDensity_nonneg B U b hb o R σ hR hσ L₀ p hm center) hD z hz).2
  apply HasQuarterAffinePolynomialLifts.joint_frame z.1.val z.2.val
  exact translatedSelectedPhysicalDensity_lifts B U b hb o R σ hR hσ L₀ hσ1 C hC hchart hsmall
    (fun j => translate (fun i => (z.1.val i : ℝ)) (p j))
    (fun j => degreeLE_translate (1 : X → ℕ) (fun _ => by norm_num) _ (p j) (hp j))
    (fun j => coefficients_translate_mem (U j) (fun i => (z.1.val i : ℝ)) (p j) (hm j))
    (coefficientConstantCenter U center) c hc z.2.val hd.ne'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.JointDensityConstantSubtraction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule

theorem translate_subtractConstant {X R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (h : X → R) (c : V)
    (p : VectorPolynomial X R V) :
    translate h (subtractConstant c p) = subtractConstant c (translate h p) := by
  exact substitute_subtractConstant (fun i => MvPolynomial.X i + MvPolynomial.C (h i)) c p

variable {m : ℕ} {G X : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)

theorem allocatedJointDensity_subtractConstant
    (S : LayerSamplerScale (G := G) B U b R σ)
    (hS : S = selectedLayerSamplerScale B U b R σ hR hσ L₀)
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U)
    (c : ∀ j, U j)
    (hc : coefficientConstantCenter U center =
      -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
        (constantCoefficientArray U (fun s => c s.1))))
    (a : X → ℤ) (z : Option (LayerSamplerVariables G I n B) × X → ℤ) :
    allocatedCoefficientDensity B U b hb o hR hσ S
      (affineSampleCoefficientTorus U
        (fun j => translate (fun t => (a t : ℝ)) (subtractConstant (c j).val (p j)))
        (fun j => coefficients_translate_mem (U j) (fun t => (a t : ℝ))
          (subtractConstant (c j).val (p j))
          (coefficients_subtractConstant_mem (U j) (c j) (p j) (hm j)))
        (fun k t => (z (k, t) : ℝ))) =
      jointSelectedPhysicalDensity B U b hb o R σ hR hσ L₀ p hm center a z := by
  subst S
  simpa only [selectedPhysicalDensity, selectedCoefficientDensity,
    jointSelectedPhysicalDensity, hc, translate_subtractConstant] using
    selectedPhysicalDensity_subtractConstant B U b hb o R σ hR hσ L₀
      (fun j => translate (fun t => (a t : ℝ)) (p j))
      (fun j => coefficients_translate_mem (U j) (fun t => (a t : ℝ)) (p j) (hm j)) c z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.IdealSiteBoxRadius
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def idealSiteBoxRadius (α : Type*) [Fintype α] (degree : ℕ) : ℝ :=
  (2 : ℝ) ^ Fintype.card α * (partitionedIdealRadius α degree + 1)

theorem idealSiteBoxRadius_pos (α : Type*) [Fintype α] (degree : ℕ) :
    0 < idealSiteBoxRadius α degree := by
  have h := partitionedIdealRadius_nonneg α degree
  unfold idealSiteBoxRadius
  positivity

theorem idealSiteBoxRadius_buffer_le_exp (α : Type*) [Fintype α] (degree : ℕ) :
    2 * idealSiteBoxRadius α degree ≤
      Real.exp (((degree : ℝ) + 2) * Fintype.card α + 3) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp : (2 : ℝ) ^ Fintype.card α ≤ Real.exp (Fintype.card α : ℝ) := by
    calc
      _ ≤ (Real.exp 1) ^ Fintype.card α := pow_le_pow_left₀ (by norm_num) htwo _
      _ = _ := by rw [← Real.exp_nat_mul]; simp only [mul_one]
  unfold idealSiteBoxRadius
  calc
    _ ≤ Real.exp 1 * (Real.exp (Fintype.card α : ℝ) *
        Real.exp (((degree : ℝ) + 1) * Fintype.card α + 2)) := by
      have hr0 : 0 ≤ partitionedIdealRadius α degree + 1 := by
        have h := partitionedIdealRadius_nonneg α degree
        linarith
      exact mul_le_mul htwo
        (mul_le_mul hp (partitionedIdealRadius_add_one_le_exp α degree) hr0 (Real.exp_pos _).le)
        (mul_nonneg (by positivity) hr0) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.UnconditionedJointReferenceSupport
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

variable {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]

theorem selectedJointReference_trimmed_site_mem
    (root : K → ℤ) (N margin : I → ℕ) (hmargin : ∀ i, 2 * margin i < N i)
    (W : Option K × I → ℝ)
    (hwidth : ∀ i, physicalSiteWidth root W i ≤ (margin i : ℝ))
    (z : trimmedIntegerBox N margin × rectangularWeightIndices 0 W 1) :
    jointIntegerPhysicalSite root (z.1.val, z.2.val) ∈ integerBox N :=
  jointIntegerPhysicalSite_mem_box root N margin (fun i => (hmargin i).le) W hwidth z

theorem selectedJointReference_trimmed_domination
    (root : K → ℤ) (N margin : I → ℕ) (hmargin : ∀ i, 2 * margin i < N i)
    (hloss : (∑ i, 2 * (margin i : ℝ) / N i) ≤ 1 / 2)
    (modulus : I → ℕ) (T : Finset (ColumnResiduePattern (Option K) I modulus))
    (W : Option K × I → ℝ) (hW : ∀ z, 0 < W z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
    (hwidth : ∀ i, physicalSiteWidth root W i ≤ (margin i : ℝ))
    (f : (I → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, 0 ≤ f x) :
    (selectedJointReference (trimmedIntegerBox N margin)
      (trimmedIntegerBox_nonempty N margin hmargin) modulus T W hW hZ).mean
      (fun z => f (jointIntegerPhysicalSite root (z.1.val, z.2.val))) ≤
        2 * (𝔼 x ∈ integerBox N, f x) := by
  rw [selectedJointReference, FiniteProbabilityWeights.mean_prod]
  simp only [jointIntegerPhysicalSite]
  have he (a : I → ℤ) := selectedResidueFiniteLaw_mean modulus T W hW hZ
    (fun z => f (a + integerPhysicalSite root z))
  simp_rw [he]
  rw [FiniteProbabilityWeights.uniformFinset_mean (trimmedIntegerBox N margin)
    (trimmedIntegerBox_nonempty N margin hmargin)
    (fun a => ∑' z, (selectedResidueSmoothPMF modulus T W hW hZ z).toReal *
      f (a + integerPhysicalSite root z))]
  exact selectedResidue_trimmed_reference_le root N margin hmargin hloss
    modulus T W hW hZ hwidth f hf

end Erdos3.BooleanCubeKernel

end

end OAI
end

