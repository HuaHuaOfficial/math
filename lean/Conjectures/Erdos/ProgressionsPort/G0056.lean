import Conjectures.Erdos.ProgressionsPort.G0052
import Conjectures.Erdos.ProgressionsPort.G0053

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Fourier.EuclideanCoefficientTorus
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {K : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

abbrev EuclideanCoefficientLayers :=
  ∀ j : Fin m, BoundedCoefficientExponent K (j.val + 1) →
    euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup

instance euclideanCoefficientLayers_borel [Fintype K] :
    BorelSpace (EuclideanCoefficientLayers (K := K) U) := by
  let : ∀ j, BorelSpace (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) :=
    fun _ => QuotientAddGroup.borelSpace
  let : ∀ j, BorelSpace (BoundedCoefficientExponent K (j.val + 1) → euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) :=
    fun _ => Pi.borelSpace
  exact Pi.borelSpace

noncomputable def euclideanCoefficientEquiv :
    CoefficientTorus (K := K) U ≃+ EuclideanCoefficientLayers (K := K) U where
  toFun x j d := (euclideanSubspaceTorusEquiv (U j)).symm
    (coefficientCoordinateEquiv U x ⟨j, d⟩)
  invFun y := (coefficientCoordinateEquiv U).symm
    (fun s => euclideanSubspaceTorusEquiv (U s.1) (y s.1 s.2))
  left_inv x := by
    apply (coefficientCoordinateEquiv U).injective
    rw [AddEquiv.apply_symm_apply]
    funext s
    exact (euclideanSubspaceTorusEquiv (U s.1)).apply_symm_apply _
  right_inv y := by
    funext j d
    dsimp only
    rw [AddEquiv.apply_symm_apply]
    exact (euclideanSubspaceTorusEquiv (U j)).symm_apply_apply _
  map_add' x y := by
    funext j d
    simp only [map_add, Pi.add_apply]

theorem euclideanCoefficientEquiv_apply (x : CoefficientTorus (K := K) U)
    (j : Fin m) (d : BoundedCoefficientExponent K (j.val + 1)) :
    euclideanCoefficientEquiv U x j d = (euclideanSubspaceTorusEquiv (U j)).symm
      (coefficientCoordinateTorus U x ⟨j, d⟩) := rfl

theorem euclideanCoefficientEquiv_continuous [Fintype K] :
    Continuous (euclideanCoefficientEquiv (K := K) U) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro d
  exact (euclideanSubspaceTorusEquiv_symm_continuous (U j)).comp
    ((continuous_apply ⟨j, d⟩).comp (coefficientCoordinateTorus_continuous U))

noncomputable def euclideanCoefficientHomeomorph [Fintype K]
    [CompactSpace (CoefficientTorus (K := K) U)] :
    CoefficientTorus (K := K) U ≃ₜ EuclideanCoefficientLayers (K := K) U := by
  exact Continuous.homeoOfEquivCompactToT2
    (f := (euclideanCoefficientEquiv U).toEquiv) (euclideanCoefficientEquiv_continuous U)

noncomputable def euclideanCoefficientMeasurableEquiv [Fintype K]
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)] :
    CoefficientTorus (K := K) U ≃ᵐ EuclideanCoefficientLayers (K := K) U :=
  (euclideanCoefficientHomeomorph U).toMeasurableEquiv

theorem euclideanCoefficient_measurePreserving [Fintype K]
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)] :
    MeasurePreserving (euclideanCoefficientEquiv U) μ
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j))) := by
  let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j))
  let : CompactSpace (EuclideanCoefficientLayers (K := K) U) := by
    have hc := isCompact_univ.image (euclideanCoefficientEquiv_continuous (K := K) U)
    rw [Set.image_univ, Set.range_eq_univ.mpr (euclideanCoefficientEquiv U).surjective] at hc
    exact ⟨hc⟩
  let : ∀ j, IsProbabilityMeasure
      (Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j)) :=
    fun j => Measure.pi.instIsProbabilityMeasure _
  let : IsProbabilityMeasure ξ := Measure.pi.instIsProbabilityMeasure _
  let : IsFiniteMeasure ξ := ⟨by simp [measure_univ]⟩
  let : ∀ j, (Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j)).IsAddLeftInvariant :=
    fun j => Measure.pi.isAddLeftInvariant _
  let : ξ.IsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
  let : μ.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := μ) Set.univ isCompact_univ (by simp) }
  let : ξ.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := ⟨fun _ _ => measure_lt_top ξ _⟩
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := ξ) Set.univ isCompact_univ (by simp) }
  exact AddMonoidHom.measurePreserving
    (f := (euclideanCoefficientEquiv U).toAddMonoidHom)
    (euclideanCoefficientEquiv_continuous U) (euclideanCoefficientEquiv U).surjective (by simp)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.FourierLawTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

structure IntegerFourierAxis where
  Source : Type
  Coordinate : Type
  [sourceFinite : Fintype Source]
  [coordinateFinite : Fintype Coordinate]
  scale : ℕ
  [scaleNeZero : NeZero scale]
  radius : ℕ
  period : ℕ
  [periodNeZero : NeZero period]
  scale_le_period : scale ≤ period
  law : FiniteProbabilityWeights Source
  image : (Coordinate → ℤ) → Source → Coordinate → ℤ
  countConstant : ℝ
  countExponent : ℕ
  coefficientCap : ℝ
  denominatorBound : ℝ → ℝ
  residualBound : ℝ → ℝ
  approximation : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ S : Finset (Coordinate → Fin period),
      (S.card : ℝ) ≤ countConstant / ε ^ countExponent ∧
      (∀ center, (∑ k, ‖integerGridCoefficient law (image center) period k‖) ≤
        coefficientCap) ∧
      (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ denominatorBound ε ∧
        ∃ (a : Coordinate → ℤ) (ξ : Coordinate → ℝ),
          (∀ j, |ξ j| ≤ residualBound ε) ∧
          ∀ j, ((k j).val : ℝ) / period = (a j : ℝ) / d + ξ j / scale) ∧
      ∀ center z, centeredFundamentalBox radius scale center z →
        ‖(((scale : ℝ) ^ Fintype.card Coordinate * finiteImageMass law (image center) z : ℝ) : ℂ) -
          integerGridApproximation law (image center) scale period S z‖ ≤ ε

attribute [local instance] IntegerFourierAxis.sourceFinite IntegerFourierAxis.coordinateFinite
  IntegerFourierAxis.scaleNeZero IntegerFourierAxis.periodNeZero

namespace IntegerFourierAxis

noncomputable def ofEstimate {X J : Type} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (Y : (J → ℤ) → X → J → ℤ) (K Q M : ℕ) [NeZero K] [NeZero M]
    (hKM : K ≤ M)
    (countConstant : ℝ) (countExponent : ℕ) (coefficientCap : ℝ)
    (denominatorBound residualBound : ℝ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ S : Finset (J → Fin M),
        (S.card : ℝ) ≤ countConstant / ε ^ countExponent ∧
        (∀ center, (∑ k, ‖integerGridCoefficient p (Y center) M k‖) ≤ coefficientCap) ∧
        (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ denominatorBound ε ∧
          ∃ (a : J → ℤ) (ξ : J → ℝ), (∀ j, |ξ j| ≤ residualBound ε) ∧
            ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / d + ξ j / K) ∧
        ∀ center z, centeredFundamentalBox Q K center z →
          ‖(((K : ℝ) ^ Fintype.card J * finiteImageMass p (Y center) z : ℝ) : ℂ) -
            integerGridApproximation p (Y center) K M S z‖ ≤ ε) : IntegerFourierAxis :=
  { Source := X, Coordinate := J, scale := K, radius := Q, period := M,
    scale_le_period := hKM, law := p, image := Y,
    countConstant := countConstant, countExponent := countExponent, coefficientCap := coefficientCap,
    denominatorBound := denominatorBound, residualBound := residualBound, approximation := h }

end IntegerFourierAxis

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerGridCoefficient_norm_le_one {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M : ℕ) [NeZero M] (k : J → Fin M) :
    ‖integerGridCoefficient p Y M k‖ ≤ 1 := by
  exact (p.norm_complexMean_le_mean_norm _).trans_eq (by
    simp only [rectangularGridCharacter_norm, p.mean_const])

theorem integerGridCoefficient_full_cap {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (M B : ℕ) [NeZero M] (hMB : M ≤ B) :
    (∑ k, ‖integerGridCoefficient p Y M k‖) ≤ (B : ℝ) ^ Fintype.card J := by
  calc
    _ ≤ ∑ _k : J → Fin M, (1 : ℝ) :=
      Finset.sum_le_sum (fun k _ => integerGridCoefficient_norm_le_one p Y M k)
    _ = (M : ℝ) ^ Fintype.card J := by simp
    _ ≤ (B : ℝ) ^ Fintype.card J := by exact_mod_cast Nat.pow_le_pow_left hMB (Fintype.card J)

theorem short_side_scale_bound {K L T p : ℕ} {E : ℝ} (hE : 0 ≤ E) (hL : L ≤ T)
    (hpower : (K : ℝ) ≤ E * (L : ℝ) ^ p) : K ≤ ⌈E * (T : ℝ) ^ p⌉₊ := by
  have hp : (L : ℝ) ^ p ≤ (T : ℝ) ^ p := by exact_mod_cast Nat.pow_le_pow_left hL p
  have he := hpower.trans (mul_le_mul_of_nonneg_left hp hE)
  exact_mod_cast he.trans (Nat.le_ceil _)

noncomputable def boundedIntegerFourierAxis {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : (J → ℤ) → X → J → ℤ) (K Q B : ℕ) [NeZero K]
    (hB : (2 * Q + 1) * K ≤ B)
    (hY : ∀ center x, p.weight x ≠ 0 → ∀ j, |(Y center x j : ℝ) - center j| ≤ (Q : ℝ) * K) :
    IntegerFourierAxis := by
  letI : DecidableEq J := Classical.decEq J
  let M := (2 * Q + 1) * K
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  exact {
    Source := X
    Coordinate := J
    scale := K
    radius := Q
    period := M
    scale_le_period := Nat.le_mul_of_pos_left K (by omega)
    law := p
    image := Y
    countConstant := (B : ℝ) ^ Fintype.card J
    countExponent := 0
    coefficientCap := (B : ℝ) ^ Fintype.card J
    denominatorBound := fun _ => B
    residualBound := fun _ => 0
    approximation := by
      intro ε hε _hε1
      refine ⟨Finset.univ, ?_, ?_, ?_, ?_⟩
      · simp only [pow_zero, div_one, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        exact_mod_cast Nat.pow_le_pow_left hB (Fintype.card J)
      · intro center
        exact integerGridCoefficient_full_cap p (Y center) M B hB
      · intro k _
        refine ⟨M, Nat.mul_pos (by omega) hK, by exact_mod_cast hB,
          (fun j => (k j).val), (fun _ => 0), (fun _ => by norm_num), ?_⟩
        intro j
        simp only [M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
          Int.cast_natCast, zero_div, add_zero]
      · intro center z hz
        have he := integerGridDensity_fourier p (Y center) K M z
        rw [integerGridDensity_eq_imageMass_on_centered_box p (Y center) center z
          hK le_rfl (hY center) hz] at he
        change (((K : ℝ) ^ Fintype.card J * finiteImageMass p (Y center) z : ℝ) : ℂ) =
          integerGridApproximation p (Y center) K M Finset.univ z at he
        rw [he, sub_self, norm_zero]
        exact hε.le }

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

structure IntegerFourierBudget where
  radius : ℕ
  countConstant : ℝ
  countExponent : ℕ
  coefficientCap : ℝ
  denominatorBound : ℝ → ℝ
  residualBound : ℝ → ℝ

def IntegerFourierBudget.Controls (B : IntegerFourierBudget)
    {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (Y : (J → ℤ) → X → J → ℤ)
    (K M : ℕ) [NeZero M] : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ S : Finset (J → Fin M),
      (S.card : ℝ) ≤ B.countConstant / ε ^ B.countExponent ∧
      (∀ center, (∑ k, ‖integerGridCoefficient p (Y center) M k‖) ≤ B.coefficientCap) ∧
      (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ B.denominatorBound ε ∧
        ∃ (a : J → ℤ) (ξ : J → ℝ), (∀ j, |ξ j| ≤ B.residualBound ε) ∧
          ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / d + ξ j / K) ∧
      ∀ center z, centeredFundamentalBox B.radius K center z →
        ‖(((K : ℝ) ^ Fintype.card J * finiteImageMass p (Y center) z : ℝ) : ℂ) -
          integerGridApproximation p (Y center) K M S z‖ ≤ ε

namespace IntegerFourierAxis

attribute [local instance] sourceFinite coordinateFinite scaleNeZero periodNeZero

def budget (a : IntegerFourierAxis) : IntegerFourierBudget where
  radius := a.radius
  countConstant := a.countConstant
  countExponent := a.countExponent
  coefficientCap := a.coefficientCap
  denominatorBound := a.denominatorBound
  residualBound := a.residualBound

theorem budget_controls (a : IntegerFourierAxis) :
    a.budget.Controls a.law a.image a.scale a.period := a.approximation

end IntegerFourierAxis

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def weightedSliceFourierAxis {b n q K : ℕ} [NeZero b] [NeZero K]
    (s : Fin b → Fin (n + 1) → NormalizedScalarCubeSource (Fin q)) (root : Fin b → Fin (n + 1) → ℤ)
    (A W T : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (M : ℕ)
    (hM : ∀ a j, (s a j).modulusBound ≤ M) (hW : ∀ a j, (s a j).weightBound ≤ W)
    (hT : ∀ a j, (s a j).weightLipschitz ≤ T) {O F D E : ℝ}
    (hO : 0 ≤ O) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hroot : ∀ a j, |(root a j : ℝ)| ≤ O * (s a j).length)
    (hupper : ∀ a, (∏ j, ((s a j).length : ℝ)) ≤ F * K)
    (hlower : ∀ a, (K : ℝ) ≤ D * ∏ j, ((s a j).length : ℝ))
    (p : ℕ) (hpower : ∀ a j, (K : ℝ) ≤ E * ((s a j).length : ℝ) ^ p)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card (p * J.card) ≤ b) : IntegerFourierAxis := by
  let U := affinePrimitiveEnvelope (Fin q) A W T M 1
  let Q := affineTorusRadius (Fintype.card (Fin q)) (n + 1) (Fintype.card (Fin b)) (O + 1) F
  let R := affineTorusFactor (Fintype.card (Fin q)) (n + 1) (Fintype.card (Fin b)) (O + 1) F
  let ζ := fun ε => uniformBlockRetainedBias n J.card (p * J.card) U ((R : ℝ) * D)
    (((R : ℝ) * E) ^ J.card) ε
  refine IntegerFourierAxis.ofEstimate (weightedSliceIntegerSource s root)
    (weightedSliceIntegerSum s root J) K Q (R * K)
    (Nat.le_mul_of_pos_left K (affineTorusFactor_pos _ _ _ _ _))
    (uniformSpectrumSizeConstant n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card))
    (max (majorArcSpectrumExponent n J.card) (majorArcLengthExponent n * (p * J.card)))
    (uniformSpectrumAbsoluteCap n J.card (p * J.card) U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card))
    (fun ε => uniformCharacterDenominatorBound n J.card (p * J.card) U
      ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) (ζ ε))
    (fun ε => 2 * majorArcCoverConstant n J.card U ((R : ℝ) * D) /
      (ζ ε) ^ majorArcCoverExponent n J.card) ?_
  intro ε hε hε1
  have he := weightedSlice_geometric_approximation s root A W T hA M
    hM hW hT hO hD hE hε hε1 hroot hupper hlower p hpower J hJ hB
  dsimp only at he
  obtain ⟨S, hS, hcap, hchar, happ⟩ := he
  refine ⟨S, hS, ?_, ?_, ?_⟩
  · intro center
    apply le_trans ?_ (hcap center)
    apply le_of_eq
    apply Finset.sum_congr
    · ext k
      simp only [Finset.mem_univ]
    · intro k _
      rfl
  · intro k hk
    obtain ⟨d, hd, hdb, a, ξ, hξ, heq⟩ := hchar k hk
    refine ⟨d, hd, hdb, a, ξ, hξ, ?_⟩
    intro j
    simpa only [Nat.cast_mul]
      using heq j
  · intro center z hz
    simpa only [R, integerGridApproximation, Fintype.card_coe] using happ center z hz

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def largeScaleFourierAxis {X J : Type} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (Y : (J → ℤ) → X → J → ℤ)
    (K Q Kmax : ℕ) [NeZero K] (Ccount Ccap : ℝ) (exponent : ℕ)
    (denom residual : ℝ → ℝ)
    (hsupport : ∀ center x, p.weight x ≠ 0 → ∀ j, |(Y center x j : ℝ) - center j| ≤ (Q : ℝ) * K)
    (hlarge : Kmax < K → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ S : Finset (J → Fin ((2 * Q + 1) * K)),
        (S.card : ℝ) ≤ Ccount / ε ^ exponent ∧
        (∀ center, (∑ k, ‖integerGridCoefficient p (Y center) ((2 * Q + 1) * K) k‖) ≤ Ccap) ∧
        (∀ k ∈ S, ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ denom ε ∧
          ∃ (a : J → ℤ) (ξ : J → ℝ), (∀ j, |ξ j| ≤ residual ε) ∧
            ∀ j, ((k j).val : ℝ) / ((2 * Q + 1) * K : ℕ) = (a j : ℝ) / d + ξ j / K) ∧
        ∀ center z, centeredFundamentalBox Q K center z →
          ‖(((K : ℝ) ^ Fintype.card J * finiteImageMass p (Y center) z : ℝ) : ℂ) -
            integerGridApproximation p (Y center) K ((2 * Q + 1) * K) S z‖ ≤ ε) : IntegerFourierAxis := by
  let R := 2 * Q + 1
  let Cshort : ℝ := ((R * Kmax : ℕ) : ℝ) ^ Fintype.card J
  refine IntegerFourierAxis.ofEstimate p Y K Q (R * K) (Nat.le_mul_of_pos_left K (by omega))
    (max Ccount Cshort) exponent (max Ccap Cshort)
    (fun ε => max (denom ε) (R * Kmax : ℕ)) (fun ε => max (residual ε) 0) ?_
  intro ε hε hε1
  by_cases hK : Kmax < K
  · obtain ⟨S, hS, hcap, hchar, happ⟩ := hlarge hK ε hε hε1
    refine ⟨S, hS.trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hε.le _)),
      (fun center => (hcap center).trans (le_max_left _ _)), ?_, happ⟩
    intro k hk
    obtain ⟨d, hd, hdb, a, ξ, hξ, heq⟩ := hchar k hk
    exact ⟨d, hd, hdb.trans (le_max_left _ _), a, ξ, (fun j => (hξ j).trans (le_max_left _ _)), heq⟩
  · have hbound : K ≤ Kmax := Nat.le_of_not_gt hK
    have hperiod : R * K ≤ R * Kmax := Nat.mul_le_mul_left R hbound
    have hcard : ((Finset.univ : Finset (J → Fin (R * K))).card : ℝ) ≤ Cshort := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Cshort]
      exact_mod_cast Nat.pow_le_pow_left hperiod (Fintype.card J)
    refine ⟨Finset.univ, ?_, ?_, ?_, ?_⟩
    · apply (le_div_iff₀ (pow_pos hε exponent)).mpr
      calc
        _ ≤ ((Finset.univ : Finset (J → Fin (R * K))).card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) (Nat.cast_nonneg _)
        _ = _ := mul_one _
        _ ≤ max Ccount Cshort := hcard.trans (le_max_right _ _)
    · intro center
      exact (integerGridCoefficient_full_cap p (Y center) (R * K) (R * Kmax) hperiod).trans (le_max_right _ _)
    · intro k _
      refine ⟨R * K, Nat.mul_pos (by omega) (NeZero.pos K),
        (by exact_mod_cast hperiod : ((R * K : ℕ) : ℝ) ≤ ((R * Kmax : ℕ) : ℝ)).trans (le_max_right _ _),
        (fun j => (k j).val), (fun _ => 0), (fun _ => ?_), ?_⟩
      · simpa only [abs_zero] using (le_max_right (residual ε) 0)
      · intro j
        simp only [Int.cast_natCast, zero_div, add_zero]
    · intro center z hz
      have he := integerGridDensity_fourier p (Y center) K (R * K) z
      rw [integerGridDensity_eq_imageMass_on_centered_box p (Y center) center z
        (NeZero.pos K) le_rfl (hsupport center) hz] at he
      change (((K : ℝ) ^ Fintype.card J * finiteImageMass p (Y center) z : ℝ) : ℂ) =
        integerGridApproximation p (Y center) K (R * K) Finset.univ z at he
      rw [he, sub_self, norm_zero]
      exact hε.le

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def boundedCubeSliceFourierAxis {b g q K : ℕ} {C : Type} [Fintype C] [NeZero K]
    (s : Fin b → Fin g → FiniteCubeSlice q) (w : CubeSliceBlockDomain s C → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (coeff : C → Fin b → ℤ) (H : Fin b → ℝ)
    {O F : ℝ} (hO : 0 ≤ O) (hcoeff : ∀ c a, |(coeff c a : ℝ)| ≤ H a)
    (hroot : ∀ a j, |((s a j).root : ℝ)| ≤ O * (s a j).length)
    (hvolume : ∀ a, H a * ∏ j, ((s a j).length : ℝ) ≤ F * K)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ g)
    (Kmax : ℕ) (hKmax : K ≤ Kmax) : IntegerFourierAxis := by
  let Q := ⌈blockJetScaleBound q g b ((O + 1) ^ g * F)⌉₊
  refine boundedIntegerFourierAxis (cubeSliceBlockWeights s w hw hmass) (cubeSliceBlockSum s coeff J)
    K Q ((2 * Q + 1) * Kmax) (Nat.mul_le_mul_left _ hKmax) ?_
  intro center x _ S
  exact (cubeSliceBlockSum_scale_bound s coeff H hO hcoeff hroot hvolume J hJ center x S).trans
    (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg K))

noncomputable def shortCubeSliceFourierAxis {b g q K : ℕ} {C : Type} [Fintype C] [NeZero K]
    (s : Fin b → Fin g → FiniteCubeSlice q) (w : CubeSliceBlockDomain s C → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) (coeff : C → Fin b → ℤ) (H : Fin b → ℝ)
    {O F E : ℝ} (hO : 0 ≤ O) (hE : 0 ≤ E) (hcoeff : ∀ c a, |(coeff c a : ℝ)| ≤ H a)
    (hroot : ∀ a j, |((s a j).root : ℝ)| ≤ O * (s a j).length)
    (hvolume : ∀ a, H a * ∏ j, ((s a j).length : ℝ) ≤ F * K)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ g)
    (a : Fin b) (j : Fin g) (p T : ℕ) (hshort : (s a j).length ≤ T)
    (hpower : (K : ℝ) ≤ E * ((s a j).length : ℝ) ^ p) : IntegerFourierAxis :=
  boundedCubeSliceFourierAxis s w hw hmass coeff H hO hcoeff hroot hvolume J hJ
    ⌈E * (T : ℝ) ^ p⌉₊ (short_side_scale_bound hE hshort hpower)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def smoothCubeFourierAxis {b n q M K : ℕ} [NeZero b] [NeZero K] {B T : ℝ≥0}
    (s : Fin b → Fin (n + 1) → SmoothCubeSlice q M B T)
    (hmass : ∀ a j, 0 < ∑ x, (s a j).sliceWeight x) (hB : 0 < B)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {O F D E : ℝ}
    (hO : 0 ≤ O) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hroot : ∀ a j, |((s a j).root : ℝ)| ≤ O * (s a j).length)
    (hupper : ∀ a, (∏ j, ((s a j).length : ℝ)) ≤ F * K)
    (hlower : ∀ a, (K : ℝ) ≤ D * ∏ j, ((s a j).length : ℝ))
    (p : ℕ) (hpower : ∀ a j, (K : ℝ) ≤ E * ((s a j).length : ℝ) ^ p)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hblocks : uniformSpectrumBlockCount n J.card (p * J.card) ≤ b) : IntegerFourierAxis := by
  let U := affinePrimitiveEnvelope (Fin q) A (2 * B) (2 * T) M 1
  let Q := affineTorusRadius (Fintype.card (Fin q)) (n + 1) (Fintype.card (Fin b)) (O + 1) F
  let R := affineTorusFactor (Fintype.card (Fin q)) (n + 1) (Fintype.card (Fin b)) (O + 1) F
  let Kmax := ⌈E * (scalarCubeNormalizationThreshold (Fin q) M B T : ℝ) ^ p⌉₊
  let Cshort : ℝ := ((R * Kmax : ℕ) : ℝ) ^ J.card
  let Ccount := uniformSpectrumSizeConstant n J.card (p * J.card)
    U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card)
  let Ccap := uniformSpectrumAbsoluteCap n J.card (p * J.card)
    U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card)
  let exponent := max (majorArcSpectrumExponent n J.card) (majorArcLengthExponent n * (p * J.card))
  let ζ := fun ε => uniformBlockRetainedBias n J.card (p * J.card)
    U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) ε
  let denom := fun ε => uniformCharacterDenominatorBound n J.card (p * J.card)
    U ((R : ℝ) * D) (((R : ℝ) * E) ^ J.card) (ζ ε)
  let residual := fun ε => 2 * majorArcCoverConstant n J.card U ((R : ℝ) * D) /
    (ζ ε) ^ majorArcCoverExponent n J.card
  refine IntegerFourierAxis.ofEstimate (smoothCubeBlockSource s hmass) (smoothCubeBlockSum s J)
    K Q (R * K) (Nat.le_mul_of_pos_left K (affineTorusFactor_pos _ _ _ _ _))
    (max Ccount Cshort) exponent (max Ccap Cshort)
    (fun ε => max (denom ε) (R * Kmax : ℕ)) (fun ε => max (residual ε) 0) ?_
  intro ε hε hε1
  by_cases hlong : ∀ a j, scalarCubeNormalizationThreshold (Fin q) M B T ≤ (s a j).length
  · have he := weightedSlice_geometric_approximation
      (fun a j => (s a j).normalized hB (hlong a j)) (fun a j => (s a j).root)
      A (2 * B) (2 * T) hA M (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      hO hD hE hε hε1 hroot hupper hlower p hpower J hJ hblocks
    dsimp only at he
    rw [smoothCubeBlockSource_normalized s hmass hB hlong, smoothCubeBlockSum_normalized s hB hlong] at he
    obtain ⟨S, hS, hcap, hchar, happ⟩ := he
    refine ⟨S, hS.trans (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hε.le _)), ?_, ?_, ?_⟩
    · intro center
      apply le_trans ?_ (le_max_left Ccap Cshort)
      apply le_trans ?_ (hcap center)
      apply le_of_eq
      apply Finset.sum_congr
      · ext k
        simp only [Finset.mem_univ]
      · intro k _
        rfl
    · intro k hk
      obtain ⟨d, hd, hdb, a, ξ, hξ, heq⟩ := hchar k hk
      refine ⟨d, hd, hdb.trans (le_max_left _ _), a, ξ,
        (fun j => (hξ j).trans (le_max_left _ _)), ?_⟩
      intro j
      simpa only [Nat.cast_mul] using heq j
    · intro center z hz
      have hh := happ center z hz
      simp only [R, integerGridApproximation, Fintype.card_coe, finiteImageMass] at hh ⊢
      convert hh using 1
      apply congrArg norm
      apply congrArg₂ (fun x y : ℂ => x - y)
      · apply congrArg Complex.ofReal
        apply congrArg (fun t : ℝ => (K : ℝ) ^ J.card * t)
        unfold FiniteProbabilityWeights.mean
        apply Finset.sum_congr
        · apply Finset.ext
          intro x
          exact ⟨fun _ => Finset.mem_univ x, fun _ => Finset.mem_univ x⟩
        · intro x _
          rfl
      · apply congrArg (fun t : ℂ => ((K : ℂ) / (R * K : ℕ)) ^ J.card * t)
        apply Finset.sum_congr rfl
        intro k _
        rfl
  · push Not at hlong
    obtain ⟨a, j, hshort⟩ := hlong
    have hK : K ≤ Kmax := short_side_scale_bound hE hshort.le (hpower a j)
    have hperiod : R * K ≤ R * Kmax := Nat.mul_le_mul_left R hK
    have hSshort : ((Finset.univ : Finset (J → Fin (R * K))).card : ℝ) ≤ Cshort := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow, Cshort]
      exact_mod_cast Nat.pow_le_pow_left hperiod J.card
    refine ⟨Finset.univ, ?_, ?_, ?_, ?_⟩
    · apply (le_div_iff₀ (pow_pos hε exponent)).mpr
      calc
        _ ≤ ((Finset.univ : Finset (J → Fin (R * K))).card : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) (Nat.cast_nonneg _)
        _ = _ := mul_one _
        _ ≤ max Ccount Cshort := hSshort.trans (le_max_right _ _)
    · intro center
      apply le_trans ?_ (le_max_right Ccap Cshort)
      simpa only [Fintype.card_coe, Cshort] using
        integerGridCoefficient_full_cap (smoothCubeBlockSource s hmass) (smoothCubeBlockSum s J center)
          (R * K) (R * Kmax) hperiod
    · intro k _
      refine ⟨R * K, Nat.mul_pos (affineTorusFactor_pos _ _ _ _ _) (NeZero.pos K),
        (by exact_mod_cast hperiod : ((R * K : ℕ) : ℝ) ≤ ((R * Kmax : ℕ) : ℝ)).trans (le_max_right _ _),
        (fun j => (k j).val), (fun _ => 0), (fun _ => ?_), ?_⟩
      · simpa only [abs_zero] using (le_max_right (residual ε) 0)
      · intro j
        simp only [Int.cast_natCast, zero_div, add_zero]
    · intro center z hz
      have he := integerGridDensity_fourier (smoothCubeBlockSource s hmass) (smoothCubeBlockSum s J center)
        K (R * K) z
      have hgrid := integerGridDensity_eq_imageMass_on_centered_box (smoothCubeBlockSource s hmass)
        (smoothCubeBlockSum s J center) center z (NeZero.pos K) le_rfl
        (fun x _ Z => by
          simpa only [Q, Fintype.card_fin] using smoothCubeBlockSum_support s hO hroot hupper J hJ center x Z) hz
      change integerGridDensity (smoothCubeBlockSource s hmass) (smoothCubeBlockSum s J center) K (R * K) z =
        (K : ℝ) ^ Fintype.card J * finiteImageMass (smoothCubeBlockSource s hmass)
          (smoothCubeBlockSum s J center) z at hgrid
      rw [hgrid] at he
      change (((K : ℝ) ^ Fintype.card J * finiteImageMass (smoothCubeBlockSource s hmass)
        (smoothCubeBlockSum s J center) z : ℝ) : ℂ) =
          integerGridApproximation (smoothCubeBlockSource s hmass) (smoothCubeBlockSum s J center)
            K (R * K) Finset.univ z at he
      rw [he]
      apply le_trans ?_ hε.le
      apply le_of_eq
      apply norm_eq_zero.mpr
      apply sub_eq_zero.mpr
      unfold integerGridApproximation
      apply congrArg (fun t : ℂ => ((K : ℂ) / (R * K : ℕ)) ^ Fintype.card J * t)
      apply Finset.sum_congr
      · apply Finset.ext
        intro k
        exact ⟨fun _ => Finset.mem_univ k, fun _ => Finset.mem_univ k⟩
      · intro k _
        rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerGridCoefficient_eq_of_complexMean {X Y J : Type*}
    [Fintype X] [Fintype Y] [Fintype J]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (F : X → J → ℤ) (G : Y → J → ℤ)
    (h : ∀ f : (J → ℤ) → ℂ, p.complexMean (fun x => f (F x)) = q.complexMean (fun y => f (G y)))
    (M : ℕ) [NeZero M] (k : J → Fin M) :
    integerGridCoefficient p F M k = integerGridCoefficient q G M k := h (rectangularGridCharacter M k)

theorem integerGridApproximation_eq_of_complexMean {X Y J : Type*}
    [Fintype X] [Fintype Y] [Fintype J]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (F : X → J → ℤ) (G : Y → J → ℤ)
    (h : ∀ f : (J → ℤ) → ℂ, p.complexMean (fun x => f (F x)) = q.complexMean (fun y => f (G y)))
    (K M : ℕ) [NeZero M] (S : Finset (J → Fin M)) (z : J → ℤ) :
    integerGridApproximation p F K M S z = integerGridApproximation q G K M S z := by
  unfold integerGridApproximation
  simp_rw [integerGridCoefficient_eq_of_complexMean p q F G h M]

theorem IntegerFourierBudget.controls_of_complexMean {X Y J : Type*}
    [Fintype X] [Fintype Y] [Fintype J] (B : IntegerFourierBudget)
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (F : (J → ℤ) → X → J → ℤ) (G : (J → ℤ) → Y → J → ℤ)
    (K M : ℕ) [NeZero M]
    (h : ∀ center (f : (J → ℤ) → ℂ),
      p.complexMean (fun x => f (F center x)) = q.complexMean (fun y => f (G center y)))
    (hmodel : B.Controls p F K M) : B.Controls q G K M := by
  intro ε hε hε1
  obtain ⟨S, hcount, hcap, hchar, happ⟩ := hmodel ε hε hε1
  refine ⟨S, hcount, ?_, hchar, ?_⟩
  · intro center
    have hc := hcap center
    simp_rw [integerGridCoefficient_eq_of_complexMean p q (F center) (G center) (h center) M] at hc
    exact hc
  · intro center z hz
    have ha := happ center z hz
    rw [finiteImageMass_eq_of_complexMean p q (F center) (G center) (h center) z,
      integerGridApproximation_eq_of_complexMean p q (F center) (G center) (h center) K M S z] at ha
    exact ha

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.EmptyCoefficientDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators

variable {D I J : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W)

noncomputable def canonicalArrayDensity (c w : I → J → ℝ) (p : Fin n → J → PMF ℤ)
    (y : J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) : ℝ :=
  ∏ j, canonicalMixedDensity W b hb o (fun i => c i j) (fun i => w i j) (fun i => p i j) (y j)

theorem canonicalArrayDensity_measurable (c w : I → J → ℝ) (p : Fin n → J → PMF ℤ) :
    Measurable (canonicalArrayDensity W b hb o c w p) :=
  Finset.measurable_prod _ (fun j _ =>
    (canonicalMixedDensity_measurable W b hb o _ _ _).comp (measurable_pi_apply j))

theorem canonicalArrayDensity_recover (c w : I → J → ℝ) (p : Fin n → J → PMF ℤ)
    {y : J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup}
    (hy : canonicalArrayDensity W b hb o c w p y ≠ 0) :
    ∃ x : (I → J → ℝ) × (Fin n → J → ℤ),
      mixedArrayQuotient W b hb o x = y ∧ mixedArrayInChart W b o x ∧ mixedArraySupported c w p x := by
  classical
  have hs (j : J) := canonicalMixedDensity_recover W b hb o (fun i => c i j)
    (fun i => w i j) (fun i => p i j) ((Finset.prod_ne_zero_iff.mp hy) j (Finset.mem_univ j))
  choose a hac haq has using hs
  let x := (mixedArrayRegroup I (Fin n) J).symm a
  have hx : mixedArrayRegroup I (Fin n) J x = a := (mixedArrayRegroup I (Fin n) J).apply_symm_apply a
  refine ⟨x, ?_, ?_, ?_⟩
  · funext j
    change normalizedLatticeQuotient W b hb (orthonormalMixedChart o (mixedArrayRegroup I (Fin n) J x j)) = y j
    rw [hx]
    exact haq j
  · intro j
    change normalizedLatticePoint W b (orthonormalMixedChart o (mixedArrayRegroup I (Fin n) J x j)) ∈ _
    rw [hx]
    exact hac j
  · intro j
    rw [hx]
    exact has j

theorem canonicalArrayDensity_recover_unique (c w : I → J → ℝ) (p : Fin n → J → PMF ℤ)
    {y : J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup}
    (hy : canonicalArrayDensity W b hb o c w p y ≠ 0) :
    ∃! x : (I → J → ℝ) × (Fin n → J → ℤ),
      mixedArrayQuotient W b hb o x = y ∧ mixedArrayInChart W b o x ∧ mixedArraySupported c w p x := by
  obtain ⟨x, hx⟩ := canonicalArrayDensity_recover W b hb o c w p hy
  refine ⟨x, hx, ?_⟩
  intro z hz
  exact mixedArrayQuotient_injOn_chart W b hb o hz.2.1 hx.2.1 (hz.1.trans hx.1.symm)

theorem canonicalArrayDensity_apply (c w : I → J → ℝ) (p : Fin n → J → PMF ℤ)
    (x : (I → J → ℝ) × (Fin n → J → ℤ)) (hx : mixedArrayInChart W b o x) :
    canonicalArrayDensity W b hb o c w p (mixedArrayQuotient W b hb o x) =
      ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) ^ Fintype.card J *
        ∏ j, mixedCoefficientDensity (fun i => c i j) (fun i => w i j) (fun i => p i j)
          (mixedArrayRegroup I (Fin n) J x j) := by
  unfold canonicalArrayDensity mixedArrayQuotient
  simp_rw [canonicalMixedDensity_apply W b hb o _ _ _ (hx _)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

theorem canonicalArrayDensity_nonzero_iff
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (c w : I → J → ℝ) (p : Fin n → J → PMF ℤ)
    (y : J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) :
    canonicalArrayDensity W b hb o c w p y ≠ 0 ↔
      ∃ x : (I → J → ℝ) × (Fin n → J → ℤ),
        mixedArrayQuotient W b hb o x = y ∧ mixedArrayInChart W b o x ∧ mixedArraySupported c w p x := by
  classical
  constructor
  · exact canonicalArrayDensity_recover W b hb o c w p
  · rintro ⟨x, rfl, hx, hs⟩
    rw [canonicalArrayDensity_apply W b hb o c w p x hx]
    exact mul_ne_zero (pow_ne_zero _ (ZLattice.covolume_pos _ volume).ne')
      (Finset.prod_ne_zero_iff.mpr (fun j _ => hs j))

theorem canonicalArrayDensity_nonneg
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Fin n → J → PMF ℤ) (y) :
    0 ≤ canonicalArrayDensity W b hb o c w p y :=
  Finset.prod_nonneg (fun j _ => canonicalMixedDensity_nonneg W b hb o _ _ (fun i => hw i j) _ _)

theorem canonicalArrayDensity_mass
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Fin n → J → PMF ℤ)
    (hs : ∀ j x, mixedCoefficientDensity (fun i => c i j) (fun i => w i j) (fun i => p i j) x ≠ 0 →
      normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D) :
    Integrable (canonicalArrayDensity W b hb o c w p) (Measure.pi (fun _ : J => μ)) ∧
      (∫ y, canonicalArrayDensity W b hb o c w p y ∂Measure.pi (fun _ : J => μ)) = 1 := by
  have hslot (j) := canonicalMixedDensity_mass W b hb o μ _ _ (fun i => hw i j) _ (hs j)
  refine ⟨Integrable.fintype_prod_dep (fun j => (hslot j).1), ?_⟩
  unfold canonicalArrayDensity
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one (fun j _ => (hslot j).2)

theorem canonicalArrayDensity_law
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j) (p : Fin n → J → PMF ℤ)
    (hs : ∀ j x, mixedCoefficientDensity (fun i => c i j) (fun i => w i j) (fun i => p i j) x ≠ 0 →
      normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D) :
    Measure.map (mixedArrayQuotient W b hb o) (mixedScalarArrayLaw c w p) =
      realDensityMeasure (Measure.pi (fun _ : J => μ)) (canonicalArrayDensity W b hb o c w p) := by
  let q := fun x => normalizedLatticeQuotient W b hb (orthonormalMixedChart o x)
  have hq : Measurable q := (normalizedLatticeQuotient_measurable W b hb).comp (orthonormalMixedChart o).measurable
  have hqa : Measurable (fun x : J → (I → ℝ) × (Fin n → ℤ) => fun j => q (x j)) :=
    Measurable.of_eval (fun j => hq.comp (measurable_pi_apply j))
  change Measure.map ((fun x j => q (x j)) ∘ mixedArrayRegroup I (Fin n) J) (mixedScalarArrayLaw c w p) = _
  rw [← Measure.map_map hqa (mixedArrayRegroup I (Fin n) J).measurable, mixedScalarArrayLaw_regroup c w hw p]
  exact productDensity_pushforward _ (fun _ : J => μ) (fun _ => q) (fun _ => hq)
    (fun j => canonicalMixedDensity W b hb o (fun i => c i j) (fun i => w i j) (fun i => p i j))
    (fun j => (canonicalMixedDensity_mass W b hb o μ _ _ (fun i => hw i j) _ (hs j)).1)
    (fun j => canonicalMixedDensity_nonneg W b hb o _ _ (fun i => hw i j) _)
    (fun j => canonicalMixedDensity_law W b hb o μ _ _ (fun i => hw i j) _ (hs j))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

abbrev CoefficientSamplerArrays (I : Fin m → Type*) (n : Fin m → ℕ) :=
  ∀ j : Fin m,
    (I j → BoundedCoefficientExponent K (j.val + 1) → ℝ) ×
      (Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → ℤ)

noncomputable def canonicalCoefficientSample (a : CoefficientSamplerArrays (K := K) I n) :
    CoefficientTorus (K := K) U :=
  (euclideanCoefficientEquiv U).symm
    (fun j => mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j) (a j))

variable (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)

noncomputable def canonicalCoefficientDensity (y : CoefficientTorus (K := K) U) : ℝ :=
  ∏ j, canonicalArrayDensity (euclideanSubspace (U j)) (b j) (hb j) (o j) (c j) (w j) (p j)
    (euclideanCoefficientEquiv U y j)

theorem canonicalCoefficientDensity_recover_unique
    {y : CoefficientTorus (K := K) U} (hy : canonicalCoefficientDensity U b hb o c w p y ≠ 0) :
    ∃! a : CoefficientSamplerArrays (K := K) I n,
      canonicalCoefficientSample U b hb o a = y ∧
        ∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (a j) ∧
          mixedArraySupported (c j) (w j) (p j) (a j) := by
  classical
  have hs (j : Fin m) := canonicalArrayDensity_recover_unique
    (euclideanSubspace (U j)) (b j) (hb j) (o j) (c j) (w j) (p j)
    ((Finset.prod_ne_zero_iff.mp hy) j (Finset.mem_univ j))
  choose a ha hu using hs
  refine ⟨a, ⟨?_, fun j => (ha j).2⟩, ?_⟩
  · apply (euclideanCoefficientEquiv U).injective
    rw [canonicalCoefficientSample, AddEquiv.apply_symm_apply]
    exact funext (fun j => (ha j).1)
  · intro z hz
    have hq := congrArg (euclideanCoefficientEquiv U) hz.1
    rw [canonicalCoefficientSample, AddEquiv.apply_symm_apply] at hq
    exact funext (fun j => hu j (z j) ⟨congrFun hq j, hz.2 j⟩)

theorem canonicalCoefficientDensity_measurable
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)] :
    Measurable (canonicalCoefficientDensity U b hb o c w p) := by
  apply Finset.measurable_prod
  intro j _
  exact (canonicalArrayDensity_measurable _ (b j) (hb j) (o j) (c j) (w j) (p j)).comp
    ((measurable_pi_apply j).comp (euclideanCoefficientEquiv_continuous U).measurable)

theorem canonicalCoefficientSample_measurable
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)] :
    Measurable (canonicalCoefficientSample (K := K) U b hb o) :=
  (euclideanCoefficientMeasurableEquiv (K := K) U).symm.measurable.comp
    (Measurable.of_eval (fun j =>
      (mixedArrayQuotient_measurable _ (b j) (hb j) (o j)).comp (measurable_pi_apply j)))

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

theorem canonicalCoefficientDensity_nonneg (hw : ∀ j i d, 0 < w j i d)
    (y : CoefficientTorus (K := K) U) : 0 ≤ canonicalCoefficientDensity U b hb o c w p y :=
  Finset.prod_nonneg (fun j _ => canonicalArrayDensity_nonneg _ (b j) (hb j) (o j)
    (c j) (w j) (hw j) (p j) _)

theorem canonicalCoefficientDensity_nonzero_iff (y : CoefficientTorus (K := K) U) :
    canonicalCoefficientDensity U b hb o c w p y ≠ 0 ↔
      ∃ a : CoefficientSamplerArrays (K := K) I n,
        canonicalCoefficientSample U b hb o a = y ∧
          ∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (a j) ∧
            mixedArraySupported (c j) (w j) (p j) (a j) := by
  constructor
  · intro hy
    exact (canonicalCoefficientDensity_recover_unique U b hb o c w p hy).exists
  · rintro ⟨a, rfl, ha⟩
    unfold canonicalCoefficientDensity canonicalCoefficientSample
    rw [AddEquiv.apply_symm_apply]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact (canonicalArrayDensity_nonzero_iff _ (b j) (hb j) (o j) (c j) (w j) (p j) _).mpr
      ⟨a j, rfl, ha j⟩

variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
variable (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable (hw : ∀ j i d, 0 < w j i d)
variable (hs : ∀ j d x, mixedCoefficientDensity (fun i => c j i d) (fun i => w j i d)
  (fun i => p j i d) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
    (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j))

include ν hw hs

theorem canonicalCoefficientDensity_mass :
    Integrable (canonicalCoefficientDensity U b hb o c w p) μ ∧
      (∫ y, canonicalCoefficientDensity U b hb o c w p y ∂μ) = 1 := by
  let f := fun j => canonicalArrayDensity (euclideanSubspace (U j)) (b j) (hb j) (o j) (c j) (w j) (p j)
  have hm (j) := canonicalArrayDensity_mass _ (b j) (hb j) (o j) (ν j) (c j) (w j) (hw j) (p j) (hs j)
  have hi : Integrable (tensorCutoffWeight f)
      (Measure.pi (fun j => Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j))) :=
    Integrable.fintype_prod_dep (fun j => (hm j).1)
  have hp := euclideanCoefficient_measurePreserving U μ ν
  refine ⟨hp.integrable_comp_of_integrable hi, ?_⟩
  have he := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable (tensorCutoffWeight f) (Measure.map (euclideanCoefficientEquiv U) μ) from
      hp.map_eq.symm ▸ hi.aestronglyMeasurable)
  change (∫ y, tensorCutoffWeight f (euclideanCoefficientEquiv U y) ∂μ) = 1
  rw [← he, hp.map_eq]
  change (∫ y : EuclideanCoefficientLayers (K := K) U, (∏ j, f j (y j))
    ∂Measure.pi (fun j => Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j))) = 1
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one (fun j _ => (hm j).2)

omit [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)] in
theorem canonicalCoefficientLayers_law :
    Measure.map (fun a : CoefficientSamplerArrays (K := K) I n => fun j =>
      mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j) (a j))
      (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))) =
      realDensityMeasure
        (Measure.pi (fun j => Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j)))
        (fun y : EuclideanCoefficientLayers (K := K) U => ∏ j,
          canonicalArrayDensity (euclideanSubspace (U j)) (b j) (hb j) (o j)
            (c j) (w j) (p j) (y j)) := by
  let f := fun j => canonicalArrayDensity (euclideanSubspace (U j)) (b j) (hb j) (o j) (c j) (w j) (p j)
  let q := fun j => mixedArrayQuotient (J := BoundedCoefficientExponent K (j.val + 1))
    (euclideanSubspace (U j)) (b j) (hb j) (o j)
  let : ∀ j, IsProbabilityMeasure
      (Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j)) :=
    fun j => Measure.pi.instIsProbabilityMeasure _
  have hq (j) : Measurable (q j) := mixedArrayQuotient_measurable _ (b j) (hb j) (o j)
  have hm (j) := canonicalArrayDensity_mass _ (b j) (hb j) (o j) (ν j) (c j) (w j) (hw j) (p j) (hs j)
  exact productDensity_pushforward (fun j => mixedScalarArrayLaw (c j) (w j) (p j))
    (fun j => Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j)) q hq f
    (fun j => (hm j).1)
    (fun j => canonicalArrayDensity_nonneg _ (b j) (hb j) (o j) (c j) (w j) (hw j) (p j))
    (fun j => canonicalArrayDensity_law _ (b j) (hb j) (o j) (ν j) (c j) (w j) (hw j) (p j) (hs j))

theorem canonicalCoefficientDensity_law :
    Measure.map (canonicalCoefficientSample (K := K) U b hb o)
      (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j))) =
        realDensityMeasure μ (canonicalCoefficientDensity U b hb o c w p) := by
  let q := fun a : CoefficientSamplerArrays (K := K) I n => fun j =>
    mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j) (a j)
  let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedCoefficientExponent K (j.val + 1) => ν j))
  let e := euclideanCoefficientMeasurableEquiv (K := K) U
  have hq : Measurable q := Measurable.of_eval (fun j =>
    (mixedArrayQuotient_measurable _ (b j) (hb j) (o j)).comp (measurable_pi_apply j))
  have hp : Measure.map e μ = ξ := (euclideanCoefficient_measurePreserving U μ ν).map_eq
  have hinv : Measure.map e.symm ξ = μ := by rw [← hp]; exact e.map_symm_map
  change Measure.map (e.symm ∘ q) _ = _
  rw [← Measure.map_map e.symm.measurable hq,
    canonicalCoefficientLayers_law U b hb o c w p ν hw hs,
    realDensityMeasure_map_equiv, hinv]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped BigOperators

theorem canonicalMixedDensity_empty
    {D I : Type*} [Fintype D] [Fintype I] [IsEmpty D] [IsEmpty I]
    {n : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ D))
    (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
    (o : OrthonormalBasis I ℝ W)
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (c w : I → ℝ) (p : Fin n → PMF ℤ)
    (y : W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) :
    canonicalMixedDensity W b hb o c w p y = 1 := by
  let Q := W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup
  let : Subsingleton Q := ⟨by
    intro x y
    induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
        exact congrArg QuotientAddGroup.mk (Subsingleton.elim x y)⟩
  let μ : Measure Q := probabilityAddHaar Q
  let : IsProbabilityMeasure μ := probabilityAddHaar_probability Q
  let : μ.IsAddLeftInvariant := probabilityAddHaar_invariant Q
  have hmass := (canonicalMixedDensity_mass W b hb o μ c w
    (fun i => isEmptyElim i) p (fun _ _ i => isEmptyElim i)).2
  have hconst : canonicalMixedDensity W b hb o c w p =
      fun _ => canonicalMixedDensity W b hb o c w p y := by
    funext z
    exact congrArg (canonicalMixedDensity W b hb o c w p) (Subsingleton.elim z y)
  rw [hconst] at hmass
  simpa using hmass

namespace VectorPolynomial

theorem canonicalCoefficientDensity_empty
    {K : Type*} [Fintype K] {m : ℕ}
    {J I : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (I j)]
    [∀ j, IsEmpty (J j)] [∀ j, IsEmpty (I j)]
    {n : Fin m → ℕ} (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (c w : ∀ j, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (y : CoefficientTorus (K := K) U) :
    canonicalCoefficientDensity U b hb o c w p y = 1 := by
  unfold canonicalCoefficientDensity
  apply Finset.prod_eq_one
  intro j _
  unfold canonicalArrayDensity
  apply Finset.prod_eq_one
  intro e _
  exact canonicalMixedDensity_empty _ (b j) (hb j) (o j) _ _ _ _

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ShortIntegerCubeBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem natCeil_le_exp_succ {x P : ℝ} (hx : 0 ≤ x) (hP : 0 ≤ P)
    (h : x ≤ Real.exp P) : (⌈x⌉₊ : ℝ) ≤ Real.exp (P+1) := by
  apply (Nat.ceil_lt_add_one hx).le.trans
  simpa only [add_comm x 1] using one_add_le_exp_succ hP h

theorem natFinsetSup_cast_le {I : Type*} (s : Finset I) (f : I → ℕ)
    {P : ℝ} (hP : 0 ≤ P) (hf : ∀ i ∈ s, (f i : ℝ) ≤ P) :
    ((s.sup f : ℕ) : ℝ) ≤ P := by
  apply (Nat.le_floor_iff hP).mp
  exact Finset.sup_le_iff.mpr (fun i hi => (Nat.le_floor_iff hP).mpr (hf i hi))

theorem integerPolynomialInitialScale_exp_bound {ε P Q : ℝ}
    (hε : 0 < ε) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hεQ : ε⁻¹ ≤ Real.exp Q) :
    (integerPolynomialInitialScale ε : ℝ) ≤ Real.exp (P+Q+17) := by
  have h8 : (8 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hx : 8 * (probabilityProfileLipschitz : ℝ) / ε ≤ Real.exp (P+Q+16) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp 16 * Real.exp P * Real.exp Q := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hc := natCeil_le_exp_succ (by positivity) (by positivity) hx
  rw [show P+Q+16+1 = P+Q+17 by ring] at hc
  simp only [integerPolynomialInitialScale, Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_exp (by positivity)) hc

theorem principalSamplingGapRatio_exp_bound {γ P Q : ℝ}
    (hγ : 0 < γ) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hγQ : γ⁻¹ ≤ Real.exp Q) :
    (principalSamplingGapRatio γ : ℝ) ≤ Real.exp (P+Q+17) := by
  have h16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hx : 16 * (probabilityProfileLipschitz : ℝ) / γ ≤ Real.exp (P+Q+16) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp 16 * Real.exp P * Real.exp Q := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hmax := max_le (Real.one_le_exp (by positivity : 0 ≤ P+Q+16)) hx
  have hc := natCeil_le_exp_succ (le_trans zero_le_one (le_max_left _ _))
    (by positivity) hmax
  simpa only [principalSamplingGapRatio, show P+Q+16+1 = P+Q+17 by ring] using hc

theorem commonPolynomialGapRatio_exp_bound {I : Type*} [Fintype I]
    (γ : I → ℝ) {P Q : ℝ} (hγ : ∀ i, 0 < γ i) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hγQ : ∀ i, (γ i)⁻¹ ≤ Real.exp Q) :
    (commonPolynomialGapRatio γ : ℝ) ≤ Real.exp (P+Q+17) := by
  simp only [commonPolynomialGapRatio, Nat.cast_max, Nat.cast_one]
  refine max_le (Real.one_le_exp (by positivity)) ?_
  apply natFinsetSup_cast_le _ _ (Real.exp_nonneg _)
  exact fun i _ => principalSamplingGapRatio_exp_bound (hγ i) hP hQ hA (hγQ i)

theorem commonPolynomialInitialScale_exp_bound {I : Type*} [Fintype I]
    (ε : I → ℝ) (L₀ : ℕ) {P Q : ℝ} (hε : ∀ i, 0 < ε i) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hεQ : ∀ i, (ε i)⁻¹ ≤ Real.exp Q) (hL₀ : (L₀ : ℝ) ≤ Real.exp P) :
    (commonPolynomialInitialScale L₀ ε : ℝ) ≤ Real.exp (P+Q+17) := by
  simp only [commonPolynomialInitialScale, Nat.cast_max, Nat.cast_one]
  refine max_le (hL₀.trans (Real.exp_le_exp.mpr (by linarith)))
    (max_le (Real.one_le_exp (by positivity)) ?_)
  apply natFinsetSup_cast_le _ _ (Real.exp_nonneg _)
  exact fun i _ => integerPolynomialInitialScale_exp_bound (hε i) hP hQ hA (hεQ i)

end Erdos3

end

section

namespace Erdos3

noncomputable def integerAxisShortBound (h T : ℕ) (γ : ℝ) : ℕ :=
  2*inactiveDenominator γ*(2*T)^h

theorem integerAxisSideLength_inactive_of_short {h K L T : ℕ} {γ : ℝ}
    (hTL : T ≤ L) (hshort : integerAxisSideLength h K L γ < T) :
    K ≤ L^h ∧ integerAxisSideLength h K L γ = inactiveSideLength h K (inactiveDenominator γ) := by
  have ha : ¬ L^h < K := by
    intro ha
    have hside : integerAxisSideLength h K L γ = L := by simp [integerAxisSideLength, ha]
    rw [hside] at hshort
    omega
  exact ⟨Nat.le_of_not_gt ha, by simp [integerAxisSideLength, ha]⟩

theorem integerAxisSideLength_short_scale {h K L T : ℕ} {γ : ℝ}
    (hh : 0 < h) (hT : 0 < T) (hTL : T ≤ L)
    (hshort : integerAxisSideLength h K L γ < T) :
    K ≤ integerAxisShortBound h T γ := by
  obtain ⟨_, heq⟩ := integerAxisSideLength_inactive_of_short hTL hshort
  rw [heq] at hshort
  let q := inactiveDenominator γ
  have hq : 0 < q := inactiveDenominator_pos γ
  change K ≤ 2*q*(2*T)^h
  by_cases hlarge : 2*q ≤ K
  · calc
      K ≤ q*2^h*inactiveSideLength h K q^h := (inactiveSideLength_lower_power hh hq hlarge).le
      _ ≤ q*2^h*T^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hshort.le h)
      _ = q*(2*T)^h := by rw [mul_pow]; ring
      _ ≤ 2*q*(2*T)^h := Nat.mul_le_mul_right _ (by omega)
  · have hp : 0 < (2*T)^h := pow_pos (by omega) h
    exact (Nat.le_of_lt (Nat.lt_of_not_ge hlarge)).trans (Nat.le_mul_of_pos_right _ hp)

theorem integerAxisSideLength_long_or_bounded {h K L T : ℕ} {γ : ℝ}
    (hh : 0 < h) (hT : 0 < T) (hTL : T ≤ L) :
    T ≤ integerAxisSideLength h K L γ ∨ K ≤ integerAxisShortBound h T γ := by
  by_cases hs : T ≤ integerAxisSideLength h K L γ
  · exact Or.inl hs
  · exact Or.inr (integerAxisSideLength_short_scale hh hT hTL (Nat.lt_of_not_ge hs))

theorem inactiveDenominator_le_exp {γ p : ℝ} (hγ : 0 < γ) (hp : 0 ≤ p)
    (hγp : γ⁻¹ ≤ Real.exp p) :
    (inactiveDenominator γ : ℝ) ≤ Real.exp (p+1) := by
  simp only [inactiveDenominator, Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_exp_iff.mpr (by linarith))
    (natCeil_le_exp_succ (by positivity) hp hγp)

theorem integerAxisShortBound_le_exp (h T : ℕ) {γ p t : ℝ}
    (hγ : 0 < γ) (hp : 0 ≤ p) (hγp : γ⁻¹ ≤ Real.exp p) (hT : (T : ℝ) ≤ Real.exp t) :
    (integerAxisShortBound h T γ : ℝ) ≤ Real.exp (p+2+h*(t+1)) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq := inactiveDenominator_le_exp hγ hp hγp
  have hbase : (2*T : ℝ) ≤ Real.exp (t+1) := by
    calc
      _ ≤ Real.exp 1*Real.exp t := mul_le_mul htwo hT (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  simp only [integerAxisShortBound, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  calc
    _ ≤ Real.exp 1*Real.exp (p+1)*(Real.exp (t+1))^h := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem integerAxisPrincipalPMF_pure_of_short {h K L T : ℕ}
    (hh : 0 < h) (hK : 0 < K) (hL : 0 < L) {γ : ℝ} (hγ : 0 < γ)
    (hgap : L^h < K → (principalSamplingGapRatio γ*L)^h ≤ K)
    (hTL : T ≤ L) (hshort : integerAxisSideLength h K L γ < T) :
    integerAxisPrincipalPMF h K L hh hK hL γ hγ hgap =
      PMF.pure (inactivePrincipalCoefficient K (inactiveDenominator γ)) :=
  integerAxisPrincipalPMF_inactive hh hK hL hγ hgap
    (integerAxisSideLength_inactive_of_short hTL hshort).1

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def shortIntegerImageAxis {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : (J → ℤ) → X → J → ℤ) (Q : ℕ)
    {h K L T : ℕ} [NeZero K] {γ : ℝ} (hh : 0 < h) (hT : 0 < T) (hTL : T ≤ L)
    (hshort : integerAxisSideLength h K L γ < T)
    (hY : ∀ center x, p.weight x ≠ 0 → ∀ j,
      |(Y center x j : ℝ)-center j| ≤ (Q : ℝ)*K) : IntegerFourierAxis :=
  boundedIntegerFourierAxis p Y K Q ((2*Q+1)*integerAxisShortBound h T γ)
    (Nat.mul_le_mul_left _ (integerAxisSideLength_short_scale hh hT hTL hshort)) hY

theorem shortIntegerImageAxis_exact {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : (J → ℤ) → X → J → ℤ) (Q : ℕ)
    {h K L T : ℕ} [NeZero K] {γ : ℝ} (hh : 0 < h) (hT : 0 < T) (hTL : T ≤ L)
    (hshort : integerAxisSideLength h K L γ < T)
    (hY : ∀ center x, p.weight x ≠ 0 → ∀ j,
      |(Y center x j : ℝ)-center j| ≤ (Q : ℝ)*K) :
    let A := shortIntegerImageAxis p Y Q hh hT hTL hshort hY
    A.law = p ∧ A.image = Y ∧ A.scale = K ∧ A.countExponent = 0 ∧
      ∀ ε, A.residualBound ε = 0 := ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem shortIntegerImageAllowance_le_exp (h T Q : ℕ) {γ u t r : ℝ}
    (hγ : 0 < γ) (hu : 0 ≤ u) (hγu : γ⁻¹ ≤ Real.exp u)
    (hTt : (T : ℝ) ≤ Real.exp t) (hr : 0 ≤ r) (hQr : (Q : ℝ) ≤ Real.exp r) :
    (((2*Q+1)*integerAxisShortBound h T γ : ℕ) : ℝ) ≤
      Real.exp (r+u+4+h*(t+1)) := by
  have h1 : 1 ≤ Real.exp r := Real.one_le_exp_iff.mpr hr
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hfactor : (2*Q+1 : ℝ) ≤ Real.exp (r+2) := by
    calc
      _ ≤ 3*Real.exp r := by linarith
      _ ≤ Real.exp 2*Real.exp r := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  push_cast
  calc
    _ ≤ Real.exp (r+2)*Real.exp (u+2+h*(t+1)) :=
      mul_le_mul hfactor (integerAxisShortBound_le_exp h T hγ hu hγu hTt)
        (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem shortIntegerImageAxis_log_bounds {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : (J → ℤ) → X → J → ℤ) (Q : ℕ)
    {h K L T : ℕ} [NeZero K] {γ : ℝ} (hh : 0 < h) (hT : 0 < T) (hTL : T ≤ L)
    (hshort : integerAxisSideLength h K L γ < T)
    (hY : ∀ center x, p.weight x ≠ 0 → ∀ j,
      |(Y center x j : ℝ)-center j| ≤ (Q : ℝ)*K)
    {u t r : ℝ} (hγ : 0 < γ) (hu : 0 ≤ u) (hγu : γ⁻¹ ≤ Real.exp u)
    (hTt : (T : ℝ) ≤ Real.exp t) (hr : 0 ≤ r) (hQr : (Q : ℝ) ≤ Real.exp r) :
    let A := shortIntegerImageAxis p Y Q hh hT hTL hshort hY
    let V := r+u+4+h*(t+1)
    (A.period : ℝ) ≤ Real.exp V ∧
      A.countConstant ≤ Real.exp (Fintype.card J*V) ∧
      A.coefficientCap ≤ Real.exp (Fintype.card J*V) ∧
      ∀ ε, A.denominatorBound ε ≤ Real.exp V := by
  let B := (2*Q+1)*integerAxisShortBound h T γ
  let V := r+u+4+h*(t+1)
  have hB : (B : ℝ) ≤ Real.exp V := shortIntegerImageAllowance_le_exp h T Q hγ hu hγu hTt hr hQr
  have hcap : (B : ℝ)^Fintype.card J ≤ Real.exp (Fintype.card J*V) := by
    simpa only [Real.exp_nat_mul] using pow_le_pow_left₀ (Nat.cast_nonneg B) hB (Fintype.card J)
  refine ⟨?_, hcap, hcap, fun _ => hB⟩
  change (((2*Q+1)*K : ℕ) : ℝ) ≤ _
  apply le_trans _ hB
  exact_mod_cast Nat.mul_le_mul_left (2*Q+1) (integerAxisSideLength_short_scale hh hT hTL hshort)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem shortIntegerAxis_block_volume {b g q K L T : ℕ} {γ : ℝ}
    (hg : 0 < g) (hK : 0 < K) (hTL : T ≤ L)
    (hshort : integerAxisSideLength g K L γ < T)
    (s : Fin b → Fin g → FiniteCubeSlice q)
    (hlen : ∀ a j, (s a j).length ≤ integerAxisSideLength g K L γ) (a : Fin b) :
    |(inactivePrincipalCoefficient K (inactiveDenominator γ) : ℝ)| *
      ∏ j, ((s a j).length : ℝ) ≤ (1/(inactiveDenominator γ : ℝ))*K := by
  have heq := (integerAxisSideLength_inactive_of_short hTL hshort).2
  have hp : (∏ j, ((s a j).length : ℝ)) ≤
      (inactiveSideLength g K (inactiveDenominator γ) : ℝ)^g := by
    calc
      _ ≤ ∏ _j : Fin g, (inactiveSideLength g K (inactiveDenominator γ) : ℝ) := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        intro j _
        exact_mod_cast (hlen a j).trans_eq heq
      _ = _ := by simp
  have hb := inactivePrincipal_scaled_upper hg hK (inactiveDenominator_pos γ)
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans ((div_le_iff₀ hKr).mp hb)

noncomputable def shortIntegerCubeFourierAxis {b g q K L T : ℕ} [NeZero K] {γ : ℝ}
    (hg : 0 < g) (hT : 0 < T) (hTL : T ≤ L)
    (hshort : integerAxisSideLength g K L γ < T)
    (s : Fin b → Fin g → FiniteCubeSlice q)
    (w : CubeSliceBlockDomain s Unit → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x)
    (hlen : ∀ a j, (s a j).length ≤ integerAxisSideLength g K L γ)
    {O : ℝ} (hO : 0 ≤ O) (hroot : ∀ a j, |((s a j).root : ℝ)| ≤ O*(s a j).length)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ g) : IntegerFourierAxis :=
  boundedCubeSliceFourierAxis s w hw hmass
    (fun _ _ => inactivePrincipalCoefficient K (inactiveDenominator γ))
    (fun _ => |(inactivePrincipalCoefficient K (inactiveDenominator γ) : ℝ)|)
    hO (fun _ _ => le_rfl) hroot
    (shortIntegerAxis_block_volume hg (Nat.pos_of_ne_zero (NeZero.ne K)) hTL hshort s hlen) J hJ
    (integerAxisShortBound g T γ) (integerAxisSideLength_short_scale hg hT hTL hshort)

theorem shortIntegerCubeFourierAxis_exact {b g q K L T : ℕ} [NeZero K] {γ : ℝ}
    (hg : 0 < g) (hT : 0 < T) (hTL : T ≤ L)
    (hshort : integerAxisSideLength g K L γ < T)
    (s : Fin b → Fin g → FiniteCubeSlice q)
    (w : CubeSliceBlockDomain s Unit → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x)
    (hlen : ∀ a j, (s a j).length ≤ integerAxisSideLength g K L γ)
    {O : ℝ} (hO : 0 ≤ O) (hroot : ∀ a j, |((s a j).root : ℝ)| ≤ O*(s a j).length)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ g) :
    let A := shortIntegerCubeFourierAxis hg hT hTL hshort s w hw hmass hlen hO hroot J hJ
    A.scale = K ∧ A.law = cubeSliceBlockWeights s w hw hmass ∧
      A.image = cubeSliceBlockSum s (fun _ _ => inactivePrincipalCoefficient K (inactiveDenominator γ)) J ∧
      A.countExponent = 0 ∧ ∀ ε, A.residualBound ε = 0 :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem shortIntegerCubeRadius_le_exp (b g q : ℕ) (γ : ℝ) {O o : ℝ}
    (hO : 0 ≤ O) (ho : 0 ≤ o) (hOo : O ≤ Real.exp o) :
    (⌈blockJetScaleBound q g b ((O+1)^g*(1/(inactiveDenominator γ : ℝ)))⌉₊ : ℝ) ≤
      Real.exp (b+g*(q+o+2)+1) := by
  have hqpos : (0 : ℝ) < inactiveDenominator γ := by exact_mod_cast inactiveDenominator_pos γ
  have hqone : (1 : ℝ) ≤ inactiveDenominator γ := by exact_mod_cast inactiveDenominator_pos γ
  have hq : 1/(inactiveDenominator γ : ℝ) ≤ 1 := (div_le_one hqpos).mpr hqone
  have hb : (b : ℝ) ≤ Real.exp b := by linarith [Real.add_one_le_exp (b : ℝ)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hdim : ((q+1 : ℕ) : ℝ) ≤ Real.exp q := by
    simpa only [Nat.cast_add, Nat.cast_one] using Real.add_one_le_exp (q : ℝ)
  have hO1 : O+1 ≤ Real.exp (o+1) := by
    simpa only [add_comm O 1] using one_add_le_exp_succ ho hOo
  have hraw : blockJetScaleBound q g b ((O+1)^g*(1/(inactiveDenominator γ : ℝ))) ≤
      Real.exp (b+g*(q+o+2)) := by
    unfold blockJetScaleBound
    calc
      _ ≤ Real.exp b*(Real.exp 1)^g*(Real.exp q)^g*((Real.exp (o+1))^g*1) := by gcongr
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        simp only [mul_one, ← Real.exp_add]
        congr 1
        ring
  exact natCeil_le_exp_succ (by unfold blockJetScaleBound; positivity) (by positivity) hraw

noncomputable def shortIntegerFourierLog (b g q : ℕ) (p t o : ℝ) : ℝ :=
  b+g*(q+o+t+3)+p+5

theorem shortIntegerFourierAllowance_le_exp (b g q T : ℕ) {γ O p t o : ℝ}
    (hγ : 0 < γ) (hp : 0 ≤ p) (hγp : γ⁻¹ ≤ Real.exp p) (hT : (T : ℝ) ≤ Real.exp t)
    (hO : 0 ≤ O) (ho : 0 ≤ o) (hOo : O ≤ Real.exp o) :
    (((2*⌈blockJetScaleBound q g b ((O+1)^g*(1/(inactiveDenominator γ : ℝ)))⌉₊+1)*
        integerAxisShortBound g T γ : ℕ) : ℝ) ≤ Real.exp (shortIntegerFourierLog b g q p t o) := by
  let Q := ⌈blockJetScaleBound q g b ((O+1)^g*(1/(inactiveDenominator γ : ℝ)))⌉₊
  let r : ℝ := b+g*(q+o+2)+1
  have hQ : (Q : ℝ) ≤ Real.exp r := shortIntegerCubeRadius_le_exp b g q γ hO ho hOo
  have h1 : 1 ≤ Real.exp r := Real.one_le_exp_iff.mpr (by dsimp [r]; positivity)
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hfactor : (2*Q+1 : ℝ) ≤ Real.exp (r+2) := by
    calc
      _ ≤ 3*Real.exp r := by linarith
      _ ≤ Real.exp 2*Real.exp r := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hK := integerAxisShortBound_le_exp g T hγ hp hγp hT
  change (((2*Q+1)*integerAxisShortBound g T γ : ℕ) : ℝ) ≤ _
  push_cast
  calc
    _ ≤ Real.exp (r+2)*Real.exp (p+2+g*(t+1)) :=
      mul_le_mul hfactor hK (Nat.cast_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [r, shortIntegerFourierLog]; ring

theorem shortIntegerCubeFourierAxis_log_bounds {b g q K L T : ℕ} [NeZero K] {γ : ℝ}
    (hg : 0 < g) (hT : 0 < T) (hTL : T ≤ L)
    (hshort : integerAxisSideLength g K L γ < T)
    (s : Fin b → Fin g → FiniteCubeSlice q)
    (w : CubeSliceBlockDomain s Unit → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x)
    (hlen : ∀ a j, (s a j).length ≤ integerAxisSideLength g K L γ)
    {O : ℝ} (hO : 0 ≤ O) (hroot : ∀ a j, |((s a j).root : ℝ)| ≤ O*(s a j).length)
    (J : Finset (Finset (Fin q))) (hJ : ∀ S ∈ J, S.card ≤ g)
    {p t o : ℝ} (hγ : 0 < γ) (hp : 0 ≤ p) (hγp : γ⁻¹ ≤ Real.exp p)
    (hTt : (T : ℝ) ≤ Real.exp t) (ho : 0 ≤ o) (hOo : O ≤ Real.exp o) :
    let A := shortIntegerCubeFourierAxis hg hT hTL hshort s w hw hmass hlen hO hroot J hJ
    let V := shortIntegerFourierLog b g q p t o
    (A.period : ℝ) ≤ Real.exp V ∧
      A.countConstant ≤ Real.exp (J.card*V) ∧ A.coefficientCap ≤ Real.exp (J.card*V) ∧
      ∀ ε, A.denominatorBound ε ≤ Real.exp V := by
  let Q := ⌈blockJetScaleBound q g b ((O+1)^g*(1/(inactiveDenominator γ : ℝ)))⌉₊
  let B := (2*Q+1)*integerAxisShortBound g T γ
  let V := shortIntegerFourierLog b g q p t o
  have hB : (B : ℝ) ≤ Real.exp V :=
    shortIntegerFourierAllowance_le_exp b g q T hγ hp hγp hTt hO ho hOo
  have hcap : (B : ℝ)^Fintype.card J ≤ Real.exp (J.card*V) := by
    calc
      _ ≤ (Real.exp V)^Fintype.card J := pow_le_pow_left₀ (Nat.cast_nonneg B) hB _
      _ = _ := by rw [← Real.exp_nat_mul, Fintype.card_coe]
  refine ⟨?_, hcap, hcap, fun _ => hB⟩
  change (((2*Q+1)*K : ℕ) : ℝ) ≤ _
  apply le_trans _ hB
  exact_mod_cast Nat.mul_le_mul_left (2*Q+1) (integerAxisSideLength_short_scale hg hT hTL hshort)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.LayerSamplerWitnessScale
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def heterogeneousSamplerSides {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (K : D → Option ℕ) (L : ℕ) (γ : D → ℝ) : SamplerTupleIndex G B h → ℕ
  | .inl _ => L
  | .inr ⟨d, _, _⟩ => match K d with
    | none => L
    | some k => integerAxisSideLength (h d) k L (γ d)

theorem heterogeneousSamplerSides_pos {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (K : D → Option ℕ) {L : ℕ} (hL : 0 < L) (γ : D → ℝ)
    (v : SamplerTupleIndex G B h) : 0 < heterogeneousSamplerSides h K L γ v := by
  rcases v with g | ⟨d, b, v⟩
  · exact hL
  · simp only [heterogeneousSamplerSides]
    cases K d with
    | none => exact hL
    | some k => exact integerAxisSideLength_pos (hh d) hL (γ d)

theorem heterogeneousSamplerSides_le {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (K : D → Option ℕ) {L : ℕ} (hL : 0 < L) (γ : D → ℝ)
    (v : SamplerTupleIndex G B h) : heterogeneousSamplerSides h K L γ v ≤ L := by
  rcases v with g | ⟨d, b, v⟩
  · exact le_rfl
  · simp only [heterogeneousSamplerSides]
    cases K d with
    | none => exact le_rfl
    | some k => exact integerAxisSideLength_le (hh d) hL (γ d)

theorem heterogeneousSamplerSides_integer_principal {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (K : D → Option ℕ) (L : ℕ) (γ : D → ℝ) (d : D) [Fintype (B d)]
    {k : ℕ} (hk : K d = some k) (e) (he : e ∈ principalCoefficientSlots (G := G) (B := B) h d) :
    monomialScale (fun v : SamplerTupleIndex G B h => (heterogeneousSamplerSides h K L γ v : ℝ)) e.val =
      (integerAxisSideLength (h d) k L (γ d) : ℝ) ^ h d := by
  obtain ⟨b, rfl⟩ := (mem_principalCoefficientSlots h d e).mp he
  change monomialScale _ (canonicalPrincipalExponent h d b) = _
  rw [monomialScale_canonicalPrincipal]
  simp only [heterogeneousSamplerSides, hk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem heterogeneousSamplerSides_continuous_principal {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (K : D → Option ℕ) (L : ℕ) (γ : D → ℝ) (d : D) [Fintype (B d)]
    (hk : K d = none) (e) (he : e ∈ principalCoefficientSlots (G := G) (B := B) h d) :
    monomialScale (fun v : SamplerTupleIndex G B h => (heterogeneousSamplerSides h K L γ v : ℝ)) e.val =
      (L : ℝ) ^ h d := by
  obtain ⟨b, rfl⟩ := (mem_principalCoefficientSlots h d e).mp he
  change monomialScale _ (canonicalPrincipalExponent h d b) = _
  rw [monomialScale_canonicalPrincipal]
  simp only [heterogeneousSamplerSides, hk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ}

abbrev LayerSamplerAxis (I : Fin m → Type*) (n : Fin m → ℕ) :=
  Σ j : Fin m, I j ⊕ Fin (n j)

def layerSamplerDegree (I : Fin m → Type*) (n : Fin m → ℕ) : LayerSamplerAxis I n → ℕ :=
  fun a => a.1.val + 1

abbrev LayerSamplerVariables (G : Type*) (I : Fin m → Type*) (n : Fin m → ℕ)
    (B : LayerSamplerAxis I n → Type*) := SamplerTupleIndex G B (layerSamplerDegree I n)

variable {G : Type*} {I : Fin m → Type*} {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def layerContinuousPrincipalSlots (j : Fin m) (i : I j) :
    Finset (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :=
  principalCoefficientSlots (layerSamplerDegree I n) ⟨j, Sum.inl i⟩

noncomputable def layerIntegerPrincipalSlots (j : Fin m) (i : Fin (n j)) :
    Finset (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :=
  principalCoefficientSlots (layerSamplerDegree I n) ⟨j, Sum.inr i⟩

theorem layerContinuousPrincipalSlots_card (j : Fin m) (i : I j) :
    (layerContinuousPrincipalSlots (G := G) B j i).card = Fintype.card (B ⟨j, Sum.inl i⟩) :=
  principalCoefficientSlots_card _ _ (Nat.zero_lt_succ _)

theorem layerIntegerPrincipalSlots_card (j : Fin m) (i : Fin (n j)) :
    (layerIntegerPrincipalSlots (G := G) B j i).card = Fintype.card (B ⟨j, Sum.inr i⟩) :=
  principalCoefficientSlots_card _ _ (Nat.zero_lt_succ _)

theorem layerContinuousPrincipalSlots_not_constant (j : Fin m) (i : I j) :
    constantCoefficientSlot _ (j.val + 1) ∉ layerContinuousPrincipalSlots (G := G) B j i :=
  constantCoefficientSlot_not_principal _ _ (Nat.zero_lt_succ _)

theorem layerIntegerPrincipalSlots_not_constant (j : Fin m) (i : Fin (n j)) :
    constantCoefficientSlot _ (j.val + 1) ∉ layerIntegerPrincipalSlots (G := G) B j i :=
  constantCoefficientSlot_not_principal _ _ (Nat.zero_lt_succ _)

variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

noncomputable def layerSamplerDenominators : LayerSamplerAxis I n → Option ℕ :=
  fun a => Sum.elim (fun _ => none) (fun i => some (basisAxisScale (b a.1) i)) a.2

noncomputable def layerSamplerWidths (R : Fin m → ℝ) : LayerSamplerAxis I n → ℝ :=
  fun a => principalProfileSize (R a.1) (Fintype.card (B a))

noncomputable def layerSamplerSides (R : Fin m → ℝ) (L : ℕ) : LayerSamplerVariables G I n B → ℕ :=
  heterogeneousSamplerSides (layerSamplerDegree I n) (layerSamplerDenominators U b) L
    (layerSamplerWidths B R)

theorem layerSamplerSides_pos (R : Fin m → ℝ) {L : ℕ} (hL : 0 < L)
    (v : LayerSamplerVariables G I n B) : 0 < layerSamplerSides B U b R L v :=
  heterogeneousSamplerSides_pos _ (fun _ => Nat.zero_lt_succ _) _ hL _ v

theorem layerSamplerSides_le (R : Fin m → ℝ) {L : ℕ} (hL : 0 < L)
    (v : LayerSamplerVariables G I n B) : layerSamplerSides B U b R L v ≤ L :=
  heterogeneousSamplerSides_le _ (fun _ => Nat.zero_lt_succ _) _ hL _ v

theorem layerSamplerSides_integer_principal (R : Fin m → ℝ) (L : ℕ)
    (j : Fin m) (i : Fin (n j)) (e) (he : e ∈ layerIntegerPrincipalSlots (G := G) B j i) :
    monomialScale (fun v : LayerSamplerVariables G I n B => (layerSamplerSides B U b R L v : ℝ)) e.val =
      (integerAxisSideLength (j.val + 1) (basisAxisScale (b j) i) L
        (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card) : ℝ) ^ (j.val + 1) := by
  rw [layerIntegerPrincipalSlots_card]
  exact heterogeneousSamplerSides_integer_principal _ _ L (layerSamplerWidths B R)
    ⟨j, Sum.inr i⟩ rfl e he

theorem layerSamplerSides_continuous_principal (R : Fin m → ℝ) (L : ℕ)
    (j : Fin m) (i : I j) (e) (he : e ∈ layerContinuousPrincipalSlots (G := G) B j i) :
    monomialScale (fun v : LayerSamplerVariables G I n B => (layerSamplerSides B U b R L v : ℝ)) e.val =
      (L : ℝ) ^ (j.val + 1) :=
  heterogeneousSamplerSides_continuous_principal _ _ L (layerSamplerWidths B R)
    ⟨j, Sum.inl i⟩ rfl e he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

noncomputable def layerSamplerTailWidth (R σ : Fin m → ℝ) (j : Fin m) : ℝ :=
  tailProfileSize (R j) (σ j)
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)))

noncomputable def layerSamplerGapWidth (R : Fin m → ℝ) (a : Σ j : Fin m, Fin (n j)) : ℝ :=
  principalProfileSize (R a.1) (layerIntegerPrincipalSlots (G := G) B a.1 a.2).card

noncomputable def layerSamplerScaleBound (R σ : Fin m → ℝ) (L₀ : ℕ) : ℕ :=
  commonPolynomialInitialScale L₀ (layerSamplerTailWidth (G := G) B R σ) *
    commonPolynomialGapRatio (layerSamplerGapWidth (G := G) B R) ^ Fintype.card (Σ j, Fin (n j))

structure LayerSamplerScale (R σ : Fin m → ℝ) where
  value : ℕ
  positive : 0 < value
  width : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) ≤ layerSamplerTailWidth (G := G) B R σ j * value
  gap : ∀ j i, value ^ (j.val + 1) < basisAxisScale (b j) i →
    (principalSamplingGapRatio (layerSamplerGapWidth (G := G) B R ⟨j, i⟩) * value) ^ (j.val + 1) ≤
      basisAxisScale (b j) i

theorem exists_layerSamplerScale (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (L₀ : ℕ) : ∃ S : LayerSamplerScale (G := G) B U b R σ,
      L₀ ≤ S.value ∧ S.value ≤ layerSamplerScaleBound (G := G) B R σ L₀ := by
  obtain ⟨L, hL, hlo, hhi, hw, hg⟩ := exists_common_polynomial_scale
    (fun a : Σ j, Fin (n j) => basisAxisScale (b a.1) a.2) (fun a => a.1.val + 1)
    (layerSamplerGapWidth (G := G) B R) (layerSamplerTailWidth (G := G) B R σ)
    (fun j => tailProfileSize_pos (hR j) (hσ j) _) L₀
  exact ⟨⟨L, hL, hw, fun j i => hg ⟨j, i⟩⟩, hlo, hhi⟩

noncomputable def selectedLayerSamplerScale (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j)
    (hσ : ∀ j, 0 < σ j) (L₀ : ℕ) : LayerSamplerScale (G := G) B U b R σ :=
  (exists_layerSamplerScale (G := G) B U b R σ hR hσ L₀).choose

theorem selectedLayerSamplerScale_bounds (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j)
    (hσ : ∀ j, 0 < σ j) (L₀ : ℕ) :
    L₀ ≤ (selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀).value ∧
      (selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀).value ≤
        layerSamplerScaleBound (G := G) B R σ L₀ :=
  (exists_layerSamplerScale (G := G) B U b R σ hR hσ L₀).choose_spec

noncomputable def layerSamplerBox {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (v : LayerSamplerVariables G I n B) : ℝ := layerSamplerSides B U b R S.value v

theorem layerSamplerBox_one_le {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (v : LayerSamplerVariables G I n B) : 1 ≤ layerSamplerBox B U b S v := by
  have h : 1 ≤ layerSamplerSides B U b R S.value v :=
    Nat.succ_le_of_lt (layerSamplerSides_pos B U b R S.positive v)
  unfold layerSamplerBox
  exact_mod_cast h

theorem layerSamplerBox_le {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    (v : LayerSamplerVariables G I n B) : layerSamplerBox B U b S v ≤ S.value := by
  unfold layerSamplerBox
  exact_mod_cast layerSamplerSides_le B U b R S.positive v

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem principalSamplingGapRatio_antitone {γ δ : ℝ}
    (hγ : 0 < γ) (hγδ : γ ≤ δ) :
    principalSamplingGapRatio δ ≤ principalSamplingGapRatio γ := by
  apply Nat.ceil_mono
  apply max_le_max le_rfl
  exact div_le_div_of_nonneg_left (by positivity) hγ hγδ

namespace VectorPolynomial
open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

noncomputable def layerSamplerWitnessScaleBound (R σ : Fin m → ℝ) (L₀ : ℕ) (W : ℝ) : ℕ :=
  commonPolynomialInitialScale L₀ (layerSamplerTailWidth (G := G) B R σ) *
    commonPolynomialGapRatio (fun a => layerSamplerGapWidth (G := G) B R a / W) ^
      Fintype.card (Σ j, Fin (n j))

theorem exists_layerSamplerWitnessScale
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (L₀ : ℕ) {W : ℝ} (hW : 1 ≤ W) :
    ∃ S : LayerSamplerScale (G := G) B U b R σ,
      L₀ ≤ S.value ∧ S.value ≤ layerSamplerWitnessScaleBound (G := G) B R σ L₀ W ∧
      ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth (G := G) B R ⟨j,i⟩ / 2) *
            ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)) := by
  have hW0 : 0 < W := lt_of_lt_of_le zero_lt_one hW
  let γ := layerSamplerGapWidth (G := G) B R
  have hγ (a : Σ j, Fin (n j)) : 0 < γ a := principalProfileSize_pos (hR a.1) _
  obtain ⟨L, hL, hlo, hhi, hw, hg⟩ := exists_common_polynomial_scale
    (fun a : Σ j, Fin (n j) => basisAxisScale (b a.1) a.2) (fun a => a.1.val + 1)
    (fun a => γ a / W) (layerSamplerTailWidth (G := G) B R σ)
    (fun j => tailProfileSize_pos (hR j) (hσ j) _) L₀
  have hgap (j : Fin m) (i : Fin (n j)) (ha : L ^ (j.val + 1) < basisAxisScale (b j) i) :
      (principalSamplingGapRatio (γ ⟨j,i⟩) * L) ^ (j.val + 1) ≤ basisAxisScale (b j) i := by
    have hm := principalSamplingGapRatio_antitone (div_pos (hγ ⟨j,i⟩) hW0)
      (div_le_self (hγ ⟨j,i⟩).le hW)
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right L hm) _).trans (hg ⟨j,i⟩ ha)
  let S : LayerSamplerScale (G := G) B U b R σ := ⟨L, hL, hw, hgap⟩
  refine ⟨S, hlo, hhi, ?_⟩
  intro j i ha
  have hh := integerAxisPrincipal_width (Nat.zero_lt_succ _) hL
    (div_pos (hγ ⟨j,i⟩) hW0) (hg ⟨j,i⟩ ha)
  have hmul := mul_le_mul_of_nonneg_right hh hW0.le
  have he : ((γ ⟨j,i⟩ / W / 2) *
      ((basisAxisScale (b j) i : ℝ) / (L : ℝ) ^ (j.val + 1))) * W =
      (γ ⟨j,i⟩ / 2) * ((basisAxisScale (b j) i : ℝ) / (L : ℝ) ^ (j.val + 1)) := by
    field_simp
  exact hmul.trans_eq he

theorem layerSamplerWitnessScaleBound_exp_bound
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (L₀ : ℕ) {W P Qt Qg Qw : ℝ}
    (hW : 0 < W) (hP : 0 ≤ P) (hQt : 0 ≤ Qt) (hQg : 0 ≤ Qg) (hQw : 0 ≤ Qw)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hL : (L₀ : ℝ) ≤ Real.exp P)
    (ht : ∀ j, (layerSamplerTailWidth (G := G) B R σ j)⁻¹ ≤ Real.exp Qt)
    (hg : ∀ a, (layerSamplerGapWidth (G := G) B R a)⁻¹ ≤ Real.exp Qg)
    (hw : W ≤ Real.exp Qw) :
    (layerSamplerWitnessScaleBound (G := G) B R σ L₀ W : ℝ) ≤
      Real.exp ((P + Qt + 17) + (Fintype.card (Σ j, Fin (n j)) : ℝ) *
        (P + (Qg + Qw) + 17)) := by
  let γ := layerSamplerGapWidth (G := G) B R
  have hγ (a : Σ j, Fin (n j)) : 0 < γ a := principalProfileSize_pos (hR a.1) _
  have hi := commonPolynomialInitialScale_exp_bound
    (layerSamplerTailWidth (G := G) B R σ) L₀
    (fun j => tailProfileSize_pos (hR j) (hσ j) _) hP hQt hA ht hL
  have hginv (a : Σ j, Fin (n j)) : (γ a / W)⁻¹ ≤ Real.exp (Qg + Qw) := by
    rw [inv_div, div_eq_mul_inv, Real.exp_add]
    calc
      _ ≤ Real.exp Qw * Real.exp Qg := mul_le_mul hw (hg a) (inv_nonneg.mpr (hγ a).le)
        (Real.exp_nonneg _)
      _ = _ := mul_comm _ _
  have hgap := commonPolynomialGapRatio_exp_bound (fun a => γ a / W)
    (fun a => div_pos (hγ a) hW) hP (add_nonneg hQg hQw) hA hginv
  unfold layerSamplerWitnessScaleBound
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ Real.exp (P + Qt + 17) *
        (Real.exp (P + (Qg + Qw) + 17)) ^ Fintype.card (Σ j, Fin (n j)) := by
      apply mul_le_mul hi (pow_le_pow_left₀ (Nat.cast_nonneg _) hgap _) (by positivity)
        (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedShortAxis
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def tailAxisInterpolation {V : Type*} (T : V → ℝ) (K L s : ℕ) (ε : ℝ)
    (e : V →₀ ℕ) : ℝ → ℝ :=
  if L^(s+1) < K then normalizedIntegerInterpolation K 0 (ε / monomialScale T e)
  else integerMassTent K 0

noncomputable def tailAxisInterpolationCap (L s : ℕ) (ε : ℝ) : ℝ :=
  max (2 * (L : ℝ)^s / ε) ((L : ℝ)^(s+1))

noncomputable def tailAxisInterpolationLip (L s : ℕ) (ε : ℝ) : ℝ :=
  max (2 * (probabilityProfileLipschitz : ℝ) * ((L : ℝ)^s)^2 / ε^2)
    (2 * ((L : ℝ)^(s+1))^2)

theorem tailAxisInterpolation_spec {V : Type*} (T : V → ℝ) (hT : ∀ v, 0 < T v)
    (K L s : ℕ) (hK : 0 < K) (hL : 0 < L) (hTL : ∀ v, T v ≤ L) (ε : ℝ) (hε : 0 < ε)
    (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L)
    (e : V →₀ ℕ) (he : e.sum (fun _ n => n) ≤ s) :
    IsIntegerMassInterpolation K (integerAxisTailPMF T hT K L s hK hL hTL ε hε hεL e he)
      (tailAxisInterpolationCap L s ε) (tailAxisInterpolationLip L s ε)
      (tailAxisInterpolation T K L s ε e) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hS := monomialScale_pos T hT e
  have hSL := monomialScale_le_uniform_pow T (fun v => (hT v).le)
    (show (1 : ℝ) ≤ L by exact_mod_cast hL) hTL e he
  by_cases ha : L^(s+1) < K
  · simp only [integerAxisTailPMF, tailAxisInterpolation, ha, ↓reduceDIte, ↓reduceIte]
    apply (normalizedIntegerInterpolation_spec K 0 (ε / monomialScale T e) hKr
      (div_pos hε hS) (integerAxisTail_width T hT hL hTL hε hεL e he ha)).mono
    · apply le_trans _ (le_max_left _ _)
      calc
        2 / (ε / monomialScale T e) = 2 * monomialScale T e / ε := by field_simp
        _ ≤ 2 * (L : ℝ)^s / ε := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hSL (by norm_num)) hε.le
    · apply le_trans _ (le_max_left _ _)
      calc
        2 * (probabilityProfileLipschitz : ℝ) / (ε / monomialScale T e)^2 =
            2 * (probabilityProfileLipschitz : ℝ) * (monomialScale T e)^2 / ε^2 := by field_simp
        _ ≤ 2 * (probabilityProfileLipschitz : ℝ) * ((L : ℝ)^s)^2 / ε^2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hS.le hSL 2) (by positivity)) (sq_nonneg ε)
  · have hbound : (K : ℝ) ≤ (L : ℝ)^(s+1) := by exact_mod_cast (Nat.le_of_not_gt ha)
    simp only [integerAxisTailPMF, tailAxisInterpolation, ha, ↓reduceDIte, ↓reduceIte]
    apply (integerMassTent_spec K hKr 0).mono
    · exact hbound.trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hKr.le hbound 2) (by norm_num)).trans
        (le_max_right _ _)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Module Submodule

variable {D I J V : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (Pz : Fin n → Finset J) (j₀ : J) (h L s : ℕ) (hh : 0 < h) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 1 ≤ T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)
variable (hgap : ∀ i, L ^ h < basisAxisScale b i →
  (principalSamplingGapRatio (principalProfileSize R (Pz i).card) * L) ^ h ≤ basisAxisScale b i)
variable (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ tailProfileSize R σ (Fintype.card J) * L)

noncomputable def allocatedProjectionPMFs : Fin n → J → PMF ℤ :=
  fun i => allocatedIntegerPolynomialCoordinatePMF (Pz i) j₀ h (basisAxisScale b i) L s
    hh (basisAxisScale_pos b i) hL T (fun v => lt_of_lt_of_le zero_lt_one (hT v)) hTL e he
    R σ hR hσ (hgap i) hεL

local notation "intLaws" => allocatedProjectionPMFs W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ hgap hεL

variable (Pc : I → Finset J)

noncomputable def allocatedMixedArrayLaw : Measure ((I → J → ℝ) × (Fin n → J → ℤ)) :=
  independentPolynomialLaw
    (fun i => realDensityMeasure volume (continuousPolynomialDensity e T (Pc i) j₀ R σ))
    (fun i => Measure.pi (fun j => (intLaws i j).toMeasure))

local notation "source" => allocatedMixedArrayLaw W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ hgap hεL Pc

theorem allocatedMixedArrayLaw_probability : IsProbabilityMeasure source := by
  let : ∀ i, IsProbabilityMeasure
      (realDensityMeasure volume (continuousPolynomialDensity e T (Pc i) j₀ R σ)) :=
    fun i => continuousPolynomialDensity_probability e T (fun v => lt_of_lt_of_le zero_lt_one (hT v))
      (Pc i) j₀ hR hσ
  exact independentPolynomialLaw_probability _ _

theorem allocatedMixedArray_quotient_density
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W)
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (hc₀ : ∀ i, j₀ ∉ Pc i) (hz₀ : ∀ i, j₀ ∉ Pz i) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ i j, j ∈ Pz i → monomialScale T (e j) =
      (integerAxisSideLength h (basisAxisScale b i) L (principalProfileSize R (Pz i).card) : ℝ) ^ h)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4) :
    ∃ F : (J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ,
      Measurable F ∧ (∀ y, 0 ≤ F y) ∧ Integrable F (Measure.pi (fun _ : J => μ)) ∧
      (∫ y, F y ∂Measure.pi (fun _ : J => μ)) = 1 ∧
      Measure.map (mixedArrayQuotient W b hb o) source = realDensityMeasure (Measure.pi (fun _ : J => μ)) F := by
  refine scaledArray_quotient_density W b hb o μ e T hT
    (fun i => coefficientProfileCenter (Pc i) (principalProfileSize R (Pc i).card))
    (fun i => coefficientProfileWidth (Pc i) j₀ (R / 4) (principalProfileSize R (Pc i).card)
      (tailProfileSize R σ (Fintype.card J)))
    (fun i => continuousPolynomialDensity_width_pos (Pc i) j₀ hR hσ) intLaws hC hR.le hchart hsmall ?_ ?_
  · intro i j
    exact (allocatedProfile_term_bound (Pc i) j₀ (hc₀ i) hR hσ hσ1 j).trans (by linarith)
  · intro i j k hk
    have hb' := allocatedIntegerCoefficient_bound (Pz i) j₀ h (basisAxisScale b i) L s
      hh (basisAxisScale_pos b i) hL T (fun v => lt_of_lt_of_le zero_lt_one (hT v)) hTL e he
      R σ hR hσ hσ1 (hgap i) hεL (hz₀ i) he₀ (hprincipal i) j hk
    exact hb'.trans (by linarith)

theorem allocatedMixedArray_ae_chart (o : OrthonormalBasis I ℝ W)
    (hc₀ : ∀ i, j₀ ∉ Pc i) (hz₀ : ∀ i, j₀ ∉ Pz i) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ i j, j ∈ Pz i → monomialScale T (e j) =
      (integerAxisSideLength h (basisAxisScale b i) L (principalProfileSize R (Pz i).card) : ℝ) ^ h)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4) :
    ∀ᵐ p ∂source, ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) →
      mixedPolynomialPoint W b o e p.1 p.2 x ∈ standardLatticeSmallBox D := by
  let : ∀ i, IsProbabilityMeasure
      (realDensityMeasure volume (continuousPolynomialDensity e T (Pc i) j₀ R σ)) :=
    fun i => continuousPolynomialDensity_probability e T (fun v => lt_of_lt_of_le zero_lt_one (hT v))
      (Pc i) j₀ hR hσ
  refine independentPolynomialLaw_ae_chart W b o e T _ _ hC hR.le hchart hsmall ?_ ?_
  · intro i
    have hb' := continuousPolynomialDensity_ae_box e T (fun v => lt_of_lt_of_le zero_lt_one (hT v))
      (Pc i) j₀ (hc₀ i) hR hσ hσ1
    filter_upwards [hb'] with a ha
    intro x hx
    exact (ha x hx).trans (by linarith)
  · intro i
    have hb' := allocatedIntegerPolynomial_ae_box (Pz i) j₀ h (basisAxisScale b i) L s
      hh (basisAxisScale_pos b i) hL T (fun v => lt_of_lt_of_le zero_lt_one (hT v)) hTL e he
      R σ hR hσ (hgap i) hεL (hz₀ i) he₀ hσ1 (hprincipal i)
    filter_upwards [hb'] with a ha
    intro x hx
    exact (ha x hx).trans (by linarith)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

noncomputable def allocatedArrayCenters {I J V : Type*} (e : J → V →₀ ℕ) (T : V → ℝ)
    (Pc : I → Finset J) (R : ℝ) (i : I) (j : J) : ℝ :=
  coefficientProfileCenter (Pc i) (principalProfileSize R (Pc i).card) j / monomialScale T (e j)

noncomputable def allocatedArrayWidths {I J V : Type*} [Fintype J] (e : J → V →₀ ℕ) (T : V → ℝ)
    (Pc : I → Finset J) (j₀ : J) (R σ : ℝ) (i : I) (j : J) : ℝ :=
  coefficientProfileWidth (Pc i) j₀ (R / 4) (principalProfileSize R (Pc i).card)
    (tailProfileSize R σ (Fintype.card J)) j / monomialScale T (e j)

theorem allocatedArrayWidths_pos {I J V : Type*} [Fintype J] (e : J → V →₀ ℕ) (T : V → ℝ)
    (hT : ∀ v, 0 < T v) (Pc : I → Finset J) (j₀ : J) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    (i : I) (j : J) : 0 < allocatedArrayWidths e T Pc j₀ R σ i j :=
  div_pos (continuousPolynomialDensity_width_pos (Pc i) j₀ hR hσ j) (monomialScale_pos T hT (e j))

theorem allocatedArrayProfiles_bound {I J V : Type*} [Fintype J] (e : J → V →₀ ℕ) (T : V → ℝ)
    (hT : ∀ v, 1 ≤ T v) (Pc : I → Finset J) (j₀ : J) (hc₀ : ∀ i, j₀ ∉ Pc i)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (i : I) (j : J) :
    |allocatedArrayCenters e T Pc R i j| + allocatedArrayWidths e T Pc j₀ R σ i j ≤ R := by
  apply scaledProfile_div_bound (continuousPolynomialDensity_width_pos (Pc i) j₀ hR hσ j).le
    (one_le_monomialScale T hT (e j))
  exact (allocatedProfile_term_bound (Pc i) j₀ (hc₀ i) hR hσ hσ1 j).trans (by linarith)

theorem allocatedArraySupported_iff_rows {I Z J V : Type*} [Fintype I] [Fintype Z] [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (Pc : I → Finset J) (j₀ : J) (R σ : ℝ)
    (p : Z → J → PMF ℤ) (x : (I → J → ℝ) × (Z → J → ℤ)) :
    mixedArraySupported (allocatedArrayCenters e T Pc R) (allocatedArrayWidths e T Pc j₀ R σ) p x ↔
      (∀ i, continuousPolynomialDensity e T (Pc i) j₀ R σ (x.1 i) ≠ 0) ∧
      (∀ z j, x.2 z j ∈ (p z j).support) :=
  mixedArraySupported_iff_rows _ _ _ _

theorem allocatedArrayLaw_rows {I J V : Type*} [Fintype I] [Fintype J] {n : ℕ}
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v) (Pc : I → Finset J) (j₀ : J)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (p : Fin n → J → PMF ℤ) :
    independentPolynomialLaw
      (fun i => realDensityMeasure volume (continuousPolynomialDensity e T (Pc i) j₀ R σ))
      (fun i => Measure.pi (fun j => (p i j).toMeasure)) =
    mixedScalarArrayLaw (allocatedArrayCenters e T Pc R) (allocatedArrayWidths e T Pc j₀ R σ) p :=
  scaledArrayLaw_rows e T hT _ _ (fun i => continuousPolynomialDensity_width_pos (Pc i) j₀ hR hσ) p

end Erdos3

end

section

namespace Erdos3

open Module Submodule

variable {D I J V : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (Pz : Fin n → Finset J) (j₀ : J) (h L s : ℕ) (hh : 0 < h) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 1 ≤ T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)
variable (hgap : ∀ i, L ^ h < basisAxisScale b i →
  (principalSamplingGapRatio (principalProfileSize R (Pz i).card) * L) ^ h ≤ basisAxisScale b i)
variable (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ tailProfileSize R σ (Fintype.card J) * L)
variable (Pc : I → Finset J)

local notation "intLaws" => allocatedProjectionPMFs W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ hgap hεL

theorem allocatedArrayColumns_chart (o : OrthonormalBasis I ℝ W)
    (hc₀ : ∀ i, j₀ ∉ Pc i) (hz₀ : ∀ i, j₀ ∉ Pz i) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ i j, j ∈ Pz i → monomialScale T (e j) =
      (integerAxisSideLength h (basisAxisScale b i) L (principalProfileSize R (Pz i).card) : ℝ) ^ h)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (j : J) (x : (I → ℝ) × (Fin n → ℤ))
    (hx : mixedCoefficientDensity (fun i => allocatedArrayCenters e T Pc R i j)
      (fun i => allocatedArrayWidths e T Pc j₀ R σ i j) (fun i => intLaws i j) x ≠ 0) :
    normalizedLatticePoint W b (orthonormalMixedChart o x) ∈ standardLatticeSmallBox D := by
  apply mixedCoefficient_small_support W b o hC hR.le hchart hsmall _ _
    (fun i => allocatedArrayWidths_pos e T (fun v => lt_of_lt_of_le zero_lt_one (hT v)) Pc j₀ hR hσ i j)
    (fun i => allocatedArrayProfiles_bound e T hT Pc j₀ hc₀ hR hσ hσ1 i j) _ _ x hx
  intro i k hk
  apply scaledAbs_le_of_bound (one_le_monomialScale T hT (e j))
  exact (allocatedIntegerCoefficient_bound (Pz i) j₀ h (basisAxisScale b i) L s hh
    (basisAxisScale_pos b i) hL T (fun v => lt_of_lt_of_le zero_lt_one (hT v)) hTL e he
    R σ hR hσ hσ1 (hgap i) hεL (hz₀ i) he₀ (hprincipal i) j hk).trans (by linarith)

theorem allocatedArraySupported_polynomial_chart (o : OrthonormalBasis I ℝ W)
    (hc₀ : ∀ i, j₀ ∉ Pc i) (hz₀ : ∀ i, j₀ ∉ Pz i) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ i j, j ∈ Pz i → monomialScale T (e j) =
      (integerAxisSideLength h (basisAxisScale b i) L (principalProfileSize R (Pz i).card) : ℝ) ^ h)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (a : (I → J → ℝ) × (Fin n → J → ℤ))
    (ha : mixedArraySupported (allocatedArrayCenters e T Pc R) (allocatedArrayWidths e T Pc j₀ R σ) intLaws a)
    (x : V → ℝ) (hx : ∀ v, |x v| ≤ T v) :
    mixedPolynomialPoint W b o e a.1 a.2 x ∈ standardLatticeSmallBox D := by
  have hs := (allocatedArraySupported_iff_rows e T Pc j₀ R σ intLaws a).mp ha
  apply mixedPolynomialPoint_small W b o e a.1 a.2 x hC hR.le hchart hsmall
  · intro i
    exact (continuousPolynomialDensity_box e T (fun v => lt_of_lt_of_le zero_lt_one (hT v))
      (Pc i) j₀ (hc₀ i) hR hσ hσ1 (hs.1 i) x hx).trans (by linarith)
  · intro i
    exact (allocatedIntegerPolynomial_box (Pz i) j₀ h (basisAxisScale b i) L s hh
      (basisAxisScale_pos b i) hL T (fun v => lt_of_lt_of_le zero_lt_one (hT v)) hTL e he
      R σ hR hσ (hgap i) hεL (hz₀ i) he₀ hσ1 (hprincipal i) (a.2 i) (hs.2 i) x hx).trans (by linarith)

end Erdos3

end

section

namespace Erdos3

noncomputable def allocatedWidthFloor (R σ : ℝ) (L s a : ℕ) : ℝ :=
  min (R / 4) (min (principalProfileSize R a / 2) (tailProfileSize R σ a)) / (L : ℝ)^s

theorem allocatedWidthFloor_pos {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {L : ℕ} (hL : 0 < L) (s a : ℕ) : 0 < allocatedWidthFloor R σ L s a := by
  unfold allocatedWidthFloor
  exact div_pos (lt_min (by positivity)
    (lt_min (div_pos (principalProfileSize_pos hR a) (by norm_num)) (tailProfileSize_pos hR hσ a)))
    (pow_pos (Nat.cast_pos.mpr hL) _)

theorem allocatedArrayWidths_floor {I J V : Type*} [Fintype J]
    (e : J → V →₀ ℕ) (T : V → ℝ) (hT : ∀ v, 0 < T v)
    (Pc : I → Finset J) (j₀ : J) {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ)
    {L s : ℕ} (hL : 0 < L) (hTL : ∀ v, T v ≤ L)
    (he : ∀ j, (e j).sum (fun _ n => n) ≤ s) (i : I) (j : J) :
    allocatedWidthFloor R σ L s (Fintype.card J) ≤ allocatedArrayWidths e T Pc j₀ R σ i j := by
  classical
  let a := min (R / 4)
    (min (principalProfileSize R (Fintype.card J) / 2) (tailProfileSize R σ (Fintype.card J)))
  have ha : 0 ≤ a := le_of_lt (lt_min (by positivity)
    (lt_min (div_pos (principalProfileSize_pos hR _) (by norm_num)) (tailProfileSize_pos hR hσ _)))
  have hprincipal : principalProfileSize R (Fintype.card J) ≤ principalProfileSize R (Pc i).card := by
    unfold principalProfileSize
    apply div_le_div_of_nonneg_left hR.le (by positivity)
    gcongr
    exact_mod_cast (Pc i).card_le_univ
  have haWidth : a ≤ coefficientProfileWidth (Pc i) j₀ (R / 4)
      (principalProfileSize R (Pc i).card) (tailProfileSize R σ (Fintype.card J)) j := by
    unfold coefficientProfileWidth
    split_ifs
    · exact min_le_left _ _
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
        (div_le_div_of_nonneg_right hprincipal (by norm_num))
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hmono := monomialScale_le_uniform_pow T (fun v => (hT v).le)
    (by exact_mod_cast hL) hTL (e j) (he j)
  have hscale := monomialScale_pos T hT (e j)
  change a / (L : ℝ)^s ≤ coefficientProfileWidth (Pc i) j₀ (R / 4)
    (principalProfileSize R (Pc i).card) (tailProfileSize R σ (Fintype.card J)) j / monomialScale T (e j)
  exact (div_le_div_of_nonneg_left ha hscale hmono).trans
    (div_le_div_of_nonneg_right haWidth hscale.le)

end Erdos3

end

section

namespace Erdos3

theorem allocatedProfile_inverse_power_bounds (a : ℕ) {R σ X : ℝ}
    (hR : 0 < R) (hσ : 0 < σ) (hX : 8 ≤ X)
    (hRX : R⁻¹ ≤ X) (hσX : σ⁻¹ ≤ X) (haX : (a : ℝ) + 1 ≤ X) :
    (R / 4)⁻¹ ≤ X^2 ∧ (principalProfileSize R a)⁻¹ ≤ X^3 ∧
      (principalProfileSize R a / 2)⁻¹ ≤ X^4 ∧ (tailProfileSize R σ a)⁻¹ ≤ X^4 := by
  have hX0 : 0 ≤ X := by linarith
  have h2 : (2 : ℝ) ≤ X := by linarith
  have h4 : (4 : ℝ) ≤ X := by linarith
  have hp0 : 0 ≤ (principalProfileSize R a)⁻¹ := inv_nonneg.mpr (principalProfileSize_pos hR a).le
  have hprincipal : (principalProfileSize R a)⁻¹ ≤ X^3 := by
    unfold principalProfileSize
    rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ X * X * X := by gcongr
      _ = _ := by ring
  refine ⟨?_, hprincipal, ?_, ?_⟩
  · rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ X * X := by gcongr
      _ = _ := by ring
  · rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ X * X^3 := by gcongr
      _ = _ := by ring
  · unfold tailProfileSize
    rw [inv_div, div_eq_mul_inv, mul_inv_rev]
    calc
      _ ≤ X * X * (X * X) := by gcongr
      _ = _ := by ring

theorem allocatedWidthFloor_inverse_power_bound (L s m a : ℕ) (hs : s ≤ m)
    {R σ X : ℝ} (hR : 0 < R) (hσ : 0 < σ) (hX : 8 ≤ X)
    (hRX : R⁻¹ ≤ X) (hσX : σ⁻¹ ≤ X) (haX : (a : ℝ) + 1 ≤ X) (hLX : (L : ℝ) ≤ X) :
    (allocatedWidthFloor R σ L s a)⁻¹ ≤ X^(m+4) := by
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨hρ, _, hγ, hε⟩ := allocatedProfile_inverse_power_bounds a hR hσ hX hRX hσX haX
  have hmin : (min (R/4) (min (principalProfileSize R a / 2) (tailProfileSize R σ a)))⁻¹ ≤ X^4 :=
    inv_min_le_of_inv_le (hρ.trans (pow_le_pow_right₀ hX1 (by norm_num)))
      (inv_min_le_of_inv_le hγ hε)
  have hLs : (L : ℝ)^s ≤ X^m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hLX s).trans (pow_le_pow_right₀ hX1 hs)
  have hγ0 := (principalProfileSize_pos hR a).le
  have hε0 := (tailProfileSize_pos hR hσ a).le
  have hmin0 : 0 ≤ (min (R/4) (min (principalProfileSize R a / 2) (tailProfileSize R σ a)))⁻¹ := by
    positivity
  rw [allocatedWidthFloor, inv_div, div_eq_mul_inv]
  calc
    _ ≤ X^m * X^4 := by gcongr
    _ = _ := (pow_add _ _ _).symm

end Erdos3

end

section

namespace Erdos3

theorem allocatedProfile_inverse_exp_bounds (a : ℕ) {R σ P : ℝ}
    (hP : 0 ≤ P) (hR : 0 < R) (hσ : 0 < σ)
    (hRP : R⁻¹ ≤ Real.exp P) (hσP : σ⁻¹ ≤ Real.exp P) (haP : (a : ℝ) ≤ P) :
    (R / 4)⁻¹ ≤ Real.exp (4 * (P + 8)) ∧
      (principalProfileSize R a)⁻¹ ≤ Real.exp (4 * (P + 8)) ∧
      (principalProfileSize R a / 2)⁻¹ ≤ Real.exp (4 * (P + 8)) ∧
      (tailProfileSize R σ a)⁻¹ ≤ Real.exp (4 * (P + 8)) := by
  let X := Real.exp (P + 8)
  have hPX : Real.exp P ≤ X := Real.exp_le_exp.mpr (by linarith)
  have hX : 8 ≤ X := by dsimp [X]; linarith [Real.add_one_le_exp (P+8)]
  have hX1 : 1 ≤ X := by linarith
  have haX : (a : ℝ) + 1 ≤ X :=
    (by linarith [Real.add_one_le_exp P] : (a : ℝ) + 1 ≤ Real.exp P).trans hPX
  obtain ⟨hρ, hγ, hγ2, hε⟩ := allocatedProfile_inverse_power_bounds a hR hσ hX
    (hRP.trans hPX) (hσP.trans hPX) haX
  have he : X^4 = Real.exp (4*(P+8)) := by simp only [X, ← Real.exp_nat_mul, Nat.cast_ofNat]
  rw [← he]
  exact ⟨hρ.trans (pow_le_pow_right₀ hX1 (by norm_num)),
    hγ.trans (pow_le_pow_right₀ hX1 (by norm_num)), hγ2, hε⟩

theorem allocatedWidthFloor_inverse_exp_bound (L s m a : ℕ) (hs : s ≤ m)
    {R σ P : ℝ} (hP : 0 ≤ P) (hR : 0 < R) (hσ : 0 < σ)
    (hRP : R⁻¹ ≤ Real.exp P) (hσP : σ⁻¹ ≤ Real.exp P)
    (haP : (a : ℝ) ≤ P) (hLP : (L : ℝ) ≤ Real.exp P) :
    (allocatedWidthFloor R σ L s a)⁻¹ ≤ Real.exp (((m : ℝ)+4)*(P+8)) := by
  let X := Real.exp (P+8)
  have hPX : Real.exp P ≤ X := Real.exp_le_exp.mpr (by linarith)
  have hX : 8 ≤ X := by dsimp [X]; linarith [Real.add_one_le_exp (P+8)]
  have haX : (a : ℝ)+1 ≤ X :=
    (by linarith [Real.add_one_le_exp P] : (a : ℝ)+1 ≤ Real.exp P).trans hPX
  have h := allocatedWidthFloor_inverse_power_bound L s m a hs hR hσ hX
    (hRP.trans hPX) (hσP.trans hPX) haX (hLP.trans hPX)
  simpa only [X, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_ofNat] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def allocatedScaleLog (P : ℝ) : ℝ := (1+P^2)*(5*P+49)

theorem allocatedScaleLog_nonneg {P : ℝ} (hP : 0 ≤ P) : 0 ≤ allocatedScaleLog P := by
  unfold allocatedScaleLog
  positivity

theorem le_allocatedScaleLog {P : ℝ} (hP : 0 ≤ P) : P ≤ allocatedScaleLog P := by
  have h : 0 ≤ P^2*(5*P+49) := by positivity
  unfold allocatedScaleLog
  nlinarith

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem layerSamplerWidths_inverse_exp_bounds (R σ : Fin m → ℝ) {P : ℝ}
    (hP : 0 ≤ P) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P) :
    (∀ j, (layerSamplerTailWidth (G := G) B R σ j)⁻¹ ≤ Real.exp (4*(P+8))) ∧
      (∀ a, (layerSamplerGapWidth (G := G) B R a)⁻¹ ≤ Real.exp (4*(P+8))) := by
  constructor
  · intro j
    exact (allocatedProfile_inverse_exp_bounds _ hP (hR j) (hσ j) (hRP j) (hσP j) (hcount j)).2.2.2
  · intro a
    have hc : ((layerIntegerPrincipalSlots (G := G) B a.1 a.2).card : ℝ) ≤ P :=
      (Nat.cast_le.mpr (Finset.card_le_univ _)).trans (hcount a.1)
    exact (allocatedProfile_inverse_exp_bounds _ hP (hR a.1) (hσ a.1)
      (hRP a.1) (hσP a.1) hc).2.1

theorem layerSamplerScaleBound_exp (R σ : Fin m → ℝ) (L₀ : ℕ) {P : ℝ}
    (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hL₀ : (L₀ : ℝ) ≤ Real.exp P) :
    (layerSamplerScaleBound (G := G) B R σ L₀ : ℝ) ≤ Real.exp (allocatedScaleLog P) := by
  obtain ⟨ht, hg⟩ := layerSamplerWidths_inverse_exp_bounds B R σ hP hR hσ hRP hσP hcount
  have hinit := commonPolynomialInitialScale_exp_bound (layerSamplerTailWidth (G := G) B R σ) L₀
    (fun j => tailProfileSize_pos (hR j) (hσ j) _) hP (by positivity) hA ht hL₀
  have hgap := commonPolynomialGapRatio_exp_bound (layerSamplerGapWidth (G := G) B R)
    (fun a => principalProfileSize_pos (hR a.1) _) hP (by positivity) hA hg
  have haxes : (Fintype.card (Σ j : Fin m, Fin (n j)) : ℝ) ≤ P^2 := by
    calc
      _ = ∑ j : Fin m, (n j : ℝ) := by simp [Fintype.card_sigma, Nat.cast_sum]
      _ ≤ ∑ _j : Fin m, P := Finset.sum_le_sum (fun j _ => hn j)
      _ = (m : ℝ)*P := by simp
      _ ≤ P^2 := by nlinarith
  have hp := pow_le_exp_mul_of_le_exp (Nat.cast_nonneg _) hgap (by positivity)
    (Fintype.card (Σ j : Fin m, Fin (n j))) haxes
  simp only [layerSamplerScaleBound, Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ Real.exp (P+4*(P+8)+17) * Real.exp (P^2*(P+4*(P+8)+17)) := by gcongr
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold allocatedScaleLog; ring

theorem selectedLayerSamplerScale_exp_bound
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (L₀ : ℕ)
    {P : ℝ} (hP : 0 ≤ P) (hm : (m : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hL₀ : (L₀ : ℝ) ≤ Real.exp P) :
    ((selectedLayerSamplerScale (G := G) B U b R σ hR hσ L₀).value : ℝ) ≤
      Real.exp (allocatedScaleLog P) :=
  (Nat.cast_le.mpr (selectedLayerSamplerScale_bounds B U b R σ hR hσ L₀).2).trans
    (layerSamplerScaleBound_exp B R σ L₀ hP hm hn hR hσ hRP hσP hcount hA hL₀)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

theorem heterogeneousSamplerSides_long_or_bounded {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (K : D → Option ℕ) (γ : D → ℝ)
    {L T : ℕ} (hT : 0 < T) (hTL : T ≤ L) (v : SamplerTupleIndex G B h) :
    T ≤ heterogeneousSamplerSides h K L γ v ∨
      ∃ (d : D) (b : B d) (r : Fin (h d)) (k : ℕ),
        v = .inr ⟨d, b, r⟩ ∧ K d = some k ∧ k ≤ integerAxisShortBound (h d) T (γ d) := by
  rcases v with g | ⟨d, b, r⟩
  · exact Or.inl hTL
  · cases hk : K d with
    | none =>
      left
      simpa only [heterogeneousSamplerSides, hk] using hTL
    | some k =>
      rcases integerAxisSideLength_long_or_bounded (K := k) (γ := γ d) (hh d) hT hTL with hl | hs
      · left
        simpa only [heterogeneousSamplerSides, hk] using hl
      · exact Or.inr ⟨d, b, r, k, rfl, hk, hs⟩

namespace VectorPolynomial

theorem selectedLayerSampler_integer_side_dichotomy {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (R σ : Fin m → ℝ) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (L₀ : ℕ) {T : ℕ} (hT : 0 < T) (hTL : T ≤ L₀) {P t : ℝ}
    (hP : 0 ≤ P) (ht : 0 ≤ t) (hTt : (T : ℝ) ≤ Real.exp t)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (j : Fin m) (i : Fin (n j)) (b : B ⟨j, .inr i⟩) (r : Fin (j.val+1)) :
    let S := selectedLayerSamplerScale (G := G) B U basis R σ hR hσ L₀
    T ≤ layerSamplerSides (G := G) B U basis R S.value (.inr ⟨⟨j, .inr i⟩, b, r⟩) ∨
      (basisAxisScale (basis j) i : ℝ) ≤ Real.exp (4*(P+8)+2+m*(t+1)) := by
  let S := selectedLayerSamplerScale (G := G) B U basis R σ hR hσ L₀
  let γ := principalProfileSize (R j) (Fintype.card (B ⟨j, .inr i⟩))
  have hγ : 0 < γ := principalProfileSize_pos (hR j) _
  have hγP : γ⁻¹ ≤ Real.exp (4*(P+8)) := by
    have hg := (layerSamplerWidths_inverse_exp_bounds (G := G) B R σ hP hR hσ hRP hσP hcount).2 ⟨j, i⟩
    simpa only [layerSamplerGapWidth, layerIntegerPrincipalSlots_card] using hg
  have hTS : T ≤ S.value := hTL.trans (selectedLayerSamplerScale_bounds B U basis R σ hR hσ L₀).1
  change T ≤ integerAxisSideLength (j.val+1) (basisAxisScale (basis j) i) S.value γ ∨ _
  rcases integerAxisSideLength_long_or_bounded (γ := γ) (K := basisAxisScale (basis j) i)
    (Nat.zero_lt_succ _) hT hTS with hl | hs
  · exact Or.inl hl
  · right
    calc
      (basisAxisScale (basis j) i : ℝ) ≤ integerAxisShortBound (j.val+1) T γ := by exact_mod_cast hs
      _ ≤ Real.exp (4*(P+8)+2+(j.val+1)*(t+1)) := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          integerAxisShortBound_le_exp (j.val+1) T hγ (by positivity) hγP hTt
      _ ≤ Real.exp (4*(P+8)+2+m*(t+1)) := by
        apply Real.exp_le_exp.mpr
        have hj : ((j.val+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast j.isLt
        push_cast at hj
        nlinarith

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedRealPoint
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (o : OrthonormalBasis I ℝ W)

noncomputable def mixedRealPoint : ((I → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ D :=
  (normalizedOrthogonalChart W b).symm.toLinearMap.comp
    ((orthonormalChart o).toLinearMap.prodMap (LinearMap.id))

theorem mixedRealPoint_integer (u : I → ℝ) (z : Fin n → ℤ) :
    mixedRealPoint W b o (u, fun i => (z i : ℝ) / basisAxisScale b i) =
      normalizedLatticePoint W b (orthonormalMixedChart o (u, z)) := rfl

theorem mixedRealPoint_norm_le {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (u : I → ℝ) (z : Fin n → ℝ) (hu : ∀ i, |u i| ≤ R) (hz : ∀ i, |z i| ≤ R) :
    ‖mixedRealPoint W b o (u, z)‖ ≤ C * (((Fintype.card I : ℝ) + 1) * R) := by
  have hu' : ‖u‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr (by simpa only [Real.norm_eq_abs] using hu)
  have hz' : ‖z‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr (by simpa only [Real.norm_eq_abs] using hz)
  have ho := (orthonormalChart_norm_le o u).trans (mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _))
  have hp : ‖(orthonormalChart o u, z)‖ ≤ ((Fintype.card I : ℝ) + 1) * R := by
    rw [Prod.norm_def]
    apply max_le <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  exact (hchart _).trans (mul_le_mul_of_nonneg_left hp hC)

theorem mixedRealPoint_scaled_coordinate_bound {C R S : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hS : 0 < S)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (u : I → ℝ) (z : Fin n → ℝ) (hu : ∀ i, |u i| * S ≤ R) (hz : ∀ i, |z i| * S ≤ R) (d : D) :
    |mixedRealPoint W b o (u, z) d| ≤ C * (((Fintype.card I : ℝ) + 1) * R) / S := by
  apply (le_div_iff₀ hS).mpr
  have hscale := mixedRealPoint_norm_le W b o hC hR hchart (S • u) (S • z)
    (fun i => by simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hS, mul_comm] using hu i)
    (fun i => by simpa only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hS, mul_comm] using hz i)
  have he : mixedRealPoint W b o (S • u, S • z) = S • mixedRealPoint W b o (u, z) :=
    (mixedRealPoint W b o).map_smul S (u, z)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hS] at hscale
  have hd : |mixedRealPoint W b o (u, z) d| ≤ ‖mixedRealPoint W b o (u, z)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (mixedRealPoint W b o (u, z)) d
  exact (mul_le_mul_of_nonneg_right hd hS.le).trans (by simpa only [mul_comm] using hscale)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.IntegerPolynomialInterpolation
noncomputable section
namespace OAI

section

namespace Erdos3

variable {J V : Type*} [Fintype J]

noncomputable def integerPolynomialInterpolation (P : Finset J) (j₀ : J) (h K L s : ℕ)
    (T : V → ℝ) (e : J → V →₀ ℕ) (ρ γ ε : ℝ) (j : J) : ℝ → ℝ := by
  classical
  exact if j = j₀ then constantIntegerInterpolation K ρ
    else if j ∈ P then principalAxisInterpolation h K L γ
    else tailAxisInterpolation T K L s ε (e j)

noncomputable def integerPolynomialInterpolationCap (h L s : ℕ) (ρ γ ε : ℝ) : ℝ :=
  max (constantIntegerInterpolationCap ρ)
    (max (principalAxisInterpolationCap h L γ) (tailAxisInterpolationCap L s ε))

noncomputable def integerPolynomialInterpolationLip (h L s : ℕ) (ρ γ ε : ℝ) : ℝ :=
  max (constantIntegerInterpolationLip ρ)
    (max (principalAxisInterpolationLip h L γ) (tailAxisInterpolationLip L s ε))

omit [Fintype J] in
theorem integerPolynomialInterpolation_spec (P : Finset J) (j₀ : J) (h K L s : ℕ)
    (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
    (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
    (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
    (ρ γ ε : ℝ) (hρ : 0 < ρ) (hγ : 0 < γ) (hε : 0 < ε)
    (hgap : L^h < K → (principalSamplingGapRatio γ * L)^h ≤ K)
    (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ ε * L) (j : J) :
    IsIntegerMassInterpolation K
      (integerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL e he
        ρ γ ε hρ hγ hε hgap hεL j)
      (integerPolynomialInterpolationCap h L s ρ γ ε)
      (integerPolynomialInterpolationLip h L s ρ γ ε)
      (integerPolynomialInterpolation P j₀ h K L s T e ρ γ ε j) := by
  classical
  by_cases hj : j = j₀
  · simp only [integerPolynomialCoordinatePMF, integerPolynomialInterpolation, hj, ↓reduceIte]
    exact (constantIntegerInterpolation_spec K ρ (by exact_mod_cast hK) hρ).mono
      (le_max_left _ _) (le_max_left _ _)
  · by_cases hp : j ∈ P
    · simp only [integerPolynomialCoordinatePMF, integerPolynomialInterpolation, hj, hp, ↓reduceIte]
      exact (principalAxisInterpolation_spec h K L hh hK hL γ hγ hgap).mono
        ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [integerPolynomialCoordinatePMF, integerPolynomialInterpolation, hj, hp, ↓reduceIte]
      exact (tailAxisInterpolation_spec T hT K L s hK hL hTL ε hε hεL (e j) (he j)).mono
        ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedRealCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped NNReal

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (o : OrthonormalBasis I ℝ W)

noncomputable def mixedRealCoordinates :
    EuclideanSpace ℝ D →ₗ[ℝ] ((I → ℝ) × (Fin n → ℝ)) :=
  ((orthonormalChart o).symm.toLinearMap.prodMap LinearMap.id).comp
    (normalizedOrthogonalChart W b).toLinearMap

theorem mixedRealCoordinates_point (x : (I → ℝ) × (Fin n → ℝ)) :
    mixedRealCoordinates W b o (mixedRealPoint W b o x) = x := by
  change ((orthonormalChart o).symm
      ((normalizedOrthogonalChart W b) ((normalizedOrthogonalChart W b).symm
        ((orthonormalChart o) x.1, x.2))).1,
    ((normalizedOrthogonalChart W b) ((normalizedOrthogonalChart W b).symm
        ((orthonormalChart o) x.1, x.2))).2) = x
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

theorem mixedRealPoint_coordinates (x : EuclideanSpace ℝ D) :
    mixedRealPoint W b o (mixedRealCoordinates W b o x) = x := by
  change (normalizedOrthogonalChart W b).symm
    ((orthonormalChart o) ((orthonormalChart o).symm ((normalizedOrthogonalChart W b) x).1),
      ((normalizedOrthogonalChart W b) x).2) = x
  simp only [ContinuousLinearEquiv.apply_symm_apply, Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply]

theorem mixedRealCoordinates_integer (u : I → ℝ) (z : Fin n → ℤ) :
    mixedRealCoordinates W b o (normalizedLatticePoint W b (orthonormalMixedChart o (u, z))) =
      (u, fun i => (z i : ℝ) / basisAxisScale b i) := by
  rw [← mixedRealPoint_integer W b o]
  exact mixedRealCoordinates_point W b o _

theorem mixedRealCoordinates_norm_le (x : EuclideanSpace ℝ D) :
    ‖mixedRealCoordinates W b o x‖ ≤ ‖normalizedOrthogonalChart W b x‖ := by
  change ‖((orthonormalChart o).symm ((normalizedOrthogonalChart W b) x).1,
    ((normalizedOrthogonalChart W b) x).2)‖ ≤ _
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le_max (orthonormalChart_symm_norm_le o _) le_rfl

theorem mixedRealCoordinates_lipschitz {C : ℝ≥0}
    (hC : ∀ x, ‖normalizedOrthogonalChart W b x‖ ≤ C * ‖x‖) :
    LipschitzWith C (mixedRealCoordinates W b o) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact (mixedRealCoordinates_norm_le W b o _).trans (hC _)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedCoefficientRemainder
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

theorem normalizedLatticePoint_sub_mem_of_mk_eq {D : Type*} [Fintype D] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (u : W) (x : W × (Fin n → ℤ))
    (hx : QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u =
      normalizedLatticeQuotient W b hb x) :
    u.val - normalizedLatticePoint W b x ∈ standardEuclideanLattice D := by
  let z := latticeBasisEquiv (projectedIntegerLattice W) b hb x.2
  have hm : (u - (x.1 - projectedLatticeShift (standardEuclideanLattice D) W z)).val ∈
      standardEuclideanLattice D := QuotientAddGroup.eq_iff_sub_mem.mp hx
  rw [normalizedLatticePoint_eq_sheet W b hb]
  change u.val - latticeSheetPoint W z.val x.1 ∈ standardEuclideanLattice D
  rw [latticeSheetPoint_reconstruction (standardEuclideanLattice D) W z x.1]
  convert (standardEuclideanLattice D).sub_mem hm
    (projectedLatticeLift (standardEuclideanLattice D) W z).property using 1
  simp only [Submodule.coe_sub]
  abel

namespace VectorPolynomial

theorem euclideanCoefficientEquiv_mk {K : Type*} {m : ℕ} {J : Fin m → Type*}
    [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (c : CoefficientArray (K := K) U) (j : Fin m) (d : BoundedCoefficientExponent K (j.val + 1)) :
    euclideanCoefficientEquiv U (QuotientAddGroup.mk' (coefficientIntegerLattice U) c) j d =
      QuotientAddGroup.mk' _ ((euclideanSubspaceArrayEquiv (U j)).symm (fun _ => c ⟨j, d⟩)) := by
  apply (euclideanSubspaceTorusEquiv (U j)).injective
  rw [euclideanCoefficientEquiv_apply, AddEquiv.apply_symm_apply,
    euclideanSubspaceTorusEquiv_mk, ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem canonicalCoefficientSample_integer_remainder {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (a : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (hc : canonicalCoefficientSample U b hb o a = QuotientAddGroup.mk' (coefficientIntegerLattice U) c)
    (j : Fin m) (d : BoundedCoefficientExponent K (j.val + 1)) (i : J j) :
    ∃ z : ℤ, (c ⟨j, d⟩).val i - normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (orthonormalMixedChart (o j) (mixedArrayRegroup (I j) (Fin (n j)) _ (a j) d)) i = z := by
  have he := congrArg (fun y => euclideanCoefficientEquiv U y j d) hc
  simp only [canonicalCoefficientSample, AddEquiv.apply_symm_apply, euclideanCoefficientEquiv_mk] at he
  have hm := normalizedLatticePoint_sub_mem_of_mk_eq (euclideanSubspace (U j)) (b j) (hb j)
    ((euclideanSubspaceArrayEquiv (U j)).symm (fun _ => c ⟨j, d⟩)) _ he.symm
  obtain ⟨z, hz⟩ := (mem_standardEuclideanLattice (J j) _).mp hm i
  exact ⟨z, hz.symm⟩

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedQuotientSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule

variable {D I J V : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (Pz : Fin n → Finset J) (j₀ : J) (h L s : ℕ) (hh : 0 < h) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 1 ≤ T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)
variable (hgap : ∀ i, L ^ h < basisAxisScale b i →
  (principalSamplingGapRatio (principalProfileSize R (Pz i).card) * L) ^ h ≤ basisAxisScale b i)
variable (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ tailProfileSize R σ (Fintype.card J) * L)
variable (Pc : I → Finset J)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W)

local notation "intLaws" => allocatedProjectionPMFs W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ hgap hεL
local notation "source" => allocatedMixedArrayLaw W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ hgap hεL Pc

noncomputable def allocatedQuotientDensity :
    (J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) → ℝ :=
  canonicalArrayDensity W b hb o (allocatedArrayCenters e T Pc R)
    (allocatedArrayWidths e T Pc j₀ R σ) intLaws

local notation "density" => allocatedQuotientDensity W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ hgap hεL Pc hb o

theorem allocatedQuotientDensity_measurable : Measurable density :=
  canonicalArrayDensity_measurable W b hb o _ _ _

theorem allocatedQuotientDensity_spec
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (μ : Measure (W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (hc₀ : ∀ i, j₀ ∉ Pc i) (hz₀ : ∀ i, j₀ ∉ Pz i) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ i j, j ∈ Pz i → monomialScale T (e j) =
      (integerAxisSideLength h (basisAxisScale b i) L (principalProfileSize R (Pz i).card) : ℝ) ^ h)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4) :
    Measurable density ∧ (∀ y, 0 ≤ density y) ∧ Integrable density (Measure.pi (fun _ : J => μ)) ∧
      (∫ y, density y ∂Measure.pi (fun _ : J => μ)) = 1 ∧
      Measure.map (mixedArrayQuotient W b hb o) source = realDensityMeasure (Measure.pi (fun _ : J => μ)) density := by
  have hT0 : ∀ v, 0 < T v := fun v => lt_of_lt_of_le zero_lt_one (hT v)
  have hw := allocatedArrayWidths_pos e T hT0 Pc j₀ hR hσ
  have hs := allocatedArrayColumns_chart W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ
    hgap hεL Pc o hc₀ hz₀ he₀ hσ1 hprincipal hC hchart hsmall
  have hm := canonicalArrayDensity_mass W b hb o μ (allocatedArrayCenters e T Pc R)
    (allocatedArrayWidths e T Pc j₀ R σ) hw intLaws hs
  refine ⟨canonicalArrayDensity_measurable W b hb o _ _ _,
    canonicalArrayDensity_nonneg W b hb o _ _ hw _, hm.1, hm.2, ?_⟩
  unfold allocatedMixedArrayLaw
  rw [allocatedArrayLaw_rows e T hT0 Pc j₀ hR hσ intLaws]
  exact canonicalArrayDensity_law W b hb o μ _ _ hw intLaws hs

theorem allocatedQuotientDensity_recover
    (hc₀ : ∀ i, j₀ ∉ Pc i) (hz₀ : ∀ i, j₀ ∉ Pz i) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ i j, j ∈ Pz i → monomialScale T (e j) =
      (integerAxisSideLength h (basisAxisScale b i) L (principalProfileSize R (Pz i).card) : ℝ) ^ h)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    {y : J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup} (hy : density y ≠ 0) :
    ∃! a : (I → J → ℝ) × (Fin n → J → ℤ),
      (mixedArrayQuotient W b hb o a = y ∧ mixedArrayInChart W b o a ∧
        mixedArraySupported (allocatedArrayCenters e T Pc R) (allocatedArrayWidths e T Pc j₀ R σ) intLaws a) ∧
      ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) → mixedPolynomialPoint W b o e a.1 a.2 x ∈ standardLatticeSmallBox D := by
  obtain ⟨a, ha, hu⟩ := canonicalArrayDensity_recover_unique W b hb o
    (allocatedArrayCenters e T Pc R) (allocatedArrayWidths e T Pc j₀ R σ) intLaws hy
  refine ⟨a, ⟨ha, ?_⟩, fun z hz => hu z hz.1⟩
  exact allocatedArraySupported_polynomial_chart W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ
    hgap hεL Pc o hc₀ hz₀ he₀ hσ1 hprincipal hC hchart hsmall a ha.2.2

theorem allocatedQuotientDensity_nonzero_iff
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)]
    (hc₀ : ∀ i, j₀ ∉ Pc i) (hz₀ : ∀ i, j₀ ∉ Pz i) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ i j, j ∈ Pz i → monomialScale T (e j) =
      (integerAxisSideLength h (basisAxisScale b i) L (principalProfileSize R (Pz i).card) : ℝ) ^ h)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (y : J → W ⧸ (latticeSection (standardEuclideanLattice D) W).toAddSubgroup) :
    density y ≠ 0 ↔ ∃ a : (I → J → ℝ) × (Fin n → J → ℤ),
      (mixedArrayQuotient W b hb o a = y ∧ mixedArrayInChart W b o a ∧
        mixedArraySupported (allocatedArrayCenters e T Pc R) (allocatedArrayWidths e T Pc j₀ R σ) intLaws a) ∧
      ∀ x : V → ℝ, (∀ v, |x v| ≤ T v) → mixedPolynomialPoint W b o e a.1 a.2 x ∈ standardLatticeSmallBox D := by
  constructor
  · intro hy
    exact (allocatedQuotientDensity_recover W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ
      hgap hεL Pc hb o hc₀ hz₀ he₀ hσ1 hprincipal hC hchart hsmall hy).exists
  · rintro ⟨a, ha, _⟩
    exact (canonicalArrayDensity_nonzero_iff W b hb o _ _ intLaws y).mpr ⟨a, ha⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerInterpolationExpBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem constantIntegerInterpolation_power_bounds {X ρ : ℝ}
    (hX : 8 ≤ X) (hA : (probabilityProfileLipschitz : ℝ) ≤ X)
    (hρ : 0 < ρ) (hρX : ρ⁻¹ ≤ X) :
    constantIntegerInterpolationCap ρ ≤ X^3 ∧ constantIntegerInterpolationLip ρ ≤ X^7 := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h2 : (2 : ℝ) ≤ X := by linarith
  have hc : constantIntegerInterpolationCap ρ ≤ X^3 := by
    unfold constantIntegerInterpolationCap
    rw [div_eq_mul_inv]
    calc
      _ ≤ X * X * X := by gcongr
      _ = _ := by ring
  refine ⟨hc, ?_⟩
  unfold constantIntegerInterpolationLip
  apply max_le
  · have ht : 2 * (probabilityProfileLipschitz : ℝ) / ρ^2 ≤ X^4 := by
      rw [div_eq_mul_inv, ← inv_pow]
      calc
        _ ≤ X * X * X^2 := by gcongr
        _ = _ := by ring
    exact ht.trans (pow_le_pow_right₀ hX1 (by norm_num))
  · have hc0 : 0 ≤ constantIntegerInterpolationCap ρ := by
      unfold constantIntegerInterpolationCap
      positivity
    calc
      _ ≤ X * (X^3)^2 := by gcongr
      _ = _ := by ring

theorem principalAxisInterpolation_power_bounds (h L : ℕ) {X γ : ℝ}
    (hX : 8 ≤ X) (hA : (probabilityProfileLipschitz : ℝ) ≤ X)
    (hγ : 0 < γ) (hγX : γ⁻¹ ≤ X) (hL : (L : ℝ)^h ≤ X) :
    principalAxisInterpolationCap h L γ ≤ X^3 ∧ principalAxisInterpolationLip h L γ ≤ X^7 := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h2 : (2 : ℝ) ≤ X := by linarith
  have h4 : (4 : ℝ) ≤ X := by linarith
  have hX3 : X ≤ X^3 := by simpa only [pow_one] using (pow_le_pow_right₀ hX1 (show 1 ≤ 3 by norm_num))
  constructor
  · unfold principalAxisInterpolationCap
    apply max_le
    · rw [div_eq_mul_inv]
      calc
        _ ≤ X * X * X := by gcongr
        _ = _ := by ring
    · exact hL.trans hX3
  · unfold principalAxisInterpolationLip
    apply max_le
    · have ht : 8 * (probabilityProfileLipschitz : ℝ) * ((L : ℝ)^h)^2 / γ^2 ≤ X^6 := by
        rw [div_eq_mul_inv, ← inv_pow]
        calc
          _ ≤ X * X * X^2 * X^2 := by gcongr
          _ = _ := by ring
      exact ht.trans (pow_le_pow_right₀ hX1 (by norm_num))
    · have ht : 2 * ((L : ℝ)^h)^2 ≤ X^3 := by
        calc
          _ ≤ X * X^2 := by gcongr
          _ = _ := by ring
      exact ht.trans (pow_le_pow_right₀ hX1 (by norm_num))

theorem tailAxisInterpolation_power_bounds (L s : ℕ) {X ε : ℝ}
    (hX : 8 ≤ X) (hA : (probabilityProfileLipschitz : ℝ) ≤ X)
    (hε : 0 < ε) (hεX : ε⁻¹ ≤ X) (hL : (L : ℝ)^s ≤ X) (hL1 : (L : ℝ)^(s+1) ≤ X) :
    tailAxisInterpolationCap L s ε ≤ X^3 ∧ tailAxisInterpolationLip L s ε ≤ X^7 := by
  have hX0 : 0 ≤ X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h2 : (2 : ℝ) ≤ X := by linarith
  have hX3 : X ≤ X^3 := by simpa only [pow_one] using (pow_le_pow_right₀ hX1 (show 1 ≤ 3 by norm_num))
  constructor
  · unfold tailAxisInterpolationCap
    apply max_le
    · rw [div_eq_mul_inv]
      calc
        _ ≤ X * X * X := by gcongr
        _ = _ := by ring
    · exact hL1.trans hX3
  · unfold tailAxisInterpolationLip
    apply max_le
    · have ht : 2 * (probabilityProfileLipschitz : ℝ) * ((L : ℝ)^s)^2 / ε^2 ≤ X^6 := by
        rw [div_eq_mul_inv, ← inv_pow]
        calc
          _ ≤ X * X * X^2 * X^2 := by gcongr
          _ = _ := by ring
      exact ht.trans (pow_le_pow_right₀ hX1 (by norm_num))
    · have ht : 2 * ((L : ℝ)^(s+1))^2 ≤ X^3 := by
        calc
          _ ≤ X * X^2 := by gcongr
          _ = _ := by ring
      exact ht.trans (pow_le_pow_right₀ hX1 (by norm_num))

theorem integerPolynomialInterpolation_power_bounds (h L s : ℕ) {X ρ γ ε : ℝ}
    (hX : 8 ≤ X) (hA : (probabilityProfileLipschitz : ℝ) ≤ X)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hε : 0 < ε)
    (hρX : ρ⁻¹ ≤ X) (hγX : γ⁻¹ ≤ X) (hεX : ε⁻¹ ≤ X)
    (hLh : (L : ℝ)^h ≤ X) (hLs : (L : ℝ)^s ≤ X) (hLs1 : (L : ℝ)^(s+1) ≤ X) :
    integerPolynomialInterpolationCap h L s ρ γ ε ≤ X^3 ∧
      integerPolynomialInterpolationLip h L s ρ γ ε ≤ X^7 := by
  obtain ⟨hc, hl⟩ := constantIntegerInterpolation_power_bounds hX hA hρ hρX
  obtain ⟨pc, pl⟩ := principalAxisInterpolation_power_bounds h L hX hA hγ hγX hLh
  obtain ⟨tc, tl⟩ := tailAxisInterpolation_power_bounds L s hX hA hε hεX hLs hLs1
  exact ⟨max_le hc (max_le pc tc), max_le hl (max_le pl tl)⟩

end Erdos3

end

section

namespace Erdos3

def integerInterpolationLogEnvelope (m : ℕ) (P : ℝ) : ℝ := ((m : ℝ) + 1) * P + 8

theorem integerPolynomialInterpolation_exp_bounds (m h L s : ℕ)
    (hh : h ≤ m) (hs : s ≤ m) {P ρ γ ε : ℝ} (hP : 0 ≤ P)
    (hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hL : (L : ℝ) ≤ Real.exp P)
    (hρ : 0 < ρ) (hγ : 0 < γ) (hε : 0 < ε)
    (hρP : ρ⁻¹ ≤ Real.exp P) (hγP : γ⁻¹ ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P) :
    integerPolynomialInterpolationCap h L s ρ γ ε ≤
        Real.exp (3 * integerInterpolationLogEnvelope m P) ∧
      integerPolynomialInterpolationLip h L s ρ γ ε ≤
        Real.exp (7 * integerInterpolationLogEnvelope m P) := by
  let Q := integerInterpolationLogEnvelope m P
  let X := Real.exp Q
  have hm0 := Nat.cast_nonneg (α := ℝ) m
  have hPQ : P ≤ Q := by dsimp [Q, integerInterpolationLogEnvelope]; nlinarith
  have hQ8 : 8 ≤ Q := by dsimp [Q, integerInterpolationLogEnvelope]; nlinarith
  have hX : 8 ≤ X := by dsimp [X]; linarith [Real.add_one_le_exp Q]
  have hPX : Real.exp P ≤ X := Real.exp_le_exp.mpr hPQ
  have hp (k : ℕ) (hk : k ≤ m + 1) : (L : ℝ)^k ≤ X := by
    calc
      _ ≤ (Real.exp P)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) hL _
      _ = Real.exp ((k : ℝ) * P) := (Real.exp_nat_mul P k).symm
      _ ≤ X := by
        apply Real.exp_le_exp.mpr
        have hkr : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
        have hmul := mul_le_mul_of_nonneg_right hkr hP
        dsimp [Q, integerInterpolationLogEnvelope]
        linarith
  have h := integerPolynomialInterpolation_power_bounds h L s hX (hA.trans hPX) hρ hγ hε
    (hρP.trans hPX) (hγP.trans hPX) (hεP.trans hPX) (hp h (by omega)) (hp s (by omega)) (hp (s+1) (by omega))
  simpa only [X, ← Real.exp_nat_mul, Nat.cast_ofNat, Q] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EmptyLayerDetectionGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped BigOperators NNReal

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}

theorem euclideanFromCoordinates_lipschitz :
    LipschitzWith (Fintype.card D) (EuclideanSpace.equiv D ℝ).symm := by
  have hn (x : D → ℝ) : ‖(EuclideanSpace.equiv D ℝ).symm x‖ ≤ (Fintype.card D : ℝ) * ‖x‖ := by
    calc
      _ ≤ ∑ i, |x i| := euclidean_norm_le_sum_abs _
      _ ≤ ∑ _i : D, ‖x‖ := Finset.sum_le_sum (fun i _ => by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i)
      _ = _ := by simp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact hn (x - y)

variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (o : OrthonormalBasis I ℝ W)

noncomputable def mixedDensityCovolumeRatio : ℝ :=
  ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) /
    ∏ i, (basisAxisScale b i : ℝ)

theorem mixedDensityCovolumeRatio_pos
    [IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W)] :
    0 < mixedDensityCovolumeRatio W b :=
  div_pos (ZLattice.covolume_pos _ volume)
    (Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (basisAxisScale_pos b i)))

noncomputable def mixedAmbientInterpolation (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    (v : D → ℝ) : ℝ :=
  mixedDensityCovolumeRatio W b * mixedDensityInterpolation c w f
    (mixedRealCoordinates W b o ((EuclideanSpace.equiv D ℝ).symm v))

theorem mixedAmbientInterpolation_grid (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    (p : Fin n → PMF ℤ)
    (hf : ∀ i (k : ℤ), f i ((k : ℝ) / basisAxisScale b i) = basisAxisScale b i * (p i k).toReal)
    (u : I → ℝ) (z : Fin n → ℤ) :
    mixedAmbientInterpolation W b o c w f
      ((EuclideanSpace.equiv D ℝ) (normalizedLatticePoint W b (orthonormalMixedChart o (u, z)))) =
      ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
        mixedCoefficientDensity c w p (u, z) := by
  have hK : (∏ i, (basisAxisScale b i : ℝ)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos (fun i _ => Nat.cast_pos.mpr (basisAxisScale_pos b i)))
  rw [mixedAmbientInterpolation, ContinuousLinearEquiv.symm_apply_apply,
    mixedRealCoordinates_integer, mixedDensityInterpolation_grid c w f _ p hf,
    mixedDensityCovolumeRatio]
  field_simp [hK]

theorem mixedAmbientInterpolation_bounds (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    {M J C V : ℝ≥0}
    (hM : ∀ x, 0 ≤ mixedDensityInterpolation c w f x ∧ mixedDensityInterpolation c w f x ≤ M)
    (hJ : LipschitzWith J (mixedDensityInterpolation c w f))
    (hC : ∀ x, ‖normalizedOrthogonalChart W b x‖ ≤ C * ‖x‖)
    (hV : 0 ≤ mixedDensityCovolumeRatio W b ∧ mixedDensityCovolumeRatio W b ≤ V) :
    (∀ x, 0 ≤ mixedAmbientInterpolation W b o c w f x ∧
      mixedAmbientInterpolation W b o c w f x ≤ V * M) ∧
    LipschitzWith (V * (J * (C * Fintype.card D))) (mixedAmbientInterpolation W b o c w f) := by
  have hg := hJ.comp ((mixedRealCoordinates_lipschitz W b o hC).comp
    (euclideanFromCoordinates_lipschitz (D := D)))
  have hl := lipschitz_real_mul_of_bounds (Bf := V) (Bg := M)
    (fun _ : D → ℝ => mixedDensityCovolumeRatio W b)
    (fun x => mixedDensityInterpolation c w f
      (mixedRealCoordinates W b o ((EuclideanSpace.equiv D ℝ).symm x)))
    (LipschitzWith.const _) hg
    (fun _ => by rw [abs_of_nonneg hV.1]; exact hV.2)
    (fun x => by rw [abs_of_nonneg (hM _).1]; exact (hM _).2)
  refine ⟨?_, ?_⟩
  · intro x
    exact ⟨mul_nonneg hV.1 (hM _).1, mul_le_mul hV.2 (hM _).2 (hM _).1 V.coe_nonneg⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [mixedAmbientInterpolation, mul_zero, add_zero] using hl.dist_le_mul x y

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open scoped BigOperators

theorem latticeSection_covolume_eq_one_of_isEmpty
    {D : Type*} [Fintype D] [IsEmpty D]
    (W : Submodule ℝ (EuclideanSpace ℝ D)) :
    ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) = 1 := by
  let : IsZLattice ℝ (latticeSection (standardEuclideanLattice D) W) := by
    constructor
    apply eq_top_iff.mpr
    intro x _
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hx]
    exact Submodule.zero_mem _
  exact lattice_covolume_of_finrank_zero _ (Module.finrank_zero_of_subsingleton)

theorem mixedDensityCovolumeRatio_eq_one_of_isEmpty
    {D : Type*} [Fintype D] [IsEmpty D] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ) :
    mixedDensityCovolumeRatio W b = 1 := by
  have hn : Fintype.card (Fin n) = 0 :=
    (Module.finrank_eq_card_basis b).symm.trans Module.finrank_zero_of_subsingleton
  let : IsEmpty (Fin n) := Fintype.card_eq_zero_iff.mp hn
  simp [mixedDensityCovolumeRatio, latticeSection_covolume_eq_one_of_isEmpty W]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MixedArrayIntegerImage
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped BigOperators Matrix

variable {D I J O Z : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}

noncomputable def mixedArrayIntegerImage (A : Matrix O J ℤ)
    (x : (I → J → ℝ) × (Z → J → ℤ)) : (I → O → ℝ) × (Z → O → ℤ) :=
  (fun i => (A.map (Int.cast : ℤ → ℝ)) *ᵥ x.1 i, fun z => A *ᵥ x.2 z)

omit [Fintype I] in
theorem mixedArrayIntegerImage_regroup (A : Matrix O J ℤ)
    (x : (I → J → ℝ) × (Z → J → ℤ)) (r : O) :
    mixedArrayRegroup I Z O (mixedArrayIntegerImage A x) r =
      ∑ j, A r j • mixedArrayRegroup I Z J x j := by
  apply Prod.ext
  · funext i
    simp only [mixedArrayIntegerImage, mixedArrayRegroup_apply, Prod.fst_sum,
      Finset.sum_apply]
    change (∑ j, (A r j : ℝ) * x.1 i j) = ∑ j, A r j • x.1 i j
    exact Finset.sum_congr rfl (fun j _ => Int.cast_smul_eq_zsmul ℝ (A r j) (x.1 i j))
  · funext z
    simp only [mixedArrayIntegerImage, mixedArrayRegroup_apply, Prod.snd_sum,
      Finset.sum_apply]
    change (∑ j, A r j * x.2 z j) = ∑ j, A r j • x.2 z j
    simp only [smul_eq_mul]

variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)
variable (o : OrthonormalBasis I ℝ W)

theorem mixedArrayIntegerImage_quotient [Fintype O] (A : Matrix O J ℤ)
    (x : (I → J → ℝ) × (Fin n → J → ℤ)) (r : O) :
    mixedArrayQuotient W b hb o (mixedArrayIntegerImage A x) r =
      ∑ j, A r j • mixedArrayQuotient W b hb o x j := by
  unfold mixedArrayQuotient
  rw [mixedArrayIntegerImage_regroup]
  rw [orthonormalMixedChart_sum_zsmul, normalizedLatticeQuotient_sum_zsmul]

theorem mixedArrayIntegerImage_point (A : Matrix O J ℤ)
    (x : (I → J → ℝ) × (Fin n → J → ℤ)) (r : O) :
    normalizedLatticePoint W b (orthonormalMixedChart o
      (mixedArrayRegroup I (Fin n) O (mixedArrayIntegerImage A x) r)) =
      ∑ j, A r j • normalizedLatticePoint W b
        (orthonormalMixedChart o (mixedArrayRegroup I (Fin n) J x j)) := by
  rw [mixedArrayIntegerImage_regroup]
  rw [orthonormalMixedChart_sum_zsmul, normalizedLatticePoint_sum_zsmul]

theorem mixedArrayIntegerImage_unique [Fintype O] (A : Matrix O J ℤ)
    (x : (I → J → ℝ) × (Fin n → J → ℤ))
    (y : (I → O → ℝ) × (Fin n → O → ℤ))
    (hx : mixedArrayInChart W b o (mixedArrayIntegerImage A x))
    (hy : mixedArrayInChart W b o y)
    (hq : ∀ r, mixedArrayQuotient W b hb o y r =
      ∑ j, A r j • mixedArrayQuotient W b hb o x j) :
    y = mixedArrayIntegerImage A x := by
  apply mixedArrayQuotient_injOn_chart W b hb o hy hx
  exact funext (fun r => (hq r).trans (mixedArrayIntegerImage_quotient W b hb o A x r).symm)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedChartLift
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

variable {D : Type*} [Fintype D] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W)

theorem normalizedLatticeQuotient_eq_of_sub_mem (u : W) (x : W × (Fin n → ℤ))
    (hx : u.val - normalizedLatticePoint W b x ∈ standardEuclideanLattice D) :
    QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u =
      normalizedLatticeQuotient W b hb x := by
  let z := latticeBasisEquiv (projectedIntegerLattice W) b hb x.2
  let v : W := x.1 - projectedLatticeShift (standardEuclideanLattice D) W z
  have hv : QuotientAddGroup.mk'
      (latticeSection (standardEuclideanLattice D) W).toAddSubgroup v =
        normalizedLatticeQuotient W b hb x := rfl
  have hdiff := normalizedLatticePoint_sub_mem_of_mk_eq W b hb v x hv
  have hm : (u - v).val ∈ standardEuclideanLattice D := by
    convert (standardEuclideanLattice D).sub_mem hx hdiff using 1
    simp only [Submodule.coe_sub]
    abel
  exact (QuotientAddGroup.eq_iff_sub_mem.mpr hm).trans hv

theorem exists_normalized_chart_lift (u : W) (v : EuclideanSpace ℝ D)
    (hv : u.val - v ∈ standardEuclideanLattice D) :
    ∃ x : W × (Fin n → ℤ), normalizedLatticePoint W b x = v ∧
      normalizedLatticeQuotient W b hb x =
        QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u := by
  have hproj : Wᗮ.orthogonalProjectionOnto v ∈ span ℤ (Set.range b) := by
    rw [hb]
    apply (projectedIntegerLattice W).neg_mem_iff.mp
    change -(Wᗮ.orthogonalProjectionOnto v) ∈
      (standardEuclideanLattice D).map (Wᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)
    refine ⟨u.val - v, hv, ?_⟩
    change Wᗮ.orthogonalProjectionOnto (u.val - v) = -Wᗮ.orthogonalProjectionOnto v
    rw [map_sub, Wᗮ.orthogonalProjectionOnto_eq_zero_iff.mpr (by simp), zero_sub]
  obtain ⟨z, hz⟩ := normalizedOrthogonalChart_integer_coordinates W b v hproj
  let x : W × (Fin n → ℤ) := ((normalizedOrthogonalChart W b v).1, z)
  have hx : normalizedLatticePoint W b x = v := by
    apply (normalizedOrthogonalChart W b).injective
    change (normalizedOrthogonalChart W b) ((normalizedOrthogonalChart W b).symm
      ((normalizedOrthogonalChart W b v).1, fun i => (z i : ℝ) / basisAxisScale b i)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext rfl (funext (fun i => (hz i).symm))
  refine ⟨x, hx, (normalizedLatticeQuotient_eq_of_sub_mem W b hb u x ?_).symm⟩
  rwa [hx]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedScalarLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedLayerCenters (j : Fin m) :
    I j → BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℝ :=
  allocatedArrayCenters Subtype.val (layerSamplerBox B U b S) (layerContinuousPrincipalSlots B j) (R j)

noncomputable def allocatedLayerWidths (j : Fin m) :
    I j → BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℝ :=
  allocatedArrayWidths Subtype.val (layerSamplerBox B U b S) (layerContinuousPrincipalSlots B j)
    (constantCoefficientSlot _ _) (R j) (σ j)

include hR hσ in
theorem allocatedLayerWidths_pos (j : Fin m) (i : I j) (d) :
    0 < allocatedLayerWidths B U b S j i d :=
  allocatedArrayWidths_pos _ _ (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v))
    _ _ (hR j) (hσ j) i d

noncomputable def allocatedLayerIntegerPMFs (j : Fin m) :
    Fin (n j) → BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → PMF ℤ :=
  allocatedProjectionPMFs (euclideanSubspace (U j)) (b j) (layerIntegerPrincipalSlots B j)
    (constantCoefficientSlot _ _) (j.val + 1) S.value (layerTailDegree m) (Nat.zero_lt_succ _) S.positive
    (layerSamplerBox B U b S) (layerSamplerBox_one_le B U b S) (layerSamplerBox_le B U b S)
    Subtype.val (fun d => d.property.trans (layerDegree_le_tailDegree j))
    (R j) (σ j) (hR j) (hσ j) (S.gap j) (S.width j)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

include hR hσ in
theorem allocatedLayerColumns_chart (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (j : Fin m) (d) (x) (hx : mixedCoefficientDensity (fun i => allocatedLayerCenters B U b S j i d)
      (fun i => allocatedLayerWidths B U b S j i d)
      (fun i => allocatedLayerIntegerPMFs B U b hR hσ S j i d) x ≠ 0) :
    normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) x) ∈
      standardLatticeSmallBox (J j) := by
  exact allocatedArrayColumns_chart (euclideanSubspace (U j)) (b j) (layerIntegerPrincipalSlots B j)
    (constantCoefficientSlot _ _) (j.val + 1) S.value (layerTailDegree m) (Nat.zero_lt_succ _) S.positive
    (layerSamplerBox B U b S) (layerSamplerBox_one_le B U b S) (layerSamplerBox_le B U b S)
    Subtype.val (fun d => d.property.trans (layerDegree_le_tailDegree j))
    (R j) (σ j) (hR j) (hσ j) (S.gap j) (S.width j)
    (layerContinuousPrincipalSlots B j) (o j) (layerContinuousPrincipalSlots_not_constant B j)
    (layerIntegerPrincipalSlots_not_constant B j) rfl (hσ1 j)
    (layerSamplerSides_integer_principal B U b R S.value j) (hC j) (hchart j) (hsmall j) d x hx

theorem allocatedLayerSupported_polynomial_chart (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    (j : Fin m) (a) (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (x : LayerSamplerVariables G I n B → ℝ) (hx : ∀ v, |x v| ≤ layerSamplerBox B U b S v) :
    mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val a.1 a.2 x ∈
      standardLatticeSmallBox (J j) := by
  exact allocatedArraySupported_polynomial_chart (euclideanSubspace (U j)) (b j) (layerIntegerPrincipalSlots B j)
    (constantCoefficientSlot _ _) (j.val + 1) S.value (layerTailDegree m) (Nat.zero_lt_succ _) S.positive
    (layerSamplerBox B U b S) (layerSamplerBox_one_le B U b S) (layerSamplerBox_le B U b S)
    Subtype.val (fun d => d.property.trans (layerDegree_le_tailDegree j))
    (R j) (σ j) (hR j) (hσ j) (S.gap j) (S.width j)
    (layerContinuousPrincipalSlots B j) (o j) (layerContinuousPrincipalSlots_not_constant B j)
    (layerIntegerPrincipalSlots_not_constant B j) rfl (hσ1 j)
    (layerSamplerSides_integer_principal B U b R S.value j) (hC j) (hchart j) (hsmall j) a ha x hx

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedLayerCenters_constant (j : Fin m) (i : I j) :
    allocatedLayerCenters B U b S j i (constantCoefficientSlot _ _) = 0 := by
  classical
  simp only [allocatedLayerCenters, allocatedArrayCenters, coefficientProfileCenter,
    ite_eq_right (layerContinuousPrincipalSlots_not_constant B j i), zero_div]

theorem allocatedLayerWidths_constant (j : Fin m) (i : I j) :
    allocatedLayerWidths B U b S j i (constantCoefficientSlot _ _) = R j / 4 := by
  classical
  simp [allocatedLayerWidths, allocatedArrayWidths, coefficientProfileWidth,
    constantCoefficientSlot, monomialScale]

theorem allocatedLayerIntegerPMFs_constant (j : Fin m) (i : Fin (n j)) :
    allocatedLayerIntegerPMFs B U b hR hσ S j i (constantCoefficientSlot _ _) =
      latticeConstantMass (euclideanSubspace (U j)) (b j) (fun _ => R j / 4)
        (fun _ => div_pos (hR j) (by norm_num)) i := by
  classical
  simp only [allocatedLayerIntegerPMFs, allocatedProjectionPMFs,
    allocatedIntegerPolynomialCoordinatePMF, integerPolynomialCoordinatePMF,
    ite_true, latticeConstantMass]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedLayerIntegerInterpolationCap (R σ : Fin m → ℝ) (L : ℕ)
    (j : Fin m) (i : Fin (n j)) : ℝ :=
  integerPolynomialInterpolationCap (j.val+1) L (layerTailDegree m) (R j / 4)
    (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)
    (tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))))

noncomputable def allocatedLayerIntegerInterpolationLip (R σ : Fin m → ℝ) (L : ℕ)
    (j : Fin m) (i : Fin (n j)) : ℝ :=
  integerPolynomialInterpolationLip (j.val+1) L (layerTailDegree m) (R j / 4)
    (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)
    (tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))))

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def allocatedLayerIntegerInterpolation (j : Fin m) (i : Fin (n j))
    (d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ → ℝ :=
  integerPolynomialInterpolation (layerIntegerPrincipalSlots (G := G) B j i) (constantCoefficientSlot _ _)
    (j.val+1) (basisAxisScale (b j) i) S.value (layerTailDegree m) (layerSamplerBox B U b S) Subtype.val
    (R j / 4) (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)
    (tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))) d

theorem allocatedLayerIntegerInterpolation_spec (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (j : Fin m) (i : Fin (n j)) (d) :
    IsIntegerMassInterpolation (basisAxisScale (b j) i) (allocatedLayerIntegerPMFs B U b hR hσ S j i d)
      (allocatedLayerIntegerInterpolationCap (G := G) B R σ S.value j i)
      (allocatedLayerIntegerInterpolationLip (G := G) B R σ S.value j i)
      (allocatedLayerIntegerInterpolation B U b S j i d) := by
  exact integerPolynomialInterpolation_spec (layerIntegerPrincipalSlots (G := G) B j i) (constantCoefficientSlot _ _)
    (j.val+1) (basisAxisScale (b j) i) S.value (layerTailDegree m) (Nat.zero_lt_succ _) (basisAxisScale_pos (b j) i)
    S.positive (layerSamplerBox B U b S)
    (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v)) (layerSamplerBox_le B U b S)
    Subtype.val (fun d => d.property.trans (layerDegree_le_tailDegree j)) (R j / 4)
    (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)
    (tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))))
    (div_pos (hR j) (by norm_num)) (principalProfileSize_pos (hR j) _) (tailProfileSize_pos (hR j) (hσ j) _)
    (S.gap j i) (S.width j) d

theorem allocatedLayerIntegerInterpolation_lipschitz (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (j : Fin m) (i : Fin (n j)) (d) :
    LipschitzWith (Real.toNNReal (allocatedLayerIntegerInterpolationLip (G := G) B R σ S.value j i))
      (allocatedLayerIntegerInterpolation B U b S j i d) := by
  apply (allocatedLayerIntegerInterpolation_spec B U b S hR hσ j i d).lipschitz
  unfold allocatedLayerIntegerInterpolationLip integerPolynomialInterpolationLip
    constantIntegerInterpolationLip principalAxisInterpolationLip tailAxisInterpolationLip
  positivity

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)

local notation "profile" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

noncomputable def allocatedPrincipalNormalizedSource : NormalizedScalarCubeSource Empty :=
  principalNormalizedSource
    (K := (basisAxisScale (basis j) i : ℝ)) (T := (S.value : ℝ) ^ (j.val + 1))
    (γ := profile)
    (by exact_mod_cast basisAxisScale_pos (basis j) i)
    (pow_pos (by exact_mod_cast S.positive) _) (principalProfileSize_pos (hR j) _)
    (integerAxisPrincipal_width (Nat.zero_lt_succ _) S.positive
      (principalProfileSize_pos (hR j) _) (S.gap j i hactive))

theorem allocatedPrincipalNormalizedSource_law (b : B ⟨j, Sum.inr i⟩) :
    (allocatedPrincipalNormalizedSource B U basis hR S j i hactive).source.toPMF.map
      (fun x => (x none : ℤ)) =
      allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) := by
  have hmem : principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b ∈
      layerIntegerPrincipalSlots (G := G) B j i :=
    (mem_principalCoefficientSlots _ _ _).mpr ⟨b, rfl⟩
  have hne : principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b ≠
      constantCoefficientSlot (LayerSamplerVariables G I n B) (j.val + 1) := by
    intro he
    rw [he] at hmem
    exact (layerIntegerPrincipalSlots_not_constant B j i) hmem
  unfold allocatedPrincipalNormalizedSource
  rw [principalNormalizedSource_law]
  symm
  simp only [allocatedLayerIntegerPMFs, allocatedProjectionPMFs,
    allocatedIntegerPolynomialCoordinatePMF, integerPolynomialCoordinatePMF]
  split_ifs with hc hp
  · exact False.elim (hne hc)
  · simp only [integerAxisPrincipalPMF, hactive, ↓reduceDIte]
  · exact False.elim (hp hmem)

theorem allocatedPrincipalNormalizedSource_primitive (A : ℝ≥0) :
    ScalarCubePrimitiveBudget (allocatedPrincipalNormalizedSource B U basis hR S j i hactive) A
      (scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1) :=
  principalNormalizedSource_primitive _ _ _ _ A

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedLayerCommonCap (R σ : Fin m → ℝ) (L : ℕ) (j : Fin m) : ℝ≥0 :=
  1 + ∑ i, Real.toNNReal (allocatedLayerIntegerInterpolationCap (G := G) B R σ L j i)

noncomputable def allocatedLayerCommonLip (R σ : Fin m → ℝ) (L : ℕ) (j : Fin m) : ℝ≥0 :=
  ∑ i, Real.toNNReal (allocatedLayerIntegerInterpolationLip (G := G) B R σ L j i)

noncomputable def allocatedLayerWidthFloor (R σ : Fin m → ℝ) (L : ℕ) (j : Fin m) : ℝ≥0 :=
  Real.toNNReal (allocatedWidthFloor (R j) (σ j) L (j.val+1)
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))))

theorem allocatedLayerCommonCap_one_le (R σ : Fin m → ℝ) (L : ℕ) (j : Fin m) :
    1 ≤ allocatedLayerCommonCap (G := G) B R σ L j := le_add_of_nonneg_right (by positivity)

theorem allocatedLayerWidthFloor_pos {R σ : Fin m → ℝ}
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) {L : ℕ} (hL : 0 < L) (j : Fin m) :
    0 < allocatedLayerWidthFloor (G := G) B R σ L j := by
  apply Real.toNNReal_pos.mpr
  exact allocatedWidthFloor_pos (hR j) (hσ j) hL _ _

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedLayerWidths_floor (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (j : Fin m) (i : I j) (d) :
    (allocatedLayerWidthFloor (G := G) B R σ S.value j : ℝ) ≤ allocatedLayerWidths B U b S j i d := by
  rw [allocatedLayerWidthFloor, Real.coe_toNNReal _ (allocatedWidthFloor_pos (hR j) (hσ j) S.positive _ _).le]
  exact allocatedArrayWidths_floor Subtype.val (layerSamplerBox B U b S)
    (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v))
    (layerContinuousPrincipalSlots B j) (constantCoefficientSlot _ _) (hR j) (hσ j) S.positive
    (layerSamplerBox_le B U b S) (fun d => d.property) i d

theorem allocatedLayerInterpolation_common_bounds (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (j : Fin m) (i : Fin (n j)) (d) :
    (∀ x, 0 ≤ allocatedLayerIntegerInterpolation B U b S j i d x ∧
      allocatedLayerIntegerInterpolation B U b S j i d x ≤ allocatedLayerCommonCap (G := G) B R σ S.value j) ∧
    LipschitzWith (allocatedLayerCommonLip (G := G) B R σ S.value j)
      (allocatedLayerIntegerInterpolation B U b S j i d) := by
  have hspec := allocatedLayerIntegerInterpolation_spec B U b S hR hσ j i d
  have hcap : Real.toNNReal (allocatedLayerIntegerInterpolationCap (G := G) B R σ S.value j i) ≤
      allocatedLayerCommonCap (G := G) B R σ S.value j := by
    apply le_trans (Finset.single_le_sum
      (f := fun t : Fin (n j) => Real.toNNReal (allocatedLayerIntegerInterpolationCap (G := G) B R σ S.value j t))
      (fun _ _ => zero_le) (Finset.mem_univ i))
    exact le_add_of_nonneg_left (by norm_num)
  have hlip : Real.toNNReal (allocatedLayerIntegerInterpolationLip (G := G) B R σ S.value j i) ≤
      allocatedLayerCommonLip (G := G) B R σ S.value j := by
    unfold allocatedLayerCommonLip
    exact Finset.single_le_sum
      (f := fun t : Fin (n j) => Real.toNNReal (allocatedLayerIntegerInterpolationLip (G := G) B R σ S.value j t))
      (fun _ _ => zero_le) (Finset.mem_univ i)
  refine ⟨?_, (allocatedLayerIntegerInterpolation_lipschitz B U b S hR hσ j i d).weaken hlip⟩
  intro x
  exact ⟨(hspec.2.1 x).1, (hspec.2.1 x).2.trans ((Real.le_coe_toNNReal _).trans (by exact_mod_cast hcap))⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem sum_le_exp_of_card_and_uniform_bound {I : Type*} [Fintype I]
    (f : I → ℝ) {P Q : ℝ} (hQ : 0 ≤ Q) (hcard : (Fintype.card I : ℝ) ≤ P)
    (hf : ∀ i, f i ≤ Real.exp Q) : (∑ i, f i) ≤ Real.exp (P + P * Q) := by
  have h := sum_le_exp_card_add_sum f (fun _ => Q) (fun _ => hQ) hf
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h.trans (Real.exp_le_exp.mpr (add_le_add hcard (mul_le_mul_of_nonneg_right hcard hQ)))

def allocatedScalarLog (m : ℕ) (P : ℝ) : ℝ :=
  7 * integerInterpolationLogEnvelope (layerTailDegree m) (4 * (P+8))

def allocatedCommonLog (m : ℕ) (P : ℝ) : ℝ := P + P * allocatedScalarLog m P + 1

def allocatedWidthLog (m : ℕ) (P : ℝ) : ℝ := ((m : ℝ)+4)*(P+8)

theorem allocatedScalarLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ allocatedScalarLog m P := by
  unfold allocatedScalarLog integerInterpolationLogEnvelope
  positivity

theorem allocatedCommonLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ allocatedCommonLog m P := by
  have h := allocatedScalarLog_nonneg m hP
  unfold allocatedCommonLog
  positivity

theorem allocatedWidthLog_nonneg (m : ℕ) {P : ℝ} (hP : 0 ≤ P) : 0 ≤ allocatedWidthLog m P := by
  unfold allocatedWidthLog
  positivity

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

theorem allocatedLayerIntegerInterpolation_exp_bounds (R σ : Fin m → ℝ) (L : ℕ) (j : Fin m)
    {P : ℝ} (hP : 0 ≤ P) (hR : 0 < R j) (hσ : 0 < σ j)
    (hRP : (R j)⁻¹ ≤ Real.exp P) (hσP : (σ j)⁻¹ ≤ Real.exp P)
    (hcount : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (hLP : (L : ℝ) ≤ Real.exp P)
    (i : Fin (n j)) :
    allocatedLayerIntegerInterpolationCap (G := G) B R σ L j i ≤ Real.exp (allocatedScalarLog m P) ∧
      allocatedLayerIntegerInterpolationLip (G := G) B R σ L j i ≤ Real.exp (allocatedScalarLog m P) := by
  have hprincipalCount : ((layerIntegerPrincipalSlots (G := G) B j i).card : ℝ) ≤ P :=
    (Nat.cast_le.mpr (layerIntegerPrincipalSlots (G := G) B j i).card_le_univ).trans hcount
  have hp := allocatedProfile_inverse_exp_bounds _ hP hR hσ hRP hσP hprincipalCount
  have ht := allocatedProfile_inverse_exp_bounds _ hP hR hσ hRP hσP hcount
  have hQ : 0 ≤ 4*(P+8) := by positivity
  have hPQ : P ≤ 4*(P+8) := by linarith
  have he := Real.exp_le_exp.mpr hPQ
  have h := integerPolynomialInterpolation_exp_bounds (layerTailDegree m) (j.val+1) L (layerTailDegree m)
    (layerDegree_le_tailDegree j) le_rfl hQ (hAP.trans he) (hLP.trans he)
    (div_pos hR (by norm_num)) (principalProfileSize_pos hR _) (tailProfileSize_pos hR hσ _)
    hp.1 hp.2.1 ht.2.2.2
  have henv : 0 ≤ integerInterpolationLogEnvelope (layerTailDegree m) (4*(P+8)) := by
    unfold integerInterpolationLogEnvelope
    positivity
  refine ⟨h.1.trans (Real.exp_le_exp.mpr ?_), h.2⟩
  change 3 * integerInterpolationLogEnvelope (layerTailDegree m) (4*(P+8)) ≤
    7 * integerInterpolationLogEnvelope (layerTailDegree m) (4*(P+8))
  linarith

theorem allocatedLayerCommonInterpolation_exp_bounds (R σ : Fin m → ℝ) (L : ℕ) (j : Fin m)
    {P : ℝ} (hP : 0 ≤ P) (hR : 0 < R j) (hσ : 0 < σ j)
    (hRP : (R j)⁻¹ ≤ Real.exp P) (hσP : (σ j)⁻¹ ≤ Real.exp P)
    (hcount : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hn : (n j : ℝ) ≤ P) (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (L : ℝ) ≤ Real.exp P) :
    (allocatedLayerCommonCap (G := G) B R σ L j : ℝ) ≤ Real.exp (allocatedCommonLog m P) ∧
      (allocatedLayerCommonLip (G := G) B R σ L j : ℝ) ≤ Real.exp (allocatedCommonLog m P) := by
  have h := allocatedLayerIntegerInterpolation_exp_bounds B R σ L j hP hR hσ hRP hσP hcount hAP hLP
  have hcard : (Fintype.card (Fin (n j)) : ℝ) ≤ P := by simpa only [Fintype.card_fin] using hn
  have hc := sum_le_exp_of_card_and_uniform_bound
    (fun i => (Real.toNNReal (allocatedLayerIntegerInterpolationCap (G := G) B R σ L j i) : ℝ))
    (allocatedScalarLog_nonneg m hP) hcard (fun i => coe_toNNReal_le_exp (h i).1)
  have hl := sum_le_exp_of_card_and_uniform_bound
    (fun i => (Real.toNNReal (allocatedLayerIntegerInterpolationLip (G := G) B R σ L j i) : ℝ))
    (allocatedScalarLog_nonneg m hP) hcard (fun i => coe_toNNReal_le_exp (h i).2)
  constructor
  · simp only [allocatedLayerCommonCap, NNReal.coe_add, NNReal.coe_one, NNReal.coe_sum]
    exact one_add_le_exp_succ (by have h := allocatedScalarLog_nonneg m hP; positivity) hc
  · simp only [allocatedLayerCommonLip, NNReal.coe_sum]
    exact hl.trans (Real.exp_le_exp.mpr (by unfold allocatedCommonLog; linarith))

theorem allocatedLayerWidthFloor_inv_exp (R σ : Fin m → ℝ) (L : ℕ) (hL : 0 < L) (j : Fin m)
    {P : ℝ} (hP : 0 ≤ P) (hR : 0 < R j) (hσ : 0 < σ j)
    (hRP : (R j)⁻¹ ≤ Real.exp P) (hσP : (σ j)⁻¹ ≤ Real.exp P)
    (hcount : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hLP : (L : ℝ) ≤ Real.exp P) :
    (((allocatedLayerWidthFloor (G := G) B R σ L j)⁻¹ : ℝ≥0) : ℝ) ≤ Real.exp (allocatedWidthLog m P) := by
  rw [NNReal.coe_inv, allocatedLayerWidthFloor,
    Real.coe_toNNReal _ (allocatedWidthFloor_pos hR hσ hL _ _).le]
  exact allocatedWidthFloor_inverse_exp_bound L (j.val+1) m _ (Nat.succ_le_of_lt j.isLt)
    hP hR hσ hRP hσP hcount hLP

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedBooleanSiteValues
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix Classical

abbrev BoundedBooleanJet (α : Type*) (h : ℕ) := {s : Finset α // s.card ≤ h}

noncomputable def booleanReconstructionMatrix (α : Type*) [DecidableEq α] :
    Matrix (Finset α) (Finset α) ℤ := fun s r => if r ⊆ s then 1 else 0

theorem booleanJetExtraction_mul_reconstruction {α : Type*} [Fintype α] [DecidableEq α] :
    booleanJetExtractionMatrix (id : Finset α → Finset α) * booleanReconstructionMatrix α = 1 := by
  ext s r
  change (booleanJetExtractionMatrix id *ᵥ (fun t => if r ⊆ t then (1 : ℤ) else 0)) s = _
  rw [booleanJetExtractionMatrix_mulVec, booleanCoefficient_monomial]
  rfl

theorem booleanReconstruction_mul_extraction {α : Type*} [Fintype α] [DecidableEq α] :
    booleanReconstructionMatrix α * booleanJetExtractionMatrix (id : Finset α → Finset α) = 1 :=
  mul_eq_one_comm.mp booleanJetExtraction_mul_reconstruction

noncomputable def boundedBooleanReconstructionMatrix (α : Type*) [DecidableEq α] (h : ℕ) :
    Matrix (Finset α) (BoundedBooleanJet α h) ℤ := fun s r => if r.val ⊆ s then 1 else 0

theorem boundedBooleanReconstruction_siteMatrix {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (h : ℕ) :
    boundedBooleanReconstructionMatrix α h *
        booleanJetExtractionMatrix (Subtype.val : BoundedBooleanJet α h → Finset α) *
        VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D) =
      VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D) := by
  let E := VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D)
  let F := booleanJetExtractionMatrix (id : Finset α → Finset α) * E
  have hz (r : Finset α) (hr : h < r.card) (e) : F r e = 0 := by
    change (booleanJetExtractionMatrix id *ᵥ (fun t => E t e)) r = 0
    rw [booleanJetExtractionMatrix_mulVec]
    exact BooleanCubeKernel.boundedSiteMatrix_high_jet_zero root D h e r hr
  rw [Matrix.mul_assoc]
  ext s e
  change (∑ r : BoundedBooleanJet α h, booleanReconstructionMatrix α s r.val * F r.val e) = E s e
  calc
    _ = ∑ r ∈ Finset.univ.filter (fun r : Finset α => r.card ≤ h),
        booleanReconstructionMatrix α s r * F r e :=
      (Finset.sum_subtype _ (by simp) _).symm
    _ = ∑ r : Finset α, booleanReconstructionMatrix α s r * F r e := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r _ hr
      have hh : h < r.card := by simpa using hr
      rw [hz r hh, mul_zero]
    _ = (booleanReconstructionMatrix α * F) s e := rfl
    _ = E s e := by
      dsimp only [F]
      rw [← Matrix.mul_assoc, booleanReconstruction_mul_extraction, Matrix.one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix Classical

theorem boundedBooleanExtraction_mul_reconstruction {α : Type*} [Fintype α] [DecidableEq α]
    (h : ℕ) :
    booleanJetExtractionMatrix (Subtype.val : BoundedBooleanJet α h → Finset α) *
      boundedBooleanReconstructionMatrix α h = 1 := by
  ext s r
  change (booleanJetExtractionMatrix (Subtype.val : BoundedBooleanJet α h → Finset α) *ᵥ
    (fun t => if r.val ⊆ t then (1 : ℤ) else 0)) s = _
  rw [booleanJetExtractionMatrix_mulVec, booleanCoefficient_monomial]
  simp only [Matrix.one_apply, Subtype.val_inj]

theorem booleanJetExtractionMatrix_abs_le_one {α O : Type*} [DecidableEq α]
    (rows : O → Finset α) (r : O) (s : Finset α) :
    |(booleanJetExtractionMatrix rows r s : ℝ)| ≤ 1 := by
  unfold booleanJetExtractionMatrix
  split_ifs <;> simp

theorem boundedBooleanReconstruction_zsmul_inverse {α W : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup W]
    (h : ℕ) (x : BoundedBooleanJet α h → W) (r : BoundedBooleanJet α h) :
    (∑ s : Finset α, booleanJetExtractionMatrix Subtype.val r s •
      ∑ t : BoundedBooleanJet α h, boundedBooleanReconstructionMatrix α h s t • x t) = x r := by
  simp_rw [Finset.smul_sum, ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  change (∑ t, (booleanJetExtractionMatrix (Subtype.val : BoundedBooleanJet α h → Finset α) *
    boundedBooleanReconstructionMatrix α h) r t • x t) = x r
  rw [boundedBooleanExtraction_mul_reconstruction]
  simp [Matrix.one_apply]

end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def boundedBooleanJetRows (α : Type*) [Fintype α] (h : ℕ) : Finset (Finset α) :=
  Finset.univ.filter (fun s => s.card ≤ h)

theorem mem_boundedBooleanJetRows {α : Type*} [Fintype α] (h : ℕ) (s : Finset α) :
    s ∈ boundedBooleanJetRows α h ↔ s.card ≤ h := by
  simp only [boundedBooleanJetRows, Finset.mem_filter, Finset.mem_univ, true_and]

theorem boundedBooleanJetRows_subtype_eq (α : Type*) [Fintype α] (h : ℕ) :
    {s : Finset α // s ∈ boundedBooleanJetRows α h} = BoundedBooleanJet α h := by
  simp only [mem_boundedBooleanJetRows, BoundedBooleanJet]

noncomputable def boundedBooleanJetRowsEquiv (α : Type*) [Fintype α] (h : ℕ) :
    {s : Finset α // s ∈ boundedBooleanJetRows α h} ≃ BoundedBooleanJet α h where
  toFun s := ⟨s.val, (mem_boundedBooleanJetRows h s.val).mp s.property⟩
  invFun s := ⟨s.val, (mem_boundedBooleanJetRows h s.val).mpr s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem boundedBooleanJetRowsEquiv_val (α : Type*) [Fintype α] (h : ℕ)
    (s : {s : Finset α // s ∈ boundedBooleanJetRows α h}) :
    (boundedBooleanJetRowsEquiv α h s).val = s.val := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

noncomputable def realBoundedSiteReconstruction {α : Type*} [Fintype α] [DecidableEq α]
    (h : ℕ) (v : BoundedBooleanJet α h → ℝ) (s : Finset α) : ℝ :=
  ∑ r : BoundedBooleanJet α h, v r * (if r.val ⊆ s then 1 else 0)

theorem realBoundedSiteReconstruction_coefficient {α : Type*} [Fintype α] [DecidableEq α]
    (h : ℕ) (v : BoundedBooleanJet α h → ℝ) (s : BoundedBooleanJet α h) :
    booleanCoefficient (realBoundedSiteReconstruction h v) s.val = v s := by
  unfold realBoundedSiteReconstruction
  rw [booleanCoefficient_sum]
  simp only [booleanCoefficient_const_mul, booleanCoefficient_monomial]
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hrs
    have hsr : s.val ≠ r.val := fun he => hrs (Subtype.ext he.symm)
    simp only [hsr, ite_false, mul_zero]
  · simp

noncomputable def realSitesFromBoundedJets {D α : Type*} [Fintype α] [DecidableEq α]
    (h : D → ℕ) (v : (Σ d, BoundedBooleanJet α (h d)) → ℝ) : Finset α → D → ℝ :=
  fun s d => realBoundedSiteReconstruction (h d) (fun r => v ⟨d, r⟩) s

theorem booleanSiteJets_realSitesFromBoundedJets {D α : Type*} [Fintype α] [DecidableEq α]
    (h : D → ℕ) (v : (Σ d, BoundedBooleanJet α (h d)) → ℝ) :
    booleanSiteJets (fun d => (Subtype.val : BoundedBooleanJet α (h d) → Finset α))
      (realSitesFromBoundedJets h v) = v := by
  funext o
  exact realBoundedSiteReconstruction_coefficient (h o.1) (fun r => v ⟨o.1, r⟩) o.2

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

abbrev LowBooleanJetTorus (α : Type*) {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) :=
  BooleanJetTorus (fun j : Fin m => BoundedBooleanJet α (j.val + 1)) U

noncomputable def siteFromLowBooleanJets {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} {J : Fin m → Type*} (U : ∀ j, Submodule ℝ (J j → ℝ)) :
    LowBooleanJetTorus α U →+ SiteTorus (Finset α) U where
  toFun y j := integerMatrixTorusMap (U j) (boundedBooleanReconstructionMatrix α (j.val + 1)) (y j)
  map_zero' := funext (fun j => map_zero (integerMatrixTorusMap (U j) _))
  map_add' x y := funext (fun j => map_add (integerMatrixTorusMap (U j) _) (x j) (y j))

theorem siteFromLowBooleanJets_continuous {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) : Continuous (siteFromLowBooleanJets (α := α) U) :=
  continuous_pi (fun j => (integerMatrixTorusMap_continuous _ _).comp (continuous_apply j))

theorem siteFromLowBooleanJets_coefficient {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (x : CoefficientTorus (K := K) U) :
    siteFromLowBooleanJets U (coefficientBooleanJetTorusMap U root D
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) x) =
      coefficientSiteTorusMap U (integerAffineCube root D) x := by
  funext j
  change integerMatrixTorusMap (U j) (boundedBooleanReconstructionMatrix α (j.val + 1))
    (integerMatrixTorusMap (U j)
      (booleanJetExtractionMatrix (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α))
      (integerMatrixTorusMap (U j) (boundedSiteMatrix (j.val + 1) (integerAffineCube root D))
        (coefficientLayerTorus U j x))) = _
  rw [integerMatrixTorusMap_comp, integerMatrixTorusMap_comp,
    boundedBooleanReconstruction_siteMatrix]
  rfl

theorem coefficientSiteImage_lowJet_injective {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ) :
    let E := coefficientSiteTorusMap U (integerAffineCube root D)
    Function.Injective (fun y : Set.range E => siteBooleanJetTorusMap U
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) y.val) := by
  intro E y z hyz
  obtain ⟨x, hx⟩ := y.property
  obtain ⟨w, hw⟩ := z.property
  apply Subtype.ext
  have he := congrArg (siteFromLowBooleanJets U) hyz
  dsimp only at he
  rw [← hx, ← hw] at he ⊢
  exact (siteFromLowBooleanJets_coefficient U root D x).symm.trans
    (he.trans (siteFromLowBooleanJets_coefficient U root D w))

theorem coefficientSiteImage_lowJet_surjective {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (a : ℤ) (ha : a ≠ 0) (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range) :
    let E := coefficientSiteTorusMap U (integerAffineCube root D)
    Function.Surjective (fun y : Set.range E => siteBooleanJetTorusMap U
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) y.val) := by
  intro E z
  obtain ⟨x, hx⟩ := coefficientBooleanJetTorusMap_surjective U root D a ha hperiod
    (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α))
    (fun _ => Subtype.val_injective) (fun _ o => o.property) z
  exact ⟨Set.rangeFactorization E x, hx⟩

noncomputable def lowJetSiteImageSection {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (a : ℤ) (ha : a ≠ 0) (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (z : LowBooleanJetTorus α U) :
    Set.range (coefficientSiteTorusMap U (integerAffineCube root D)) :=
  ⟨siteFromLowBooleanJets U z, by
    obtain ⟨x, hx⟩ := coefficientBooleanJetTorusMap_surjective U root D a ha hperiod
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α))
      (fun _ => Subtype.val_injective) (fun _ o => o.property) z
    exact ⟨x, (siteFromLowBooleanJets_coefficient U root D x).symm.trans
      (congrArg (siteFromLowBooleanJets U) hx)⟩⟩

theorem lowJetSiteImageSection_continuous {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {J : Fin m → Type*}
    [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range) :
    Continuous (lowJetSiteImageSection U root D a ha hperiod) :=
  (siteFromLowBooleanJets_continuous U).subtype_mk _

theorem lowJetSiteImageSection_site {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {J : Fin m → Type*}
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
    (a : ℤ) (ha : a ≠ 0) (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (y : Set.range (coefficientSiteTorusMap U (integerAffineCube root D))) :
    lowJetSiteImageSection U root D a ha hperiod
      (siteBooleanJetTorusMap U
        (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) y.val) = y := by
  apply Subtype.ext
  obtain ⟨x, hx⟩ := y.property
  change siteFromLowBooleanJets U _ = y.val
  rw [← hx]
  exact siteFromLowBooleanJets_coefficient U root D x

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem realBoundedSiteReconstruction_bound {α : Type*} [Fintype α] [DecidableEq α]
    (h : ℕ) (v : BoundedBooleanJet α h → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ r, |v r| ≤ C) (s : Finset α) :
    |realBoundedSiteReconstruction h v s| ≤ (2 : ℝ) ^ Fintype.card α * C := by
  have hcard : Fintype.card (BoundedBooleanJet α h) ≤ 2 ^ Fintype.card α := by
    simpa using Fintype.card_le_of_injective
      (fun r : BoundedBooleanJet α h => r.val) Subtype.val_injective
  unfold realBoundedSiteReconstruction
  calc
    _ ≤ ∑ r : BoundedBooleanJet α h, |v r * (if r.val ⊆ s then 1 else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : BoundedBooleanJet α h, C := by
      apply Finset.sum_le_sum
      intro r _
      split_ifs <;> simp only [mul_one, mul_zero, abs_zero]
      · exact hv r
      · exact hC
    _ = (Fintype.card (BoundedBooleanJet α h) : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC

theorem realBoundedSiteReconstruction_sub {α : Type*} [Fintype α] [DecidableEq α]
    (h : ℕ) (v w : BoundedBooleanJet α h → ℝ) (s : Finset α) :
    realBoundedSiteReconstruction h v s - realBoundedSiteReconstruction h w s =
      realBoundedSiteReconstruction h (fun r => v r - w r) s := by
  unfold realBoundedSiteReconstruction
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  ring

theorem realSitesFromBoundedJets_bound {D α : Type*} [Fintype α] [DecidableEq α]
    (h : D → ℕ) (v : (Σ d, BoundedBooleanJet α (h d)) → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hv : ∀ o, |v o| ≤ C) (s : Finset α) (d : D) :
    |realSitesFromBoundedJets h v s d| ≤ (2 : ℝ) ^ Fintype.card α * C :=
  realBoundedSiteReconstruction_bound (h d) (fun r => v ⟨d, r⟩) hC (fun r => hv ⟨d, r⟩) s

theorem realSitesFromBoundedJets_lipschitz {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    (h : D → ℕ) :
    LipschitzWith ((2 : ℝ≥0) ^ Fintype.card α) (realSitesFromBoundedJets (α := α) h) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  change dist (realSitesFromBoundedJets h v) (realSitesFromBoundedJets h w) ≤
    (2 : ℝ) ^ Fintype.card α * dist v w
  apply (dist_pi_le_iff (by positivity)).mpr
  intro s
  apply (dist_pi_le_iff (by positivity)).mpr
  intro d
  change |realBoundedSiteReconstruction (h d) (fun r => v ⟨d, r⟩) s -
    realBoundedSiteReconstruction (h d) (fun r => w ⟨d, r⟩) s| ≤ _
  rw [realBoundedSiteReconstruction_sub]
  apply realBoundedSiteReconstruction_bound (h d) _ dist_nonneg
  intro r
  simpa only [Real.dist_eq] using dist_le_pi_dist v w ⟨d, r⟩

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

noncomputable def euclideanCoefficientJetMap {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α) :
    CoefficientTorus (K := K) U →+ EuclideanJetLayers U O :=
  (euclideanJetEquiv U).toAddMonoidHom.comp (coefficientBooleanJetTorusMap U root D rows)

theorem euclideanCoefficientJetMap_continuous {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix α K ℤ) (rows : ∀ j, O j → Finset α) :
    Continuous (euclideanCoefficientJetMap U root D rows) :=
  (euclideanJetEquiv_continuous U).comp (coefficientBooleanJetTorusMap_continuous U root D rows)

theorem euclideanCoefficientJetMap_surjective {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (rows : ∀ j, O j → Finset α) (hinj : ∀ j, Function.Injective (rows j))
    (hdegree : ∀ j o, (rows j o).card ≤ j.val + 1) :
    Function.Surjective (euclideanCoefficientJetMap U root D rows) :=
  (euclideanJetEquiv U).surjective.comp
    (coefficientBooleanJetTorusMap_surjective U root D a ha hperiod rows hinj hdegree)

set_option synthInstance.maxHeartbeats 110000 in
set_option maxHeartbeats 480000 in
theorem euclideanCoefficientJetMap_measurePreserving {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (O j)] [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (rows : ∀ j, O j → Finset α) (hinj : ∀ j, Function.Injective (rows j))
    (hdegree : ∀ j o, (rows j o).card ≤ j.val + 1)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)] :
    MeasurePreserving (euclideanCoefficientJetMap U root D rows) μ
      (Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))) := by
  let ξ := Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
  have hc := euclideanCoefficientJetMap_continuous U root D rows
  have hs := euclideanCoefficientJetMap_surjective U root D a ha hperiod rows hinj hdegree
  let : CompactSpace (EuclideanJetLayers U O) := by
    have h := isCompact_univ.image hc
    rw [Set.image_univ, Set.range_eq_univ.mpr hs] at h
    exact ⟨h⟩
  let : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : O j => ν j)) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  let : IsProbabilityMeasure ξ := Measure.pi.instIsProbabilityMeasure _
  let : ∀ j, (Measure.pi (fun _ : O j => ν j)).IsAddLeftInvariant :=
    fun _ => Measure.pi.isAddLeftInvariant _
  let : ξ.IsAddLeftInvariant := Measure.pi.isAddLeftInvariant _
  let : μ.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := μ) Set.univ isCompact_univ (by simp) }
  let : ξ.IsAddHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      toIsAddLeftInvariant := inferInstance
      toIsOpenPosMeasure := isOpenPosMeasure_of_addLeftInvariant_of_compact
        (μ := ξ) Set.univ isCompact_univ (by simp) }
  exact AddMonoidHom.measurePreserving hc hs (by simp)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K]
variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (D : Matrix α K ℤ)
variable (a : ℤ) (ha : a ≠ 0) (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)

noncomputable def euclideanSiteImageEquiv :
    Set.range (coefficientSiteTorusMap U (integerAffineCube root D)) ≃
      EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet α (j.val + 1)) :=
  (Equiv.ofBijective (fun y => siteBooleanJetTorusMap U
    (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) y.val)
    ⟨coefficientSiteImage_lowJet_injective U root D,
      coefficientSiteImage_lowJet_surjective U root D a ha hperiod⟩).trans
    (euclideanJetEquiv U).toEquiv

theorem euclideanSiteImageEquiv_continuous :
    Continuous (euclideanSiteImageEquiv U root D a ha hperiod) :=
  (euclideanJetEquiv_continuous U).comp
    ((siteBooleanJetTorusMap_continuous U _).comp continuous_subtype_val)

noncomputable def euclideanSiteImageHomeomorph [CompactSpace (CoefficientTorus (K := K) U)] :
    Set.range (coefficientSiteTorusMap U (integerAffineCube root D)) ≃ₜ
      EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet α (j.val + 1)) := by
  let : CompactSpace (Set.range (coefficientSiteTorusMap U (integerAffineCube root D))) :=
    isCompact_iff_compactSpace.mp (isCompact_range (coefficientSiteTorusMap_continuous U _))
  exact Continuous.homeoOfEquivCompactToT2 (f := euclideanSiteImageEquiv U root D a ha hperiod)
    (euclideanSiteImageEquiv_continuous U root D a ha hperiod)

theorem euclideanSiteImageHomeomorph_sample [CompactSpace (CoefficientTorus (K := K) U)]
    (x : CoefficientTorus (K := K) U) :
    euclideanSiteImageHomeomorph U root D a ha hperiod
      (Set.rangeFactorization (coefficientSiteTorusMap U (integerAffineCube root D)) x) =
      euclideanCoefficientJetMap U root D
        (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) x := rfl

variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (SiteTorus (Finset α) U)] [BorelSpace (SiteTorus (Finset α) U)]

theorem euclideanSiteImageHomeomorph_haar
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)] :
    (μ.map (Set.rangeFactorization (coefficientSiteTorusMap U (integerAffineCube root D)))).map
        (euclideanSiteImageHomeomorph U root D a ha hperiod) =
      Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet α (j.val + 1) => ν j)) := by
  have hπ := (coefficientSiteTorusMap_continuous U (integerAffineCube root D)).rangeFactorization.measurable
  have he := (euclideanSiteImageHomeomorph U root D a ha hperiod).continuous.measurable
  exact (Measure.map_map he hπ).trans
    (euclideanCoefficientJetMap_measurePreserving U root D a ha hperiod
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α))
      (fun _ => Subtype.val_injective) (fun _ o => o.property) μ ν).map_eq

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem realBoundedSiteReconstruction_div {α : Type*} [Fintype α] [DecidableEq α]
    (h : ℕ) (v : BoundedBooleanJet α h → ℝ) (c : ℝ) (s : Finset α) :
    realBoundedSiteReconstruction h (fun r => v r / c) s =
      realBoundedSiteReconstruction h v s / c := by
  simp only [realBoundedSiteReconstruction, Finset.sum_div, div_mul_eq_mul_div]

namespace VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def mixedBooleanSiteValue
    (z : ∀ j : Fin m, (I j → BoundedBooleanJet α (j.val + 1) → ℝ) ×
      (Fin (n j) → BoundedBooleanJet α (j.val + 1) → ℤ))
    (s : Finset α) : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
  fun j => mixedArrayRegroup _ _ _
    (mixedArrayIntegerImage (boundedBooleanReconstructionMatrix α (j.val + 1)) (z j)) s

theorem mixedBooleanSiteValue_real
    (z : ∀ j : Fin m, (I j → BoundedBooleanJet α (j.val + 1) → ℝ) ×
      (Fin (n j) → BoundedBooleanJet α (j.val + 1) → ℤ))
    (s : Finset α) (j : Fin m) (i : I j) :
    (mixedBooleanSiteValue z s j).1 i = realBoundedSiteReconstruction (j.val + 1) ((z j).1 i) s := by
  simp only [mixedBooleanSiteValue, mixedArrayIntegerImage, mixedArrayRegroup_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, realBoundedSiteReconstruction,
    boundedBooleanReconstructionMatrix]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

theorem mixedBooleanSiteValue_integer
    (z : ∀ j : Fin m, (I j → BoundedBooleanJet α (j.val + 1) → ℝ) ×
      (Fin (n j) → BoundedBooleanJet α (j.val + 1) → ℤ))
    (s : Finset α) (j : Fin m) (i : Fin (n j)) :
    ((mixedBooleanSiteValue z s j).2 i : ℝ) =
      realBoundedSiteReconstruction (j.val + 1) (fun r => ((z j).2 i r : ℝ)) s := by
  simp only [mixedBooleanSiteValue, mixedArrayIntegerImage, mixedArrayRegroup_apply,
    Matrix.mulVec, dotProduct, realBoundedSiteReconstruction, boundedBooleanReconstructionMatrix,
    Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CanonicalAmbientKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped NNReal

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W)

noncomputable def canonicalAmbientKernel (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    (v : D → ℝ) : ℝ :=
  smallBoxCutoff v * mixedAmbientInterpolation W b o c w f v

theorem canonicalAmbientKernel_support (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    (v : D → ℝ) (hv : canonicalAmbientKernel W b o c w f v ≠ 0) :
    ∀ i, |v i| < 1/2 :=
  smallBoxCutoff_support v (left_ne_zero_of_mul hv)

theorem canonicalAmbientKernel_eq_of_lift (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    (p : Fin n → PMF ℤ)
    (hf : ∀ i (k : ℤ), f i ((k : ℝ) / basisAxisScale b i) = basisAxisScale b i * (p i k).toReal)
    (hs : ∀ x, mixedCoefficientDensity c w p x ≠ 0 → ∀ d,
      |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤ 1/4)
    (u : W) (v : D → ℝ)
    (hv : u.val - (EuclideanSpace.equiv D ℝ).symm v ∈ standardEuclideanLattice D)
    (hsmall : ∀ d, |v d| < 1/2) :
    canonicalAmbientKernel W b o c w f v = canonicalMixedDensity W b hb o c w p
      (QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u) := by
  obtain ⟨y, hy, hq⟩ := exists_normalized_chart_lift W b hb u _ hv
  let x := (orthonormalMixedChart o).symm y
  have hx : normalizedLatticePoint W b (orthonormalMixedChart o x) =
      (EuclideanSpace.equiv D ℝ).symm v := by
    simpa only [x, MeasurableEquiv.apply_symm_apply] using hy
  have hqx : normalizedLatticeQuotient W b hb (orthonormalMixedChart o x) =
      QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u := by
    simpa only [x, MeasurableEquiv.apply_symm_apply] using hq
  have hgrid : mixedAmbientInterpolation W b o c w f v =
      ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
        mixedCoefficientDensity c w p x := by
    simpa only [Prod.mk.eta, hx, ContinuousLinearEquiv.apply_symm_apply] using
      mixedAmbientInterpolation_grid W b o c w f p hf x.1 x.2
  have hd : canonicalMixedDensity W b hb o c w p
      (QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u) =
      ZLattice.covolume (latticeSection (standardEuclideanLattice D) W) *
        mixedCoefficientDensity c w p x := by
    rw [← hqx]
    apply canonicalMixedDensity_apply W b hb o
    rw [hx]
    exact hsmall
  rw [canonicalAmbientKernel, hgrid, hd]
  by_cases hzero : mixedCoefficientDensity c w p x = 0
  · rw [hzero, mul_zero, mul_zero]
  · have hquarter : ∀ d, |v d| ≤ 1/4 := by
      have hh := hs x hzero
      rw [hx] at hh
      exact hh
    rw [smallBoxCutoff_one v hquarter, one_mul]

theorem canonicalAmbientKernel_bounds (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    {M J C V : ℝ≥0}
    (hM : ∀ x, 0 ≤ mixedDensityInterpolation c w f x ∧ mixedDensityInterpolation c w f x ≤ M)
    (hJ : LipschitzWith J (mixedDensityInterpolation c w f))
    (hC : ∀ x, ‖normalizedOrthogonalChart W b x‖ ≤ C * ‖x‖)
    (hV : 0 ≤ mixedDensityCovolumeRatio W b ∧ mixedDensityCovolumeRatio W b ≤ V) :
    (∀ x, 0 ≤ canonicalAmbientKernel W b o c w f x ∧
      canonicalAmbientKernel W b o c w f x ≤ V * M) ∧
    LipschitzWith (V * (J * (C * Fintype.card D)) + (V * M) * 8)
      (canonicalAmbientKernel W b o c w f) := by
  obtain ⟨hcap, hlip⟩ := mixedAmbientInterpolation_bounds W b o c w f hM hJ hC hV
  refine ⟨?_, smallBoxCutoff_mul_lipschitz _ hlip ?_⟩
  · intro x
    refine ⟨mul_nonneg (smallBoxCutoff_range x).1 (hcap x).1, ?_⟩
    exact (mul_le_mul_of_nonneg_right (smallBoxCutoff_range x).2 (hcap x).1).trans
      (by simpa only [one_mul] using (hcap x).2)
  · intro x
    rw [abs_of_nonneg (hcap x).1]
    exact (hcap x).2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedLayerQuarterSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

theorem mixedCoefficient_quarter_support {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ) (o : OrthonormalBasis I ℝ W)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ x, ‖(normalizedOrthogonalChart W b).symm x‖ ≤ C * ‖x‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1/4)
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (hcw : ∀ i, |c i| + w i ≤ R)
    (p : Fin n → PMF ℤ)
    (hp : ∀ i k, k ∈ (p i).support → |(k : ℝ) / basisAxisScale b i| ≤ R)
    (x : (I → ℝ) × (Fin n → ℤ)) (hx : mixedCoefficientDensity c w p x ≠ 0) :
    ∀ d, |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤ 1/4 := by
  obtain ⟨hu, hz⟩ := (mixedCoefficientDensity_support c w p x).mp hx
  have hn := mixedRealPoint_norm_le W b o hC hR hchart x.1
    (fun i => (x.2 i : ℝ) / basisAxisScale b i)
    (fun i => (affineProbabilityProfile_abs_le _ (hw i) (hu i)).trans (hcw i))
    (fun i => hp i _ (hz i))
  rw [mixedRealPoint_integer] at hn
  have hquarter : ‖normalizedLatticePoint W b (orthonormalMixedChart o x)‖ ≤ 1/4 :=
    hn.trans (by simpa only [mul_assoc] using hsmall)
  intro d
  have hd : |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤
      ‖normalizedLatticePoint W b (orthonormalMixedChart o x)‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (normalizedLatticePoint W b (orthonormalMixedChart o x)) d
  exact hd.trans hquarter

end Erdos3

end

section

namespace Erdos3

open Module Submodule

variable {D I J V : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (Pz : Fin n → Finset J) (j₀ : J) (h L s : ℕ) (hh : 0 < h) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 1 ≤ T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)
variable (hgap : ∀ i, L ^ h < basisAxisScale b i →
  (principalSamplingGapRatio (principalProfileSize R (Pz i).card) * L) ^ h ≤ basisAxisScale b i)
variable (hεL : 8 * (probabilityProfileLipschitz : ℝ) ≤ tailProfileSize R σ (Fintype.card J) * L)
variable (Pc : I → Finset J)

local notation "intLaws" => allocatedProjectionPMFs W b Pz j₀ h L s hh hL T hT hTL e he R σ hR hσ hgap hεL

theorem allocatedArrayColumns_quarter_support (o : OrthonormalBasis I ℝ W)
    (hc₀ : ∀ i, j₀ ∉ Pc i) (hz₀ : ∀ i, j₀ ∉ Pz i) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ i j, j ∈ Pz i → monomialScale T (e j) =
      (integerAxisSideLength h (basisAxisScale b i) L (principalProfileSize R (Pz i).card) : ℝ) ^ h)
    {C : ℝ} (hC : 0 ≤ C)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1 / 4)
    (j : J) (x : (I → ℝ) × (Fin n → ℤ))
    (hx : mixedCoefficientDensity (fun i => allocatedArrayCenters e T Pc R i j)
      (fun i => allocatedArrayWidths e T Pc j₀ R σ i j) (fun i => intLaws i j) x ≠ 0) :
    ∀ d, |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤ 1/4 := by
  apply mixedCoefficient_quarter_support W b o hC hR.le hchart hsmall _ _
    (fun i => allocatedArrayWidths_pos e T (fun v => lt_of_lt_of_le zero_lt_one (hT v)) Pc j₀ hR hσ i j)
    (fun i => allocatedArrayProfiles_bound e T hT Pc j₀ hc₀ hR hσ hσ1 i j) _ _ x hx
  intro i k hk
  apply scaledAbs_le_of_bound (one_le_monomialScale T hT (e j))
  exact (allocatedIntegerCoefficient_bound (Pz i) j₀ h (basisAxisScale b i) L s hh
    (basisAxisScale_pos b i) hL T (fun v => lt_of_lt_of_le zero_lt_one (hT v)) hTL e he
    R σ hR hσ hσ1 (hgap i) hεL (hz₀ i) he₀ (hprincipal i) j hk).trans (by linarith)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem allocatedLayerColumns_quarter_support (hσ1 : ∀ j, σ j ≤ 1)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (j : Fin m) (d) (x)
    (hx : mixedCoefficientDensity (fun i => allocatedLayerCenters B U b S j i d)
      (fun i => allocatedLayerWidths B U b S j i d)
      (fun i => allocatedLayerIntegerPMFs B U b hR hσ S j i d) x ≠ 0) :
    ∀ a, |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) x) a| ≤ 1/4 := by
  exact allocatedArrayColumns_quarter_support (euclideanSubspace (U j)) (b j) (layerIntegerPrincipalSlots B j)
    (constantCoefficientSlot _ _) (j.val + 1) S.value (layerTailDegree m) (Nat.zero_lt_succ _) S.positive
    (layerSamplerBox B U b S) (layerSamplerBox_one_le B U b S) (layerSamplerBox_le B U b S)
    Subtype.val (fun d => d.property.trans (layerDegree_le_tailDegree j))
    (R j) (σ j) (hR j) (hσ j) (S.gap j) (S.width j)
    (layerContinuousPrincipalSlots B j) (o j) (layerContinuousPrincipalSlots_not_constant B j)
    (layerIntegerPrincipalSlots_not_constant B j) rfl (hσ1 j)
    (layerSamplerSides_integer_principal B U b R S.value j) (hC j) (hchart j) (hsmall j) d x hx

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FixedKernelSiteImage
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem exists_matrix_factor_of_common_reconstruction {S J K I : Type*}
    [Fintype S] [Fintype J] [Fintype K] [Fintype I]
    (E₀ : Matrix S K ℝ) (E : Matrix S I ℝ) (B : Matrix S J ℝ) (T : Matrix J S ℝ)
    (h₀ : B * T * E₀ = E₀) (hE : B * T * E = E)
    (hs : Function.Surjective (Matrix.mulVec (T * E₀))) :
    ∃ R : Matrix K I ℝ, E₀ * R = E := by
  choose v hv using fun i : I => hs (fun j => (T * E) j i)
  let R : Matrix K I ℝ := fun k i => v i k
  have hr : (T * E₀) * R = T * E := by
    ext j i
    exact congrFun (hv i) j
  refine ⟨R, ?_⟩
  calc
    E₀ * R = (B * (T * E₀)) * R := by rw [← Matrix.mul_assoc, h₀]
    _ = B * ((T * E₀) * R) := Matrix.mul_assoc _ _ _
    _ = B * (T * E) := by rw [hr]
    _ = E := by rw [← Matrix.mul_assoc, hE]

theorem boundedSiteMatrix_fixed_kernel_factor {α K I : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype I]
    (root₀ : K → ℤ) (D₀ : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D₀.mulVecLin.range)
    (h : ℕ) (root : I → ℤ) (D : Matrix α I ℤ) :
    ∃ R : Matrix (VectorPolynomial.BoundedCoefficientExponent K h)
        (VectorPolynomial.BoundedCoefficientExponent I h) ℝ,
      Matrix.of (fun s d => (VectorPolynomial.boundedSiteMatrix h (integerAffineCube root₀ D₀) s d : ℝ)) * R =
        Matrix.of (fun s d => (VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D) s d : ℝ)) := by
  classical
  let B := boundedBooleanReconstructionMatrix α h
  let T := booleanJetExtractionMatrix (Subtype.val : BoundedBooleanJet α h → Finset α)
  let E₀ := VectorPolynomial.boundedSiteMatrix h (integerAffineCube root₀ D₀)
  let E := VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D)
  let B' := Matrix.of (fun s j => (B s j : ℝ))
  let T' := Matrix.of (fun j s => (T j s : ℝ))
  let E₀' := Matrix.of (fun s d => (E₀ s d : ℝ))
  let E' := Matrix.of (fun s d => (E s d : ℝ))
  have h₀ : B' * T' * E₀' = E₀' := by
    ext s d
    have hz := congrArg (fun z : ℤ => (z : ℝ))
      (congrFun (congrFun (boundedBooleanReconstruction_siteMatrix root₀ D₀ h) s) d)
    simpa only [B', T', E₀', B, T, E₀, Matrix.mul_apply, Matrix.of_apply,
      Int.cast_sum, Int.cast_mul] using hz
  have hE : B' * T' * E' = E' := by
    ext s d
    have hz := congrArg (fun z : ℤ => (z : ℝ))
      (congrFun (congrFun (boundedBooleanReconstruction_siteMatrix root D h) s) d)
    simpa only [B', T', E', B, T, E, Matrix.mul_apply, Matrix.of_apply,
      Int.cast_sum, Int.cast_mul] using hz
  have hjet : T' * E₀' = Matrix.of (fun j d => (boundedCoefficientJetMatrix root₀ D₀ h
      (Subtype.val : BoundedBooleanJet α h → Finset α) j d : ℝ)) := by
    ext j d
    have hz := congrArg (fun z : ℤ => (z : ℝ))
      (congrFun (congrFun (booleanJetExtractionMatrix_mul_boundedSite root₀ D₀ h
        (Subtype.val : BoundedBooleanJet α h → Finset α)) j) d)
    simpa only [T', E₀', T, E₀, Matrix.mul_apply, Matrix.of_apply, Int.cast_sum, Int.cast_mul] using hz
  apply exists_matrix_factor_of_common_reconstruction E₀' E' B' T' h₀ hE
  rw [hjet]
  intro v
  obtain ⟨x, hx⟩ := matrixModuleAction_surjective_of_period (W := ℝ)
    (boundedCoefficientJetMatrix root₀ D₀ h (Subtype.val : BoundedBooleanJet α h → Finset α))
    (a ^ h) (pow_ne_zero _ ha)
    (boundedCoefficientJetMatrix_period root₀ D₀ a hperiod h
      (Subtype.val : BoundedBooleanJet α h → Finset α) Subtype.val_injective (fun j => j.property)) v
  refine ⟨x, ?_⟩
  ext j
  exact congrFun hx j

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CanonicalDensityFourier
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_ambient_torus_fourier_approximation {J : Type*} [Fintype J]
    (f : (J → UnitAddCircle) → ℂ) (L B : ℝ≥0) (hf : LipschitzWith L f)
    (hB : ∀ x, ‖f x‖ ≤ B) {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hJ : (Fintype.card J : ℝ) ≤ P) (hL : (L : ℝ) ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → J → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a j, |(frequency a j : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * B ∧
      ∀ x, ‖f x - ∑ a, c a * ∏ j, CircleFourier.character (frequency a j • x j)‖ ≤ δ := by
  classical
  have hact : ∀ t : J → UnitAddCircle, Isometry (fun x : J → UnitAddCircle => t +ᵥ x) :=
    fun t => isometry_add_left t
  let A := CircleFourier.torusCoordinateAction hact
  have horbit : ∀ i (t : UnitAddCircle) x, dist ((A i).act t x) x ≤ (1 : ℝ≥0) * ‖t‖ := by
    intro i t x
    change dist ((Pi.single i t : J → UnitAddCircle) + x) x ≤ (1 : ℝ) * ‖t‖
    rw [one_mul, dist_eq_norm, add_sub_cancel_right]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg t)).mpr
    intro j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  obtain ⟨F, inst, frequency, v, hcard, hfrequency, hv, hchar, _, herr⟩ :=
    CircleFourier.exists_controlled_commuting_circle_decomposition A
      (CircleFourier.torusCoordinateAction_commutes hact) f L B 1 hf hB horbit δ P hδ hP hJ hL
      (by simpa using Real.one_le_exp hP) hδP
  let _ := inst
  have he (a : F) (x : J → UnitAddCircle) :
      v a x = (∏ j, CircleFourier.character (frequency a j • x j)) * v a 0 := by
    have hc : ∀ i (t : UnitAddCircle) z,
        v a ((Pi.single i t : J → UnitAddCircle) +ᵥ z) = CircleFourier.character (frequency a i • t) * v a z :=
      fun i t z => hchar a i t z
    have hh := CircleFourier.torus_character_of_coordinate_characters (v a) (frequency a) hc x 0
    change v a (x + 0) = _ at hh
    simpa only [add_zero] using hh
  refine ⟨F, inst, frequency, fun a => v a 0, hcard, hfrequency, ?_, ?_⟩
  · calc
      _ ≤ ∑ _a : F, (B : ℝ) := Finset.sum_le_sum (fun a _ => (hv a).2 0)
      _ = (Fintype.card F : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard B.coe_nonneg
  · intro x
    have hs : (∑ a, v a x) = ∑ a, v a 0 * ∏ j, CircleFourier.character (frequency a j • x j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [he a x, mul_comm]
    simpa only [hs, norm_sub_rev] using herr x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_crtProgressionWeight_fourier {J : Type*} [Fintype J]
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → J × Bool → ℤ) (c : F → ℂ),
      ∀ (N : J → ℕ) [∀ j, NeZero (N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))
        (z : ZMod (∏ j, N j) × ZMod (∏ j, N j)),
        ‖(crtProgressionWeight N hN k z : ℂ) -
          ∑ a, c a * crtConfigurationCharacter N hN (frequency a) z‖ ≤ δ := by
  let L : ℝ≥0 := ((64 * k : ℕ) : ℝ≥0) / 4
  let f : ((J × Bool) → UnitAddCircle) → ℂ := fun w => (progressionTorusCutoff k w : ℂ)
  have hf : LipschitzWith L f := by
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp (progressionTorusCutoff_lipschitz (J := J) k)
  have hB : ∀ w, ‖f w‖ ≤ (1 : ℝ≥0) := by
    intro w
    simpa only [f, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (progressionTorusCutoff_range k w).1, NNReal.coe_one] using
      (progressionTorusCutoff_range k w).2
  let P : ℝ := Fintype.card (J × Bool) + L + δ⁻¹
  have hi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hc : (0 : ℝ) ≤ Fintype.card (J × Bool) := Nat.cast_nonneg _
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hJ : (Fintype.card (J × Bool) : ℝ) ≤ P := by dsimp [P]; linarith [L.coe_nonneg]
  have hL : (L : ℝ) ≤ Real.exp P := by
    have he := Real.add_one_le_exp P
    dsimp [P] at he
    linarith
  have hδP : δ⁻¹ ≤ Real.exp P := by
    have he := Real.add_one_le_exp P
    dsimp [P] at he
    linarith [L.coe_nonneg]
  obtain ⟨F, inst, frequency, c, _, _, _, happ⟩ :=
    exists_ambient_torus_fourier_approximation f L 1 hf hB hδ hP hJ hL hδP
  refine ⟨F, inst, frequency, c, ?_⟩
  intro N _ hN z
  exact happ (crtConfigurationTorus N hN z)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem subspaceAmbientTorus_character {J : Type*} [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (frequency : J → ℤ) (x : SubspaceArrayTorus Unit U) :
    (∏ j, CircleFourier.character (frequency j • subspaceAmbientTorus U x j)) =
      subspaceArrayCharacter U (Matrix.of (fun (_ : Unit) j => frequency j)) x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (subspaceArrayIntegerLattice Unit U) x
  simp only [subspaceAmbientTorus_mk]
  change _ = CircleFourier.character
    ((∑ _u : Unit, ∑ j, (frequency j : ℝ) * (y ()).val j : ℝ) : UnitAddCircle)
  rw [Fintype.sum_unique, character_real_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul]

theorem exists_subspace_ambient_fourier_approximation {J : Type*} [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (f : (J → UnitAddCircle) → ℂ)
    (L B : ℝ≥0) (hf : LipschitzWith L f) (hB : ∀ x, ‖f x‖ ≤ B)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P) (hJ : (Fintype.card J : ℝ) ≤ P)
    (hL : (L : ℝ) ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (A : Type) (inst : Fintype A), letI := inst
    ∃ (frequency : A → J → ℤ) (c : A → ℂ),
      (Fintype.card A : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a j, |(frequency a j : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * B ∧
      ∀ x, ‖f (subspaceAmbientTorus U x) -
        ∑ a, c a * subspaceArrayCharacter U (Matrix.of (fun (_ : Unit) j => frequency a j)) x‖ ≤ δ := by
  obtain ⟨A, inst, frequency, c, hcard, hfreq, hmass, herr⟩ :=
    exists_ambient_torus_fourier_approximation f L B hf hB hδ hP hJ hL hδP
  let _ := inst
  refine ⟨A, inst, frequency, c, hcard, hfreq, hmass, ?_⟩
  intro x
  simpa only [subspaceAmbientTorus_character] using herr (subspaceAmbientTorus U x)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem exists_local_subspace_fourier_density {J : Type*} [Fintype J]
    (U : Submodule ℝ (J → ℝ))
    [MeasurableSpace (SubspaceArrayTorus Unit U)] [BorelSpace (SubspaceArrayTorus Unit U)]
    (μ : Measure (SubspaceArrayTorus Unit U)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {q : ℕ} (hq : 16 ≤ q) {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P)
    (hJ : (Fintype.card J : ℝ) ≤ P) (hqP : (q : ℝ) ^ (Fintype.card J + 1) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ F : (J → UnitAddCircle) → ℝ,
      (∀ z, 0 ≤ F z ∧ F z ≤ 2 * (q : ℝ) ^ Fintype.card J) ∧
      LipschitzWith ((q : ℝ≥0) ^ (Fintype.card J + 1)) F ∧
      ∀ center : SubspaceArrayTorus Unit U,
        Integrable (fun x => F (subspaceAmbientTorus U (x - center))) μ ∧
        (∫ x, F (subspaceAmbientTorus U (x - center)) ∂μ) = 1 ∧
        (∀ x, F (subspaceAmbientTorus U (x - center)) ≠ 0 →
          ∃ y : J → ℝ, ∀ j, (y j : UnitAddCircle) = subspaceAmbientTorus U (x - center) j ∧
            |y j| < 4 / (q : ℝ) ∧ |y j| < 1 / 4) ∧
        ∃ (A : Type) (inst : Fintype A), letI := inst
        ∃ (frequency : A → J → ℤ) (c : A → ℂ),
          (Fintype.card A : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
          (∀ a j, |(frequency a j : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
          (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) *
            (2 * (q : ℝ) ^ Fintype.card J) ∧
          ∀ x, ‖(F (subspaceAmbientTorus U (x - center)) : ℂ) -
            ∑ a, c a * subspaceArrayCharacter U (Matrix.of (fun (_ : Unit) j => frequency a j)) x‖ ≤ δ := by
  obtain ⟨F, hF, hLip, hlocal⟩ := exists_local_subspace_density U μ hq
  refine ⟨F, hF, hLip, ?_⟩
  intro center
  obtain ⟨hi, hm, hs⟩ := hlocal center
  refine ⟨hi, hm, hs, ?_⟩
  let g : (J → UnitAddCircle) → ℂ := fun z => (F (z - subspaceAmbientTorus U center) : ℂ)
  have hg : LipschitzWith ((q : ℝ≥0) ^ (Fintype.card J + 1)) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (Complex.ofReal (F (x - subspaceAmbientTorus U center)))
      (Complex.ofReal (F (y - subspaceAmbientTorus U center))) ≤ _
    rw [Complex.isometry_ofReal.dist_eq]
    simpa only [dist_sub_right] using
      hLip.dist_le_mul (x - subspaceAmbientTorus U center) (y - subspaceAmbientTorus U center)
  have hb : ∀ z, ‖g z‖ ≤ (2 * (q : ℝ≥0) ^ Fintype.card J : ℝ≥0) := by
    intro z
    change ‖(F (z - subspaceAmbientTorus U center) : ℂ)‖ ≤ _
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF _).1,
      NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_natCast] using
      (hF (z - subspaceAmbientTorus U center)).2
  obtain ⟨A, inst, frequency, c, hcard, hfreq, hmass, herr⟩ :=
    exists_subspace_ambient_fourier_approximation U g _ _ hg hb hδ hP hJ
      (by simpa only [NNReal.coe_pow, NNReal.coe_natCast] using hqP) hδP
  let _ := inst
  refine ⟨A, inst, frequency, c, hcard, hfreq, ?_, ?_⟩
  · simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_pow, NNReal.coe_natCast] using hmass
  · intro x
    simpa only [g, map_sub] using herr x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

variable {D : Type*} [Fintype D]

noncomputable def smallBoxTorusKernel (H : (D → ℝ) → ℝ) : (D → UnitAddCircle) → ℝ :=
  realPeriodicTorusLift (positiveIntegerPeriodization H)

omit [Fintype D] in
theorem smallBoxTorusKernel_local (H : (D → ℝ) → ℝ)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) (x : D → ℝ)
    (hx : ∀ i, |x i| < 1/2) :
    smallBoxTorusKernel H (fun i => (x i : UnitAddCircle)) = H x := by
  rw [smallBoxTorusKernel, realPeriodicTorusLift_coe _ (positiveIntegerPeriodization_periodic H)]
  exact positiveIntegerPeriodization_local H hs x hx

theorem smallBoxTorusKernel_lipschitz (H : (D → ℝ) → ℝ) {L : ℝ≥0}
    (hL : LipschitzWith L H) (h0 : ∀ x, 0 ≤ H x)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) :
    LipschitzWith L (smallBoxTorusKernel H) :=
  realPeriodicTorusLift_lipschitz _ (positiveIntegerPeriodization_lipschitz H hL h0 hs)
    (positiveIntegerPeriodization_periodic H)

omit [Fintype D] in
theorem smallBoxTorusKernel_range (H : (D → ℝ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hH : ∀ x, 0 ≤ H x ∧ H x ≤ B)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2) (x : D → UnitAddCircle) :
    0 ≤ smallBoxTorusKernel H x ∧ smallBoxTorusKernel H x ≤ B :=
  realPeriodicTorusLift_range _ (positiveIntegerPeriodization_range H hB hH hs) x

theorem exists_small_box_fourier_approximation
    (H : (D → ℝ) → ℝ) (L B : ℝ≥0) (hL : LipschitzWith L H)
    (hB : ∀ x, 0 ≤ H x ∧ H x ≤ B)
    (hs : ∀ x, H x ≠ 0 → ∀ i, |x i| < 1/2)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P) (hD : (Fintype.card D : ℝ) ≤ P)
    (hLP : (L : ℝ) ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → D → ℤ) (c : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ a i, |(frequency a i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ a, ‖c a‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * B ∧
      ∀ (x : D → ℝ), (∀ i, |x i| < 1/2) →
        ‖(H x : ℂ) - ∑ a, c a * ∏ i,
          CircleFourier.character (frequency a i • (x i : UnitAddCircle))‖ ≤ δ := by
  have hl : LipschitzWith L (fun x => (smallBoxTorusKernel H x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact (smallBoxTorusKernel_lipschitz H hL (fun x => (hB x).1) hs).dist_le_mul x y
  have hb (x : D → UnitAddCircle) : ‖(smallBoxTorusKernel H x : ℂ)‖ ≤ B := by
    obtain ⟨h0, hcap⟩ := smallBoxTorusKernel_range H B.coe_nonneg hB hs x
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] using hcap
  obtain ⟨F, inst, frequency, c, hcard, hfreq, hsum, herr⟩ :=
    exists_ambient_torus_fourier_approximation _ L B hl hb hδ hP hD hLP hδP
  let _ := inst
  refine ⟨F, inst, frequency, c, hcard, hfreq, hsum, ?_⟩
  intro x hx
  simpa only [smallBoxTorusKernel_local H hs x hx] using herr (fun i => (x i : UnitAddCircle))

end Erdos3

end

section

namespace Erdos3
open scoped Classical

variable {D : Type*} [Fintype D]

omit [Fintype D] in
theorem smallBoxTorusKernel_nonzero_quarter_lift [Fintype D] (H : (D → ℝ) → ℝ)
    (hs : ∀ v, H v ≠ 0 → ∀ i, |v i| ≤ 1 / 4)
    (x : D → UnitAddCircle) (hx : smallBoxTorusKernel H x ≠ 0) :
    ∃ v : D → ℝ, (∀ i, |v i| ≤ 1 / 4) ∧
      (fun i => (v i : UnitAddCircle)) = x ∧ H v = smallBoxTorusKernel H x := by
  let a : D → ℝ := fun i => (AddCircle.equivIoc 1 0 (x i)).val
  have hn : ∃ n : D → ℤ, H (fun i => a i + (n i : ℝ)) ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    change (∑' n : D → ℤ, H (fun i => a i + (n i : ℝ))) = 0
    simp only [h, tsum_zero]
  obtain ⟨n, hn⟩ := hn
  let v : D → ℝ := fun i => a i + (n i : ℝ)
  have hv : ∀ i, |v i| ≤ 1 / 4 := hs v hn
  have hcoe : (fun i => (v i : UnitAddCircle)) = x := by
    funext i
    simp [v, a]
  refine ⟨v, hv, hcoe, ?_⟩
  rw [← hcoe]
  symm
  apply smallBoxTorusKernel_local H
  · intro z hz i
    exact (hs z hz i).trans_lt (by norm_num)
  · intro i
    exact (hv i).trans_lt (by norm_num)

theorem smallBoxTorusKernel_zero_outside_quarter (H : (D → ℝ) → ℝ)
    (hs : ∀ v, H v ≠ 0 → ∀ i, |v i| ≤ 1 / 4)
    (x : D → UnitAddCircle) (hx : ∃ i, 1 / 4 < ‖x i‖) : smallBoxTorusKernel H x = 0 := by
  by_contra hn
  obtain ⟨v, hv, he, _⟩ := smallBoxTorusKernel_nonzero_quarter_lift H hs x hn
  obtain ⟨i, hi⟩ := hx
  rw [← he] at hi
  rw [norm_eq_abs_centeredCircleLift, centeredCircleLift_coe (hv i)] at hi
  exact (not_lt_of_ge (hv i)) hi

end Erdos3

end

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped NNReal

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}

theorem coordinate_integer_translate_sub_mem (u : EuclideanSpace ℝ D) (z : D → ℤ) :
    u - (EuclideanSpace.equiv D ℝ).symm (fun i => u i + (z i : ℝ)) ∈
      standardEuclideanLattice D := by
  apply (mem_standardEuclideanLattice D _).mpr
  intro i
  refine ⟨-z i, ?_⟩
  change ((-z i : ℤ) : ℝ) = u i - (u i + (z i : ℝ))
  push_cast
  ring

theorem exists_coordinate_integer_translate (u v : EuclideanSpace ℝ D)
    (hv : u - v ∈ standardEuclideanLattice D) :
    ∃ z : D → ℤ, (fun i => v i) = fun i => u i + (z i : ℝ) := by
  choose z hz using (mem_standardEuclideanLattice D _).mp hv
  refine ⟨fun i => -z i, ?_⟩
  funext i
  have hi : (z i : ℝ) = u i - v i := hz i
  push_cast
  linarith

variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W)

noncomputable def canonicalAmbientTorusDensity (c w : I → ℝ) (f : Fin n → ℝ → ℝ) :
    (D → UnitAddCircle) → ℝ :=
  smallBoxTorusKernel (canonicalAmbientKernel W b o c w f)

theorem canonicalAmbientTorusDensity_eq (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    (p : Fin n → PMF ℤ)
    (hf : ∀ i (k : ℤ), f i ((k : ℝ) / basisAxisScale b i) = basisAxisScale b i * (p i k).toReal)
    (hs : ∀ x, mixedCoefficientDensity c w p x ≠ 0 → ∀ d,
      |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤ 1/4)
    (u : W) :
    canonicalAmbientTorusDensity W b o c w f (fun i => (u.val i : UnitAddCircle)) =
      canonicalMixedDensity W b hb o c w p
        (QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u) := by
  let H := canonicalAmbientKernel W b o c w f
  let d := canonicalMixedDensity W b hb o c w p
    (QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u)
  have hsupport : ∀ v, H v ≠ 0 → ∀ i, |v i| < 1/2 :=
    canonicalAmbientKernel_support W b o c w f
  have hlocal (v : D → ℝ)
      (hv : u.val - (EuclideanSpace.equiv D ℝ).symm v ∈ standardEuclideanLattice D)
      (hvsmall : ∀ i, |v i| < 1/2) : H v = d :=
    canonicalAmbientKernel_eq_of_lift W b hb o c w f p hf hs u v hv hvsmall
  change realPeriodicTorusLift (positiveIntegerPeriodization H)
    (fun i => (u.val i : UnitAddCircle)) = d
  rw [realPeriodicTorusLift_coe _ (positiveIntegerPeriodization_periodic H)]
  by_cases hd : d = 0
  · rw [hd]
    have hz : ∀ z : D → ℤ, H (fun i => u.val i + (z i : ℝ)) = 0 := by
      intro z
      by_cases hz : H (fun i => u.val i + (z i : ℝ)) = 0
      · exact hz
      · exact (hlocal _ (coordinate_integer_translate_sub_mem u.val z) (hsupport _ hz)).trans hd
    simp only [positiveIntegerPeriodization, hz, tsum_zero]
  · obtain ⟨x, hxsmall, hq, _⟩ := canonicalMixedDensity_recover W b hb o c w p hd
    let v := normalizedLatticePoint W b (orthonormalMixedChart o x)
    have hv : u.val - v ∈ standardEuclideanLattice D :=
      normalizedLatticePoint_sub_mem_of_mk_eq W b hb u _ hq.symm
    obtain ⟨z, hz⟩ := exists_coordinate_integer_translate u.val v hv
    calc
      positiveIntegerPeriodization H (fun i => u.val i) =
          positiveIntegerPeriodization H (fun i => v i) := by
        rw [hz]
        exact (positiveIntegerPeriodization_periodic H _ z).symm
      _ = H (fun i => v i) := positiveIntegerPeriodization_local H hsupport _ hxsmall
      _ = d := hlocal _ hv hxsmall

theorem canonicalAmbientTorusDensity_bounds (c w : I → ℝ) (f : Fin n → ℝ → ℝ)
    {M J C V : ℝ≥0}
    (hM : ∀ x, 0 ≤ mixedDensityInterpolation c w f x ∧ mixedDensityInterpolation c w f x ≤ M)
    (hJ : LipschitzWith J (mixedDensityInterpolation c w f))
    (hC : ∀ x, ‖normalizedOrthogonalChart W b x‖ ≤ C * ‖x‖)
    (hV : 0 ≤ mixedDensityCovolumeRatio W b ∧ mixedDensityCovolumeRatio W b ≤ V) :
    (∀ x, 0 ≤ canonicalAmbientTorusDensity W b o c w f x ∧
      canonicalAmbientTorusDensity W b o c w f x ≤ V * M) ∧
    LipschitzWith (V * (J * (C * Fintype.card D)) + (V * M) * 8)
      (canonicalAmbientTorusDensity W b o c w f) := by
  obtain ⟨hcap, hlip⟩ := canonicalAmbientKernel_bounds W b o c w f hM hJ hC hV
  exact ⟨smallBoxTorusKernel_range _ (mul_nonneg V.coe_nonneg M.coe_nonneg) hcap
      (canonicalAmbientKernel_support W b o c w f),
    smallBoxTorusKernel_lipschitz _ hlip (fun x => (hcap x).1)
      (canonicalAmbientKernel_support W b o c w f)⟩

end Erdos3

end

section

namespace Erdos3

open Module Submodule MeasureTheory
open scoped BigOperators NNReal

variable {D I : Type*} [Fintype D] [Fintype I] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (hb : span ℤ (Set.range b) = projectedIntegerLattice W) (o : OrthonormalBasis I ℝ W)

theorem canonicalAmbientTorusDensity_eq_of_support_bounds
    (c w : I → ℝ) (f : Fin n → ℝ → ℝ) (p : Fin n → PMF ℤ)
    (hf : ∀ i (k : ℤ), f i ((k : ℝ) / basisAxisScale b i) = basisAxisScale b i * (p i k).toReal)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ x, ‖(normalizedOrthogonalChart W b).symm x‖ ≤ C * ‖x‖)
    (hsmall : C * ((Fintype.card I : ℝ) + 1) * R ≤ 1/4)
    (hw : ∀ i, 0 < w i) (hcw : ∀ i, |c i| + w i ≤ R)
    (hp : ∀ i k, k ∈ (p i).support → |(k : ℝ) / basisAxisScale b i| ≤ R) (u : W) :
    canonicalAmbientTorusDensity W b o c w f (fun i => (u.val i : UnitAddCircle)) =
      canonicalMixedDensity W b hb o c w p
        (QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u) :=
  canonicalAmbientTorusDensity_eq W b hb o c w f p hf
    (mixedCoefficient_quarter_support W b o hC hR hchart hsmall c w hw hcw p hp) u

theorem exists_canonical_density_fourier_approximation
    (c w : I → ℝ) (f : Fin n → ℝ → ℝ) (p : Fin n → PMF ℤ)
    (hf : ∀ i (k : ℤ), f i ((k : ℝ) / basisAxisScale b i) = basisAxisScale b i * (p i k).toReal)
    (hs : ∀ x, mixedCoefficientDensity c w p x ≠ 0 → ∀ d,
      |normalizedLatticePoint W b (orthonormalMixedChart o x) d| ≤ 1/4)
    {M J C V : ℝ≥0}
    (hM : ∀ x, 0 ≤ mixedDensityInterpolation c w f x ∧ mixedDensityInterpolation c w f x ≤ M)
    (hJ : LipschitzWith J (mixedDensityInterpolation c w f))
    (hC : ∀ x, ‖normalizedOrthogonalChart W b x‖ ≤ C * ‖x‖)
    (hV : 0 ≤ mixedDensityCovolumeRatio W b ∧ mixedDensityCovolumeRatio W b ≤ V)
    {δ P : ℝ} (hδ : 0 < δ) (hP : 0 ≤ P) (hD : (Fintype.card D : ℝ) ≤ P)
    (hLP : ((V * (J * (C * Fintype.card D)) + (V * M) * 8 : ℝ≥0) : ℝ) ≤ Real.exp P)
    (hδP : δ⁻¹ ≤ Real.exp P) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → D → ℤ) (a : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) ∧
      (∀ t i, |(frequency t i : ℝ)| ≤ Real.exp ((2 * P + 2) ^ 4)) ∧
      (∑ t, ‖a t‖) ≤ Real.exp (2 * P * (2 * P + 2) ^ 4) * (V * M) ∧
      ∀ u : W, ‖(canonicalMixedDensity W b hb o c w p
          (QuotientAddGroup.mk' (latticeSection (standardEuclideanLattice D) W).toAddSubgroup u) : ℂ) -
        ∑ t, a t * ∏ i, CircleFourier.character (frequency t i • (u.val i : UnitAddCircle))‖ ≤ δ := by
  obtain ⟨hcap, hlip⟩ := canonicalAmbientTorusDensity_bounds W b o c w f hM hJ hC hV
  have hc : LipschitzWith (V * (J * (C * Fintype.card D)) + (V * M) * 8)
      (fun x => (canonicalAmbientTorusDensity W b o c w f x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact hlip.dist_le_mul x y
  have hbnd (x) : ‖(canonicalAmbientTorusDensity W b o c w f x : ℂ)‖ ≤ (V * M : ℝ≥0) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcap x).1, NNReal.coe_mul]
      using (hcap x).2
  obtain ⟨F, inst, frequency, a, hcard, hfreq, hsum, herr⟩ :=
    exists_ambient_torus_fourier_approximation _ _ (V * M) hc hbnd hδ hP hD hLP hδP
  let _ := inst
  refine ⟨F, inst, frequency, a, hcard, hfreq, hsum, ?_⟩
  intro u
  simpa only [canonicalAmbientTorusDensity_eq W b hb o c w f p hf hs u] using
    herr (fun i => (u.val i : UnitAddCircle))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FixedKernelPolynomialCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

theorem exists_polynomial_site_cover :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K S : Type*} [Fintype K] [Fintype S]
    (h : ℕ) (site : S → K → ℤ) {H : ℕ} (_hH : 1 ≤ H)
    (_hE : ∀ s d, RationalHeightLE (boundedSiteMatrix h site s d : ℚ) H)
    {P : ℝ} (_hP : 0 ≤ P) (_hD : (Fintype.card (BoundedCoefficientExponent K h) : ℝ) ≤ P)
    (_hS : (Fintype.card S : ℝ) ≤ P) (_hHP : (H : ℝ) ≤ Real.exp P),
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {J : Type*} [Fintype J] (U : Submodule ℝ (J → ℝ)) (frequency : (K →₀ ℕ) → J → ℤ)
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (_hfrequency : ∀ d, d.degree ≤ h → ∀ a, |(frequency d a : ℝ)| ≤ C)
    (M : (S → U) →ₗ[ℝ] ℝ)
    (_hfactor : ∀ p : VectorPolynomial K ℝ U, DegreeLE (1 : K → ℕ) h p →
      coefficientFunctional (fun d a => (frequency d a : ℝ)) (map U.subtype p) =
        M (siteEvaluation (fun s k => (site s k : ℝ)) p)),
    ∃ b : Matrix S J ℤ, (∀ s a, |(b s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ p : VectorPolynomial K ℝ U, DegreeLE (1 : K → ℕ) h p →
        CircleFourier.character
          (coefficientFunctional (fun d a => (frequency d a : ℝ)) (map U.subtype p) : CircleFourier.Circle) =
        subspaceArrayCharacter U b (QuotientAddGroup.mk' (subspaceArrayIntegerLattice S U)
          ((q : ℝ)⁻¹ • siteEvaluation (fun s k => (site s k : ℝ)) p)) := by
  classical
  obtain ⟨A, hA, hdenominator⟩ := exists_common_site_denominator
  refine ⟨A, hA, ?_⟩
  intro K S _ _ h site H hH hE P hP hD hS hHP
  obtain ⟨q, hq, hqP, hrows⟩ := hdenominator
    (fun s d => (boundedSiteMatrix h site s d : ℚ)) hH hE hP hD hS hHP
  refine ⟨q, hq, hqP, ?_⟩
  intro J _ U frequency C hC hCP hfrequency M hfactor
  obtain ⟨b, hb, he⟩ := hrows U (fun d a => frequency d.val a) hC hCP
    (fun d a => hfrequency d.val d.property a) M
    (fun x => by
      simpa only [Rat.cast_intCast] using bounded_site_factorization_to_array U h site
        (fun d a => (frequency d a : ℝ)) M hfactor x)
  refine ⟨b, hb, ?_⟩
  intro p hp
  have hfun := coefficientFunctional_boundedArrayPolynomial U h
    (fun d a => (frequency d a : ℝ)) (fun d => coefficients p d.val)
  rw [boundedArrayPolynomial_reconstruct p hp] at hfun
  have hrow := he (fun d => coefficients p d.val)
  simp only [Rat.cast_intCast, map_smul] at hrow
  rw [← siteEvaluation_bounded_coefficients site p hp] at hrow
  rw [subspaceArrayCharacter_mk, map_smul]
  exact congrArg (fun r : ℝ => CircleFourier.character (r : CircleFourier.Circle)) (hfun.trans hrow)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

noncomputable def boundedExponentMap {K I : Type*} (e : K → I) (h : ℕ)
    (d : BoundedCoefficientExponent K h) : BoundedCoefficientExponent I h :=
  ⟨d.val.mapDomain e, by rw [Finsupp.degree_mapDomain]; exact d.property⟩

theorem boundedSiteMatrix_mapDomain {K I S : Type*} (h : ℕ) (site : S → I → ℤ) (e : K → I) :
    (boundedSiteMatrix h site).submatrix id (boundedExponentMap e h) =
      boundedSiteMatrix h (fun s k => site s (e k)) := by
  ext s d
  change (d.val.mapDomain e).prod (fun i n => site s i ^ n) = d.val.prod (fun k n => site s (e k) ^ n)
  exact Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem exists_fixed_kernel_polynomial_cover :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K α : Type*} [Fintype K] [Fintype α] [DecidableEq α]
    (root₀ : K → ℤ) (D₀ : Matrix α K ℤ) (a : ℤ) (_ha : a ≠ 0)
    (_hperiod : integerScalarLattice α a ≤ D₀.mulVecLin.range)
    (h : ℕ) {H : ℕ} (_hH : 1 ≤ H)
    (_hE : ∀ s d, RationalHeightLE (boundedSiteMatrix h (integerAffineCube root₀ D₀) s d : ℚ) H)
    {P : ℝ} (_hP : 0 ≤ P) (_hK : (Fintype.card (BoundedCoefficientExponent K h) : ℝ) ≤ P)
    (_hS : (Fintype.card (Finset α) : ℝ) ≤ P) (_hHP : (H : ℝ) ≤ Real.exp P),
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {I J : Type*} [Fintype I] [Fintype J]
    (root : I → ℤ) (D : Matrix α I ℤ) (e : K → I)
    (_hroot : ∀ k, root (e k) = root₀ k) (_hD : ∀ i k, D i (e k) = D₀ i k)
    (U : Submodule ℝ (J → ℝ)) (frequency : (I →₀ ℕ) → J → ℤ)
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (_hfrequency : ∀ d, d.degree ≤ h → ∀ j, |(frequency d j : ℝ)| ≤ C)
    (M : (Finset α → U) →ₗ[ℝ] ℝ)
    (_hfactor : ∀ p : VectorPolynomial I ℝ U, DegreeLE (1 : I → ℕ) h p →
      coefficientFunctional (fun d j => (frequency d j : ℝ)) (map U.subtype p) =
        M (siteEvaluation (fun s i => (integerAffineCube root D s i : ℝ)) p)),
    ∃ b : Matrix (Finset α) J ℤ, (∀ s j, |(b s j : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ p : VectorPolynomial I ℝ U, DegreeLE (1 : I → ℕ) h p →
        CircleFourier.character
          (coefficientFunctional (fun d j => (frequency d j : ℝ)) (map U.subtype p) : CircleFourier.Circle) =
        subspaceArrayCharacter U b (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset α) U)
          ((q : ℝ)⁻¹ • siteEvaluation (fun s i => (integerAffineCube root D s i : ℝ)) p)) := by
  classical
  obtain ⟨A, hA, hcover⟩ := exists_common_site_denominator_from_columns
  refine ⟨A, hA, ?_⟩
  intro K α _ _ _ root₀ D₀ a ha hperiod h H hH hE P hP hK hS hHP
  obtain ⟨q, hq, hqP, hrows⟩ := hcover
    (Matrix.of (fun s d => (boundedSiteMatrix h (integerAffineCube root₀ D₀) s d : ℚ))) hH hE hP hK hS hHP
  refine ⟨q, hq, hqP, ?_⟩
  intro I J _ _ root D e hroot hD U frequency C hC hCP hfrequency M hfactor
  have hsite : (fun s k => integerAffineCube root D s (e k)) = integerAffineCube root₀ D₀ := by
    funext s k
    simp only [integerAffineCube, hroot, hD]
  have hc : (boundedSiteMatrix h (integerAffineCube root D)).submatrix id (boundedExponentMap e h) =
      boundedSiteMatrix h (integerAffineCube root₀ D₀) := by rw [boundedSiteMatrix_mapDomain, hsite]
  have hcq : (Matrix.of (fun s d => (boundedSiteMatrix h (integerAffineCube root D) s d : ℚ))).submatrix
      id (boundedExponentMap e h) =
      Matrix.of (fun s d => (boundedSiteMatrix h (integerAffineCube root₀ D₀) s d : ℚ)) := by
    ext s d
    exact congrArg (fun z : ℤ => (z : ℚ)) (congrFun (congrFun hc s) d)
  obtain ⟨R, hR⟩ := boundedSiteMatrix_fixed_kernel_factor root₀ D₀ a ha hperiod h root D
  obtain ⟨b, hb, he⟩ := hrows
    (Matrix.of (fun s d => (boundedSiteMatrix h (integerAffineCube root D) s d : ℚ)))
    (boundedExponentMap e h) hcq R (by simpa only [Matrix.of_apply, Rat.cast_intCast] using hR)
    U (fun d j => frequency d.val j) hC hCP
    (fun d j => hfrequency _ (boundedExponentMap e h d).property j) M
    (fun x => by
      simpa only [Matrix.of_apply, Rat.cast_intCast] using bounded_site_factorization_to_array U h (integerAffineCube root D)
        (fun d j => (frequency d j : ℝ)) M hfactor x)
  refine ⟨b, hb, ?_⟩
  intro p hp
  have hfun := coefficientFunctional_boundedArrayPolynomial U h
    (fun d j => (frequency d j : ℝ)) (fun d => coefficients p d.val)
  rw [boundedArrayPolynomial_reconstruct p hp] at hfun
  have hrow := he (fun d => coefficients p d.val)
  simp only [Matrix.of_apply, Rat.cast_intCast, map_smul] at hrow
  rw [← siteEvaluation_bounded_coefficients (integerAffineCube root D) p hp] at hrow
  rw [subspaceArrayCharacter_mk, map_smul]
  exact congrArg (fun r : ℝ => CircleFourier.character (r : CircleFourier.Circle)) (hfun.trans hrow)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoefficientAmbientCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

variable {K : Type*} {m : ℕ} {J : Fin m → Type*}

abbrev CoefficientAmbientIndex (K : Type*) {m : ℕ} (J : Fin m → Type*) :=
  Σ s : CoefficientSlot K m, J s.1

def coefficientAmbientSlice (s : CoefficientSlot K m)
    (v : CoefficientAmbientIndex K J → UnitAddCircle) : J s.1 → UnitAddCircle :=
  fun i => v ⟨s, i⟩

noncomputable def coefficientAmbientTorus (U : ∀ j, Submodule ℝ (J j → ℝ))
    (x : CoefficientTorus (K := K) U) : CoefficientAmbientIndex K J → UnitAddCircle :=
  fun t => subspaceAmbientTorus (U t.1.1) (coefficientCoordinateTorus U x t.1) t.2

theorem coefficientAmbientTorus_mk (U : ∀ j, Submodule ℝ (J j → ℝ))
    (x : CoefficientArray (K := K) U) (t : CoefficientAmbientIndex K J) :
    coefficientAmbientTorus U (QuotientAddGroup.mk' (coefficientIntegerLattice U) x) t =
      ((x t.1).val t.2 : UnitAddCircle) := rfl

variable [Fintype K] [∀ j, Fintype (J j)]

theorem coefficientAmbientSlice_lipschitz (s : CoefficientSlot K m) :
    LipschitzWith 1 (coefficientAmbientSlice (J := J) s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y ⟨s, i⟩

theorem coefficientAmbientTorus_character (U : ∀ j, Submodule ℝ (J j → ℝ))
    (frequency : CoefficientAmbientIndex K J → ℤ) (x : CoefficientTorus (K := K) U) :
    (∏ t, CircleFourier.character (frequency t • coefficientAmbientTorus U x t)) =
      coefficientTorusCharacter U (coefficientSlotFrequency (fun s i => frequency ⟨s, i⟩)) x := by
  rw [coefficientTorusCharacter_slot_product, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro s _
  exact subspaceAmbientTorus_character (U s.1) (fun i => frequency ⟨s, i⟩)
    (coefficientCoordinateTorus U x s)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RetainedAffineCommonCover
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def modeResidueSideThreshold (m d : ℕ) (D S ρ ε : ℝ) : ℝ :=
  modeRemovalSideThreshold m d D S ρ ε + S / (ρ * modeRemovalMesh d)

theorem modeResidueSideThreshold_bounds (m d : ℕ) {D S ρ ε : ℝ}
    (hD : 0 ≤ D) (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε) :
    modeRemovalSideThreshold m d D S ρ ε ≤ modeResidueSideThreshold m d D S ρ ε ∧
      S / modeRemovalMesh d ≤ ρ * modeResidueSideThreshold m d D S ρ ε := by
  have hδ := modeRemovalMesh_pos d
  have hb := (modeRemovalSideThreshold_bounds m d hD hS hρ hε).1
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · have hle : S / (ρ * modeRemovalMesh d) ≤ modeResidueSideThreshold m d D S ρ ε :=
      le_add_of_nonneg_left hb.le
    have he : ρ * (S / (ρ * modeRemovalMesh d)) = S / modeRemovalMesh d := by
      field_simp
    rw [← he]
    exact mul_le_mul_of_nonneg_left hle hρ.le

theorem modeResidueWidth_mesh (m d : ℕ) {D S ρ ε H V : ℝ} {M : ℕ}
    (hD : 0 ≤ D) (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε)
    (hM : 0 < M) (hMS : (M : ℝ) ≤ S)
    (hH : modeResidueSideThreshold m d D S ρ ε ≤ H)
    (hV : 0 < V) (hwidth : ρ * H ≤ V) :
    1 ≤ V / M ∧ 1 / (V / M) ≤ modeRemovalMesh d := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hδ := modeRemovalMesh_pos d
  have hu : (M : ℝ) / modeRemovalMesh d ≤ V :=
    (div_le_div_of_nonneg_right hMS hδ.le).trans
      (((modeResidueSideThreshold_bounds m d hD hS hρ hε).2.trans
        (mul_le_mul_of_nonneg_left hH hρ.le)).trans hwidth)
  apply modeRemovalMesh_of_width d (div_pos hV hm)
  apply (le_div_iff₀ hm).mpr
  calc
    (1 / modeRemovalMesh d) * M = (M : ℝ) / modeRemovalMesh d := by ring
    _ ≤ V := hu

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem selectedResidueSmoothWeight_pos_of_threshold {K I : Type*} [Fintype K] [Fintype I]
    (m : ℕ) {D S ρ ε : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε)
    (modulus : I → ℕ) (hmodulus : ∀ j, 0 < modulus j) (hbound : ∀ j, (modulus j : ℝ) ≤ S)
    (H : I → ℝ)
    (hsize : ∀ j, modeResidueSideThreshold m (Fintype.card (K × I)) D S ρ ε ≤ H j)
    (G : Finset (ColumnResiduePattern K I modulus)) (hG : G.Nonempty)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) (hwidth : ∀ z, ρ * H z.2 ≤ V z) :
    0 < ∑' x, selectedResidueSmoothWeight modulus G V x := by
  let d := Fintype.card (K × I)
  have hv z : 1 ≤ residueProfileWidth modulus V z ∧
      1 / residueProfileWidth modulus V z ≤ modeRemovalMesh d :=
    modeResidueWidth_mesh m d hD hS hρ hε (hmodulus z.2) (hbound z.2)
      (hsize z.2) (hV z) (hwidth z)
  apply selectedResidueSmoothWeight_mass_pos modulus G hG V hV
  intro r
  rw [← residueSmoothWeight_mass _ modulus hmodulus V hV]
  have hlower := shiftedSmoothProductMass_lower
    (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus)
    (residueProfileWidth modulus V) (residueProfileWidth_pos modulus V hmodulus hV)
    (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d) (fun z => (hv z).2) (modeRemovalMesh_small d)
  exact (div_pos (Finset.prod_pos (fun z _ => residueProfileWidth_pos modulus V hmodulus hV z))
    (by norm_num)).trans_le hlower

end Erdos3

end

section

namespace Erdos3

open Polynomial

theorem exists_mode_residue_threshold_exp_budget (m : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (n d : ℕ) (P F D S ρ ε : ℝ),
      0 ≤ P → (n : ℝ) ≤ P → (d : ℝ) ≤ P →
      0 ≤ F → F ≤ Real.exp P → 0 ≤ D → D ≤ Real.exp P →
      0 ≤ S → S ≤ Real.exp P → 0 < ρ → 1 / ρ ≤ Real.exp P →
      0 < ε → 1 / ε ≤ Real.exp P →
      modeResidueSideThreshold m d D S ρ ε ≤ Real.exp ((P + K) ^ K) ∧
      modeRemovalRankThreshold m n d F D S ρ ε ≤ Real.exp ((P + K) ^ K) := by
  obtain ⟨K₀, _, hbase⟩ := exists_mode_threshold_exp_budget m
  obtain ⟨K, hK, hpoly⟩ := exists_natPolynomial_eval_budget
    ((X + C K₀) ^ K₀ + (2 * X + modeProfileLogPolynomial + 3) + 1)
  refine ⟨K, hK, ?_⟩
  intro n d P F D S ρ ε hP hn hd hF hFP hD hDP hS hSP hρ hρP hε hεP
  obtain ⟨hs, hr⟩ := hbase n d P F D S ρ ε hP hn hd hF hFP hD hDP hS hSP hρ hρP hε hεP
  have hprof := modeProfileLog_nonneg hP
  have hδ := modeRemovalMesh_pos d
  have he : S / (ρ * modeRemovalMesh d) ≤ Real.exp (2 * P + modeProfileLog P + 3) := by
    calc
      _ = S * (1 / ρ) * (1 / modeRemovalMesh d) := by ring
      _ ≤ Real.exp P * Real.exp P * Real.exp (modeProfileLog P + 3) := by
        gcongr
        exact modeRemovalMesh_inv_le_exp d hP hd
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hp : (P + K₀) ^ K₀ + (2 * P + modeProfileLog P + 3) + 1 ≤ (P + K) ^ K := by
    simpa [Polynomial.eval₂_pow, modeProfileLogPolynomial_eval] using hpoly P hP
  have hb0 : 0 ≤ (P + K₀) ^ K₀ := by positivity
  constructor
  · exact (add_le_exp_add_one hb0 (by linarith) hs he).trans (Real.exp_le_exp.mpr hp)
  · exact hr.trans (Real.exp_le_exp.mpr (by linarith))

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open Polynomial

theorem exists_cube_residue_threshold_exp_budget (m q : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ (n d : ℕ) (P F L S ρ ε : ℝ),
      0 ≤ P → (n : ℝ) ≤ P → (d : ℝ) ≤ P →
      0 ≤ F → F ≤ Real.exp P → 0 ≤ L → L ≤ Real.exp P →
      0 ≤ S → S ≤ Real.exp P → 0 < ρ → 1 / ρ ≤ Real.exp P →
      0 < ε → 1 / ε ≤ Real.exp P →
      modeResidueSideThreshold m d (cubeModePolynomialBudget q L) S ρ ε ≤ Real.exp ((P + K) ^ K) ∧
      modeRemovalRankThreshold m n d F (cubeModePolynomialBudget q L) S ρ ε ≤ Real.exp ((P + K) ^ K) := by
  obtain ⟨K₀, _, hbase⟩ := exists_cube_mode_threshold_exp_budget m q
  obtain ⟨K, hK, hpoly⟩ := exists_natPolynomial_eval_budget
    ((X + C K₀) ^ K₀ + (2 * X + modeProfileLogPolynomial + 3) + 1)
  refine ⟨K, hK, ?_⟩
  intro n d P F L S ρ ε hP hn hd hF hFP hL hLP hS hSP hρ hρP hε hεP
  obtain ⟨hs, hr⟩ := hbase n d P F L S ρ ε hP hn hd hF hFP hL hLP hS hSP hρ hρP hε hεP
  have hprof := modeProfileLog_nonneg hP
  have hδ := modeRemovalMesh_pos d
  have he : S / (ρ * modeRemovalMesh d) ≤ Real.exp (2 * P + modeProfileLog P + 3) := by
    calc
      _ = S * (1 / ρ) * (1 / modeRemovalMesh d) := by ring
      _ ≤ Real.exp P * Real.exp P * Real.exp (modeProfileLog P + 3) := by
        gcongr
        exact modeRemovalMesh_inv_le_exp d hP hd
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hp : (P + K₀) ^ K₀ + (2 * P + modeProfileLog P + 3) + 1 ≤ (P + K) ^ K := by
    simpa [Polynomial.eval₂_pow, modeProfileLogPolynomial_eval] using hpoly P hP
  have hb0 : 0 ≤ (P + K₀) ^ K₀ := by positivity
  constructor
  · exact (add_le_exp_add_one hb0 (by linarith) hs he).trans (Real.exp_le_exp.mpr hp)
  · exact hr.trans (Real.exp_le_exp.mpr (by linarith))

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem affine_cube_residue_removal_at_error {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (hsize : ∀ k, modeResidueSideThreshold m (Fintype.card (Option K × I))
      (cubeModePolynomialBudget q L) S ρ ε ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : modeRemovalRankThreshold m (Fintype.card I) (Fintype.card (Option K × I))
      C (cubeModePolynomialBudget q L) S ρ ε ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z) :
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤ ε := by
  classical
  let d := Fintype.card (Option K × I)
  let D := cubeModePolynomialBudget q L
  let T := modeRemovalShrink m d D ρ ε
  let B := finiteLayerBiasBudget m (modeRemovalBias m ε)
  have hD : 0 ≤ D := (cubeModePolynomialBudget_pos q hL).le
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (modeRemovalShrink_one_le m d hD hρ hε)
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m (modeRemovalBias_pos m hε)
  have hside := modeRemovalSideThreshold_bounds m d hD hS hρ hε
  have hsizeBase k : modeRemovalSideThreshold m d D S ρ ε ≤ H k :=
    (modeResidueSideThreshold_bounds m d hD hS hρ hε).1.trans (hsize k)
  have hH k : 0 < H k := hside.1.trans_le (hsizeBase k)
  have hsize' k : (stride k : ℝ) * T * (B + 1) ≤ H k := by
    calc
      _ ≤ S * T * (B + 1) := by gcongr; exact hstride k
      _ ≤ H k := hside.2.1.trans (hsizeBase k)
  have hv z : 1 ≤ residueProfileWidth stride V z ∧
      1 / residueProfileWidth stride V z ≤ modeRemovalMesh d :=
    modeResidueWidth_mesh m d hD hS hρ hε (hs z.2) (hstride z.2) (hsize z.2) (hV z) (hwidth z)
  have hmass := shiftedSmoothProductMass_lower (residueProfileCenter residue stride)
    (residueProfileWidth stride V) (residueProfileWidth_pos stride V hs hV)
    (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d) (fun z => (hv z).2) (modeRemovalMesh_small d)
  have hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V) :=
    (div_pos (Finset.prod_pos (fun z _ => residueProfileWidth_pos stride V hs hV z)) (by norm_num)).trans_le hmass
  refine ⟨hZ, ?_⟩
  have hout := affine_cube_residue_removal_of_widths U root difference hlin hL hC hsite frequency hbound hbad
    p hp hm stride hs (modeRemovalBias_pos m hε) hT hS hstride H hH hsize' hrank hR
    Q hQ test htest residue V hV hZ (fun z => (hv z).1) (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d)
    (fun z => (hv z).2) (modeRemovalMesh_small d) hρ (modeRemovalRadius_pos d hε).le hwidth
    (modeRemovalShrink_move m d hρ hε) (modeRemovalBeta_pos hε).le (fun i => modeRemovalBias_le i hε)
  exact hout.trans (modeRemovalError_bound d hε)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem anchored_affine_cube_residue_removal_at_error {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m q : ℕ}
    (anchor : Option K × I → ℤ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (hsize : ∀ k, modeResidueSideThreshold m (Fintype.card (Option K × I))
      (cubeModePolynomialBudget q L) S ρ ε ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : modeRemovalRankThreshold m (Fintype.card I) (Fintype.card (Option K × I))
      C (cubeModePolynomialBudget q L) S ρ ε ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z) :
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => ((anchor + residueLatticeArray residue stride z) (k, j) : ℝ))‖ ≤ ε := by
  classical
  let d := Fintype.card (Option K × I)
  let D := cubeModePolynomialBudget q L
  let T := modeRemovalShrink m d D ρ ε
  let B := finiteLayerBiasBudget m (modeRemovalBias m ε)
  have hD : 0 ≤ D := (cubeModePolynomialBudget_pos q hL).le
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (modeRemovalShrink_one_le m d hD hρ hε)
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m (modeRemovalBias_pos m hε)
  have hside := modeRemovalSideThreshold_bounds m d hD hS hρ hε
  have hsizeBase k : modeRemovalSideThreshold m d D S ρ ε ≤ H k :=
    (modeResidueSideThreshold_bounds m d hD hS hρ hε).1.trans (hsize k)
  have hH k : 0 < H k := hside.1.trans_le (hsizeBase k)
  have hsize' k : (stride k : ℝ) * T * (B + 1) ≤ H k := by
    calc
      _ ≤ S * T * (B + 1) := by gcongr; exact hstride k
      _ ≤ H k := hside.2.1.trans (hsizeBase k)
  have hv z : 1 ≤ residueProfileWidth stride V z ∧
      1 / residueProfileWidth stride V z ≤ modeRemovalMesh d :=
    modeResidueWidth_mesh m d hD hS hρ hε (hs z.2) (hstride z.2) (hsize z.2) (hV z) (hwidth z)
  have hmass := shiftedSmoothProductMass_lower (residueProfileCenter residue stride)
    (residueProfileWidth stride V) (residueProfileWidth_pos stride V hs hV)
    (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d) (fun z => (hv z).2) (modeRemovalMesh_small d)
  have hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V) :=
    (div_pos (Finset.prod_pos (fun z _ => residueProfileWidth_pos stride V hs hV z)) (by norm_num)).trans_le hmass
  refine ⟨hZ, ?_⟩
  have hout := anchored_affine_cube_residue_removal_of_widths anchor U root difference hlin hL hC hsite frequency hbound hbad
    p hp hm stride hs (modeRemovalBias_pos m hε) hT hS hstride H hH hsize' hrank hR
    Q hQ test htest residue V hV hZ (fun z => (hv z).1) (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d)
    (fun z => (hv z).2) (modeRemovalMesh_small d) hρ (modeRemovalRadius_pos d hε).le hwidth
    (modeRemovalShrink_move m d hρ hε) (modeRemovalBeta_pos hε).le (fun i => modeRemovalBias_le i hε)
  exact hout.trans (modeRemovalError_bound d hε)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

theorem affine_coefficient_amplitude_residue_removal_at_error {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (F : (Option K × I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    {Lip : ℝ≥0} (hLip : LipschitzWith Lip F)
    (H : I → ℝ)
    (hsize : ∀ k, modeResidueSideThreshold m (Fintype.card (Option K × I))
      1 S ρ (modeAmplitudeAccuracy Lip ε) ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : modeRemovalRankThreshold m (Fintype.card I) (Fintype.card (Option K × I))
      C 1 S ρ (modeAmplitudeAccuracy Lip ε) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z) :
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      (F (fun t => (residueLatticeArray residue stride z t : ℝ) / V t) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ)))‖ ≤ ε := by
  classical
  let ε₀ := modeAmplitudeAccuracy (Lip : ℝ) ε
  have hε₀ : 0 < ε₀ := modeAmplitudeAccuracy_pos Lip.coe_nonneg hε
  let d := Fintype.card (Option K × I)
  let D : ℝ := 1
  let T := modeRemovalShrink m d D ρ ε₀
  let B := finiteLayerBiasBudget m (modeRemovalBias m ε₀)
  have hD : 0 ≤ D := zero_le_one
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (modeRemovalShrink_one_le m d hD hρ hε₀)
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m (modeRemovalBias_pos m hε₀)
  have hside := modeRemovalSideThreshold_bounds m d hD hS hρ hε₀
  have hsizeBase k : modeRemovalSideThreshold m d D S ρ ε₀ ≤ H k :=
    (modeResidueSideThreshold_bounds m d hD hS hρ hε₀).1.trans (hsize k)
  have hH k : 0 < H k := hside.1.trans_le (hsizeBase k)
  have hsize' k : (stride k : ℝ) * T * (B + 1) ≤ H k := by
    calc
      _ ≤ S * T * (B + 1) := by gcongr; exact hstride k
      _ ≤ H k := hside.2.1.trans (hsizeBase k)
  have hv z : 1 ≤ residueProfileWidth stride V z ∧
      1 / residueProfileWidth stride V z ≤ modeRemovalMesh d :=
    modeResidueWidth_mesh m d hD hS hρ hε₀ (hs z.2) (hstride z.2) (hsize z.2) (hV z) (hwidth z)
  have hmass := shiftedSmoothProductMass_lower (residueProfileCenter residue stride)
    (residueProfileWidth stride V) (residueProfileWidth_pos stride V hs hV)
    (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d) (fun z => (hv z).2) (modeRemovalMesh_small d)
  have hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V) :=
    (div_pos (Finset.prod_pos (fun z _ => residueProfileWidth_pos stride V hs hV z)) (by norm_num)).trans_le hmass
  refine ⟨hZ, ?_⟩
  have hout := affine_coefficient_residue_removal_of_widths_lipschitz_amplitude U hC frequency hbound hbad
    p hp hm stride hs (modeRemovalBias_pos m hε₀) hT hS hstride H hH hsize' hrank hR
    residue V hV hZ (fun z => (hv z).1) (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d)
    (fun z => (hv z).2) (modeRemovalMesh_small d) hρ (modeRemovalRadius_pos d hε₀).le hwidth
    (modeRemovalShrink_move m d hρ hε₀) (modeRemovalBeta_pos hε₀).le (fun i => modeRemovalBias_le i hε₀) F hF hLip
  exact hout.trans (modeAmplitudeError_bound d Lip.coe_nonneg hε)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_affine_cube_residue_uniform_removal (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hbudget⟩ := exists_cube_residue_threshold_exp_budget m q
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest residue V hV hwidth
  obtain ⟨hside, hrankBudget⟩ := hbudget (Fintype.card I) (Fintype.card (Option K × I))
    P C L S ρ ε hP hn hd hC hCP hL hLP hS hSP hρ hρP hε hεP
  exact affine_cube_residue_removal_at_error U root difference hlin hL hC hsite frequency hbound hbad
    p hp hm stride hs hS hρ hε hstride H (fun k => hside.trans (hsize k)) hrank
    (hrankBudget.trans hR) Q hQ test htest residue V hV hwidth

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_affine_cube_ambient_residue_removal (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_affine_cube_residue_uniform_removal m q
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest residue V hV hwidth
  obtain ⟨hZ, hrem⟩ := hremove hP hn hd U root difference hlin hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest residue V hV hwidth
  refine ⟨hZ, ?_⟩
  rw [residueSmoothPMF_expectation]
  exact hrem

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial
open scoped BigOperators

theorem exists_affine_cube_congruence_removal (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (_hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (_hL : 0 ≤ L) (_hC : 0 ≤ C) (_hLP : L ≤ Real.exp P) (_hCP : C ≤ Real.exp P)
    (_hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i, ¬∃ M : (Finset (Fin q) → U i) →ₗ[ℝ] ℝ,
      ∀ P, Homogeneous (i.val + 1) P →
        affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ))) (map (U i).subtype P) =
          M (VectorPolynomial.siteEvaluation
            (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (Q : MvPolynomial (Option K × I) ℝ) (_hQ : Q.totalDegree ≤ 0)
    (test : Finset (Fin q) → (I → ℝ) → ℂ) (_htest : ∀ t v, ‖test t v‖ ≤ 1)
    (G : Finset (ColumnResiduePattern (Option K) I stride)) (_hG : G.Nonempty)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < ∑' x, selectedResidueSmoothWeight stride G V x,
    ‖∑' z : Option K × I → ℤ, ((selectedResidueSmoothPMF stride G V hV hZ z).toReal : ℂ) *
      layeredModeTestedPhase
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p Q (fun s => affineSite root difference s) test (fun k j => (z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_affine_cube_ambient_residue_removal m q
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ J _ P hP hn hd U root difference hlin L C hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest G hG V hV hwidth
  have hh (r : G) := hremove hP hn hd U root difference hlin hL hC hLP hCP
    hsite frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR Q hQ test htest (columnResidueRepresentative stride r.val) V hV hwidth
  choose hZ hrem using hh
  exact selectedResidueSmoothPMF_bound_of_cells stride hs G hG V hV hZ _ hrem

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

def affineCubeModeFactors {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) : Prop :=
  ∀ j, ∃ M : (Finset (Fin q) → U j) →ₗ[ℝ] ℝ,
    ∀ P, Homogeneous (j.val + 1) P →
      affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ)))
        (map (U j).subtype P) = M (VectorPolynomial.siteEvaluation
          (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P)

theorem not_affineCubeModeFactors_iff {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ) :
    ¬affineCubeModeFactors U root difference frequency ↔
      ∃ j, ¬∃ M : (Finset (Fin q) → U j) →ₗ[ℝ] ℝ,
        ∀ P, Homogeneous (j.val + 1) P →
          affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ)))
            (map (U j).subtype P) = M (VectorPolynomial.siteEvaluation
              (fun s => affineSite (fun k => (root k : ℝ)) (fun r k => (difference r k : ℝ)) s) P) := by
  classical
  simp only [affineCubeModeFactors, not_forall]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem affineCubeModeFactors_bounded {K : Type*} [Fintype K] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hf : affineCubeModeFactors U root difference frequency) (j : Fin m) :
    ∃ M : (Finset (Fin q) → U j) →ₗ[ℝ] ℝ,
      ∀ p : VectorPolynomial K ℝ (U j), DegreeLE (1 : K → ℕ) (j.val + 1) p →
        coefficientFunctional (fun d a => (frequency j d a : ℝ)) (map (U j).subtype p) =
          M (VectorPolynomial.siteEvaluation (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p) := by
  obtain ⟨M, hM⟩ := hf j
  refine ⟨M, homogeneous_factorization_to_bounded_site (U j) (j.val + 1)
    (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ))
    (fun d a => (frequency j d a : ℝ)) M ?_⟩
  have hsite : (fun s (k : Option K) => k.elim (1 : ℝ)
      (fun t => ((affineSite root difference s (some t) : ℤ) : ℝ))) =
      (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) := by
    funext s k
    cases k <;> simp [affineSite, Int.cast_sum]
  simpa only [hsite] using hM

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

theorem exists_retained_affine_layer_cover :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K : Type*} [Fintype K] {m q : ℕ}
    (j : Fin m) (root : K → ℤ) (difference : Fin q → K → ℤ)
    {H : ℕ} (_hH : 1 ≤ H)
    (_hE : ∀ s d, RationalHeightLE
      (boundedSiteMatrix (j.val + 1) (fun s k => affineSite root difference s (some k)) s d : ℚ) H)
    {P : ℝ} (_hP : 0 ≤ P)
    (_hD : (Fintype.card (BoundedCoefficientExponent K (j.val + 1)) : ℝ) ≤ P)
    (_hS : (Fintype.card (Finset (Fin q)) : ℝ) ≤ P) (_hHP : (H : ℝ) ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {J : Fin m → Type*} [∀ i, Fintype (J i)]
    (U : ∀ i, Submodule ℝ (J i → ℝ)) (frequency : ∀ i, (K →₀ ℕ) → J i → ℤ)
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (_hfrequency : ∀ d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hretained : affineCubeModeFactors U root difference frequency),
    ∃ b : Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ s a, |(b s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ p : VectorPolynomial K ℝ (U j), DegreeLE (1 : K → ℕ) (j.val + 1) p →
        CircleFourier.character
          (coefficientFunctional (fun d a => (frequency j d a : ℝ)) (map (U j).subtype p) : CircleFourier.Circle) =
        subspaceArrayCharacter (U j) b
          (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
            ((D : ℝ)⁻¹ • VectorPolynomial.siteEvaluation
              (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p)) := by
  obtain ⟨A, hA, hcover⟩ := exists_polynomial_site_cover
  refine ⟨A, hA, ?_⟩
  intro K _ m q j root difference H hH hE P hP hD hS hHP
  obtain ⟨D, hDpos, hDP, hrows⟩ := hcover (j.val + 1)
    (fun s k => affineSite root difference s (some k)) hH hE hP hD hS hHP
  refine ⟨D, hDpos, hDP, ?_⟩
  intro J _ U frequency C hC hCP hfrequency hretained
  obtain ⟨M, hM⟩ := affineCubeModeFactors_bounded U root difference frequency hretained j
  exact hrows (U j) (frequency j) hC hCP hfrequency M hM

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial Polynomial
open scoped BigOperators Classical

theorem exists_retained_affine_common_cover (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {K : Type*} [Fintype K] {q : ℕ}
    (root : K → ℤ) (difference : Fin q → K → ℤ)
    {H : ℕ} (_hH : 1 ≤ H)
    (_hE : ∀ (j : Fin m) s d, RationalHeightLE
      (boundedSiteMatrix (j.val + 1) (fun s k => affineSite root difference s (some k)) s d : ℚ) H)
    {P : ℝ} (_hP : 0 ≤ P)
    (_hD : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent K (j.val + 1)) : ℝ) ≤ P)
    (_hS : (Fintype.card (Finset (Fin q)) : ℝ) ≤ P) (_hHP : (H : ℝ) ≤ Real.exp P),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ {J : Fin m → Type*} [∀ i, Fintype (J i)]
    (U : ∀ i, Submodule ℝ (J i → ℝ)) (frequency : ∀ i, (K →₀ ℕ) → J i → ℤ)
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (_hfrequency : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hretained : affineCubeModeFactors U root difference frequency),
    ∃ b : ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ j s a, |(b j s a : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ (j : Fin m) (p : VectorPolynomial K ℝ (U j)), DegreeLE (1 : K → ℕ) (j.val + 1) p →
        CircleFourier.character
          (coefficientFunctional (fun d a => (frequency j d a : ℝ)) (map (U j).subtype p) : CircleFourier.Circle) =
        subspaceArrayCharacter (U j) (b j)
          (QuotientAddGroup.mk' (subspaceArrayIntegerLattice (Finset (Fin q)) (U j))
            ((D : ℝ)⁻¹ • VectorPolynomial.siteEvaluation
              (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p)) := by
  obtain ⟨A₀, _, hcover⟩ := exists_retained_affine_layer_cover
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget (C (m + 1) * (X + C A₀) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro K _ q root difference H hH hE P hP hD hS hHP
  choose D hDpos hDP hrows using fun j : Fin m =>
    hcover j root difference hH (hE j) hP (hD j) hS hHP
  have hB : 0 ≤ (P + A₀) ^ A₀ := by positivity
  have hbud : ((m : ℝ) + 1) * (P + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [Polynomial.eval₂_pow] using hbudget P hP
  have hprod : (((∏ j, D j) : ℕ) : ℝ) ≤ Real.exp ((m : ℝ) * (P + A₀) ^ A₀) := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _j : Fin m, Real.exp ((P + A₀) ^ A₀) :=
        Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => hDP j)
      _ = _ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  refine ⟨∏ j, D j, Finset.prod_pos (fun j _ => hDpos j),
    hprod.trans (Real.exp_le_exp.mpr (by nlinarith)), ?_⟩
  intro J _ U frequency C hC hCP hfrequency hretained
  choose b hb hchar using fun j => hrows j U frequency hC hCP (hfrequency j) hretained
  refine ⟨(fun j s a => (complementaryPeriod D j : ℤ) * b j s a), ?_, ?_⟩
  · intro j s a
    rw [Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ complementaryPeriod D j from Nat.cast_nonneg _)]
    calc
      _ ≤ (complementaryPeriod D j : ℝ) * Real.exp ((P + A₀) ^ A₀) :=
        mul_le_mul_of_nonneg_left (hb j s a) (Nat.cast_nonneg _)
      _ ≤ (((∏ i, D i) : ℕ) : ℝ) * Real.exp ((P + A₀) ^ A₀) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (complementaryPeriod_le_product D hDpos j))
          (Real.exp_pos _).le
      _ ≤ Real.exp ((m : ℝ) * (P + A₀) ^ A₀) * Real.exp ((P + A₀) ^ A₀) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      _ = Real.exp (((m : ℝ) + 1) * (P + A₀) ^ A₀) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((P + A) ^ A) := Real.exp_le_exp.mpr hbud
  · intro j p hp
    exact (hchar j p hp).trans (subspaceArrayCharacter_common_period D hDpos j (U j) (b j)
      (VectorPolynomial.siteEvaluation (fun s k => ((affineSite root difference s (some k) : ℤ) : ℝ)) p)).symm

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CoefficientPolynomialLift
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule
open scoped BigOperators

variable {D I J V : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (o : OrthonormalBasis I ℝ W)

noncomputable def mixedLiftCoefficient (a : (I → J → ℝ) × (Fin n → J → ℤ)) (j : J) :
    EuclideanSpace ℝ D :=
  mixedRealPoint W b o (fun i => a.1 i j, fun i => (a.2 i j : ℝ) / basisAxisScale b i)

omit [Fintype J] in
theorem mixedLiftCoefficient_eq (a : (I → J → ℝ) × (Fin n → J → ℤ)) (j : J) :
    mixedLiftCoefficient W b o a j = normalizedLatticePoint W b
      (orthonormalMixedChart o (mixedArrayRegroup I (Fin n) J a j)) := rfl

theorem mixedPolynomialPoint_sum (e : J → V →₀ ℕ)
    (a : (I → J → ℝ) × (Fin n → J → ℤ)) (x : V → ℝ) :
    mixedPolynomialPoint W b o e a.1 a.2 x =
      ∑ j, monomialScale x (e j) • mixedLiftCoefficient W b o a j := by
  change mixedRealPoint W b o
    (fun i => MvPolynomial.eval x (monomialArrayPolynomial e (a.1 i)),
      fun i => MvPolynomial.eval x (monomialArrayPolynomial e (fun j => (a.2 i j : ℝ) / basisAxisScale b i))) = _
  simp only [mixedLiftCoefficient, ← map_smul, ← map_sum]
  congr 1
  ext i <;> simp [monomialArrayPolynomial_eval, monomialScale, Finsupp.prod,
    Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, mul_comm]

noncomputable def mixedLiftPolynomial (e : J → V →₀ ℕ)
    (a : (I → J → ℝ) × (Fin n → J → ℤ)) (d : D) : MvPolynomial V ℝ :=
  monomialArrayPolynomial e (fun j => mixedLiftCoefficient W b o a j d)

theorem mixedLiftPolynomial_eval (e : J → V →₀ ℕ)
    (a : (I → J → ℝ) × (Fin n → J → ℤ)) (x : V → ℝ) (d : D) :
    MvPolynomial.eval x (mixedLiftPolynomial W b o e a d) = mixedPolynomialPoint W b o e a.1 a.2 x d := by
  change _ = (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : D => ℝ) d) (mixedPolynomialPoint W b o e a.1 a.2 x)
  rw [mixedPolynomialPoint_sum, map_sum]
  simp [mixedLiftPolynomial, monomialArrayPolynomial_eval, monomialScale, Finsupp.prod, mul_comm]

theorem mixedLiftPolynomial_degree (e : J → V →₀ ℕ)
    (a : (I → J → ℝ) × (Fin n → J → ℤ)) {h : ℕ}
    (he : ∀ j, (e j).sum (fun _ k => k) ≤ h) (d : D) :
    (mixedLiftPolynomial W b o e a d).totalDegree ≤ h := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (he j)

theorem mixedLiftPolynomial_coeff (e : J → V →₀ ℕ) (he : Function.Injective e)
    (a : (I → J → ℝ) × (Fin n → J → ℤ)) (d : D) (j : J) :
    (mixedLiftPolynomial W b o e a d).coeff (e j) = mixedLiftCoefficient W b o a j d :=
  monomialArrayPolynomial_coeff e he _ j

theorem mixedLiftPolynomial_coefficient_bound (e : J → V →₀ ℕ) (he : Function.Injective e)
    (a : (I → J → ℝ) × (Fin n → J → ℤ)) (T : V → ℝ) (hT : ∀ v, 0 < T v)
    {M : ℝ} (hM : 0 ≤ M)
    (hbnd : ∀ j d, |mixedLiftCoefficient W b o a j d| ≤ M / monomialScale T (e j))
    (α : V →₀ ℕ) (d : D) :
    |(mixedLiftPolynomial W b o e a d).coeff α| ≤ M / monomialScale T α := by
  classical
  by_cases hα : ∃ j, e j = α
  · obtain ⟨j, rfl⟩ := hα
    rw [mixedLiftPolynomial_coeff W b o e he]
    exact hbnd j d
  · rw [mixedLiftPolynomial, monomialArrayPolynomial_coeff_zero_of_not_mem e _ α
      (fun j hj => hα ⟨j, hj⟩), abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def coefficientRowPolynomial (c : CoefficientArray (K := K) U) (j : Fin m) (i : J j) :
    MvPolynomial K ℝ :=
  monomialArrayPolynomial Subtype.val (fun d : BoundedCoefficientExponent K (j.val + 1) => (c ⟨j, d⟩).val i)

theorem canonicalCoefficientSample_polynomial_remainder
    (a : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (hc : canonicalCoefficientSample U b hb o a = QuotientAddGroup.mk' (coefficientIntegerLattice U) c) :
    ∃ β : ∀ j, J j → MvPolynomial K ℤ, ∀ j i,
      coefficientRowPolynomial U c j i =
        mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val (a j) i +
          MvPolynomial.map (Int.castRingHom ℝ) (β j i) ∧ (β j i).totalDegree ≤ j.val + 1 := by
  have hd (j : Fin m) (d : BoundedCoefficientExponent K (j.val + 1)) (i : J j) :
      ∃ z : ℤ, (c ⟨j, d⟩).val i - mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) (a j) d i = z := by
    rw [mixedLiftCoefficient_eq]
    exact canonicalCoefficientSample_integer_remainder U b hb o a c hc j d i
  have hj (j : Fin m) := exists_integerPolynomial_remainder Subtype.val
    (fun d : BoundedCoefficientExponent K (j.val + 1) => (c ⟨j, d⟩).val)
    (fun d i => mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) (a j) d i)
    (fun d => d.property) (hd j)
  choose β hβ using hj
  exact ⟨β, hβ⟩

theorem canonicalCoefficientSample_integer_evaluation
    (a : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (hc : canonicalCoefficientSample U b hb o a = QuotientAddGroup.mk' (coefficientIntegerLattice U) c) :
    ∃ β : ∀ j, J j → MvPolynomial K ℤ, (∀ j i, (β j i).totalDegree ≤ j.val + 1) ∧
      ∀ j i (x : K → ℤ), MvPolynomial.eval (fun v => (x v : ℝ)) (coefficientRowPolynomial U c j i) =
        mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
          (a j).1 (a j).2 (fun v => (x v : ℝ)) i + (MvPolynomial.eval x (β j i) : ℝ) := by
  obtain ⟨β, hβ⟩ := canonicalCoefficientSample_polynomial_remainder U b hb o a c hc
  refine ⟨β, fun j i => (hβ j i).2, ?_⟩
  intro j i x
  have h := integerPolynomial_remainder_eval _ _ (β j i) (hβ j i).1 x
  rwa [mixedLiftPolynomial_eval] at h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CoefficientAmbientDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (f : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → ℝ → ℝ)

noncomputable def coefficientAmbientFactor (s : CoefficientSlot K m) :
    (J s.1 → UnitAddCircle) → ℝ :=
  canonicalAmbientTorusDensity (euclideanSubspace (U s.1)) (b s.1) (o s.1)
    (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => f s.1 i s.2)

noncomputable def coefficientAmbientDensity (v : CoefficientAmbientIndex K J → UnitAddCircle) : ℝ :=
  ∏ s : CoefficientSlot K m,
    coefficientAmbientFactor U b o c w f s (coefficientAmbientSlice s v)

variable (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
variable (hf : ∀ j i d (k : ℤ), f j i d ((k : ℝ) / basisAxisScale (b j) i) =
  basisAxisScale (b j) i * (p j i d k).toReal)
variable (hs : ∀ j d x, mixedCoefficientDensity (fun i => c j i d) (fun i => w j i d)
  (fun i => p j i d) x ≠ 0 → ∀ a,
    |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) x) a| ≤ 1/4)

include hf hs in
omit [Fintype K] in
theorem coefficientAmbientFactor_eq (s : CoefficientSlot K m) (x : CoefficientTorus (K := K) U) :
    coefficientAmbientFactor U b o c w f s (coefficientAmbientSlice s (coefficientAmbientTorus U x)) =
      canonicalMixedDensity (euclideanSubspace (U s.1)) (b s.1) (hb s.1) (o s.1)
        (fun i => c s.1 i s.2) (fun i => w s.1 i s.2) (fun i => p s.1 i s.2)
        (euclideanCoefficientEquiv U x s.1 s.2) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (coefficientIntegerLattice U) x
  rw [euclideanCoefficientEquiv_mk]
  exact canonicalAmbientTorusDensity_eq (euclideanSubspace (U s.1)) (b s.1) (hb s.1) (o s.1)
    _ _ _ _ (fun i k => hf s.1 i s.2 k) (hs s.1 s.2)
    ((euclideanSubspaceArrayEquiv (U s.1)).symm (fun _ => v s))

include hf hs in
theorem coefficientAmbientDensity_eq (x : CoefficientTorus (K := K) U) :
    coefficientAmbientDensity U b o c w f (coefficientAmbientTorus U x) =
      canonicalCoefficientDensity U b hb o c w p x := by
  unfold coefficientAmbientDensity canonicalCoefficientDensity canonicalArrayDensity
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro d _
  exact coefficientAmbientFactor_eq U b hb o c w f p hf hs ⟨j, d⟩ x

theorem coefficientAmbientDensity_bounds {B L : ℝ≥0} (hB : 1 ≤ B)
    (hcap : ∀ s x, 0 ≤ coefficientAmbientFactor U b o c w f s x ∧
      coefficientAmbientFactor U b o c w f s x ≤ B)
    (hlip : ∀ s, LipschitzWith L (coefficientAmbientFactor U b o c w f s)) :
    (∀ x, 0 ≤ coefficientAmbientDensity U b o c w f x ∧
      coefficientAmbientDensity U b o c w f x ≤ (B : ℝ)^Fintype.card (CoefficientSlot K m)) ∧
    LipschitzWith (Fintype.card (CoefficientSlot K m) * L * B^Fintype.card (CoefficientSlot K m))
      (coefficientAmbientDensity U b o c w f) := by
  have hl (s : CoefficientSlot K m) : LipschitzWith L
      (fun x => coefficientAmbientFactor U b o c w f s (coefficientAmbientSlice s x)) := by
    simpa only [mul_one, Function.comp_def] using (hlip s).comp (coefficientAmbientSlice_lipschitz (J := J) s)
  obtain ⟨hbnd, hlprod⟩ := bounded_lipschitz_real_prod
    (fun s x => coefficientAmbientFactor U b o c w f s (coefficientAmbientSlice s x)) hB hl
    (fun s x => by rw [abs_of_nonneg (hcap s _).1]; exact (hcap s _).2)
  refine ⟨?_, hlprod⟩
  intro x
  have h0 : 0 ≤ coefficientAmbientDensity U b o c w f x :=
    Finset.prod_nonneg (fun s _ => (hcap s _).1)
  exact ⟨h0, (le_abs_self _).trans (hbnd x)⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AnchoredCoefficientResidueAmbient
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators NNReal

theorem anchored_affine_coefficient_residue_removal_of_widths {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    (origin : Option K → I → ℝ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R T S : ℝ} (hζ : 0 < ζ) (hT : 0 < T) (hS : 0 ≤ S)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ) (hH : ∀ k, 0 < H k)
    (hsize : ∀ k, (stride k : ℝ) * T * (finiteLayerBiasBudget m ζ + 1) ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : layerRemovalRankBudget m (Fintype.card I) C 1
      (finiteLayerBiasBudget m ζ) (2 * T) S ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (hV1 : ∀ z, 1 ≤ residueProfileWidth stride V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / residueProfileWidth stride V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (Option K × I) *
      ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {ρ r β : ℝ} (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z)
    (hmove : (m : ℝ) * 1 ≤ r * ρ * T)
    (hβ : 0 ≤ β) (hpower : ∀ i : Fin m, ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (origin + fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (Option K × I) *
        ((Fintype.card (Option K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  let B := finiteLayerBiasBudget m ζ
  let D : ℝ := 1
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m hζ
  have hD : 0 ≤ D := zero_le_one
  have hA : 0 ≤ 2 * T := by positivity
  have hb (i : Fin m) : multiaffineBiasBudget i.val ζ ≤ B :=
    multiaffineBiasBudget_le_finite i hζ
  obtain ⟨N, hN, hscale, hshift⟩ := exists_mode_shift_lengths m hT hB hρ hr hmove H stride hs hsize V hwidth
  have hbud (i : Fin m) := layerRemovalRankBudget_bounds i (Fintype.card I) hC hD
    (zero_le_one.trans hB) hA hS
  apply anchored_affine_coefficient_mode_residue_removal origin U frequency hbound hbad
    p hp hm N stride hs hζ (fun i k => (hb i).trans (hN k)) H hH hA hscale hrank
    (fun i => by simpa only [D, one_pow, mul_one] using (hbud i).1.trans hR) _ _ residue V hV hZ hV1 hδ hδ1 hmesh hsmall hr _ hβ hpower
  · intro i
    have hi := tensorDenominatorBound_le (H := Fin (i.val + 1))
      (multiaffineBiasBudget_pos i.val hζ).le (fun k => (stride k : ℝ))
      (fun k => Nat.cast_nonneg _) hstride
    have hi' : (∏ j : Fin (i.val + 1) → I,
        (multiaffineBiasBudget i.val ζ * ∏ r, (stride (j r) : ℝ))) ≤
        (multiaffineBiasBudget i.val ζ * S ^ (i.val + 1)) ^ (Fintype.card I ^ (i.val + 1)) := by
      simpa only [Fintype.card_fin] using hi
    apply hi'.trans
    apply le_trans _ ((hbud i).2.1.trans hR)
    exact pow_le_pow_left₀
      (mul_nonneg (multiaffineBiasBudget_pos i.val hζ).le (pow_nonneg hS _))
      (mul_le_mul_of_nonneg_right (hb i) (pow_nonneg hS _)) _
  · intro i
    apply le_trans _ ((hbud i).2.2.trans hR)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hb i) (pow_nonneg hA _))
      (pow_nonneg (Nat.cast_nonneg _) _)
  · intro i z
    have hi : ((i.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hs' : (m : ℝ) * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z := by
      simpa only [mul_one] using hshift z
    exact (mul_le_mul_of_nonneg_right hi
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans hs'

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem anchored_affine_coefficient_residue_removal_at_error {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] {m : ℕ}
    (origin : Option K → I → ℝ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (hC : 0 ≤ C)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (hS : 0 ≤ S) (hρ : 0 < ρ) (hε : 0 < ε)
    (hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (hsize : ∀ k, modeResidueSideThreshold m (Fintype.card (Option K × I))
      1 S ρ ε ≤ H k)
    (hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hR : modeRemovalRankThreshold m (Fintype.card I) (Fintype.card (Option K × I))
      C 1 S ρ ε ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hwidth : ∀ z, ρ * H z.2 ≤ V z) :
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (origin + fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤ ε := by
  classical
  let d := Fintype.card (Option K × I)
  let D : ℝ := 1
  let T := modeRemovalShrink m d D ρ ε
  let B := finiteLayerBiasBudget m (modeRemovalBias m ε)
  have hD : 0 ≤ D := zero_le_one
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (modeRemovalShrink_one_le m d hD hρ hε)
  have hB : 1 ≤ B := finiteLayerBiasBudget_one_le m (modeRemovalBias_pos m hε)
  have hside := modeRemovalSideThreshold_bounds m d hD hS hρ hε
  have hsizeBase k : modeRemovalSideThreshold m d D S ρ ε ≤ H k :=
    (modeResidueSideThreshold_bounds m d hD hS hρ hε).1.trans (hsize k)
  have hH k : 0 < H k := hside.1.trans_le (hsizeBase k)
  have hsize' k : (stride k : ℝ) * T * (B + 1) ≤ H k := by
    calc
      _ ≤ S * T * (B + 1) := by gcongr; exact hstride k
      _ ≤ H k := hside.2.1.trans (hsizeBase k)
  have hv z : 1 ≤ residueProfileWidth stride V z ∧
      1 / residueProfileWidth stride V z ≤ modeRemovalMesh d :=
    modeResidueWidth_mesh m d hD hS hρ hε (hs z.2) (hstride z.2) (hsize z.2) (hV z) (hwidth z)
  have hmass := shiftedSmoothProductMass_lower (residueProfileCenter residue stride)
    (residueProfileWidth stride V) (residueProfileWidth_pos stride V hs hV)
    (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d) (fun z => (hv z).2) (modeRemovalMesh_small d)
  have hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V) :=
    (div_pos (Finset.prod_pos (fun z _ => residueProfileWidth_pos stride V hs hV z)) (by norm_num)).trans_le hmass
  refine ⟨hZ, ?_⟩
  have hout := anchored_affine_coefficient_residue_removal_of_widths origin U hC frequency hbound hbad
    p hp hm stride hs (modeRemovalBias_pos m hε) hT hS hstride H hH hsize' hrank hR
    residue V hV hZ (fun z => (hv z).1) (modeRemovalMesh_pos d).le (modeRemovalMesh_le_one d)
    (fun z => (hv z).2) (modeRemovalMesh_small d) hρ (modeRemovalRadius_pos d hε).le hwidth
    (modeRemovalShrink_move m d hρ hε) (modeRemovalBeta_pos hε).le (fun i => modeRemovalBias_le i hε)
  exact hout.trans (modeRemovalError_bound d hε)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_anchored_affine_coefficient_residue_uniform_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (origin : Option K → I → ℝ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothIndexPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (origin + fun k j => (residueLatticeArray residue stride z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hbudget⟩ := exists_mode_residue_threshold_exp_budget m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ origin J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth
  obtain ⟨hside, hrankBudget⟩ := hbudget (Fintype.card I) (Fintype.card (Option K × I))
    P C 1 S ρ ε hP hn hd hC hCP zero_le_one (Real.one_le_exp hP) hS hSP hρ hρP hε hεP
  exact anchored_affine_coefficient_residue_removal_at_error origin U hC frequency hbound hbad
    p hp hm stride hs hS hρ hε hstride H (fun k => hside.trans (hsize k)) hrank
    (hrankBudget.trans hR) residue V hV hwidth

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem exists_anchored_affine_coefficient_ambient_residue_removal (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {I K : Type*}
    [Fintype I] [DecidableEq I] [Fintype K]
    (origin : Option K → I → ℝ)
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {P : ℝ} (_hP : 0 ≤ P) (_hn : (Fintype.card I : ℝ) ≤ P)
    (_hd : (Fintype.card (Option K × I) : ℝ) ≤ P)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    {C : ℝ} (_hC : 0 ≤ C) (_hCP : C ≤ Real.exp P)
    (frequency : ∀ j, (K →₀ ℕ) → J j → ℤ)
    (_hbound : ∀ j d, d.degree ≤ j.val + 1 → ∀ a, |(frequency j d a : ℝ)| ≤ C)
    (_hbad : ∃ i : Fin m, ∃ P, Homogeneous (i.val + 1) P ∧
      affineModeLift (coefficientFunctional (fun d a => (frequency i d a : ℝ)))
        (map (U i).subtype P) ≠ 0)
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (_hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : I → ℕ) (_hs : ∀ k, 0 < stride k)
    {R S ρ ε : ℝ} (_hS : 0 ≤ S) (_hSP : S ≤ Real.exp P) (_hρ : 0 < ρ) (_hε : 0 < ε)
    (_hρP : 1 / ρ ≤ Real.exp P) (_hεP : 1 / ε ≤ Real.exp P)
    (_hstride : ∀ k, (stride k : ℝ) ≤ S)
    (H : I → ℝ)
    (_hsize : ∀ k, Real.exp ((P + A) ^ A) ≤ H k)
    (_hrank : ∀ i, HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (_hR : Real.exp ((P + A) ^ A) ≤ R)
    (residue : Option K × I → ℤ)
    (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
    (_hwidth : ∀ z, ρ * H z.2 ≤ V z),
    ∃ hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
        (residueProfileWidth stride V),
    ‖∑' z : Option K × I → ℤ, ((residueSmoothPMF residue stride _hs V hV hZ z).toReal : ℂ) *
      layeredCoefficientCharacter
        (fun j => affineModeLift (coefficientFunctional (fun d a => (frequency j d a : ℝ))))
        p (origin + fun k j => (z (k, j) : ℝ))‖ ≤ ε := by
  obtain ⟨A, hA, hremove⟩ := exists_anchored_affine_coefficient_residue_uniform_removal m
  refine ⟨A, hA, ?_⟩
  intro I K _ _ _ origin J _ P hP hn hd U C hC hCP frequency hbound hbad p hp hm stride hs R S ρ ε hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth
  obtain ⟨hZ, hrem⟩ := hremove origin hP hn hd U hC hCP frequency hbound hbad p hp hm stride hs hS hSP hρ hε hρP hεP
    hstride H hsize hrank hR residue V hV hwidth
  refine ⟨hZ, ?_⟩
  rw [residueSmoothPMF_expectation]
  exact hrem

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoundedBooleanRowTransport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

theorem boundedBooleanJetRows_family_transport
    {ι α : Type*} [Fintype α] (h : ι → ℕ)
    (P : (O : ι → Type _) → [∀ i, Fintype (O i)] →
      (∀ i, O i → Finset α) → Prop)
    (hyp : P (fun i => BoundedBooleanJet α (h i)) (fun _ => Subtype.val))
    (inst : ∀ i, Fintype {s : Finset α // s ∈ boundedBooleanJetRows α (h i)}) :
    @P (fun i => {s : Finset α // s ∈ boundedBooleanJetRows α (h i)}) inst
      (fun _ => Subtype.val) := by
  let inst0 : ∀ i, Fintype (BoundedBooleanJet α (h i)) := inferInstance
  let Q (O : ι → Type _) (v : ∀ i, O i → Finset α) : Prop :=
    ∀ inst : ∀ i, Fintype (O i), @P O inst v
  have hq : Q (fun i => BoundedBooleanJet α (h i)) (fun _ => Subtype.val) := by
    intro inst
    exact (congrArg (fun ft : ∀ i, Fintype (BoundedBooleanJet α (h i)) =>
      @P (fun i => BoundedBooleanJet α (h i)) ft (fun _ => Subtype.val))
      (Subsingleton.elim inst0 inst)).mp hyp
  have he : (fun i (s : Finset α) => s.card ≤ h i) =
      (fun i s => s ∈ boundedBooleanJetRows α (h i)) := by
    funext i s
    exact propext (mem_boundedBooleanJetRows (h i) s).symm
  have hnew := (congrArg (fun R : ι → Finset α → Prop =>
    Q (fun i => {s // R i s}) (fun _ => Subtype.val)) he).mp hq
  exact hnew inst

end Erdos3

end

end OAI
end

