import Conjectures.Erdos.ProgressionsPort.G0044
import Conjectures.Erdos.ProgressionsPort.G0045
import Conjectures.Erdos.ProgressionsPort.G0046

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDensityRiemann
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem polynomialDensity_principalTuple_riemann {D α I J N : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    [Fintype I] [Fintype J] [Fintype N]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (p : I → N → MvPolynomial (JointBlockParameter B h α) ℝ)
    {degree : ℕ} (hdegree : ∀ i n, (p i n).totalDegree ≤ degree)
    (C R H K S : ℝ≥0) (hc : ∀ i n, realPolynomialMass (p i n) ≤ C)
    {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (hf : LipschitzWith K f) (hg : Continuous g)
    (hfs : ∀ u, (R : ℝ) < ‖u‖ → f u = 0) (hgs : ∀ n, (S : ℝ) < ‖n‖ → g n = 0)
    (hfb : ∀ u, ‖f u‖ ≤ H) (hg0 : ∀ n, 0 ≤ g n) (hgmass : (∫ n, g n) = 1)
    (L M : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : PrincipalTupleIndex B h → Option α → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α+1)*M j ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ)/L j) < volume.real (scalarCubeDomain α))
    (v : I → ℝ) :
    let ρ := fun x => pivotOutputDensity A (splitFreeColumns F (polynomialColumns p x)) (splitFreeProfile f g) v
    let Lip := pivotKernelLip J A R K *
      (Fintype.card N * polynomialBoxLip (Fintype.card (JointBlockParameter B h α)) degree C) * S
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun z => ρ (fun s => (z ⟨s.1, s.2.1, s.2.2.1⟩ s.2.2.2 : ℝ) / L ⟨s.1, s.2.1, s.2.2.1⟩)) -
      ∫ x, ρ x ∂jointBooleanSource h| ≤
      (2 * (pivotKernelCap J A R H : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + Lip) *
        ∑ j, (M j : ℝ)/L j := by
  dsimp only
  apply principalTuple_residue_riemann_on_box B h L M hL m r hm hmM hsize hsmall
    (fun x => pivotOutputDensity A (splitFreeColumns F (polynomialColumns p x)) (splitFreeProfile f g) v)
  · exact splitPivotDensity_parameter_lipschitzOn A F (polynomialColumns p) (Metric.closedBall 0 1)
      _ R K S (polynomialColumns_lipschitzOn_box p hdegree C hc) hf hg hfs hgs hg0 hgmass v
  · exact (pivotKernelCap J A R H).coe_nonneg
  · intro x _
    exact splitPivotDensity_norm_le_cap A F (polynomialColumns p x) R H S hf.continuous hg hfs hgs hfb hg0 hgmass v

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedTranslationStructureConstants
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial

variable {σ : Type*}

noncomputable def weightedBasisBracketCoefficient (w : σ → ℕ) (d : ℕ) :
    WeightedBasisIndex w d → WeightedBasisIndex w d → WeightedBasisIndex w d → ℤ := by
  classical
  exact fun a b c => match a, b, c with
    | Sum.inl i, Sum.inr a, Sum.inr c =>
        if a.val - Finsupp.single i 1 = c.val then (a.val i : ℤ) else 0
    | Sum.inr a, Sum.inl i, Sum.inr c =>
        -(if a.val - Finsupp.single i 1 = c.val then (a.val i : ℤ) else 0)
    | _, _, _ => 0

variable [Fintype σ]

theorem weightedBasis_structureConstants (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (a b c : WeightedBasisIndex w d) :
    lieStructureConstants (weightedBasis w d hw) a b c =
      (weightedBasisBracketCoefficient w d a b c : ℚ) := by
  classical
  unfold lieStructureConstants
  cases c with
  | inl c =>
      rw [weightedBasis_repr_inl]
      cases a <;> cases b <;> rfl
  | inr c =>
      rw [weightedBasis_repr_inr]
      change (scalarDirectionalDerivative (weightedBasis w d hw a).val.base
        (weightedBasis w d hw b).val.polynomial -
        scalarDirectionalDerivative (weightedBasis w d hw b).val.base
          (weightedBasis w d hw a).val.polynomial).coeff c.val = _
      cases a with
      | inl i =>
          cases b with
          | inl j => simp [weightedBasisBracketCoefficient]
          | inr a =>
              simp [weightedBasisBracketCoefficient, scalarDirectionalDerivative_apply,
                Pi.single_apply, pderiv_monomial, coeff_monomial]
      | inr a =>
          cases b with
          | inl i =>
              simp [weightedBasisBracketCoefficient, scalarDirectionalDerivative_apply,
                Pi.single_apply, pderiv_monomial, coeff_monomial]
          | inr b => simp [weightedBasisBracketCoefficient]

omit [Fintype σ] in
theorem weightedBasisBracketCoefficient_natAbs_le (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (a b c : WeightedBasisIndex w d) :
    (weightedBasisBracketCoefficient w d a b c).natAbs ≤ d := by
  classical
  have hb : ∀ (i : σ) (a : {a : σ →₀ ℕ | Finsupp.weight w a < d}), a.val i ≤ d := by
    intro i a
    exact (Finsupp.le_weight w (hw i).ne' a.val).trans (Nat.le_of_lt a.property)
  cases a <;> cases b <;> cases c <;>
    simp only [weightedBasisBracketCoefficient, Int.natAbs_neg] <;>
    (try split_ifs) <;>
    simp only [Int.natAbs_zero, Int.natAbs_natCast, Nat.zero_le] <;> exact hb _ _

theorem weightedBasis_structure_height_succ (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (a b c : WeightedBasisIndex w d) :
    RationalHeightLE (lieStructureConstants (weightedBasis w d hw) a b c) (d + 1) := by
  rw [weightedBasis_structureConstants]
  constructor
  · simpa using (weightedBasisBracketCoefficient_natAbs_le w d hw a b c).trans (Nat.le_succ d)
  · simp

theorem weightedBasis_structure_height (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (a b c : WeightedBasisIndex w d) :
    RationalHeightLE (lieStructureConstants (weightedBasis w d hw) a b c) (2 * d + 1) :=
  (weightedBasis_structure_height_succ w d hw a b c).mono (by omega)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.JointAffineL1Parameter
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem affineProductProfile_range_bound {J : Type*} [Fintype J]
    (c w : J → ℝ) {δ : ℝ≥0} (hδ : 0 < δ) (hw : ∀ j, (δ : ℝ) ≤ w j) (x : J → ℝ) :
    affineProductProfile c w x ∈ Set.Icc (0 : ℝ) ((δ⁻¹^Fintype.card J : ℝ≥0) : ℝ) := by
  have hwpos : ∀ j, 0 < w j := fun j => (show (0 : ℝ) < δ from hδ).trans_le (hw j)
  refine ⟨affineProductProfile_nonneg c w hwpos x, ?_⟩
  have hb := affineProductProfile_cap c w (show (0 : ℝ) < δ from hδ) hw x
  rw [Real.norm_eq_abs, abs_of_nonneg (affineProductProfile_nonneg c w hwpos x)] at hb
  simpa only [NNReal.coe_pow, NNReal.coe_inv] using hb

theorem affineCoefficientDensity_split {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I J ℤ) (C : Matrix I N ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (hfull : ((Matrix.fromCols A C).submatrix id (s.trans Function.Embedding.inl)).det ≠ 0)
    (S : J → ℝ) (T : N → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hT : ∀ n, 0 < T n)
    (hP : ∀ i, 0 < P i) (c w : J ⊕ N → ℝ) {δ : ℝ≥0} (hδ : 0 < δ)
    (hw : ∀ j, (δ : ℝ) ≤ w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R) :
    selectedCoefficientDensity (Matrix.fromCols A C) (s.trans Function.Embedding.inl) hfull
      (Sum.elim S T) P (Sum.rec hS hT) hP (affineProductProfile c w) =
      pivotOutputDensity
        (normalizedPivotEquiv (A.submatrix id s) hA (fun i => S (s i)) P (fun i => hS (s i)) hP)
        (splitFreeColumns
          (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) P))
          (matrixSupCLM (normalizedIntegerColumns C T P)))
        (splitFreeProfile
          (selectedCoefficientProfile s (affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j))))
          (affineProductProfile (fun n => c (.inr n)) (fun n => w (.inr n)))) := by
  have hwpos : ∀ j, 0 < w j := fun j => (show (0 : ℝ) < δ from hδ).trans_le (hw j)
  rw [affineProductProfile_joined]
  exact selectedCoefficientDensity_split A C s hA hfull S T P hS hT hP _ _ R R
    (δ⁻¹^Fintype.card J) (δ⁻¹^Fintype.card N) (affineProductProfileLip J δ) (affineProductProfileLip N δ)
    (affineProductProfile_lipschitz _ _ hδ (fun j => hw (.inl j)))
    (affineProductProfile_lipschitz _ _ hδ (fun n => hw (.inr n)))
    (affineProductProfile_range_bound _ _ hδ (fun j => hw (.inl j)))
    (affineProductProfile_range_bound _ _ hδ (fun n => hw (.inr n)))
    (affineProductProfile_zero_outside _ _ (fun j => hwpos (.inl j)) R.coe_nonneg (fun j => hsupport (.inl j)))
    (affineProductProfile_zero_outside _ _ (fun n => hwpos (.inr n)) R.coe_nonneg (fun n => hsupport (.inr n)))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def affineSelectedJetDensity {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : I → Finset α)
    (c w : J ⊕ N → ℝ) (x : X → ℝ) : (I → ℝ) → ℝ :=
  normalizedJetDensity A F e input z rows
    (selectedCoefficientProfile s (affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j))))
    (affineProductProfile (fun n => c (.inr n)) (fun n => w (.inr n))) x

theorem affineSelectedJetDensity_bounds {Z X K α I J N : Type*}
    [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : I → Finset α) {degree : ℕ} (hd : ∀ n, (e n).sum (fun _ k => k) ≤ degree)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w (.inl j)) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    (v : I → ℝ) :
    (∀ x, ‖affineSelectedJetDensity s A F e input z rows c w x v‖ ≤
      pivotKernelCap (UnselectedColumn s) A R (δ⁻¹^Fintype.card J)) ∧
    LipschitzOnWith (pivotKernelLip (UnselectedColumn s) A R (affineProductProfileLip J δ) *
      (Fintype.card N * polynomialBoxLip (Fintype.card X) degree (normalizedJetMass α degree)) * R)
      (fun x => affineSelectedJetDensity s A F e input z rows c w x v) (Metric.closedBall 0 1) := by
  have hcap := affineProductProfile_cap (fun j => c (.inl j)) (fun j => w (.inl j))
    (show (0 : ℝ) < δ from hδ) hwidth
  have hcap' : ∀ x, ‖affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j)) x‖ ≤
      ((δ⁻¹^Fintype.card J : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_pow, NNReal.coe_inv] using hcap
  exact normalizedJetDensity_bounds A F e input z hz rows hd R (δ⁻¹^Fintype.card J)
    (affineProductProfileLip J δ) R
    (selectedCoefficientProfile_lipschitz s (affineProductProfile_lipschitz _ _ hδ hwidth))
    (affineProductProfile_contDiff _ _).continuous
    (selectedCoefficientProfile_zero_outside s
      (affineProductProfile_zero_outside _ _ (fun j => hw (.inl j)) R.coe_nonneg (fun j => hsupport (.inl j))))
    (affineProductProfile_zero_outside _ _ (fun n => hw (.inr n)) R.coe_nonneg (fun n => hsupport (.inr n)))
    (selectedCoefficientProfile_norm_le s hcap')
    (affineProductProfile_nonneg _ _ (fun n => hw (.inr n)))
    (affineProductProfile_integral _ _ (fun n => hw (.inr n))) v

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def affineJetL1Cost (P α J N : Type*) [Fintype P] [Fintype α] [Fintype J] [Fintype N]
    {I : Type*} [Fintype I] (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (degree : ℕ) (δ R : ℝ≥0) : ℝ≥0 :=
  (Fintype.card J * (4 * probabilityProfileLipschitz / δ) * ‖A.symm.toContinuousLinearMap‖₊) *
    (Fintype.card N * polynomialBoxLip (Fintype.card P) degree (normalizedJetMass α degree)) * R

theorem affineSelectedJetDensity_l1_regular {Z P K α I J N : Type*}
    [Fintype P] [DecidableEq P] [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : I → Finset α) {degree : ℕ} (hd : ∀ n, (e n).sum (fun _ k => k) ≤ degree)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w (.inl j)) (R : ℝ≥0) (hsupport : ∀ j, |c j| + w j ≤ R)
    (a : P → ℝ) (ha : a ∈ Metric.closedBall 0 1) (b : P → ℝ) (hb : b ∈ Metric.closedBall 0 1) :
    (∫ v, |affineSelectedJetDensity s A F e input z rows c w a v -
      affineSelectedJetDensity s A F e input z rows c w b v|) ≤
        affineJetL1Cost P α J N A degree δ R * dist a b := by
  have hf : Continuous (selectedCoefficientProfile s
      (affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j)))) :=
    (affineProductProfile_contDiff (fun j => c (.inl j)) (fun j => w (.inl j))).continuous.comp
      (selectedCoefficientEquiv_lipschitz s).continuous
  apply normalizedJetDensity_l1_regular A F e input z hz rows hd hf
    (affineProductProfile_contDiff (fun n => c (.inr n)) (fun n => w (.inr n))).continuous R R
    (Fintype.card J * (4 * probabilityProfileLipschitz / δ) * ‖A.symm.toContinuousLinearMap‖₊)
    (selectedCoefficientProfile_zero_outside s (affineProductProfile_zero_outside _ _
      (fun j => hw (.inl j)) R.coe_nonneg (fun j => hsupport (.inl j))))
    (affineProductProfile_zero_outside _ _ (fun n => hw (.inr n)) R.coe_nonneg (fun n => hsupport (.inr n)))
    (selectedCoefficientProfile_nonneg s (affineProductProfile_nonneg _ _ (fun j => hw (.inl j))))
    (affineProductProfile_nonneg _ _ (fun n => hw (.inr n)))
    _ (affineProductProfile_integral _ _ (fun n => hw (.inr n))) _ a ha b hb
  · rw [selectedCoefficientProfile_integral, affineProductProfile_integral _ _ (fun j => hw (.inl j))]
  · intro u v
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_ofNat, coe_nnnorm] using
      affineSelectedPivot_translation_l1 s A F (fun j => c (.inl j)) (fun j => w (.inl j))
        (show (0 : ℝ) < δ from hδ) hwidth u v

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem affineSelectedJetDensity_principalTuple_riemann {Z K D α I J N : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    [Fintype I] [Fintype J] [Fintype N]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ JointBlockParameter B h α)
    (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1) (rows : I → Finset α)
    {degree : ℕ} (hd : ∀ n, (e n).sum (fun _ k => k) ≤ degree)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w (.inl j)) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    (L M : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : PrincipalTupleIndex B h → Option α → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α+1)*M j ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ)/L j) < volume.real (scalarCubeDomain α))
    (v : I → ℝ) :
    let ρ := fun x => affineSelectedJetDensity s A F e input z rows c w x v
    let Cap := pivotKernelCap (UnselectedColumn s) A R (δ⁻¹^Fintype.card J)
    let Lip := pivotKernelLip (UnselectedColumn s) A R (affineProductProfileLip J δ) *
      (Fintype.card N * polynomialBoxLip (Fintype.card (JointBlockParameter B h α)) degree
        (normalizedJetMass α degree)) * R
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun y => ρ (fun a => (y ⟨a.1, a.2.1, a.2.2.1⟩ a.2.2.2 : ℝ) / L ⟨a.1, a.2.1, a.2.2.1⟩)) -
      ∫ x, ρ x ∂jointBooleanSource h| ≤
      (2 * (Cap : ℝ) * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + Lip) *
        ∑ j, (M j : ℝ)/L j := by
  dsimp only
  have hb := affineSelectedJetDensity_bounds s A F e input z hz rows hd c w hw hδ hwidth R hsupport v
  exact principalTuple_residue_riemann_on_box B h L M hL m r hm hmM hsize hsmall _ hb.2
    (pivotKernelCap (UnselectedColumn s) A R (δ⁻¹^Fintype.card J)).coe_nonneg (fun x _ => hb.1 x)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem splitPivotDensity_output_lipschitz {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (B : (J → ℝ) →L[ℝ] (I → ℝ))
    (C : (N → ℝ) →L[ℝ] (I → ℝ)) {f : (J → ℝ) × (I → ℝ) → ℝ} {g : (N → ℝ) → ℝ}
    (R K S : ℝ≥0) (hf : LipschitzWith K f) (hg : Continuous g)
    (hfs : ∀ p, (R : ℝ) < ‖p‖ → f p = 0) (hgs : ∀ n, (S : ℝ) < ‖n‖ → g n = 0)
    (hg0 : ∀ n, 0 ≤ g n) (hgmass : (∫ n, g n) = 1) :
    LipschitzWith (pivotKernelLip J A R K)
      (pivotOutputDensity A (splitFreeColumns B C) (splitFreeProfile f g)) := by
  have hρ := pivotOutputDensity_lipschitz A B R K hf hfs
  have hi (v : I → ℝ) : Integrable (fun n => g n*pivotOutputDensity A B f (v-C n)) :=
    compactBox_integrable _ (hg.mul (hρ.continuous.comp (by fun_prop))) S
      (fun n hn => by rw [hgs n hn, zero_mul])
  apply LipschitzWith.of_dist_le_mul
  intro v w
  rw [Real.dist_eq, splitPivotDensity_formula A B C hf.continuous hg hfs hgs v,
    splitPivotDensity_formula A B C hf.continuous hg hfs hgs w]
  apply fixedKernelMixture_difference_le volume g _ _ (compactBox_integrable g hg S hgs) hg0 hgmass (hi v) (hi w)
  intro n _
  simpa only [Real.dist_eq, dist_sub_right] using hρ.dist_le_mul (v-C n) (w-C n)

theorem affineSelectedJetDensity_output_lipschitz {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : I → Finset α)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w (.inl j)) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    (x : X → ℝ) :
    LipschitzWith (pivotKernelLip (UnselectedColumn s) A R (affineProductProfileLip J δ))
      (affineSelectedJetDensity s A F e input z rows c w x) := by
  apply splitPivotDensity_output_lipschitz A F _ R (affineProductProfileLip J δ) R
    (selectedCoefficientProfile_lipschitz s (affineProductProfile_lipschitz _ _ hδ hwidth))
    (affineProductProfile_contDiff _ _).continuous
    (selectedCoefficientProfile_zero_outside s
      (affineProductProfile_zero_outside _ _ (fun j => hw (.inl j)) R.coe_nonneg (fun j => hsupport (.inl j))))
    (affineProductProfile_zero_outside _ _ (fun n => hw (.inr n)) R.coe_nonneg (fun n => hsupport (.inr n)))
    (affineProductProfile_nonneg _ _ (fun n => hw (.inr n)))
    (affineProductProfile_integral _ _ (fun n => hw (.inr n)))

theorem affineSelectedJetDensity_output_cap {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : I → Finset α)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w (.inl j)) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    (x : X → ℝ) (v : I → ℝ) :
    |affineSelectedJetDensity s A F e input z rows c w x v| ≤
      pivotKernelCap (UnselectedColumn s) A R (δ⁻¹^Fintype.card J) := by
  have hcap : ∀ u, ‖affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j)) u‖ ≤
      ((δ⁻¹^Fintype.card J : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_pow, NNReal.coe_inv] using
      affineProductProfile_cap (fun j => c (.inl j)) (fun j => w (.inl j))
        (show (0 : ℝ) < δ from hδ) hwidth
  exact splitPivotDensity_norm_le_cap A F _ R (δ⁻¹^Fintype.card J) R
    (selectedCoefficientProfile_lipschitz s (affineProductProfile_lipschitz _ _ hδ hwidth)).continuous
    (affineProductProfile_contDiff _ _).continuous
    (selectedCoefficientProfile_zero_outside s
      (affineProductProfile_zero_outside _ _ (fun j => hw (.inl j)) R.coe_nonneg (fun j => hsupport (.inl j))))
    (affineProductProfile_zero_outside _ _ (fun n => hw (.inr n)) R.coe_nonneg (fun n => hsupport (.inr n)))
    (selectedCoefficientProfile_norm_le s hcap) (affineProductProfile_nonneg _ _ (fun n => hw (.inr n)))
    (affineProductProfile_integral _ _ (fun n => hw (.inr n))) v

theorem affineSelectedJetDensity_output_support {Z X K α I J N : Type*}
    [Fintype X] [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : I → Finset α) {degree : ℕ} (hd : ∀ n, (e n).sum (fun _ k => k) ≤ degree)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    (x : X → ℝ) (hx : ‖x‖ ≤ 1) (v : I → ℝ)
    (hv : (normalizedJetOutputRadius α N A F degree R R : ℝ) < ‖v‖) :
    affineSelectedJetDensity s A F e input z rows c w x v = 0 := by
  exact normalizedJetDensity_zero_outside A F e input z hz rows hd R R
    ((affineProductProfile_contDiff _ _).continuous.comp (selectedCoefficientEquiv_lipschitz s).continuous)
    (affineProductProfile_contDiff _ _).continuous
    (selectedCoefficientProfile_zero_outside s
      (affineProductProfile_zero_outside _ _ (fun j => hw (.inl j)) R.coe_nonneg (fun j => hsupport (.inl j))))
    (affineProductProfile_zero_outside _ _ (fun n => hw (.inr n)) R.coe_nonneg (fun n => hsupport (.inr n)))
    x hx v hv

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def jointAffineJetDensity {Q Z X K α : Type*} [Fintype Q]
    [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : ∀ q, I q → Finset α) (c w : ∀ q, J q ⊕ N q → ℝ)
    (x : X → ℝ) (v : ∀ q, I q → ℝ) : ℝ :=
  ∏ q, affineSelectedJetDensity (s q) (A q) (F q) (e q) input z (rows q) (c q) (w q) x (v q)

theorem jointAffineJetDensity_bounds {Q Z X K α : Type*} [Fintype Q]
    [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : ∀ q, I q → Finset α) (degree : Q → ℕ)
    (hd : ∀ q n, (e q n).sum (fun _ k => k) ≤ degree q)
    (c w : ∀ q, J q ⊕ N q → ℝ) (hw : ∀ q j, 0 < w q j) (δ R : Q → ℝ≥0)
    (hδ : ∀ q, 0 < δ q) (hwidth : ∀ q j, (δ q : ℝ) ≤ w q (.inl j))
    (hsupport : ∀ q j, |c q j|+w q j ≤ R q)
    (Cap Lip : ℝ≥0) (hCap : 1 ≤ Cap)
    (hcap : ∀ q, pivotKernelCap (UnselectedColumn (s q)) (A q) (R q) ((δ q)⁻¹^Fintype.card (J q)) ≤ Cap)
    (hlip : ∀ q, pivotKernelLip (UnselectedColumn (s q)) (A q) (R q) (affineProductProfileLip (J q) (δ q)) *
      (Fintype.card (N q) * polynomialBoxLip (Fintype.card X) (degree q) (normalizedJetMass α (degree q))) * R q ≤ Lip)
    (v : ∀ q, I q → ℝ) :
    (∀ x, |jointAffineJetDensity s A F e input z rows c w x v| ≤ (Cap : ℝ)^Fintype.card Q) ∧
      LipschitzOnWith (Fintype.card Q*Lip*Cap^Fintype.card Q)
        (fun x => jointAffineJetDensity s A F e input z rows c w x v) (Metric.closedBall 0 1) := by
  let f := fun q x => affineSelectedJetDensity (s q) (A q) (F q) (e q) input z (rows q) (c q) (w q) x (v q)
  have hreg (q) := affineSelectedJetDensity_bounds (s q) (A q) (F q) (e q) input z hz
    (rows q) (hd q) (c q) (w q) (hw q) (hδ q) (hwidth q) (R q) (hsupport q) (v q)
  have hfcap : ∀ q x, |f q x| ≤ Cap := fun q x => (hreg q).1 x |>.trans (hcap q)
  have hfLip : ∀ q, LipschitzOnWith Lip (f q) (Metric.closedBall 0 1) := by
    intro q
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact ((hreg q).2.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (show (_ : ℝ) ≤ Lip from hlip q) dist_nonneg)
  exact ⟨finiteProduct_cap f Cap.coe_nonneg hfcap,
    finiteProduct_lipschitzOn f (Metric.closedBall 0 1) Cap Lip hCap hfLip (fun q x _ => hfcap q x)⟩

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def affineJetL1Log (u a j n d : ℕ) (p v : ℝ) : ℝ :=
  j + 4 * (probabilityProfileLipschitz : ℝ) + 2*p + v +
    n + 3*(u : ℝ)*d + (a : ℝ)*(d+1)

theorem affineJetL1Log_nonneg (u a j n d : ℕ) {p v : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) : 0 ≤ affineJetL1Log u a j n d p v := by
  unfold affineJetL1Log
  positivity

theorem affineJetL1Cost_le_exp (P α J N : Type*)
    [Fintype P] [Fintype α] [Fintype J] [Fintype N]
    {I : Type*} [Fintype I] (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (d : ℕ)
    (δ R : ℝ≥0) {p v : ℝ} (hδ : (δ : ℝ)⁻¹ ≤ Real.exp p)
    (hR : (R : ℝ) ≤ Real.exp p) (hi : ‖A.symm.toContinuousLinearMap‖ ≤ Real.exp v) :
    (affineJetL1Cost P α J N A d δ R : ℝ) ≤
      Real.exp (affineJetL1Log (Fintype.card P) (Fintype.card α)
        (Fintype.card J) (Fintype.card N) d p v) := by
  have hj : (Fintype.card J : ℝ) ≤ Real.exp (Fintype.card J : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card J : ℝ)]
  have ha : 4 * (probabilityProfileLipschitz : ℝ) ≤
      Real.exp (4 * (probabilityProfileLipschitz : ℝ)) := by
    linarith [Real.add_one_le_exp (4 * (probabilityProfileLipschitz : ℝ))]
  have hn := normalizedJetColumnLip_le_exp α (Fintype.card N) (Fintype.card P) d
  simp only [affineJetL1Cost, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_inv,
    NNReal.coe_ofNat, coe_nnnorm, div_eq_mul_inv]
  calc
    _ ≤ (Real.exp (Fintype.card J : ℝ) *
        (Real.exp (4 * (probabilityProfileLipschitz : ℝ)) * Real.exp p) * Real.exp v) *
        Real.exp (Fintype.card N + 3*(Fintype.card P : ℝ)*d + (Fintype.card α : ℝ)*(d+1)) *
        Real.exp p := by gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold affineJetL1Log
      ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def affineSelectedJetProfile {I J N : Type*} [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (c w : J ⊕ N → ℝ) : (UnselectedColumn s ⊕ N → ℝ) × (I → ℝ) → ℝ :=
  splitFreeProfile
    (selectedCoefficientProfile s (affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j))))
    (affineProductProfile (fun n => c (.inr n)) (fun n => w (.inr n)))

theorem affineSelectedJetProfile_probability_data {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J) (c w : J ⊕ N → ℝ)
    (hw : ∀ j, 0 < w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R) :
    Integrable (affineSelectedJetProfile s c w) ∧
      (∀ u, 0 ≤ affineSelectedJetProfile s c w u) ∧
      (∫ u, affineSelectedJetProfile s c w u) = 1 := by
  have hf : Continuous (selectedCoefficientProfile s
      (affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j)))) :=
    (affineProductProfile_contDiff (fun j => c (.inl j)) (fun j => w (.inl j))).continuous.comp
      (selectedCoefficientEquiv_lipschitz s).continuous
  have hg := (affineProductProfile_contDiff (fun n => c (.inr n)) (fun n => w (.inr n))).continuous
  have hfs := selectedCoefficientProfile_zero_outside s
    (affineProductProfile_zero_outside _ _ (fun j => hw (.inl j)) R.coe_nonneg (fun j => hsupport (.inl j)))
  have hgs := affineProductProfile_zero_outside _ _ (fun n => hw (.inr n)) R.coe_nonneg
    (fun n => hsupport (.inr n))
  refine ⟨splitFreeProfile_integrable hf hg hfs hgs,
    splitFreeProfile_nonneg (selectedCoefficientProfile_nonneg s
      (affineProductProfile_nonneg _ _ (fun j => hw (.inl j))))
      (affineProductProfile_nonneg _ _ (fun n => hw (.inr n))), ?_⟩
  change (∫ u, splitFreeProfile _ _ u) = 1
  rw [splitFreeProfile_integral hf hg hfs hgs, selectedCoefficientProfile_integral,
    affineProductProfile_integral _ _ (fun j => hw (.inl j)),
    affineProductProfile_integral _ _ (fun n => hw (.inr n)), one_mul]

theorem jointAffineJetDensity_law {Q Z X K α : Type*} [Fintype Q]
    [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : ∀ q, I q → Finset α) (c w : ∀ q, J q ⊕ N q → ℝ) (hw : ∀ q j, 0 < w q j)
    (R : Q → ℝ≥0) (hsupport : ∀ q j, |c q j|+w q j ≤ R q) (x : X → ℝ) :
    (Measure.pi (fun q => realDensityMeasure volume (affineSelectedJetProfile (s q) (c q) (w q)))).map
      (fun u q => A q (u q).2 +
        splitFreeColumns (F q)
          (polynomialColumns (fun o n => normalizedJetColumn (e q n) input z (rows q o)) x) (u q).1) =
      realDensityMeasure (Measure.pi (fun q => (volume : Measure (I q → ℝ))))
        (jointAffineJetDensity s A F e input z rows c w x) := by
  let V := fun q => splitFreeColumns (F q)
    (polynomialColumns (fun o n => normalizedJetColumn (e q n) input z (rows q o)) x)
  have hp (q) := affineSelectedJetProfile_probability_data (s q) (c q) (w q) (hw q) (R q) (hsupport q)
  let : ∀ q, IsProbabilityMeasure (realDensityMeasure volume (affineSelectedJetProfile (s q) (c q) (w q))) :=
    fun q => realDensityMeasure_probability volume _ (hp q).1 (hp q).2.1 (hp q).2.2
  have hm (q) : Measurable (fun u : (UnselectedColumn (s q) ⊕ N q → ℝ) × (I q → ℝ) =>
      A q u.2 + V q u.1) := by fun_prop
  change (Measure.pi _).map
    (fun (u : ∀ q, (UnselectedColumn (s q) ⊕ N q → ℝ) × (I q → ℝ)) q =>
      A q (u q).2 + V q (u q).1) = _
  rw [Measure.pi_map_pi (fun q => (hm q).aemeasurable)]
  have hlaw (q) := pivotOutputDensity_law (A q) (V q) (hp q).1 (hp q).2.1
  simp_rw [hlaw]
  exact realDensityMeasure_pi (fun _ => volume) _
    (fun q => pivotOutputDensity_integrable (A q) (V q) (hp q).1)
    (fun q => pivotOutputDensity_nonneg (A q) (V q) (hp q).2.1)

theorem jointAffineJetDensity_probability_data {Q Z X K α : Type*} [Fintype Q]
    [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : ∀ q, I q → Finset α) (c w : ∀ q, J q ⊕ N q → ℝ) (hw : ∀ q j, 0 < w q j)
    (R : Q → ℝ≥0) (hsupport : ∀ q j, |c q j|+w q j ≤ R q) (x : X → ℝ) :
    Integrable (jointAffineJetDensity s A F e input z rows c w x) (Measure.pi (fun _ => volume)) ∧
      (∀ v, 0 ≤ jointAffineJetDensity s A F e input z rows c w x v) ∧
      (∫ v, jointAffineJetDensity s A F e input z rows c w x v ∂Measure.pi (fun _ => volume)) = 1 := by
  let V := fun q => splitFreeColumns (F q)
    (polynomialColumns (fun o n => normalizedJetColumn (e q n) input z (rows q o)) x)
  have hp (q) := affineSelectedJetProfile_probability_data (s q) (c q) (w q) (hw q) (R q) (hsupport q)
  have hfi (q) := pivotOutputDensity_integrable (A q) (V q) (hp q).1
  refine ⟨Integrable.fintype_prod_dep hfi, ?_, ?_⟩
  · intro v
    exact Finset.prod_nonneg (fun q _ => pivotOutputDensity_nonneg (A q) (V q) (hp q).2.1 (v q))
  · change (∫ v, (∏ q, pivotOutputDensity (A q) (V q) (affineSelectedJetProfile (s q) (c q) (w q)) (v q))
      ∂Measure.pi (fun _ => volume)) = 1
    rw [integral_fintype_prod_eq_prod]
    apply Finset.prod_eq_one
    intro q _
    exact (pivotOutputDensity_integral (A q) (V q) (hp q).1).trans (hp q).2.2

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem jointAffineJetDensity_measurable_comp {Ω Q Z X K α : Type*}
    [MeasurableSpace Ω] [Fintype Q] [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X)
    (rows : ∀ q, I q → Finset α) (c w : ∀ q, J q ⊕ N q → ℝ)
    (hw : ∀ q j, 0 < w q j) (R : Q → ℝ≥0) (hsupport : ∀ q j, |c q j|+w q j ≤ R q)
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun ω => z ω j))
    (x : Ω → X → ℝ) (hx : ∀ j, Measurable (fun ω => x ω j))
    (v : Ω → ∀ q, I q → ℝ) (hv : ∀ q i, Measurable (fun ω => v ω q i)) :
    Measurable (fun ω => jointAffineJetDensity s A F e input (z ω) rows c w (x ω) (v ω)) := by
  have hm (q) : Measurable (fun ω =>
      affineSelectedJetDensity (s q) (A q) (F q) (e q) input (z ω) (rows q) (c q) (w q) (x ω) (v ω q)) :=
    normalizedJetDensity_measurable_comp (Ω := Ω) (A q) (F q) (e q) input (rows q)
      ((affineProductProfile_contDiff _ _).continuous.comp (selectedCoefficientEquiv_lipschitz (s q)).continuous)
      (affineProductProfile_contDiff _ _).continuous
      (selectedCoefficientProfile_zero_outside (s q)
        (affineProductProfile_zero_outside _ _ (fun j => hw q (.inl j)) (R q).coe_nonneg
          (fun j => hsupport q (.inl j))))
      (affineProductProfile_zero_outside _ _ (fun n => hw q (.inr n)) (R q).coe_nonneg
        (fun n => hsupport q (.inr n)))
      z hz x hx (fun ω => v ω q) (hv q)
  unfold jointAffineJetDensity
  exact Finset.measurable_prod Finset.univ (fun q _ => hm q)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem affineSelectedJetDensity_probability_data {Z P K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (rows : I → Finset α)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) (R : ℝ≥0) (hsupport : ∀ j, |c j| + w j ≤ R)
    (x : P → ℝ) :
    (∀ v, 0 ≤ affineSelectedJetDensity s A F e input z rows c w x v) ∧
      Integrable (affineSelectedJetDensity s A F e input z rows c w x) ∧
      (∫ v, affineSelectedJetDensity s A F e input z rows c w x v) = 1 := by
  have hp := affineSelectedJetProfile_probability_data s c w hw R hsupport
  exact ⟨pivotOutputDensity_nonneg _ _ hp.2.1, pivotOutputDensity_integrable _ _ hp.1,
    (pivotOutputDensity_integral _ _ hp.1).trans hp.2.2⟩

theorem jointAffineJetDensity_l1_regular {Q Z P K α : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype P] [DecidableEq P] [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ P) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (rows : ∀ q, I q → Finset α) (degree : Q → ℕ) (hd : ∀ q n, (e q n).sum (fun _ k => k) ≤ degree q)
    (c w : ∀ q, J q ⊕ N q → ℝ) (hw : ∀ q j, 0 < w q j) (δ R : Q → ℝ≥0)
    (hδ : ∀ q, 0 < δ q) (hwidth : ∀ q j, (δ q : ℝ) ≤ w q (.inl j))
    (hsupport : ∀ q j, |c q j| + w q j ≤ R q)
    (a : P → ℝ) (ha : a ∈ Metric.closedBall 0 1) (b : P → ℝ) (hb : b ∈ Metric.closedBall 0 1) :
    (∫ v, |jointAffineJetDensity s A F e input z rows c w a v -
      jointAffineJetDensity s A F e input z rows c w b v| ∂Measure.pi (fun _ => volume)) ≤
      ((∑ q, affineJetL1Cost P α (J q) (N q) (A q) (degree q) (δ q) (R q) : ℝ≥0) : ℝ) * dist a b := by
  have hp (q) (x : P → ℝ) := affineSelectedJetDensity_probability_data (s q) (A q) (F q)
    (e q) input z (rows q) (c q) (w q) (hw q) (R q) (hsupport q) x
  have he := tensor_density_l1_le_sum (fun q => (volume : Measure (I q → ℝ)))
    (fun q => affineSelectedJetDensity (s q) (A q) (F q) (e q) input z (rows q) (c q) (w q) a)
    (fun q => affineSelectedJetDensity (s q) (A q) (F q) (e q) input z (rows q) (c q) (w q) b)
    (fun q => (hp q a).2.1) (fun q => (hp q b).2.1) (fun q => (hp q a).1) (fun q => (hp q b).1)
    (fun q => (hp q a).2.2) (fun q => (hp q b).2.2)
  apply he.trans
  rw [NNReal.coe_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro q _
  exact affineSelectedJetDensity_l1_regular (s q) (A q) (F q) (e q) input z hz (rows q)
    (hd q) (c q) (w q) (hw q) (hδ q) (hwidth q) (R q) (hsupport q) a ha b hb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WeightedTranslationOrderedBasis
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open Module

variable {σ : Type*} [Fintype σ] (w : σ → ℕ) (d : ℕ)
  (hw : ∀ i, 0 < w i) [Fintype (WeightedBasisIndex w d)]

noncomputable def weightedIndexOrder :
    WeightedBasisIndex w d ≃ Fin (Fintype.card (WeightedBasisIndex w d)) :=
  let ρ := Fintype.equivFin (WeightedBasisIndex w d)
  let u := fun j => weightedBasisGrade w d (ρ.symm j)
  ρ.trans (Tuple.sort u).symm

noncomputable def weightedOrderedBasis :
    Basis (Fin (Fintype.card (WeightedBasisIndex w d))) ℚ (weightedSubalgebra w d) :=
  (weightedBasis w d hw).reindex (weightedIndexOrder w d)

noncomputable def weightedOrderedGrade (j : Fin (Fintype.card (WeightedBasisIndex w d))) : ℕ :=
  weightedBasisGrade w d ((weightedIndexOrder w d).symm j)

omit [Fintype σ] in
theorem weightedOrderedGrade_monotone : Monotone (weightedOrderedGrade w d) :=
  Tuple.monotone_sort (fun j => weightedBasisGrade w d ((Fintype.equivFin (WeightedBasisIndex w d)).symm j))

include hw in
omit [Fintype σ] in
theorem weightedOrderedGrade_pos (j : Fin (Fintype.card (WeightedBasisIndex w d))) :
    0 < weightedOrderedGrade w d j := weightedBasisGrade_pos w d hw _

omit [Fintype σ] in
theorem weightedOrderedGrade_le (hwd : ∀ i, w i ≤ d)
    (j : Fin (Fintype.card (WeightedBasisIndex w d))) : weightedOrderedGrade w d j ≤ d :=
  weightedBasisGrade_le w d hwd _

theorem weightedOrderedBasis_layers (hwd : ∀ i, w i ≤ d) (r : ℕ) :
    (weightedFiltration w d hwd).layer r = Submodule.span ℚ
      (weightedOrderedBasis w d hw '' {j | r ≤ weightedOrderedGrade w d j}) := by
  change (weightedFiltration w d hwd).layer r = Submodule.span ℚ
    (((weightedBasis w d hw).reindex (weightedIndexOrder w d)) ''
      {j | r ≤ weightedBasisGrade w d ((weightedIndexOrder w d).symm j)})
  rw [basis_reindex_span_weights, ← weightedFiltration_layer_eq_span w d hw hwd r]

theorem weightedOrderedBasis_central (hwd : ∀ i, w i ≤ d) :
    IsCentralLieBasis (weightedOrderedBasis w d hw) :=
  centralLieBasis_of_sorted_filtration (weightedFiltration w d hwd)
    (weightedOrderedBasis w d hw) (weightedOrderedGrade w d)
    (weightedOrderedGrade_monotone w d) (weightedOrderedBasis_layers w d hw hwd)

noncomputable def weightedLayerBasis (hwd : ∀ i, w i ≤ d) (r : ℕ) :
    Basis {j : Fin (Fintype.card (WeightedBasisIndex w d)) // r ≤ weightedOrderedGrade w d j}
      ℚ ((weightedFiltration w d hwd).layer r) :=
  supportedSubmoduleBasis (weightedOrderedBasis w d hw) ((weightedFiltration w d hwd).layer r)
    {j | r ≤ weightedOrderedGrade w d j} (weightedOrderedBasis_layers w d hw hwd r)

theorem weightedLayerBasis_height (hwd : ∀ i, w i ≤ d) (r : ℕ)
    (i : {j : Fin (Fintype.card (WeightedBasisIndex w d)) // r ≤ weightedOrderedGrade w d j}) (j) :
    RationalHeightLE ((weightedOrderedBasis w d hw).repr
      (weightedLayerBasis w d hw hwd r i).val j) 1 := by
  rw [weightedLayerBasis, supportedSubmoduleBasis_coe]
  exact basis_repr_height_one (weightedOrderedBasis w d hw) _ _

noncomputable def weightedLayerIndexEquiv (hwd : ∀ i, w i ≤ d) (r : ℕ) :
    {j : Fin (Fintype.card (WeightedBasisIndex w d)) // r ≤ weightedOrderedGrade w d j} ≃
      Fin (finrank ℚ ((weightedFiltration w d hwd).layer r)) := by
  classical
  exact Fintype.equivFinOfCardEq (finrank_eq_card_basis (weightedLayerBasis w d hw hwd r)).symm

noncomputable def weightedLayerFinBasis (hwd : ∀ i, w i ≤ d) (r : ℕ) :
    Basis (Fin (finrank ℚ ((weightedFiltration w d hwd).layer r)))
      ℚ ((weightedFiltration w d hwd).layer r) :=
  (weightedLayerBasis w d hw hwd r).reindex (weightedLayerIndexEquiv w d hw hwd r)

theorem weightedLayerFinBasis_height (hwd : ∀ i, w i ≤ d) (r : ℕ) (i j) :
    RationalHeightLE ((weightedOrderedBasis w d hw).repr
      (weightedLayerFinBasis w d hw hwd r i).val j) 1 := by
  rw [weightedLayerFinBasis, Basis.reindex_apply]
  exact weightedLayerBasis_height w d hw hwd r _ _

include hw in
theorem weightedBasisIndex_card_le :
    Fintype.card (WeightedBasisIndex w d) ≤ Fintype.card σ + (Fintype.card σ + 1)^d := by
  rw [← finrank_eq_card_basis (weightedBasis w d hw)]
  exact weightedSubalgebra_finrank_le w d hw

@[simp] theorem weightedOrderedBasis_repr (x : weightedSubalgebra w d)
    (i : Fin (Fintype.card (WeightedBasisIndex w d))) :
    (weightedOrderedBasis w d hw).repr x i =
      (weightedBasis w d hw).repr x ((weightedIndexOrder w d).symm i) :=
  Basis.repr_reindex_apply _ _ _ _

theorem weightedOrderedBasis_structure_height (a b c) :
    RationalHeightLE (lieStructureConstants (weightedOrderedBasis w d hw) a b c) (2 * d + 1) := by
  rw [weightedOrderedBasis, lieStructureConstants_reindex]
  exact weightedBasis_structure_height w d hw _ _ _

theorem weightedOrderedBasis_structure_height_succ (a b c) :
    RationalHeightLE (lieStructureConstants (weightedOrderedBasis w d hw) a b c) (d + 1) := by
  rw [weightedOrderedBasis, lieStructureConstants_reindex]
  exact weightedBasis_structure_height_succ w d hw _ _ _

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelCoefficientDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def kernelCoefficientDensity {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (C : Matrix I N ℤ) (T : N → ℝ) (c w : J ⊕ N → ℝ) : (I → ℝ) → ℝ :=
  pivotOutputDensity
    (normalizedPivotEquiv (A.submatrix id s) hA (fun i => S (s i)) P (fun i => hS (s i)) hP)
    (splitFreeColumns
      (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) P))
      (matrixSupCLM (normalizedIntegerColumns C T P)))
    (splitFreeProfile
      (selectedCoefficientProfile s (affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j))))
      (affineProductProfile (fun n => c (.inr n)) (fun n => w (.inr n))))

theorem selectedCoefficientDensity_eq_kernel {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (C : Matrix I N ℤ) (T : N → ℝ) (hT : ∀ n, 0 < T n)
    (hfull : ((Matrix.fromCols A C).submatrix id (s.trans Function.Embedding.inl)).det ≠ 0)
    (c w : J ⊕ N → ℝ) {δ : ℝ≥0} (hδ : 0 < δ) (hw : ∀ j, (δ : ℝ) ≤ w j)
    (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R) :
    selectedCoefficientDensity (Matrix.fromCols A C) (s.trans Function.Embedding.inl) hfull
      (Sum.elim S T) P (Sum.rec hS hT) hP (affineProductProfile c w) =
      kernelCoefficientDensity A s hA S P hS hP C T c w :=
  affineCoefficientDensity_split A C s hA hfull S T P hS hT hP c w hδ hw R hsupport

theorem kernelCoefficientDensity_eq_jet {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {H : ℝ} (hH : 0 < H)
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : I → Finset α) (x : X → ℝ) (vertices : Finset α → K → ℤ) (T : K → ℝ)
    (hcoords : ∀ t k, (vertices t k : ℝ)/T k = normalizedCubeTuple input z x t k)
    (c w : J ⊕ N → ℝ) :
    kernelCoefficientDensity A s hA S (fun _ => H) hS (fun _ => hH)
      (integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1) vertices rows)
      (fun n => H/monomialScale T (e n)) c w =
      affineSelectedJetDensity s
        (normalizedPivotEquiv (A.submatrix id s) hA (fun i => S (s i)) (fun _ => H)
          (fun i => hS (s i)) (fun _ => hH))
        (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) (fun _ => H)))
        e input z rows c w x := by
  unfold kernelCoefficientDensity affineSelectedJetDensity normalizedJetDensity
  rw [normalizedIntegerJetColumns_eq e input z rows x vertices T hcoords hH.ne']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueCoefficientFamily
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def coefficientLogAllowance (j d : ℕ) (b : ℝ) : ℝ :=
  2*(j : ℝ)^2 + (2*j+4)*b + (j+2*d)*(b+4) + 4

theorem coefficientMeshConstant_le_exp (j d : ℕ) {R C b : ℝ} (K : ℝ≥0)
    (hb : 0 ≤ b) (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hR : R ≤ Real.exp b) (hC : C ≤ Real.exp b) (hK : (K : ℝ) ≤ Real.exp b) :
    2 * (1 + (2*R+2)^(j+d) * K) * (j.factorial * C^j) ≤
      Real.exp (coefficientLogAllowance j d b) := by
  have hone : 1 ≤ Real.exp b := Real.one_le_exp_iff.mpr hb
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hbox : 2*R+2 ≤ Real.exp (b+4) := by
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left hfour (Real.exp_pos b).le]
  let Q := ((j : ℝ)+d)*(b+4)+b
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hterm : (2*R+2)^(j+d) * K ≤ Real.exp Q := by
    calc
      _ ≤ (Real.exp (b+4))^(j+d) * Real.exp b := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; simp only [Q, Nat.cast_add]
  have hD : (j.factorial : ℝ)*C^j ≤ Real.exp ((j : ℝ)^2+j*b) := by
    calc
      _ ≤ Real.exp ((j : ℝ)^2)*(Real.exp b)^j := by gcongr; exact factorial_le_exp_sq j
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]
  have hfront : 2 * (1 + (2*R+2)^(j+d) * K) ≤ Real.exp (Q+4) := by
    calc
      _ ≤ 4*Real.exp Q := by linarith [Real.one_le_exp_iff.mpr hQ]
      _ ≤ Real.exp Q * Real.exp 4 := by nlinarith [Real.exp_pos Q]
      _ = _ := (Real.exp_add _ _).symm
  calc
    _ ≤ Real.exp (Q+4)*Real.exp ((j : ℝ)^2+j*b) :=
      mul_le_mul hfront hD (by positivity) (Real.exp_pos _).le
    _ = Real.exp (Q+4+((j : ℝ)^2+j*b)) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      dsimp only [Q, coefficientLogAllowance]
      nlinarith [sq_nonneg (j : ℝ),
        mul_nonneg (show (0 : ℝ) ≤ j+3 by positivity) hb,
        mul_nonneg (show (0 : ℝ) ≤ d by positivity) (show 0 ≤ b+4 by positivity)]

theorem enormousCoefficient_tolerance_arithmetic {D H ε : ℝ}
    (hD : 0 ≤ D) (hH : 0 < H) (hε : 0 < ε)
    (hlarge : D * (1 + ε⁻¹) ≤ H) : D ≤ H ∧ D / H ≤ ε := by
  have hmul : 0 ≤ D * ε⁻¹ := by positivity
  constructor
  · nlinarith
  · apply (div_le_iff₀ hH).mpr
    have h := mul_le_mul_of_nonneg_right hlarge hε.le
    have he : D * (1+ε⁻¹) * ε = D*ε+D := by
      field_simp
    rw [he] at h
    nlinarith [mul_nonneg hD hε.le]

theorem affineCoefficientImage_tolerance {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {H L C U G : ℝ} (h : ℕ) (ctrl : CoefficientFiberControl A s S H L h C U G)
    (hL : 0 < L) (hH : 0 < H) (hC0 : 0 ≤ C) (hU0 : 0 ≤ U) (hG0 : 0 ≤ G)
    (c w : J → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w j) {R : ℝ} (hR0 : 0 ≤ R) (hsupport : ∀ j, |c j| + w j ≤ R)
    {b t ε : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hε : 0 < ε)
    (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b) (hC : C ≤ Real.exp b) (hR : R ≤ Real.exp b)
    (hi : (δ : ℝ)⁻¹ ≤ Real.exp t)
    (hlarge : Real.exp (coefficientLogAllowance (Fintype.card I) (Fintype.card (UnselectedColumn s))
        (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card (UnselectedColumn s)) b t)) *
      (1+ε⁻¹) * L^(h*(Fintype.card I+1)) ≤ H) :
    ∃ hZ : 0 < coefficientWeightSum (affineProductProfile c w) S, ∀ v,
      |H ^ Fintype.card I *
        (coefficientImagePMF A (affineProductProfile c w) (affineProductProfile_nonneg c w hw)
          S hS (affineProductProfile_zero_outside c w hw hR0 hsupport) hZ v).toReal -
        coefficientImageMask A (fun _ => H)
          (selectedCoefficientDensity A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH)
            (affineProductProfile c w)) v| ≤ ε := by
  let j := Fintype.card I
  let d := Fintype.card (UnselectedColumn s)
  let B := affineCoefficientCommonBudget (Fintype.card J) d b t
  let E := coefficientLogAllowance j d B
  have hB : 0 ≤ B := affineCoefficientCommonBudget_nonneg _ _ hb ht
  have hbounds := affineCoefficientCommonBudget_bounds (Fintype.card J) d hb ht
  have hbB : Real.exp b ≤ Real.exp B := Real.exp_le_exp.mpr hbounds.1
  have hK : (affineProductProfileLip J δ : ℝ) ≤ Real.exp B :=
    (affineProductProfileLip_le_exp J hi).trans (Real.exp_le_exp.mpr hbounds.2.1)
  have hmesh := coefficientMeshConstant_le_exp j d (affineProductProfileLip J δ)
    hB hR0 hC0 (hR.trans hbB) (hC.trans hbB) hK
  have herror := affineCoefficientConstants_le_exp j d J hδ hb ht hi hG0 hU0 hC0 hR0 hG hU hC hR
  have hscale : (Real.exp E * L^(h*(j+1))) * (1+ε⁻¹) ≤ H := by
    calc
      _ = Real.exp E * (1+ε⁻¹) * L^(h*(j+1)) := by ring
      _ ≤ H := hlarge
  have harith := enormousCoefficient_tolerance_arithmetic (by positivity) hH hε hscale
  have hready : 2 * (1+(2*R+2)^(j+d)*affineProductProfileLip J δ) * (j.factorial*C^j) *
      L^(h*(j+1)) ≤ H :=
    (mul_le_mul_of_nonneg_right hmesh (by positivity)).trans harith.1
  obtain ⟨hZ, herr⟩ := affineCoefficientImage_enormous_error A s S hS h ctrl hL hH hC0 c w hw
    hδ hwidth hR0 hsupport hready
  refine ⟨hZ, fun v => (herr v).trans ?_⟩
  exact (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right herror (by positivity)) hH.le).trans harith.2

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def coefficientReplacementScale {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (b t ε L : ℝ) (h : ℕ) : ℝ :=
  Real.exp (coefficientLogAllowance (Fintype.card I) (Fintype.card (UnselectedColumn s))
    (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card (UnselectedColumn s)) b t)) *
      (1+ε⁻¹) * L^(h*(Fintype.card I+1))

theorem affineCoefficientImage_residue_tolerance {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0) (C : Matrix I N ℤ)
    (S : J → ℝ) (T : N → ℝ) (hS : ∀ j, 0 < S j) (hT : ∀ n, 0 < T n)
    {H L B U G : ℝ} (h : ℕ)
    (ctrl : CoefficientFiberControl (Matrix.fromCols A C) (s.trans Function.Embedding.inl)
      (Sum.elim S T) H L h B U G)
    (hL : 0 < L) (hH : 0 < H) (hB0 : 0 ≤ B) (hU0 : 0 ≤ U) (hG0 : 0 ≤ G)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    {b t ε : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hε : 0 < ε)
    (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b) (hB : B ≤ Real.exp b) (hR : (R : ℝ) ≤ Real.exp b)
    (hi : (δ : ℝ)⁻¹ ≤ Real.exp t)
    (hlarge : coefficientReplacementScale (J := J ⊕ N) (s.trans Function.Embedding.inl) b t ε L h ≤ H)
    (m : ℕ) (r : Matrix I N (ZMod m))
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range) (hr : integerResidueMatrix C m = r) :
    ∃ hZ : 0 < coefficientWeightSum (affineProductProfile c w) (Sum.elim S T), ∀ v,
      |H ^ Fintype.card I *
        (coefficientImagePMF (Matrix.fromCols A C) (affineProductProfile c w)
          (affineProductProfile_nonneg c w hw) (Sum.elim S T) (Sum.rec hS hT)
          (affineProductProfile_zero_outside c w hw R.coe_nonneg hsupport) hZ v).toReal -
        coefficientResidueMultiplier A r v *
          kernelCoefficientDensity A s hA S (fun _ => H) hS (fun _ => hH) C T c w
            (fun i => (v i : ℝ)/H)| ≤ ε := by
  obtain ⟨hZ, herr⟩ := affineCoefficientImage_tolerance (Matrix.fromCols A C)
    (s.trans Function.Embedding.inl) (Sum.elim S T) (Sum.rec hS hT) h ctrl hL hH hB0 hU0 hG0
    c w hw hδ hwidth R.coe_nonneg hsupport hb ht hε hG hU hB hR hi hlarge
  refine ⟨hZ, fun v => ?_⟩
  have he := herr v
  rw [coefficientImageMask_eq_multiplier,
    selectedCoefficientDensity_eq_kernel A s hA S (fun _ => H) hS (fun _ => hH) C T hT
      ctrl.det_ne_zero c w hδ hwidth R hsupport,
    coefficientImageMultiplier_eq_residue A C m r hperiod hr] at he
  exact he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def coefficientGridReplacementScale {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (C R b t ε L : ℝ) (h : ℕ) : ℝ :=
  coefficientReplacementScale s b t
    (ε / coefficientGridBoxFactor (Fintype.card I) (Fintype.card J) C R) L h

theorem coefficientGridReplacementScale_eq {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (C R b t ε L : ℝ) (h : ℕ) :
    coefficientGridReplacementScale s C R b t ε L h =
      Real.exp (coefficientLogAllowance (Fintype.card I) (Fintype.card (UnselectedColumn s))
        (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card (UnselectedColumn s)) b t)) *
        (1 + coefficientGridBoxFactor (Fintype.card I) (Fintype.card J) C R / ε) *
        L ^ (h * (Fintype.card I + 1)) := by
  simp only [coefficientGridReplacementScale, coefficientReplacementScale, inv_div]

theorem affineCoefficientGrid_tolerance {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I J ℤ) (s : I ↪ J) (S : J → ℝ) (hS : ∀ j, 0 < S j)
    {H L C U G : ℝ} (h : ℕ) (ctrl : CoefficientFiberControl A s S H L h C U G)
    (hL : 0 < L) (hH : 0 < H) (hH1 : 1 ≤ H) (hC0 : 0 ≤ C) (hU0 : 0 ≤ U) (hG0 : 0 ≤ G)
    (c w : J → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w j) {R : ℝ} (hR0 : 0 ≤ R)
    (hsupport : ∀ j, |c j| + w j ≤ R)
    {b t ε : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hε : 0 < ε)
    (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b) (hC : C ≤ Real.exp b) (hR : R ≤ Real.exp b)
    (hi : (δ : ℝ)⁻¹ ≤ Real.exp t)
    (hlarge : coefficientGridReplacementScale s C R b t ε L h ≤ H) :
    ∃ hZ : 0 < coefficientWeightSum (affineProductProfile c w) S,
      (∫ v, |(coefficientImagePMF A (affineProductProfile c w) (affineProductProfile_nonneg c w hw)
          S hS (affineProductProfile_zero_outside c w hw hR0 hsupport) hZ v).toReal -
        coefficientGridProxy A s ctrl.det_ne_zero S (fun _ => H) hS (fun _ => hH)
          (affineProductProfile c w) v| ∂Measure.count) ≤ ε := by
  have hbox := coefficientGridBoxFactor_pos (Fintype.card I) (Fintype.card J) hC0 hR0
  obtain ⟨hZ, he⟩ := affineCoefficientImage_tolerance A s S hS h ctrl hL hH hC0 hU0 hG0
    c w hw hδ hwidth hR0 hsupport hb ht (div_pos hε hbox) hG hU hC hR hi hlarge
  refine ⟨hZ, (coefficientImage_l1_of_control A s S hS h ctrl hH hH1 hC0
    (affineProductProfile c w) (affineProductProfile_nonneg c w hw) hR0
    (affineProductProfile_zero_outside c w hw hR0 hsupport) hZ he).trans_eq ?_⟩
  field_simp [hbox.ne']

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem affineCoefficientImage_residue_average {Ω I J N : Type*} [Fintype Ω]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (p : FiniteProbabilityWeights Ω)
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0) (C : Ω → Matrix I N ℤ)
    (S : J → ℝ) (T : N → ℝ) (hS : ∀ j, 0 < S j) (hT : ∀ n, 0 < T n)
    {H L B U G : ℝ} (h : ℕ)
    (ctrl : ∀ ω, p.weight ω ≠ 0 → CoefficientFiberControl (Matrix.fromCols A (C ω))
      (s.trans Function.Embedding.inl) (Sum.elim S T) H L h B U G)
    (hL : 0 < L) (hH : 0 < H) (hB0 : 0 ≤ B) (hU0 : 0 ≤ U) (hG0 : 0 ≤ G)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    {b t ε η : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hε : 0 < ε) (hη : 0 ≤ η)
    (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b) (hB : B ≤ Real.exp b) (hR : (R : ℝ) ≤ Real.exp b)
    (hi : (δ : ℝ)⁻¹ ≤ Real.exp t)
    (hlarge : coefficientReplacementScale (J := J ⊕ N) (s.trans Function.Embedding.inl) b t ε L h ≤ H)
    (m : ℕ) (r : Matrix I N (ZMod m))
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range)
    (hr : ∀ ω, p.weight ω ≠ 0 → integerResidueMatrix (C ω) m = r)
    (target : (I → ℝ) → ℝ)
    (hquad : ∀ v : I → ℤ,
      |p.mean (fun ω => kernelCoefficientDensity A s hA S (fun _ => H) hS (fun _ => hH)
        (C ω) T c w (fun i => (v i : ℝ)/H)) - target (fun i => (v i : ℝ)/H)| ≤ η) :
    ∃ hZ : 0 < coefficientWeightSum (affineProductProfile c w) (Sum.elim S T), ∀ v,
      |p.mean (fun ω => H ^ Fintype.card I *
        (coefficientImagePMF (Matrix.fromCols A (C ω)) (affineProductProfile c w)
          (affineProductProfile_nonneg c w hw) (Sum.elim S T) (Sum.rec hS hT)
          (affineProductProfile_zero_outside c w hw R.coe_nonneg hsupport) hZ v).toReal) -
        coefficientResidueMultiplier A r v * target (fun i => (v i : ℝ)/H)| ≤ ε+G*η := by
  obtain ⟨ω₀, hω₀⟩ := finiteProbability_exists_nonzero_weight p
  obtain ⟨hZ, _⟩ := affineCoefficientImage_residue_tolerance A s hA (C ω₀) S T hS hT h (ctrl ω₀ hω₀)
    hL hH hB0 hU0 hG0 c w hw hδ hwidth R hsupport hb ht hε hG hU hB hR hi hlarge
    m r hperiod (hr ω₀ hω₀)
  refine ⟨hZ, fun v => ?_⟩
  have hmask := coefficientResidueMultiplier_bounds A (C ω₀) m r hperiod (hr ω₀ hω₀)
    (ctrl ω₀ hω₀).index_bound v
  apply finiteMean_masked_comparison_of_support p _ _ hmask.1 hmask.2 hη _ (hquad v)
  intro ω hω
  obtain ⟨_, herr⟩ := affineCoefficientImage_residue_tolerance A s hA (C ω) S T hS hT h (ctrl ω hω)
    hL hH hB0 hU0 hG0 c w hw hδ hwidth R hsupport hb ht hε hG hU hB hR hi hlarge
    m r hperiod (hr ω hω)
  exact herr v

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem affineCoefficientImage_residue_family {Ω I J N : Type*} [Fintype Ω]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (p : FiniteProbabilityWeights Ω)
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0) (C : Ω → Matrix I N ℤ)
    (S : J → ℝ) (T : N → ℝ) (hS : ∀ j, 0 < S j) (hT : ∀ n, 0 < T n)
    {H L B U G : ℝ} (h : ℕ)
    (ctrl : ∀ ω, p.weight ω ≠ 0 → CoefficientFiberControl (Matrix.fromCols A (C ω))
      (s.trans Function.Embedding.inl) (Sum.elim S T) H L h B U G)
    (hL : 0 < L) (hH : 0 < H) (hB0 : 0 ≤ B) (hU0 : 0 ≤ U) (hG0 : 0 ≤ G)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    {b t ε : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hε : 0 < ε)
    (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b) (hB : B ≤ Real.exp b) (hR : (R : ℝ) ≤ Real.exp b)
    (hi : (δ : ℝ)⁻¹ ≤ Real.exp t)
    (hlarge : coefficientReplacementScale (J := J ⊕ N) (s.trans Function.Embedding.inl) b t ε L h ≤ H)
    (m : ℕ) (r : Matrix I N (ZMod m))
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range)
    (hr : ∀ ω, p.weight ω ≠ 0 → integerResidueMatrix (C ω) m = r) :
    ∃ hZ : 0 < coefficientWeightSum (affineProductProfile c w) (Sum.elim S T),
      (∀ v, 0 ≤ coefficientResidueMultiplier A r v ∧ coefficientResidueMultiplier A r v ≤ G) ∧
      ∀ ω, p.weight ω ≠ 0 → ∀ v,
        |H ^ Fintype.card I *
          (coefficientImagePMF (Matrix.fromCols A (C ω)) (affineProductProfile c w)
            (affineProductProfile_nonneg c w hw) (Sum.elim S T) (Sum.rec hS hT)
            (affineProductProfile_zero_outside c w hw R.coe_nonneg hsupport) hZ v).toReal -
          coefficientResidueMultiplier A r v *
            kernelCoefficientDensity A s hA S (fun _ => H) hS (fun _ => hH)
              (C ω) T c w (fun i => (v i : ℝ)/H)| ≤ ε := by
  obtain ⟨ω₀, hω₀⟩ := finiteProbability_exists_nonzero_weight p
  obtain ⟨hZ, _⟩ := affineCoefficientImage_residue_tolerance A s hA (C ω₀) S T hS hT h (ctrl ω₀ hω₀)
    hL hH hB0 hU0 hG0 c w hw hδ hwidth R hsupport hb ht hε hG hU hB hR hi hlarge
    m r hperiod (hr ω₀ hω₀)
  refine ⟨hZ, ?_, ?_⟩
  · exact coefficientResidueMultiplier_bounds A (C ω₀) m r hperiod (hr ω₀ hω₀)
      (ctrl ω₀ hω₀).index_bound
  · intro ω hω v
    obtain ⟨_, herr⟩ := affineCoefficientImage_residue_tolerance A s hA (C ω) S T hS hT h (ctrl ω hω)
      hL hH hB0 hU0 hG0 c w hw hδ hwidth R hsupport hb ht hε hG hU hB hR hi hlarge
      m r hperiod (hr ω hω)
    exact herr v

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FixedObservableCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_coordinateBox_cover {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {s d H : ℕ}
    (D : RationalFilteredNilmanifold L s d)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    (B : ℝ≥0) (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    let n := (boxCoverMeshCount B (bchBoxMetricConstant s d H B) ε + 1) ^ d
    ∃ centers : Fin n → coordinateBox
        (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ) B,
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ)
      ∀ x : coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
          (D.basis.baseChange ℝ) B, ∃ j, dist x (centers j) ≤ ε := by
  classical
  have hcover := exists_coordinateBox_metric_cover
    (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    (fun i j k => (realLieBasis_structure D.basis i j k).symm) hc B hB hε
  change ∃ centers : (Fin d → Fin (boxCoverMeshCount B
      (bchBoxMetricConstant s (Fintype.card (Fin d)) H B) ε + 1)) →
      coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ) B,
      letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
      ∀ x : coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ) B, ∃ j, dist x (centers j) ≤ ε at hcover
  rw [Fintype.card_fin] at hcover
  obtain ⟨c, hc⟩ := hcover
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let N := boxCoverMeshCount B (bchBoxMetricConstant s d H B) ε
  let I := Fin d → Fin (N + 1)
  have hcard : Fintype.card I = (N + 1) ^ d := by simp only [I, Fintype.card_fun, Fintype.card_fin]
  let e : I ≃ Fin ((N + 1) ^ d) := Fintype.equivFinOfCardEq hcard
  refine ⟨fun i => c (e.symm i), ?_⟩
  intro x
  obtain ⟨j, hj⟩ := hc x
  refine ⟨e j, ?_⟩
  simpa only [e.symm_apply_apply] using hj

theorem exists_native_group_parameter_cover (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (B : ℝ≥0) {p ε : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → 1 ≤ B →
      (B : ℝ) ≤ Real.exp ((p + 2) ^ r) → 0 < ε → 1 / ε ≤ Real.exp p →
      let A := coordinateBox (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
        (D.basis.baseChange ℝ) B
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ centers : Fin n → A,
          letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
            (D.basis.baseChange ℝ)
          ∀ x : A, ∃ j, dist x (centers j) ≤ ε := by
  obtain ⟨C₀, _, hsize⟩ := exists_bchBoxCover_count_budget s r
  refine ⟨1 + C₀ + 2, by omega, ?_⟩
  intro L _ _ _ _ _ _ d D B p ε hp hD hB hBp hε hεinv
  let H := ⌈Real.exp p⌉₊
  have hh : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  obtain ⟨c, hc⟩ := D.exists_native_coordinateBox_cover hh B hB hε
  have hcount := hsize d H B (p := p + 1) (by linarith) (by linarith [hD.1])
    (ceil_exp_le_exp_add_one hp)
    (hBp.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) r))) hε
    (hεinv.trans (Real.exp_le_exp.mpr (by linarith)))
  have hshift : ((p + 1) + C₀) ^ C₀ ≤ (p + (1 + C₀ + 2 : ℕ)) ^ (1 + C₀ + 2) := by
    simpa only [Nat.cast_one] using shifted_center_power_bound 1 C₀ hp
  exact ⟨_, by positivity, hcount.trans (Real.exp_le_exp.mpr hshift), c, hc⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_frozen_parameter_fiber (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p ε : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → 0 < ε → 1 / ε ≤ Real.exp p →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∀ (H : Finset G) (a u : G → D.RealGroup), H.Nonempty →
      (∀ h ∈ H, ∀ i, |(D.basis.baseChange ℝ).repr (a h).coord i| ≤ Real.exp ((p + 2) ^ k)) →
      (∀ h ∈ H, ∀ i, |(D.basis.baseChange ℝ).repr (u h).coord i| ≤ Real.exp ((p + 2) ^ k)) →
      (∀ h ∈ H, (D.basis.baseChange ℝ).equivFun (u h).coord ∈ realDenominatorGrid q) →
      ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        ∃ a₀ u₀ : D.RealGroup,
          (∀ i, |(D.basis.baseChange ℝ).repr a₀.coord i| ≤ Real.exp ((p + 2) ^ k)) ∧
          (∀ i, |(D.basis.baseChange ℝ).repr u₀.coord i| ≤ Real.exp ((p + 2) ^ k)) ∧
          (D.basis.baseChange ℝ).equivFun u₀.coord ∈ realDenominatorGrid q ∧
          letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
            (D.basis.baseChange ℝ)
          ∀ h ∈ H', dist (a h) a₀ ≤ ε ∧ u h = u₀ := by
  obtain ⟨b, _, hcover⟩ := exists_native_group_parameter_cover s k
  let A := k + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.X + Polynomial.C b) ^ b +
      (Polynomial.X + Polynomial.C (A + 5)) ^ (A + 5))
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ d D p ε hp hD hε hεp q hq hqp H a u hH ha hu hugrid
  classical
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let B : ℝ≥0 := ⟨Real.exp ((p + 2) ^ k), (Real.exp_pos _).le⟩
  have hB : 1 ≤ B := by
    change (1 : ℝ) ≤ Real.exp ((p + 2) ^ k)
    exact Real.one_le_exp (pow_nonneg (by linarith) _)
  obtain ⟨n, hn, hnp, centers, hnet⟩ := hcover D B hp hD hB le_rfl hε hεp
  have hac (h : {h // h ∈ H}) : a h ∈ coordinateBox
      (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ) B :=
    ha h h.property
  choose index hindex using fun h : {h // h ∈ H} => hnet ⟨a h, hac h⟩
  let label (h : G) : Fin n := if hh : h ∈ H then index ⟨h, hh⟩ else ⟨0, hn⟩
  have hlabel (h : G) (hh : h ∈ H) : dist (a h) (centers (label h)).val ≤ ε := by
    simpa only [label, dite_eq_left hh, Subtype.dist_eq] using hindex ⟨h, hh⟩
  let S : Set (Fin d → ℝ) := {v | (∀ i, |v i| ≤ B) ∧ v ∈ realDenominatorGrid q}
  have hA : 2 ≤ A := by dsimp [A]; omega
  have hpow : (p + 2) ^ k ≤ (p + A) ^ A := by
    have hAr : (2 : ℝ) ≤ A := by exact_mod_cast hA
    exact (pow_le_pow_left₀ (by linarith) (by linarith) k).trans
      (pow_le_pow_right₀ (by linarith) (by dsimp [A]; omega))
  obtain ⟨hS, hScard⟩ := finite_card_real_grid_box S q
    ⌈(q : ℝ) * Real.exp ((p + A) ^ A)⌉₊ hq (fun _ hv => hv.2)
    (fun v hv i => (hv.1 i).trans (Real.exp_le_exp.mpr hpow)) (Nat.le_ceil _)
  have hScount : (S.ncard : ℝ) ≤ Real.exp ((p + (A + 5 : ℕ)) ^ (A + 5)) := by
    apply (Nat.cast_le.mpr (by simpa only [Fintype.card_fin] using hScard)).trans
    simpa only [Nat.cast_add, Nat.cast_ofNat] using grid_box_count_le_exp A d q hA hp hD.1 hqp
  let colors : Set (Fin n × (Fin d → ℝ)) := Set.univ ×ˢ S
  have hcolors : colors.Finite := (Set.toFinite (Set.univ : Set (Fin n))).prod hS
  let code (h : G) : Fin n × (Fin d → ℝ) :=
    (label h, (D.basis.baseChange ℝ).equivFun (u h).coord)
  have hcode (h : G) (hh : h ∈ H) : code h ∈ colors :=
    ⟨Set.mem_univ _, hu h hh, hugrid h hh⟩
  have hcost : (p + b) ^ b + (p + (A + 5 : ℕ)) ^ (A + 5) ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have hcount : (colors.ncard : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [colors, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul hnp hScount (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
      (by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hcost)
  obtain ⟨⟨j, z⟩, _, H', hsub, hnonempty, hconstant, hdense⟩ :=
    exists_exponential_constant_fiber H hH code colors hcolors hcode hcount
  obtain ⟨h₀, hh₀⟩ := hnonempty
  refine ⟨H', hsub, ⟨h₀, hh₀⟩, hdense, (centers j).val, u h₀,
    (centers j).property, hu h₀ (hsub hh₀), hugrid h₀ (hsub hh₀), ?_⟩
  intro h hh
  have hi : label h = j := congrArg Prod.fst (hconstant h hh)
  refine ⟨by simpa only [hi] using hlabel h (hsub hh), ?_⟩
  apply NilpotentLieBCHGroup.ext
  apply (D.basis.baseChange ℝ).equivFun.injective
  exact (congrArg Prod.snd (hconstant h hh)).trans (congrArg Prod.snd (hconstant h₀ hh₀)).symm

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_quotient_parameter_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p ε : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → 0 < ε → 1 / ε ≤ Real.exp p →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ ∃ centers : Fin n → D.Space,
        letI := D.metricSpace
        ∀ x : D.Space, ∃ j, dist x (centers j) ≤ ε := by
  obtain ⟨A, hA, hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C₀, _, hsize⟩ := exists_bchBoxCover_count_budget s A
  refine ⟨(A + 1) + C₀ + 2, by omega, ?_⟩
  intro L _ _ _ _ _ _ d D p ε hp hD hε hεinv
  let H := ⌈Real.exp p⌉₊
  let B : ℝ≥0 := ⟨Real.exp (((p + 1) + A) ^ A), (Real.exp_pos _).le⟩
  have hB : 1 ≤ B := Real.one_le_exp (pow_nonneg (by positivity) _)
  have hh : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H :=
    fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hr := hrep D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice D.grid H (p + 1)
    D.grid_pos D.inner_grid hh (by linarith)
    (by simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith))
    (ceil_exp_le_exp_add_one hp) (hD.2.1.trans (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨c, hc⟩ := D.exists_native_coordinateBox_cover hh B hB hε
  let t := p + (A + 1 : ℕ)
  have hpt : p ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hp1t : p + 1 ≤ t := by dsimp [t]; push_cast; linarith
  have hBt : (B : ℝ) ≤ Real.exp ((t + 2) ^ A) := by
    apply Real.exp_le_exp.mpr
    apply pow_le_pow_left₀ (by positivity)
    dsimp [t]
    push_cast
    linarith
  have hcount := hsize d H B (p := t) (hp.trans hpt) (hD.1.trans hpt)
    ((ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr hp1t)) hBt hε
    (hεinv.trans (Real.exp_le_exp.mpr hpt))
  have hshift : (t + C₀) ^ C₀ ≤ (p + ((A + 1) + C₀ + 2 : ℕ)) ^ ((A + 1) + C₀ + 2) :=
    shifted_center_power_bound (A + 1) C₀ hp
  refine ⟨_, by positivity, hcount.trans (Real.exp_le_exp.mpr hshift),
    fun j => QuotientGroup.mk (c j).val, ?_⟩
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let := D.metricSpace
  have hproj : LipschitzWith 1 (QuotientGroup.mk : D.RealGroup → D.Space) :=
    quotientMetricSpace_lipschitz_mk (D.basis.baseChange ℝ) D.realLattice D.realLattice_closed_discrete.1
  intro x
  induction x using Quotient.inductionOn with
  | h g =>
    obtain ⟨r, hr, γ, hγ, hg⟩ := hr g
    obtain ⟨j, hj⟩ := hc ⟨r, hr⟩
    refine ⟨j, ?_⟩
    change dist (QuotientGroup.mk g : D.Space) (QuotientGroup.mk (c j).val) ≤ ε
    have heq : (QuotientGroup.mk g : D.Space) = QuotientGroup.mk r := by
      rw [hg]
      exact QuotientGroup.mk_mul_of_mem r (show γ ∈ D.realLattice from hγ)
    rw [heq]
    have hdist : dist (QuotientGroup.mk r : D.Space) (QuotientGroup.mk (c j).val) ≤ dist r (c j).val := by
      simpa only [NNReal.coe_one, one_mul] using hproj.dist_le_mul r (c j).val
    exact hdist.trans hj

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_native_positive_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p ρ : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → 0 < ρ →
      1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      letI := D.metricSpace
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ K : ℝ≥0, (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ ψ : Fin n → D.Space → ℝ,
          (∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1) ∧
          (∀ x, ∑ i, ψ i x = 1) ∧
          (∀ i, LipschitzWith K (ψ i)) ∧
          ∀ i x y, 0 < ψ i x → 0 < ψ i y → dist x y ≤ ρ := by
  obtain ⟨A, _, hcover⟩ := exists_native_quotient_parameter_cover s
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + 2) ^ a + 4
  let B := T + (T + Polynomial.C A) ^ A
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * B + 2)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p ρ hp hD hρ hρinv
  let t := p + (p + 2) ^ a + 4
  have hpt : p ≤ t := by dsimp [t]; linarith [pow_nonneg (show 0 ≤ p + 2 by linarith) a]
  have ht : 0 ≤ t := hp.trans hpt
  let r : ℝ≥0 := ⟨ρ / 4, (div_pos hρ (by norm_num)).le⟩
  have hr : 0 < r := div_pos hρ (show (0 : ℝ) < 4 by norm_num)
  have hrinv : 1 / (r : ℝ) ≤ Real.exp t := by
    calc
      _ = 4 * (1 / ρ) := by change 1 / (ρ / 4) = 4 * (1 / ρ); ring
      _ ≤ Real.exp 4 * Real.exp ((p + 2) ^ a) :=
        mul_le_mul (by linarith [Real.add_one_le_exp (4 : ℝ)]) hρinv
          (by positivity) (Real.exp_pos _).le
      _ = Real.exp (4 + (p + 2) ^ a) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [t]; linarith)
  obtain ⟨n, hn, hnb, c, hc⟩ := hcover D ht (hD.mono D hpt) (show 0 < (r : ℝ) from hr) hrinv
  let b := t + (t + A) ^ A
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have htb : t ≤ b := le_add_of_nonneg_right (pow_nonneg (by positivity) _)
  have hAb : (t + A) ^ A ≤ b := le_add_of_nonneg_left ht
  have hcost : 2 * b + 2 ≤ (p + C) ^ C := by
    simpa [B, T, X, b, t, Polynomial.eval₂_pow] using hbudget p hp
  have hbC : b ≤ (p + C) ^ C := by linarith
  let K : ℝ≥0 := (2 * n + 1) / r
  have hK : (K : ℝ) ≤ Real.exp ((p + C) ^ C) :=
    (metricPartition_constant_le_exp n r hb
      (hnb.trans (Real.exp_le_exp.mpr hAb))
      (hrinv.trans (Real.exp_le_exp.mpr htb))).trans (Real.exp_le_exp.mpr hcost)
  let := D.metricSpace
  let ψ := metricTentPartition c r
  refine ⟨n, hn, hnb.trans (Real.exp_le_exp.mpr (hAb.trans hbC)), K, hK, ψ,
    fun i x => ⟨metricTentPartition_nonneg c r i x, metricTentPartition_le_one c hr hc i x⟩,
    sum_metricTentPartition c hr hc, fun i => ?_, ?_⟩
  · simpa only [Fintype.card_fin] using lipschitz_metricTentPartition c hr hc i
  · intro i x y hx hy
    have hxc : dist x (c i) < 2 * (r : ℝ) := by
      by_contra h
      have hz := metricTentPartition_zero_of_far c r i x (le_of_not_gt h)
      change 0 < metricTentPartition c r i x at hx
      linarith
    have hyc : dist y (c i) < 2 * (r : ℝ) := by
      by_contra h
      have hz := metricTentPartition_zero_of_far c r i y (le_of_not_gt h)
      change 0 < metricTentPartition c r i y at hy
      linarith
    have htri := dist_triangle x (c i) y
    rw [dist_comm (c i) y] at htri
    change dist x (c i) < 2 * (ρ / 4) at hxc
    change dist y (c i) < 2 * (ρ / 4) at hyc
    linarith

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem norm_sub_positive_sum_le {I : Type*} [Fintype I]
    (w : I → ℝ) (c : I → ℂ) (t : ℂ) (error : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1)
    (herr : ∀ i, 0 < w i → ‖t - c i‖ ≤ error) :
    ‖t - ∑ i, (w i : ℂ) * c i‖ ≤ error := by
  have hsumC : (∑ i, (w i : ℂ)) = 1 := by exact_mod_cast hsum
  have hid : t - ∑ i, (w i : ℂ) * c i = ∑ i, (w i : ℂ) * (t - c i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumC, one_mul]
  rw [hid]
  calc
    _ ≤ ∑ i, ‖(w i : ℂ) * (t - c i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * error := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      rcases (hw i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (herr i hi) (hw i)
    _ = error := by rw [← Finset.sum_mul, hsum, one_mul]

theorem exists_complex_partition_approximation {I X : Type*} [Fintype I]
    [PseudoMetricSpace X] (w : I → X → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ x, ∑ i, w i x = 1)
    {rho : ℝ} (hdiam : ∀ i x y, 0 < w i x → 0 < w i y → dist x y ≤ rho)
    (F : X → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) {K : ℝ≥0} (hLip : LipschitzWith K F) :
    ∃ c : I → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ∀ x, ‖F x - ∑ i, (w i x : ℂ) * c i‖ ≤ (K : ℝ) * rho := by
  classical
  have hchoose (i : I) : ∃ c : ℂ, ‖c‖ ≤ 1 ∧
      ∀ x, 0 < w i x → ‖F x - c‖ ≤ (K : ℝ) * rho := by
    by_cases hi : ∃ y, 0 < w i y
    · obtain ⟨y, hy⟩ := hi
      refine ⟨F y, hF y, fun x hx => ?_⟩
      have h := hLip.dist_le_mul x y
      rw [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hdiam i x y hx hy) K.coe_nonneg)
    · refine ⟨0, by norm_num, fun x hx => False.elim (hi ⟨x, hx⟩)⟩
  choose c hc herr using hchoose
  exact ⟨c, hc, fun x => norm_sub_positive_sum_le (fun i => w i x) c (F x) _
    (fun i => hw i x) (hsum x) (fun i => herr i x)⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem pi_fin_card_le_exp {α : Type*} [Fintype α] [DecidableEq α]
    (n : α → ℕ) {p q : ℝ} (hq : 0 ≤ q) (hα : (Fintype.card α : ℝ) ≤ p)
    (hn : ∀ a, (n a : ℝ) ≤ Real.exp q) :
    (Fintype.card (∀ a, Fin (n a)) : ℝ) ≤ Real.exp (p * q) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  calc
    (∏ a, (n a : ℝ)) ≤ ∏ _a : α, Real.exp q :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ => hn a)
    _ = Real.exp ((Fintype.card α : ℝ) * q) := by
      rw [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hα hq)

namespace RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_native_factor_partitions (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {α : Type*} [Fintype α] [DecidableEq α]
      {L : α → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {d : α → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {p rho : ℝ},
      0 ≤ p → (Fintype.card α : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      0 < rho → 1 / rho ≤ Real.exp ((p + 2) ^ a) →
      letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
      ∃ n : α → ℕ, (∀ i, 0 < n i) ∧ (∀ i, (n i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        (Fintype.card (∀ i, Fin (n i)) : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ K : α → ℝ≥0, (∀ i, (K i : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
          ∃ ψ : ∀ i, Fin (n i) → (D i).Space → ℝ,
            (∀ i j x, 0 ≤ ψ i j x ∧ ψ i j x ≤ 1) ∧
            (∀ i x, ∑ j, ψ i j x = 1) ∧
            (∀ i j, LipschitzWith (K i) (ψ i j)) ∧
            ∀ i j x y, 0 < ψ i j x → 0 < ψ i j y → dist x y ≤ rho := by
  obtain ⟨c, _, hpart⟩ := exists_native_positive_partition s a
  let R : Polynomial ℕ := (Polynomial.X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (Polynomial.X * R + R)
  refine ⟨C, hC, ?_⟩
  intro α _ _ L _ _ _ _ _ _ d D p rho hp hα hD hrho hscale
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  choose n hn hnb K hKb ψ hunit hsum hLip hdiam using
    (fun i => hpart (D i) hp (hD i) hrho hscale)
  have hR : 0 ≤ (p + c) ^ c := pow_nonneg (add_nonneg hp (Nat.cast_nonneg c)) _
  have hbudget' : p * (p + c) ^ c + (p + c) ^ c ≤ (p + C) ^ C := by
    simpa [R, Polynomial.eval₂_pow] using hbudget p hp
  have hsmall : (p + c) ^ c ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (mul_nonneg hp hR)).trans hbudget'
  have hlarge : p * (p + c) ^ c ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right hR).trans hbudget'
  refine ⟨n, hn, fun i => (hnb i).trans (Real.exp_le_exp.mpr hsmall),
    (pi_fin_card_le_exp n hR hα hnb).trans (Real.exp_le_exp.mpr hlarge),
    K, fun i => (hKb i).trans (Real.exp_le_exp.mpr hsmall), ψ, hunit, hsum, hLip, hdiam⟩

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_bounded_complex_partition_approximation {I X : Type*} [Fintype I]
    [PseudoMetricSpace X] (w : I → X → ℝ)
    (hw : ∀ i x, 0 ≤ w i x) (hsum : ∀ x, ∑ i, w i x = 1)
    {rho : ℝ} (hdiam : ∀ i x y, 0 < w i x → 0 < w i y → dist x y ≤ rho)
    (F : X → ℂ) (B : ℝ≥0) (hF : ∀ x, ‖F x‖ ≤ B) {K : ℝ≥0} (hLip : LipschitzWith K F) :
    ∃ c : I → ℂ, (∀ i, ‖c i‖ ≤ B) ∧
      ∀ x, ‖F x - ∑ i, (w i x : ℂ) * c i‖ ≤ (K : ℝ) * rho := by
  classical
  have hchoose (i : I) : ∃ c : ℂ, ‖c‖ ≤ B ∧
      ∀ x, 0 < w i x → ‖F x - c‖ ≤ (K : ℝ) * rho := by
    by_cases hi : ∃ y, 0 < w i y
    · obtain ⟨y, hy⟩ := hi
      refine ⟨F y, hF y, fun x hx => ?_⟩
      have h := hLip.dist_le_mul x y
      rw [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hdiam i x y hx hy) K.coe_nonneg)
    · exact ⟨0, by simpa only [norm_zero] using B.coe_nonneg,
        fun x hx => False.elim (hi ⟨x, hx⟩)⟩
  choose c hc herr using hchoose
  exact ⟨c, hc, fun x => norm_sub_positive_sum_le (fun i => w i x) c (F x) _
    (fun i => hw i x) (hsum x) (fun i => herr i x)⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_positive_partition_sum_le_one {I : Type*} [Fintype I]
    (w : I → ℝ) (c : I → ℂ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ‖∑ i, (w i : ℂ) * c i‖ ≤ 1 := by
  calc
    _ ≤ ∑ i, ‖(w i : ℂ) * c i‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      exact mul_le_of_le_one_right (hw i) (hc i)
    _ = 1 := hsum

theorem complex_partition_approximation_mean_error {I X : Type*}
    [Fintype I] [Fintype X] [Nonempty X]
    (E : Finset X) (w : I → X → ℝ) (c : I → X → ℂ) (T : X → ℂ)
    {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ i x, 0 ≤ w i x)
    (hsum : ∀ x, ∑ i, w i x = 1) (hc : ∀ i x, ‖c i x‖ ≤ 1)
    (hT : ∀ x, ‖T x‖ ≤ 1)
    (hgood : ∀ i x, x ∉ E → 0 < w i x → ‖T x - c i x‖ ≤ ε) :
    (𝔼 x, ‖T x - ∑ i, (w i x : ℂ) * c i x‖) ≤
      ε + 2 * (E.card : ℝ) / Fintype.card X := by
  have hcap (x : X) : ‖T x - ∑ i, (w i x : ℂ) * c i x‖ ≤ 2 := by
    have hb := norm_positive_partition_sum_le_one (fun i => w i x) (fun i => c i x)
      (fun i => hw i x) (hsum x) (fun i => hc i x)
    exact (norm_sub_le _ _).trans (by linarith [hT x])
  have h := expect_abs_le_of_exceptional_set E
    (fun x => ‖T x - ∑ i, (w i x : ℂ) * c i x‖) hε
    (fun x => by simpa only [abs_of_nonneg (norm_nonneg _)] using hcap x)
    (fun x hx => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact norm_sub_positive_sum_le (fun i => w i x) (fun i => c i x) (T x) ε
        (fun i => hw i x) (hsum x) (fun i => hgood i x hx))
  simpa only [abs_of_nonneg (norm_nonneg _)] using h

theorem norm_correlation_sub_le_mean {X : Type*} [Fintype X]
    (f u v : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(𝔼 x, f x * star (u x)) - (𝔼 x, f x * star (v x))‖ ≤
      𝔼 x, ‖u x - v x‖ := by
  rw [← Finset.expect_sub_distrib]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le_expect
  intro x _
  rw [← mul_sub, ← star_sub, norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (hf x)

theorem exists_correlating_summand_of_mean {X I : Type*} [Fintype X] [Fintype I]
    (f u : X → ℂ) (v : I → X → ℂ) {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 < M) (hcard : (Fintype.card I : ℝ) ≤ M)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (herr : (𝔼 x, ‖u x - ∑ i, v i x‖) ≤ ρ / 2)
    (hcorr : ρ ≤ ‖𝔼 x, f x * star (u x)‖) :
    ∃ i, ρ / (2 * M) ≤ ‖𝔼 x, f x * star (v i x)‖ := by
  have he := (norm_correlation_sub_le_mean f u (fun x => ∑ i, v i x) hf).trans herr
  have hsum : ρ / 2 ≤ ‖∑ i, 𝔼 x, f x * star (v i x)‖ := by
    have ht := norm_le_norm_add_norm_sub
      (𝔼 x, f x * star (∑ i, v i x)) (𝔼 x, f x * star (u x))
    have hm : (𝔼 x, f x * star (∑ i, v i x)) = ∑ i, 𝔼 x, f x * star (v i x) := by
      simp only [star_sum, Finset.mul_sum, Finset.expect_sum_comm]
    rw [norm_sub_rev] at ht
    rw [hm] at he ht
    linarith
  obtain ⟨i, hi⟩ := exists_large_weighted_term (fun _ : I => (1 : ℂ))
    (fun i => 𝔼 x, f x * star (v i x)) (by linarith : 0 < ρ / 2) hM
    (by simpa only [norm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hcard)
    (by simpa only [one_mul] using hsum)
  exact ⟨i, by simpa only [div_div] using hi⟩

theorem mean_error_mul_bounded {X : Type*} [Fintype X]
    (u v b : X → ℂ) {B ε : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x, ‖b x‖ ≤ B) (he : (𝔼 x, ‖u x - v x‖) ≤ ε) :
    (𝔼 x, ‖u x * b x - v x * b x‖) ≤ B * ε := by
  calc
    _ ≤ 𝔼 x, B * ‖u x - v x‖ := by
      apply Finset.expect_le_expect
      intro x _
      rw [← sub_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
    _ = B * (𝔼 x, ‖u x - v x‖) := (Finset.mul_expect _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left he hB

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct BigOperators NNReal

theorem exists_fixed_observable_correlators (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {G L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d)
      (T : G → D.Niltest (fun _ : Unit => 1)) (H : Finset G), H.Nonempty →
      ∀ {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      (∀ h ∈ H, (T h).ComplexityLE p) → (∀ h ∈ H, (T h).normBound ≤ 1) →
      ∀ {N : ℕ} [NeZero N] (weight : G → ZMod N → ℂ),
      (∀ h ∈ H, ∀ x, ‖weight h x‖ ≤ 1) →
      (∀ h ∈ H, Real.exp (-p) ≤
        ‖𝔼 x, weight h x * star ((T h).evalCyclic N (fun _ => x))‖) →
      ∃ (H' : Finset G) (S : G → D.Niltest (fun _ : Unit => 1)),
        H' ⊆ H ∧ H'.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (H'.card : ℝ) ∧
        (∀ h, (S h).orbit = (T h).orbit ∧ (S h).normBound ≤ 1 ∧
          (S h).UnitIntervalValued ∧ (S h).ComplexityLE ((p + C) ^ C)) ∧
        (∀ h k, (S h).observable = (S k).observable) ∧
        ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
          ‖𝔼 x, weight h x * star ((S h).evalCyclic N (fun _ => x))‖ := by
  classical
  obtain ⟨A, _, hpartition⟩ := exists_native_positive_partition s 2
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C A) ^ A + 2)
  refine ⟨C, hC, ?_⟩
  intro G L _ _ _ _ _ _ d D T H hH p hp hD hT hcap N _ weight hweight hcorr
  let q := (p + A) ^ A
  have hq : 0 ≤ q := pow_nonneg (by positivity) _
  have hcost : p + q + 2 ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hqC : q ≤ (p + C) ^ C := by linarith
  let rho := Real.exp (-(2 * p + 1))
  have hrho : 0 < rho := Real.exp_pos _
  have hrhoinv : 1 / rho ≤ Real.exp ((p + 2) ^ 2) := by
    calc
      _ = Real.exp (2 * p + 1) := by simp only [rho, one_div, ← Real.exp_neg, neg_neg]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  let := D.metricSpace
  obtain ⟨n, hn, hnq, K, hK, ψ, hψ, hsum, hLip, hdiam⟩ :=
    hpartition D hp hD hrho hrhoinv
  let U (h : G) (i : Fin n) : D.Niltest (fun _ : Unit => 1) :=
    D.sectionNiltest (T h).orbit (fun z (_ : Unit) => ψ i z)
      (fun z _ => hψ i z) K (fun _ => hLip i) (some ())
  have hlog : Real.log (3 + (K : ℝ)) ≤ (p + C) ^ C := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have h1 : 1 ≤ Real.exp q := Real.one_le_exp hq
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ Real.exp (q + 2) := by
        rw [Real.exp_add]
        nlinarith [mul_le_mul_of_nonneg_left h4 (Real.exp_nonneg q)]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hU (h : G) (i : Fin n) : (U h i).orbit = (T h).orbit ∧ (U h i).normBound ≤ 1 ∧
      (U h i).UnitIntervalValued ∧ (U h i).ComplexityLE ((p + C) ^ C) := by
    refine ⟨rfl, le_rfl, ?_, ?_⟩
    · exact D.sectionNiltest_unit_interval _ _ _ _ _ _
    · exact D.sectionNiltest_complexityLE _ _ _ _ _ _ (hD.mono D hpC) hlog
  have hchoose (h : {h // h ∈ H}) : ∃ i : Fin n,
      Real.exp (-p) / (2 * Real.exp q) ≤
        ‖𝔼 x, weight h.val x * star ((U h.val i).evalCyclic N (fun _ => x))‖ := by
    obtain ⟨c, hc, happ⟩ := exists_complex_partition_approximation ψ
      (fun i z => (hψ i z).1) hsum hdiam (T h.val).observable
      (fun z => ((T h.val).norm_le z).trans (hcap h.val h.property)) (T h.val).lipschitz
    have hprecision : ((T h.val).lipBound : ℝ) * rho ≤ Real.exp (-p) / 2 := by
      have hbudgetT := Niltest.observable_budget (hT h.val h.property)
      have hlip : ((T h.val).lipBound : ℝ) ≤ Real.exp p := by
        have hnorm := (T h.val).normBound.coe_nonneg
        linarith
      calc
        _ ≤ Real.exp p * rho := mul_le_mul_of_nonneg_right hlip hrho.le
        _ = Real.exp (-p - 1) := by
          dsimp [rho]
          rw [← Real.exp_add]
          congr 1
          ring
        _ ≤ _ := exp_sub_one_le_half_exp _
    obtain ⟨i, hi⟩ := exists_correlating_summand Finset.univ_nonempty (weight h.val)
      (fun x => (T h.val).evalCyclic N (fun _ => x))
      (fun i x => (U h.val i).evalCyclic N (fun _ => x) * c i)
      (Real.exp_pos (-p)) (Real.exp_pos q) (by simpa only [Fintype.card_fin] using hnq)
      (fun x _ => hweight h.val h.property x)
      (fun x _ => by
        rw [norm_sub_rev]
        exact (happ (D.cyclicOrbitPoint (T h.val).orbit N (fun _ => x))).trans hprecision)
      (hcorr h.val h.property)
    refine ⟨i, hi.trans ?_⟩
    have heq : finiteCorrelation Finset.univ (weight h.val)
        (fun x => (U h.val i).evalCyclic N (fun _ => x) * c i) =
        star (c i) * finiteCorrelation Finset.univ (weight h.val)
          (fun x => (U h.val i).evalCyclic N (fun _ => x)) := by
      simp only [finiteCorrelation, Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      simp only [star_mul]
      ring
    rw [heq, norm_mul, norm_star]
    exact (mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)).trans_eq (one_mul _)
  choose choice hchoice using hchoose
  let code : G → Fin n := fun h => if hh : h ∈ H then choice ⟨h, hh⟩ else ⟨0, hn⟩
  obtain ⟨i, _, H', hsub, hnonempty, hconstant, hdense⟩ :=
    exists_exponential_constant_fiber H hH code Set.univ (Set.toFinite _)
      (fun _ _ => Set.mem_univ _) (by simpa only [Set.ncard_univ, Nat.card_eq_fintype_card,
        Fintype.card_fin] using hnq)
  refine ⟨H', fun h => U h i, hsub, hnonempty, ?_, fun h => hU h i, fun _ _ => rfl, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    have hcode : choice ⟨h, hsub hh⟩ = i := by
      simpa only [code, dite_eq_left (hsub hh)] using hconstant h hh
    have hc := hchoice ⟨h, hsub hh⟩
    rw [hcode] at hc
    apply le_trans _ hc
    calc
      _ ≤ Real.exp (-(p + q) - 1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-(p + q)) / 2 := exp_sub_one_le_half_exp _
      _ = Real.exp (-p) / (2 * Real.exp q) := by
        rw [show -(p + q) = -p - q by ring, Real.exp_sub]
        ring

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CellwiseNiltestDiscretization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators TensorProduct NNReal

theorem exists_cellwise_niltest_discretization
    {I J Ξ : Type*} [Fintype I] [Fintype J] [PseudoMetricSpace Ξ]
    (N : ℕ) [NeZero N] {K : ZMod N → Type*}
    [∀ h, LieRing (K h)] [∀ h, LieAlgebra ℚ (K h)] {s : ℕ} {d : ZMod N → ℕ}
    [∀ h, TopologicalSpace (ℝ ⊗[ℚ] K h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] K h)]
    [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] K h)] [∀ h, T2Space (ℝ ⊗[ℚ] K h)]
    (D : ∀ h, RationalFilteredNilmanifold (K h) s (d h))
    (g : ∀ h, (D h).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (F : I → ∀ h, (D h).Space → Ξ → ℝ)
    (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ) (E : ZMod N → Set (ZMod N))
    (xi : ZMod N → ZMod N → Ξ) (T : ZMod N → ZMod N → ℝ)
    {L M : ℝ≥0} {rho delta p : ℝ}
    (hA : ∀ i n, 0 ≤ A i n) (hB : ∀ j n, 0 ≤ B j n)
    (hAsum : ∀ n, ∑ i, A i n = 1) (hBsum : ∀ n, ∑ j, B j n = 1)
    (hF : ∀ i h z a, 0 ≤ F i h z a ∧ F i h z a ≤ 1)
    (hFirstLip : ∀ i h, let := (D h).metricSpace; ∀ a, LipschitzWith M (fun z => F i h z a))
    (hSecondLip : ∀ i h z, LipschitzWith L (F i h z))
    (hGeometry : ∀ h, (D h).GeometryComplexityLE p)
    (hBudget : Real.log (3 + (M : ℝ)) ≤ p)
    (hT : ∀ i h n, n ∉ E h → 0 < A i n →
      |T h n - F i h ((D h).cyclicOrbitPoint (g h) N (fun _ : Unit => n)) (xi h n)| ≤ delta)
    (hdiam : ∀ i j h n n', n ∉ E h → n' ∉ E h →
      0 < A i n * B j (n + h) → 0 < A i n' * B j (n' + h) →
      dist (xi h n) (xi h n') ≤ rho) :
    ∃ U : I → J → (h : ZMod N) → (D h).Niltest (fun _ : Unit => 1),
      (∀ i j h, (U i j h).UnitIntervalValued) ∧
      (∀ i j h, (U i j h).ComplexityLE p) ∧
      (∀ i j h, (¬∃ n, n ∉ E h ∧ 0 < A i n * B j (n + h)) →
        ∀ x, (U i j h).eval x = 0) ∧
      ∀ h n, n ∉ E h →
        |T h n - ∑ i, ∑ j, A i n * B j (n + h) *
          ((U i j h).evalCyclic N (fun _ : Unit => n)).re| ≤ delta + L * rho := by
  let z : (h : ZMod N) → ZMod N → (D h).Space :=
    fun h n => (D h).cyclicOrbitPoint (g h) N (fun _ : Unit => n)
  obtain ⟨a, hempty, herr⟩ := exists_cellwise_positive_shift_discretization A B E z xi F T
    hA hB hAsum hBsum hT hSecondLip hdiam
  let U : I → J → (h : ZMod N) → (D h).Niltest (fun _ : Unit => 1) :=
    fun i j h => (D h).sectionNiltest (g h) (F i h) (hF i h) M (hFirstLip i h) (a i j h)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact (D h).sectionNiltest_unit_interval (g h) (F i h) (hF i h) M (hFirstLip i h) (a i j h)
  · intro i j h
    exact (D h).sectionNiltest_complexityLE (g h) (F i h) (hF i h) M (hFirstLip i h)
      (a i j h) (hGeometry h) hBudget
  · intro i j h hcell x
    dsimp only [U]
    rw [hempty i j h hcell]
    exact (D h).sectionNiltest_none_eval (g h) (F i h) (hF i h) M (hFirstLip i h) x
  · intro h n hn
    have heval (i : I) (j : J) : ((U i j h).evalCyclic N (fun _ : Unit => n)).re =
        frozenRealSection (F i h) (a i j h) (z h n) := rfl
    simpa only [heval] using herr h n hn

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CyclicNiltestApproximation
noncomputable section
namespace OAI

section

open scoped NNReal

namespace Erdos3

noncomputable def productExpBound (p : ℝ) : ℝ≥0 := ⟨Real.exp p, Real.exp_nonneg p⟩

@[simp] theorem coe_productExpBound (p : ℝ) : (productExpBound p : ℝ) = Real.exp p := rfl

def productObservableLipBudget (p : ℝ) : ℝ := p + (p ^ 2 + p + 3) ^ 2

def productNiltestBudget (p : ℝ) : ℝ :=
  (p + 2) ^ 2 + p + productObservableLipBudget p + p ^ 2 + 4

theorem productObservableLipBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ productObservableLipBudget p := by
  unfold productObservableLipBudget
  positivity

theorem productNiltestBudget_geometry {p : ℝ} (hp : 0 ≤ p) :
    (p + 2) ^ 2 ≤ productNiltestBudget p := by
  have hr := productObservableLipBudget_nonneg hp
  unfold productNiltestBudget
  nlinarith [sq_nonneg p]

theorem productNiltestBudget_observable {p : ℝ} (hp : 0 ≤ p) (m : ℕ) (hm : (m : ℝ) ≤ p) :
    2 + Real.exp p ^ m + (m : ℝ) * Real.exp (productObservableLipBudget p) * Real.exp p ^ m ≤
      Real.exp (productNiltestBudget p) := by
  let A := p + productObservableLipBudget p + p ^ 2
  have hR := productObservableLipBudget_nonneg hp
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : Real.exp p ^ m ≤ Real.exp (p ^ 2) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmexp : (m : ℝ) ≤ Real.exp p := hm.trans (by linarith [Real.add_one_le_exp p])
  have hB' : Real.exp p ^ m ≤ Real.exp A := hB.trans (Real.exp_le_exp.mpr (by dsimp [A]; linarith))
  have hK : (m : ℝ) * Real.exp (productObservableLipBudget p) * Real.exp p ^ m ≤ Real.exp A := by
    calc
      _ ≤ Real.exp p * Real.exp (productObservableLipBudget p) * Real.exp (p ^ 2) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ ≤ 4 * Real.exp A := by linarith [Real.one_le_exp_iff.mpr hA]
    _ ≤ Real.exp 4 * Real.exp A := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = Real.exp (4 + A) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by unfold productNiltestBudget; dsimp [A]; nlinarith [sq_nonneg (p + 2)])

theorem exists_productNiltestBudget_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → productNiltestBudget p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + 2) ^ 2 + X + (X + (X ^ 2 + X + 3) ^ 2) + X ^ 2 + 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, X, Polynomial.eval₂_pow, productNiltestBudget, productObservableLipBudget] using hbound p hp

end Erdos3

end

section

open Module
open scoped BigOperators

namespace Erdos3.RationalFilteredNilmanifold

variable {ι : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem productLayerBasis_logHeight {p : ℝ} (hp : 0 ≤ p)
    (hD : ∀ i, (D i).GeometryComplexityLE p) (j : Fin (s + 1))
    (k : Σ i, Fin (finrank ℚ ((D i).filtration.layer (j.val + 1)))) (l : Σ i, Fin (d i)) :
    rationalLogHeight ((Pi.basis (fun i => (D i).basis)).repr ((productLayerBasis D j k).val) l) ≤ p := by
  classical
  rcases k with ⟨a, k⟩
  rcases l with ⟨b, l⟩
  simp only [productLayerBasis, Basis.map_apply, Pi.basis_repr]
  change rationalLogHeight ((D b).basis.repr
    (((Pi.basis (fun i => (D i).layerBasis j)) ⟨a, k⟩ b).val) l) ≤ p
  rw [Pi.basis_apply]
  by_cases hab : a = b
  · subst b
    rw [Pi.single_eq_same]
    exact (hD a).2.2.2 j k l
  · rw [Pi.single_eq_of_ne (Ne.symm hab)]
    simpa [rationalLogHeight] using hp

theorem pi_geometry {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hD : ∀ i, (D i).GeometryComplexityLE p) :
    (pi D).GeometryComplexityLE ((p + 2) ^ 2) := by
  classical
  have hdim : (Fintype.card (Σ i, Fin (d i)) : ℝ) ≤ p ^ 2 :=
    sigma_card_le_budget hp hι (fun i => by simpa only [Fintype.card_fin] using (hD i).1)
  have hgrid : ((∏ i, (D i).grid : ℕ) : ℝ) ≤ Real.exp (p ^ 2) :=
    product_denominator_le_budget (fun i => (D i).grid) hp hι (fun i => (hD i).2.1)
  have hsmall : p + 1 ≤ (p + 2) ^ 2 := by nlinarith [sq_nonneg p]
  have hsq : p ^ 2 ≤ (p + 2) ^ 2 := by nlinarith
  refine ⟨hdim.trans hsq, hgrid.trans (Real.exp_le_exp.mpr hsq), ?_, ?_⟩
  · intro i j k
    change rationalLogHeight (lieStructureConstants (productFinBasis D) i j k) ≤ _
    rw [productFinBasis, lieStructureConstants_reindex]
    have hh := lie_pi_structure_height (fun i => (D i).basis) (one_le_ceil_exp p)
      (fun a i j k => rationalHeightLE_ceil_exp ((hD a).2.2.1 i j k))
    exact (rationalLogHeight_le_of_height (hh _ _ _) (ceil_exp_le_exp_add_one hp)).trans hsmall
  · change ∀ (j : Fin (s + 1))
      (k : Fin (finrank ℚ ((NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer (j.val + 1))))
      (l : Fin (Fintype.card (Σ i, Fin (d i)))),
        rationalLogHeight ((productFinBasis D).repr ((productLayerFinBasis D j k).val) l) ≤ (p + 2) ^ 2
    intro j k l
    rw [productFinBasis, Basis.repr_reindex_apply, productLayerFinBasis, Basis.reindex_apply]
    apply le_trans _ (show p ≤ (p + 2) ^ 2 by linarith)
    exact productLayerBasis_logHeight D hp hD j _ _

end Erdos3.RationalFilteredNilmanifold

end

section

open Module
open scoped TensorProduct BigOperators

namespace Erdos3.RationalFilteredNilmanifold

variable {ι : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem productProjection_lattice (i : ι) :
    (pi D).lattice ≤ (D i).lattice.comap (NilpotentLieBCHGroup.mapOfSteps (liePiEval i)) := by
  intro g hg
  exact (mem_piBCHSubgroup (fun i => (D i).filtration) (fun i => (D i).lattice) g).mp hg i

noncomputable def productProjectionHom (i : ι) : (pi D).RealGroup →* (D i).RealGroup :=
  NilpotentLieBCHGroup.realificationMap (hnil := (pi D).filtration.lowerCentralSeries_eq_bot)
    (hM := (D i).filtration.lowerCentralSeries_eq_bot) (liePiEval i)

noncomputable def productProjection (i : ι) : (pi D).Space → (D i).Space :=
  cosetMap (pi D).realLattice (D i).realLattice (productProjectionHom D i)
    (NilpotentLieBCHGroup.realificationMap_subgroup (liePiEval i) _ _ (productProjection_lattice D i))

@[simp] theorem productProjection_mk (i : ι) (g : (pi D).RealGroup) :
    productProjection D i (QuotientGroup.mk g) = QuotientGroup.mk (productProjectionHom D i g) := rfl

theorem productProjection_matrix_height (i : ι)
    (j : Fin (Fintype.card (Σ i, Fin (d i)))) (k : Fin (d i)) :
    RationalHeightLE ((D i).basis.repr (liePiEval (R := ℚ) i ((pi D).basis j)) k) 1 := by
  classical
  change RationalHeightLE ((D i).basis.repr (productFinBasis D j i) k) 1
  rw [productFinBasis, Basis.reindex_apply]
  generalize he : (Fintype.equivFin (Σ i, Fin (d i))).symm j = z
  rcases z with ⟨a, l⟩
  rw [Pi.basis_apply]
  by_cases hai : a = i
  · subst a
    rw [Pi.single_eq_same, Basis.repr_self]
    by_cases hlk : l = k <;> simp [hlk, RationalHeightLE]
  · rw [Pi.single_eq_of_ne (Ne.symm hai), map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero le_rfl

variable [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]

theorem productProjection_lipschitz (i : ι) :
    letI := (pi D).metricSpace
    letI := (D i).metricSpace
    LipschitzWith (coordinateLipschitzBound (d i) (Fintype.card (Σ i, Fin (d i))) 1)
      (productProjection D i) := by
  let := realificationQuotientMetricSpace (pi D).basis (pi D).lattice
    (pi D).grid (pi D).grid_pos (pi D).outer_grid
  let := realificationQuotientMetricSpace (D i).basis (D i).lattice
    (D i).grid (D i).grid_pos (D i).outer_grid
  have hh := NilpotentLieBCHGroup.lipschitz_realificationMap_quotient
    (pi D).basis (D i).basis (liePiEval i) (pi D).lattice (D i).lattice
    (productProjection_lattice D i) (pi D).grid (D i).grid (pi D).grid_pos (D i).grid_pos
    (pi D).outer_grid (D i).outer_grid 1 (fun k j => productProjection_matrix_height D i j k)
  exact hh.weaken (by simp only [Fintype.card_fin, Nat.cast_one, le_refl])

omit [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))] in
theorem productProjection_lipschitz_bound {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hD : ∀ i, (D i).GeometryComplexityLE p) (i : ι) :
    (coordinateLipschitzBound (d i) (Fintype.card (Σ i, Fin (d i))) 1 : ℝ) ≤
      Real.exp ((p ^ 2 + p + 3) ^ 2) := by
  have hdim := sigma_card_le_budget hp hι
    (κ := fun i => Fin (d i)) (fun i => by simpa only [Fintype.card_fin] using (hD i).1)
  have hi := (hD i).1
  have hq : 0 ≤ p ^ 2 + p + 1 := by positivity
  have hh := coordinateLipschitzBound_le_exp (d i) (Fintype.card (Σ i, Fin (d i))) 1 hq
    (by nlinarith [sq_nonneg p]) (by linarith)
    (by simpa only [NNReal.coe_one] using Real.one_le_exp_iff.mpr hq)
  convert hh using 2
  ring

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3

def optionLieSpace {ι : Type v} (L₀ : Type u) (L : ι → Type u) : Option ι → Type u
  | none => L₀
  | some i => L i

instance optionLieRing {ι : Type v} {L₀ : Type u} {L : ι → Type u}
    [LieRing L₀] [∀ i, LieRing (L i)] (i : Option ι) : LieRing (optionLieSpace L₀ L i) := by
  cases i <;> dsimp [optionLieSpace] <;> infer_instance

instance optionLieAlgebra {ι : Type v} {L₀ : Type u} {L : ι → Type u}
    [LieRing L₀] [∀ i, LieRing (L i)] [LieAlgebra ℚ L₀] [∀ i, LieAlgebra ℚ (L i)]
    (i : Option ι) : LieAlgebra ℚ (optionLieSpace L₀ L i) := by
  cases i <;> dsimp [optionLieSpace] <;> infer_instance

def optionDimension {ι : Type v} (d₀ : ℕ) (d : ι → ℕ) : Option ι → ℕ
  | none => d₀
  | some i => d i

namespace RationalFilteredNilmanifold

open Module
open scoped TensorProduct

variable {ι : Type v} [Fintype ι] {L₀ : Type u} {L : ι → Type u}
  [LieRing L₀] [∀ i, LieRing (L i)] [LieAlgebra ℚ L₀] [∀ i, LieAlgebra ℚ (L i)]
  {s d₀ : ℕ} {d : ι → ℕ}
  (D₀ : RationalFilteredNilmanifold L₀ s d₀)
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

noncomputable def optionFactors : ∀ i : Option ι,
    RationalFilteredNilmanifold (optionLieSpace L₀ L i) s (optionDimension d₀ d i)
  | none => D₀
  | some i => D i

noncomputable def optionProduct := pi (optionFactors D₀ D)

theorem optionProduct_geometry {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hD₀ : D₀.GeometryComplexityLE p) (hD : ∀ i, (D i).GeometryComplexityLE p) :
    (optionProduct D₀ D).GeometryComplexityLE ((p + 3) ^ 2) := by
  have hpp : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  have h := pi_geometry (optionFactors D₀ D) (p := p + 1) (by linarith)
    (by simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]; linarith)
    (fun i => by cases i with
      | none => exact hD₀.mono D₀ hpp
      | some i => exact (hD i).mono (D i) hpp)
  simpa only [optionProduct, show p + 1 + 2 = p + 3 by ring] using h

variable {H : Type u} [LieRing H] [LieAlgebra ℚ H]

def optionMaps (φ₀ : H →ₗ⁅ℚ⁆ L₀) (φ : ∀ i, H →ₗ⁅ℚ⁆ L i) :
    ∀ i : Option ι, H →ₗ⁅ℚ⁆ optionLieSpace L₀ L i
  | none => φ₀
  | some i => φ i

def optionProductMap (φ₀ : H →ₗ⁅ℚ⁆ L₀) (φ : ∀ i, H →ₗ⁅ℚ⁆ L i) :
    H →ₗ⁅ℚ⁆ (∀ i : Option ι, optionLieSpace L₀ L i) :=
  liePiMap (optionMaps φ₀ φ)

theorem optionProductMap_logHeight {κ : Type*} (b : Basis κ ℚ H)
    (φ₀ : H →ₗ⁅ℚ⁆ L₀) (φ : ∀ i, H →ₗ⁅ℚ⁆ L i) {p : ℝ}
    (h₀ : ∀ i j, rationalLogHeight (D₀.basis.repr (φ₀ (b j)) i) ≤ p)
    (hφ : ∀ a i j, rationalLogHeight ((D a).basis.repr (φ a (b j)) i) ≤ p) :
    ∀ i j, rationalLogHeight ((optionProduct D₀ D).basis.repr (optionProductMap φ₀ φ (b j)) i) ≤ p := by
  intro i j
  dsimp only [optionProduct]
  rw [productFinBasis_repr]
  generalize hz : (Fintype.equivFin (Σ i : Option ι, Fin (optionDimension d₀ d i))).symm i = z
  rcases z with ⟨a, k⟩
  cases a with
  | none => exact h₀ k j
  | some a => exact hφ a k j

include D₀ D in
theorem optionProductMap_real_kernel
    (φ₀ : H →ₗ⁅ℚ⁆ L₀) (φ : ∀ i, H →ₗ⁅ℚ⁆ L i) (x : ℝ ⊗[ℚ] H) :
    realificationLieHom (optionProductMap φ₀ φ) x = 0 ↔
      realificationLieHom φ₀ x = 0 ∧ ∀ i, realificationLieHom (φ i) x = 0 := by
  rw [optionProductMap, realification_liePiMap_eq_zero_iff (fun i => (optionFactors D₀ D i).basis)]
  constructor
  · intro h
    exact ⟨h none, fun i => h (some i)⟩
  · rintro ⟨h₀, hφ⟩ i
    cases i with
    | none => exact h₀
    | some i => exact hφ i

end RationalFilteredNilmanifold
end Erdos3

end

section

open scoped TensorProduct BigOperators NNReal

namespace Erdos3.RationalFilteredNilmanifold

variable {ι σ : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {w : σ → ℕ}

noncomputable def productObservable (T : ∀ i, (D i).Niltest w) (z : (pi D).Space) : ℂ :=
  ∏ i, (T i).observable (productProjection D i z)

theorem productObservable_bounds (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p) :
    letI := (pi D).metricSpace
    (∀ z, ‖productObservable D T z‖ ≤ Real.exp p ^ Fintype.card ι) ∧
    LipschitzWith ((Fintype.card ι : ℝ≥0) *
      productExpBound (productObservableLipBudget p) *
        productExpBound p ^ Fintype.card ι) (productObservable D T) := by
  let := (pi D).metricSpace
  have hB : (1 : ℝ≥0) ≤ productExpBound p := Real.one_le_exp_iff.mpr hp
  have hnorm (i : ι) (z : (pi D).Space) :
      ‖(T i).observable (productProjection D i z)‖ ≤ Real.exp p := by
    have hb := (T i).observable_budget (hT i)
    exact ((T i).norm_le _).trans (by linarith [(T i).lipBound.coe_nonneg])
  have hlip (i : ι) : LipschitzWith
      (productExpBound (productObservableLipBudget p))
        (fun z => (T i).observable (productProjection D i z)) := by
    let := (D i).metricSpace
    apply ((T i).lipschitz.comp (productProjection_lipschitz D i)).weaken
    change (T i).lipBound *
      (coordinateLipschitzBound (d i) (Fintype.card (Σ i, Fin (d i))) 1 : ℝ) ≤ _
    have hb := (T i).observable_budget (hT i)
    have hk : ((T i).lipBound : ℝ) ≤ Real.exp p := by linarith [(T i).normBound.coe_nonneg]
    calc
      _ ≤ Real.exp p * Real.exp ((p ^ 2 + p + 3) ^ 2) :=
        mul_le_mul hk (productProjection_lipschitz_bound D hp hι (fun i => (hT i).1) i)
          (by positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; rfl
  exact bounded_lipschitz_fintype_prod (fun i z => (T i).observable (productProjection D i z))
    hB hlip hnorm

noncomputable def piNiltest (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p) : (pi D).Niltest w where
  orbit := NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (fun i => (T i).orbit)
  observable := productObservable D T
  normBound := productExpBound p ^ Fintype.card ι
  lipBound := (Fintype.card ι : ℝ≥0) *
    productExpBound (productObservableLipBudget p) *
      productExpBound p ^ Fintype.card ι
  norm_le z := by simpa only [NNReal.coe_pow, coe_productExpBound] using (productObservable_bounds D T hp hι hT).1 z
  lipschitz := (productObservable_bounds D T hp hι hT).2

theorem piNiltest_eval (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p) (x : σ → ℤ) :
    (piNiltest D T hp hι hT).eval x = ∏ i, (T i).eval x := by
  change (∏ i, (T i).observable (productProjection D i
    (QuotientGroup.mk ((pi D).filtration.realification.polynomialOrbitEval w x
      (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (fun i => (T i).orbit)))))) = _
  apply Finset.prod_congr rfl
  intro i _
  rw [productProjection_mk]
  exact congrArg (fun g => (T i).observable (QuotientGroup.mk g))
    (NilpotentLieFiltration.piRealOrbit_eval (fun i => (D i).filtration) (fun i => (T i).orbit) x i)

theorem piNiltest_complexity (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p) :
    (piNiltest D T hp hι hT).ComplexityLE (productNiltestBudget p) := by
  constructor
  · exact GeometryComplexityLE.mono (pi D) (pi_geometry D hp hι (fun i => (hT i).1))
      (productNiltestBudget_geometry hp)
  · change Real.log (2 + (Real.exp p) ^ Fintype.card ι +
      (Fintype.card ι : ℝ) * Real.exp (productObservableLipBudget p) * (Real.exp p) ^ Fintype.card ι) ≤ _
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    exact productNiltestBudget_observable hp _ hι

end Erdos3.RationalFilteredNilmanifold

end

section

open scoped TensorProduct BigOperators

namespace Erdos3.RationalFilteredNilmanifold

theorem exists_product_niltest {ι σ : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {w : σ → ℕ}
    (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p) :
    letI : FiniteDimensional ℚ (∀ i, L i) := (productFinBasis D).finiteDimensional_of_finite
    letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
    letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
    letI : T2Space (ℝ ⊗[ℚ] (∀ i, L i)) := realification_moduleTopology_t2 (productFinBasis D)
    ∃ S : (pi D).Niltest w, S.ComplexityLE (productNiltestBudget p) ∧
      ∀ x, S.eval x = ∏ i, (T i).eval x := by
  let : FiniteDimensional ℚ (∀ i, L i) := (productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, L i)) := realification_moduleTopology_t2 (productFinBasis D)
  exact ⟨piNiltest D T hp hι hT, piNiltest_complexity D T hp hι hT, piNiltest_eval D T hp hι hT⟩

end Erdos3.RationalFilteredNilmanifold

end

section

open scoped TensorProduct BigOperators

namespace Erdos3.RationalFilteredNilmanifold

variable {ι σ : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem productProjection_smul (i : ι) (g : (pi D).RealGroup) (x : (pi D).Space) :
    productProjection D i (g • x) = productProjectionHom D i g • productProjection D i x :=
  cosetMap_smul _ _ _ _ g x

theorem productProjectionHom_mem_layer (i : ι) (k : ℕ) (g : (pi D).RealGroup)
    (hg : g ∈ (pi D).filtration.realification.subgroup k) :
    productProjectionHom D i g ∈ (D i).filtration.realification.subgroup k := by
  apply baseChange_mem_of_mapsTo ((pi D).filtration.layer k) ((D i).filtration.layer k)
    (liePiEval i).toLinearMap _ hg
  intro x hx
  exact (NilpotentLieFiltration.mem_pi_layer (fun i => (D i).filtration) k x).mp hx i

variable [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
  {w : σ → ℕ}

omit [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))] in
theorem productObservable_vertical (T : ∀ i, (D i).Niltest w)
    (eta : ∀ i, L i →ₗ[ℚ] ℚ)
    (hvert : ∀ i z, z ∈ (D i).filtration.realification.subgroup s → ∀ x,
      (T i).observable (z • x) =
        CircleFourier.character ((realifyFunctional (eta i) z.coord : ℝ) : CircleFourier.Circle) *
          (T i).observable x)
    (z : (pi D).RealGroup) (hz : z ∈ (pi D).filtration.realification.subgroup s)
    (x : (pi D).Space) :
    productObservable D T (z • x) =
      CircleFourier.character ((realifyFunctional (piFrequency eta) z.coord : ℝ) : CircleFourier.Circle) *
        productObservable D T x := by
  have hchar :
      CircleFourier.character ((realifyFunctional (piFrequency eta) z.coord : ℝ) : CircleFourier.Circle) =
        ∏ i, CircleFourier.character
          ((realifyFunctional (eta i) (productProjectionHom D i z).coord : ℝ) : CircleFourier.Circle) := by
    rw [realify_piFrequency]
    have hcoe (f : ι → ℝ) : ((∑ i, f i : ℝ) : CircleFourier.Circle) =
        ∑ i, (f i : CircleFourier.Circle) :=
      map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) f Finset.univ
    simp only [hcoe, CircleFourier.character_fintype_sum,
      productProjectionHom, NilpotentLieBCHGroup.realificationMap_coord]
  rw [hchar, productObservable, productObservable, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [productProjection_smul]
  exact hvert i _ (productProjectionHom_mem_layer D i s z hz) _

theorem piNiltest_vertical (T : ∀ i, (D i).Niltest w)
    (eta : ∀ i, L i →ₗ[ℚ] ℚ) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p)
    (hvert : ∀ i z, z ∈ (D i).filtration.realification.subgroup s → ∀ x,
      (T i).observable (z • x) =
        CircleFourier.character ((realifyFunctional (eta i) z.coord : ℝ) : CircleFourier.Circle) *
          (T i).observable x)
    (z : (pi D).RealGroup) (hz : z ∈ (pi D).filtration.realification.subgroup s)
    (x : (pi D).Space) :
    (piNiltest D T hp hι hT).observable (z • x) =
      CircleFourier.character ((realifyFunctional (piFrequency eta) z.coord : ℝ) : CircleFourier.Circle) *
        (piNiltest D T hp hι hT).observable x :=
  productObservable_vertical D T eta hvert z hz x

theorem piNiltest_orbit_eq (T U : ∀ i, (D i).Niltest w) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hιp : (Fintype.card ι : ℝ) ≤ p)
    (hιq : (Fintype.card ι : ℝ) ≤ q)
    (hT : ∀ i, (T i).ComplexityLE p) (hU : ∀ i, (U i).ComplexityLE q)
    (horbit : ∀ i, (T i).orbit = (U i).orbit) :
    (piNiltest D T hp hιp hT).orbit = (piNiltest D U hq hιq hU).orbit := by
  change NilpotentLieFiltration.piRealOrbit _ _ = NilpotentLieFiltration.piRealOrbit _ _
  exact congrArg (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration)) (funext horbit)

end Erdos3.RationalFilteredNilmanifold

end

section

open scoped TensorProduct BigOperators NNReal

namespace Erdos3.RationalFilteredNilmanifold

variable {ι σ : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {w : σ → ℕ}

omit [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))] in
theorem productObservable_norm_le_one (T : ∀ i, (D i).Niltest w)
    (hcap : ∀ i, (T i).normBound ≤ 1) (x : (pi D).Space) :
    ‖productObservable D T x‖ ≤ 1 := by
  unfold productObservable
  calc
    _ = ∏ i, ‖(T i).observable (productProjection D i x)‖ := norm_prod _ _
    _ ≤ ∏ _i : ι, (1 : ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => ((T i).norm_le _).trans (by exact_mod_cast hcap i))
    _ = 1 := by simp

noncomputable def unitBoundedPiNiltest (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p)
    (hcap : ∀ i, (T i).normBound ≤ 1) : (pi D).Niltest w :=
  { piNiltest D T hp hι hT with
    normBound := 1
    norm_le := productObservable_norm_le_one D T hcap }

theorem unitBoundedPiNiltest_normBound (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p)
    (hcap : ∀ i, (T i).normBound ≤ 1) :
    (unitBoundedPiNiltest D T hp hι hT hcap).normBound = 1 := rfl

theorem unitBoundedPiNiltest_eval (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p)
    (hcap : ∀ i, (T i).normBound ≤ 1) (x : σ → ℤ) :
    (unitBoundedPiNiltest D T hp hι hT hcap).eval x = ∏ i, (T i).eval x :=
  piNiltest_eval D T hp hι hT x

theorem unitBoundedPiNiltest_complexity (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p)
    (hcap : ∀ i, (T i).normBound ≤ 1) :
    (unitBoundedPiNiltest D T hp hι hT hcap).ComplexityLE (productNiltestBudget p) := by
  have h := piNiltest_complexity D T hp hι hT
  refine ⟨h.1, le_trans ?_ h.2⟩
  apply Real.log_le_log (by positivity)
  change 2 + 1 + ((piNiltest D T hp hι hT).lipBound : ℝ) ≤
    2 + Real.exp p ^ Fintype.card ι + ((piNiltest D T hp hι hT).lipBound : ℝ)
  have hb : 1 ≤ Real.exp p ^ Fintype.card ι := one_le_pow₀ (Real.one_le_exp_iff.mpr hp)
  linarith

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem complex_prod_unit_interval {I : Type*} [Fintype I] (a : I → ℂ)
    (ha : ∀ i, (a i).im = 0 ∧ 0 ≤ (a i).re ∧ (a i).re ≤ 1) :
    (∏ i, a i).im = 0 ∧ 0 ≤ (∏ i, a i).re ∧ (∏ i, a i).re ≤ 1 := by
  have he (i : I) : a i = ((a i).re : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using (ha i).1
  have hprod : (∏ i, a i) = ((∏ i, (a i).re : ℝ) : ℂ) := by
    calc
      _ = ∏ i, ((a i).re : ℂ) := Finset.prod_congr rfl (fun i _ => he i)
      _ = _ := by rw [Complex.ofReal_prod]
  rw [hprod]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact ⟨Finset.prod_nonneg (fun i _ => (ha i).2.1),
    Finset.prod_le_one₀ (fun i _ => (ha i).2.1) (fun i _ => (ha i).2.2)⟩

namespace RationalFilteredNilmanifold

theorem piNiltest_unit_interval {ι σ : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) {w : σ → ℕ}
    (T : ∀ i, (D i).Niltest w) {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hT : ∀ i, (T i).ComplexityLE p)
    (hunit : ∀ i, (T i).UnitIntervalValued) :
    (piNiltest D T hp hι hT).UnitIntervalValued := by
  intro z
  exact complex_prod_unit_interval (fun i => (T i).observable (productProjection D i z))
    (fun i => hunit i _)

namespace Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem unit_interval_eval (T : D.Niltest w) (hT : T.UnitIntervalValued) (x : σ → ℤ) :
    (T.eval x).im = 0 ∧ 0 ≤ (T.eval x).re ∧ (T.eval x).re ≤ 1 := hT _

theorem unit_interval_evalCyclic (T : D.Niltest w) (hT : T.UnitIntervalValued)
    (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (T.evalCyclic N x).im = 0 ∧ 0 ≤ (T.evalCyclic N x).re ∧ (T.evalCyclic N x).re ≤ 1 := hT _

end Niltest
end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_cellwise_niltest_error
    {I J : Type*} [Fintype I] [Fintype J] (N : ℕ) [NeZero N]
    {K : ZMod N → Type*} [∀ h, LieRing (K h)] [∀ h, LieAlgebra ℚ (K h)]
    [∀ h, TopologicalSpace (ℝ ⊗[ℚ] K h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] K h)]
    [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] K h)] [∀ h, T2Space (ℝ ⊗[ℚ] K h)]
    {s : ℕ} {d : ZMod N → ℕ} (D : ∀ h, RationalFilteredNilmanifold (K h) s (d h))
    (U : I → J → (h : ZMod N) → (D h).Niltest (fun _ : Unit => 1))
    (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ)
    (T : ZMod N → ZMod N → ℝ) (E : ZMod N → Finset (ZMod N))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ i n, 0 ≤ A i n) (hB : ∀ j n, 0 ≤ B j n)
    (hAsum : ∀ n, ∑ i, A i n = 1) (hBsum : ∀ n, ∑ j, B j n = 1)
    (hT : ∀ h n, 0 ≤ T h n ∧ T h n ≤ 1)
    (hU : ∀ i j h, (U i j h).UnitIntervalValued)
    (hgood : ∀ h n, n ∉ E h →
      |T h n - ∑ i, ∑ j, A i n * B j (n + h) *
        ((U i j h).evalCyclic N (fun _ : Unit => n)).re| ≤ ε) :
    ∃ e : ZMod N → ZMod N → ℝ,
      (∀ h n, T h n = (∑ i, ∑ j, A i n * B j (n + h) *
        ((U i j h).evalCyclic N (fun _ : Unit => n)).re) + e h n) ∧
      ∀ h, (𝔼 n, |e h n|) ≤ ε + ((E h).card : ℝ) / N := by
  let e : ZMod N → ZMod N → ℝ := fun h n =>
    T h n - ∑ i, ∑ j, A i n * B j (n + h) * ((U i j h).evalCyclic N (fun _ : Unit => n)).re
  refine ⟨e, fun h n => by dsimp [e]; ring, ?_⟩
  intro h
  have hmean := positive_partition_approximation_mean_error (E h)
    (fun ij : I × J => fun n => A ij.1 n * B ij.2 (n + h))
    (fun ij : I × J => fun n => ((U ij.1 ij.2 h).evalCyclic N (fun _ : Unit => n)).re)
    (T h) hε
    (fun ij n => mul_nonneg (hA ij.1 n) (hB ij.2 (n + h)))
    (fun n => sum_pair_partition_weights (fun i => A i n) (fun j => B j (n + h))
      (hAsum n) (hBsum (n + h)))
    (fun ij n => ((U ij.1 ij.2 h).unit_interval_evalCyclic (hU ij.1 ij.2 h) N (fun _ : Unit => n)).2)
    (hT h) (fun n hn => by simpa only [Fintype.sum_prod_type] using hgood h n hn)
  simpa only [e, Fintype.sum_prod_type, ZMod.card] using hmean

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators NNReal

theorem exists_cyclic_cellwise_niltest_approximation
    {I J Ξ : Type*} [Fintype I] [Fintype J] [PseudoMetricSpace Ξ]
    (N : ℕ) [NeZero N] {K : ZMod N → Type*}
    [∀ h, LieRing (K h)] [∀ h, LieAlgebra ℚ (K h)] {s : ℕ} {d : ZMod N → ℕ}
    [∀ h, TopologicalSpace (ℝ ⊗[ℚ] K h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] K h)]
    [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] K h)] [∀ h, T2Space (ℝ ⊗[ℚ] K h)]
    (D : ∀ h, RationalFilteredNilmanifold (K h) s (d h))
    (g : ∀ h, (D h).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (F : I → ∀ h, (D h).Space → Ξ → ℝ)
    (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ)
    (xi : ZMod N → ZMod N → Ξ) (T : ZMod N → ZMod N → ℝ)
    {L M : ℝ≥0} {ρ δ η p : ℝ} (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hA : ∀ i n, 0 ≤ A i n) (hB : ∀ j n, 0 ≤ B j n)
    (hAsum : ∀ n, ∑ i, A i n = 1) (hBsum : ∀ n, ∑ j, B j n = 1)
    (hF : ∀ i h z a, 0 ≤ F i h z a ∧ F i h z a ≤ 1)
    (hFirstLip : ∀ i h, let := (D h).metricSpace; ∀ a, LipschitzWith M (fun z => F i h z a))
    (hSecondLip : ∀ i h z, LipschitzWith L (F i h z))
    (hGeometry : ∀ h, (D h).GeometryComplexityLE p)
    (hBudget : Real.log (3 + (M : ℝ)) ≤ p)
    (hT : ∀ h n, 0 ≤ T h n ∧ T h n ≤ 1)
    (happrox : ∀ i h n, n ∉ cyclicWrapExceptional h ρ → 0 < A i n →
      |T h n - F i h ((D h).cyclicOrbitPoint (g h) N (fun _ : Unit => n)) (xi h n)| ≤ δ)
    (hdiam : ∀ i j h n n', n ∉ cyclicWrapExceptional h ρ → n' ∉ cyclicWrapExceptional h ρ →
      0 < A i n * B j (n + h) → 0 < A i n' * B j (n' + h) → dist (xi h n) (xi h n') ≤ η) :
    ∃ U : I → J → (h : ZMod N) → (D h).Niltest (fun _ : Unit => 1),
      (∀ i j h, (U i j h).UnitIntervalValued) ∧
      (∀ i j h, (U i j h).ComplexityLE p) ∧
      (∀ i j h, (¬∃ n, n ∉ cyclicWrapExceptional h ρ ∧ 0 < A i n * B j (n + h)) →
        ∀ x, (U i j h).eval x = 0) ∧
      (∀ h n, n ∉ cyclicWrapExceptional h ρ →
        |T h n - ∑ i, ∑ j, A i n * B j (n + h) *
          ((U i j h).evalCyclic N (fun _ : Unit => n)).re| ≤ δ + L * η) ∧
      ∃ e : ZMod N → ZMod N → ℝ,
        (∀ h n, T h n = (∑ i, ∑ j, A i n * B j (n + h) *
          ((U i j h).evalCyclic N (fun _ : Unit => n)).re) + e h n) ∧
        ∀ h, (𝔼 n, |e h n|) ≤ δ + L * η + 6 * ρ + 3 / N := by
  obtain ⟨U, hU, hUcomplexity, hUempty, hgood⟩ := exists_cellwise_niltest_discretization
    N D g F A B (fun h => ↑(cyclicWrapExceptional h ρ)) xi T
    hA hB hAsum hBsum hF hFirstLip hSecondLip hGeometry hBudget happrox hdiam
  have herror : 0 ≤ δ + (L : ℝ) * η := add_nonneg hδ (mul_nonneg L.coe_nonneg hη)
  obtain ⟨e, heval, hmean⟩ := exists_cellwise_niltest_error N D U A B T
    (fun h => cyclicWrapExceptional h ρ) herror hA hB hAsum hBsum hT hU hgood
  refine ⟨U, hU, hUcomplexity, hUempty, hgood, e, heval, ?_⟩
  intro h
  calc
    _ ≤ δ + (L : ℝ) * η + ((cyclicWrapExceptional h ρ).card : ℝ) / N := hmean h
    _ ≤ δ + (L : ℝ) * η + (6 * ρ + 3 / N) := by
      linarith [cyclicWrapExceptional_density_le h hρ.le]
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OptionMarkedSurjective
noncomputable section
namespace OAI

section

universe u v

namespace Erdos3

open scoped TensorProduct

variable {ι : Type v} {L₀ M₀ : Type u} {L : ι → Type u}
  [LieRing L₀] [LieAlgebra ℚ L₀] [LieRing M₀] [LieAlgebra ℚ M₀]
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}

namespace NilpotentLieFiltration

def optionFiltrations (F₀ : NilpotentLieFiltration L₀ s)
    (F : ∀ i, NilpotentLieFiltration (L i) s) :
    ∀ i : Option ι, NilpotentLieFiltration (optionLieSpace L₀ L i) s
  | none => F₀
  | some i => F i

@[simp] theorem optionFiltrations_none (F₀ : NilpotentLieFiltration L₀ s)
    (F : ∀ i, NilpotentLieFiltration (L i) s) : optionFiltrations F₀ F none = F₀ := rfl

@[simp] theorem optionFiltrations_some (F₀ : NilpotentLieFiltration L₀ s)
    (F : ∀ i, NilpotentLieFiltration (L i) s) (i : ι) :
    optionFiltrations F₀ F (some i) = F i := rfl

end NilpotentLieFiltration

def optionMarkedComponents (φ : L₀ →ₗ⁅ℚ⁆ M₀) :
    ∀ i : Option ι, (∀ j : Option ι, optionLieSpace L₀ L j) →ₗ⁅ℚ⁆
      optionLieSpace M₀ L i
  | none => φ.comp (liePiEval none)
  | some i => liePiEval (some i)

def optionMarkedLieMap (φ : L₀ →ₗ⁅ℚ⁆ M₀) :
    (∀ i : Option ι, optionLieSpace L₀ L i) →ₗ⁅ℚ⁆
      (∀ i : Option ι, optionLieSpace M₀ L i) :=
  liePiMap (optionMarkedComponents (L := L) φ)

@[simp] theorem optionMarkedLieMap_none (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    (x : ∀ i : Option ι, optionLieSpace L₀ L i) :
    optionMarkedLieMap φ x none = φ (x none) := rfl

@[simp] theorem optionMarkedLieMap_some (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    (x : ∀ i : Option ι, optionLieSpace L₀ L i) (i : ι) :
    optionMarkedLieMap φ x (some i) = x (some i) := rfl

theorem realification_optionMarkedLieMap_none (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    (x : ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i)) :
    realificationLieHom (liePiEval none) (realificationLieHom (optionMarkedLieMap φ) x) =
      realificationLieHom φ (realificationLieHom (liePiEval none) x) := by
  rw [optionMarkedLieMap, realification_liePiEval_liePiMap]
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    exact (map_add (realificationLieHom φ) _ _).symm

theorem realification_optionMarkedLieMap_some (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    (x : ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i)) (i : ι) :
    realificationLieHom (liePiEval (some i))
        (realificationLieHom (optionMarkedLieMap φ) x) =
      realificationLieHom (liePiEval (some i)) x := by
  rw [optionMarkedLieMap, realification_liePiEval_liePiMap]
  rfl

open NilpotentLieFiltration

theorem optionMarkedLieMap_mem_layer (F₀ : NilpotentLieFiltration L₀ s)
    (G₀ : NilpotentLieFiltration M₀ s) (F : ∀ i, NilpotentLieFiltration (L i) s)
    (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    (hφ : ∀ n x, x ∈ F₀.layer n → φ x ∈ G₀.layer n)
    (n : ℕ) (x : ∀ i : Option ι, optionLieSpace L₀ L i)
    (hx : x ∈ (pi (optionFiltrations F₀ F)).layer n) :
    optionMarkedLieMap φ x ∈ (pi (optionFiltrations G₀ F)).layer n := by
  apply (mem_pi_layer _ _ _).mpr
  intro i
  cases i with
  | none => exact hφ n _ ((mem_pi_layer _ _ _).mp hx none)
  | some i => exact (mem_pi_layer _ _ _).mp hx (some i)

variable [Fintype ι] [DecidableEq ι]

theorem realBCHPiEquiv_optionMarkedLieMap_none
    (F₀ : NilpotentLieFiltration L₀ s) (G₀ : NilpotentLieFiltration M₀ s)
    (F : ∀ i, NilpotentLieFiltration (L i) s) (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    (g : (pi (optionFiltrations F₀ F)).realification.Group) :
    realBCHPiEquiv (optionFiltrations G₀ F)
        (NilpotentLieBCHGroup.realificationMap
          (hnil := (pi (optionFiltrations F₀ F)).lowerCentralSeries_eq_bot)
          (hM := (pi (optionFiltrations G₀ F)).lowerCentralSeries_eq_bot)
          (optionMarkedLieMap φ) g) none =
      NilpotentLieBCHGroup.realificationMap
        (hnil := F₀.lowerCentralSeries_eq_bot) (hM := G₀.lowerCentralSeries_eq_bot)
        φ (realBCHPiEquiv (optionFiltrations F₀ F) g none) := by
  apply NilpotentLieBCHGroup.ext
  exact realification_optionMarkedLieMap_none φ g.coord

theorem realBCHPiEquiv_optionMarkedLieMap_some
    (F₀ : NilpotentLieFiltration L₀ s) (G₀ : NilpotentLieFiltration M₀ s)
    (F : ∀ i, NilpotentLieFiltration (L i) s) (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    (g : (pi (optionFiltrations F₀ F)).realification.Group) (i : ι) :
    realBCHPiEquiv (optionFiltrations G₀ F)
        (NilpotentLieBCHGroup.realificationMap
          (hnil := (pi (optionFiltrations F₀ F)).lowerCentralSeries_eq_bot)
          (hM := (pi (optionFiltrations G₀ F)).lowerCentralSeries_eq_bot)
          (optionMarkedLieMap φ) g) (some i) =
      realBCHPiEquiv (optionFiltrations F₀ F) g (some i) := by
  apply NilpotentLieBCHGroup.ext
  exact realification_optionMarkedLieMap_some φ g.coord i

end Erdos3

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {Pivot : Type v} [Fintype Pivot]
    {L M : Type u} {Partner : Pivot → Type u}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [∀ a, LieRing (Partner a)] [∀ a, LieAlgebra ℚ (Partner a)]
    {s dL dM : ℕ} {d : Pivot → ℕ}
    (D : RationalFilteredNilmanifold L s dL)
    (Q : RationalFilteredNilmanifold M s dM)
    (E : ∀ a, RationalFilteredNilmanifold (Partner a) s (d a))
    (φ : L →ₗ⁅ℚ⁆ M)

theorem optionMarkedLieMap_native_logHeight {p : ℝ} (hp : 0 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (Q.basis.repr (φ (D.basis j)) i) ≤ p) :
    ∀ i j, rationalLogHeight ((optionProduct Q E).basis.repr
      (optionMarkedLieMap (L := Partner) φ ((optionProduct D E).basis j)) i) ≤ p := by
  classical
  intro i j
  dsimp only [optionProduct]
  rw [productFinBasis_repr]
  generalize hz :
    (Fintype.equivFin (Σ a : Option Pivot, Fin (optionDimension dM d a))).symm i = z
  rcases z with ⟨a, k⟩
  cases a with
  | none =>
    change rationalLogHeight (Q.basis.repr
      (φ (productFinBasis (optionFactors D E) j none)) k) ≤ p
    rw [productFinBasis, Basis.reindex_apply]
    generalize hy :
      (Fintype.equivFin (Σ a : Option Pivot, Fin (optionDimension dL d a))).symm j = y
    rcases y with ⟨b, l⟩
    rw [Pi.basis_apply]
    cases b with
    | none =>
      rw [Pi.single_eq_same]
      exact hφ k l
    | some b =>
      rw [Pi.single_eq_of_ne (by simp : (none : Option Pivot) ≠ some b)]
      change rationalLogHeight (Q.basis.repr (φ (0 : L)) k) ≤ p
      rw [map_zero, map_zero]
      change rationalLogHeight (0 : ℚ) ≤ p
      simpa [rationalLogHeight] using hp
  | some a =>
    change rationalLogHeight ((E a).basis.repr
      (liePiEval (R := ℚ) (some a) ((optionProduct D E).basis j)) k) ≤ p
    exact rationalLogHeight_le_of_height
      (productProjection_matrix_height (optionFactors D E) (some a) j k)
      (by simpa only [Nat.cast_one] using Real.one_le_exp_iff.mpr hp)

theorem optionMarkedLieMap_native_logHeight_max {p : ℝ}
    (hφ : ∀ i j, rationalLogHeight (Q.basis.repr (φ (D.basis j)) i) ≤ p) :
    ∀ i j, rationalLogHeight ((optionProduct Q E).basis.repr
      (optionMarkedLieMap (L := Partner) φ ((optionProduct D E).basis j)) i) ≤ max p 0 :=
  optionMarkedLieMap_native_logHeight D Q E φ (le_max_right _ _)
    (fun i j => (hφ i j).trans (le_max_left _ _))

theorem optionMarkedLieMap_native_matrix_height {p : ℝ} (hp : 0 ≤ p)
    (hφ : ∀ i j, rationalLogHeight (Q.basis.repr (φ (D.basis j)) i) ≤ p) :
    ∀ i j, RationalHeightLE ((optionProduct Q E).basis.repr
      (optionMarkedLieMap (L := Partner) φ ((optionProduct D E).basis j)) i)
      ⌈Real.exp p⌉₊ := by
  intro i j
  exact rationalHeightLE_ceil_exp (optionMarkedLieMap_native_logHeight D Q E φ hp hφ i j)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

theorem optionMarkedLieMap_piRealOrbit_log
    {ι : Type v} [Fintype ι] {L₀ M₀ : Type u} {L : ι → Type u}
    [LieRing L₀] [LieAlgebra ℚ L₀] [LieRing M₀] [LieAlgebra ℚ M₀]
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
    {s d₀ e₀ : ℕ} {d : ι → ℕ} {σ : Type*} {w : σ → ℕ}
    (D₀ : RationalFilteredNilmanifold L₀ s d₀)
    (Q₀ : RationalFilteredNilmanifold M₀ s e₀)
    (E : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (φ : L₀ →ₗ⁅ℚ⁆ M₀)
    (g : ∀ i, (optionFactors D₀ E i).filtration.realification.PolynomialOrbit w)
    (h : ∀ i, (optionFactors Q₀ E i).filtration.realification.PolynomialOrbit w)
    (hnone : VectorPolynomial.map
      ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) (g none).log =
        (h none).log)
    (hsome : ∀ i, (g (some i)).log = (h (some i)).log) :
    VectorPolynomial.map
      ((realificationLieHom (optionMarkedLieMap φ)).toLinearMap.restrictScalars ℚ)
      (piRealOrbit (fun i => (optionFactors D₀ E i).filtration) g).log =
        (piRealOrbit (fun i => (optionFactors Q₀ E i).filtration) h).log := by
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [coefficients_map]
  apply ((Pi.basis (fun i => (optionFactors Q₀ E i).basis)).baseChange ℝ).repr.injective
  ext ⟨i, k⟩
  rw [realification_pi_basis_repr, realification_pi_basis_repr]
  change ((optionFactors Q₀ E i).basis.baseChange ℝ).repr
    (realificationLieHom (liePiEval i)
      (realificationLieHom (optionMarkedLieMap φ)
        (coefficients (piRealOrbit (fun i => (optionFactors D₀ E i).filtration) g).log α))) k =
    ((optionFactors Q₀ E i).basis.baseChange ℝ).repr
      (realificationLieHom (liePiEval i)
        (coefficients (piRealOrbit (fun i => (optionFactors Q₀ E i).filtration) h).log α)) k
  rw [piRealOrbit_coefficient]
  cases i with
  | none =>
    rw [realification_optionMarkedLieMap_none, piRealOrbit_coefficient]
    have hα := congrArg (fun q => coefficients q α) hnone
    erw [coefficients_map] at hα
    exact congrArg (fun x => (Q₀.basis.baseChange ℝ).repr x k) hα
  | some i =>
    rw [realification_optionMarkedLieMap_some, piRealOrbit_coefficient]
    exact congrArg (fun q => ((E i).basis.baseChange ℝ).repr (coefficients q α) k)
      (hsome i)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v

namespace Erdos3

variable {J : Type v} {L Y : Type u} {M : J → Type u}
    [LieRing L] [LieAlgebra ℚ L] [LieRing Y] [LieAlgebra ℚ Y]
    [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)]

theorem optionMarkedLieMap_surjective (φ : L →ₗ⁅ℚ⁆ Y)
    (hφ : Function.Surjective φ) :
    Function.Surjective (optionMarkedLieMap (L := M) φ) := by
  intro y
  obtain ⟨x, hx⟩ := hφ (y none)
  let z : ∀ i : Option J, optionLieSpace L M i
    | none => x
    | some j => y (some j)
  refine ⟨z, ?_⟩
  funext i
  cases i with
  | none => exact hx
  | some j => rfl

theorem quotientInducedMark_surjective (ideal : LieIdeal ℚ L)
    (φ : L →ₗ⁅ℚ⁆ Y) (hker : ∀ x ∈ ideal, φ x = 0)
    (hφ : Function.Surjective φ) :
    Function.Surjective (quotientInducedMark ideal φ hker) := by
  intro y
  obtain ⟨x, hx⟩ := hφ y
  exact ⟨lieQuotientMap ideal x, (quotientInducedMark_mk ideal φ hker x).trans hx⟩

theorem optionQuotientMarkedLieMap_surjective (ideal : LieIdeal ℚ L)
    (φ : L →ₗ⁅ℚ⁆ Y) (hker : ∀ x ∈ ideal, φ x = 0)
    (hφ : Function.Surjective φ) :
    Function.Surjective (optionMarkedLieMap (L := M) (quotientInducedMark ideal φ hker)) :=
  optionMarkedLieMap_surjective _ (quotientInducedMark_surjective ideal φ hker hφ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealProductInclusion
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

theorem productProjection_joint_injective :
    Function.Injective (fun x : (pi D).Space => fun i => productProjection D i x) := by
  intro x y h
  induction x, y using Quotient.inductionOn₂ with
  | h x y =>
    apply QuotientGroup.eq.mpr
    change x⁻¹ * y ∈ (piBCHSubgroup (fun i => (D i).filtration) (fun i => (D i).lattice)).map realificationHom
    rw [realBCHPiEquiv_mem_lattice]
    intro i
    have hi := congrFun h i
    have hmem := QuotientGroup.eq.mp hi
    change productProjectionHom D i (x⁻¹ * y) ∈ (D i).realLattice
    simpa only [map_mul, map_inv] using hmem

theorem productProjection_joint_surjective :
    Function.Surjective (fun x : (pi D).Space => fun i => productProjection D i x) := by
  intro y
  let F := fun i => (D i).filtration
  let g := (realBCHPiEquiv F).symm (fun i => (y i).out)
  refine ⟨QuotientGroup.mk g, ?_⟩
  funext i
  change QuotientGroup.mk (realBCHPiEquiv F g i) = y i
  rw [show realBCHPiEquiv F g = (fun i => (y i).out) from (realBCHPiEquiv F).apply_symm_apply _]
  exact Quotient.out_eq (y i)

noncomputable def productSpaceEquiv : (pi D).Space ≃ (∀ i, (D i).Space) :=
  Equiv.ofBijective (fun x i => productProjection D i x)
    ⟨productProjection_joint_injective D, productProjection_joint_surjective D⟩

@[simp] theorem productSpaceEquiv_apply (x : (pi D).Space) (i : ι) :
    productSpaceEquiv D x i = productProjection D i x := rfl

@[simp] theorem productSpaceEquiv_mk (g : (pi D).RealGroup) (i : ι) :
    productSpaceEquiv D (QuotientGroup.mk g) i = QuotientGroup.mk (productProjectionHom D i g) := rfl

theorem productSpaceEquiv_symm_mk (g : ∀ i, (D i).RealGroup) :
    (productSpaceEquiv D).symm (fun i => QuotientGroup.mk (g i)) =
      QuotientGroup.mk ((realBCHPiEquiv (fun i => (D i).filtration)).symm g) := by
  apply (productSpaceEquiv D).injective
  rw [Equiv.apply_symm_apply]
  funext i
  change QuotientGroup.mk (g i) = QuotientGroup.mk
    (realBCHPiEquiv (fun i => (D i).filtration)
      ((realBCHPiEquiv (fun i => (D i).filtration)).symm g) i)
  rw [MulEquiv.apply_symm_apply]

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]

theorem realification_piRight_symm_single (i : ι) (x : ℝ ⊗[ℚ] L i) :
    (TensorProduct.piRight ℚ ℝ ℝ L).symm (Pi.single i x) =
      realificationLieHom (liePiSingle i) x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    rw [TensorProduct.piRight_symm_single]
    rfl
  | add x y hx hy => simp only [Pi.single_add, map_add, hx, hy]

namespace RationalFilteredNilmanifold

variable {s : ℕ} {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

noncomputable def productInclusionHom (i : ι) : (D i).RealGroup →* (pi D).RealGroup :=
  realificationMap (hnil := (D i).filtration.lowerCentralSeries_eq_bot)
    (hM := (pi D).filtration.lowerCentralSeries_eq_bot) (liePiSingle i)

theorem realBCHPiEquiv_symm_single (i : ι) (g : (D i).RealGroup) :
    (realBCHPiEquiv (fun i => (D i).filtration)).symm (Pi.mulSingle i g) = productInclusionHom D i g := by
  apply NilpotentLieBCHGroup.ext
  change (TensorProduct.piRight ℚ ℝ ℝ L).symm
    (fun j => ((Pi.mulSingle i g : ∀ j, (D j).RealGroup) j).coord) =
    realificationLieHom (liePiSingle i) g.coord
  have h : (fun j => ((Pi.mulSingle i g : ∀ j, (D j).RealGroup) j).coord) = Pi.single i g.coord := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Pi.mulSingle_eq_same, Pi.single_eq_same]
    · simp only [Pi.mulSingle_eq_of_ne hji, Pi.single_eq_of_ne hji, coord_one]
  rw [h, realification_piRight_symm_single]

theorem productInclusion_matrix_height (i : ι) (j : Fin (d i))
    (k : Fin (Fintype.card (Σ i, Fin (d i)))) :
    RationalHeightLE ((pi D).basis.repr (liePiSingle i ((D i).basis j)) k) 1 := by
  change RationalHeightLE ((pi D).basis.repr (Pi.single i ((D i).basis j)) k) 1
  rw [productFinBasis_repr]
  generalize hz : (Fintype.equivFin (Σ i, Fin (d i))).symm k = z
  rcases z with ⟨a, l⟩
  by_cases hai : a = i
  · subst a
    rw [Pi.single_eq_same, Module.Basis.repr_self]
    by_cases hjl : j = l <;> simp [hjl, RationalHeightLE]
  · rw [Pi.single_eq_of_ne hai, map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero le_rfl

theorem productSpaceEquiv_symm_update_mk (g : ∀ i, (D i).RealGroup) (i : ι) (a : (D i).RealGroup) :
    (productSpaceEquiv D).symm (Function.update (fun j => QuotientGroup.mk (g j)) i (QuotientGroup.mk a)) =
      QuotientGroup.mk ((realBCHPiEquiv (fun j => (D j).filtration)).symm (Function.update g i a)) := by
  have h : Function.update (fun j => (QuotientGroup.mk (g j) : (D j).Space)) i (QuotientGroup.mk a) =
      (fun j => QuotientGroup.mk (Function.update g i a j)) := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hji]
  rw [h, productSpaceEquiv_symm_mk]

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquareRationalModel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def squareFinBasis (b : Basis ι ℚ L) (w : ι → ℕ)
    (h : F.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i})) :
    Basis (Fin (Fintype.card (ι ⊕ {i // 2 ≤ w i}))) ℚ F.squareLieSubalgebra :=
  (F.adaptedSquareBasis b w h).reindex (Fintype.equivFin _)

noncomputable def squareFinWeight (w : ι → ℕ) :
    Fin (Fintype.card (ι ⊕ {i // 2 ≤ w i})) → ℕ :=
  fun i => squareBasisWeight w ((Fintype.equivFin _).symm i)

theorem squareFinBasis_layers (b : Basis ι ℚ L) (w : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i})) (j : ℕ) :
    F.squareFiltration.layer j = Submodule.span ℚ
      (F.squareFinBasis b w (hlayers 2) '' {i | j ≤ squareFinWeight w i}) := by
  rw [F.adaptedSquareBasis_layers b w hlayers j]
  exact (basis_reindex_span_weights _ _ _ _).symm

theorem exists_square_rational_model (b : Basis ι ℚ L) (w : ι → ℕ)
    (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
    (Γ : Subgroup F.Group) {l H : ℕ} (hl : 0 < l) (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid l)
    {p : ℝ} (hp : 0 ≤ p) (hd : 2 * (Fintype.card ι : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ (N : ℕ) (hN : 0 < N)
      (hinner : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (F.squareFinBasis b w (hlayers 2)) (F.squareLattice Γ))
      (houter : bchSubgroupCoordinates (F.squareFinBasis b w (hlayers 2))
        (F.squareLattice Γ) ⊆ denominatorGrid N),
      (F.squareFiltration.ofAdaptedBasis (F.squareFinBasis b w (hlayers 2))
        (squareFinWeight w) (F.squareFinBasis_layers b w hlayers)
        (F.squareLattice Γ) N hN hinner houter).GeometryComplexityLE ((p + 2) ^ 11) := by
  obtain ⟨N, hN, hNp, hinner, houter⟩ :=
    F.exists_adaptedSquareBasis_grid b w (hlayers 2) Γ hl hin hout hp hd hlp
  have hin' := bchSubgroup_inner_grid_reindex _ (Fintype.equivFin _) _ hinner
  have hout' := bchSubgroup_outer_grid_reindex _ (Fintype.equivFin _) _ houter
  refine ⟨N, hN, hin', hout', ?_⟩
  apply F.squareFiltration.ofAdaptedBasis_geometry _ _ _ _ _ _ hin' hout' (by positivity)
  · exact ((Nat.cast_le.mpr (card_squareBasis_index_le w)).trans (by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hd)).trans
        (le_power_budget hp (by decide : 1 ≤ 11))
  · exact hNp.trans (Real.exp_le_exp.mpr
      (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by decide : 9 ≤ 11)))
  · intro i j k
    change rationalLogHeight
      (lieStructureConstants (F.squareFinBasis b w (hlayers 2)) i j k) ≤ (p + 2) ^ 11
    rw [squareFinBasis, lieStructureConstants_reindex]
    exact F.adaptedSquareBasis_structure_bound b w (hlayers 2) hH hc hp hd hHp _ _ _

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeEquivalenceTransitivity
noncomputable section
namespace OAI

section

universe u

namespace Erdos3

open scoped TensorProduct

def BoolLieFamily (L₁ L₂ : Type u) : Bool → Type u
  | false => L₂
  | true => L₁

namespace BoolLieFamily

variable {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra ℚ L₁]
    [LieRing L₂] [LieAlgebra ℚ L₂]

instance instLieRing (b : Bool) : LieRing (BoolLieFamily L₁ L₂ b) := by
  cases b
  · exact (inferInstance : LieRing L₂)
  · exact (inferInstance : LieRing L₁)

instance instLieAlgebra (b : Bool) : LieAlgebra ℚ (BoolLieFamily L₁ L₂ b) := by
  cases b
  · exact (inferInstance : LieAlgebra ℚ L₂)
  · exact (inferInstance : LieAlgebra ℚ L₁)

variable [TopologicalSpace (ℝ ⊗[ℚ] L₁)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₁)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₁)] [T2Space (ℝ ⊗[ℚ] L₁)]
    [TopologicalSpace (ℝ ⊗[ℚ] L₂)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₂)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₂)] [T2Space (ℝ ⊗[ℚ] L₂)]

instance instTopologicalSpace (b : Bool) :
    TopologicalSpace (ℝ ⊗[ℚ] BoolLieFamily L₁ L₂ b) := by
  cases b
  · exact (inferInstance : TopologicalSpace (ℝ ⊗[ℚ] L₂))
  · exact (inferInstance : TopologicalSpace (ℝ ⊗[ℚ] L₁))

instance instIsTopologicalAddGroup (b : Bool) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] BoolLieFamily L₁ L₂ b) := by
  cases b
  · exact (inferInstance : IsTopologicalAddGroup (ℝ ⊗[ℚ] L₂))
  · exact (inferInstance : IsTopologicalAddGroup (ℝ ⊗[ℚ] L₁))

instance instContinuousSMul (b : Bool) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] BoolLieFamily L₁ L₂ b) := by
  cases b
  · exact (inferInstance : ContinuousSMul ℝ (ℝ ⊗[ℚ] L₂))
  · exact (inferInstance : ContinuousSMul ℝ (ℝ ⊗[ℚ] L₁))

instance instT2Space (b : Bool) : T2Space (ℝ ⊗[ℚ] BoolLieFamily L₁ L₂ b) := by
  cases b
  · exact (inferInstance : T2Space (ℝ ⊗[ℚ] L₂))
  · exact (inferInstance : T2Space (ℝ ⊗[ℚ] L₁))

end BoolLieFamily
end Erdos3

end

section

namespace Erdos3.NativeNilsequenceExpansion

open scoped TensorProduct BigOperators

attribute [local instance] NativeNilsequenceExpansion.lie NativeNilsequenceExpansion.algebra
  NativeNilsequenceExpansion.topology NativeNilsequenceExpansion.topologicalAdd
  NativeNilsequenceExpansion.continuousSMul NativeNilsequenceExpansion.hausdorff

noncomputable def ofFamily {I : Type*} [Fintype I] {L : I → Type}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s N : ℕ} [NeZero N] {d : I → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (T : ∀ i, (D i).Niltest (fun _ : Unit => 1)) (c : I → ℂ)
    {p : ℝ} {f : ZMod N → ℂ} (hcard : (Fintype.card I : ℝ) ≤ Real.exp p)
    (hT : ∀ i, (T i).ComplexityLE p) (hc : (∑ i, ‖c i‖) ≤ Real.exp p)
    (hf : ∀ x, f x = ∑ i, c i * (T i).evalCyclic N (fun _ => x)) :
    NativeNilsequenceExpansion s N p f := by
  let e := (Fintype.equivFin I).symm
  exact {
    count := Fintype.card I
    count_bound := hcard
    L := fun i => L (e i)
    dim := fun i => d (e i)
    model := fun i => D (e i)
    test := fun i => T (e i)
    complexity := fun i => hT (e i)
    coefficient := fun i => c (e i)
    cost := (e.sum_comp (fun i => ‖c i‖)).le.trans hc
    eval := fun x => (hf x).trans (e.sum_comp
      (fun i => c i * (T i).evalCyclic N (fun _ => x))).symm
  }

noncomputable def weightedSum {I : Type*} [Fintype I] {s N : ℕ} [NeZero N]
    {p q : ℝ} {f : I → ZMod N → ℂ} (E : ∀ i, NativeNilsequenceExpansion s N p (f i))
    (c : I → ℂ) (hq : 0 ≤ q) (hcard : (Fintype.card I : ℝ) ≤ Real.exp q)
    (hc : (∑ i, ‖c i‖) ≤ Real.exp q) :
    NativeNilsequenceExpansion s N (p + q) (fun x => ∑ i, c i * f i x) := by
  classical
  let A := Σ i, Fin (E i).count
  refine ofFamily (I := A) (fun a => (E a.1).model a.2)
    (fun a => (E a.1).test a.2) (fun a => c a.1 * (E a.1).coefficient a.2) ?_
    (fun a => ((E a.1).complexity a.2).mono (by linarith)) ?_ ?_
  · change (Fintype.card (Σ i, Fin (E i).count) : ℝ) ≤ _
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _ : I, Real.exp p := Finset.sum_le_sum (fun i _ => by
        simpa only [Fintype.card_fin] using (E i).count_bound)
      _ = (Fintype.card I : ℝ) * Real.exp p := by simp
      _ ≤ Real.exp q * Real.exp p := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = Real.exp (p + q) := by rw [← Real.exp_add, add_comm]
  · exact (sum_pair_coefficient_norms_le c (fun i => (E i).coefficient)
      (Real.exp_nonneg p) hc (fun i => (E i).cost)).trans_eq
      (by rw [← Real.exp_add, add_comm])
  · intro x
    change (∑ i, c i * f i x) = ∑ a : Sigma (fun i => Fin (E i).count), _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [(E i).eval x, Finset.mul_sum]
    simp only [mul_assoc]

end Erdos3.NativeNilsequenceExpansion

end

section

namespace Erdos3.NativeVectorEquivalence

variable {J K : Type*} [Fintype J] [Fintype K] {s N : ℕ} [NeZero N] {p q : ℝ}
  {chi : J → ZMod N → ℂ} {chi' : K → ZMod N → ℂ}

theorem mono (E : NativeVectorEquivalence s N p chi chi') (hpq : p ≤ q) :
    NativeVectorEquivalence s N q chi chi' where
  left_dimension := E.left_dimension.trans (Real.exp_le_exp.mpr hpq)
  right_dimension := E.right_dimension.trans (Real.exp_le_exp.mpr hpq)
  expansion j k := by
    obtain ⟨R⟩ := E.expansion j k
    exact ⟨R.mono hpq⟩

theorem symm (E : NativeVectorEquivalence s N p chi chi') :
    NativeVectorEquivalence s N p chi' chi where
  left_dimension := E.right_dimension
  right_dimension := E.left_dimension
  expansion k j := by
    obtain ⟨R⟩ := E.expansion j k
    have h : Nonempty (NativeNilsequenceExpansion s N p
        (fun x => star (chi j x * star (chi' k x)))) := ⟨R.conjugate⟩
    simpa only [star_mul, star_star, mul_comm] using h

theorem conjugate (E : NativeVectorEquivalence s N p chi chi') :
    NativeVectorEquivalence s N p (fun j x => star (chi j x)) (fun k x => star (chi' k x)) where
  left_dimension := E.left_dimension
  right_dimension := E.right_dimension
  expansion j k := by
    obtain ⟨R⟩ := E.expansion j k
    have h : Nonempty (NativeNilsequenceExpansion s N p
        (fun x => star (chi j x * star (chi' k x)))) := ⟨R.conjugate⟩
    simpa only [star_mul, star_star, mul_comm] using h

end Erdos3.NativeVectorEquivalence

end

section

namespace Erdos3.NativeNilsequenceExpansion

open scoped TensorProduct BigOperators

attribute [local instance] NativeNilsequenceExpansion.lie NativeNilsequenceExpansion.algebra
  NativeNilsequenceExpansion.topology NativeNilsequenceExpansion.topologicalAdd
  NativeNilsequenceExpansion.continuousSMul NativeNilsequenceExpansion.hausdorff

noncomputable def ofProduct {L M : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
    {s d e N : ℕ} [NeZero N] {p : ℝ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    (T : D.Niltest (fun _ : Unit => 1)) (U : E.Niltest (fun _ : Unit => 1))
    (hp : 2 ≤ p) (hT : T.ComplexityLE p) (hU : U.ComplexityLE p) :
    NativeNilsequenceExpansion s N (productNiltestBudget p)
      (fun x => T.evalCyclic N (fun _ => x) * U.evalCyclic N (fun _ => x)) := by
  have hp0 : 0 ≤ p := by linarith
  let K : Bool → Type := BoolLieFamily L M
  let dims : Bool → ℕ := fun b => Bool.rec e d b
  let models : ∀ b, RationalFilteredNilmanifold (K b) s (dims b) := fun b => by
    cases b
    · exact E
    · exact D
  let tests : ∀ b, (models b).Niltest (fun _ : Unit => 1) := fun b => by
    cases b
    · exact U
    · exact T
  have htests : ∀ b, (tests b).ComplexityLE p := by
    intro b
    cases b
    · exact hU
    · exact hT
  have hcard : (Fintype.card Bool : ℝ) ≤ p := by
    simpa only [Fintype.card_bool, Nat.cast_ofNat] using hp
  let : FiniteDimensional ℚ (∀ b, K b) :=
    (RationalFilteredNilmanifold.productFinBasis models).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ b, K b))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ b, K b)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ b, K b)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis models)
  let S := RationalFilteredNilmanifold.piNiltest models tests hp0 hcard htests
  have heval (x : ZMod N) : S.evalCyclic N (fun _ => x) =
      T.evalCyclic N (fun _ => x) * U.evalCyclic N (fun _ => x) := by
    change (RationalFilteredNilmanifold.piNiltest models tests hp0 hcard htests).eval
      (fun _ : Unit => (x.val : ℤ)) = _
    rw [RationalFilteredNilmanifold.piNiltest_eval, Fintype.prod_bool]
    rfl
  have hB : 1 ≤ Real.exp (productNiltestBudget p) :=
    Real.one_le_exp_iff.mpr ((sq_nonneg (p + 2)).trans (productNiltestBudget_geometry hp0))
  refine ofFamily (I := Unit) (fun _ => RationalFilteredNilmanifold.pi models)
    (fun _ => S) (fun _ => 1) (by simpa using hB)
    (fun _ => RationalFilteredNilmanifold.piNiltest_complexity models tests hp0 hcard htests)
    (by simpa using hB) ?_
  intro x
  simpa only [one_mul, Fintype.sum_unique] using (heval x).symm

noncomputable def mul {s N : ℕ} [NeZero N] {p : ℝ} {f g : ZMod N → ℂ}
    (E : NativeNilsequenceExpansion s N p f) (F : NativeNilsequenceExpansion s N p g)
    (hp : 2 ≤ p) :
    NativeNilsequenceExpansion s N (productNiltestBudget p + 2 * p) (fun x => f x * g x) := by
  let c : Fin E.count × Fin F.count → ℂ := fun ij => E.coefficient ij.1 * F.coefficient ij.2
  let v : Fin E.count × Fin F.count → ZMod N → ℂ := fun ij x =>
    (E.test ij.1).evalCyclic N (fun _ => x) * (F.test ij.2).evalCyclic N (fun _ => x)
  let R : ∀ ij, NativeNilsequenceExpansion s N (productNiltestBudget p) (v ij) :=
    fun ij => ofProduct (E.model ij.1) (F.model ij.2) (E.test ij.1) (F.test ij.2)
      hp (E.complexity ij.1) (F.complexity ij.2)
  have hexp : Real.exp p * Real.exp p = Real.exp (2 * p) := by
    rw [← Real.exp_add, two_mul]
  have hcard : (Fintype.card (Fin E.count × Fin F.count) : ℝ) ≤ Real.exp (2 * p) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul E.count_bound F.count_bound (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq hexp
  have hc : (∑ ij, ‖c ij‖) ≤ Real.exp (2 * p) := by
    calc
      _ = (∑ i, ‖E.coefficient i‖) * (∑ j, ‖F.coefficient j‖) := by
        simp only [c, norm_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ ≤ Real.exp p * Real.exp p :=
        mul_le_mul E.cost F.cost (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Real.exp_nonneg _)
      _ = _ := hexp
  have heq : (fun x => ∑ ij, c ij * v ij x) = (fun x => f x * g x) := by
    funext x
    rw [E.eval x, F.eval x]
    simp only [c, v, Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact heq ▸ weightedSum R c (by linarith) hcard hc

end Erdos3.NativeNilsequenceExpansion

end

section

namespace Erdos3.NativeVectorEquivalence

open scoped BigOperators

theorem trans {J K M : Type*} [Fintype J] [Fintype K] [Fintype M]
    {s N : ℕ} [NeZero N] {p : ℝ}
    {chi : J → ZMod N → ℂ} {eta : K → ZMod N → ℂ} {psi : M → ZMod N → ℂ}
    (E : NativeVectorEquivalence s N p chi eta) (F : NativeVectorEquivalence s N p eta psi)
    (hunit : ∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1) (hp : 2 ≤ p) :
    NativeVectorEquivalence s N (productNiltestBudget p + 2 * p + p) chi psi := by
  classical
  have hp0 : 0 ≤ p := by linarith
  have hB : 0 ≤ productNiltestBudget p :=
    (sq_nonneg (p + 2)).trans (productNiltestBudget_geometry hp0)
  have hpq : p ≤ productNiltestBudget p + 2 * p + p := by linarith
  refine {
    left_dimension := E.left_dimension.trans (Real.exp_le_exp.mpr hpq)
    right_dimension := F.right_dimension.trans (Real.exp_le_exp.mpr hpq)
    expansion := ?_
  }
  intro j l
  let A : ∀ k, NativeNilsequenceExpansion s N p (fun x => chi j x * star (eta k x)) :=
    fun k => Classical.choice (E.expansion j k)
  let B : ∀ k, NativeNilsequenceExpansion s N p (fun x => eta k x * star (psi l x)) :=
    fun k => Classical.choice (F.expansion k l)
  let R := fun k => (A k).mul (B k) hp
  have hc : (∑ _ : K, ‖(1 : ℂ)‖) ≤ Real.exp p := by
    simpa only [norm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      using E.right_dimension
  let S := NativeNilsequenceExpansion.weightedSum R (fun _ => 1) hp0 E.right_dimension hc
  have heq : (fun x => ∑ k, (1 : ℂ) *
      ((chi j x * star (eta k x)) * (eta k x * star (psi l x)))) =
      (fun x => chi j x * star (psi l x)) := by
    funext x
    calc
      _ = ∑ k, ((chi j x * star (psi l x)) * star (eta k x)) * eta k x := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := (complex_unit_vector_resolution (fun k => eta k x) (hunit x) _).symm
  exact ⟨heq ▸ S⟩

theorem exists_trans_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {J K M : Type*} [Fintype J] [Fintype K] [Fintype M]
      {s N : ℕ} [NeZero N] {p : ℝ}
      {chi : J → ZMod N → ℂ} {eta : K → ZMod N → ℂ} {psi : M → ZMod N → ℂ},
      0 ≤ p → NativeVectorEquivalence s N p chi eta → NativeVectorEquivalence s N p eta psi →
      (∀ x, ∑ k, ‖eta k x‖ ^ 2 = 1) → NativeVectorEquivalence s N ((p + C) ^ C) chi psi := by
  let Y : Polynomial ℕ := Polynomial.X + 2
  let P := (Y + 2) ^ 2 + Y + (Y + (Y ^ 2 + Y + 3) ^ 2) + Y ^ 2 + 4 + 2 * Y + Y
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro J K M _ _ _ s N _ p chi eta psi hp E F hunit
  have hpq : p ≤ p + 2 := by linarith
  have hbudget : productNiltestBudget (p + 2) + 2 * (p + 2) + (p + 2) ≤ (p + C) ^ C := by
    simpa [P, Y, Polynomial.eval₂_pow, productNiltestBudget, productObservableLipBudget]
      using hbound p hp
  exact ((E.mono hpq).trans (F.mono hpq) hunit (by linarith)).mono hbudget

end Erdos3.NativeVectorEquivalence

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeProductOrbitMetric
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def productMetricBound (d : ι → ℕ) : ℝ≥0 :=
  ∑ i, coordinateLipschitzBound (Fintype.card (Σ i, Fin (d i))) (d i) 1

variable {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
  {s : ℕ} {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]

theorem productInclusionHom_lipschitz (i : ι) :
    letI := rightMetricSpace (hnil := (D i).filtration.realification.lowerCentralSeries_eq_bot)
      ((D i).basis.baseChange ℝ)
    letI := rightMetricSpace (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
      ((pi D).basis.baseChange ℝ)
    LipschitzWith (coordinateLipschitzBound (Fintype.card (Σ i, Fin (d i))) (d i) 1)
      (productInclusionHom D i) := by
  unfold productInclusionHom
  simpa only [Fintype.card_fin, Nat.cast_one] using
    (lipschitz_realificationMap (hnil := (D i).filtration.lowerCentralSeries_eq_bot)
      (hM := (pi D).filtration.lowerCentralSeries_eq_bot)
      (D i).basis (pi D).basis (liePiSingle i) 1 (fun k j => productInclusion_matrix_height D i j k))

theorem productSpaceEquiv_symm_coordinate_lipschitz (i : ι) (y : ∀ j, (D j).Space) :
    letI := (D i).metricSpace
    letI := (pi D).metricSpace
    LipschitzWith (coordinateLipschitzBound (Fintype.card (Σ j, Fin (d j))) (d i) 1)
      (fun a => (productSpaceEquiv D).symm (Function.update y i a)) := by
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] L i) := ((D i).basis.baseChange ℝ).finiteDimensional_of_finite
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] (∀ j, L j)) := ((pi D).basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := (D i).filtration.realification.lowerCentralSeries_eq_bot)
    ((D i).basis.baseChange ℝ)
  let := rightMetricSpace (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
    ((pi D).basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := (D i).filtration.realification.lowerCentralSeries_eq_bot)
    ((D i).basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
    ((pi D).basis.baseChange ℝ)
  let := (pi D).metricSpace
  let g : ∀ j, (D j).RealGroup := fun j => (y j).out
  let e := realBCHPiEquiv (fun j => (D j).filtration)
  let u : (pi D).RealGroup := e.symm (Function.update g i 1)
  have hbase : (fun j => (QuotientGroup.mk (g j) : (D j).Space)) = y :=
    funext (fun j => Quotient.out_eq (y j))
  have heval (a : (D i).RealGroup) :
      (productSpaceEquiv D).symm (Function.update y i (QuotientGroup.mk a)) =
        QuotientGroup.mk (productInclusionHom D i a * u) := by
    rw [← hbase, productSpaceEquiv_symm_update_mk]
    have hup : Function.update g i a = Pi.mulSingle i a * Function.update g i 1 := by
      funext j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self, Pi.mul_apply, Pi.mulSingle_eq_same, mul_one]
      · simp only [Function.update_of_ne hji, Pi.mul_apply, Pi.mulSingle_eq_of_ne hji, one_mul]
    rw [hup, map_mul, realBCHPiEquiv_symm_single]
  have hm : LipschitzWith 1 (QuotientGroup.mk : (pi D).RealGroup → (pi D).Space) :=
    quotientMetricSpace_lipschitz_mk ((pi D).basis.baseChange ℝ) (pi D).realLattice
      (pi D).realLattice_closed_discrete.1
  have hf := hm.comp ((isometry_mul_right u).lipschitzWith.comp (productInclusionHom_lipschitz D i))
  have hf' : LipschitzWith (coordinateLipschitzBound (Fintype.card (Σ j, Fin (d j))) (d i) 1)
      (fun a : (D i).RealGroup => (productSpaceEquiv D).symm (Function.update y i (QuotientGroup.mk a))) := by
    simpa only [Function.comp_def, one_mul, heval] using hf
  exact rightCosetMetricSpace_lipschitz_lift (D i).realLattice (D i).realLattice_closed_discrete.1 _ hf'

theorem productSpaceEquiv_symm_lipschitz :
    letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
    letI := (pi D).metricSpace
    LipschitzWith (productMetricBound d) (productSpaceEquiv D).symm := by
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  exact lipschitzWith_of_coordinatewise _ _ (fun i y => productSpaceEquiv_symm_coordinate_lipschitz D i y)

theorem productSpaceEquiv_lipschitz :
    letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
    letI := (pi D).metricSpace
    LipschitzWith (productMetricBound d) (productSpaceEquiv D) := by
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg (productMetricBound d).coe_nonneg dist_nonneg)).mpr
  intro i
  have hc : coordinateLipschitzBound (d i) (Fintype.card (Σ j, Fin (d j))) 1 ≤ productMetricBound d := by
    have heq : coordinateLipschitzBound (d i) (Fintype.card (Σ j, Fin (d j))) 1 =
        coordinateLipschitzBound (Fintype.card (Σ j, Fin (d j))) (d i) 1 := by
      unfold coordinateLipschitzBound
      congr 1
      ring
    rw [heq]
    unfold productMetricBound
    exact Finset.single_le_sum
      (f := fun j : ι => coordinateLipschitzBound (Fintype.card (Σ k, Fin (d k))) (d j) 1)
      (s := Finset.univ) (fun _ _ => zero_le) (Finset.mem_univ i)
  exact ((productProjection_lipschitz D i).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (show (coordinateLipschitzBound (d i) (Fintype.card (Σ j, Fin (d j))) 1 : ℝ) ≤
      productMetricBound d from hc) dist_nonneg)

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.RationalFilteredNilmanifold

open scoped NNReal BigOperators

theorem productMetricBound_le {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hd : ∀ i, (d i : ℝ) ≤ p) :
    (productMetricBound d : ℝ) ≤ 2 * p * (p ^ 2 + p + 1) := by
  have hdim : (Fintype.card (Σ i, Fin (d i)) : ℝ) ≤ p ^ 2 :=
    sigma_card_le_budget hp hι (fun i => by simpa only [Fintype.card_fin] using hd i)
  have hC (i : ι) : (coordinateLipschitzBound (Fintype.card (Σ j, Fin (d j))) (d i) 1 : ℝ) ≤
      2 * (p ^ 2 + p + 1) := by
    change ((Fintype.card (Σ j, Fin (d j)) : ℝ) + (d i : ℝ) + 1) * (1 + 1) ≤ _
    nlinarith [hd i]
  unfold productMetricBound
  rw [NNReal.coe_sum]
  calc
    _ ≤ ∑ _ : ι, 2 * (p ^ 2 + p + 1) := Finset.sum_le_sum (fun i _ => hC i)
    _ = (Fintype.card ι : ℝ) * (2 * (p ^ 2 + p + 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ p * (2 * (p ^ 2 + p + 1)) := mul_le_mul_of_nonneg_right hι (by positivity)
    _ = _ := by ring

theorem productMetricBound_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hd : ∀ i, (d i : ℝ) ≤ p) :
    (productMetricBound d : ℝ) ≤ Real.exp ((p + 4) ^ 4) := by
  have hpoly : 2 * p * (p ^ 2 + p + 1) ≤ (p + 4) ^ 4 := by
    nlinarith [sq_nonneg (p ^ 2), mul_nonneg hp (sq_nonneg p)]
  apply (productMetricBound_le d hp hι hd).trans
  exact hpoly.trans (by linarith [Real.add_one_le_exp ((p + 4) ^ 4)])

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
  {s : ℕ} {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]

theorem realBCHPiEquiv_symm_lipschitz :
    letI : ∀ i, MetricSpace (D i).RealGroup := fun i =>
      rightMetricSpace (hnil := (D i).filtration.realification.lowerCentralSeries_eq_bot)
        ((D i).basis.baseChange ℝ)
    letI := rightMetricSpace (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
      ((pi D).basis.baseChange ℝ)
    LipschitzWith (productMetricBound d) (realBCHPiEquiv (fun i => (D i).filtration)).symm := by
  let : ∀ i, MetricSpace (D i).RealGroup := fun i =>
    rightMetricSpace (hnil := (D i).filtration.realification.lowerCentralSeries_eq_bot)
      ((D i).basis.baseChange ℝ)
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] (∀ i, L i)) := ((pi D).basis.baseChange ℝ).finiteDimensional_of_finite
  let := rightMetricSpace (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
    ((pi D).basis.baseChange ℝ)
  let := rightMetricSpace_isIsometricSMul (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
    ((pi D).basis.baseChange ℝ)
  apply lipschitzWith_of_coordinatewise
  intro i y
  let e := realBCHPiEquiv (fun j => (D j).filtration)
  let u : (pi D).RealGroup := e.symm (Function.update y i 1)
  have heval (a : (D i).RealGroup) :
      e.symm (Function.update y i a) = productInclusionHom D i a * u := by
    have hup : Function.update y i a = Pi.mulSingle i a * Function.update y i 1 := by
      funext j
      by_cases hji : j = i
      · subst j
        simp only [Function.update_self, Pi.mul_apply, Pi.mulSingle_eq_same, mul_one]
      · simp only [Function.update_of_ne hji, Pi.mul_apply, Pi.mulSingle_eq_of_ne hji, one_mul]
    rw [hup, map_mul, realBCHPiEquiv_symm_single]
  have h := (isometry_mul_right u).lipschitzWith.comp (productInclusionHom_lipschitz D i)
  change LipschitzWith (coordinateLipschitzBound (Fintype.card (Σ j, Fin (d j))) (d i) 1)
    (fun a => e.symm (Function.update y i a))
  simpa only [Function.comp_def, heval, one_mul] using h

theorem native_product_group_dist_le (a b : (pi D).RealGroup) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ∀ i,
      letI := rightMetricSpace (hnil := (D i).filtration.realification.lowerCentralSeries_eq_bot)
        ((D i).basis.baseChange ℝ)
      dist (productProjectionHom D i a) (productProjectionHom D i b) ≤ ρ) :
    letI := rightMetricSpace (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
      ((pi D).basis.baseChange ℝ)
    dist a b ≤ (productMetricBound d : ℝ) * ρ := by
  let : ∀ i, MetricSpace (D i).RealGroup := fun i =>
    rightMetricSpace (hnil := (D i).filtration.realification.lowerCentralSeries_eq_bot)
      ((D i).basis.baseChange ℝ)
  let := rightMetricSpace (hnil := (pi D).filtration.realification.lowerCentralSeries_eq_bot)
    ((pi D).basis.baseChange ℝ)
  let e := realBCHPiEquiv (fun i => (D i).filtration)
  have hpi : dist (e a) (e b) ≤ ρ := (dist_pi_le_iff hρ).mpr h
  have hdist := (realBCHPiEquiv_symm_lipschitz D).dist_le_mul (e a) (e b)
  change dist (e.symm (e a)) (e.symm (e b)) ≤
    (productMetricBound d : ℝ) * dist (e a) (e b) at hdist
  simp only [MulEquiv.symm_apply_apply] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_left hpi (productMetricBound d).coe_nonneg)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {ι σ : Type*} [Fintype ι]
  {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
  {s : ℕ} {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
  {w : σ → ℕ} (g : ∀ i, (D i).filtration.realification.PolynomialOrbit w)
  (N : ℕ) [NeZero N]

theorem productProjection_cyclicOrbitPoint (x : σ → ZMod N) (i : ι) :
    productProjection D i ((pi D).cyclicOrbitPoint
      (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N x) =
        (D i).cyclicOrbitPoint (g i) N x :=
  congrArg (fun z : (D i).RealGroup => (QuotientGroup.mk z : (D i).Space))
    (NilpotentLieFiltration.piRealOrbit_eval (fun j => (D j).filtration) g
      (fun j => ((x j).val : ℤ)) i)

variable [DecidableEq ι]

theorem productSpaceEquiv_cyclicOrbitPoint (x : σ → ZMod N) :
    productSpaceEquiv D ((pi D).cyclicOrbitPoint
      (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N x) =
        fun i => (D i).cyclicOrbitPoint (g i) N x :=
  funext (productProjection_cyclicOrbitPoint D g N x)

variable [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
  [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
  [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]

theorem pi_cyclicOrbitPoint_dist_le (x y : σ → ZMod N) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
    letI := (pi D).metricSpace
    (∀ i, dist ((D i).cyclicOrbitPoint (g i) N x)
      ((D i).cyclicOrbitPoint (g i) N y) ≤ ρ) →
    dist ((pi D).cyclicOrbitPoint
      (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N x)
      ((pi D).cyclicOrbitPoint
        (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N y) ≤
          (productMetricBound d : ℝ) * ρ := by
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  intro hxy
  have hc : dist
      (productSpaceEquiv D ((pi D).cyclicOrbitPoint
        (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N x))
      (productSpaceEquiv D ((pi D).cyclicOrbitPoint
        (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N y)) ≤ ρ := by
    simp only [productSpaceEquiv_cyclicOrbitPoint]
    exact (dist_pi_le_iff hρ).mpr hxy
  have h := (productSpaceEquiv_symm_lipschitz D).dist_le_mul
    (productSpaceEquiv D ((pi D).cyclicOrbitPoint
      (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N x))
    (productSpaceEquiv D ((pi D).cyclicOrbitPoint
      (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N y))
  simp only [Equiv.symm_apply_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_left hc (productMetricBound d).coe_nonneg)

theorem pi_cyclicOrbitPoint_dist_le_exp (x y : σ → ZMod N) {p ρ : ℝ}
    (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p) (hd : ∀ i, (d i : ℝ) ≤ p) (hρ : 0 ≤ ρ) :
    letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
    letI := (pi D).metricSpace
    (∀ i, dist ((D i).cyclicOrbitPoint (g i) N x)
      ((D i).cyclicOrbitPoint (g i) N y) ≤ ρ) →
    dist ((pi D).cyclicOrbitPoint
      (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N x)
      ((pi D).cyclicOrbitPoint
        (NilpotentLieFiltration.piRealOrbit (fun j => (D j).filtration) g) N y) ≤
          Real.exp ((p + 4) ^ 4) * ρ := by
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  intro hxy
  exact (pi_cyclicOrbitPoint_dist_le D g N x y hρ hxy).trans
    (mul_le_mul_of_nonneg_right (productMetricBound_le_exp d hp hι hd) hρ)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NiltestComplement
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem realificationLieHom_id_apply {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (x : ℝ ⊗[ℚ] L) : realificationLieHom (LieHom.id : L →ₗ⁅ℚ⁆ L) x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

namespace RationalFilteredNilmanifold

open Module
open scoped NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (hst : s ≤ t)

noncomputable def raiseStepProjection : (D.raiseStep hst).Space → D.Space :=
  cosetMap (D.raiseStep hst).realLattice D.realLattice
    (NilpotentLieBCHGroup.realificationMap
      (hnil := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L))
    (NilpotentLieBCHGroup.realificationMap_subgroup (LieHom.id : L →ₗ⁅ℚ⁆ L)
      (D.raiseStep hst).lattice D.lattice (D.raiseStep_lattice_back hst))

theorem raiseStepProjection_mk (x : (D.raiseStep hst).RealGroup) :
    D.raiseStepProjection hst (QuotientGroup.mk x) =
      QuotientGroup.mk (NilpotentLieBCHGroup.realificationMap
        (hnil := (D.raiseStep hst).filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L) x) := rfl

section Metric

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem raiseStepProjection_lipschitz :
    let := (D.raiseStep hst).metricSpace
    let := D.metricSpace
    LipschitzWith (coordinateLipschitzBound d d 1) (D.raiseStepProjection hst) := by
  let := realificationQuotientMetricSpace (D.raiseStep hst).basis (D.raiseStep hst).lattice
    (D.raiseStep hst).grid (D.raiseStep hst).grid_pos (D.raiseStep hst).outer_grid
  let := realificationQuotientMetricSpace D.basis D.lattice D.grid D.grid_pos D.outer_grid
  have hentry (k i : Fin d) :
      RationalHeightLE (D.basis.repr ((LieHom.id : L →ₗ⁅ℚ⁆ L) ((D.raiseStep hst).basis i)) k) 1 := by
    change RationalHeightLE (D.basis.repr (D.basis i) k) 1
    rw [Basis.repr_self]
    by_cases h : i = k <;> simp [h, RationalHeightLE]
  have h := NilpotentLieBCHGroup.lipschitz_realificationMap_quotient
    (D.raiseStep hst).basis D.basis (LieHom.id : L →ₗ⁅ℚ⁆ L)
    (D.raiseStep hst).lattice D.lattice (D.raiseStep_lattice_back hst)
    (D.raiseStep hst).grid D.grid (D.raiseStep hst).grid_pos D.grid_pos
    (D.raiseStep hst).outer_grid D.outer_grid 1 hentry
  exact h.weaken (by simp only [Fintype.card_fin, Nat.cast_one, le_refl])

end Metric

noncomputable def raiseStepRealOrbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) :
    (D.raiseStep hst).filtration.realification.PolynomialOrbit w :=
  NilpotentLieFiltration.polynomialOrbitOfLog g.log g.adapted

theorem raiseStepRealOrbit_log {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) :
    (D.raiseStepRealOrbit hst g).log = g.log := rfl

theorem raiseStepProjection_orbit {σ : Type*} {w : σ → ℕ}
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    D.raiseStepProjection hst (QuotientGroup.mk
      ((D.raiseStep hst).filtration.realification.polynomialOrbitEval w x
        (D.raiseStepRealOrbit hst g))) =
      QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x g) := by
  rw [D.raiseStepProjection_mk]
  apply congrArg (QuotientGroup.mk : D.RealGroup → D.Space)
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (LieHom.id : L →ₗ⁅ℚ⁆ L)
    (VectorPolynomial.eval (fun i => (x i : ℚ)) g.log) =
      VectorPolynomial.eval (fun i => (x i : ℚ)) g.log
  exact realificationLieHom_id_apply _

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

def raisedNiltestBudget (p : ℝ) : ℝ := p + (p + 2) ^ 2 + 3

theorem le_raisedNiltestBudget (p : ℝ) : p ≤ raisedNiltestBudget p := by
  unfold raisedNiltestBudget
  nlinarith [sq_nonneg (p + 2)]

namespace RationalFilteredNilmanifold.Niltest

open scoped TensorProduct NNReal

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def raiseStep (T : D.Niltest w) (hst : s ≤ t) : (D.raiseStep hst).Niltest w where
  orbit := D.raiseStepRealOrbit hst T.orbit
  observable := fun z => T.observable (D.raiseStepProjection hst z)
  normBound := T.normBound
  lipBound := T.lipBound * coordinateLipschitzBound d d 1
  norm_le z := T.norm_le _
  lipschitz := by
    let := (D.raiseStep hst).metricSpace
    let := D.metricSpace
    exact T.lipschitz.comp (D.raiseStepProjection_lipschitz hst)

theorem raiseStep_eval (T : D.Niltest w) (hst : s ≤ t) (x : σ → ℤ) :
    (T.raiseStep hst).eval x = T.eval x := by
  change T.observable (D.raiseStepProjection hst (QuotientGroup.mk
    ((D.raiseStep hst).filtration.realification.polynomialOrbitEval w x
      (D.raiseStepRealOrbit hst T.orbit)))) = T.eval x
  rw [D.raiseStepProjection_orbit]
  rfl

theorem raiseStep_evalCyclic (T : D.Niltest w) (hst : s ≤ t)
    (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    (T.raiseStep hst).evalCyclic N x = T.evalCyclic N x :=
  T.raiseStep_eval hst _

theorem raiseStep_unit_interval (T : D.Niltest w) (hst : s ≤ t) (hT : T.UnitIntervalValued) :
    (T.raiseStep hst).UnitIntervalValued := fun z => hT (D.raiseStepProjection hst z)

theorem raiseStep_complexity (T : D.Niltest w) (hst : s ≤ t) {p : ℝ}
    (hp : 0 ≤ p) (hT : T.ComplexityLE p) :
    (T.raiseStep hst).ComplexityLE (raisedNiltestBudget p) := by
  refine ⟨GeometryComplexityLE.mono (D.raiseStep hst)
    (D.raiseStep_geometry hst hT.1) (le_raisedNiltestBudget p), ?_⟩
  have hraw := T.observable_budget hT
  have hn : (T.normBound : ℝ) ≤ Real.exp p := by linarith [T.lipBound.coe_nonneg]
  have hl : (T.lipBound : ℝ) ≤ Real.exp p := by linarith [T.normBound.coe_nonneg]
  have hK := coordinateLipschitzBound_le_exp d d 1 hp hT.1.1 hT.1.1
    (by simpa using Real.one_le_exp_iff.mpr hp)
  have hn' : (T.normBound : ℝ) ≤ Real.exp (p + (p + 2) ^ 2) :=
    hn.trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (p + 2)]))
  have hl' : (T.lipBound : ℝ) * (coordinateLipschitzBound d d 1 : ℝ) ≤
      Real.exp (p + (p + 2) ^ 2) := by
    rw [Real.exp_add]
    exact mul_le_mul hl hK (by positivity) (Real.exp_nonneg _)
  have hone : 1 ≤ Real.exp (p + (p + 2) ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
  have hfour : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hsum : 2 + (T.normBound : ℝ) +
      (T.lipBound : ℝ) * (coordinateLipschitzBound d d 1 : ℝ) ≤
        Real.exp (raisedNiltestBudget p) := by
    calc
      _ ≤ 4 * Real.exp (p + (p + 2) ^ 2) := by linarith
      _ ≤ Real.exp 3 * Real.exp (p + (p + 2) ^ 2) :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; unfold raisedNiltestBudget; ring
  change Real.log (2 + (T.normBound : ℝ) +
    (T.lipBound : ℝ) * (coordinateLipschitzBound d d 1 : ℝ)) ≤ raisedNiltestBudget p
  exact (Real.log_le_iff_le_exp (by positivity)).mpr hsum

end RationalFilteredNilmanifold.Niltest
end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem raiseStep_top_vertical (T : D.Niltest w) (hst : s < t)
    (z : (D.raiseStep hst.le).RealGroup)
    (hz : z ∈ (D.raiseStep hst.le).filtration.realification.subgroup t)
    (x : (D.raiseStep hst.le).Space) :
    (T.raiseStep hst.le).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (0 : L →ₗ[ℚ] ℚ) z.coord : ℝ) : CircleFourier.Circle) *
          (T.raiseStep hst.le).observable x := by
  have hz' : z = 1 := by
    apply NilpotentLieBCHGroup.ext
    change z.coord = 0
    change z.coord ∈ D.filtration.realification.layer t at hz
    simpa only [D.filtration.realification.layer_eq_bot_above_step hst,
      Submodule.mem_bot] using hz
  subst z
  simp

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t n : ℕ}

theorem raiseStep_top_subgroup_eq_bot (D : RationalFilteredNilmanifold L s n)
    (hst : s < t) :
    (D.raiseStep hst.le).filtration.realification.subgroup t = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro z hz
  change z = 1
  apply NilpotentLieBCHGroup.ext
  change z.coord = 0
  change z.coord ∈ D.filtration.realification.layer t at hz
  simpa only [D.filtration.realification.layer_eq_bot_above_step hst,
    Submodule.mem_bot] using hz

theorem raiseStep_observable_top_vertical (D : RationalFilteredNilmanifold L s n)
    (hst : s < t) (f : (D.raiseStep hst.le).Space → ℂ)
    (z : (D.raiseStep hst.le).RealGroup)
    (hz : z ∈ (D.raiseStep hst.le).filtration.realification.subgroup t)
    (x : (D.raiseStep hst.le).Space) :
    f (z • x) =
      CircleFourier.character
        ((realifyFunctional (0 : L →ₗ[ℚ] ℚ) z.coord : ℝ) : CircleFourier.Circle) * f x := by
  have hz' : z = 1 := by
    simpa only [raiseStep_top_subgroup_eq_bot D hst, Subgroup.mem_bot] using hz
  subst z
  simp

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

universe u

theorem cyclic_upperComparison_mul_niltest
    {degree low N : ℕ} [NeZero N] {P R error : ℝ}
    (f g : ZMod N → ℝ) (hcompare : CyclicNiltestUpperComparison.{u} degree N P error f g)
    (hlow : low ≤ degree) (hR : 0 ≤ R)
    (hBudget : productNiltestBudget (raisedNiltestBudget R) ≤ P)
    {L₁ : Type u} [lie₁ : LieRing L₁] [alg₁ : LieAlgebra ℚ L₁] {s₁ dim₁ : ℕ}
    [top₁ : TopologicalSpace (ℝ ⊗[ℚ] L₁)] [add₁ : IsTopologicalAddGroup (ℝ ⊗[ℚ] L₁)]
    [smul₁ : ContinuousSMul ℝ (ℝ ⊗[ℚ] L₁)] [t2₁ : T2Space (ℝ ⊗[ℚ] L₁)]
    (D₁ : RationalFilteredNilmanifold L₁ s₁ dim₁) (hs₁ : s₁ ≤ degree)
    (A : D₁.Niltest (fun _ : Unit => 1)) (hA : A.UnitIntervalValued) (hAc : A.ComplexityLE R) :
    CyclicNiltestUpperComparison.{u} low N R error
      (fun x => f x * (A.evalCyclic N (fun _ => x)).re)
      (fun x => g x * (A.evalCyclic N (fun _ => x)).re) := by
  intro L₂ lie₂ alg₂ s₂ dim₂ top₂ add₂ smul₂ t2₂ D₂ hs₂ T hT hTc
  let K : Bool → Type u := BoolLieFamily L₁ L₂
  let dims : Bool → ℕ := fun b => Bool.rec dim₂ dim₁ b
  let D : ∀ b, RationalFilteredNilmanifold (K b) degree (dims b) := fun b => by
    cases b
    · exact D₂.raiseStep (hs₂.trans hlow)
    · exact D₁.raiseStep hs₁
  let U : ∀ b, (D b).Niltest (fun _ : Unit => 1) := fun b => by
    cases b
    · exact T.raiseStep (hs₂.trans hlow)
    · exact A.raiseStep hs₁
  have hUc : ∀ b, (U b).ComplexityLE (raisedNiltestBudget R) := by
    intro b
    cases b
    · exact T.raiseStep_complexity (hs₂.trans hlow) hR hTc
    · exact A.raiseStep_complexity hs₁ hR hAc
  have hU : ∀ b, (U b).UnitIntervalValued := by
    intro b
    cases b
    · exact T.raiseStep_unit_interval (hs₂.trans hlow) hT
    · exact A.raiseStep_unit_interval hs₁ hA
  have hR' : 0 ≤ raisedNiltestBudget R := hR.trans (le_raisedNiltestBudget R)
  have hcard : (Fintype.card Bool : ℝ) ≤ raisedNiltestBudget R := by
    norm_num only [Fintype.card_bool, Nat.cast_ofNat]
    unfold raisedNiltestBudget
    nlinarith [sq_nonneg (R + 2)]
  let : FiniteDimensional ℚ (∀ b, K b) :=
    (RationalFilteredNilmanifold.productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ b, K b))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ b, K b)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ b, K b)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis D)
  let S := RationalFilteredNilmanifold.piNiltest D U hR' hcard hUc
  have hSc : S.ComplexityLE P :=
    (RationalFilteredNilmanifold.piNiltest_complexity D U hR' hcard hUc).mono hBudget
  have hSu : S.UnitIntervalValued :=
    RationalFilteredNilmanifold.piNiltest_unit_interval D U hR' hcard hUc hU
  have h := hcompare (RationalFilteredNilmanifold.pi D) le_rfl S hSu hSc
  have heval (x : ZMod N) : S.evalCyclic N (fun _ : Unit => x) =
      A.evalCyclic N (fun _ : Unit => x) * T.evalCyclic N (fun _ : Unit => x) := by
    change (RationalFilteredNilmanifold.piNiltest D U hR' hcard hUc).eval
      (fun _ : Unit => (x.val : ℤ)) = _
    rw [RationalFilteredNilmanifold.piNiltest_eval, Fintype.prod_bool]
    change (A.raiseStep hs₁).eval (fun _ : Unit => (x.val : ℤ)) *
      (T.raiseStep (hs₂.trans hlow)).eval (fun _ : Unit => (x.val : ℤ)) = _
    rw [RationalFilteredNilmanifold.Niltest.raiseStep_eval,
      RationalFilteredNilmanifold.Niltest.raiseStep_eval]
    rfl
  convert h using 1
  apply Finset.expect_congr rfl
  intro x _
  rw [heval, Complex.mul_re, (A.unit_interval_evalCyclic hA N (fun _ => x)).1,
    (T.unit_interval_evalCyclic hT N (fun _ => x)).1]
  ring

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

inductive PositiveCyclicNiltest.{u} (degree N : ℕ) [NeZero N] (p : ℝ)
    (f : ZMod N → ℝ) : Prop where
  | of_test {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s dim : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s dim) (hdegree : s ≤ degree)
      (T : D.Niltest (fun _ : Unit => 1)) (hpositive : T.UnitIntervalValued)
      (hcomplexity : T.ComplexityLE p)
      (heval : ∀ x, f x = (T.evalCyclic N (fun _ => x)).re) :
      PositiveCyclicNiltest degree N p f

namespace PositiveCyclicNiltest

universe u

theorem unit_interval {degree N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℝ}
    (hf : PositiveCyclicNiltest.{u} degree N p f) (x : ZMod N) :
    0 ≤ f x ∧ f x ≤ 1 := by
  rcases hf with ⟨D, hs, T, hT, hTc, heval⟩
  rw [heval]
  exact (T.unit_interval_evalCyclic hT N (fun _ => x)).2

theorem mono {degree degree' N : ℕ} [NeZero N] {p p' : ℝ} {f : ZMod N → ℝ}
    (hf : PositiveCyclicNiltest.{u} degree N p f) (hdegree : degree ≤ degree')
    (hp : p ≤ p') : PositiveCyclicNiltest.{u} degree' N p' f := by
  rcases hf with ⟨D, hs, T, hT, hTc, heval⟩
  exact .of_test D (hs.trans hdegree) T hT (hTc.mono hp) heval

theorem mul_upperComparison {degree low N : ℕ} [NeZero N] {P R error : ℝ}
    {a f g : ZMod N → ℝ} (ha : PositiveCyclicNiltest.{u} degree N R a)
    (hcompare : CyclicNiltestUpperComparison.{u} degree N P error f g)
    (hlow : low ≤ degree) (hR : 0 ≤ R)
    (hBudget : productNiltestBudget (raisedNiltestBudget R) ≤ P) :
    CyclicNiltestUpperComparison.{u} low N R error
      (fun x => f x * a x) (fun x => g x * a x) := by
  rcases ha with @⟨L, lie, alg, s, dim, top, add, smul, t2, D, hs, T, hT, hTc, heval⟩
  have heq : a = fun x => (T.evalCyclic N (fun _ => x)).re := funext heval
  rw [heq]
  exact @cyclic_upperComparison_mul_niltest degree low N _ P R error
    f g @hcompare hlow hR hBudget L lie alg s dim top add smul t2 D hs T hT hTc

theorem apply_shiftBound {degree N : ℕ} [NeZero N] {p error : ℝ}
    {a J c : ZMod N → ℝ} {E : Finset (ZMod N)}
    (hc : PositiveCyclicNiltest.{u} degree N p c)
    (hbound : CyclicNiltestShiftBound.{u} degree N p error a J E)
    {h : ZMod N} (hh : h ∉ E) :
    (𝔼 n, a n * J (n + h) * c n) ≤ error := by
  rcases hc with ⟨D, hs, T, hT, hTc, heval⟩
  simp_rw [heval]
  exact hbound h hh D hs T hT hTc

end PositiveCyclicNiltest
end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators NNReal

universe u

namespace RationalFilteredNilmanifold.Niltest

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

noncomputable def complement (T : D.Niltest w) : D.Niltest w where
  orbit := T.orbit
  observable := fun z => 1 - T.observable z
  normBound := 1 + T.normBound
  lipBound := T.lipBound
  norm_le z := by
    exact (norm_sub_le _ _).trans (by simpa using add_le_add_left (T.norm_le z) 1)
  lipschitz := by
    let := D.metricSpace
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : (1 - T.observable x) - (1 - T.observable y) =
        -(T.observable x - T.observable y) := by ring
    rw [dist_eq_norm, he, norm_neg]
    simpa only [dist_eq_norm] using T.lipschitz.dist_le_mul x y

theorem complement_evalCyclic (T : D.Niltest w) (N : ℕ) [NeZero N] (x : σ → ZMod N) :
    T.complement.evalCyclic N x = 1 - T.evalCyclic N x := rfl

theorem complement_unitInterval (T : D.Niltest w) (hT : T.UnitIntervalValued) :
    T.complement.UnitIntervalValued := by
  intro z
  have hz := hT z
  change (1 - T.observable z).im = 0 ∧ 0 ≤ (1 - T.observable z).re ∧
    (1 - T.observable z).re ≤ 1
  simp only [Complex.sub_im, Complex.one_im, Complex.sub_re, Complex.one_re, hz.1]
  exact ⟨by norm_num, by linarith [hz.2.2], by linarith [hz.2.1]⟩

theorem complement_complexity (T : D.Niltest w) {p : ℝ}
    (hT : T.ComplexityLE p) : T.complement.ComplexityLE (p + 1) := by
  refine ⟨hT.1.mono D (by linarith), ?_⟩
  change Real.log (2 + (1 + (T.normBound : ℝ)) + (T.lipBound : ℝ)) ≤ p + 1
  apply (Real.log_le_iff_le_exp (by positivity)).2
  rw [Real.exp_add]
  have hcap := T.observable_budget hT
  nlinarith [Real.add_one_le_exp (1 : ℝ), T.normBound.coe_nonneg, T.lipBound.coe_nonneg]

end RationalFilteredNilmanifold.Niltest

theorem PositiveCyclicNiltest.complement {degree N : ℕ} [NeZero N] {p : ℝ}
    {f : ZMod N → ℝ} (hf : PositiveCyclicNiltest.{u} degree N p f) :
    PositiveCyclicNiltest.{u} degree N (p + 1) (fun x => 1 - f x) := by
  rcases hf with ⟨D, hs, T, hT, hTc, heval⟩
  refine .of_test D hs T.complement (T.complement_unitInterval hT)
    (T.complement_complexity hTc) ?_
  intro x
  rw [T.complement_evalCyclic, Complex.sub_re, Complex.one_re, heval]

theorem CyclicNiltestUpperComparison.test_positive {degree N : ℕ} [NeZero N]
    {P R error : ℝ} {f g a : ZMod N → ℝ}
    (hcompare : CyclicNiltestUpperComparison.{u} degree N P error f g)
    (ha : PositiveCyclicNiltest.{u} degree N R a) (hRP : R ≤ P) :
    (𝔼 x, (f x - g x) * a x) ≤ error := by
  rcases ha with ⟨D, hs, T, hT, hTc, heval⟩
  simpa only [heval] using hcompare D hs T hT (hTc.mono hRP)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealRankHorizontalSymbol
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

noncomputable def realHorizontalSymbolHom (hs : 1 ≤ s) (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.associatedDegree.RealPolynomialSymbolGroup w →*
      Multiplicative (ℝ ⊗[ℚ] F.HigherHorizontal (Finsupp.weight w α)) where
  toFun X := Multiplicative.ofAdd ((F.higherHorizontalSymbolCoefficient w α).baseChange ℝ X.coord)
  map_one' := by
    change Multiplicative.ofAdd ((F.higherHorizontalSymbolCoefficient w α).baseChange ℝ 0) = 1
    rw [map_zero]
    rfl
  map_mul' X Y := by
    change Multiplicative.ofAdd ((F.higherHorizontalSymbolCoefficient w α).baseChange ℝ
      (lieBCH s X.coord Y.coord)) = Multiplicative.ofAdd
        ((F.higherHorizontalSymbolCoefficient w α).baseChange ℝ X.coord +
          (F.higherHorizontalSymbolCoefficient w α).baseChange ℝ Y.coord)
    exact congrArg Multiplicative.ofAdd (linearMap_baseChange_lieBCH_eq_add
      (F.higherHorizontalSymbolCoefficient w α) (F.higherHorizontalSymbolCoefficient_lie w α)
      hs X.coord Y.coord)

@[simp] theorem realHorizontalSymbolHom_apply (hs : 1 ≤ s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (X : F.associatedDegree.RealPolynomialSymbolGroup w) :
    Multiplicative.toAdd (F.realHorizontalSymbolHom hs w α X) =
      (F.higherHorizontalSymbolCoefficient w α).baseChange ℝ X.coord := rfl

theorem realHorizontalSymbolCoefficient_extended (w : σ → ℕ) (α : σ →₀ ℕ)
    (x : ℝ ⊗[ℚ] F.associatedDegree.adaptedLieSubalgebra w) :
    (F.higherHorizontalSymbolCoefficient w α).baseChange ℝ
      (F.associatedDegree.realExtendedSymbolMap w x) =
        (F.higherHorizontalCoefficient w α).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    change (F.higherHorizontalSymbolCoefficient w α).baseChange ℝ
      (a ⊗ₜ[ℚ] F.associatedDegree.polynomialSymbolMap w p) =
        (F.higherHorizontalCoefficient w α).baseChange ℝ (a ⊗ₜ[ℚ] p)
    simp only [LinearMap.baseChange_tmul, F.higherHorizontalSymbolCoefficient_map]
  | add x y hx hy => simp only [map_add, hx, hy]

noncomputable def realHorizontalPolynomialHom (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) :
    (F.associatedDegree.realification.adaptedPolynomialFiltration w).Group →*
      Multiplicative (ℝ ⊗[ℚ] F.HigherHorizontal (Finsupp.weight w α)) :=
  (F.realHorizontalSymbolHom hs w α).comp
    (F.associatedDegree.realPolynomialSymbolHom b ω hF w)

theorem realHorizontalPolynomialHom_tensor (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ)
    (x : ℝ ⊗[ℚ] F.associatedDegree.adaptedLieSubalgebra w) :
    Multiplicative.toAdd (F.realHorizontalPolynomialHom hs b ω hF w α
      ⟨F.associatedDegree.realAdaptedPolynomialTensor w x⟩) =
        (F.higherHorizontalCoefficient w α).baseChange ℝ x := by
  change (F.higherHorizontalSymbolCoefficient w α).baseChange ℝ
    (F.associatedDegree.realSymbolOfPolynomial b ω hF w
      (F.associatedDegree.realAdaptedPolynomialMap w x)) = _
  rw [F.associatedDegree.realSymbolOfPolynomial_realAdaptedPolynomialMap]
  exact F.realHorizontalSymbolCoefficient_extended w α x

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RaisedDegreeRank
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

noncomputable def realLayer (d i : ℕ) : LieIdeal ℝ (ℝ ⊗[ℚ] L) :=
  (F.layerIdeal d i).baseChange ℝ

theorem realLayer_lex_antitone {d e i j : ℕ} (h : d < e ∨ d = e ∧ i ≤ j) :
    F.realLayer e j ≤ F.realLayer d i := Submodule.baseChange_mono ℝ (F.lex_antitone h)

theorem realLayer_congr {d e i j : ℕ} (h : F.layer d i = F.layer e j) :
    F.realLayer d i = F.realLayer e j :=
  le_antisymm (Submodule.baseChange_mono ℝ h.le) (Submodule.baseChange_mono ℝ h.ge)

theorem realLayer_one : F.realLayer 1 0 = ⊤ := by
  have h : F.layerIdeal 1 0 = ⊤ := by
    ext x
    change x ∈ F.layer 1 0 ↔ x ∈ (⊤ : Submodule ℚ L)
    rw [F.one_eq_top]
  simp only [realLayer, h, LieSubmodule.baseChange_top]

theorem realLayer_rank_zero_eq_one (d : ℕ) : F.realLayer d 0 = F.realLayer d 1 :=
  F.realLayer_congr (F.rank_zero_eq_one d)

theorem realLayer_overshoot (d i : ℕ) (h : d < i) : F.realLayer d i = F.realLayer (d + 1) 0 :=
  F.realLayer_congr (F.overshoot d i h)

theorem realLayer_terminal : F.realLayer s (r + 1) = ⊥ := by
  have h : F.layerIdeal s (r + 1) = ⊥ := by
    ext x
    change x ∈ F.layer s (r + 1) ↔ x ∈ (⊥ : Submodule ℚ L)
    rw [F.terminal]
  simp only [realLayer, h, LieSubmodule.baseChange_bot]

theorem lie_realLayer_le (d e i j : ℕ) :
    ⁅F.realLayer d i, F.realLayer e j⁆ ≤ F.realLayer (d + e) (i + j) := by
  have h : ⁅F.layerIdeal d i, F.layerIdeal e j⁆ ≤ F.layerIdeal (d + e) (i + j) := by
    rw [LieSubmodule.lie_le_iff]
    exact fun x hx y hy => F.lie_mem hx hy
  rw [realLayer, realLayer, ← LieSubmodule.lie_baseChange]
  exact Submodule.baseChange_mono ℝ h

theorem realLayer_lie_mem {d e i j : ℕ} {x y : ℝ ⊗[ℚ] L}
    (hx : x ∈ F.realLayer d i) (hy : y ∈ F.realLayer e j) :
    ⁅x, y⁆ ∈ F.realLayer (d + e) (i + j) :=
  F.lie_realLayer_le d e i j (LieSubmodule.lie_mem_lie hx hy)

noncomputable def realification : DegreeRankLieFiltration (ℝ ⊗[ℚ] L) s r where
  rank_le_degree := F.rank_le_degree
  layer d i := (F.realLayer d i).toSubmodule.restrictScalars ℚ
  lex_antitone := F.realLayer_lex_antitone
  one_eq_top := by rw [F.realLayer_one]; rfl
  rank_zero_eq_one d := by rw [F.realLayer_rank_zero_eq_one]
  overshoot d i h := by rw [F.realLayer_overshoot d i h]
  lie_mem := F.realLayer_lie_mem
  terminal := by rw [F.realLayer_terminal]; rfl

theorem realification_associatedDegree :
    F.realification.associatedDegree = F.associatedDegree.realification := rfl

theorem realification_subgroup_eq_realificationSubgroup (d i : ℕ) :
    F.realification.subgroup d i =
      NilpotentLieBCHGroup.realificationSubgroup
        (hnil := F.associatedDegree.lowerCentralSeries_eq_bot) (F.layerIdeal d i).toLieSubalgebra := by
  ext x
  rfl

theorem rational_inclusion_mem_realLayer {d i : ℕ} {x : L} (hx : x ∈ F.layer d i) :
    rationalLieInclusion x ∈ F.realLayer d i := LieSubmodule.tmul_mem_baseChange_of_mem 1 hx

theorem realificationHom_mem_subgroup {d i : ℕ} {x : F.Group} (hx : x ∈ F.subgroup d i) :
    NilpotentLieBCHGroup.realificationHom x ∈ F.realification.subgroup d i :=
  F.rational_inclusion_mem_realLayer hx

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

theorem realLayer_eq_span {κ : Type*} (d i : ℕ) (b : Basis κ ℚ (F.layer d i)) :
    (F.realLayer d i).toSubmodule =
      Submodule.span ℝ (Set.range (fun j => rationalLieInclusion (b j : L))) := by
  change (F.layer d i).baseChange ℝ = _
  exact (real_span_rational_family (F.layer d i) (fun j => (b j : L))
    (span_submodule_basis _ b)).symm

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem realification_subgroup_closed {ι : Type*} [Fintype ι] (e : Basis ι ℚ L) (d i : ℕ) :
    IsClosed (F.realification.subgroup d i : Set F.realification.Group) := by
  rw [F.realification_subgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_closed e (F.layerIdeal d i).toLieSubalgebra

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem realification_subgroup_connected_simplyConnected (d i : ℕ) :
    ConnectedSpace (F.realification.subgroup d i) ∧
      SimplyConnectedSpace (F.realification.subgroup d i) := by
  rw [F.realification_subgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_connected_simplyConnected
    (F.layerIdeal d i).toLieSubalgebra

theorem realification_layer_lattice_closed_discrete {ι : Type*} [Fintype ι] (e : Basis ι ℚ L)
    (Γ : Subgroup F.Group) (l : ℕ) (hl : 0 < l)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) (d i : ℕ) :
    let Λ := (Γ.map NilpotentLieBCHGroup.realificationHom).comap (F.realification.subgroup d i).subtype
    IsClosed (Λ : Set (F.realification.subgroup d i)) ∧
      IsDiscrete (Λ : Set (F.realification.subgroup d i)) := by
  rw [F.realification_subgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_lattice_closed_discrete e
    (F.layerIdeal d i).toLieSubalgebra Γ l hl houter

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem realification_layer_lattice_cocompact {ι : Type*} [Fintype ι] (e : Basis ι ℚ L)
    (Γ : Subgroup F.Group) (l : ℕ) (hl : 0 < l)
    (hinner : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l) (d i : ℕ) :
    CompactSpace (F.realification.subgroup d i ⧸
      (Γ.map NilpotentLieBCHGroup.realificationHom).comap (F.realification.subgroup d i).subtype) := by
  rw [F.realification_subgroup_eq_realificationSubgroup]
  exact NilpotentLieBCHGroup.realificationSubgroup_lattice_cocompact e
    (F.layerIdeal d i).toLieSubalgebra Γ l hl hinner houter

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}

structure DegreeRankStructure (D : RationalFilteredNilmanifold L s d) (r : ℕ) where
  filtration : DegreeRankLieFiltration L s r
  associated : filtration.associatedDegree = D.filtration
  basis : ∀ i j : Fin (s + 1),
    Basis (Fin (finrank ℚ (filtration.layer i.val j.val))) ℚ (filtration.layer i.val j.val)

namespace DegreeRankStructure

variable {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure r)

def ComplexityLE (p : ℝ) : Prop :=
  D.GeometryComplexityLE p ∧ ∀ i j a k, rationalLogHeight (D.basis.repr (R.basis i j a : L) k) ≤ p

theorem ComplexityLE.mono {p q : ℝ} (hR : R.ComplexityLE p) (hpq : p ≤ q) : R.ComplexityLE q :=
  ⟨GeometryComplexityLE.mono D hR.1 hpq, fun i j a k => (hR.2 i j a k).trans hpq⟩

theorem real_associated : R.filtration.realification.associatedDegree = D.filtration.realification := by
  rw [R.filtration.realification_associatedDegree, R.associated]

noncomputable def realSubgroup (i j : ℕ) : Subgroup D.RealGroup := R.filtration.realification.subgroup i j

theorem realSubgroup_zero (i : ℕ) : R.realSubgroup i 0 = D.filtration.realification.subgroup i := by
  ext x
  change x.coord ∈ R.filtration.realification.associatedDegree.layer i ↔
    x.coord ∈ D.filtration.realification.layer i
  rw [R.real_associated]

theorem realSubgroup_le_degree (i j : ℕ) : R.realSubgroup i j ≤ D.filtration.realification.subgroup i := by
  intro x hx
  have h := R.filtration.realification.subgroup_le_associatedDegree i j hx
  change x.coord ∈ R.filtration.realification.associatedDegree.layer i at h
  change x.coord ∈ D.filtration.realification.layer i
  rwa [R.real_associated] at h

theorem realSubgroup_lex_antitone {i j a b : ℕ} (h : i < j ∨ i = j ∧ a ≤ b) :
    R.realSubgroup j b ≤ R.realSubgroup i a := R.filtration.realification.subgroup_lex_antitone h

theorem realSubgroup_commutator_mem {i j a b : ℕ} {x y : D.RealGroup}
    (hx : x ∈ R.realSubgroup i a) (hy : y ∈ R.realSubgroup j b) :
    x * y * x⁻¹ * y⁻¹ ∈ R.realSubgroup (i + j) (a + b) :=
  R.filtration.realification.subgroup_commutator_mem hx hy

theorem realSubgroup_terminal : R.realSubgroup s (r + 1) = ⊥ :=
  R.filtration.realification.subgroup_terminal

noncomputable def orbitEquiv {σ : Type*} (w : σ → ℕ) :
    D.filtration.realification.PolynomialOrbit w ≃*
      R.filtration.realification.associatedDegree.PolynomialOrbit w :=
  D.filtration.realification.orbitEquivOfEq R.real_associated.symm w

theorem orbitEquiv_eval {σ : Type*} (w : σ → ℕ)
    (g : D.filtration.realification.PolynomialOrbit w) (x : σ → ℤ) :
    R.filtration.realification.associatedDegree.polynomialOrbitEval w x (R.orbitEquiv w g) =
      D.filtration.realification.polynomialOrbitEval w x g :=
  D.filtration.realification.orbitEquivOfEq_eval R.real_associated.symm w g x

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem realSubgroup_closed (i j : ℕ) : IsClosed (R.realSubgroup i j : Set D.RealGroup) :=
  R.filtration.realification_subgroup_closed D.basis i j

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem realSubgroup_connected_simplyConnected (i j : ℕ) :
    ConnectedSpace (R.realSubgroup i j) ∧ SimplyConnectedSpace (R.realSubgroup i j) :=
  R.filtration.realification_subgroup_connected_simplyConnected i j

theorem realSubgroup_lattice_closed_discrete (i j : ℕ) :
    let Λ := D.realLattice.comap (R.realSubgroup i j).subtype
    IsClosed (Λ : Set (R.realSubgroup i j)) ∧ IsDiscrete (Λ : Set (R.realSubgroup i j)) :=
  R.filtration.realification_layer_lattice_closed_discrete D.basis D.lattice D.grid D.grid_pos
    D.outer_grid i j

omit [T2Space (ℝ ⊗[ℚ] L)] in
theorem realSubgroup_lattice_cocompact (i j : ℕ) :
    CompactSpace (R.realSubgroup i j ⧸ D.realLattice.comap (R.realSubgroup i j).subtype) :=
  R.filtration.realification_layer_lattice_cocompact D.basis D.lattice D.grid D.grid_pos
    D.inner_grid D.outer_grid i j

end DegreeRankStructure

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

namespace DegreeRankLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r t : ℕ}

def withRank (F : DegreeRankLieFiltration L s r) (ht : t ≤ s)
    (hterminal : F.layer s (t + 1) = ⊥) : DegreeRankLieFiltration L s t where
  rank_le_degree := ht
  layer := F.layer
  lex_antitone := F.lex_antitone
  one_eq_top := F.one_eq_top
  rank_zero_eq_one := F.rank_zero_eq_one
  overshoot := F.overshoot
  lie_mem := F.lie_mem
  terminal := hterminal

end DegreeRankLieFiltration

namespace RationalFilteredNilmanifold.DegreeRankStructure

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r t d : ℕ}
  {D : RationalFilteredNilmanifold L s d}

noncomputable def withRank (R : D.DegreeRankStructure r) (ht : t ≤ s)
    (hterminal : R.filtration.layer s (t + 1) = ⊥) : D.DegreeRankStructure t where
  filtration := R.filtration.withRank ht hterminal
  associated := R.associated
  basis := R.basis

theorem withRank_complexity (R : D.DegreeRankStructure r) (ht : t ≤ s)
    (hterminal : R.filtration.layer s (t + 1) = ⊥) {p : ℝ} (hR : R.ComplexityLE p) :
    (R.withRank ht hterminal).ComplexityLE p := hR

end RationalFilteredNilmanifold.DegreeRankStructure

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

theorem exists_native_degree_rank_structure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p →
      ∃ R : D.DegreeRankStructure s, R.filtration = D.filtration.canonicalDegreeRank ∧
        R.ComplexityLE ((p + C) ^ C) := by
  obtain ⟨a, _, hbasis⟩ := exists_canonical_rank_basis_budget s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (X + (X + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hcost : p + (p + a) ^ a ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hex : ∀ i j : Fin (s + 1),
      ∃ b : Basis (Fin (finrank ℚ (D.filtration.rankLayer i.val j.val))) ℚ
          (D.filtration.rankLayer i.val j.val),
        ∀ k l, rationalLogHeight (D.basis.repr (b k : L) l) ≤ (p + a) ^ a := by
    intro i j
    obtain ⟨b, _, hb⟩ := hbasis D hp hD i.val j.val (Nat.le_of_lt_succ i.isLt)
    exact ⟨b, hb⟩
  choose b hb using hex
  let R : D.DegreeRankStructure s := {
    filtration := D.filtration.canonicalDegreeRank
    associated := D.filtration.canonicalDegreeRank_associatedDegree_eq
    basis := b }
  refine ⟨R, rfl, hD.mono D (by linarith), ?_⟩
  intro i j k l
  exact (hb i j k l).trans (by linarith)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s t r d : ℕ}

theorem raiseStep_rankSubgroup_eq_bot (D : RationalFilteredNilmanifold L t d)
    (hts : t < s) (R : (D.raiseStep hts.le).DegreeRankStructure r) (j : ℕ) :
    R.realSubgroup s j = ⊥ := by
  apply bot_unique
  intro x hx
  apply Subgroup.mem_bot.mpr
  apply NilpotentLieBCHGroup.ext
  change x.coord = 0
  have hm := R.realSubgroup_le_degree s j hx
  change x.coord ∈ D.filtration.realification.layer s at hm
  simpa only [D.filtration.realification.layer_eq_bot_above_step hts, Submodule.mem_bot] using hm

theorem exists_raised_degree_rank_structure (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {t r d : ℕ}
      (D : RationalFilteredNilmanifold L t d) (hts : t < s), r ≤ s →
      ∀ {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p →
      ∃ R : (D.raiseStep hts.le).DegreeRankStructure r,
        R.ComplexityLE ((p + C) ^ C) ∧ R.realSubgroup s r = ⊥ := by
  obtain ⟨C, hC, hcanonical⟩ := exists_native_degree_rank_structure s
  refine ⟨C, hC, ?_⟩
  intro L _ _ t r d D hts hrs p hp hD
  obtain ⟨A, _, hA⟩ := hcanonical (D.raiseStep hts.le) hp (D.raiseStep_geometry hts.le hD)
  have hzero (j : ℕ) : A.filtration.layer s j = ⊥ := by
    apply bot_unique
    have h := A.filtration.layer_le_associatedDegree s j
    rw [A.associated] at h
    exact h.trans (D.filtration.layer_eq_bot_above_step hts).le
  let R := A.withRank hrs (hzero (r + 1))
  exact ⟨R, A.withRank_complexity hrs (hzero (r + 1)) hA,
    D.raiseStep_rankSubgroup_eq_bot hts R r⟩

namespace Niltest

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {σ : Type*} {w : σ → ℕ} {D : RationalFilteredNilmanifold L t d}

theorem raiseStep_rank_vertical (T : D.Niltest w) (hts : t < s)
    (R : (D.raiseStep hts.le).DegreeRankStructure r)
    (z : (D.raiseStep hts.le).RealGroup) (hz : z ∈ R.realSubgroup s r)
    (x : (D.raiseStep hts.le).Space) :
    (T.raiseStep hts.le).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (0 : L →ₗ[ℚ] ℚ) z.coord : ℝ) : CircleFourier.Circle) *
          (T.raiseStep hts.le).observable x := by
  rw [D.raiseStep_rankSubgroup_eq_bot hts R r] at hz
  have hz' : z = 1 := Subgroup.mem_bot.mp hz
  subst z
  simp

end Niltest

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.OptionMarkedPolynomialProjection
noncomputable section
namespace OAI

section

universe u v

namespace Erdos3

open VectorPolynomial NilpotentLieFiltration
open scoped TensorProduct

theorem optionMarkedPolynomialProjection_none
    {ι : Type v} [Fintype ι] {L₀ M₀ : Type u} {L : ι → Type u}
    [LieRing L₀] [LieAlgebra ℚ L₀] [LieRing M₀] [LieAlgebra ℚ M₀]
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
    {σ : Type*} {s : ℕ} {w : σ → ℕ}
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace L₀ L i)))
    (φ : L₀ →ₗ⁅ℚ⁆ M₀) (F₀ : NilpotentLieFiltration M₀ s)
    (F : ∀ i, NilpotentLieFiltration (L i) s)
    (g : ∀ i, (optionFiltrations F₀ F i).realification.PolynomialOrbit w)
    (h : VectorPolynomial.map
      ((realificationLieHom (optionMarkedLieMap φ)).toLinearMap.restrictScalars ℚ) p =
        (piRealOrbit (optionFiltrations F₀ F) g).log) :
    VectorPolynomial.map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ)
      (VectorPolynomial.map
        ((realificationLieHom (liePiEval none)).toLinearMap.restrictScalars ℚ) p) =
          (g none).log := by
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  erw [coefficients_map, coefficients_map]
  have hα := congrArg
    (fun q : VectorPolynomial σ ℚ
        (ℝ ⊗[ℚ] (∀ i : Option ι, optionLieSpace M₀ L i)) =>
      realificationLieHom (liePiEval none) (coefficients q α)) h
  simp only [coefficients_map] at hα
  change realificationLieHom (liePiEval none)
    (realificationLieHom (optionMarkedLieMap φ) (coefficients p α)) = _ at hα
  rw [realification_optionMarkedLieMap_none, piRealOrbit_coefficient] at hα
  exact hα

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.NativeNiltestPartition
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_native_niltest_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ) {p ρ : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → 0 < ρ →
      1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∀ g : D.filtration.realification.PolynomialOrbit w,
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ A : Fin n → D.Niltest w,
            (∀ i, (A i).orbit = g) ∧
            (∀ i, (A i).UnitIntervalValued) ∧
            (∀ i, (A i).ComplexityLE ((p + C) ^ C)) ∧
            (∀ z, ∑ i, ((A i).observable z).re = 1) ∧
            (letI := D.metricSpace
             ∀ i x y, 0 < ((A i).observable x).re → 0 < ((A i).observable y).re → dist x y ≤ ρ) := by
  obtain ⟨B, _, hpartition⟩ := exists_native_positive_partition s a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + (Polynomial.X + Polynomial.C B) ^ B + 2)
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ d D w p ρ hp hD hρ hρinv g
  obtain ⟨n, hn, hnb, K, hK, ψ, hψ, hsum, hLip, hdiam⟩ := hpartition D hp hD hρ hρinv
  have hcost : p + (p + B) ^ B + 2 ≤ (p + C) ^ C := by
    simpa [Polynomial.eval₂_pow] using hbudget p hp
  have hB0 : 0 ≤ (p + B) ^ B := pow_nonneg (by positivity) _
  have hBC : (p + B) ^ B ≤ (p + C) ^ C := by linarith
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hlog : Real.log (3 + (K : ℝ)) ≤ (p + C) ^ C := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have h1 : 1 ≤ Real.exp ((p + B) ^ B) := Real.one_le_exp hB0
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : 3 + (K : ℝ) ≤ Real.exp ((p + B) ^ B + 2) := by
      rw [Real.exp_add]
      nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg ((p + B) ^ B))]
    exact hle.trans (Real.exp_le_exp.mpr (by linarith))
  let A : Fin n → D.Niltest w := fun i =>
    D.sectionNiltest g (fun z (_ : Unit) => ψ i z) (fun z _ => hψ i z) K (fun _ => hLip i) (some ())
  refine ⟨n, hn, hnb.trans (Real.exp_le_exp.mpr hBC), A, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro i
    exact D.sectionNiltest_unit_interval g _ _ K _ (some ())
  · intro i
    exact D.sectionNiltest_complexityLE g _ _ K _ (some ()) (hD.mono D hpC) hlog
  · intro z
    change ∑ i, ψ i z = 1
    exact hsum z
  · let := D.metricSpace
    intro i x y hx hy
    exact hdiam i x y hx hy

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeProductPartition
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct NNReal

theorem exists_native_product_partition (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι σ : Type*} [Fintype ι] [DecidableEq ι]
      {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [TopologicalSpace (ℝ ⊗[ℚ] (∀ i, L i))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i))]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, L i))] [T2Space (ℝ ⊗[ℚ] (∀ i, L i))]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
      (w : σ → ℕ) {p ρ : ℝ},
      0 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      0 < ρ → 1 / ρ ≤ Real.exp ((p + 2) ^ a) →
      ∀ g : (pi D).filtration.realification.PolynomialOrbit w,
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ A : Fin n → (pi D).Niltest w,
            (∀ j, (A j).orbit = g) ∧
            (∀ j, (A j).UnitIntervalValued) ∧
            (∀ j, (A j).ComplexityLE ((p + C) ^ C)) ∧
            (∀ z, ∑ j, ((A j).observable z).re = 1) ∧
            (letI : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
             ∀ j x y, 0 < ((A j).observable x).re → 0 < ((A j).observable y).re →
               ∀ i, dist (productProjection D i x) (productProjection D i y) ≤ ρ) := by
  obtain ⟨B, _, hpartition⟩ := exists_native_niltest_partition s 1
  let X : Polynomial ℕ := Polynomial.X
  let T := X + (X + 2) ^ 2 + (X + 4) ^ 4 + (X + 2) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro ι σ _ _ L _ _ _ _ _ _ _ _ _ _ d D w p ρ hp hι hD hρ hρinv g
  let t := p + (p + 2) ^ 2 + (p + 4) ^ 4 + (p + 2) ^ a
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hgeom : (p + 2) ^ 2 ≤ t := by
    dsimp [t]
    linarith [show 0 ≤ (p + 4) ^ 4 from by positivity,
      show 0 ≤ (p + 2) ^ a from by positivity]
  let ε := ρ / Real.exp ((p + 4) ^ 4)
  have hε : 0 < ε := div_pos hρ (Real.exp_pos _)
  have hεinv : 1 / ε ≤ Real.exp ((t + 2) ^ 1) := by
    calc
      _ = Real.exp ((p + 4) ^ 4) * (1 / ρ) := by dsimp [ε]; field_simp
      _ ≤ Real.exp ((p + 4) ^ 4) * Real.exp ((p + 2) ^ a) :=
        mul_le_mul_of_nonneg_left hρinv (Real.exp_pos _).le
      _ = Real.exp ((p + 4) ^ 4 + (p + 2) ^ a) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [t]; simp only [pow_one]; nlinarith [sq_nonneg (p + 2)])
  obtain ⟨n, hn, hnb, A, horbit, hunit, hcomplexity, hsum, hdiam⟩ :=
    hpartition (pi D) w ht ((pi_geometry D hp hι hD).mono (pi D) hgeom) hε hεinv g
  have hcost : (t + B) ^ B ≤ (p + C) ^ C := by
    simpa [T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨n, hn, hnb.trans (Real.exp_le_exp.mpr hcost), A, horbit, hunit,
    fun j => (hcomplexity j).mono hcost, hsum, ?_⟩
  let : ∀ i, MetricSpace (D i).Space := fun i => (D i).metricSpace
  let := (pi D).metricSpace
  intro j x y hx hy i
  have hxy := hdiam j x y hx hy
  have hprod := (productSpaceEquiv_lipschitz D).dist_le_mul x y
  have hcoord := dist_le_pi_dist (productSpaceEquiv D x) (productSpaceEquiv D y) i
  change dist (productProjection D i x) (productProjection D i y) ≤
    dist (productSpaceEquiv D x) (productSpaceEquiv D y) at hcoord
  calc
    _ ≤ (productMetricBound d : ℝ) * dist x y := hcoord.trans hprod
    _ ≤ (productMetricBound d : ℝ) * ε :=
      mul_le_mul_of_nonneg_left hxy (productMetricBound d).coe_nonneg
    _ ≤ Real.exp ((p + 4) ^ 4) * ε :=
      mul_le_mul_of_nonneg_right (productMetricBound_le_exp d hp hι (fun i => (hD i).1)) hε.le
    _ = ρ := by dsimp [ε]; field_simp

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FrozenCorrelationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem frozen_correlation_precision_error (P D : ℝ) (hD : 0 ≤ D)
    {N : ℕ} (hN : 0 < N) (hlarge : Real.exp (D + 2 * P + 40) ≤ N) :
    Real.exp D * Real.exp (-(D + 2 * P + 40)) +
      12 * Real.exp (-(D + 2 * P + 40)) + 6 / N ≤ Real.exp (-(2 * P)) / 2 := by
  let ε := Real.exp (-(2 * P) - 40)
  have he : 0 < ε := Real.exp_pos _
  have hprod : Real.exp D * Real.exp (-(D + 2 * P + 40)) = ε := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hrho : Real.exp (-(D + 2 * P + 40)) ≤ ε := by
    apply Real.exp_le_exp.mpr
    linarith
  have hinv : 1 / (N : ℝ) ≤ Real.exp (-(D + 2 * P + 40)) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
    have h := mul_le_mul_of_nonneg_left hlarge (Real.exp_pos (-(D + 2 * P + 40))).le
    simpa only [← Real.exp_add, neg_add_cancel, Real.exp_zero] using h
  have h6 : 6 / (N : ℝ) ≤ 6 * Real.exp (-(D + 2 * P + 40)) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 6)
  have h38 : (38 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp (40 : ℝ)]
  have hexp : Real.exp (-(2 * P)) = Real.exp 40 * ε := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hprod, hexp]
  nlinarith [mul_le_mul_of_nonneg_right h38 he.le]

theorem frozen_witness_budget_mono {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) :
    productNiltestBudget (raisedNiltestBudget p) ≤ productNiltestBudget (raisedNiltestBudget q) := by
  unfold productNiltestBudget productObservableLipBudget raisedNiltestBudget
  gcongr

theorem exists_frozen_correlation_budget (c b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ P : ℝ, 0 ≤ P →
      let L := (P + c) ^ c + 2 * P + 40
      let Q := P + (L + b) ^ b + 2
      L ≤ (P + C) ^ C ∧
        productNiltestBudget (raisedNiltestBudget (P + Q + 2)) ≤ (P + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let L := (X + Polynomial.C c) ^ c + 2 * X + 40
  let Q := X + (L + Polynomial.C b) ^ b + 2
  let R := X + Q + 2
  let A := R + (R + 2) ^ 2 + 3
  let U := (A + 2) ^ 2 + A + (A + (A ^ 2 + A + 3) ^ 2) + A ^ 2 + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (L + U)
  refine ⟨C, hC, ?_⟩
  intro P hP L' Q'
  have hL : 0 ≤ L' := by dsimp only [L']; positivity
  have hU : 0 ≤ productNiltestBudget (raisedNiltestBudget (P + Q' + 2)) := by
    dsimp only [productNiltestBudget, productObservableLipBudget, raisedNiltestBudget, Q', L']
    positivity
  have htotal : L' + productNiltestBudget (raisedNiltestBudget (P + Q' + 2)) ≤ (P + C) ^ C := by
    simpa [X, L, Q, R, A, U, L', Q', Polynomial.eval₂_pow,
      productNiltestBudget, productObservableLipBudget, raisedNiltestBudget] using hbudget P hP
  exact ⟨by linarith only [htotal, hU], by linarith only [htotal, hL]⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ReducedSquareFastKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (w : σ → ℕ)
  (W : LieSubalgebra ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))

noncomputable def reducedSquareFastDiagonalSubalgebra : LieSubalgebra ℚ (F.quotientTop.PolynomialSymbol w) :=
  W.map (F.reducedSquareSndSymbolMap w)

noncomputable def reducedSquareFastRelativeSubmodule : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w) :=
  W.toSubmodule ⊓ (F.reducedSquareSndSymbolMap w).ker.toSubmodule

theorem reducedSquareFastRelative_lie_eq_zero (hw : ∀ i, 0 < w i)
    {v z : F.squareFiltration.quotientTop.PolynomialSymbol w}
    (hv : v ∈ F.reducedSquareFastRelativeSubmodule w W) (hz : z ∈ F.reducedSquareFastRelativeSubmodule w W) :
    ⁅v, z⁆ = 0 := F.reducedSquareSndSymbolKernel_lie_eq_zero w hw hv.2 hz.2

theorem reducedSquareFastRelative_action_mem (hw : ∀ i, 0 < w i)
    {u : F.quotientTop.PolynomialSymbol w} (hu : u ∈ F.reducedSquareFastDiagonalSubalgebra w W)
    {v : F.squareFiltration.quotientTop.PolynomialSymbol w} (hv : v ∈ F.reducedSquareFastRelativeSubmodule w W) :
    ⁅F.reducedSquareDiagonalSymbolMap w u, v⁆ ∈ F.reducedSquareFastRelativeSubmodule w W := by
  obtain ⟨x, hx, hxu⟩ := hu
  change F.reducedSquareSndSymbolMap w x = u at hxu
  have hk : F.reducedSquareSndSymbolMap w (x - F.reducedSquareDiagonalSymbolMap w u) = 0 := by
    rw [map_sub, F.reducedSquareSndSymbolMap_diagonal, hxu, sub_self]
  have hbracket := F.reducedSquareSndSymbolKernel_lie_eq_zero w hw hk hv.2
  rw [sub_lie] at hbracket
  have he := sub_eq_zero.mp hbracket
  constructor
  · rw [← he]
    exact W.lie_mem hx hv.1
  · change F.reducedSquareSndSymbolMap w ⁅F.reducedSquareDiagonalSymbolMap w u, v⁆ = 0
    rw [LieHom.map_lie, F.reducedSquareSndSymbolMap_diagonal, show F.reducedSquareSndSymbolMap w v = 0 from hv.2,
      lie_zero]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ReducedSymbolDimensions
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι L : Type*} [Fintype σ] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
  (w : σ → ℕ) (hw : ∀ i, 0 < w i)

include hF hw in
theorem quotientTopSymbolIndex_finite : Finite (QuotientTopSymbolIndex s w ω) :=
  symbolBasisIndex_finite w (fun i : QuotientTopBasisIndex s ω => ω i.val) s hw
    (F.quotientTop.adaptedBasis_weight_le_step (F.quotientTopBasis e ω hF)
      (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF))

include hF hw in
theorem reducedSquareSymbolIndex_finite : Finite (ReducedSquareSymbolIndex s w ω) :=
  symbolBasisIndex_finite w (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω i.val) s hw
    (F.squareFiltration.quotientTop.adaptedBasis_weight_le_step (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF))

include hF hw in
theorem quotientTopSymbolIndex_card_le [Fintype (QuotientTopSymbolIndex s w ω)] :
    Fintype.card (QuotientTopSymbolIndex s w ω) ≤
      Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s := by
  have h := symbolBasisIndex_card_le w (fun i : QuotientTopBasisIndex s ω => ω i.val) s hw
    (F.quotientTop.adaptedBasis_weight_le_step (F.quotientTopBasis e ω hF)
      (fun i => ω i.val) (F.quotientTopBasis_layers e ω hF))
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)))

include hF hw in
theorem reducedSquareSymbolIndex_card_le [Fintype (ReducedSquareSymbolIndex s w ω)] :
    Fintype.card (ReducedSquareSymbolIndex s w ω) ≤
      2 * (Fintype.card ι * (s + 1) * (Fintype.card σ + 1) ^ s) := by
  have h := symbolBasisIndex_card_le w
    (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω i.val) s hw
    (F.squareFiltration.quotientTop.adaptedBasis_weight_le_step (F.reducedSquareBasis e ω hF)
      (fun i => squareBasisWeight ω i.val) (F.reducedSquareBasis_layers e ω hF))
  have hc : Fintype.card (ReducedSquareBasisIndex s ω) ≤ 2 * Fintype.card ι :=
    (Fintype.card_subtype_le _).trans (card_squareBasis_index_le ω)
  exact h.trans (by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((Fintype.card σ + 1) ^ s)
      (Nat.mul_le_mul_right (s + 1) hc))

def reducedMatrixParameter (s : ℕ) (p : ℝ) : ℝ :=
  3 * (p + (s + 2)) ^ (s + 2) * (p + 1) + 2 * p + 2

theorem reducedMatrixParameter_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ reducedMatrixParameter s p := by
  unfold reducedMatrixParameter
  positivity

theorem le_reducedMatrixParameter (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ reducedMatrixParameter s p := by
  have h : 0 ≤ 3 * (p + (s + 2)) ^ (s + 2) * (p + 1) := by positivity
  unfold reducedMatrixParameter
  linarith

include hF hw in
theorem reduced_lift_matrix_dimensions {κ : Type*} [Fintype κ]
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hσ : (Fintype.card σ : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p) :
    2 * (Fintype.card ι : ℝ) ≤ reducedMatrixParameter s p ∧
      (Fintype.card (ReducedSquareSymbolIndex s w ω ⊕ QuotientTopSymbolIndex s w ω) : ℝ) ≤
        reducedMatrixParameter s p ∧
      ((Fintype.card (ReducedSquareSymbolIndex s w ω) * Fintype.card κ : ℕ) : ℝ) ≤
        reducedMatrixParameter s p := by
  let d := (p + (s + 2)) ^ (s + 2)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hB : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ d :=
    (Nat.cast_le.mpr (F.quotientTopSymbolIndex_card_le e ω hF w hw)).trans
      (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ)
  have hS : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ 2 * d := by
    have hh := Nat.cast_le (α := ℝ).mpr (F.reducedSquareSymbolIndex_card_le e ω hF w hw)
    rw [Nat.cast_mul, Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (symbol_dimension_bound_le_power s (Fintype.card ι) (Fintype.card σ) hp hι hσ) (by norm_num))
  have hlarge : 3 * d * (p + 1) ≤ reducedMatrixParameter s p := by
    dsimp only [reducedMatrixParameter, d]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hnonneg : 0 ≤ 3 * d * (p + 1) := by positivity
    dsimp only [reducedMatrixParameter]
    change 2 * (Fintype.card ι : ℝ) ≤ 3 * d * (p + 1) + 2 * p + 2
    linarith
  · rw [Fintype.card_sum, Nat.cast_add]
    calc
      _ ≤ 3 * d := by linarith
      _ ≤ 3 * d * (p + 1) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ p + 1 by linarith)
          (show 0 ≤ 3 * d by positivity)
      _ ≤ _ := hlarge
  · rw [Nat.cast_mul]
    calc
      _ ≤ (2 * d) * p := mul_le_mul hS hκ (Nat.cast_nonneg _) (by positivity)
      _ ≤ (3 * d) * (p + 1) :=
        mul_le_mul (by linarith) (by linarith) hp (by positivity)
      _ ≤ _ := hlarge

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SquareStructureHeight
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : F.layer 2 = Submodule.span ℚ (e '' {i | 2 ≤ ω i}))

theorem adaptedSquareBasis_bracket_repr_inl (x y : F.squareLieSubalgebra) (k : ι) :
    (F.adaptedSquareBasis e ω hF).repr ⁅x, y⁆ (Sum.inl k) = e.repr ⁅x.val.2, y.val.2⁆ k := by
  change (F.squareBasis e _).repr ⁅x, y⁆ (Sum.inl k) = _
  rw [F.squareBasis_repr_inl]
  rfl

theorem adaptedSquareBasis_bracket_repr_inr (x y : F.squareLieSubalgebra) (k : {i // 2 ≤ ω i}) :
    (F.adaptedSquareBasis e ω hF).repr ⁅x, y⁆ (Sum.inr k) =
      e.repr (⁅x.val.1, y.val.1⁆ - ⁅x.val.2, y.val.2⁆) k.val := by
  change (F.squareBasis e _).repr ⁅x, y⁆ (Sum.inr k) = _
  rw [F.squareBasis_repr_inr, supportedSubmoduleBasis_repr]
  rfl

theorem adaptedSquareBasis_structure_height {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (a b k : ι ⊕ {i // 2 ≤ ω i}) :
    RationalHeightLE ((F.adaptedSquareBasis e ω hF).repr
      ⁅F.adaptedSquareBasis e ω hF a, F.adaptedSquareBasis e ω hF b⁆ k) H := by
  rcases a with i | i <;> rcases b with j | j <;> rcases k with k | k
  · rw [F.adaptedSquareBasis_bracket_repr_inl, F.adaptedSquareBasis_inl, F.adaptedSquareBasis_inl]
    exact hc i j k
  · rw [F.adaptedSquareBasis_bracket_repr_inr, F.adaptedSquareBasis_inl, F.adaptedSquareBasis_inl]
    simpa only [sub_self, map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
  · rw [F.adaptedSquareBasis_bracket_repr_inl, F.adaptedSquareBasis_inl, F.adaptedSquareBasis_inr]
    simpa only [lie_zero, map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
  · rw [F.adaptedSquareBasis_bracket_repr_inr, F.adaptedSquareBasis_inl, F.adaptedSquareBasis_inr]
    simpa only [lie_zero, sub_zero] using hc i j.val k.val
  · rw [F.adaptedSquareBasis_bracket_repr_inl, F.adaptedSquareBasis_inr, F.adaptedSquareBasis_inl]
    simpa only [zero_lie, map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
  · rw [F.adaptedSquareBasis_bracket_repr_inr, F.adaptedSquareBasis_inr, F.adaptedSquareBasis_inl]
    simpa only [zero_lie, sub_zero] using hc i.val j k.val
  · rw [F.adaptedSquareBasis_bracket_repr_inl, F.adaptedSquareBasis_inr, F.adaptedSquareBasis_inr]
    simpa only [lie_zero, map_zero, Finsupp.zero_apply] using rationalHeightLE_zero hH
  · rw [F.adaptedSquareBasis_bracket_repr_inr, F.adaptedSquareBasis_inr, F.adaptedSquareBasis_inr]
    simpa only [lie_zero, sub_zero] using hc i.val j.val k.val

variable (F : NilpotentLieFiltration L (s + 1))

theorem reducedSquareBasis_structure_height
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))
    {H : ℕ} (hH : 1 ≤ H) (hc : ∀ i j k, RationalHeightLE (e.repr ⁅e i, e j⁆ k) H)
    (a b k : ReducedSquareBasisIndex s ω) :
    RationalHeightLE ((F.reducedSquareBasis e ω hF).repr
      ⁅F.reducedSquareBasis e ω hF a, F.reducedSquareBasis e ω hF b⁆ k) H := by
  change RationalHeightLE (lieStructureConstants (F.reducedSquareBasis e ω hF) a b k) H
  have hspan : (F.squareFiltration.layerIdeal (s + 1)).toSubmodule = Submodule.span ℚ
      (F.adaptedSquareBasis e ω (hF 2) '' {i | s + 1 ≤ squareBasisWeight ω i}) :=
    F.adaptedSquareBasis_layers e ω hF (s + 1)
  have he : lieStructureConstants (F.reducedSquareBasis e ω hF) a b k =
      lieStructureConstants (F.adaptedSquareBasis e ω (hF 2)) a.val b.val k.val :=
    supportedQuotientBasis_lieStructure (F.adaptedSquareBasis e ω (hF 2))
      (F.squareFiltration.layerIdeal (s + 1)) {i | s + 1 ≤ squareBasisWeight ω i} hspan a b k
  rw [he]
  exact F.adaptedSquareBasis_structure_height e ω (hF 2) hH hc a.val b.val k.val

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FirstCoefficientLatticeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

theorem exists_lattice_ready_firstCoefficient_basis
    {σ ι E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (ω : ι → ℕ) (rows : Fin d → FirstCoefficientIndex (fun _ : σ => 1) ω)
    (b : Basis (Fin d) ℝ E) :
    ∃ (e : Equiv.Perm (Fin d)) (a : ℕ), a ≤ d ∧
      (∀ i, i.val < a ↔ (rows (e i)).val.1 = 0) ∧
      ∀ (f : E ≃ₗ[ℝ] E),
        (∀ i j, ω (rows i).val.2 ≤ ω (rows j).val.2 →
          LinearMap.toMatrix b b f.toLinearMap i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j) →
        let b' := b.reindex e.symm
        let A := b'.equivFun.symm.trans (f.trans b'.equivFun)
        (∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0) ∧
        (∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1) ∧
        (∀ i j, i.val < a → j.val < a →
          (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin d) (Fin d) ℝ) i j) := by
  obtain ⟨e, a, ha, hm, hz⟩ := exists_sorted_firstCoefficient_rows ω rows
  refine ⟨e, a, ha, hz, ?_⟩
  intro f hf
  dsimp only
  simp only [basis_coordinate_linearEquiv_matrix]
  have hfirst (i) (hi : i.val < a) : ω (rows (e i)).val.2 = 1 :=
    (firstCoefficientIndex_zero_iff_grade_one ω (rows (e i))).mp ((hz i).mp hi)
  exact ⟨sorted_basis_upper_zero b (fun i => ω (rows i).val.2) f.toLinearMap hf e hm,
    sorted_basis_diagonal_one b (fun i => ω (rows i).val.2) f.toLinearMap hf e,
    sorted_basis_initial_identity b (fun i => ω (rows i).val.2) f.toLinearMap hf e hfirst⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.GlobalErrorSplittingBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_global_error_budget (a c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ b : ℝ, 0 ≤ b →
      let B := (b + a) ^ a
      let F := (B + c) ^ c
      let Q := 3 * b + B + F + 3
      B ≤ (b + C) ^ C ∧ productNiltestBudget (3 * Q + 4) ≤ (b + C) ^ C := by
  obtain ⟨e, _, hproduct⟩ := exists_productNiltestBudget_bound
  let X : Polynomial ℕ := Polynomial.X
  let B₀ := (X + Polynomial.C a) ^ a
  let F₀ := (B₀ + Polynomial.C c) ^ c
  let Q₀ := 3 * X + B₀ + F₀ + 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (B₀ + (3 * Q₀ + 4 + Polynomial.C e) ^ e)
  refine ⟨C, hC, ?_⟩
  intro b hb B F Q
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hpoly : B + (3 * Q + 4 + e) ^ e ≤ (b + C) ^ C := by
    simpa [X, B₀, F₀, Q₀, B, F, Q, Polynomial.eval₂_pow] using hbudget b hb
  have hnon : 0 ≤ (3 * Q + 4 + e) ^ e := by positivity
  exact ⟨by linarith, (hproduct _ (by positivity)).trans (by linarith)⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SquareFastKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (w : σ → ℕ)
  (W : LieSubalgebra ℚ (F.squareFiltration.PolynomialSymbol w))

noncomputable def squareFastDiagonalSubalgebra : LieSubalgebra ℚ (F.PolynomialSymbol w) :=
  W.map (F.squareSndSymbolMap w)

noncomputable def squareFastRelativeSubmodule : Submodule ℚ (F.squareFiltration.PolynomialSymbol w) :=
  W.toSubmodule ⊓ (F.squareSndSymbolMap w).ker.toSubmodule

theorem squareFastRelative_lie_eq_zero (hw : ∀ i, 0 < w i)
    {v z : F.squareFiltration.PolynomialSymbol w}
    (hv : v ∈ F.squareFastRelativeSubmodule w W) (hz : z ∈ F.squareFastRelativeSubmodule w W) :
    ⁅v, z⁆ = 0 := F.squareSndSymbolKernel_lie_eq_zero w hw hv.2 hz.2

theorem squareFastRelative_action_mem (hw : ∀ i, 0 < w i)
    {u : F.PolynomialSymbol w} (hu : u ∈ F.squareFastDiagonalSubalgebra w W)
    {v : F.squareFiltration.PolynomialSymbol w} (hv : v ∈ F.squareFastRelativeSubmodule w W) :
    ⁅F.squareDiagonalSymbolMap w u, v⁆ ∈ F.squareFastRelativeSubmodule w W := by
  obtain ⟨x, hx, hxu⟩ := hu
  change F.squareSndSymbolMap w x = u at hxu
  have hk : F.squareSndSymbolMap w (x - F.squareDiagonalSymbolMap w u) = 0 := by
    rw [map_sub, F.squareSndSymbolMap_diagonal, hxu, sub_self]
  have hbracket := F.squareSndSymbolKernel_lie_eq_zero w hw hk hv.2
  rw [sub_lie] at hbracket
  have he := sub_eq_zero.mp hbracket
  constructor
  · rw [← he]
    exact W.lie_mem hx hv.1
  · change F.squareSndSymbolMap w ⁅F.squareDiagonalSymbolMap w u, v⁆ = 0
    rw [LieHom.map_lie, F.squareSndSymbolMap_diagonal, show F.squareSndSymbolMap w v = 0 from hv.2,
      lie_zero]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeEqualDimension
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d k : ℕ}

def castDimension (D : RationalFilteredNilmanifold L s d) (h : d = k) :
    RationalFilteredNilmanifold L s k := h ▸ D

theorem castDimension_geometry (D : RationalFilteredNilmanifold L s d) (h : d = k) (p : ℝ) :
    (D.castDimension h).GeometryComplexityLE p ↔ D.GeometryComplexityLE p := by
  cases h
  rfl

namespace Niltest

variable {σ : Type*} {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

noncomputable def castDimension (T : D.Niltest w) (h : d = k) : (D.castDimension h).Niltest w := by
  cases h
  exact T

theorem castDimension_normBound (T : D.Niltest w) (h : d = k) :
    (T.castDimension h).normBound = T.normBound := by
  cases h
  rfl

theorem castDimension_eval (T : D.Niltest w) (h : d = k) (x : σ → ℤ) :
    (T.castDimension h).eval x = T.eval x := by
  cases h
  rfl

theorem castDimension_complexity (T : D.Niltest w) (h : d = k) (p : ℝ) :
    (T.castDimension h).ComplexityLE p ↔ T.ComplexityLE p := by
  cases h
  rfl

theorem castDimension_unit_interval (T : D.Niltest w) (h : d = k) :
    (T.castDimension h).UnitIntervalValued ↔ T.UnitIntervalValued := by
  cases h
  rfl

end Niltest
end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeOptionProductBudget
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped NNReal

theorem exists_optionProductMetric_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
      (d : Option ι → ℕ) {p : ℝ},
      0 ≤ p → (Fintype.card (Option ι) : ℝ) ≤ p → (∀ i, (d i : ℝ) ≤ p) →
      (((1 + productMetricBound (fun i => d (some i))) * productMetricBound d : ℝ≥0) : ℝ) ≤
        Real.exp ((p + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let T := 2 * X * (X ^ 2 + X + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((1 + T) * T)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ d p hp hι hd
  have hι' : (Fintype.card ι : ℝ) ≤ p := by
    simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one] at hι
    linarith
  have hfull := productMetricBound_le d hp hι hd
  have hrest := productMetricBound_le (fun i => d (some i)) hp hι' (fun i => hd (some i))
  have hpoly : (1 + 2 * p * (p ^ 2 + p + 1)) * (2 * p * (p ^ 2 + p + 1)) ≤
      (p + C) ^ C := by
    simpa [T, X, Polynomial.eval₂_pow] using hbudget p hp
  calc
    _ ≤ (1 + 2 * p * (p ^ 2 + p + 1)) * (2 * p * (p ^ 2 + p + 1)) := by
      push_cast
      gcongr
    _ ≤ (p + C) ^ C := hpoly
    _ ≤ Real.exp ((p + C) ^ C) := by linarith [Real.add_one_le_exp ((p + C) ^ C)]

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineKernelEndpointGeometry
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {J I : Type*} [Fintype J] [Fintype I]

def affineCubeTuple (lower width : J → ℝ) (x : J → Option I → ℝ) : J → Option I → ℝ :=
  fun j i => (if i = none then lower j else 0) + width j * x j i

theorem affineCubeTuple_lipschitz (lower width : J → ℝ) (K : ℝ≥0)
    (hw : ∀ j, |width j| ≤ K) : LipschitzWith K (affineCubeTuple (I := I) lower width) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
  intro j
  apply (dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mpr
  intro i
  simp only [affineCubeTuple, dist_add_left, Real.dist_eq, ← mul_sub, abs_mul]
  simpa only [Real.dist_eq] using mul_le_mul (hw j)
    ((dist_le_pi_dist (x j) (y j) i).trans (dist_le_pi_dist x y j))
    dist_nonneg K.coe_nonneg

theorem affineCubeTuple_width_dist (lower w v : J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ j, |w j - v j| ≤ ε) (x : J → Option I → ℝ) (hx : ‖x‖ ≤ 1) :
    dist (affineCubeTuple lower w x) (affineCubeTuple lower v x) ≤ ε := by
  apply (dist_pi_le_iff hε).mpr
  intro j
  apply (dist_pi_le_iff hε).mpr
  intro i
  have hxj : |x j i| ≤ 1 := by
    exact (norm_le_pi_norm (x j) i).trans ((norm_le_pi_norm x j).trans hx)
  simp only [affineCubeTuple, dist_add_left, Real.dist_eq, ← sub_mul, abs_mul]
  exact (mul_le_mul (hw j) hxj (abs_nonneg _) hε).trans_eq (mul_one _)

theorem affineCubeTuple_integral_width_error [DecidableEq I]
    (lower w v : J → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (hw : ∀ j, |w j - v j| ≤ ε)
    (φ : (J → Option I → ℝ) → ℝ) {K : ℝ≥0} {A : ℝ}
    (hφ : LipschitzWith K φ) (_hA : 0 ≤ A) (hb : ∀ x, ‖φ x‖ ≤ A) :
    |(∫ x, φ (affineCubeTuple lower w x) ∂scalarCubeProductMeasure J I) -
      ∫ x, φ (affineCubeTuple lower v x) ∂scalarCubeProductMeasure J I| ≤ K * ε := by
  have hm (v : J → ℝ) : Measurable (affineCubeTuple (I := I) lower v) := by
    unfold affineCubeTuple
    fun_prop
  have hi (v : J → ℝ) : Integrable (fun x => φ (affineCubeTuple lower v x)) (scalarCubeProductMeasure J I) :=
    Integrable.mono' (integrable_const A) (hφ.continuous.measurable.comp (hm v)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => hb _))
  rw [← integral_sub (hi w) (hi v)]
  have he : ∀ᵐ x ∂scalarCubeProductMeasure J I,
      ‖φ (affineCubeTuple lower w x) - φ (affineCubeTuple lower v x)‖ ≤ K * ε := by
    filter_upwards [scalarCubeProductMeasure_ae_closedBall J I] with x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [← dist_eq_norm]
    exact (hφ.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (affineCubeTuple_width_dist lower w v hε hw x hx) K.coe_nonneg)
  have ht := norm_integral_le_of_norm_le (integrable_const ((K : ℝ) * ε) (μ := scalarCubeProductMeasure J I)) he
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using ht

theorem affineCubeTuple_residue_riemann [DecidableEq J] [DecidableEq I]
    (H M : J → ℕ) (hH : ∀ j, 0 < H j) (modulus : J → Option I → ℕ)
    (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant I * ((M j : ℝ) / H j) < volume.real (scalarCubeDomain I))
    (lower w v : J → ℝ) (W : ℝ≥0) (hw : ∀ j, |w j| ≤ W)
    {ε : ℝ} (hε : 0 ≤ ε) (hwidth : ∀ j, |w j - v j| ≤ ε)
    (φ : (J → Option I → ℝ) → ℝ) {K : ℝ≥0} {A : ℝ}
    (hφ : LipschitzWith K φ) (hA : 0 ≤ A) (hb : ∀ x, ‖φ x‖ ≤ A) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (H j) (M j) (hH j)
      (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (affineCubeTuple lower w (fun j i => (z j i : ℝ) / H j))) -
      ∫ x, φ (affineCubeTuple lower v x) ∂scalarCubeProductMeasure J I| ≤
      (2 * A * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K * W) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  have htest := hφ.comp (affineCubeTuple_lipschitz lower w W hw)
  have he := scalarCubeResidueWeights_pi_riemann H M hH modulus residue hm hmM hsize hsmall
    (φ ∘ affineCubeTuple lower w) htest hA (fun x => hb _)
  have hi := affineCubeTuple_integral_width_error lower w v hε hwidth φ hφ hA hb
  exact (abs_sub_le _ _ _).trans (add_le_add he hi)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators NNReal Classical
variable {G : Type*} [Fintype G]

noncomputable def affineKernelContinuousPoint (lower : G → ℝ) (step S : ℝ) (H : G → ℕ)
    (x : G → Option Empty → ℝ) : G → ℝ :=
  fun g => (lower g + step * ((H g - 1 : ℕ) : ℝ) * x g none) / S

noncomputable def affineKernelDiscretePoint (lower : G → ℝ) (step S : ℝ) {H : G → ℕ}
    (z : ∀ g, IntegerScalarCubeBox Empty (H g)) : G → ℝ :=
  fun g => (lower g + step * (z g none : ℝ)) / S

theorem affineKernelContinuousPoint_lipschitz (lower : G → ℝ) (step S : ℝ) (H : G → ℕ)
    (hS : 0 < S) (hstep : 0 ≤ step)
    (hspan : ∀ g, step * ((H g - 1 : ℕ) : ℝ) ≤ S) :
    LipschitzWith 1 (affineKernelContinuousPoint lower step S H) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro g
  have hw0 : 0 ≤ step * ((H g - 1 : ℕ) : ℝ) := mul_nonneg hstep (Nat.cast_nonneg _)
  have hw : step * ((H g - 1 : ℕ) : ℝ) / S ≤ 1 := (div_le_one hS).mpr (hspan g)
  have hx : |x g none - y g none| ≤ dist x y :=
    (dist_le_pi_dist (x g) (y g) none).trans (dist_le_pi_dist x y g)
  change |(lower g + step * ((H g - 1 : ℕ) : ℝ) * x g none) / S -
      (lower g + step * ((H g - 1 : ℕ) : ℝ) * y g none) / S| ≤ _
  rw [← sub_div, add_sub_add_left_eq_sub, ← mul_sub, abs_div, abs_mul,
    abs_of_nonneg hw0, abs_of_pos hS]
  calc
    _ = (step * ((H g - 1 : ℕ) : ℝ) / S) * |x g none - y g none| := by ring
    _ ≤ 1 * dist x y := mul_le_mul hw hx (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem affineKernelEndpoint_dist_le (lower : G → ℝ) (step S : ℝ) (H : G → ℕ)
    (hH : ∀ g, 0 < H g) (hS : 0 < S) (hstep : 0 ≤ step)
    (hspan : ∀ g, step * ((H g - 1 : ℕ) : ℝ) ≤ S)
    (z : ∀ g, IntegerScalarCubeBox Empty (H g))
    (hz : (FiniteProbabilityWeights.pi
      (fun g => integerScalarCubeWeights Empty (H g) (hH g))).weight z ≠ 0) :
    dist (affineKernelDiscretePoint lower step S z)
      (affineKernelContinuousPoint lower step S H (fun g i => (z g i : ℝ) / H g)) ≤
        ∑ g, (1 : ℝ) / H g := by
  have hsum : 0 ≤ ∑ g, (1 : ℝ) / H g := Finset.sum_nonneg (fun g _ => by positivity)
  apply (dist_pi_le_iff hsum).mpr
  intro g
  have hz' := integerScalarCubePi_root_real_bounds H hH z hz g
  have he := affineKernelEndpoint_error_nat (lower g) (hH g) hS hz'.1 hz'.2 hstep (hspan g)
  change |(lower g + step * (z g none : ℝ)) / S -
    (lower g + step * ((H g - 1 : ℕ) : ℝ) * ((z g none : ℝ) / H g)) / S| ≤ _
  exact he.trans (Finset.single_le_sum (f := fun j => (1 : ℝ) / H j)
    (fun j _ => by positivity) (Finset.mem_univ g))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProgressionTupleSliceRiemann
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {J I : Type*} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

theorem progressionTuple_residue_riemann
    (L step H M : J → ℕ) (c : J → ℤ)
    (hL : ∀ j, 0 < L j) (hstep : ∀ j, 0 < step j) (hH : ∀ j, 2 ≤ H j)
    {δ : ℝ} (hδ : 0 < δ)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
    (hdense : ∀ j, δ * L j ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ))
    (modulus : J → Option I → ℕ) (residue : ∀ j i, ZMod (modulus j i))
    (hm : ∀ j i, 0 < modulus j i) (hmM : ∀ j i, modulus j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I + 1) * M j ≤ H j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant I * ((M j : ℝ) / H j) < volume.real (scalarCubeDomain I))
    {ε : ℝ} (hε : 0 ≤ ε) (hmesh : ∀ j, (step j : ℝ) / L j ≤ ε)
    (φ : (J → Option I → ℝ) → ℝ) {K : ℝ≥0} {A : ℝ}
    (hφ : LipschitzWith K φ) (hA : 0 ≤ A) (hb : ∀ x, ‖φ x‖ ≤ A) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (H j) (M j)
        (by have := hH j; omega) (modulus j) (residue j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (fun j i =>
          ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (z j i : ℝ)) / L j)) -
      ∫ x, φ (affineCubeTuple (fun j => (c j : ℝ) / L j)
        (fun j => (step j : ℝ) * ((H j : ℝ) - 1) / L j) x) ∂scalarCubeProductMeasure J I| ≤
      (2 * A * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K * 2) *
        ∑ j, (M j : ℝ) / H j + K * ε := by
  have hHp (j) : 0 < H j := by have := hH j; omega
  let lower := fun j => (c j : ℝ) / L j
  let w := fun j => (step j : ℝ) * H j / L j
  let v := fun j => (step j : ℝ) * ((H j : ℝ) - 1) / L j
  have hw (j) : |w j| ≤ (2 : ℝ≥0) := by
    have he := (progression_slice_geometry (c j) (hL j) (hstep j) (hH j) hδ (hsubset j) (hdense j)).2.1
    dsimp only [w]
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (by exact_mod_cast hL j : (0 : ℝ) < L j)).mpr
    simpa only [Nat.cast_mul, NNReal.coe_ofNat] using he.le
  have hv (j) : |w j - v j| ≤ ε := by
    have he : w j - v j = (step j : ℝ) / L j := by dsimp [w, v]; ring
    rw [he, abs_of_nonneg (by positivity)]
    exact hmesh j
  have he := affineCubeTuple_residue_riemann H M hHp modulus residue hm hmM hsize hsmall
    lower w v 2 hw hε hv φ hφ hA hb
  have hid (z : ∀ j, IntegerScalarCubeBox I (H j)) :
      affineCubeTuple lower w (fun j i => (z j i : ℝ) / H j) =
        fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (z j i : ℝ)) / L j := by
    funext j i
    have hH0 : (H j : ℝ) ≠ 0 := by exact_mod_cast (hHp j).ne'
    dsimp only [affineCubeTuple, lower, w]
    split_ifs <;> field_simp
    ring
  simp_rw [hid] at he
  exact he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointMixedCoefficientComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem mixedFactor_product_error {I Q : Type*} [Fintype I] [Fintype Q]
    (g : I → ℝ) (a f m : Q → ℝ) {C G ε : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hg : ∀ i, |g i| ≤ C) (hf : ∀ q, |f q| ≤ C)
    (hm : ∀ q, |m q| ≤ G) (he : ∀ q, |a q-m q*f q| ≤ ε) :
    |(∏ i, g i)*(∏ q, a q) - (∏ q, m q)*((∏ i, g i)*(∏ q, f q))| ≤
      C^Fintype.card I * (Fintype.card Q*ε*(1+G*C+ε)^Fintype.card Q) := by
  have hprod := finiteProduct_cap (fun i (_ : Unit) => g i) hC (fun i _ => hg i) ()
  have herr := masked_product_error a f m hC hG hε hf hm he
  calc
    _ = |∏ i, g i| * |(∏ q, a q)-(∏ q, m q)*(∏ q, f q)| := by
      rw [← abs_mul]
      congr 1
      ring
    _ ≤ _ := mul_le_mul hprod herr (abs_nonneg _) (pow_nonneg hC _)

theorem mixedFactor_average_comparison {Ω I Q : Type*}
    [Fintype Ω] [Fintype I] [Fintype Q]
    (p : FiniteProbabilityWeights Ω) (g : Ω → I → ℝ) (a f : Ω → Q → ℝ)
    (m : Q → ℝ) {C G ε η target : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hg : ∀ ω, p.weight ω ≠ 0 → ∀ i, |g ω i| ≤ C)
    (hf : ∀ ω, p.weight ω ≠ 0 → ∀ q, |f ω q| ≤ C)
    (hm : ∀ q, 0 ≤ m q ∧ m q ≤ G)
    (he : ∀ ω, p.weight ω ≠ 0 → ∀ q, |a ω q-m q*f ω q| ≤ ε)
    (hquad : |p.mean (fun ω => (∏ i, g ω i)*(∏ q, f ω q))-target| ≤ η) :
    |p.mean (fun ω => (∏ i, g ω i)*(∏ q, a ω q))-(∏ q, m q)*target| ≤
      C^Fintype.card I * (Fintype.card Q*ε*(1+G*C+ε)^Fintype.card Q) +
        G^Fintype.card Q*η := by
  have hm0 : 0 ≤ ∏ q, m q := Finset.prod_nonneg (fun q _ => (hm q).1)
  have hmG : (∏ q, m q) ≤ G^Fintype.card Q := by
    calc
      _ ≤ ∏ _q : Q, G := Finset.prod_le_prod₀ (fun q _ => (hm q).1) (fun q _ => (hm q).2)
      _ = _ := by simp
  apply finiteMean_masked_comparison_of_support p _ _ hm0 hmG hη _ hquad
  intro ω hω
  exact mixedFactor_product_error (g ω) (a ω) (f ω) m hC hG hε (hg ω hω) (hf ω hω)
    (fun q => by rw [abs_of_nonneg (hm q).1]; exact (hm q).2) (he ω hω)

theorem mixedFactor_principalTuple_comparison {I Q D α : Type*}
    [Fintype I] [Fintype Q] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (modulus : ℕ) (hm : 0 < modulus)
    (r : PrincipalTupleIndex B h → Option α → ZMod modulus)
    (hsize : ∀ j, (Fintype.card α+1)*modulus ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((modulus : ℝ)/L j) <
      volume.real (scalarCubeDomain α))
    (g : (JointBlockParameter B h α → ℝ) → I → ℝ)
    (a : PrincipalIntegerTuples B h α L → Q → ℝ)
    (f : (JointBlockParameter B h α → ℝ) → Q → ℝ) (m : Q → ℝ)
    (C K : ℝ≥0) (hC : 1 ≤ C) {G ε : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hg : ∀ y i, |g y i| ≤ C) (hf : ∀ y q, |f y q| ≤ C)
    (hgLip : ∀ i, LipschitzOnWith K (fun y => g y i) (Metric.closedBall 0 1))
    (hfLip : ∀ q, LipschitzOnWith K (fun y => f y q) (Metric.closedBall 0 1))
    (hmask : ∀ q, 0 ≤ m q ∧ m q ≤ G)
    (he : ∀ y, (principalResidueWeights B h L hL modulus hm r hsize).weight y ≠ 0 →
      ∀ q, |a y q-m q*f (principalTupleNormalized L y) q| ≤ ε) :
    |(principalResidueWeights B h L hL modulus hm r hsize).mean
      (fun y => (∏ i, g (principalTupleNormalized L y) i)*(∏ q, a y q)) -
      (∏ q, m q)*(∫ y, (∏ i, g y i)*(∏ q, f y q) ∂jointBooleanSource h)| ≤
        (C : ℝ)^Fintype.card I * (Fintype.card Q*ε*(1+G*C+ε)^Fintype.card Q) +
          G^Fintype.card Q * jointTupleQuadratureError (α := α) B h
            (Fintype.card I+Fintype.card Q) C K L modulus := by
  let factors : I ⊕ Q → (JointBlockParameter B h α → ℝ) → ℝ :=
    Sum.elim (fun i y => g y i) (fun q y => f y q)
  have hLip : ∀ j, LipschitzOnWith K (factors j) (Metric.closedBall 0 1) := by
    intro j
    cases j with
    | inl i => exact hgLip i
    | inr q => exact hfLip q
  have hcap : ∀ j y, |factors j y| ≤ C := by
    intro j y
    cases j with
    | inl i => exact hg y i
    | inr q => exact hf y q
  have hquad := sharedTupleProduct_riemann B h L hL modulus hm r hsize hsmall
    factors C K hC hLip hcap
  simp only [Fintype.prod_sum_type, factors, Sum.elim_inl, Sum.elim_inr,
    Fintype.card_sum] at hquad
  exact mixedFactor_average_comparison _ (fun y => g (principalTupleNormalized L y))
    a (fun y => f (principalTupleNormalized L y)) m C.coe_nonneg hG hε
    ((abs_nonneg _).trans hquad) (fun y _ => hg _) (fun y _ => hf _) hmask he hquad

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem jointMixedCoefficient_principalTuple_comparison {I Q D α : Type*}
    [Fintype I] [Fintype Q] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {Y : I → Type*} {X : Q → Type*}
    [∀ q, Countable (X q)] [∀ q, MeasurableSpace (X q)]
    [∀ q, MeasurableSingletonClass (X q)]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (modulus : ℕ) (hm : 0 < modulus)
    (r : PrincipalTupleIndex B h → Option α → ZMod modulus)
    (hsize : ∀ j, (Fintype.card α+1)*modulus ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((modulus : ℝ)/L j) <
      volume.real (scalarCubeDomain α))
    (g : (JointBlockParameter B h α → ℝ) → ∀ i, Y i → ℝ)
    (p : PrincipalIntegerTuples B h α L → ∀ q, PMF (X q)) (S : Q → ℝ)
    (f : (JointBlockParameter B h α → ℝ) → ∀ q, X q → ℝ) (m : ∀ q, X q → ℝ)
    (C K : ℝ≥0) (hC : 1 ≤ C) {G ε : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hg : ∀ y i v, |g y i v| ≤ C) (hf : ∀ y q x, |f y q x| ≤ C)
    (hgLip : ∀ i v, LipschitzOnWith K (fun y => g y i v) (Metric.closedBall 0 1))
    (hfLip : ∀ q x, LipschitzOnWith K (fun y => f y q x) (Metric.closedBall 0 1))
    (hmask : ∀ q x, 0 ≤ m q x ∧ m q x ≤ G)
    (he : ∀ y, (principalResidueWeights B h L hL modulus hm r hsize).weight y ≠ 0 →
      ∀ q x, |S q*(p y q x).toReal-m q x*f (principalTupleNormalized L y) q x| ≤ ε)
    (v : ∀ i, Y i) (x : ∀ q, X q) :
    |(principalResidueWeights B h L hL modulus hm r hsize).mean
      (fun y => (∏ i, g (principalTupleNormalized L y) i (v i)) *
        ((∏ q, S q)*(dependentProductPMF (p y) x).toReal)) -
      (∏ q, m q (x q))*(∫ y, (∏ i, g y i (v i))*(∏ q, f y q (x q)) ∂jointBooleanSource h)| ≤
        (C : ℝ)^Fintype.card I * (Fintype.card Q*ε*(1+G*C+ε)^Fintype.card Q) +
          G^Fintype.card Q * jointTupleQuadratureError (α := α) B h
            (Fintype.card I+Fintype.card Q) C K L modulus := by
  simp_rw [dependentProductPMF_scaled]
  exact mixedFactor_principalTuple_comparison B h L hL modulus hm r hsize hsmall
    (fun y i => g y i (v i)) (fun y q => S q*(p y q (x q)).toReal)
    (fun y q => f y q (x q)) (fun q => m q (x q)) C K hC hG hε
    (fun y i => hg y i (v i)) (fun y q => hf y q (x q))
    (fun i => hgLip i (v i)) (fun q => hfLip q (x q))
    (fun q => hmask q (x q)) (fun y hy q => he y hy q (x q))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProgressionTupleSliceSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

namespace FiniteProbabilityWeights

theorem condition_weight_pos_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FiniteProbabilityWeights Ω) (S : Finset Ω) (hS : 0 < p.mass S) (x : Ω) :
    0 < (p.condition S hS).weight x ↔ x ∈ S ∧ 0 < p.weight x := by
  change 0 < (if x ∈ S then p.weight x else 0) / p.mass S ↔ _
  rw [lt_div_iff₀ hS, zero_mul]
  by_cases hx : x ∈ S <;> simp [hx]

theorem pi_weight_pos_component {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (x : ∀ j, Ω j) (hx : 0 < (pi p).weight x) (j : J) : 0 < (p j).weight (x j) := by
  apply lt_of_le_of_ne ((p j).nonneg (x j))
  intro he
  have hz : (pi p).weight x = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ j) he.symm
  linarith

end FiniteProbabilityWeights

theorem scalarCubeResidueWeights_cube_support (I : Type*) [Fintype I] [DecidableEq I]
    (H M : ℕ) (hH : 0 < H) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ H) (z : IntegerScalarCubeBox I H)
    (hz : 0 < (scalarCubeResidueWeights I H M hH m r hm hmM hsize).weight z) :
    IntegerScalarCube H (fun i => (z i : ℤ)) := by
  have h1 := (FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ z).mp hz
  have h2 := (FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ z).mp h1.2
  exact (mem_integerScalarCubeSet H z).mp h2.1

theorem integerScalarCube_endpoint_normalized_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    {H : ℕ} (hH : 2 ≤ H) (z : Option I → ℤ) (hz : IntegerScalarCube H z) :
    ‖fun i => (z i : ℝ) / ((H : ℝ) - 1)‖ ≤ 1 := by
  have hH2 : (2 : ℝ) ≤ H := by exact_mod_cast hH
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hi := integerScalarCube_coordinates hz i
  have hzi : -(H : ℤ) + 1 ≤ z i ∧ z i ≤ (H : ℤ) - 1 := by omega
  have hr : |(z i : ℝ)| ≤ (H : ℝ) - 1 := by
    apply abs_le.mpr
    have hl : -(H : ℝ) + 1 ≤ (z i : ℝ) := by exact_mod_cast hzi.1
    have hu : (z i : ℝ) ≤ (H : ℝ) - 1 := by exact_mod_cast hzi.2
    constructor <;> linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < (H : ℝ) - 1)]
  exact (div_le_one (by linarith)).mpr hr

theorem affineCubeTuple_norm_le {J I : Type*} [Fintype J] [Fintype I]
    (lower width : J → ℝ) (hw : ∀ j, |lower j| + |width j| ≤ 1)
    (x : J → Option I → ℝ) (hx : ‖x‖ ≤ 1) : ‖affineCubeTuple lower width x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hxi : |x j i| ≤ 1 :=
    (norm_le_pi_norm (x j) i).trans ((norm_le_pi_norm x j).trans hx)
  have hc : |if i = none then lower j else 0| ≤ |lower j| := by
    split_ifs <;> simp
  exact (abs_add_le _ _).trans ((add_le_add hc
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hxi (abs_nonneg _)))).trans
      (by simpa using hw j))

theorem progressionTuple_norm_le {J I : Type*} [Fintype J] [Fintype I] [DecidableEq I]
    (L step H : J → ℕ) (c : J → ℤ) (hH : ∀ j, 2 ≤ H j)
    (hw : ∀ j, |(c j : ℝ) / L j| + |(step j : ℝ) * ((H j : ℝ) - 1) / L j| ≤ 1)
    (z : ∀ j, IntegerScalarCubeBox I (H j))
    (hz : ∀ j, IntegerScalarCube (H j) (fun i => (z j i : ℤ))) :
    ‖fun j i => ((if i = none then (c j : ℝ) else 0) + (step j : ℝ) * (z j i : ℝ)) / L j‖ ≤ 1 := by
  have hn : ‖fun j i => (z j i : ℝ) / ((H j : ℝ) - 1)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    exact integerScalarCube_endpoint_normalized_norm_le (hH j) _ (hz j)
  have he := affineCubeTuple_norm_le (fun j => (c j : ℝ) / L j)
    (fun j => (step j : ℝ) * ((H j : ℝ) - 1) / L j) hw _ hn
  convert he using 2
  funext j i
  have hd : (H j : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ H j := by exact_mod_cast hH j
    linarith
  dsimp only [affineCubeTuple]
  split_ifs <;> field_simp
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ContainedProgressionCubeMap
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem integerScalarCube_progression {I : Type*} [Fintype I] [DecidableEq I]
    {L H step : ℕ} (c : ℤ)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (z : Option I → ℤ) (hz : IntegerScalarCube H z) :
    IntegerScalarCube L (fun i => (if i = none then c else 0) + (step : ℤ) * z i) := by
  intro t
  have ht : c + (step : ℤ) * integerScalarCubeValue z t ∈
      integerProgressionSupport c (step : ℤ) H := by
    rw [integerProgressionSupport, mem_translateSupport]
    apply Finset.mem_image.mpr
    refine ⟨integerScalarCubeValue z t, Finset.mem_Ico.mpr (hz t), ?_⟩
    change (step : ℤ) * integerScalarCubeValue z t = _
    ring
  have he : integerScalarCubeValue
      (fun i => (if i = none then c else 0) + (step : ℤ) * z i) t =
      c + (step : ℤ) * integerScalarCubeValue z t := by
    simp only [integerScalarCubeValue, ite_true, Option.some_ne_none, ite_false,
      zero_add, Finset.mul_sum, mul_add]
    ring
  rw [he]
  exact Finset.mem_Ico.mp (hsubset ht)

noncomputable def containedProgressionCubeMap (I : Type*) [Fintype I] [DecidableEq I]
    (L H step : ℕ) (c : ℤ) (hL : 0 < L)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (z : IntegerScalarCubeBox I H) : IntegerScalarCubeBox I L :=
  if hz : IntegerScalarCube H (fun i => (z i : ℤ)) then
    fun i => ⟨(if i = none then c else 0) + (step : ℤ) * (z i : ℤ),
      Finset.mem_Ico.mpr ⟨(integerScalarCube_coordinates
        (integerScalarCube_progression c hsubset _ hz) i).1.le,
        (integerScalarCube_coordinates (integerScalarCube_progression c hsubset _ hz) i).2⟩⟩
  else fun _ => ⟨0, Finset.mem_Ico.mpr (by constructor <;> omega)⟩

theorem containedProgressionCubeMap_value (I : Type*) [Fintype I] [DecidableEq I]
    (L H step : ℕ) (c : ℤ) (hL : 0 < L)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (z : IntegerScalarCubeBox I H) (hz : IntegerScalarCube H (fun i => (z i : ℤ)))
    (i : Option I) :
    (containedProgressionCubeMap I L H step c hL hsubset z i : ℤ) =
      (if i = none then c else 0) + (step : ℤ) * (z i : ℤ) := by
  rw [containedProgressionCubeMap, dite_eq_left hz]

theorem containedProgressionCubeMap_cube (I : Type*) [Fintype I] [DecidableEq I]
    (L H step : ℕ) (c : ℤ) (hL : 0 < L)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (z : IntegerScalarCubeBox I H) :
    IntegerScalarCube L (fun i => (containedProgressionCubeMap I L H step c hL hsubset z i : ℤ)) := by
  by_cases hz : IntegerScalarCube H (fun i => (z i : ℤ))
  · simp_rw [containedProgressionCubeMap_value I L H step c hL hsubset z hz]
    exact integerScalarCube_progression c hsubset _ hz
  · simp only [containedProgressionCubeMap, dite_eq_right hz]
    intro t
    simp only [integerScalarCubeValue, Finset.sum_const_zero, add_zero]
    exact ⟨le_rfl, Nat.cast_pos.mpr hL⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedSplitUnitSource
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def selectedSplitMeasurableEquiv {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J) :
    ((UnselectedColumn s ⊕ N → ℝ) × (I → ℝ)) ≃ᵐ (J ⊕ N → ℝ) :=
  (splitFreeCoordinates I (UnselectedColumn s) N).trans
    (((selectedCoefficientMeasurableEquiv s).prodCongr (MeasurableEquiv.refl (N → ℝ))).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : J ⊕ N => ℝ)).symm)

theorem selectedSplitMeasurableEquiv_apply {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J)
    (p : (UnselectedColumn s ⊕ N → ℝ) × (I → ℝ)) :
    selectedSplitMeasurableEquiv s p = selectedSplitCoefficients s p := rfl

theorem selectedSplitMeasurableEquiv_symm_apply {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J) (r : J ⊕ N → ℝ) :
    (selectedSplitMeasurableEquiv s).symm r =
      (Sum.elim (fun j : UnselectedColumn s => r (.inl j.val)) (fun n => r (.inr n)),
        fun i => r (.inl (s i))) := rfl

theorem measurableEquiv_inverse_law {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y) (he : μ.map e = ν) :
    ν.map e.symm = μ := by
  rw [← he, Measure.map_map e.symm.measurable e.measurable]
  simp only [Function.comp_def, MeasurableEquiv.symm_apply_apply, Measure.map_id']

theorem affineProductProfile_map_law {I Y : Type*} [Fintype I] [MeasurableSpace Y]
    (c w : I → ℝ) (hw : ∀ i, 0 < w i) (F : (I → ℝ) → Y) (hF : Measurable F) :
    (realDensityMeasure volume (smoothProductProfile I)).map
      (fun r => F (fun i => c i+w i*r i)) =
      (realDensityMeasure volume (affineProductProfile c w)).map F := by
  have hm : Measurable (fun r : I → ℝ => fun i => c i+w i*r i) := by fun_prop
  change Measure.map (F ∘ (fun (r : I → ℝ) i => c i+w i*r i)) _ = _
  rw [← Measure.map_map hF hm, affineProductProfile_law c w hw]

theorem selectedSplit_affine_law {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) :
    (realDensityMeasure volume (affineSelectedJetProfile s c w)).map
      (selectedSplitMeasurableEquiv s) = realDensityMeasure volume (affineProductProfile c w) := by
  have hf := selectedSplitCoefficients_law s
    (affineProductProfile (fun j => c (.inl j)) (fun j => w (.inl j)))
    (affineProductProfile (fun n => c (.inr n)) (fun n => w (.inr n)))
    (affineProductProfile_contDiff _ _).continuous.measurable
    (affineProductProfile_contDiff _ _).continuous.measurable
    (affineProductProfile_integrable _ _ (fun j => hw (.inl j)))
    (affineProductProfile_integrable _ _ (fun n => hw (.inr n)))
    (affineProductProfile_nonneg _ _ (fun j => hw (.inl j)))
    (affineProductProfile_nonneg _ _ (fun n => hw (.inr n)))
  change (realDensityMeasure volume (affineSelectedJetProfile s c w)).map
    (selectedSplitMeasurableEquiv s) = _ at hf
  rw [← affineProductProfile_joined] at hf
  exact hf

theorem selectedSplit_unit_law {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (s : I ↪ J)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) :
    (realDensityMeasure volume (smoothProductProfile (J ⊕ N))).map
      (fun r => (selectedSplitMeasurableEquiv s).symm (fun j => c j+w j*r j)) =
      realDensityMeasure volume (affineSelectedJetProfile s c w) := by
  exact (affineProductProfile_map_law c w hw _ (selectedSplitMeasurableEquiv s).symm.measurable).trans
    (measurableEquiv_inverse_law (selectedSplitMeasurableEquiv s) _ _ (selectedSplit_affine_law s c w hw))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.JointAffineUnitSource
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def affineJetUnitMap {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : I → Finset α) (c w : J ⊕ N → ℝ) (x : X → ℝ) (r : J ⊕ N → ℝ) : I → ℝ :=
  A (fun i => c (.inl (s i))+w (.inl (s i))*r (.inl (s i))) +
    F (fun j => c (.inl j.val)+w (.inl j.val)*r (.inl j.val)) +
      polynomialColumns (fun o n => normalizedJetColumn (e n) input z (rows o)) x
        (fun n => c (.inr n)+w (.inr n)*r (.inr n))

theorem affineJetUnitMap_measurable_comp {Ω Z X K α I J N : Type*} [MeasurableSpace Ω]
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (rows : I → Finset α)
    (c w r : Ω → J ⊕ N → ℝ) (hc : Measurable c) (hw : Measurable w) (hr : Measurable r)
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (x : Ω → X → ℝ) (hx : ∀ j, Measurable (fun a => x a j)) :
    Measurable (fun a => affineJetUnitMap s A F e input (z a) rows (c a) (w a) (x a) (r a)) := by
  have htail := normalizedJetColumns_measurable_comp e input rows z hz x hx
    (fun a n => c a (.inr n)+w a (.inr n)*r a (.inr n)) (fun _ => by fun_prop)
  have hker : Measurable (fun a =>
      A (fun i => c a (.inl (s i))+w a (.inl (s i))*r a (.inl (s i))) +
        F (fun j => c a (.inl j.val)+w a (.inl j.val)*r a (.inl j.val))) := by fun_prop
  exact hker.add htail

theorem affineSelectedJetDensity_unit_law {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (A : (I → ℝ) ≃L[ℝ] (I → ℝ))
    (F : (UnselectedColumn s → ℝ) →L[ℝ] (I → ℝ))
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : I → Finset α) (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j)
    (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R) (x : X → ℝ) :
    (realDensityMeasure volume (smoothProductProfile (J ⊕ N))).map
      (affineJetUnitMap s A F e input z rows c w x) =
      realDensityMeasure volume (affineSelectedJetDensity s A F e input z rows c w x) := by
  let C := polynomialColumns (fun o n => normalizedJetColumn (e n) input z (rows o)) x
  let H := fun p : (UnselectedColumn s ⊕ N → ℝ) × (I → ℝ) => A p.2+splitFreeColumns F C p.1
  have hH : Measurable H := by fun_prop
  have he : affineJetUnitMap s A F e input z rows c w x =
      H ∘ (fun r => (selectedSplitMeasurableEquiv s).symm (fun j => c j+w j*r j)) := by
    funext r
    simp only [Function.comp_def, selectedSplitMeasurableEquiv_symm_apply,
      H, splitFreeColumns_apply, affineJetUnitMap, add_assoc, C, Sum.elim_inl, Sum.elim_inr]
  have hinput : Measurable (fun r : J ⊕ N → ℝ =>
      (selectedSplitMeasurableEquiv s).symm (fun j => c j+w j*r j)) :=
    (selectedSplitMeasurableEquiv s).symm.measurable.comp (by fun_prop)
  rw [he, ← Measure.map_map hH hinput, selectedSplit_unit_law s c w hw]
  have hp := affineSelectedJetProfile_probability_data s c w hw R hsupport
  exact pivotOutputDensity_law A (splitFreeColumns F C) hp.1 hp.2.1

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def jointUnitCoefficientSource {Q : Type*} [Fintype Q]
    (J N : Q → Type*) [∀ q, Fintype (J q)] [∀ q, Fintype (N q)] :
    Measure (∀ q, J q ⊕ N q → ℝ) := Measure.pi (fun q => unitCoefficientSource (J q ⊕ N q))

instance jointUnitCoefficientSource_probability {Q : Type*} [Fintype Q]
    (J N : Q → Type*) [∀ q, Fintype (J q)] [∀ q, Fintype (N q)] :
    IsProbabilityMeasure (jointUnitCoefficientSource J N) := by
  unfold jointUnitCoefficientSource
  infer_instance

noncomputable def jointAffineJetUnitMap {Q Z X K α : Type*}
    [Fintype Q] [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : ∀ q, I q → Finset α) (c w : ∀ q, J q ⊕ N q → ℝ)
    (x : X → ℝ) (r : ∀ q, J q ⊕ N q → ℝ) : ∀ q, I q → ℝ :=
  fun q => affineJetUnitMap (s q) (A q) (F q) (e q) input z (rows q) (c q) (w q) x (r q)

theorem jointAffineJetUnitMap_measurable_comp {Ω Q Z X K α : Type*} [MeasurableSpace Ω]
    [Fintype Q] [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (rows : ∀ q, I q → Finset α)
    (c w r : Ω → ∀ q, J q ⊕ N q → ℝ)
    (hc : ∀ q, Measurable (fun a => c a q)) (hw : ∀ q, Measurable (fun a => w a q))
    (hr : ∀ q, Measurable (fun a => r a q))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (x : Ω → X → ℝ) (hx : ∀ j, Measurable (fun a => x a j)) :
    Measurable (fun a => jointAffineJetUnitMap s A F e input (z a) rows (c a) (w a) (x a) (r a)) := by
  apply Measurable.of_eval
  intro q
  exact affineJetUnitMap_measurable_comp (s q) (A q) (F q) (e q) input (rows q)
    (fun a => c a q) (fun a => w a q) (fun a => r a q) (hc q) (hw q) (hr q) z hz x hx

theorem jointAffineJetDensity_unit_law {Q Z X K α : Type*}
    [Fintype Q] [Fintype α] [DecidableEq α] {I J N : Q → Type*}
    [∀ q, Fintype (I q)] [∀ q, Fintype (J q)] [∀ q, Fintype (N q)]
    (s : ∀ q, I q ↪ J q) (A : ∀ q, (I q → ℝ) ≃L[ℝ] (I q → ℝ))
    (F : ∀ q, (UnselectedColumn (s q) → ℝ) →L[ℝ] (I q → ℝ))
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : ∀ q, I q → Finset α) (c w : ∀ q, J q ⊕ N q → ℝ) (hw : ∀ q j, 0 < w q j)
    (R : Q → ℝ≥0) (hsupport : ∀ q j, |c q j|+w q j ≤ R q) (x : X → ℝ) :
    (jointUnitCoefficientSource J N).map (jointAffineJetUnitMap s A F e input z rows c w x) =
      realDensityMeasure volume (jointAffineJetDensity s A F e input z rows c w x) := by
  have hm (q) : Measurable (affineJetUnitMap (s q) (A q) (F q) (e q) input z (rows q) (c q) (w q) x) :=
    affineJetUnitMap_measurable_comp (s q) (A q) (F q) (e q) input (rows q)
      (fun _ => c q) (fun _ => w q) id measurable_const measurable_const measurable_id
      (fun _ => z) (fun _ => measurable_const) (fun _ => x) (fun _ => measurable_const)
  unfold jointUnitCoefficientSource jointAffineJetUnitMap
  rw [Measure.pi_map_pi (fun q => (hm q).aemeasurable)]
  have hlaw (q) := affineSelectedJetDensity_unit_law (s q) (A q) (F q) (e q) input z
    (rows q) (c q) (w q) (hw q) (R q) (hsupport q) x
  change (Measure.pi (fun q => (realDensityMeasure volume (smoothProductProfile (J q ⊕ N q))).map _)) = _
  simp_rw [hlaw]
  have hp (q) := affineSelectedJetProfile_probability_data (s q) (c q) (w q) (hw q) (R q) (hsupport q)
  exact realDensityMeasure_pi (fun _ => volume) _
    (fun q => pivotOutputDensity_integrable (A q) _ (hp q).1)
    (fun q => pivotOutputDensity_nonneg (A q) _ (hp q).2.1)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RawAffinePolynomialJet
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix BigOperators

theorem realJetMatrix_sumColumns {α K I J N : Type*} [DecidableEq α]
    (eK : J → K →₀ ℕ) (eN : N → K →₀ ℕ)
    (vertices : Finset α → K → ℝ) (rows : I → Finset α) :
    realJetMatrix (fun j => MvPolynomial.monomial (Sum.elim eK eN j) 1) vertices rows =
      Matrix.fromCols (realJetMatrix (fun j => MvPolynomial.monomial (eK j) 1) vertices rows)
        (realJetMatrix (fun n => MvPolynomial.monomial (eN n) 1) vertices rows) := by
  funext i j
  cases j <;> rfl

theorem affineJetUnitMap_monomial_jet {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype N]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {H : ℝ} (hH : 0 < H)
    (eK : J → K →₀ ℕ) (eN : N → K →₀ ℕ)
    (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : I → Finset α) (x : X → ℝ)
    (hkernel : normalizedIntegerColumns M S (fun _ => H) =
      realJetMatrix (fun j => MvPolynomial.monomial (eK j) 1) (normalizedCubeTuple input z x) rows)
    (c w r : J ⊕ N → ℝ) (i : I) :
    let E := normalizedPivotEquiv (M.submatrix id s) hM (fun j => S (s j)) (fun _ => H)
      (fun j => hS (s j)) (fun _ => hH)
    let F := matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s) (fun j => S j.val) (fun _ => H))
    affineJetUnitMap s E F eN input z rows c w x r i =
      booleanCoefficient (fun t => MvPolynomial.eval (normalizedCubeTuple input z x t)
        (monomialArrayPolynomial (Sum.elim eK eN) (fun j => c j+w j*r j))) (rows i) := by
  dsimp only
  rw [← realJetMatrix_monomialArray (Sum.elim eK eN) (normalizedCubeTuple input z x) rows
    (fun j => c j+w j*r j) i, realJetMatrix_sumColumns, Matrix.fromCols_mulVec]
  unfold affineJetUnitMap
  rw [normalizedJetColumns_eq_realJetMatrix]
  have hk := normalizedKernel_reconstruct M s hM S (fun _ => H) hS (fun _ => hH)
    (fun j => c (.inl j)+w (.inl j)*r (.inl j))
  rw [hkernel] at hk
  rw [← hk]
  rfl

theorem affineJetUnitMap_raw_monomial_jet {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype N]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {H : ℝ} (hH : 0 < H)
    (eK : J → K →₀ ℕ) (eN : N → K →₀ ℕ)
    (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : I → Finset α) (x : X → ℝ)
    (hkernel : normalizedIntegerColumns M S (fun _ => H) =
      realJetMatrix (fun j => MvPolynomial.monomial (eK j) 1) (normalizedCubeTuple input z x) rows)
    (T : K → ℝ) (hT : ∀ k, T k ≠ 0) (c w r : J ⊕ N → ℝ) (i : I) :
    let E := normalizedPivotEquiv (M.submatrix id s) hM (fun j => S (s j)) (fun _ => H)
      (fun j => hS (s j)) (fun _ => hH)
    let F := matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s) (fun j => S j.val) (fun _ => H))
    booleanCoefficient (fun t => MvPolynomial.eval (fun k => T k*normalizedCubeTuple input z x t k)
      (monomialArrayPolynomial (Sum.elim eK eN)
        (fun j => H*(c j+w j*r j)/monomialScale T (Sum.elim eK eN j)))) (rows i)/H =
      affineJetUnitMap s E F eN input z rows c w x r i := by
  dsimp only
  exact (monomialArrayPolynomial_jet_rescale (Sum.elim eK eN) (fun j => c j+w j*r j) T
    (normalizedCubeTuple input z x) H hH.ne' hT (rows i)).trans
    (affineJetUnitMap_monomial_jet M s hM S hS hH eK eN input z rows x hkernel c w r i).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem monomialArrayPolynomial_equiv {C D K : Type*} [Fintype C] [Fintype D]
    (f : C ≃ D) (e : D → K →₀ ℕ) (a : D → ℝ) :
    monomialArrayPolynomial (e ∘ f) (a ∘ f) = monomialArrayPolynomial e a := by
  unfold monomialArrayPolynomial
  exact f.sum_comp (fun d => MvPolynomial.monomial (e d) (a d))

noncomputable def originalMonomialJetMap {C Z X K α O : Type*}
    [Fintype C] [Fintype α] [DecidableEq α]
    (e : C → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : O → Finset α) (c w : C → ℝ) (x : X → ℝ) (r : C → ℝ) (o : O) : ℝ :=
  booleanCoefficient (fun t => MvPolynomial.eval (normalizedCubeTuple input z x t)
    (monomialArrayPolynomial e (fun j => c j + w j * r j))) (rows o)

theorem originalMonomialJetMap_measurable_comp {Ω C Z X K α O : Type*}
    [MeasurableSpace Ω] [Fintype C] [Fintype α] [DecidableEq α] [Fintype O]
    (e : C → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (rows : O → Finset α)
    (c w : C → ℝ) (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (x : Ω → X → ℝ) (hx : ∀ j, Measurable (fun a => x a j))
    (r : Ω → C → ℝ) (hr : ∀ j, Measurable (fun a => r a j)) :
    Measurable (fun a => originalMonomialJetMap e input (z a) rows c w (x a) (r a)) := by
  have he (a : Ω) : originalMonomialJetMap e input (z a) rows c w (x a) (r a) =
      polynomialColumns (fun o j => normalizedJetColumn (e j) input (z a) (rows o))
        (x a) (fun j => c j + w j * r a j) := by
    rw [normalizedJetColumns_eq_realJetMatrix]
    funext o
    exact (realJetMatrix_monomialArray e (normalizedCubeTuple input (z a) (x a)) rows
      (fun j => c j + w j * r a j) o).symm
  simp_rw [he]
  exact normalizedJetColumns_measurable_comp e input rows z hz x hx _
    (fun j => measurable_const.add (measurable_const.mul (hr j)))

theorem originalMonomialJetMap_eq_affine {C Z X K α O J N : Type*}
    [Fintype C] [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] [Fintype N]
    (f : J ⊕ N ≃ C) (e : C → K →₀ ℕ)
    (M : Matrix O J ℤ) (s : O ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {H : ℝ} (hH : 0 < H)
    (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : O → Finset α) (x : X → ℝ)
    (hkernel : normalizedIntegerColumns M S (fun _ => H) =
      realJetMatrix (fun j => MvPolynomial.monomial (e (f (.inl j))) 1)
        (normalizedCubeTuple input z x) rows) (c w r : C → ℝ) :
    originalMonomialJetMap e input z rows c w x r =
      affineJetUnitMap s
        (normalizedPivotEquiv (M.submatrix id s) hM (fun j => S (s j)) (fun _ => H)
          (fun j => hS (s j)) (fun _ => hH))
        (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s)
          (fun j => S j.val) (fun _ => H)))
        (fun n => e (f (.inr n))) input z rows (c ∘ f) (w ∘ f) x (r ∘ f) := by
  have he : Sum.elim (fun j => e (f (.inl j))) (fun n => e (f (.inr n))) = e ∘ f := by
    funext j
    cases j <;> rfl
  funext o
  have hi := affineJetUnitMap_monomial_jet M s hM S hS hH
    (fun j => e (f (.inl j))) (fun n => e (f (.inr n))) input z rows x hkernel
    (c ∘ f) (w ∘ f) (r ∘ f) o
  rw [he] at hi
  have ha : (fun j => (c ∘ f) j + (w ∘ f) j * (r ∘ f) j) =
      (fun j => c j + w j * r j) ∘ f := rfl
  rw [ha, monomialArrayPolynomial_equiv] at hi
  exact hi.symm

theorem originalMonomialJetMap_unit_law {C Z X K α O J N : Type*}
    [Fintype C] [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] [Fintype N]
    (f : J ⊕ N ≃ C) (e : C → K →₀ ℕ)
    (M : Matrix O J ℤ) (s : O ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {H : ℝ} (hH : 0 < H)
    (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : O → Finset α) (x : X → ℝ)
    (hkernel : normalizedIntegerColumns M S (fun _ => H) =
      realJetMatrix (fun j => MvPolynomial.monomial (e (f (.inl j))) 1)
        (normalizedCubeTuple input z x) rows)
    (c w : C → ℝ) (hw : ∀ j, 0 < w j) (R : ℝ≥0) (hsupport : ∀ j, |c j| + w j ≤ R) :
    (unitCoefficientSource C).map (originalMonomialJetMap e input z rows c w x) =
      realDensityMeasure volume
        (affineSelectedJetDensity s
          (normalizedPivotEquiv (M.submatrix id s) hM (fun j => S (s j)) (fun _ => H)
            (fun j => hS (s j)) (fun _ => hH))
          (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s)
            (fun j => S j.val) (fun _ => H)))
          (fun n => e (f (.inr n))) input z rows (c ∘ f) (w ∘ f) x) := by
  let A := normalizedPivotEquiv (M.submatrix id s) hM (fun j => S (s j)) (fun _ => H)
    (fun j => hS (s j)) (fun _ => hH)
  let F := matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s)
    (fun j => S j.val) (fun _ => H))
  let U := affineJetUnitMap s A F (fun n => e (f (.inr n))) input z rows (c ∘ f) (w ∘ f) x
  have hU : Measurable U :=
    affineJetUnitMap_measurable_comp s A F (fun n => e (f (.inr n))) input rows
      (fun _ => c ∘ f) (fun _ => w ∘ f) id measurable_const measurable_const measurable_id
      (fun _ => z) (fun _ => measurable_const) (fun _ => x) (fun _ => measurable_const)
  have he : originalMonomialJetMap e input z rows c w x = U ∘ (fun r => r ∘ f) :=
    funext (fun r => originalMonomialJetMap_eq_affine f e M s hM S hS hH
      input z rows x hkernel c w r)
  rw [he, ← Measure.map_map hU (by fun_prop)]
  have hr : (unitCoefficientSource C).map (fun r => r ∘ f) =
      unitCoefficientSource (J ⊕ N) := by
    simpa only [Equiv.symm_symm] using unitCoefficientSource_reindex f.symm
  rw [hr]
  exact affineSelectedJetDensity_unit_law s A F (fun n => e (f (.inr n)))
    input z rows (c ∘ f) (w ∘ f) (fun j => hw (f j)) R (fun j => hsupport (f j)) x

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

noncomputable def rawAffinePolynomialJet {J K α I : Type*} [Fintype J] [DecidableEq α]
    (e : J → K →₀ ℕ) (H : ℝ) (T : K → ℝ) (vertices : Finset α → K → ℝ)
    (rows : I → Finset α) (c w r : J → ℝ) (i : I) : ℝ :=
  booleanCoefficient (fun t => MvPolynomial.eval (vertices t) (scaledAffinePolynomial e H T c w r)) (rows i)/H

theorem rawAffinePolynomialJet_eq_affine {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype N]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {H : ℝ} (hH : 0 < H)
    (eK : J → K →₀ ℕ) (eN : N → K →₀ ℕ)
    (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : I → Finset α) (x : X → ℝ)
    (hkernel : normalizedIntegerColumns M S (fun _ => H) =
      realJetMatrix (fun j => MvPolynomial.monomial (eK j) 1) (normalizedCubeTuple input z x) rows)
    (T : K → ℝ) (hT : ∀ k, T k ≠ 0) (vertices : Finset α → K → ℝ)
    (hvertices : ∀ t k, vertices t k = T k*normalizedCubeTuple input z x t k)
    (c w r : J ⊕ N → ℝ) :
    let E := normalizedPivotEquiv (M.submatrix id s) hM (fun j => S (s j)) (fun _ => H)
      (fun j => hS (s j)) (fun _ => hH)
    let F := matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s) (fun j => S j.val) (fun _ => H))
    rawAffinePolynomialJet (Sum.elim eK eN) H T vertices rows c w r =
      affineJetUnitMap s E F eN input z rows c w x r := by
  dsimp only
  funext i
  unfold rawAffinePolynomialJet scaledAffinePolynomial
  have hv : vertices = fun t k => T k*normalizedCubeTuple input z x t k := funext (fun t => funext (hvertices t))
  rw [hv]
  exact affineJetUnitMap_raw_monomial_jet M s hM S hS hH eK eN input z rows x hkernel T hT c w r i

theorem rawAffinePolynomialJet_unit_law {Z X K α I J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype N]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {H : ℝ} (hH : 0 < H)
    (eK : J → K →₀ ℕ) (eN : N → K →₀ ℕ)
    (input : K → Option α → Z ⊕ X) (z : Z → ℝ) (rows : I → Finset α) (x : X → ℝ)
    (hkernel : normalizedIntegerColumns M S (fun _ => H) =
      realJetMatrix (fun j => MvPolynomial.monomial (eK j) 1) (normalizedCubeTuple input z x) rows)
    (T : K → ℝ) (hT : ∀ k, T k ≠ 0) (vertices : Finset α → K → ℝ)
    (hvertices : ∀ t k, vertices t k = T k*normalizedCubeTuple input z x t k)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R) :
    let E := normalizedPivotEquiv (M.submatrix id s) hM (fun j => S (s j)) (fun _ => H)
      (fun j => hS (s j)) (fun _ => hH)
    let F := matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s) (fun j => S j.val) (fun _ => H))
    (realDensityMeasure MeasureTheory.volume (smoothProductProfile (J ⊕ N))).map
      (rawAffinePolynomialJet (Sum.elim eK eN) H T vertices rows c w) =
      realDensityMeasure MeasureTheory.volume (affineSelectedJetDensity s E F eN input z rows c w x) := by
  dsimp only
  have he : rawAffinePolynomialJet (Sum.elim eK eN) H T vertices rows c w =
      affineJetUnitMap s
        (normalizedPivotEquiv (M.submatrix id s) hM (fun j => S (s j)) (fun _ => H)
          (fun j => hS (s j)) (fun _ => hH))
        (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns M s) (fun j => S j.val) (fun _ => H)))
        eN input z rows c w x := funext (fun r =>
    rawAffinePolynomialJet_eq_affine M s hM S hS hH eK eN input z rows x hkernel T hT vertices hvertices c w r)
  rw [he]
  exact affineSelectedJetDensity_unit_law s _ _ eN input z rows c w hw R hsupport x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CoefficientFrontBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def coefficientFrontLog (i j : ℕ) (b t e : ℝ) : ℝ :=
  coefficientLogAllowance i j (affineCoefficientCommonBudget j j b t) + e + 1

theorem coefficientFrontLog_nonneg (i j : ℕ) {b t e : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (he : 0 ≤ e) : 0 ≤ coefficientFrontLog i j b t e := by
  have hB := affineCoefficientCommonBudget_nonneg j j hb ht
  unfold coefficientFrontLog coefficientLogAllowance
  positivity

theorem coefficientReplacementScale_front_bound {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (h : ℕ) {b t e ε L : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (he : 0 ≤ e) (hε : 0 < ε) (hL : 0 ≤ L)
    (hεe : ε⁻¹ ≤ Real.exp e) :
    coefficientReplacementScale s b t ε L h ≤
      Real.exp (coefficientFrontLog (Fintype.card I) (Fintype.card J) b t e) *
        L^(h*(Fintype.card I+1)) := by
  have hcard : (Fintype.card (UnselectedColumn s) : ℝ) ≤ Fintype.card J := by
    exact_mod_cast Fintype.card_subtype_le (fun j : J => j ∉ Set.range s)
  have hB0 := affineCoefficientCommonBudget_nonneg
    (Fintype.card J) (Fintype.card (UnselectedColumn s)) hb ht
  have hB : affineCoefficientCommonBudget (Fintype.card J) (Fintype.card (UnselectedColumn s)) b t ≤
      affineCoefficientCommonBudget (Fintype.card J) (Fintype.card J) b t := by
    unfold affineCoefficientCommonBudget
    gcongr
  have hE : coefficientLogAllowance (Fintype.card I) (Fintype.card (UnselectedColumn s))
      (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card (UnselectedColumn s)) b t) ≤
      coefficientLogAllowance (Fintype.card I) (Fintype.card J)
        (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card J) b t) := by
    unfold coefficientLogAllowance
    gcongr
  unfold coefficientReplacementScale coefficientFrontLog
  rw [Real.exp_add, Real.exp_add]
  calc
    _ ≤ Real.exp (coefficientLogAllowance (Fintype.card I) (Fintype.card J)
        (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card J) b t)) *
          Real.exp (e+1) * L^(h*(Fintype.card I+1)) := by
      gcongr
      exact one_add_le_exp_succ he hεe
    _ = _ := by rw [Real.exp_add]; ring

theorem coefficientReplacementScale_le_power {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (h : ℕ) {b t e ε L : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (he : 0 ≤ e) (hε : 0 < ε) (hL : 0 ≤ L)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hfront : Real.exp (coefficientFrontLog (Fintype.card I) (Fintype.card J) b t e) ≤ L) :
    coefficientReplacementScale s b t ε L h ≤ L^(h*(Fintype.card I+1)+1) := by
  apply (coefficientReplacementScale_front_bound s h hb ht he hε hL hεe).trans
  calc
    _ ≤ L * L^(h*(Fintype.card I+1)) := mul_le_mul_of_nonneg_right hfront (pow_nonneg hL _)
    _ = _ := by rw [pow_succ]; ring

end Erdos3

end

end OAI
end

