import Conjectures.Erdos.ProgressionsPort.G0054
import Conjectures.Erdos.ProgressionsPort.G0056
import Conjectures.Erdos.ProgressionsPort.G0057

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CoefficientJetScalar
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

def CoefficientAxisRow (K : Type*) {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ} :
    LayerSamplerAxis I n → Type _
  | ⟨j, .inl _⟩ => BoundedCoefficientExponent K (j.val+1) → ℝ
  | ⟨j, .inr _⟩ => BoundedCoefficientExponent K (j.val+1) → ℤ

instance coefficientAxisRowMeasurable (K : Type*) {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
    (a : LayerSamplerAxis I n) : MeasurableSpace (CoefficientAxisRow K a) :=
  match a with
  | ⟨j, .inl _⟩ => inferInstanceAs (MeasurableSpace (BoundedCoefficientExponent K (j.val+1) → ℝ))
  | ⟨j, .inr _⟩ => inferInstanceAs (MeasurableSpace (BoundedCoefficientExponent K (j.val+1) → ℤ))

abbrev CoefficientAxisArrays (K : Type*) {m : ℕ} (I : Fin m → Type*) (n : Fin m → ℕ) :=
  ∀ a : LayerSamplerAxis I n, CoefficientAxisRow K a

def coefficientAxisEquiv (K : Type*) {m : ℕ} (I : Fin m → Type*) (n : Fin m → ℕ) :
    CoefficientSamplerArrays (K := K) I n ≃ᵐ CoefficientAxisArrays K I n :=
  (MeasurableEquiv.piCongrRight (fun j =>
    (MeasurableEquiv.sumPiEquivProdPi (fun a : I j ⊕ Fin (n j) => CoefficientAxisRow K ⟨j, a⟩)).symm)).trans
      (MeasurableEquiv.piCurry (fun j (a : I j ⊕ Fin (n j)) => CoefficientAxisRow K ⟨j, a⟩)).symm

theorem coefficientAxisEquiv_continuous (K : Type*) {m : ℕ} (I : Fin m → Type*) (n : Fin m → ℕ)
    (a : CoefficientSamplerArrays (K := K) I n) (j : Fin m) (i : I j) :
    coefficientAxisEquiv K I n a ⟨j, Sum.inl i⟩ = (a j).1 i := rfl

theorem coefficientAxisEquiv_integer (K : Type*) {m : ℕ} (I : Fin m → Type*) (n : Fin m → ℕ)
    (a : CoefficientSamplerArrays (K := K) I n) (j : Fin m) (i : Fin (n j)) :
    coefficientAxisEquiv K I n a ⟨j, Sum.inr i⟩ = (a j).2 i := rfl

variable {K : Type*} {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
variable (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val+1) → ℝ)
variable (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val+1) → PMF ℤ)

noncomputable def coefficientAxisLaw [Fintype K] :
    ∀ a : LayerSamplerAxis I n, Measure (CoefficientAxisRow K a)
  | ⟨j, .inl i⟩ => Measure.pi (fun d => affineCoefficientMeasure (c j i d) (w j i d))
  | ⟨j, .inr i⟩ => Measure.pi (fun d => (p j i d).toMeasure)

theorem coefficientAxisLaw_probability [Fintype K]
    (hw : ∀ j i d, 0 < w j i d) (a : LayerSamplerAxis I n) :
    IsProbabilityMeasure (coefficientAxisLaw c w p a) := by
  rcases a with ⟨j, a⟩
  cases a with
  | inl i =>
    let : ∀ d, IsProbabilityMeasure (affineCoefficientMeasure (c j i d) (w j i d)) :=
      fun d => affineCoefficientMeasure_probability _ (hw j i d)
    change IsProbabilityMeasure (Measure.pi (fun d => affineCoefficientMeasure (c j i d) (w j i d)))
    infer_instance
  | inr i =>
    change IsProbabilityMeasure (Measure.pi (fun d => (p j i d).toMeasure))
    infer_instance

theorem coefficientAxisEquiv_measurePreserving [Fintype K] [∀ j, Fintype (I j)]
    (hw : ∀ j i d, 0 < w j i d) :
    MeasurePreserving (coefficientAxisEquiv K I n)
      (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j)))
      (Measure.pi (coefficientAxisLaw c w p)) := by
  let laws := coefficientAxisLaw c w p
  let : ∀ a, IsProbabilityMeasure (laws a) := coefficientAxisLaw_probability c w p hw
  have hinner (j : Fin m) : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun a : I j ⊕ Fin (n j) => CoefficientAxisRow K ⟨j, a⟩)).symm
      (mixedScalarArrayLaw (c j) (w j) (p j))
      (Measure.pi (fun a : I j ⊕ Fin (n j) => laws ⟨j, a⟩)) :=
    measurePreserving_sumPiEquivProdPi_symm (fun a => laws ⟨j, a⟩)
  have houter := measurePreserving_pi
    (fun j => mixedScalarArrayLaw (c j) (w j) (p j))
    (fun j => Measure.pi (fun a : I j ⊕ Fin (n j) => laws ⟨j, a⟩)) hinner
  have hflat : MeasurePreserving
      (MeasurableEquiv.piCurry (fun j (a : I j ⊕ Fin (n j)) => CoefficientAxisRow K ⟨j, a⟩)).symm
      (Measure.pi (fun j => Measure.pi (fun a : I j ⊕ Fin (n j) => laws ⟨j, a⟩)))
      (Measure.pi laws) :=
    ⟨(MeasurableEquiv.piCurry (fun j (a : I j ⊕ Fin (n j)) => CoefficientAxisRow K ⟨j, a⟩)).symm.measurable,
      sigmaProductMeasure_flatten laws⟩
  exact hflat.comp houter

def coefficientAxisSplitEquiv (K : Type*) {m : ℕ} (I : Fin m → Type*) (n : Fin m → ℕ)
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P] :
    CoefficientSamplerArrays (K := K) I n ≃ᵐ
      (∀ a : {a // P a}, CoefficientAxisRow K a.val) ×
        (∀ a : {a // ¬P a}, CoefficientAxisRow K a.val) :=
  (coefficientAxisEquiv K I n).trans (MeasurableEquiv.piEquivPiSubtypeProd (CoefficientAxisRow K) P)

theorem coefficientAxisSplitEquiv_symm_left
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
    (u : ∀ a : {a // P a}, CoefficientAxisRow K a.val)
    (v : ∀ a : {a // ¬P a}, CoefficientAxisRow K a.val) (a : {a // P a}) :
    coefficientAxisEquiv K I n ((coefficientAxisSplitEquiv K I n P).symm (u, v)) a.val = u a := by
  exact congrArg (fun z => z.1 a) ((coefficientAxisSplitEquiv K I n P).apply_symm_apply (u, v))

theorem coefficientAxisSplitEquiv_symm_right
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
    (u : ∀ a : {a // P a}, CoefficientAxisRow K a.val)
    (v : ∀ a : {a // ¬P a}, CoefficientAxisRow K a.val) (a : {a // ¬P a}) :
    coefficientAxisEquiv K I n ((coefficientAxisSplitEquiv K I n P).symm (u, v)) a.val = v a := by
  exact congrArg (fun z => z.2 a) ((coefficientAxisSplitEquiv K I n P).apply_symm_apply (u, v))

theorem coefficientAxisSplitEquiv_measurePreserving [Fintype K] [∀ j, Fintype (I j)]
    (hw : ∀ j i d, 0 < w j i d) (P : LayerSamplerAxis I n → Prop) [DecidablePred P] :
    MeasurePreserving (coefficientAxisSplitEquiv K I n P)
      (Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j)))
      ((Measure.pi (fun a : {a // P a} => coefficientAxisLaw c w p a.val)).prod
        (Measure.pi (fun a : {a // ¬P a} => coefficientAxisLaw c w p a.val))) := by
  let : ∀ a, IsProbabilityMeasure (coefficientAxisLaw c w p a) := coefficientAxisLaw_probability c w p hw
  exact (measurePreserving_piEquivPiSubtypeProd (coefficientAxisLaw c w p) P).comp
    (coefficientAxisEquiv_measurePreserving c w p hw)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Matrix

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}

def CoefficientJetAxisRow (O : Fin m → Type*) : LayerSamplerAxis I n → Type _
  | ⟨j, .inl _⟩ => O j → ℝ
  | ⟨j, .inr _⟩ => O j → ℤ

instance coefficientJetAxisRowMeasurable (O : Fin m → Type*) (a : LayerSamplerAxis I n) :
    MeasurableSpace (CoefficientJetAxisRow O a) :=
  match a with
  | ⟨j, .inl _⟩ => inferInstanceAs (MeasurableSpace (O j → ℝ))
  | ⟨j, .inr _⟩ => inferInstanceAs (MeasurableSpace (O j → ℤ))

noncomputable def coefficientJetAxisReference (O : Fin m → Type*) [∀ j, Fintype (O j)] :
    ∀ a : LayerSamplerAxis I n, Measure (CoefficientJetAxisRow O a)
  | ⟨j, .inl _⟩ => (volume : Measure (O j → ℝ))
  | ⟨j, .inr _⟩ => (Measure.count : Measure (O j → ℤ))

instance coefficientJetAxisReference_sigmaFinite (O : Fin m → Type*) [∀ j, Fintype (O j)]
    (a : LayerSamplerAxis I n) : SigmaFinite (coefficientJetAxisReference O a) := by
  rcases a with ⟨j, a⟩
  cases a with
  | inl i =>
    change SigmaFinite (volume : Measure (O j → ℝ))
    infer_instance
  | inr i =>
    change SigmaFinite (Measure.count : Measure (O j → ℤ))
    infer_instance

noncomputable def coefficientJetAxisMap {K : Type*} [Fintype K] {O : Fin m → Type*}
    (A : ∀ j, Matrix (O j) (BoundedCoefficientExponent K (j.val+1)) ℤ) :
    ∀ a : LayerSamplerAxis I n, CoefficientAxisRow K a → CoefficientJetAxisRow O a
  | ⟨j, .inl _⟩, c => (A j).map (Int.cast : ℤ → ℝ) *ᵥ c
  | ⟨j, .inr _⟩, c => A j *ᵥ c

theorem coefficientJetAxisMap_measurable {K : Type*} [Fintype K] {O : Fin m → Type*}
    [∀ j, Fintype (O j)]
    (A : ∀ j, Matrix (O j) (BoundedCoefficientExponent K (j.val+1)) ℤ)
    (a : LayerSamplerAxis I n) : Measurable (coefficientJetAxisMap A a) := by
  rcases a with ⟨j, a⟩
  cases a with
  | inl i =>
    exact (matrixSupCLM ((A j).map (Int.cast : ℤ → ℝ))).continuous.measurable
  | inr i =>
    change Measurable (fun c : BoundedCoefficientExponent K (j.val+1) → ℤ => A j *ᵥ c)
    exact measurable_of_countable _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory

variable {m : ℕ} {I O O' : Fin m → Type*} {n : Fin m → ℕ}
variable (e : ∀ j, O' j ≃ O j)

noncomputable def coefficientJetRowReindex (a : LayerSamplerAxis I n) :
    CoefficientJetAxisRow O a ≃ᵐ CoefficientJetAxisRow O' a :=
  match a with
  | ⟨j, .inl _⟩ => (MeasurableEquiv.piCongrLeft (fun _ : O j => ℝ) (e j)).symm
  | ⟨j, .inr _⟩ => (MeasurableEquiv.piCongrLeft (fun _ : O j => ℤ) (e j)).symm

variable [∀ j, Fintype (O j)] [∀ j, Fintype (O' j)]

theorem coefficientJetRowReindex_measurePreserving (a : LayerSamplerAxis I n) :
    MeasurePreserving (coefficientJetRowReindex e a)
      (coefficientJetAxisReference O a) (coefficientJetAxisReference O' a) := by
  rcases a with ⟨j, i | i⟩
  · exact (volume_measurePreserving_piCongrLeft (fun _ : O j => ℝ) (e j)).symm
  · change MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : O j => ℤ) (e j)).symm
      (Measure.count : Measure (O j → ℤ)) (Measure.count : Measure (O' j → ℤ))
    have h := (measurePreserving_piCongrLeft (fun _ : O j => (Measure.count : Measure ℤ)) (e j)).symm
    simpa only [pi_count_measure] using h

variable (P : LayerSamplerAxis I n → Prop)

noncomputable def coefficientJetRowsReindex :
    (∀ a : {a // P a}, CoefficientJetAxisRow O a.val) ≃ᵐ
      (∀ a : {a // P a}, CoefficientJetAxisRow O' a.val) :=
  MeasurableEquiv.piCongrRight (fun a => coefficientJetRowReindex e a.val)

variable [∀ j, Fintype (I j)] [DecidablePred P]

theorem coefficientJetRowsReindex_measurePreserving :
    MeasurePreserving (coefficientJetRowsReindex e P)
      (Measure.pi (fun a : {a // P a} => coefficientJetAxisReference O a.val))
      (Measure.pi (fun a : {a // P a} => coefficientJetAxisReference O' a.val)) :=
  measurePreserving_pi _ _ (fun a => coefficientJetRowReindex_measurePreserving e a.val)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}

def CoefficientJetScalar : LayerSamplerAxis I n → Type
  | ⟨_, .inl _⟩ => ℝ
  | ⟨_, .inr _⟩ => ℤ

instance coefficientJetScalarMeasurable (a : LayerSamplerAxis I n) :
    MeasurableSpace (CoefficientJetScalar a) :=
  match a with
  | ⟨_, .inl _⟩ => inferInstanceAs (MeasurableSpace ℝ)
  | ⟨_, .inr _⟩ => inferInstanceAs (MeasurableSpace ℤ)

noncomputable def coefficientJetScalarReference :
    ∀ a : LayerSamplerAxis I n, Measure (CoefficientJetScalar a)
  | ⟨_, .inl _⟩ => (volume : Measure ℝ)
  | ⟨_, .inr _⟩ => (Measure.count : Measure ℤ)

instance coefficientJetScalarReference_sigmaFinite (a : LayerSamplerAxis I n) :
    SigmaFinite (coefficientJetScalarReference a) := by
  rcases a with ⟨j, i | i⟩
  · change SigmaFinite (volume : Measure ℝ)
    infer_instance
  · change SigmaFinite (Measure.count : Measure ℤ)
    infer_instance

def coefficientJetScalarEquiv (O : Fin m → Type*) (a : LayerSamplerAxis I n) :
    CoefficientJetAxisRow O a ≃ᵐ (O a.1 → CoefficientJetScalar a) :=
  match a with
  | ⟨_, .inl _⟩ => MeasurableEquiv.refl _
  | ⟨_, .inr _⟩ => MeasurableEquiv.refl _

theorem coefficientJetScalarEquiv_measurePreserving (O : Fin m → Type*)
    [∀ j, Fintype (O j)] (a : LayerSamplerAxis I n) :
    MeasurePreserving (coefficientJetScalarEquiv O a)
      (coefficientJetAxisReference O a)
      (Measure.pi (fun _ : O a.1 => coefficientJetScalarReference a)) := by
  rcases a with ⟨j, i | i⟩
  · exact MeasurePreserving.id (volume : Measure (O j → ℝ))
  · change MeasurePreserving id (Measure.count : Measure (O j → ℤ))
      (Measure.pi (fun _ : O j => (Measure.count : Measure ℤ)))
    rw [pi_count_measure]
    exact MeasurePreserving.id _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedIntegerGridInversion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def weightedIntegerGridCoefficient {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (w : X → ℂ)
    (M : ℕ) [NeZero M] (k : J → Fin M) : ℂ :=
  p.complexMean (fun x => w x*rectangularGridCharacter M k (Y x))

theorem weightedIntegerGrid_inversion {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (w : X → ℂ)
    (M : ℕ) [NeZero M] (z : J → ℤ) :
    (∑ k : J → Fin M, weightedIntegerGridCoefficient p Y w M k * star (rectangularGridCharacter M k z)) =
      (M : ℂ)^Fintype.card J * p.complexMean
        (fun x => if integerGridResidue M (Y x) = integerGridResidue M z then w x else 0) := by
  classical
  calc
    _ = ∑ x, (p.weight x : ℂ)*w x*
        (∑ k : J → Fin M, rectangularGridCharacter M k (Y x)*star (rectangularGridCharacter M k z)) := by
      simp only [weightedIntegerGridCoefficient, FiniteProbabilityWeights.complexMean, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by
      simp only [rectangularGridCharacter_orthogonality, FiniteProbabilityWeights.complexMean, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : integerGridResidue M (Y x) = integerGridResidue M z
      · simp only [hx, ite_true]
        ring
      · simp only [hx, ite_false, mul_zero]

theorem weightedIntegerGrid_image_inversion {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (w : X → ℂ)
    (M : ℕ) [NeZero M] (z : J → ℤ)
    (hclose : ∀ x, p.weight x ≠ 0 → ∀ j, |Y x j-z j| < (M : ℤ)) :
    (∑ k : J → Fin M, weightedIntegerGridCoefficient p Y w M k * star (rectangularGridCharacter M k z)) =
      (M : ℂ)^Fintype.card J * p.complexMean (fun x => if Y x = z then w x else 0) := by
  classical
  rw [weightedIntegerGrid_inversion]
  congr 1
  unfold FiniteProbabilityWeights.complexMean
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p.weight x = 0
  · simp only [hx, Complex.ofReal_zero, zero_mul]
  · simp only [integerGridResidue_eq_iff_of_close M (Y x) z (hclose x hx)]

theorem weightedIntegerGrid_image_on_centered_box {X J : Type*}
    [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (w : X → ℂ)
    (M : ℕ) [NeZero M] (center z : J → ℤ) {Q K : ℕ}
    (hM : M = (2*Q+1)*K) (hK : 0 < K)
    (hY : ∀ x, p.weight x ≠ 0 → ∀ j, |(Y x j : ℝ)-center j| ≤ (Q : ℝ)*K)
    (hz : centeredFundamentalBox Q K center z) :
    (∑ k : J → Fin M, weightedIntegerGridCoefficient p Y w M k * star (rectangularGridCharacter M k z)) =
      (M : ℂ)^Fintype.card J * p.complexMean (fun x => if Y x = z then w x else 0) := by
  apply weightedIntegerGrid_image_inversion
  intro x hx j
  have hy := (centeredFundamentalBox_iff Q K center (Y x)).mp
    (centeredFundamentalBox_of_support center (Y x) hK le_rfl (hY x hx)) j
  have hz' := (centeredFundamentalBox_iff Q K center z).mp hz j
  rw [hM, abs_lt]
  constructor <;> omega

theorem weightedIntegerGridCoefficient_norm_le_one {X J : Type*} [Fintype X] [Fintype J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (w : X → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (M : ℕ) [NeZero M] (k : J → Fin M) :
    ‖weightedIntegerGridCoefficient p Y w M k‖ ≤ 1 := by
  apply (p.norm_complexMean_le_mean_norm _).trans
  calc
    _ = p.mean (fun x => ‖w x‖) := by
      simp only [norm_mul, rectangularGridCharacter_norm, mul_one]
    _ ≤ p.mean (fun _ => 1) := p.mean_mono hw
    _ = 1 := p.mean_const 1

theorem weightedIntegerGridCoefficient_mass {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]
    (p : FiniteProbabilityWeights X) (Y : X → J → ℤ) (w : X → ℂ)
    (hw : ∀ x, ‖w x‖ ≤ 1) (M : ℕ) [NeZero M] :
    (∑ k : J → Fin M, ‖weightedIntegerGridCoefficient p Y w M k‖) ≤ (M : ℝ)^Fintype.card J := by
  calc
    _ ≤ ∑ _k : J → Fin M, (1 : ℝ) := Finset.sum_le_sum (fun k _ =>
      weightedIntegerGridCoefficient_norm_le_one p Y w hw M k)
    _ = _ := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedIntegerJet
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem allocatedIntegerJet_bound {J V α O : Type*} [Fintype J] [DecidableEq α]
    (P : Finset J) (j₀ : J) (h K L s : ℕ) (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
    (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
    (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
    (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)
    (hgap : L^h < K → (principalSamplingGapRatio (principalProfileSize R P.card)*L)^h ≤ K)
    (hεL : 8*(probabilityProfileLipschitz : ℝ) ≤ tailProfileSize R σ (Fintype.card J)*L)
    (hj₀ : j₀ ∉ P) (he₀ : e j₀ = 0) (hσ1 : σ ≤ 1)
    (hprincipal : ∀ j ∈ P, monomialScale T (e j) =
      (integerAxisSideLength h K L (principalProfileSize R P.card) : ℝ)^h)
    (a : J → ℤ) (ha : ∀ j, a j ∈ (allocatedIntegerPolynomialCoordinatePMF P j₀ h K L s
      hh hK hL T hT hTL e he R σ hR hσ hgap hεL j).support)
    (vertices : Finset α → V → ℤ) (rows : O → Finset α) (o : O) (q : ℕ)
    (hrows : (rows o).card ≤ q)
    (hx : ∀ t ∈ (rows o).powerset, ∀ v, |(vertices t v : ℝ)| ≤ T v) :
    |((integerJetMatrix (fun j => MvPolynomial.monomial (e j) (1 : ℤ)) vertices rows *ᵥ a) o : ℝ)| ≤
      2^q*(3*R/4)*(K : ℝ) := by
  let f := fun t => MvPolynomial.eval (vertices t) (integerMonomialArrayPolynomial e a)
  have hv (t) (ht : t ∈ (rows o).powerset) : |(f t : ℝ)/(K : ℝ)| ≤ 3*R/4 :=
    allocatedIntegerPolynomial_integer_box P j₀ h K L s hh hK hL T hT hTL e he
      R σ hR hσ hgap hεL hj₀ he₀ hσ1 hprincipal a ha (vertices t) (hx t ht)
  have hb := booleanCoefficient_abs_le (fun t => (f t : ℝ)/(K : ℝ)) (rows o) hv
  rw [booleanCoefficient_div] at hb
  have hc := booleanCoefficient_map (Int.castRingHom ℝ) f (rows o)
  simp only [Int.coe_castRingHom] at hc
  rw [← hc, abs_div, abs_of_pos (show (0 : ℝ) < K by exact_mod_cast hK)] at hb
  have hj : (integerJetMatrix (fun j => MvPolynomial.monomial (e j) (1 : ℤ)) vertices rows *ᵥ a) o =
      booleanCoefficient f (rows o) := by
    simpa only [f, MvPolynomial.C_mul_monomial, mul_one, integerMonomialArrayPolynomial] using
      integerJetMatrix_apply_coefficients (fun j => MvPolynomial.monomial (e j) (1 : ℤ)) vertices rows a o
  rw [hj]
  exact ((div_le_iff₀ (show (0 : ℝ) < K by exact_mod_cast hK)).mp hb).trans
    (by gcongr; norm_num)

noncomputable def allocatedIntegerJetRadius (q : ℕ) (R : ℝ) : ℕ := ⌈(2 : ℝ)^q*(3*R/4)⌉₊

theorem allocatedIntegerJetRadius_le_exp (q : ℕ) {R r : ℝ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hRr : R ≤ Real.exp r) :
    (allocatedIntegerJetRadius q R : ℝ) ≤ Real.exp (q+r+1) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hraw : (2 : ℝ)^q*(3*R/4) ≤ Real.exp (q+r) := by
    calc
      _ ≤ (Real.exp 1)^q*Real.exp r := by
        apply mul_le_mul (pow_le_pow_left₀ (by norm_num) htwo q) (by linarith)
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; simp only [mul_one]
  exact natCeil_le_exp_succ (by positivity) (by positivity) hraw

namespace VectorPolynomial

theorem allocatedLayerIntegerJet_bound {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U basis R σ) (hσ1 : ∀ j, σ j ≤ 1)
    (j : Fin m) (i : Fin (n j))
    (a : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    {α O : Type*} [DecidableEq α]
    (vertices : Finset α → LayerSamplerVariables G I n B → ℤ) (rows : O → Finset α)
    (o : O) (q : ℕ) (hrows : (rows o).card ≤ q)
    (hx : ∀ t ∈ (rows o).powerset, ∀ v, |(vertices t v : ℝ)| ≤ layerSamplerBox B U basis S v) :
    |((integerJetMatrix (fun d => MvPolynomial.monomial d.val (1 : ℤ)) vertices rows *ᵥ a) o : ℝ)| ≤
      2^q*(3*R j/4)*(basisAxisScale (basis j) i : ℝ) := by
  exact allocatedIntegerJet_bound (layerIntegerPrincipalSlots (G := G) B j i)
    (constantCoefficientSlot _ _) (j.val+1) (basisAxisScale (basis j) i) S.value (layerTailDegree m)
    (Nat.zero_lt_succ _) (basisAxisScale_pos (basis j) i) S.positive
    (layerSamplerBox B U basis S)
    (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v))
    (layerSamplerBox_le B U basis S) Subtype.val
    (fun d => d.property.trans (layerDegree_le_tailDegree j))
    (R j) (σ j) (hR j) (hσ j) (S.gap j i) (S.width j)
    (layerIntegerPrincipalSlots_not_constant B j i) rfl (hσ1 j)
    (layerSamplerSides_integer_principal B U basis R S.value j i) a ha vertices rows o q hrows hx

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedIntegerTailZero
noncomputable section
namespace OAI

section

namespace Erdos3

section Coordinate

variable {J V : Type*} [Fintype J]
variable (P : Finset J) (j₀ : J) (h K L s : ℕ)
variable (hh : 0 < h) (hK : 0 < K) (hL : 0 < L)
variable (T : V → ℝ) (hT : ∀ v, 0 < T v) (hTL : ∀ v, T v ≤ L)
variable (e : J → V →₀ ℕ) (he : ∀ j, (e j).sum (fun _ n => n) ≤ s)
variable (R σ : ℝ) (hR : 0 < R) (hσ : 0 < σ)
variable (hgap : L^h < K → (principalSamplingGapRatio (principalProfileSize R P.card)*L)^h ≤ K)
variable (hεL : 8*(probabilityProfileLipschitz : ℝ) ≤ tailProfileSize R σ (Fintype.card J)*L)

local notation "laws" => allocatedIntegerPolynomialCoordinatePMF P j₀ h K L s hh hK hL T hT hTL
  e he R σ hR hσ hgap hεL

theorem allocatedIntegerCoordinate_tail_pure (hsmall : K ≤ L^(s+1))
    (j : J) (hj₀ : j ≠ j₀) (hjP : j ∉ P) : laws j = PMF.pure 0 := by
  classical
  unfold allocatedIntegerPolynomialCoordinatePMF integerPolynomialCoordinatePMF
  simp only [hj₀, hjP, ↓reduceIte]
  exact integerAxisTailPMF_small T hT hK hL hTL (tailProfileSize_pos hR hσ _) hεL (e j) (he j) hsmall

theorem allocatedIntegerCoordinate_tail_zero (hsmall : K ≤ L^(s+1))
    (j : J) (hj₀ : j ≠ j₀) (hjP : j ∉ P) {k : ℤ} (hk : k ∈ (laws j).support) : k = 0 := by
  rw [allocatedIntegerCoordinate_tail_pure P j₀ h K L s hh hK hL T hT hTL e he R σ hR hσ
    hgap hεL hsmall j hj₀ hjP] at hk
  simpa only [PMF.support_pure, Set.mem_singleton_iff] using hk

theorem allocatedIntegerCoordinate_principal_inactive (hsmall : K ≤ L^h)
    (j : J) (hj₀ : j ≠ j₀) (hjP : j ∈ P) {k : ℤ} (hk : k ∈ (laws j).support) :
    k = inactivePrincipalCoefficient K (inactiveDenominator (principalProfileSize R P.card)) := by
  classical
  unfold allocatedIntegerPolynomialCoordinatePMF integerPolynomialCoordinatePMF at hk
  simp only [hj₀, hjP, ↓reduceIte] at hk
  rw [integerAxisPrincipalPMF_inactive hh hK hL (principalProfileSize_pos hR _) hgap hsmall] at hk
  exact inactivePrincipalPMF_support hk

end Coordinate

namespace VectorPolynomial

theorem allocatedLayerInteger_inactive_structure {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
    (hsmall : basisAxisScale (basis j) i ≤ S.value^(j.val+1))
    (a : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support) :
    (∀ d, d ≠ constantCoefficientSlot _ _ → d ∉ layerIntegerPrincipalSlots B j i → a d = 0) ∧
      ∀ d ∈ layerIntegerPrincipalSlots B j i,
        a d = inactivePrincipalCoefficient (basisAxisScale (basis j) i)
          (inactiveDenominator (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)) := by
  have hpow : basisAxisScale (basis j) i ≤ S.value^(layerTailDegree m+1) :=
    hsmall.trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree j).trans (Nat.le_succ _)))
  have hconst := layerIntegerPrincipalSlots_not_constant (G := G) B j i
  constructor
  · intro d hd₀ hdP
    exact allocatedIntegerCoordinate_tail_zero (layerIntegerPrincipalSlots B j i)
      (constantCoefficientSlot _ _) (j.val+1) (basisAxisScale (basis j) i) S.value (layerTailDegree m)
      (Nat.zero_lt_succ _) (basisAxisScale_pos (basis j) i) S.positive
      (layerSamplerBox B U basis S)
      (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v))
      (layerSamplerBox_le B U basis S) Subtype.val
      (fun d => d.property.trans (layerDegree_le_tailDegree j))
      (R j) (σ j) (hR j) (hσ j) (S.gap j i) (S.width j) hpow d hd₀ hdP (ha d)
  · intro d hd
    have hd₀ : d ≠ constantCoefficientSlot _ _ := fun he => hconst (he ▸ hd)
    exact allocatedIntegerCoordinate_principal_inactive (layerIntegerPrincipalSlots B j i)
      (constantCoefficientSlot _ _) (j.val+1) (basisAxisScale (basis j) i) S.value (layerTailDegree m)
      (Nat.zero_lt_succ _) (basisAxisScale_pos (basis j) i) S.positive
      (layerSamplerBox B U basis S)
      (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v))
      (layerSamplerBox_le B U basis S) Subtype.val
      (fun d => d.property.trans (layerDegree_le_tailDegree j))
      (R j) (σ j) (hR j) (hσ j) (S.gap j i) (S.width j) hsmall d hd₀ hd (ha d)

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedShortDependence
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def integerArrayJetImage {X J V α O : Type*} [Fintype J] [DecidableEq α]
    (e : J → V →₀ ℕ) (a : X → J → ℤ) (vertices : X → Finset α → V → ℤ)
    (rows : O → Finset α) (center : O → ℤ) (x : X) : O → ℤ :=
  center+integerJetMatrix (fun j => MvPolynomial.monomial (e j) (1 : ℤ)) (vertices x) rows *ᵥ a x

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (hσ1 : ∀ j, σ j ≤ 1)
variable (j : Fin m) (i : Fin (n j))
variable {X α O : Type} [Fintype X] [DecidableEq α] [Fintype O] [DecidableEq O]
variable (p : FiniteProbabilityWeights X)
variable (a : X → BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℤ)
variable (ha : ∀ x, p.weight x ≠ 0 → ∀ d,
  a x d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
variable (vertices : X → Finset α → LayerSamplerVariables G I n B → ℤ)
variable (rows : O → Finset α) (q : ℕ) (hrows : ∀ o, (rows o).card ≤ q)
variable (hx : ∀ x, p.weight x ≠ 0 → ∀ o t, t ∈ (rows o).powerset →
  ∀ v, |(vertices x t v : ℝ)| ≤ layerSamplerBox B U basis S v)

include hR hσ S hσ1 ha hrows hx

omit [Fintype O] [DecidableEq O] in
theorem allocatedLayerIntegerImage_support (center : O → ℤ) (x : X) (hp : p.weight x ≠ 0) (o : O) :
    |(integerArrayJetImage Subtype.val a vertices rows center x o : ℝ)-center o| ≤
      (allocatedIntegerJetRadius q (R j) : ℝ)*(basisAxisScale (basis j) i : ℝ) := by
  simp only [integerArrayJetImage, Pi.add_apply, Int.cast_add, add_sub_cancel_left]
  apply (allocatedLayerIntegerJet_bound B U basis hR hσ S hσ1 j i (a x) (ha x hp)
    (vertices x) rows o q (hrows o) (hx x hp o)).trans
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)

theorem allocatedLayerIntegerImage_weighted_inversion (w : X → ℂ) (M : ℕ) [NeZero M]
    (hM : M = (2*allocatedIntegerJetRadius q (R j)+1)*basisAxisScale (basis j) i)
    (center z : O → ℤ)
    (hz : centeredFundamentalBox (allocatedIntegerJetRadius q (R j))
      (basisAxisScale (basis j) i) center z) :
    (∑ k : O → Fin M, weightedIntegerGridCoefficient p
      (integerArrayJetImage Subtype.val a vertices rows center) w M k *
        star (rectangularGridCharacter M k z)) =
      (M : ℂ)^Fintype.card O * p.complexMean
        (fun x => if integerArrayJetImage Subtype.val a vertices rows center x = z then w x else 0) := by
  exact weightedIntegerGrid_image_on_centered_box p
    (integerArrayJetImage Subtype.val a vertices rows center) w M center z hM
    (basisAxisScale_pos (basis j) i)
    (allocatedLayerIntegerImage_support B U basis hR hσ S hσ1 j i p a ha vertices rows q hrows hx center) hz

variable {T : ℕ} (hT : 0 < T) (hTS : T ≤ S.value)
variable (hshort : integerAxisSideLength (j.val+1) (basisAxisScale (basis j) i) S.value
  (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card) < T)

include hT hTS hshort

noncomputable def allocatedLayerShortIntegerImageAxis : IntegerFourierAxis := by
  letI : NeZero (basisAxisScale (basis j) i) := ⟨(basisAxisScale_pos (basis j) i).ne'⟩
  exact shortIntegerImageAxis p (integerArrayJetImage Subtype.val a vertices rows)
    (allocatedIntegerJetRadius q (R j)) (Nat.zero_lt_succ _) hT hTS hshort
    (allocatedLayerIntegerImage_support B U basis hR hσ S hσ1 j i p a ha vertices rows q hrows hx)

theorem allocatedLayerShortIntegerImageAxis_exact :
    let A := allocatedLayerShortIntegerImageAxis B U basis hR hσ S hσ1 j i p a ha
      vertices rows q hrows hx hT hTS hshort
    A.law = p ∧ A.image = integerArrayJetImage Subtype.val a vertices rows ∧
      A.scale = basisAxisScale (basis j) i ∧ A.countExponent = 0 ∧
      ∀ ε, A.residualBound ε = 0 := ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem allocatedLayerShortIntegerImageAxis_log_bounds {u t r : ℝ}
    (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hγu : (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card)⁻¹ ≤ Real.exp u)
    (hTt : (T : ℝ) ≤ Real.exp t) (hRr : R j ≤ Real.exp r) :
    let A := allocatedLayerShortIntegerImageAxis B U basis hR hσ S hσ1 j i p a ha
      vertices rows q hrows hx hT hTS hshort
    let V := (q+r+1)+u+4+((j.val+1 : ℕ) : ℝ)*(t+1)
    (A.period : ℝ) ≤ Real.exp V ∧
      A.countConstant ≤ Real.exp (Fintype.card O*V) ∧
      A.coefficientCap ≤ Real.exp (Fintype.card O*V) ∧
      ∀ ε, A.denominatorBound ε ≤ Real.exp V := by
  let : NeZero (basisAxisScale (basis j) i) := ⟨(basisAxisScale_pos (basis j) i).ne'⟩
  exact shortIntegerImageAxis_log_bounds p (integerArrayJetImage Subtype.val a vertices rows)
    (allocatedIntegerJetRadius q (R j)) (Nat.zero_lt_succ _) hT hTS hshort
    (allocatedLayerIntegerImage_support B U basis hR hσ S hσ1 j i p a ha vertices rows q hrows hx)
    (principalProfileSize_pos (hR j) _) hu hγu hTt (by positivity)
    (allocatedIntegerJetRadius_le_exp q (hR j).le hr hRr)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))

local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)

theorem allocatedLayerInteger_moderate_tail_zero
    (hmoderate : basisAxisScale (basis j) i ≤ S.value^(layerTailDegree m+1))
    (a : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (d : Slots) (hd₀ : d ≠ constantCoefficientSlot _ _)
    (hdP : d ∉ layerIntegerPrincipalSlots B j i) : a d = 0 := by
  exact allocatedIntegerCoordinate_tail_zero (layerIntegerPrincipalSlots B j i)
    (constantCoefficientSlot _ _) (j.val+1) (basisAxisScale (basis j) i) S.value (layerTailDegree m)
    (Nat.zero_lt_succ _) (basisAxisScale_pos (basis j) i) S.positive
    (layerSamplerBox B U basis S)
    (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v))
    (layerSamplerBox_le B U basis S) Subtype.val
    (fun e => e.property.trans (layerDegree_le_tailDegree j))
    (R j) (σ j) (hR j) (hσ j) (S.gap j i) (S.width j) hmoderate d hd₀ hdP (ha d)

theorem allocatedLayerInteger_moderate_eval
    (hmoderate : basisAxisScale (basis j) i ≤ S.value^(layerTailDegree m+1))
    (a : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (x : LayerSamplerVariables G I n B → ℤ) :
    MvPolynomial.eval x (integerMonomialArrayPolynomial Subtype.val a) =
      a (constantCoefficientSlot _ _) + ∑ b : B ⟨j, Sum.inr i⟩,
        a (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) *
          ∏ v : Fin (j.val+1), x (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) := by
  exact integerPrincipalPolynomial_eval (layerSamplerDegree I n) ⟨j, Sum.inr i⟩
    (Nat.zero_lt_succ _) a
    (allocatedLayerInteger_moderate_tail_zero B U basis hR hσ S j i hmoderate a ha) x

theorem allocatedLayerInteger_moderate_eval_congr
    (hmoderate : basisAxisScale (basis j) i ≤ S.value^(layerTailDegree m+1))
    (a a' : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (ha' : ∀ d, a' d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (hconstant : a (constantCoefficientSlot _ _) = a' (constantCoefficientSlot _ _))
    (hcoeff : ∀ b : B ⟨j, Sum.inr i⟩,
      a (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) =
        a' (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))
    (x x' : LayerSamplerVariables G I n B → ℤ)
    (hprincipal : ∀ (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val+1)),
      x (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) = x' (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩)) :
    MvPolynomial.eval x (integerMonomialArrayPolynomial Subtype.val a) =
      MvPolynomial.eval x' (integerMonomialArrayPolynomial Subtype.val a') := by
  rw [allocatedLayerInteger_moderate_eval B U basis hR hσ S j i hmoderate a ha x,
    allocatedLayerInteger_moderate_eval B U basis hR hσ S j i hmoderate a' ha' x', hconstant]
  simp only [hcoeff, hprincipal]

theorem allocatedLayerInteger_moderateJet_congr
    (hmoderate : basisAxisScale (basis j) i ≤ S.value^(layerTailDegree m+1))
    (a a' : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (ha' : ∀ d, a' d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (hconstant : a (constantCoefficientSlot _ _) = a' (constantCoefficientSlot _ _))
    (hcoeff : ∀ b : B ⟨j, Sum.inr i⟩,
      a (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) =
        a' (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))
    {α O : Type*} [DecidableEq α]
    (vertices vertices' : Finset α → LayerSamplerVariables G I n B → ℤ)
    (rows : O → Finset α)
    (hprincipal : ∀ o t, t ∈ (rows o).powerset →
      ∀ (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val+1)),
        vertices t (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) =
          vertices' t (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩)) :
    integerJetMatrix (fun d : Slots => MvPolynomial.monomial d.val (1 : ℤ)) vertices rows *ᵥ a =
      integerJetMatrix (fun d : Slots => MvPolynomial.monomial d.val (1 : ℤ)) vertices' rows *ᵥ a' := by
  funext o
  simp only [integerJetMatrix_apply_coefficients, MvPolynomial.C_mul_monomial, mul_one]
  change booleanCoefficient (fun t => MvPolynomial.eval (vertices t)
      (integerMonomialArrayPolynomial Subtype.val a)) (rows o) =
    booleanCoefficient (fun t => MvPolynomial.eval (vertices' t)
      (integerMonomialArrayPolynomial Subtype.val a')) (rows o)
  unfold booleanCoefficient
  apply Finset.sum_congr rfl
  intro t ht
  exact congrArg (fun v : ℤ => (-1) ^ (rows o \ t).card * v)
    (allocatedLayerInteger_moderate_eval_congr B U basis hR hσ S j i hmoderate
      a a' ha ha' hconstant hcoeff (vertices t) (vertices' t) (hprincipal o t ht))

theorem allocatedLayerModerateIntegerImage_freeze
    (hmoderate : basisAxisScale (basis j) i ≤ S.value^(layerTailDegree m+1))
    {X α O : Type*} [DecidableEq α]
    (a : X → Slots → ℤ)
    (vertices : X → Finset α → LayerSamplerVariables G I n B → ℤ)
    (rows : O → Finset α) (center : O → ℤ) (x x' : X)
    (ha : ∀ d, a x d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (ha' : ∀ d, a x' d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (hconstant : a x (constantCoefficientSlot _ _) = a x' (constantCoefficientSlot _ _))
    (hcoeff : ∀ b : B ⟨j, Sum.inr i⟩,
      a x (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) =
        a x' (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))
    (hprincipal : ∀ o t, t ∈ (rows o).powerset →
      ∀ (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val+1)),
        vertices x t (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) =
          vertices x' t (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩)) :
    integerArrayJetImage Subtype.val a vertices rows center x =
      integerArrayJetImage Subtype.val a vertices rows center x' := by
  unfold integerArrayJetImage
  rw [allocatedLayerInteger_moderateJet_congr B U basis hR hσ S j i hmoderate
    (a x) (a x') ha ha' hconstant hcoeff (vertices x) (vertices x') rows hprincipal]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))

local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)

theorem allocatedLayerInteger_inactive_eval
    (hsmall : basisAxisScale (basis j) i ≤ S.value^(j.val+1))
    (a : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (x : LayerSamplerVariables G I n B → ℤ) :
    MvPolynomial.eval x (integerMonomialArrayPolynomial Subtype.val a) =
      a (constantCoefficientSlot _ _) +
        inactivePrincipalCoefficient (basisAxisScale (basis j) i)
          (inactiveDenominator (principalProfileSize (R j)
            (layerIntegerPrincipalSlots (G := G) B j i).card)) * ∑ b : B ⟨j, Sum.inr i⟩,
        ∏ v : Fin (j.val+1), x (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) := by
  classical
  obtain ⟨htail, hprincipal⟩ :=
    allocatedLayerInteger_inactive_structure B U basis hR hσ S j i hsmall a ha
  erw [integerPrincipalPolynomial_eval (layerSamplerDegree I n) ⟨j, Sum.inr i⟩
    (Nat.zero_lt_succ _) a htail x, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  have hb : principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b ∈
      layerIntegerPrincipalSlots (G := G) B j i :=
    (mem_principalCoefficientSlots _ _ _).mpr ⟨b, rfl⟩
  rw [hprincipal _ hb]
  rfl

theorem allocatedLayerInteger_inactive_eval_congr
    (hsmall : basisAxisScale (basis j) i ≤ S.value^(j.val+1))
    (a a' : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (ha' : ∀ d, a' d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (hconstant : a (constantCoefficientSlot _ _) = a' (constantCoefficientSlot _ _))
    (x x' : LayerSamplerVariables G I n B → ℤ)
    (hprincipal : ∀ (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val+1)),
      x (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) = x' (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩)) :
    MvPolynomial.eval x (integerMonomialArrayPolynomial Subtype.val a) =
      MvPolynomial.eval x' (integerMonomialArrayPolynomial Subtype.val a') := by
  rw [allocatedLayerInteger_inactive_eval B U basis hR hσ S j i hsmall a ha x,
    allocatedLayerInteger_inactive_eval B U basis hR hσ S j i hsmall a' ha' x', hconstant]
  simp only [hprincipal]

theorem allocatedLayerInteger_inactiveJet_congr
    (hsmall : basisAxisScale (basis j) i ≤ S.value^(j.val+1))
    (a a' : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (ha' : ∀ d, a' d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (hconstant : a (constantCoefficientSlot _ _) = a' (constantCoefficientSlot _ _))
    {α O : Type*} [DecidableEq α]
    (vertices vertices' : Finset α → LayerSamplerVariables G I n B → ℤ)
    (rows : O → Finset α)
    (hprincipal : ∀ o t, t ∈ (rows o).powerset →
      ∀ (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val+1)),
        vertices t (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) =
          vertices' t (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩)) :
    integerJetMatrix (fun d : Slots => MvPolynomial.monomial d.val (1 : ℤ)) vertices rows *ᵥ a =
      integerJetMatrix (fun d : Slots => MvPolynomial.monomial d.val (1 : ℤ)) vertices' rows *ᵥ a' := by
  funext o
  simp only [integerJetMatrix_apply_coefficients, MvPolynomial.C_mul_monomial, mul_one]
  change booleanCoefficient (fun t => MvPolynomial.eval (vertices t)
      (integerMonomialArrayPolynomial Subtype.val a)) (rows o) =
    booleanCoefficient (fun t => MvPolynomial.eval (vertices' t)
      (integerMonomialArrayPolynomial Subtype.val a')) (rows o)
  unfold booleanCoefficient
  apply Finset.sum_congr rfl
  intro t ht
  exact congrArg (fun v : ℤ => (-1) ^ (rows o \ t).card * v)
    (allocatedLayerInteger_inactive_eval_congr B U basis hR hσ S j i hsmall
      a a' ha ha' hconstant (vertices t) (vertices' t) (hprincipal o t ht))

theorem allocatedLayerShortIntegerImage_freeze {T : ℕ} (hTS : T ≤ S.value)
    (hshort : integerAxisSideLength (j.val+1) (basisAxisScale (basis j) i) S.value
      (principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card) < T)
    {X α O : Type*} [DecidableEq α]
    (a : X → Slots → ℤ)
    (vertices : X → Finset α → LayerSamplerVariables G I n B → ℤ)
    (rows : O → Finset α) (center : O → ℤ) (x x' : X)
    (ha : ∀ d, a x d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (ha' : ∀ d, a x' d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    (hconstant : a x (constantCoefficientSlot _ _) = a x' (constantCoefficientSlot _ _))
    (hprincipal : ∀ o t, t ∈ (rows o).powerset →
      ∀ (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val+1)),
        vertices x t (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) =
          vertices x' t (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩)) :
    integerArrayJetImage Subtype.val a vertices rows center x =
      integerArrayJetImage Subtype.val a vertices rows center x' := by
  unfold integerArrayJetImage
  rw [allocatedLayerInteger_inactiveJet_congr B U basis hR hσ S j i
    (integerAxisSideLength_inactive_of_short hTS hshort).1
    (a x) (a x') ha ha' hconstant (vertices x) (vertices x') rows hprincipal]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerBooleanSiteReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem integer_boolean_reconstruction (y : Finset α → ℤ) (s : Finset α) :
    y s = ∑ t : Finset α, if t ⊆ s then booleanCoefficient y t else 0 := by
  have h := congrArg (fun M : Matrix (Finset α) (Finset α) ℤ => M *ᵥ y)
    (booleanReconstruction_mul_extraction (α := α))
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h
  have hv : booleanJetExtractionMatrix (id : Finset α → Finset α) *ᵥ y =
      fun t => booleanCoefficient y t := by
    funext t
    exact booleanJetExtractionMatrix_mulVec id y t
  rw [hv] at h
  have hs := congrFun h s
  simpa only [Matrix.mulVec, dotProduct, booleanReconstructionMatrix,
    ite_mul, one_mul, zero_mul] using hs.symm

theorem integer_boolean_reconstruction_rows (y : Finset α → ℤ)
    (rows : Finset (Finset α)) (hrows : ∀ t ∉ rows, booleanCoefficient y t = 0)
    (s : Finset α) :
    y s = ∑ t ∈ rows, if t ⊆ s then booleanCoefficient y t else 0 := by
  rw [integer_boolean_reconstruction y s]
  symm
  apply Finset.sum_subset (Finset.subset_univ rows)
  intro t _ ht
  simp only [hrows t ht, ite_self]

theorem integer_boolean_sites_bound (y : Finset α → ℤ) (rows : Finset (Finset α))
    (hrows : ∀ t ∉ rows, booleanCoefficient y t = 0)
    {H N : ℝ} (hH : 0 ≤ H) (hN : 0 < N)
    (hcoeff : ∀ t ∈ rows, |((booleanCoefficient y t : ℤ) : ℝ)| ≤ H * N) (s : Finset α) :
    |(y s : ℝ) / N| ≤ rows.card * H := by
  have hs : |(y s : ℝ)| ≤ (rows.card : ℝ) * (H * N) := by
    rw [integer_boolean_reconstruction_rows y rows hrows s, Int.cast_sum]
    calc
      _ ≤ ∑ t ∈ rows, |((if t ⊆ s then booleanCoefficient y t else 0 : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ rows, H * N := by
        apply Finset.sum_le_sum
        intro t ht
        split_ifs
        · exact hcoeff t ht
        · simp only [Int.cast_zero, abs_zero]
          positivity
      _ = _ := by simp
  rw [abs_div, abs_of_pos hN]
  apply (div_le_iff₀ hN).mpr
  simpa only [mul_assoc] using hs

theorem bounded_affine_site_coefficients_outside_rows {K : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (h : ℕ) (rows : Finset (Finset α))
    (hrows : ∀ t : Finset α, t.card ≤ h → t ∈ rows)
    (c : VectorPolynomial.BoundedCoefficientExponent K h → ℤ) :
    ∀ t ∉ rows, booleanCoefficient
      (VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D) *ᵥ c) t = 0 := by
  intro t ht
  have hh : h < t.card := lt_of_not_ge (fun hle => ht (hrows t hle))
  have heq : VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D) *ᵥ c =
      fun s => ∑ e, c e * VectorPolynomial.boundedSiteMatrix h (integerAffineCube root D) s e := by
    funext s
    apply Finset.sum_congr rfl
    intro e _
    exact mul_comm _ _
  rw [heq, booleanCoefficient_sum]
  apply Finset.sum_eq_zero
  intro e _
  rw [booleanCoefficient_const_mul,
    BooleanCubeKernel.boundedSiteMatrix_high_jet_zero root D h e t hh, mul_zero]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix Classical

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def integerBooleanSitesFromRows (rows : Finset (Finset α))
    (z : rows → ℤ) : Finset α → ℤ :=
  booleanReconstructionMatrix α *ᵥ (fun t => if ht : t ∈ rows then z ⟨t, ht⟩ else 0)

theorem integerBooleanSitesFromRows_coefficient (rows : Finset (Finset α))
    (z : rows → ℤ) (t : Finset α) :
    booleanCoefficient (integerBooleanSitesFromRows rows z) t =
      if ht : t ∈ rows then z ⟨t, ht⟩ else 0 := by
  calc
    _ = (booleanJetExtractionMatrix (id : Finset α → Finset α) *ᵥ
        integerBooleanSitesFromRows rows z) t :=
      (booleanJetExtractionMatrix_mulVec id (integerBooleanSitesFromRows rows z) t).symm
    _ = _ := by
      unfold integerBooleanSitesFromRows
      rw [Matrix.mulVec_mulVec, booleanJetExtraction_mul_reconstruction, Matrix.one_mulVec]

theorem integerBooleanSitesFromRows_coefficient_mem (rows : Finset (Finset α))
    (z : rows → ℤ) (t : rows) :
    booleanCoefficient (integerBooleanSitesFromRows rows z) t.val = z t := by
  rw [integerBooleanSitesFromRows_coefficient, dite_eq_left t.property]

theorem integerBooleanSitesFromRows_coefficient_outside (rows : Finset (Finset α))
    (z : rows → ℤ) (t : Finset α) (ht : t ∉ rows) :
    booleanCoefficient (integerBooleanSitesFromRows rows z) t = 0 := by
  rw [integerBooleanSitesFromRows_coefficient, dite_eq_right ht]

theorem integerBooleanSitesFromRows_eq (rows : Finset (Finset α))
    (y : Finset α → ℤ) (hy : ∀ t ∉ rows, booleanCoefficient y t = 0) :
    integerBooleanSitesFromRows rows (fun t => booleanCoefficient y t.val) = y := by
  have hc : (fun t => if ht : t ∈ rows then
      (fun t : rows => booleanCoefficient y t.val) ⟨t, ht⟩ else 0) =
      fun t => booleanCoefficient y t := by
    funext t
    by_cases ht : t ∈ rows
    · rw [dite_eq_left ht]
    · rw [dite_eq_right ht, hy t ht]
  have he : booleanJetExtractionMatrix (id : Finset α → Finset α) *ᵥ y =
      fun t => booleanCoefficient y t := funext (booleanJetExtractionMatrix_mulVec id y)
  unfold integerBooleanSitesFromRows
  rw [hc, ← he, Matrix.mulVec_mulVec, booleanReconstruction_mul_extraction, Matrix.one_mulVec]

omit [Fintype α] in
theorem integer_boolean_coefficient_bound (y : Finset α → ℤ) (t : Finset α)
    {H N : ℝ} (hy : ∀ s, |(y s : ℝ)| ≤ H * N) :
    |((booleanCoefficient y t : ℤ) : ℝ)| ≤ (2 : ℝ) ^ t.card * (H * N) := by
  rw [booleanCoefficient, Int.cast_sum]
  calc
    _ ≤ ∑ s ∈ t.powerset, |(((-1 : ℤ) ^ (t \ s).card * y s : ℤ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ t.powerset, H * N := by
      apply Finset.sum_le_sum
      intro s _
      simpa only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul] using hy s
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset,
      Nat.cast_pow, Nat.cast_ofNat]

omit [Fintype α] in
theorem integer_boolean_coefficient_degree_bound (y : Finset α → ℤ) (t : Finset α)
    {d : ℕ} (ht : t.card ≤ d) {H N : ℝ} (hH : 0 ≤ H) (hN : 0 ≤ N)
    (hy : ∀ s, |(y s : ℝ)| ≤ H * N) :
    |((booleanCoefficient y t : ℤ) : ℝ)| ≤ (2 : ℝ) ^ d * (H * N) :=
  (integer_boolean_coefficient_bound y t hy).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ht) (mul_nonneg hH hN))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PrincipalCoefficientPositiveSupport
noncomputable section
namespace OAI

section

namespace Erdos3

theorem principalNormalizedSource_positive_support {K T γ : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hγ : 0 < γ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T))
    (z : IntegerScalarCubeBox Empty (principalNormalizedSource hK hT hγ hlarge).length)
    (hz : (principalNormalizedSource hK hT hγ hlarge).source.weight z ≠ 0) :
    ((principalNormalizedSource hK hT hγ hlarge).length : ℝ) / 4 ≤ (z none : ℝ) := by
  have hsupport : z ∈ (principalNormalizedSource hK hT hγ hlarge).source.toPMF.support := by
    intro hzero
    apply hz
    rw [← FiniteProbabilityWeights.toPMF_toReal, hzero]
    rfl
  have hmap : (z none : ℤ) ∈
      ((principalNormalizedSource hK hT hγ hlarge).source.toPMF.map
        (fun x => (x none : ℤ))).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨z, hsupport, rfl⟩
  rw [principalNormalizedSource_law] at hmap
  have hb := (principalIntegerPMF_support hK hT hγ hlarge hmap).1
  have he : T * (z none : ℝ) / K = (z none : ℝ) / (K / T) := by field_simp
  rw [he] at hb
  have hlo := (lt_div_iff₀ (div_pos hK hT)).mp hb
  have hlength := (principalIntervalLength_bounds hK hT hγ hlarge).2
  change (principalIntervalLength K T γ : ℝ) / 4 ≤ _
  linarith

namespace VectorPolynomial

theorem allocatedPrincipalNormalizedSource_positive_support {m : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
    (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (z : IntegerScalarCubeBox Empty (allocatedPrincipalNormalizedSource B U basis hR S j i hactive).length)
    (hz : (allocatedPrincipalNormalizedSource B U basis hR S j i hactive).source.weight z ≠ 0) :
    ((allocatedPrincipalNormalizedSource B U basis hR S j i hactive).length : ℝ) / 4 ≤
      (z none : ℝ) :=
  principalNormalizedSource_positive_support _ _ _ _ z hz

end VectorPolynomial

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.FixedPrincipalCoefficientSpectrum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedPositiveModerateGridCoefficient_mem_polynomial {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (c : NormalizedScalarCubeSource Empty)
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hpositive : ∀ z, c.source.weight z ≠ 0 → (c.length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, positiveModerateLengthConstant n U / ζ ^ positiveModerateLengthExponent n ≤
      (s j).length)
    {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) / ((c.length : ℝ) * ∏ j, ((s j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (k : J → Fin M) (hk : ζ ≤ ‖weightedModerateGridCoefficient c s 0 M J k‖) :
    k ∈ polynomialGridCover J M (positiveModerateCoverConstant n J.card U V)
      (positiveModerateCoverExponent n J.card) ζ := by
  have hU := hc.one_le
  have hU0 : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 1).trans hU
  have hLc : 0 < (c.length : ℝ) := Nat.cast_pos.mpr c.length_pos
  have hP : 0 < ∏ j, ((s j).length : ℝ) :=
    Finset.prod_pos (fun j _ => Nat.cast_pos.mpr (s j).length_pos)
  have hlength := positiveModerateLengthBudget_bounds n hU hζ hζ1
  have hcover := positiveModerateCoverBudget_bounds n J.card hU hV hζ hζ1
  by_cases hlong : majorArcLengthConstant (n + 1) U / ζ ^ majorArcLengthExponent (n + 1) ≤
      (c.length : ℝ)
  · have hm : (c.modulus none : ℝ) ≤ U :=
      (by exact_mod_cast c.modulus_le none : (c.modulus none : ℝ) ≤ c.modulusBound).trans
        hc.modulus_le
    have hm1 : (1 : ℝ) ≤ c.modulus none := by exact_mod_cast c.modulus_pos none
    have hden : (c.length : ℝ) * ∏ j, ((s j).length : ℝ) ≤
        ((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ) := by
      exact mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm1 hLc.le) hP.le
    have hscale' : (M : ℝ) /
        (((c.modulus none : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) ≤ V :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg M) (mul_pos hLc hP) hden).trans hscale
    have hq := (localizedMajorArcBudget_pos (n + 1) hU hζ).le
    have hd : (localizedMajorArcBudget (n + 1) U ζ *
        ((c.modulus none : ℝ) * U ^ (n + 1))) ^ J.card ≤
        (localizedMajorArcBudget (n + 1) U ζ * U ^ (n + 1 + 1)) ^ J.card := by
      apply pow_le_pow_left₀ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hq
      rw [pow_succ' U (n + 1)]
      exact mul_le_mul_of_nonneg_right hm (pow_nonneg hU0 _)
    apply weightedModerateGridCoefficient_mem_major c s A hA hc h hζ hζ1
      ((localizedMajorArcLengthBudget_le_power (n + 1) hU hζ hζ1).trans hlong)
      (fun j => (localizedMajorArcLengthBudget_le_power (n + 1) hU hζ hζ1).trans
        (hlength.2.trans (hlen j))) 0 hM J hJ
    · exact (hd.trans (majorArc_denominator_le_cover (n + 1) J.card hU hV hζ hζ1)).trans
        (hcover.2.1.trans (Nat.le_ceil _))
    · exact (majorArc_scaled_error_le_cover (n + 1) J.card hU hV hζ hζ1 hscale').trans
        (hcover.2.1.trans (Nat.le_ceil _))
    · exact hk
  · have hV4 : 0 ≤ 4 * V := by positivity
    have hbias : ζ ≤ ‖c.source.complexMean (fun z =>
        (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
          (fun x => CircleFourier.character (((z none : ℝ) *
            booleanBlockPhase (gridJetFrequency M J k) (fun j i => (x j i : ℝ)) : ℝ) :
              CircleFourier.Circle)))‖ := by
      simpa only [weightedModerateGridCoefficient, zero_add] using hk
    obtain ⟨D, hD, hDb, a, ha⟩ := weighted_positiveCoefficient_major_arc (T := (c.length : ℝ)) c.source
      (fun z => (z none : ℤ)) s A hA h hζ hζ1 (show 0 < (c.length : ℝ) / 4 by positivity)
      (fun z hz => ⟨hpositive z hz, by
        exact_mod_cast (Finset.mem_Ico.mp (z none).property).2.le⟩)
      (fun j => (localizedMajorArcLengthBudget_le_power n hU hζ hζ1).trans
        (hlength.1.trans (hlen j))) (gridJetFrequency M J k) J hJ hbias
    have hraw : 0 ≤ (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card := by
      have := (localizedMajorArcBudget_pos n hU hζ).le
      positivity
    have hupper : 0 ≤ majorArcLengthConstant (n + 1) U /
        ζ ^ majorArcLengthExponent (n + 1) := by
      have := (majorArcLengthConstant_pos (n + 1) hU).le
      positivity
    have hDQ : (D : ℝ) ≤ positiveModerateCoverConstant n J.card U V /
        ζ ^ positiveModerateCoverExponent n J.card := hDb.trans
      ((mul_le_mul (lt_of_not_ge hlong).le
        (majorArc_denominator_le_cover n J.card hU hV4 hζ hζ1) hraw hupper).trans
          hcover.2.2)
    have hscale' : (M : ℝ) / (((c.length : ℝ) / 4) * ∏ j, ((s j).length : ℝ)) ≤
        4 * V := by
      calc
        _ = 4 * ((M : ℝ) / ((c.length : ℝ) * ∏ j, ((s j).length : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by norm_num)
    apply mem_rationalGridMajorBox hM k hD
      (by exact_mod_cast hDQ.trans (Nat.le_ceil _)) a
      (fun S => by simpa only [gridJetFrequency_apply] using ha S)
    exact (majorArc_scaled_error_le_cover n J.card hU hV4 hζ hζ1 hscale').trans
      (hcover.1.trans (Nat.le_ceil _))

theorem weightedPositiveModerateGridCoefficient_minor_polynomial {n : ℕ} {I : Type*}
    [Fintype I] [DecidableEq I] (c : NormalizedScalarCubeSource Empty)
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hpositive : ∀ z, c.source.weight z ≠ 0 → (c.length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, positiveModerateLengthConstant n U / ζ ^ positiveModerateLengthExponent n ≤
      (s j).length)
    {M : ℕ} (hM : 0 < M)
    (hscale : (M : ℝ) / ((c.length : ℝ) * ∏ j, ((s j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (k : J → Fin M) (hk : k ∉ polynomialGridCover J M (positiveModerateCoverConstant n J.card U V)
      (positiveModerateCoverExponent n J.card) ζ) :
    ‖weightedModerateGridCoefficient c s 0 M J k‖ ≤ ζ := by
  exact le_of_lt (lt_of_not_ge (fun hh => hk
    (weightedPositiveModerateGridCoefficient_mem_polynomial c s A hA hc h hpositive
      hV hζ hζ1 hlen hM hscale J hJ k hh)))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

def positiveModerateSpectrumExponent (n j : ℕ) : ℕ :=
  4 * positiveModerateCoverExponent n j * j

noncomputable def positiveModerateSpectrumConstant (n j : ℕ) (U V : ℝ) : ℝ :=
  (195 * positiveModerateCoverConstant n j U V ^ 4) ^ j

def positiveModerateSpectrumBlockCount (n j t : ℕ) : ℕ :=
  max (positiveModerateSpectrumExponent n j) (positiveModerateLengthExponent n * t) + 1

noncomputable def positiveModerateSpectrumCover (J : Type*) [Fintype J] [DecidableEq J]
    (M n : ℕ) (U V L ζ : ℝ) : Finset (J → Fin M) :=
  lengthAwareSpectrumCover (positiveModerateLengthConstant n U) L (positiveModerateLengthExponent n)
    (polynomialGridCover J M (positiveModerateCoverConstant n (Fintype.card J) U V)
      (positiveModerateCoverExponent n (Fintype.card J))) ζ

theorem positiveModerateSpectrumCover_card (J : Type*) [Fintype J] [DecidableEq J]
    (M n t : ℕ) {U V W L ζ : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t) :
    ((positiveModerateSpectrumCover J M n U V L ζ).card : ℝ) ≤
      positiveModerateSpectrumConstant n (Fintype.card J) U V /
        ζ ^ positiveModerateSpectrumExponent n (Fintype.card J) +
      W * positiveModerateLengthConstant n U ^ t / ζ ^ (positiveModerateLengthExponent n * t) := by
  apply lengthAwareSpectrumCover_card _ hL hW
    (show 0 ≤ positiveModerateSpectrumConstant n (Fintype.card J) U V by
      unfold positiveModerateSpectrumConstant; positivity)
    (positiveModerateLengthConstant_pos n hU).le hζ
  · simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hsize
  · exact polynomialGridCover_card J M _ (positiveModerateCoverConstant_one_le n _ hU hV) hζ hζ1

theorem exists_positiveModerateSpectrum_level (n j t : ℕ) {U V W ε : ℝ}
    (hU : 1 ≤ U) (hW : 0 ≤ W) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 ∧
      (2 * positiveModerateSpectrumConstant n j U V * 2 ^ positiveModerateSpectrumExponent n j +
        W * (2 ^ positiveModerateLengthExponent n * positiveModerateLengthConstant n U) ^ t) * ζ ≤
          ε := by
  have hC := (positiveModerateLengthConstant_pos n hU).le
  exact exists_spectrum_retained_level
    (show 0 ≤ positiveModerateSpectrumConstant n j U V by
      unfold positiveModerateSpectrumConstant; positivity)
    (show 0 ≤ W * (2 ^ positiveModerateLengthExponent n * positiveModerateLengthConstant n U) ^ t by
      positivity) hε (positiveModerateSpectrumExponent n j)

theorem positiveModerateSpectrum_tail {B J : Type*} [Fintype B] [Fintype J] [DecidableEq J]
    (M n t : ℕ) (coeff : B → (J → Fin M) → ℂ) {U V W L ζ ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε)
    (hB : positiveModerateSpectrumBlockCount n (Fintype.card J) t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t)
    (hminor : ∀ δ, 0 < δ → δ ≤ 1 →
      positiveModerateLengthConstant n U / δ ^ positiveModerateLengthExponent n ≤ L →
      ∀ b k, k ∉ polynomialGridCover J M (positiveModerateCoverConstant n (Fintype.card J) U V)
        (positiveModerateCoverExponent n (Fintype.card J)) δ → ‖coeff b k‖ ≤ δ)
    (haccuracy : (2 * positiveModerateSpectrumConstant n (Fintype.card J) U V *
        2 ^ positiveModerateSpectrumExponent n (Fintype.card J) +
      W * (2 ^ positiveModerateLengthExponent n * positiveModerateLengthConstant n U) ^ t) * ζ ≤ ε) :
    spectrumTail (positiveModerateSpectrumCover J M n U V L ζ) (fun k => ‖∏ b, coeff b k‖) ≤ ε := by
  apply lengthAwareSpectrumCover_accuracy coeff _ (t := t)
    (a := positiveModerateSpectrumExponent n (Fintype.card J))
    (positiveModerateLengthConstant_pos n hU) hL hW
    (show 0 ≤ positiveModerateSpectrumConstant n (Fintype.card J) U V by
      unfold positiveModerateSpectrumConstant; positivity) hζ hζ1 hε
    (positiveModerateLengthExponent_pos n)
  · unfold positiveModerateSpectrumBlockCount at hB; omega
  · unfold positiveModerateSpectrumBlockCount at hB; omega
  · simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hsize
  · intro δ hδ hδ1
    exact polynomialGridCover_card J M _ (positiveModerateCoverConstant_one_le n _ hU hV) hδ hδ1
  · exact hminor
  · exact haccuracy

theorem weightedPositiveModerate_uniform_spectrum_tail {B I : Type*}
    [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ζ ε : ℝ} {t : ℕ}
    (hU : 1 ≤ U) (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hpositive : ∀ b z, (c b).source.weight z ≠ 0 → ((c b).length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε)
    (hlen : ∀ b j, L ≤ (s b j).length)
    {M : ℕ} (hM : 0 < M)
    (hscale : ∀ b, (M : ℝ) / (((c b).length : ℝ) * ∏ j, ((s b j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : positiveModerateSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (haccuracy : (2 * positiveModerateSpectrumConstant n J.card U V *
        2 ^ positiveModerateSpectrumExponent n J.card +
      W * (2 ^ positiveModerateLengthExponent n * positiveModerateLengthConstant n U) ^ t) * ζ ≤ ε) :
    spectrumTail (positiveModerateSpectrumCover J M n U V L ζ)
      (fun k => ‖∏ b, weightedModerateGridCoefficient (c b) (s b) 0 M J k‖) ≤ ε := by
  refine positiveModerateSpectrum_tail M n t
    (fun b k => weightedModerateGridCoefficient (c b) (s b) 0 M J k) hU hV hW hL hζ hζ1 hε
    (by simpa only [Fintype.card_coe] using hB)
    (by simpa only [Fintype.card_coe] using hsize) ?_
    (by simpa only [Fintype.card_coe] using haccuracy)
  intro δ hδ hδ1 hstart b k hk
  apply weightedPositiveModerateGridCoefficient_minor_polynomial (c b) (s b) A hA
    (hc b) (h b) (hpositive b) hV hδ hδ1 (fun j => hstart.trans (hlen b j))
    hM (hscale b) J hJ k
  simpa only [Fintype.card_coe] using hk

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedPositiveAffineModerate_uniform_spectrum_tail {B I : Type*}
    [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ζ ε : ℝ} {t : ℕ}
    (hU : 1 ≤ U) (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (u : B → Fin (n + 1) → Option I → ℝ) (v : B → Fin (n + 1) → Option I → ℕ)
    (hv : ∀ b j i, 0 < v b j i)
    (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (hpositive : ∀ b z, (c b).source.weight z ≠ 0 → ((c b).length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε)
    (hlen : ∀ b j, L ≤ (s b j).length)
    {M : ℕ} (hM : 0 < M)
    (hscale : ∀ b, (M : ℝ) / (((c b).length : ℝ) * ∏ j, ((s b j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : positiveModerateSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (haccuracy : (2 * positiveModerateSpectrumConstant n J.card U V *
        2 ^ positiveModerateSpectrumExponent n J.card +
      W * (2 ^ positiveModerateLengthExponent n * positiveModerateLengthConstant n U) ^ t) * ζ ≤ ε) :
    spectrumTail (positiveModerateSpectrumCover J M n U V L ζ)
      (fun k => ‖∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (u b) (v b) 0 M J k‖) ≤ ε := by
  refine positiveModerateSpectrum_tail M n t
    (fun b k => weightedAffineModerateGridCoefficient (c b) (s b) (u b) (v b) 0 M J k) hU hV hW hL hζ hζ1 hε
    (by simpa only [Fintype.card_coe] using hB)
    (by simpa only [Fintype.card_coe] using hsize) ?_
    (by simpa only [Fintype.card_coe] using haccuracy)
  intro δ hδ hδ1 hstart b k hk
  apply weightedPositiveAffineModerateGridCoefficient_minor_polynomial (c b) (s b) A hA
    (hc b) (h b) (u b) (v b) (hv b) (hstride b) (hpositive b) hV hδ hδ1 (fun j => hstart.trans (hlen b j))
    hM (hscale b) J hJ k
  simpa only [Fintype.card_coe] using hk

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def positiveModerateAccuracyScale (n j t : ℕ) (U V W : ℝ) : ℝ :=
  1 + (2 * positiveModerateSpectrumConstant n j U V * 2 ^ positiveModerateSpectrumExponent n j +
    W * (2 ^ positiveModerateLengthExponent n * positiveModerateLengthConstant n U) ^ t)

noncomputable def positiveModerateRetainedBias (n j t : ℕ) (U V W ε : ℝ) : ℝ :=
  ε / positiveModerateAccuracyScale n j t U V W

theorem positiveModerateAccuracyScale_one_le (n j t : ℕ) {U V W : ℝ}
    (hU : 1 ≤ U) (hW : 0 ≤ W) :
    1 ≤ positiveModerateAccuracyScale n j t U V W := by
  have hL := (positiveModerateLengthConstant_pos n hU).le
  have hC : 0 ≤ positiveModerateSpectrumConstant n j U V := by
    unfold positiveModerateSpectrumConstant
    positivity
  unfold positiveModerateAccuracyScale
  exact le_add_of_nonneg_right (by positivity)

theorem positiveModerateRetainedBias_spec (n j t : ℕ) {U V W ε : ℝ}
    (hU : 1 ≤ U) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < positiveModerateRetainedBias n j t U V W ε ∧
    positiveModerateRetainedBias n j t U V W ε ≤ 1 ∧
    (2 * positiveModerateSpectrumConstant n j U V * 2 ^ positiveModerateSpectrumExponent n j +
      W * (2 ^ positiveModerateLengthExponent n * positiveModerateLengthConstant n U) ^ t) *
        positiveModerateRetainedBias n j t U V W ε ≤ ε := by
  have hD := positiveModerateAccuracyScale_one_le n j t (V := V) hU hW
  have hD0 : 0 < positiveModerateAccuracyScale n j t U V W := lt_of_lt_of_le zero_lt_one hD
  have hb : 0 < positiveModerateRetainedBias n j t U V W ε := div_pos hε hD0
  refine ⟨hb, (div_le_one hD0).mpr (hε1.trans hD), ?_⟩
  calc
    _ ≤ positiveModerateAccuracyScale n j t U V W *
        positiveModerateRetainedBias n j t U V W ε := by
      apply mul_le_mul_of_nonneg_right _ hb.le
      unfold positiveModerateAccuracyScale
      linarith
    _ = ε := by
      unfold positiveModerateRetainedBias
      field_simp

noncomputable def positiveModerateSpectrumCardBudget (n j t : ℕ) (U V W ε : ℝ) : ℝ :=
  positiveModerateSpectrumConstant n j U V /
      positiveModerateRetainedBias n j t U V W ε ^ positiveModerateSpectrumExponent n j +
    W * positiveModerateLengthConstant n U ^ t /
      positiveModerateRetainedBias n j t U V W ε ^ (positiveModerateLengthExponent n * t)

theorem positiveModerateSpectrumCover_card_budget (J : Type*) [Fintype J] [DecidableEq J]
    (M n t : ℕ) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t) :
    ((positiveModerateSpectrumCover J M n U V L
      (positiveModerateRetainedBias n (Fintype.card J) t U V W ε)).card : ℝ) ≤
        positiveModerateSpectrumCardBudget n (Fintype.card J) t U V W ε := by
  obtain ⟨hζ, hζ1, _⟩ := positiveModerateRetainedBias_spec n (Fintype.card J) t hU hW hε hε1
  exact positiveModerateSpectrumCover_card J M n t hU hV hW hL hζ hζ1 hsize

theorem positiveModerateSpectrum_absolute_cap {B J : Type*}
    [Fintype B] [Fintype J] [DecidableEq J]
    (M n t : ℕ) (coeff : B → (J → Fin M) → ℂ) {U V W L : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t)
    (hunit : ∀ b k, ‖coeff b k‖ ≤ 1)
    (htail : spectrumTail (positiveModerateSpectrumCover J M n U V L
      (positiveModerateRetainedBias n (Fintype.card J) t U V W 1))
        (fun k => ‖∏ b, coeff b k‖) ≤ 1) :
    (∑ k, ‖∏ b, coeff b k‖) ≤
      positiveModerateSpectrumCardBudget n (Fintype.card J) t U V W 1 + 1 := by
  exact (product_spectrum_absolute_cap coeff _ hunit).trans
    (add_le_add (positiveModerateSpectrumCover_card_budget J M n t hU hV hW hL
      zero_lt_one le_rfl hsize) htail)

theorem weightedPositiveModerateSpectrum_absolute_cap {B I : Type*}
    [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (M t : ℕ) (J : Finset (Finset I)) {U V W L : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (htail : spectrumTail (positiveModerateSpectrumCover J M n U V L
      (positiveModerateRetainedBias n J.card t U V W 1))
        (fun k => ‖∏ b, weightedModerateGridCoefficient (c b) (s b) 0 M J k‖) ≤ 1) :
    (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) 0 M J k‖) ≤
      positiveModerateSpectrumCardBudget n J.card t U V W 1 + 1 := by
  classical
  have hc := positiveModerateSpectrum_absolute_cap M n t
    (fun b k => weightedModerateGridCoefficient (c b) (s b) 0 M J k)
    hU hV hW hL (by simpa only [Fintype.card_coe] using hsize)
    (fun b k => weightedModerateGridCoefficient_norm_le_one (c b) (s b) 0 M J k)
    (by simpa only [Fintype.card_coe] using htail)
  simpa only [Fintype.card_coe] using hc

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedAffineModerateGridCoefficient_norm_le_one {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (u : Fin n → Option I → ℝ) (v : Fin n → Option I → ℕ)
    (shift : ℝ) (M : ℕ) (J : Finset (Finset I)) (k : J → Fin M) :
    ‖weightedAffineModerateGridCoefficient c s u v shift M J k‖ ≤ 1 := by
  let p := FiniteProbabilityWeights.pi (fun j => (s j).source)
  apply (c.source.norm_complexMean_le_mean_norm _).trans
  apply (c.source.mean_mono (fun z => ?_)).trans_eq (c.source.mean_const 1)
  exact (p.norm_complexMean_le_mean_norm _).trans_eq (by
    simp only [CircleFourier.norm_character, p.mean_const])

theorem weightedPositiveAffineModerateSpectrum_absolute_cap {B I : Type*}
    [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L : ℝ} {t : ℕ}
    (hU : 1 ≤ U) (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (u : B → Fin (n + 1) → Option I → ℝ) (v : B → Fin (n + 1) → Option I → ℕ)
    (hv : ∀ b j i, 0 < v b j i)
    (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (hpositive : ∀ b z, (c b).source.weight z ≠ 0 → ((c b).length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hlen : ∀ b j, L ≤ (s b j).length)
    {M : ℕ} (hM : 0 < M)
    (hscale : ∀ b, (M : ℝ) / (((c b).length : ℝ) * ∏ j, ((s b j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : positiveModerateSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
 :
    (∑ k, ‖∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (u b) (v b) 0 M J k‖) ≤
      positiveModerateSpectrumCardBudget n J.card t U V W 1 + 1 := by
  obtain ⟨hζ,hζ1,hacc⟩ := positiveModerateRetainedBias_spec n J.card t (V := V) hU hW
    (by norm_num : (0 : ℝ) < 1) le_rfl
  have ht := weightedPositiveAffineModerate_uniform_spectrum_tail c s A hA hU hc h u v hv hstride
    hpositive hV hW hL hζ hζ1 (by norm_num : (0 : ℝ) ≤ 1) hlen hM hscale J hJ hB hsize hacc
  have he := positiveModerateSpectrum_absolute_cap M n t
    (fun b k => weightedAffineModerateGridCoefficient (c b) (s b) (u b) (v b) 0 M J k)
    hU hV hW hL (by simpa only [Fintype.card_coe] using hsize)
    (fun b k => weightedAffineModerateGridCoefficient_norm_le_one (c b) (s b) (u b) (v b) 0 M J k)
    (by simpa only [Fintype.card_coe] using ht)
  simpa only [Fintype.card_coe] using he

end Erdos3

end

section

namespace Erdos3

noncomputable def positiveRetainedFrequencyBound (n d : ℕ) (U V ζ : ℝ) : ℝ :=
  (⌈positiveModerateCoverConstant n d U V / ζ ^ positiveModerateCoverExponent n d⌉₊ : ℝ)

noncomputable def positiveRetainedDenominatorBound (n d t : ℕ) (U V W ζ : ℝ) : ℝ :=
  max ((positiveRetainedFrequencyBound n d U V ζ + 1) ^ d)
    (W * positiveModerateLengthConstant n U ^ t / ζ ^ (positiveModerateLengthExponent n * t))

theorem positiveRetainedFrequencyBound_nonneg (n d : ℕ) (U V ζ : ℝ) :
    0 ≤ positiveRetainedFrequencyBound n d U V ζ := Nat.cast_nonneg _

theorem positiveRetainedDenominatorBound_one_le (n d t : ℕ) (U V W ζ : ℝ) :
    1 ≤ positiveRetainedDenominatorBound n d t U V W ζ := by
  apply (one_le_pow₀ (show 1 ≤ positiveRetainedFrequencyBound n d U V ζ + 1 by
    linarith [positiveRetainedFrequencyBound_nonneg n d U V ζ])).trans
  exact le_max_left _ _

theorem positiveModerateSpectrumCover_character {J : Type*} [Fintype J] [DecidableEq J]
    {K M : ℕ} (hK : 0 < K) (hKM : K ≤ M) (n t : ℕ) {U V W L ζ : ℝ}
    (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t)
    (k : J → Fin M) (hk : k ∈ positiveModerateSpectrumCover J M n U V L ζ) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ positiveRetainedDenominatorBound n (Fintype.card J) t U V W ζ ∧
      ∃ (a : J → ℤ) (ω : J → ℝ),
        (∀ j, |ω j| ≤ positiveRetainedFrequencyBound n (Fintype.card J) U V ζ) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ω j / K :=
  lengthAwarePolynomialGrid_character hK hKM hL hW hsize k hk

theorem positiveModerateSpectrumCover_modes {J : Type*} [Fintype J] [DecidableEq J]
    {K M : ℕ} (hK : 0 < K) (hKM : K ≤ M) (n t : ℕ) {U V W L ζ : ℝ}
    (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hsize : (M : ℝ) ^ Fintype.card J ≤ W * L ^ t) :
    ∃ (D : (J → Fin M) → ℕ) (a : (J → Fin M) → J → ℤ) (ω : (J → Fin M) → J → ℝ),
      (∀ k, 0 < D k) ∧ ∀ k ∈ positiveModerateSpectrumCover J M n U V L ζ,
        (D k : ℝ) ≤ positiveRetainedDenominatorBound n (Fintype.card J) t U V W ζ ∧
        (∀ j, |ω k j| ≤ positiveRetainedFrequencyBound n (Fintype.card J) U V ζ) ∧
        ∀ j, ((k j).val : ℝ) / M = (a k j : ℝ) / D k + ω k j / K := by
  classical
  have hex (k : J → Fin M) : ∃ D : ℕ, 0 < D ∧ ∃ (a : J → ℤ) (ω : J → ℝ),
      k ∈ positiveModerateSpectrumCover J M n U V L ζ →
        (D : ℝ) ≤ positiveRetainedDenominatorBound n (Fintype.card J) t U V W ζ ∧
        (∀ j, |ω j| ≤ positiveRetainedFrequencyBound n (Fintype.card J) U V ζ) ∧
        ∀ j, ((k j).val : ℝ) / M = (a j : ℝ) / D + ω j / K := by
    by_cases hk : k ∈ positiveModerateSpectrumCover J M n U V L ζ
    · obtain ⟨D, hD, hb, a, ω, hω, he⟩ :=
        positiveModerateSpectrumCover_character hK hKM n t hL hW hsize k hk
      exact ⟨D, hD, a, ω, fun _ => ⟨hb, hω, he⟩⟩
    · exact ⟨1, Nat.zero_lt_one, 0, 0, fun h => (hk h).elim⟩
  choose D hD a ω h using hex
  exact ⟨D, a, ω, hD, h⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem positiveCoefficientSource_toNat_spec (c : NormalizedScalarCubeSource Empty)
    (hpositive : ∀ z, c.source.weight z ≠ 0 → (c.length : ℝ) / 4 ≤ (z none : ℝ))
    (z : IntegerScalarCubeBox Empty c.length) (hz : c.source.weight z ≠ 0) :
    0 < (z none : ℤ).toNat ∧ ((z none : ℤ).toNat : ℤ) = (z none : ℤ) ∧
      (z none : ℤ).toNat < c.length := by
  have hlen : (0 : ℝ) < c.length := by exact_mod_cast c.length_pos
  have hzR : (0 : ℝ) < (z none : ℝ) := lt_of_lt_of_le (by positivity) (hpositive z hz)
  have hzZ : (0 : ℤ) < (z none : ℤ) := by exact_mod_cast hzR
  have hupper := (Finset.mem_Ico.mp (z none).property).2
  exact ⟨by omega, Int.toNat_of_nonneg hzZ.le, by omega⟩

theorem positiveCoefficientSource_fixed_mixture (c : NormalizedScalarCubeSource Empty)
    (hpositive : ∀ z, c.source.weight z ≠ 0 → (c.length : ℝ) / 4 ≤ (z none : ℝ))
    (F : IntegerScalarCubeBox Empty c.length → ℤ → ℂ) :
    c.source.complexMean (fun z =>
      (fixedPositiveCoefficientSource (z none : ℤ).toNat).source.complexMean
        (fun x => F z (x none : ℤ))) =
      c.source.complexMean (fun z => F z (z none : ℤ)) := by
  simp_rw [fixedPositiveCoefficientSource_complexMean]
  unfold FiniteProbabilityWeights.complexMean
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : c.source.weight z = 0
  · simp only [hz, Complex.ofReal_zero, zero_mul]
  · dsimp only
    rw [(positiveCoefficientSource_toNat_spec c hpositive z hz).2.1]

theorem principalNormalizedSource_fixed_mixture {K T γ : ℝ}
    (hK : 0 < K) (hT : 0 < T) (hγ : 0 < γ)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T))
    (F : IntegerScalarCubeBox Empty (principalNormalizedSource hK hT hγ hlarge).length →
      ℤ → ℂ) :
    (principalNormalizedSource hK hT hγ hlarge).source.complexMean (fun z =>
      (fixedPositiveCoefficientSource (z none : ℤ).toNat).source.complexMean
        (fun x => F z (x none : ℤ))) =
      (principalNormalizedSource hK hT hγ hlarge).source.complexMean
        (fun z => F z (z none : ℤ)) :=
  positiveCoefficientSource_fixed_mixture _
    (principalNormalizedSource_positive_support hK hT hγ hlarge) F

theorem positiveCoefficientSource_fixed_primitive (c : NormalizedScalarCubeSource Empty)
    {N : ℕ} (hshort : c.length ≤ N) (A : ℝ≥0)
    (z : IntegerScalarCubeBox Empty c.length) :
    ScalarCubePrimitiveBudget (fixedPositiveCoefficientSource (z none : ℤ).toNat) A
      (scalarCubePrimitiveEnvelope Empty A 1 0 (N + 1)) := by
  apply fixedPositiveCoefficientSource_primitive_of_le
  have hu := (Finset.mem_Ico.mp (z none).property).2
  omega

theorem positiveCoefficientSource_fixed_scale (c : NormalizedScalarCubeSource Empty)
    (hpositive : ∀ z, c.source.weight z ≠ 0 → (c.length : ℝ) / 4 ≤ (z none : ℝ))
    (z : IntegerScalarCubeBox Empty c.length) (hz : c.source.weight z ≠ 0)
    {M P V : ℝ} (hP : 0 < P) (hV : 0 ≤ V)
    (hscale : M / ((c.length : ℝ) * P) ≤ V) :
    M / (((fixedPositiveCoefficientSource (z none : ℤ).toNat).length : ℝ) * P) ≤
      4 * V := by
  have hlen : (0 : ℝ) < c.length := by exact_mod_cast c.length_pos
  have heZ := (positiveCoefficientSource_toNat_spec c hpositive z hz).2.1
  have heR : ((z none : ℤ).toNat : ℝ) = (z none : ℝ) := by exact_mod_cast heZ
  have hquarter := hpositive z hz
  have hlenle : (c.length : ℝ) ≤
      4 * ((fixedPositiveCoefficientSource (z none : ℤ).toNat).length : ℝ) := by
    simp only [fixedPositiveCoefficientSource_length, Nat.cast_add, Nat.cast_one]
    linarith
  have hscale' := (div_le_iff₀ (mul_pos hlen hP)).mp hscale
  apply (div_le_iff₀ (mul_pos (by exact_mod_cast
    (fixedPositiveCoefficientSource (z none : ℤ).toNat).length_pos) hP)).mpr
  have hbound := mul_le_mul_of_nonneg_left hlenle (mul_nonneg hV hP.le)
  nlinarith

theorem fixedPositiveCoefficientSource_gridCoefficient {I : Type*}
    [Fintype I] [DecidableEq I] {n : ℕ} (a : ℕ)
    (s : Fin n → NormalizedScalarCubeSource I) (shift : ℝ) (M : ℕ)
    (J : Finset (Finset I)) (k : J → Fin M) :
    weightedModerateGridCoefficient (fixedPositiveCoefficientSource a) s shift M J k =
      (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
        (fun x => CircleFourier.character
          (((shift + (a : ℝ)) * booleanBlockPhase (gridJetFrequency M J k)
            (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle)) := by
  have he := fixedPositiveCoefficientSource_complexMean a
    (fun z => (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun x => CircleFourier.character
        (((shift + (z : ℝ)) * booleanBlockPhase (gridJetFrequency M J k)
          (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle)))
  simpa only [weightedModerateGridCoefficient, Int.cast_natCast] using he

theorem fixedPositiveCoefficientSource_uniform_spectrum_tail
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {n N : ℕ}
    (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (z : ∀ b, IntegerScalarCubeBox Empty (c b).length)
    (hz : ∀ b, (c b).source.weight (z b) ≠ 0)
    (hpositive : ∀ b u, (c b).source.weight u ≠ 0 →
      ((c b).length : ℝ) / 4 ≤ (u none : ℝ))
    (hshort : ∀ b, (c b).length ≤ N)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ζ ε : ℝ} {t : ℕ}
    (hU : 1 ≤ U) (hbudget : scalarCubePrimitiveEnvelope Empty A 1 0 (N + 1) ≤ U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (hε : 0 ≤ ε)
    (hlen : ∀ b j, L ≤ (s b j).length)
    {M : ℕ} (hM : 0 < M)
    (hscale : ∀ b, (M : ℝ) / (((c b).length : ℝ) *
      ∏ j, ((s b j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : positiveModerateSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (haccuracy : (2 * positiveModerateSpectrumConstant n J.card U (4 * V) *
        2 ^ positiveModerateSpectrumExponent n J.card +
      W * (2 ^ positiveModerateLengthExponent n * positiveModerateLengthConstant n U) ^ t) * ζ ≤ ε) :
    spectrumTail (positiveModerateSpectrumCover J M n U (4 * V) L ζ)
      (fun k => ‖∏ b, (FiniteProbabilityWeights.pi (fun j => (s b j).source)).complexMean
        (fun x => CircleFourier.character
          (((z b none : ℝ) * booleanBlockPhase (gridJetFrequency M J k)
            (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle))‖) ≤ ε := by
  have hfixed := weightedPositiveModerate_uniform_spectrum_tail
    (fun b => fixedPositiveCoefficientSource (z b none : ℤ).toNat) s A hA hU
    (fun b => (positiveCoefficientSource_fixed_primitive (c b) (hshort b) A (z b)).mono hbudget)
    h (fun b u hu => fixedPositiveCoefficientSource_positive _
      (positiveCoefficientSource_toNat_spec (c b) (hpositive b) (z b) (hz b)).1 u hu)
    (show 0 ≤ 4 * V by positivity) hW hL hζ hζ1 hε hlen hM
    (fun b => positiveCoefficientSource_fixed_scale (c b) (hpositive b) (z b) (hz b)
      (Finset.prod_pos (fun j _ => by exact_mod_cast (s b j).length_pos)) hV (hscale b))
    J hJ hB hsize haccuracy
  have hvalue (b : B) : ((z b none : ℤ).toNat : ℝ) = (z b none : ℝ) := by
    exact_mod_cast (positiveCoefficientSource_toNat_spec (c b) (hpositive b) (z b) (hz b)).2.1
  simpa only [fixedPositiveCoefficientSource_gridCoefficient, zero_add, hvalue] using hfixed

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedArrayImageSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module Submodule
open scoped BigOperators Matrix

theorem mixedArrayIntegerImage_inChart {D I J O : Type*}
    [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
    (o : OrthonormalBasis I ℝ W) (A : Matrix O J ℤ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hsmall : ∀ t, C * ((Fintype.card I : ℝ) + 1) * (∑ j, |(A t j : ℝ)| * R) ≤ 1 / 4)
    (c w : I → J → ℝ) (hw : ∀ i j, 0 < w i j)
    (hcw : ∀ i j, |c i j| + w i j ≤ R) (p : Fin n → J → PMF ℤ)
    (hp : ∀ z j k, k ∈ (p z j).support → |(k : ℝ) / basisAxisScale b z| ≤ R)
    (x : (I → J → ℝ) × (Fin n → J → ℤ)) (hx : mixedArraySupported c w p x) :
    mixedArrayInChart W b o (mixedArrayIntegerImage A x) := by
  have hs (j) := (mixedCoefficientDensity_support (fun i => c i j) (fun i => w i j)
    (fun z => p z j) (mixedArrayRegroup I (Fin n) J x j)).mp (hx j)
  have hbound (t) (v : J → ℝ) (hv : ∀ j, |v j| ≤ R) :
      |∑ j, (A t j : ℝ) * v j| ≤ ∑ j, |(A t j : ℝ)| * R := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
  intro t
  apply normalizedMixedPoint_small W b o hC
    (Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) hR)) hchart (hsmall t)
  · intro i
    exact hbound t (x.1 i) (fun j =>
      (affineProbabilityProfile_abs_le _ (hw i j) ((hs j).1 i)).trans (hcw i j))
  · intro z
    change |(((A *ᵥ x.2 z) t : ℤ) : ℝ) / basisAxisScale b z| ≤ _
    have he : (((A *ᵥ x.2 z) t : ℤ) : ℝ) / basisAxisScale b z =
        ∑ j, (A t j : ℝ) * ((x.2 z j : ℝ) / basisAxisScale b z) := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]
    rw [he]
    exact hbound t _ (fun j => hp z j _ ((hs j).2 z))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.EuclideanJetDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

theorem siteImage_density_euclideanJet {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {J : Fin m → Type*}
    [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (SiteTorus (Finset α) U)] [BorelSpace (SiteTorus (Finset α) U)]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (ρ : Measure (CoefficientTorus (K := K) U)) :
    let E := coefficientSiteTorusMap U (integerAffineCube root D)
    let π := Set.rangeFactorization E
    let e := euclideanSiteImageHomeomorph U root D a ha hperiod
    let ξ := Measure.pi (fun j => Measure.pi (fun _ : BoundedBooleanJet α (j.val + 1) => ν j))
    ∀ g : Set.range E → ℝ, Continuous g → ∀ {B : ℝ},
      (∀ y, g y ∈ Set.Icc (0 : ℝ) B) → (∫ y, g y ∂μ.map π) = 1 →
      ρ.map π = realDensityMeasure (μ.map π) g →
      let f := fun z => g (e.symm z)
      Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) B) ∧
        Integrable f ξ ∧ (∫ z, f z ∂ξ) = 1 ∧ (∀ y, f (e y) = g y) ∧
        ρ.map (euclideanCoefficientJetMap U root D
          (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α))) =
          realDensityMeasure ξ f := by
  intro E π e ξ g hgc B hcap hmass hlaw f
  let eM := e.toMeasurableEquiv
  have hhaar : (μ.map π).map eM = ξ := euclideanSiteImageHomeomorph_haar U root D a ha hperiod μ ν
  have hfc : Continuous f := hgc.comp e.symm.continuous
  have hfb (z) : f z ∈ Set.Icc (0 : ℝ) B := hcap (e.symm z)
  let : ∀ j, IsProbabilityMeasure (Measure.pi (fun _ : BoundedBooleanJet α (j.val + 1) => ν j)) :=
    fun _ => Measure.pi.instIsProbabilityMeasure _
  let : IsProbabilityMeasure ξ := Measure.pi.instIsProbabilityMeasure _
  have hfi : Integrable f ξ := Integrable.of_bound hfc.aestronglyMeasurable B
    (ae_of_all _ (fun z => by rw [Real.norm_of_nonneg (hfb z).1]; exact (hfb z).2))
  have hfvalue (y) : f (e y) = g y := congrArg g (e.symm_apply_apply y)
  have hfmass : (∫ z, f z ∂ξ) = 1 := by
    rw [← hhaar, integral_map_equiv]
    change (∫ y, g (e.symm (e y)) ∂μ.map π) = 1
    simpa only [Homeomorph.symm_apply_apply] using hmass
  refine ⟨hfc, hfb, hfi, hfmass, hfvalue, ?_⟩
  have hπ : Measurable π := (coefficientSiteTorusMap_continuous U _).rangeFactorization.measurable
  calc
    _ = (ρ.map π).map eM := (Measure.map_map eM.measurable hπ).symm
    _ = realDensityMeasure ξ f := by
      rw [hlaw, realDensityMeasure_map_equiv, hhaar]
      rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.LowJetDensity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical

theorem siteImage_density_lowJet {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {J : Fin m → Type*}
    [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (SiteTorus (Finset α) U)] [BorelSpace (SiteTorus (Finset α) U)]
    [∀ j, MeasurableSpace (SubspaceArrayTorus (BoundedBooleanJet α (j.val + 1)) (U j))]
    [∀ j, BorelSpace (SubspaceArrayTorus (BoundedBooleanJet α (j.val + 1)) (U j))]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (SubspaceArrayTorus (BoundedBooleanJet α (j.val + 1)) (U j)))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (ρ : Measure (CoefficientTorus (K := K) U)) :
    let E := coefficientSiteTorusMap U (integerAffineCube root D)
    let π := Set.rangeFactorization E
    let κ := fun y : Set.range E => siteBooleanJetTorusMap U
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α)) y.val
    ∀ g : Set.range E → ℝ, Continuous g → ∀ {B : ℝ},
      (∀ y, g y ∈ Set.Icc (0 : ℝ) B) → (∫ y, g y ∂μ.map π) = 1 →
      ρ.map π = realDensityMeasure (μ.map π) g →
      ∃ f : LowBooleanJetTorus α U → ℝ,
        Continuous f ∧ (∀ z, f z ∈ Set.Icc (0 : ℝ) B) ∧
        Integrable f (Measure.pi ν) ∧ (∫ z, f z ∂Measure.pi ν) = 1 ∧
        (∀ y, f (κ y) = g y) ∧
        ρ.map (coefficientBooleanJetTorusMap U root D
          (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α))) =
          realDensityMeasure (Measure.pi ν) f := by
  intro E π κ g hgc B hcap hmass hlaw
  let ψ := lowJetSiteImageSection U root D a ha hperiod
  let f : LowBooleanJetTorus α U → ℝ := fun z => g (ψ z)
  have hfc : Continuous f := hgc.comp (lowJetSiteImageSection_continuous U root D a ha hperiod)
  have hfb (z) : f z ∈ Set.Icc (0 : ℝ) B := hcap (ψ z)
  have hvalue (y) : f (κ y) = g y := congrArg g (lowJetSiteImageSection_site U root D a ha hperiod y)
  have hκ : Measurable κ := ((siteBooleanJetTorusMap_continuous U
    (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α))).comp
    (continuous_subtype_val : Continuous (Subtype.val : Set.range E → SiteTorus (Finset α) U))).measurable
  have hπ : Measurable π :=
    (coefficientSiteTorusMap_continuous U (integerAffineCube root D)).rangeFactorization.measurable
  have hp : MeasurePreserving κ (μ.map π) (Measure.pi ν) := ⟨hκ,
    coefficientSiteImage_booleanJet_haar U root D a ha hperiod
      (fun j => (Subtype.val : BoundedBooleanJet α (j.val + 1) → Finset α))
      (fun _ => Subtype.val_injective) (fun _ o => o.property) μ ν⟩
  have hfi : Integrable f (Measure.pi ν) := Integrable.of_bound hfc.aestronglyMeasurable B
    (ae_of_all _ (fun z => by rw [Real.norm_of_nonneg (hfb z).1]; exact (hfb z).2))
  have hfmass : (∫ z, f z ∂Measure.pi ν) = 1 := by
    rw [← hp.map_eq, integral_map hκ.aemeasurable hfc.aestronglyMeasurable]
    simp_rw [hvalue]
    exact hmass
  refine ⟨f, hfc, hfb, hfi, hfmass, hvalue, ?_⟩
  calc
    _ = (ρ.map π).map κ := (Measure.map_map hκ hπ).symm
    _ = (realDensityMeasure (μ.map π) g).map κ := congrArg (fun σ => σ.map κ) hlaw
    _ = realDensityMeasure (Measure.pi ν) f := by
      have hg : g = fun y => f (κ y) := funext (fun y => (hvalue y).symm)
      rw [hg]
      exact measurePreserving_realDensity_map (μ.map π) (Measure.pi ν) κ hp f
        hfc.measurable hfi (fun z => (hfb z).1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.MatchedFlatNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

variable {N : ℕ} [NeZero N]

theorem matched_flat_integral_of_niltest_comparison
    (L : Finset (ZMod N)) (S : CyclicBohr.Set N)
    (hS : S.IsRankRegular) (hS1 : S.radius ≤ 1)
    (A B f g : ZMod N → ℝ) (z : ZMod N)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
    {epsilon p C D R P M : ℝ} (hepsilon : 0 < epsilon) (hp : 1 ≤ p)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hMcap : M ≤ Real.exp (C * p)) (hwidth : Real.exp (-R) ≤ S.radius)
    {q : ℕ} (hq : 0 < q)
    (horder : (1 + C + (D + 1) + Real.log 3) * p ≤ (q : ℝ) * Real.log 2)
    (hA : ∀ x, 0 ≤ A x ∧ A x ≤ Real.exp p)
    (hB : ∀ x, 0 ≤ B x ∧ B x ≤ Real.exp p)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hgcap : ∀ x, g x / v ≤ M)
    (hfsupport : ∀ x, x ∉ L → f x = 0) (hfmean : (𝔼 x ∈ L, f x) = u)
    (hflat : LocalConvolution.sumLp S.carrier
      (fun x => LocalConvolution.convolution L (fun y => f y / u) (fun y => g y / v) x - 1) q ≤
        flatComparisonDelta epsilon)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B) :
    matchedIntegral L S.carrier (fun x => A (z + x) - (1 + epsilon) * B (z + x)) f g ≤
      Real.exp (-(D * p)) * (u * v) ^ (1 / 4 : ℝ) := by
  have hp0 : 0 ≤ p := by linarith
  have hE : 0 ≤ (D + 2) * p := by positivity
  have hmean := S.small_sum_average_of_exponential_niltest_comparison hS hS1 A B
    (Real.exp_nonneg p) hp0 hE hR le_rfl hwidth
    (fun x => (hA x).1) (fun x => (hB x).2) hcomplexity hprecision hcompare z
  obtain ⟨hdelta, hdelta4, hcoeff⟩ := flatComparisonDelta_spec hepsilon
  have heta : Real.exp (-((D + 2) * p)) ≤ Real.exp (-(D * p)) / 4 := by
    have hfirst := exp_extra_decay_le_half (D := D + 1) hp
    have hsecond := exp_extra_decay_le_half (D := D) hp
    have heq : D + 1 + 1 = D + 2 := by ring
    rw [heq] at hfirst
    linarith
  apply matched_flat_integral_decay L S.carrier
    (fun x => A (z + x)) (fun x => B (z + x)) f g hu hv hu1 hv1 hq
    (Real.exp_nonneg p) hM hepsilon.le hdelta (hdelta4.trans (by norm_num)) hcoeff
    hp hC (by simp only [one_mul, le_refl]) hMcap heta horder
    (fun x => hA (z + x)) (fun x => hB (z + x)) hf hg hgcap hfsupport hfmean hflat
  simpa only [add_assoc] using hmean

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RefinementEnlargement
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem mixed_center_contraction {ι : Type*} (Z : Finset ι)
    (small : ι → Prop) [DecidablePred small] (P C : ι → ℝ) {Phi rho : ℝ}
    (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hsmall : (𝔼 z ∈ Z, if small z then P z else 0) ≤ Phi / 2)
    (htotal : (𝔼 z ∈ Z, P z) ≤ Phi)
    (hCsmall : ∀ z ∈ Z, small z → C z ≤ P z)
    (hClarge : ∀ z ∈ Z, ¬ small z → C z ≤ rho * P z) :
    (𝔼 z ∈ Z, C z) ≤ ((1 + rho) / 2) * Phi := by
  let A := 𝔼 z ∈ Z, if small z then P z else 0
  let B := 𝔼 z ∈ Z, if small z then 0 else P z
  have hsplit : A + B = 𝔼 z ∈ Z, P z := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro z _
    split_ifs <;> simp
  have hbound : (𝔼 z ∈ Z, C z) ≤ A + rho * B := by
    calc
      _ ≤ 𝔼 z ∈ Z, ((if small z then P z else 0) + rho * (if small z then 0 else P z)) := by
        apply Finset.expect_le_expect
        intro z hz
        by_cases hs : small z
        · simpa only [ite_eq_left hs, mul_zero, add_zero] using hCsmall z hz hs
        · simpa only [ite_eq_right hs, zero_add] using hClarge z hz hs
      _ = _ := by rw [Finset.expect_add_distrib, ← Finset.mul_expect]
  exact hbound.trans (combine_matched_potential_contractions hrho hrho1 hsmall
    (by simpa only [hsplit] using htotal))

theorem parent_center_potential_contraction
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B L : Finset G) (hB : B.Nonempty) (hL : L.Nonempty)
    (f g : G → ℝ) (Q : G → G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfsupport : ∀ x, x ∉ B → f x = 0) (hgsupport : ∀ x, x ∉ B → g x = 0)
    {c₀ K rho : ℝ} (hc₀ : 0 ≤ c₀) (hK : 0 ≤ K) (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hcapf : ∀ x, cellAverage L f x ≤ K * (𝔼 r ∈ B, f r))
    (hcapg : ∀ y, cellAverage L g y ≤ K * (𝔼 r ∈ B, g r))
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hsmall : ∀ x ∈ B, ∀ y ∈ B,
      cellAverage L f x < c₀ * (𝔼 r ∈ B, f r) ∨ cellAverage L g y < c₀ * (𝔼 r ∈ B, g r) →
      Q x y ≤ (cellAverage L f x * cellAverage L g y) ^ (1 / 4 : ℝ))
    (hlarge : ∀ x ∈ B, ∀ y ∈ B,
      ¬ (cellAverage L f x < c₀ * (𝔼 r ∈ B, f r) ∨ cellAverage L g y < c₀ * (𝔼 r ∈ B, g r)) →
      Q x y ≤ rho * (cellAverage L f x * cellAverage L g y) ^ (1 / 4 : ℝ)) :
    (𝔼 x ∈ B, 𝔼 y ∈ B, Q x y) ≤
      ((1 + rho) / 2) * ((𝔼 r ∈ B, f r) * (𝔼 r ∈ B, g r)) ^ (1 / 4 : ℝ) := by
  classical
  have hu : 0 ≤ 𝔼 r ∈ B, f r := Finset.expect_nonneg (fun r _ => hf r)
  have hv : 0 ≤ 𝔼 r ∈ B, g r := Finset.expect_nonneg (fun r _ => hg r)
  have hsmallMean := expect_smallRatioCenterPotential_le B L hB f g hf hg hu hv hc₀ hK
    hcapf hcapg hfactor
  have htotal := parent_cell_potential_le B L hB hL f g hf hg hfsupport hgsupport
  have h := mixed_center_contraction (B ×ˢ B)
    (fun z => cellAverage L f z.1 < c₀ * (𝔼 r ∈ B, f r) ∨
      cellAverage L g z.2 < c₀ * (𝔼 r ∈ B, g r))
    (fun z => (cellAverage L f z.1 * cellAverage L g z.2) ^ (1 / 4 : ℝ))
    (fun z => Q z.1 z.2) hrho hrho1
    (by simpa only [Finset.expect_product, smallRatioCenterPotential] using hsmallMean)
    (by simpa only [Finset.expect_product] using htotal)
    (fun z hz hs => hsmall z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2 hs)
    (fun z hz hs => hlarge z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2 hs)
  simpa only [Finset.expect_product] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem center_refinement_integral_bound {ι : Type*} (Z : Finset ι) (hZ : Z.Nonempty)
    (active : ι → Prop) [DecidablePred active] (I J P : ι → ℝ)
    {epsilon eta Phi : ℝ} (hepsilon : 0 ≤ epsilon) (heta : 0 ≤ eta)
    (hP : ∀ z ∈ Z, 0 ≤ P z) (hmean : (𝔼 z ∈ Z, P z) ≤ Phi)
    (hterminal : ∀ z ∈ Z, ¬ active z → I z ≤ epsilon * P z)
    (hsurviving : ∀ z ∈ Z, active z → |J z - I z| ≤ eta) :
    (𝔼 z ∈ Z, I z) ≤ (𝔼 z ∈ Z, if active z then J z else 0) + epsilon * Phi + eta := by
  have hpoint : ∀ z ∈ Z, I z ≤ (if active z then J z else 0) + epsilon * P z + eta := by
    intro z hz
    by_cases ha : active z
    · rw [ite_eq_left ha]
      have h := (abs_le.mp (hsurviving z hz ha)).1
      have hn := mul_nonneg hepsilon (hP z hz)
      linarith
    · rw [ite_eq_right ha, zero_add]
      exact (hterminal z hz ha).trans (le_add_of_nonneg_right heta)
  calc
    _ ≤ 𝔼 z ∈ Z, ((if active z then J z else 0) + epsilon * P z + eta) :=
      Finset.expect_le_expect hpoint
    _ = (𝔼 z ∈ Z, if active z then J z else 0) + epsilon * (𝔼 z ∈ Z, P z) + eta := by
      rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
        Finset.expect_const hZ]
    _ ≤ _ := by gcongr

theorem parent_and_centers_integral_bound {ι : Type*} (Z : Finset ι) (hZ : Z.Nonempty)
    (active : ι → Prop) [DecidablePred active] (I J P : ι → ℝ)
    {parent epsilon eta matchingError Phi : ℝ}
    (hepsilon : 0 ≤ epsilon) (heta : 0 ≤ eta)
    (hP : ∀ z ∈ Z, 0 ≤ P z) (hmean : (𝔼 z ∈ Z, P z) ≤ Phi)
    (hterminal : ∀ z ∈ Z, ¬ active z → I z ≤ epsilon * P z)
    (hsurviving : ∀ z ∈ Z, active z → |J z - I z| ≤ eta)
    (hmatching : |parent - (𝔼 z ∈ Z, I z)| ≤ matchingError) :
    parent ≤ (𝔼 z ∈ Z, if active z then J z else 0) + epsilon * Phi + eta + matchingError := by
  have hcenters := center_refinement_integral_bound Z hZ active I J P hepsilon heta hP hmean
    hterminal hsurviving
  have h := (abs_le.mp hmatching).2
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_center_refinement {ι κ : Type*}
    (Z : Finset ι) (hZ : Z.Nonempty) (small : ι → Prop) [DecidablePred small]
    (Allowed : κ → Prop) (defaultShape : κ) (hdefault : Allowed defaultShape)
    (I P : ι → ℝ) (childIntegral childPotential : ι → κ → ℝ)
    {epsilon eta Phi rho : ℝ} (hepsilon : 0 ≤ epsilon) (heta : 0 ≤ eta)
    (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hP : ∀ z ∈ Z, 0 ≤ P z) (hmean : (𝔼 z ∈ Z, P z) ≤ Phi)
    (hsmallMean : (𝔼 z ∈ Z, if small z then P z else 0) ≤ Phi / 2)
    (hsmall : ∀ z ∈ Z, small z →
      |childIntegral z defaultShape - I z| ≤ eta ∧ childPotential z defaultShape ≤ P z)
    (hlarge : ∀ z ∈ Z, ¬ small z →
      I z ≤ epsilon * P z ∨ ∃ c, Allowed c ∧
        |childIntegral z c - I z| ≤ eta ∧ childPotential z c ≤ rho * P z) :
    ∃ shape : ι → κ, ∃ active : ι → Bool,
      (∀ z ∈ Z, Allowed (shape z)) ∧
      (∀ z ∈ Z, ¬ active z = true → I z ≤ epsilon * P z) ∧
      (∀ z ∈ Z, active z = true → |childIntegral z (shape z) - I z| ≤ eta) ∧
      (𝔼 z ∈ Z, if active z = true then childPotential z (shape z) else 0) ≤
        ((1 + rho) / 2) * Phi ∧
      (𝔼 z ∈ Z, I z) ≤
        (𝔼 z ∈ Z, if active z = true then childIntegral z (shape z) else 0) + epsilon * Phi + eta := by
  classical
  let Good (z : ι) (d : Bool × κ) : Prop :=
    Allowed d.2 ∧
      (d.1 = true → |childIntegral z d.2 - I z| ≤ eta) ∧
      (¬ d.1 = true → I z ≤ epsilon * P z) ∧
      (small z → (if d.1 = true then childPotential z d.2 else 0) ≤ P z) ∧
      (¬ small z → (if d.1 = true then childPotential z d.2 else 0) ≤ rho * P z)
  have hexists : ∀ z ∈ Z, ∃ d : Bool × κ, Good z d := by
    intro z hz
    by_cases hs : small z
    · obtain ⟨herr, hpot⟩ := hsmall z hz hs
      refine ⟨(true, defaultShape), hdefault, ?_, ?_, ?_, ?_⟩
      · intro _; exact herr
      · simp
      · intro _; simpa only [ite_true] using hpot
      · intro hn; exact False.elim (hn hs)
    · rcases hlarge z hz hs with hflat | ⟨c, hc, herr, hpot⟩
      · refine ⟨(false, defaultShape), hdefault, ?_, ?_, ?_, ?_⟩
        · simp
        · intro _; exact hflat
        · intro ht; exact False.elim (hs ht)
        · intro _
          simpa only [Bool.false_eq_true, ite_false] using mul_nonneg hrho (hP z hz)
      · refine ⟨(true, c), hc, ?_, ?_, ?_, ?_⟩
        · intro _; exact herr
        · simp
        · intro ht; exact False.elim (hs ht)
        · intro _; simpa only [ite_true] using hpot
  let selected (z : ι) : Bool × κ :=
    if hz : z ∈ Z then Classical.choose (hexists z hz) else (false, defaultShape)
  have hselected (z : ι) (hz : z ∈ Z) : Good z (selected z) := by
    dsimp only [selected]
    rw [dite_eq_left hz]
    exact Classical.choose_spec (hexists z hz)
  let shape := fun z => (selected z).2
  let active := fun z => (selected z).1
  refine ⟨shape, active, (fun z hz => (hselected z hz).1),
    (fun z hz => (hselected z hz).2.2.1), (fun z hz => (hselected z hz).2.1), ?_, ?_⟩
  · exact mixed_center_contraction Z small P
      (fun z => if active z = true then childPotential z (shape z) else 0)
      hrho hrho1 hsmallMean hmean
      (fun z hz => (hselected z hz).2.2.2.1)
      (fun z hz => (hselected z hz).2.2.2.2)
  · exact center_refinement_integral_bound Z hZ (fun z => active z = true) I
      (fun z => childIntegral z (shape z)) P hepsilon heta hP hmean
      (fun z hz => (hselected z hz).2.2.1)
      (fun z hz => (hselected z hz).2.1)

end Erdos3

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N]

theorem exists_admissible_independent_return_shape
    (B L S : CyclicBohr.Set N) (hL : L.IsRankRegular) (hS : S.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hfreq : S.frequencies = L.frequencies) (hwidth : S.radius ≤ L.radius)
    {scale : ℝ≥0} {extra : ℕ} {minimumWidth c p H W Q E : ℝ}
    (hSB : S.carrier ⊆ (B.ndilate scale).carrier) (hrank : S.rank ≤ B.rank + extra)
    (hminimum : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank c p H Q E))
    (hc : 0 < c) (hc1 : c ≤ 1) (hp : 0 ≤ p) (hH : 0 ≤ H)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E) :
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B scale extra minimumWidth C ∧
      C.frequencies = S.frequencies ∧ 0 < C.radius ∧ C.radius ≤ 1 ∧
      C.carrier ⊆ (S.ndilate (independentReturnScale S.rank W (Real.exp (-E)))).carrier ∧
      ∀ a f g : ZMod N → ℝ, (∀ x, |a x| ≤ W) →
        (∀ x, 0 ≤ f x ∧ f x ≤ 1) → (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
        |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
            bilinearIntegral (C.carrier.image (fun t => z.1 + t))
              (C.carrier.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
          matchedIntegral L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  let zeta := independentReturnScale S.rank W (Real.exp (-E))
  obtain ⟨hzeta, hzeta1, _, _⟩ := independentReturnScale_spec S.rank hW (Real.exp_pos (-E))
  obtain ⟨C, hCfreq, hCreg, hClo, hChi, hCS, _⟩ :=
    S.exists_controlled_regular_subdilate hSpos zeta hzeta hzeta1
  have hzetaR : (0 : ℝ) < zeta := by exact_mod_cast hzeta
  have hzeta1R : (zeta : ℝ) ≤ 1 := by exact_mod_cast hzeta1
  have hCpos : 0 < C.radius := (show 0 < (zeta : ℝ) * S.radius / 2 by positivity).trans_le hClo
  have hCwidth : C.radius ≤ 1 := hChi.trans (by nlinarith [S.radius_nonneg])
  have hCSbase : C.carrier ⊆ S.carrier := by
    have h := hCS.trans (CyclicBohr.Set.carrier_ndilate_mono (B := S) hzeta1)
    simpa only [CyclicBohr.Set.ndilate_one] using h
  have hCrank : C.rank = S.rank := congrArg Finset.card hCfreq
  have hCminimum : minimumWidth ≤ C.radius :=
    hminimum.trans ((unbalanced_return_width_le_regular_return S hc hc1 hp hH hW hWcap hQ hE).trans hClo)
  refine ⟨C, ⟨hCreg, hCSbase.trans hSB, by simpa only [hCrank] using hrank, hCminimum⟩,
    hCfreq, hCpos, hCwidth, hCS, ?_⟩
  intro a f g ha hf hg
  exact bohr_matched_independent_at_return_scale L S hL hS hfreq hwidth C.carrier
    C.carrier_nonempty a f g hW (Real.exp_pos (-E)) hCS ha hf hg

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem exists_refinement_moment_orders {D : ℝ} (hD : 0 ≤ D) :
    ∃ C H : ℝ, 1 ≤ C ∧ 0 ≤ H ∧ ∀ p : ℝ, 1 ≤ p →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ C * p ∧
        (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2 ∧
        ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
          ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
          (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m') := by
  exact exists_joint_moment_orders (by norm_num) (by norm_num) (by linarith)
    (localMomentGain_pos δ) (localMomentExponentFactor δ) (localMomentExponentFactor_pos δ)

theorem matched_refinement_alternatives
    (B₀ L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra γ p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedWidthLoss S.rank γ p H))
    (A B F G f g : ZMod N → ℝ) (x y : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hdomf : ∀ r, f r ≤ F (x + r)) (hdomg : ∀ r, g r ≤ G (y + r))
    (hf : ∀ r, 0 ≤ f r) (hg : ∀ r, 0 ≤ g r)
    (hfsupport : ∀ r, r ∉ L.carrier → f r = 0)
    (hgsupport : ∀ r, r ∉ L.carrier → g r = 0)
    {U V u v M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlowerf : c₀ * U ≤ u) (hlowerg : c₀ * V ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
    (hmeanf : (𝔼 r ∈ L.carrier, f r) = u) (hmeang : (𝔼 r ∈ L.carrier, g r) = v)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hcapf : ∀ r, f r / u ≤ M) (hcapg : ∀ r, g r / v ≤ M)
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M δ)).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ γ / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m')) :
    matchedIntegral L.carrier S.carrier
        (fun r => A (x + y + r) - (1 + epsilon) * B (x + y + r)) f g ≤
      Real.exp (-(D * p)) * (u * v) ^ (1 / 4 : ℝ) ∨
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B₀ scale extra minimumWidth C ∧
      Peeling.admissibleBohrShape S 1 (unbalancedRankExtra γ p H)
        (S.radius * Real.exp (-unbalancedWidthLoss S.rank γ p H)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      let rho := 1 - γ / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ) := by
  have hu : 0 < u := (mul_pos hc₀ hU).trans_le hlowerf
  have hv : 0 < v := (mul_pos hc₀ hV).trans_le hlowerg
  have hdelta := (flatComparisonDelta_spec hepsilon).1
  rcases normalized_local_alternatives_at_scale L hL S.carrier S.carrier_nonempty f g hf hg
      hfsupport hgsupport hu hv hM.le hdelta hmeanf hmeang hcapf hcapg hSLmoment m hm with
    hflat | ⟨h, hchoice, m', hm', hmm', hm'upper, hlarge⟩
  · left
    exact matched_flat_integral_of_niltest_comparison L.carrier S hSreg hSwidth A B f g (x + y)
      hu hv hu1 hv1 hepsilon hp (by norm_num) hD hR hM.le
      (by simpa only [one_mul] using hMcap) hSlog (by omega) horder hA hB hf hg hcapg
      hfsupport hmeanf hflat hcomplexity hprecision hcompare
  · right
    obtain ⟨hqp, hsep⟩ := horders m' hmm' hm'upper
    exact exists_parent_unbalanced_contraction B₀ L S hL hSpos hSwidth hSreg hSrank
      hSL hkappa hSB hrank hwidth F G f g x y hdomf hdomg hf hg hfsupport hgsupport
      hU hV hc₀ hK hlowerf hlowerg hmeanf.le hmeang.le hparentF hparentG hM
      (localMomentGain_pos δ) ((localMomentGain_le_half δ).trans (by norm_num)) hp hH
      hMcap hcapf hcapg herror (2 * m') (by omega) ⟨m', by omega⟩ hqp h hchoice hlarge hsep

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem matched_independent_refinement_alternatives
    (B₀ L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra γ p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank γ p H Q E))
    (A B F G f g : ZMod N → ℝ) (x y : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hdomf : ∀ r, f r ≤ F (x + r)) (hdomg : ∀ r, g r ≤ G (y + r))
    (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1)
    (hfsupport : ∀ r, r ∉ L.carrier → f r = 0)
    (hgsupport : ∀ r, r ∉ L.carrier → g r = 0)
    {U V u v M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlowerf : c₀ * U ≤ u) (hlowerg : c₀ * V ≤ v) (hu1 : u ≤ 1) (hv1 : v ≤ 1)
    (hmeanf : (𝔼 r ∈ L.carrier, f r) = u) (hmeang : (𝔼 r ∈ L.carrier, g r) = v)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hcapf : ∀ r, f r / u ≤ M) (hcapg : ∀ r, g r / v ≤ M)
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M δ)).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ γ / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m')) :
    matchedIntegral L.carrier S.carrier
        (fun r => A (x + y + r) - (1 + epsilon) * B (x + y + r)) f g ≤
      Real.exp (-(D * p)) * (u * v) ^ (1 / 4 : ℝ) ∨
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B₀ scale extra minimumWidth C ∧
      Peeling.admissibleBohrShape S (independentReturnScale S.rank W (Real.exp (-E)))
        (unbalancedRankExtra γ p H)
        (S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank γ p H Q E)) C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      (let rho := 1 - γ / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
      3 / 4 ≤ rho ∧ rho < 1 ∧
        (𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
          (matchedFirstCell C.carrier f z * matchedSecondCell C.carrier g z) ^ (1 / 4 : ℝ)) ≤
          rho * (u * v) ^ (1 / 4 : ℝ)) ∧
      ∀ a : ZMod N → ℝ, (∀ r, |a r| ≤ W) →
        |(𝔼 z ∈ matchedCellSpace L.carrier S.carrier,
            bilinearIntegral (C.carrier.image (fun t => z.1 + t))
              (C.carrier.image (fun t => (-z.1 + z.2.1 + z.2.2) + t)) a f g) -
          matchedIntegral L.carrier S.carrier a f g| ≤ Real.exp (-E) := by
  have hu : 0 < u := (mul_pos hc₀ hU).trans_le hlowerf
  have hv : 0 < v := (mul_pos hc₀ hV).trans_le hlowerg
  have hdelta := (flatComparisonDelta_spec hepsilon).1
  have hf0 : ∀ r, 0 ≤ f r := fun r => (hf r).1
  have hg0 : ∀ r, 0 ≤ g r := fun r => (hg r).1
  rcases normalized_local_alternatives_at_scale L hL S.carrier S.carrier_nonempty f g hf0 hg0
      hfsupport hgsupport hu hv hM.le hdelta hmeanf hmeang hcapf hcapg hSLmoment m hm with
    hflat | ⟨h, hchoice, m', hm', hmm', hm'upper, hlarge⟩
  · left
    exact matched_flat_integral_of_niltest_comparison L.carrier S hSreg hSwidth A B f g (x + y)
      hu hv hu1 hv1 hepsilon hp (by norm_num) hD hR hM.le
      (by simpa only [one_mul] using hMcap) hSlog (by omega) horder hA hB hf0 hg0 hcapg
      hfsupport hmeanf hflat hcomplexity hprecision hcompare
  · right
    obtain ⟨hqp, hsep⟩ := horders m' hmm' hm'upper
    exact exists_parent_unbalanced_independent_refinement B₀ L S hL hSpos hSwidth hSreg hSrank
      hfreq hlocalWidth
      hSL hkappa hSB hrank hwidth F G f g x y hdomf hdomg hf hg hfsupport hgsupport
      hU hV hc₀ hK hlowerf hlowerg hmeanf.le hmeang.le hparentF hparentG hM
      (localMomentGain_pos δ) ((localMomentGain_le_half δ).trans (by norm_num)) hp hH
      hMcap hcapf hcapg herror (2 * m') (by omega) ⟨m', by omega⟩ hqp h hchoice hlarge hsep hW hWcap hQ hE

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

theorem unbalanced_factor_bounds {c M : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    3 / 4 ≤ 1 - c / (128 * (1 + Real.sqrt M) ^ 2) ∧
      1 - c / (128 * (1 + Real.sqrt M) ^ 2) < 1 := by
  have h := quarter_contraction_factor_bounds (M := M)
    (show 0 < c / 32 by positivity) (show c / 32 ≤ 1 by linarith)
  have heq : c / 32 / (4 * (1 + Real.sqrt M) ^ 2) = c / (128 * (1 + Real.sqrt M) ^ 2) := by
    rw [div_div]
    congr 1
    ring
  simpa only [heq] using h

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem capped_center_alternatives
    (B₀ L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra γ p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank γ p H Q E))
    (A B F G : ZMod N → ℝ) (origin x y : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) (hG : ∀ r, 0 ≤ G r ∧ G r ≤ 1)
    {U V M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hlowerF : c₀ * U ≤ cellAverage L.carrier F x)
    (hlowerG : c₀ * V ≤ cellAverage L.carrier G y)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMU : 1 ≤ M * (c₀ * U)) (hMV : 1 ≤ M * (c₀ * V))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M δ)).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ γ / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m')) :
    let a := fun r => A (origin + r) - (1 + epsilon) * B (origin + r)
    centerMatchedIntegral L.carrier S.carrier a F G (x, y) ≤
      Real.exp (-(D * p)) * centerPotential L.carrier F G (x, y) ∨
    ∃ C : CyclicBohr.Set N,
      Peeling.admissibleBohrShape B₀ scale extra minimumWidth C ∧
      0 < C.radius ∧ C.radius ≤ 1 ∧
      |centerChildIntegral L.carrier S.carrier a F G (x, y) C.carrier -
        centerMatchedIntegral L.carrier S.carrier a F G (x, y)| ≤ Real.exp (-E) ∧
      centerChildPotential L.carrier S.carrier F G (x, y) C.carrier ≤
        (1 - γ / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)) * centerPotential L.carrier F G (x, y) := by
  intro a
  have hF0 : ∀ r, 0 ≤ F r := fun r => (hF r).1
  have hG0 : ∀ r, 0 ≤ G r := fun r => (hG r).1
  have hu : 0 < cellAverage L.carrier F x := (mul_pos hc₀ hU).trans_le hlowerF
  have hv : 0 < cellAverage L.carrier G y := (mul_pos hc₀ hV).trans_le hlowerG
  have hf := centerSlice_bounds L.carrier F hF x
  have hg := centerSlice_bounds L.carrier G hG y
  have hfs := centerSlice_supported L.carrier F x
  have hgs := centerSlice_supported L.carrier G y
  have hmf := centerSlice_mean L.carrier F x
  have hmg := centerSlice_mean L.carrier G y
  have hcf := centerSlice_normalized_cap L.carrier F hF x hU hc₀ hM.le hMU hlowerF
  have hcg := centerSlice_normalized_cap L.carrier G hG y hV hc₀ hM.le hMV hlowerG
  rcases normalized_local_alternatives_at_scale L hL S.carrier S.carrier_nonempty
      (centerSlice L.carrier F x) (centerSlice L.carrier G y)
      (fun r => (hf r).1) (fun r => (hg r).1) hfs hgs hu hv hM.le
      (flatComparisonDelta_spec hepsilon).1 hmf hmg hcf hcg hSLmoment m hm with
    hflat | ⟨h, hchoice, m', hm', hmm', hm'upper, hlarge⟩
  · left
    have hflatI := matched_flat_integral_of_niltest_comparison L.carrier S hSreg hSwidth
      A B (centerSlice L.carrier F x) (centerSlice L.carrier G y) (origin + (x + y))
      hu hv (cellAverage_le L.carrier_nonempty F (fun r => (hF r).2) x)
      (cellAverage_le L.carrier_nonempty G (fun r => (hG r).2) y)
      hepsilon hp (by norm_num) hD hR hM.le
      (by simpa only [one_mul] using hMcap) hSlog (by omega) horder hA hB
      (fun r => (hf r).1) (fun r => (hg r).1) hcg hfs hmf hflat hcomplexity hprecision hcompare
    simpa only [centerMatchedIntegral, centerPotential, a, add_assoc] using hflatI
  · right
    obtain ⟨hqp, hsep⟩ := horders m' hmm' hm'upper
    obtain ⟨C, hparent, _, hCpos, hCwidth, hcontract, hintegral⟩ :=
      exists_parent_unbalanced_independent_refinement B₀ L S hL hSpos hSwidth hSreg hSrank
        hfreq hlocalWidth hSL hkappa hSB hrank hwidth
        F G (centerSlice L.carrier F x) (centerSlice L.carrier G y) x y
        (translated_slice_le L.carrier F hF0 x) (translated_slice_le L.carrier G hG0 y)
        hf hg hfs hgs hU hV hc₀ hK hlowerF hlowerG hmf.le hmg.le hparentF hparentG
        hM (localMomentGain_pos δ) ((localMomentGain_le_half δ).trans (by norm_num)) hp hH
        hMcap hcf hcg herror (2 * m') (by omega) ⟨m', by omega⟩ hqp h hchoice hlarge hsep
        hW hWcap hQ hE
    obtain ⟨_, _, hpotential⟩ := hcontract
    exact ⟨C, hparent, hCpos, hCwidth,
      hintegral (fun r => a (x + y + r)) (fun r => ha (origin + (x + y + r))), hpotential⟩

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem exists_capped_parent_refinement
    (B₀ L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra γ p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank γ p H Q E))
    (hLshape : Peeling.admissibleBohrShape B₀ scale extra minimumWidth L)
    (A B F G : ZMod N → ℝ) (origin : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) (hG : ∀ r, 0 ≤ G r ∧ G r ≤ 1)
    (hFsupport : ∀ r, r ∉ B₀.carrier → F r = 0)
    (hGsupport : ∀ r, r ∉ B₀.carrier → G r = 0)
    {U V M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hmeanF : (𝔼 r ∈ B₀.carrier, F r) = U) (hmeanG : (𝔼 r ∈ B₀.carrier, G r) = V)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMU : 1 ≤ M * (c₀ * U)) (hMV : 1 ≤ M * (c₀ * V))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M δ)).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ γ / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    {matchingError : ℝ}
    (hmatching : |bilinearIntegral B₀.carrier B₀.carrier (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G -
      parentTruncatedIntegral B₀.carrier B₀.carrier L.carrier S.carrier
        (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G| ≤ matchingError)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m')) :
    let a := fun r => A (origin + r) - (1 + epsilon) * B (origin + r)
    let rho := 1 - γ / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
    ∃ shape : ZMod N × ZMod N → CyclicBohr.Set N,
      ∃ active : ZMod N × ZMod N → Bool,
      (∀ z ∈ B₀.carrier ×ˢ B₀.carrier,
        Peeling.admissibleBohrShape B₀ scale extra minimumWidth (shape z) ∧
          0 < (shape z).radius ∧ (shape z).radius ≤ 1) ∧
      (∀ z ∈ B₀.carrier ×ˢ B₀.carrier, ¬ active z = true →
        centerMatchedIntegral L.carrier S.carrier a F G z ≤
          Real.exp (-(D * p)) * centerPotential L.carrier F G z) ∧
      (∀ z ∈ B₀.carrier ×ˢ B₀.carrier, active z = true →
        |centerChildIntegral L.carrier S.carrier a F G z (shape z).carrier -
          centerMatchedIntegral L.carrier S.carrier a F G z| ≤ Real.exp (-E)) ∧
      (𝔼 z ∈ B₀.carrier ×ˢ B₀.carrier,
        if active z = true then centerChildPotential L.carrier S.carrier F G z (shape z).carrier else 0) ≤
          ((1 + rho) / 2) * (U * V) ^ (1 / 4 : ℝ) ∧
      bilinearIntegral B₀.carrier B₀.carrier a F G ≤
        (𝔼 z ∈ B₀.carrier ×ˢ B₀.carrier,
          if active z = true then centerChildIntegral L.carrier S.carrier a F G z (shape z).carrier else 0) +
          Real.exp (-(D * p)) * (U * V) ^ (1 / 4 : ℝ) + Real.exp (-E) + matchingError := by
  classical
  intro a rho
  let small := fun z : ZMod N × ZMod N =>
    cellAverage L.carrier F z.1 < c₀ * U ∨ cellAverage L.carrier G z.2 < c₀ * V
  let Allowed := fun C : CyclicBohr.Set N =>
    Peeling.admissibleBohrShape B₀ scale extra minimumWidth C ∧ 0 < C.radius ∧ C.radius ≤ 1
  have hF0 : ∀ r, 0 ≤ F r := fun r => (hF r).1
  have hG0 : ∀ r, 0 ≤ G r := fun r => (hG r).1
  have hgamma : 0 < γ := localMomentGain_pos δ
  have hgamma1 : γ ≤ 1 := (localMomentGain_le_half δ).trans (by norm_num)
  obtain ⟨hrho, hrho1⟩ := unbalanced_factor_bounds (M := K / c₀) hgamma hgamma1
  have hmean : (𝔼 z ∈ B₀.carrier ×ˢ B₀.carrier, centerPotential L.carrier F G z) ≤
      (U * V) ^ (1 / 4 : ℝ) := by
    have h := centerPotential_mean_le B₀.carrier L.carrier B₀.carrier_nonempty L.carrier_nonempty
      F G hF0 hG0 hFsupport hGsupport
    simpa only [hmeanF, hmeanG] using h
  have hsmallMean :
      (𝔼 z ∈ B₀.carrier ×ˢ B₀.carrier, if small z then centerPotential L.carrier F G z else 0) ≤
        (U * V) ^ (1 / 4 : ℝ) / 2 := by
    have h := expect_smallRatioCenterPotential_le B₀.carrier L.carrier B₀.carrier_nonempty
      F G hF0 hG0 hU.le hV.le hc₀.le hK (hparentF L hLshape) (hparentG L hLshape) hfactor
    simpa only [Finset.expect_product, small, centerPotential, smallRatioCenterPotential] using h
  obtain ⟨C₀, hC₀shape, _, hC₀pos, hC₀width, _, hC₀error⟩ :=
    exists_admissible_independent_return_shape (extra := extra) B₀ L S hL hSreg hSpos hSwidth hfreq hlocalWidth
      hSB (by omega) hwidth hgamma hgamma1 (by linarith) hH hW hWcap hQ hE
  have hdefault : Allowed C₀ := ⟨hC₀shape, hC₀pos, hC₀width⟩
  have hsmallCase : ∀ z ∈ B₀.carrier ×ˢ B₀.carrier, small z →
      |centerChildIntegral L.carrier S.carrier a F G z C₀.carrier -
        centerMatchedIntegral L.carrier S.carrier a F G z| ≤ Real.exp (-E) ∧
      centerChildPotential L.carrier S.carrier F G z C₀.carrier ≤ centerPotential L.carrier F G z := by
    intro z _ _
    refine ⟨?_, centerChildPotential_le L.carrier S.carrier C₀.carrier
      L.carrier_nonempty S.carrier_nonempty C₀.carrier_nonempty F G hF hG z⟩
    exact hC₀error (fun r => a (z.1 + z.2 + r))
      (centerSlice L.carrier F z.1) (centerSlice L.carrier G z.2)
      (fun r => ha (origin + (z.1 + z.2 + r))) (centerSlice_bounds L.carrier F hF z.1)
      (centerSlice_bounds L.carrier G hG z.2)
  have hlargeCase : ∀ z ∈ B₀.carrier ×ˢ B₀.carrier, ¬ small z →
      centerMatchedIntegral L.carrier S.carrier a F G z ≤
        Real.exp (-(D * p)) * centerPotential L.carrier F G z ∨
      ∃ C, Allowed C ∧
        |centerChildIntegral L.carrier S.carrier a F G z C.carrier -
          centerMatchedIntegral L.carrier S.carrier a F G z| ≤ Real.exp (-E) ∧
        centerChildPotential L.carrier S.carrier F G z C.carrier ≤ rho * centerPotential L.carrier F G z := by
    intro z _ hz
    have hlowerF : c₀ * U ≤ cellAverage L.carrier F z.1 := le_of_not_gt (not_or.mp hz).1
    have hlowerG : c₀ * V ≤ cellAverage L.carrier G z.2 := le_of_not_gt (not_or.mp hz).2
    have h := capped_center_alternatives B₀ L S hL hSpos hSwidth hSreg hSrank hfreq hlocalWidth
      hepsilon hp hD hR hH hSL hkappa hSB hrank hwidth A B F G origin z.1 z.2 hA hB hF hG
      hU hV hc₀ hK hlowerF hlowerG hparentF hparentG hM hMcap hMU hMV hSLmoment herror
      hSlog hcomplexity hprecision hcompare hW hWcap hQ hE ha m hm horder horders
    rcases h with hflat | ⟨C, hC, hCpos, hCwidth, herr, hpot⟩
    · exact Or.inl hflat
    · exact Or.inr ⟨C, ⟨hC, hCpos, hCwidth⟩, herr, hpot⟩
  obtain ⟨shape, active, hallowed, hterminal, hactive, hpotential, hintegral⟩ :=
    exists_center_refinement (B₀.carrier ×ˢ B₀.carrier) (B₀.carrier_nonempty.product B₀.carrier_nonempty)
      small Allowed C₀ hdefault (centerMatchedIntegral L.carrier S.carrier a F G)
      (centerPotential L.carrier F G)
      (fun z C => centerChildIntegral L.carrier S.carrier a F G z C.carrier)
      (fun z C => centerChildPotential L.carrier S.carrier F G z C.carrier)
      (Real.exp_nonneg _) (Real.exp_nonneg _) (by linarith) hrho1.le
      (fun z _ => centerPotential_nonneg L.carrier F G hF0 hG0 z) hmean hsmallMean hsmallCase hlargeCase
  refine ⟨shape, active, hallowed, hterminal, hactive, hpotential, ?_⟩
  rw [centerMatchedIntegral_mean] at hintegral
  have hmatch := (abs_le.mp hmatching).2
  linarith only [hmatch, hintegral]

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem capped_parent_bound_of_children
    (B₀ L S : CyclicBohr.Set N) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra γ p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank γ p H Q E))
    (hLshape : Peeling.admissibleBohrShape B₀ scale extra minimumWidth L)
    (A B F G : ZMod N → ℝ) (origin : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) (hG : ∀ r, 0 ≤ G r ∧ G r ≤ 1)
    (hFsupport : ∀ r, r ∉ B₀.carrier → F r = 0)
    (hGsupport : ∀ r, r ∉ B₀.carrier → G r = 0)
    {U V M K c₀ : ℝ} (hU : 0 < U) (hV : 0 < V) (hc₀ : 0 < c₀) (hK : 0 ≤ K)
    (hmeanF : (𝔼 r ∈ B₀.carrier, F r) = U) (hmeanG : (𝔼 r ∈ B₀.carrier, G r) = V)
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hparentF : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier F z ≤ K * U)
    (hparentG : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      ∀ z, cellAverage C.carrier G z ≤ K * V)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMU : 1 ≤ M * (c₀ * U)) (hMV : 1 ≤ M * (c₀ * V))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M δ)).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ γ / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    {matchingError : ℝ}
    (hmatching : |bilinearIntegral B₀.carrier B₀.carrier (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G -
      parentTruncatedIntegral B₀.carrier B₀.carrier L.carrier S.carrier
        (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G| ≤ matchingError)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m'))
    {T : ℝ} (hT : 0 ≤ T)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T) :
    let rho := 1 - γ / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
    bilinearIntegral B₀.carrier B₀.carrier
        (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G ≤
      (T * ((1 + rho) / 2) + Real.exp (-(D * p))) * (U * V) ^ (1 / 4 : ℝ) +
        Real.exp (-E) + matchingError := by
  intro rho
  obtain ⟨shape, active, hallowed, _, _, hpotential, hintegral⟩ :=
    exists_capped_parent_refinement B₀ L S hL hSpos hSwidth hSreg hSrank hfreq hlocalWidth
      hepsilon hp hD hR hH hSL hkappa hSB hrank hwidth hLshape A B F G origin hA hB hF hG
      hFsupport hGsupport hU hV hc₀ hK hmeanF hmeanG hfactor hparentF hparentG hM hMcap hMU hMV
      hSLmoment herror hSlog hcomplexity hprecision hcompare hW hWcap hQ hE ha hmatching
      m hm horder horders
  have h := parent_bound_of_selected_children (B₀.carrier ×ˢ B₀.carrier) L.carrier S.carrier
    (fun r => A r - (1 + epsilon) * B r) F G origin (fun z => (shape z).carrier) active hT hF hG
    (fun z hz _ => hchildren (shape z) (hallowed z hz).1) hpotential
    (by simpa only [add_assoc] using hintegral)
  nlinarith only [h]

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem bilinear_refinement_step
    (B₀ L S : CyclicBohr.Set N) (hB₀ : B₀.IsRankRegular) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hscale : scale ≤ 1 / (100 * (2 * max B₀.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra γ p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank γ p H Q E))
    (hLshape : Peeling.admissibleBohrShape B₀ scale extra minimumWidth L)
    (A B F G : ZMod N → ℝ) (origin : ZMod N)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) (hG : ∀ r, 0 ≤ G r ∧ G r ≤ 1)
    (hFsupport : ∀ r, r ∉ B₀.carrier → F r = 0)
    (hGsupport : ∀ r, r ∉ B₀.carrier → G r = 0)
    {M K c₀ cutoff : ℝ} (hc₀ : 0 < c₀) (hK : 0 < K) (hcutoff : 0 < cutoff)
    (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMcutoff : 1 ≤ M * (c₀ * cutoff))
    (htiny : W * cutoff ^ (3 / 4 : ℝ) ≤ Real.exp (-(D * p)))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M δ)).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ γ / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    {matchingError : ℝ}
    (hmatching : ∀ f g : ZMod N → ℝ,
      (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      |bilinearIntegral B₀.carrier B₀.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g -
        parentTruncatedIntegral B₀.carrier B₀.carrier L.carrier S.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g| ≤ matchingError)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m'))
    {T : ℝ} (hT : 0 ≤ T)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T) :
    let rho := 1 - γ / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
    let Phi := ((𝔼 r ∈ B₀.carrier, F r) * (𝔼 r ∈ B₀.carrier, G r)) ^ (1 / 4 : ℝ)
    bilinearIntegral B₀.carrier B₀.carrier
        (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) F G ≤
      (T * ((1 + rho) / 2) + Real.exp (-(D * p))) * Phi + Real.exp (-E) + matchingError +
        (W * (400 * (max B₀.rank 1 : ℕ) * (scale : ℝ))) *
          (((𝔼 r ∈ B₀.carrier, F r) + 𝔼 r ∈ B₀.carrier, G r) / (K * cutoff)) := by
  intro rho Phi
  have hgamma : 0 < γ := localMomentGain_pos δ
  have hgamma1 : γ ≤ 1 := (localMomentGain_le_half δ).trans (by norm_num)
  have hrho := (unbalanced_factor_bounds (M := K / c₀) hgamma hgamma1).1
  have hmatching0 : 0 ≤ matchingError := (abs_nonneg _).trans (hmatching F G hF hG)
  have hcapped : ∀ f g : ZMod N → ℝ,
      (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      (∀ r, r ∉ B₀.carrier → f r = 0) → (∀ r, r ∉ B₀.carrier → g r = 0) →
      cutoff ≤ (𝔼 r ∈ B₀.carrier, f r) → cutoff ≤ (𝔼 r ∈ B₀.carrier, g r) →
      (∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C → ∀ z,
        cellAverage C.carrier f z ≤ K * (𝔼 r ∈ B₀.carrier, f r)) →
      (∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C → ∀ z,
        cellAverage C.carrier g z ≤ K * (𝔼 r ∈ B₀.carrier, g r)) →
      bilinearIntegral B₀.carrier B₀.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g ≤
        (T * ((1 + rho) / 2) + Real.exp (-(D * p))) *
          ((𝔼 r ∈ B₀.carrier, f r) * (𝔼 r ∈ B₀.carrier, g r)) ^ (1 / 4 : ℝ) +
          (Real.exp (-E) + matchingError) := by
    intro f g hf hg hfs hgs hlu hlv hfcap hgcap
    have hMu : 1 ≤ M * (c₀ * (𝔼 r ∈ B₀.carrier, f r)) := hMcutoff.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlu hc₀.le) hM.le)
    have hMv : 1 ≤ M * (c₀ * (𝔼 r ∈ B₀.carrier, g r)) := hMcutoff.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlv hc₀.le) hM.le)
    have h := capped_parent_bound_of_children B₀ L S hL hSpos hSwidth hSreg hSrank
      hfreq hlocalWidth hepsilon hp hD hR hH hSL hkappa hSB hrank hwidth hLshape
      A B f g origin hA hB hf hg hfs hgs (hcutoff.trans_le hlu) (hcutoff.trans_le hlv)
      hc₀ hK.le rfl rfl hfactor hfcap hgcap hM hMcap hMu hMv hSLmoment herror hSlog
      hcomplexity hprecision hcompare hW hWcap hQ hE ha (hmatching f g hf hg)
      m hm horder horders hT hchildren
    simpa only [add_assoc] using h
  have h := bohr_parent_bound_from_capped B₀ hB₀ hscale extra minimumWidth hK hcutoff hKfactor
    hT (by linarith : 1 / 2 ≤ (1 + rho) / 2) (Real.exp_nonneg _) (by positivity) hW htiny
    (fun r => A r - (1 + epsilon) * B r) F G origin ha hF hG hFsupport hGsupport hchildren hcapped
  simpa only [add_assoc] using h

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped BigOperators NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem admissible_child_bound_of_bounded_shapes
    (B₀ : CyclicBohr.Set N) {scale : ℝ≥0} {extra : ℕ} {minimumWidth T : ℝ}
    {a : ZMod N → ℝ} (hminimumWidth : 0 < minimumWidth)
    (hminimumWidth1 : minimumWidth ≤ 1) (hrank : 1 ≤ B₀.rank + extra)
    (hbounded : ∀ C : CyclicBohr.Set N, C.IsRankRegular → 0 < C.radius →
      1 ≤ C.rank → C.rank ≤ B₀.rank + extra → minimumWidth ≤ C.radius → C.radius ≤ 2 →
      CellBilinearBound C.carrier a T) :
    ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      CellBilinearBound C.carrier a T := by
  intro C hC
  obtain ⟨hCreg, _, hCrank, hCwidth⟩ := hC
  obtain ⟨C', hcarrier, hreg, hpos, hrank1, hrankMax, hwidthMin, hwidthMax⟩ :=
    CyclicBohr.Set.exists_bounded_presentation C hCreg (hminimumWidth.trans_le hCwidth)
      hrank hCrank hminimumWidth1 hCwidth
  rw [← hcarrier]
  exact hbounded C' hreg hpos hrank1 hrankMax hwidthMin hwidthMax

theorem normalized_bilinear_refinement_step
    (B₀ L S : CyclicBohr.Set N) (hB₀ : B₀.IsRankRegular) (hL : L.IsRankRegular)
    (hSpos : 0 < S.radius) (hSwidth : S.radius ≤ 1)
    (hSreg : S.IsRankRegular) (hSrank : 1 ≤ S.rank)
    (hfreq : S.frequencies = L.frequencies) (hlocalWidth : S.radius ≤ L.radius)
    {kappa scale : ℝ≥0} {extra : ℕ} {minimumWidth p D R P H W Q E : ℝ}
    (hepsilon : 0 < epsilon) (hp : 1 ≤ p) (hD : 0 ≤ D) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hSL : S.carrier ⊆ (L.ndilate kappa).carrier)
    (hkappa : kappa + kappa ≤ 1 / (100 * (2 * max L.rank 1 : ℕ) : ℝ≥0))
    (hscale : scale ≤ 1 / (100 * (2 * max B₀.rank 1 : ℕ) : ℝ≥0))
    (hSB : S.carrier ⊆ (B₀.ndilate scale).carrier)
    (hrank : S.rank + unbalancedRankExtra γ p H ≤ B₀.rank + extra)
    (hwidth : minimumWidth ≤ S.radius * Real.exp (-unbalancedReturnWidthLoss S.rank γ p H Q E))
    (hLshape : Peeling.admissibleBohrShape B₀ scale extra minimumWidth L)
    (A B : ZMod N → ℝ)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p)
    (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    {M K c₀ cutoff : ℝ} (hc₀ : 0 < c₀) (hK : 0 < K) (hcutoff : 0 < cutoff)
    (hKfactor : 2 ≤ (1 / 4 : ℝ) * K ^ (3 / 4 : ℝ))
    (hfactor : (c₀ * K) ^ (1 / 4 : ℝ) ≤ 1 / 2)
    (hM : 0 < M) (hMcap : M ≤ Real.exp p)
    (hMcutoff : 1 ≤ M * (c₀ * cutoff))
    (htiny : W * cutoff ^ (3 / 4 : ℝ) ≤ Real.exp (-(D * p)))
    (hSLmoment : S.carrier ⊆ (L.ndilate (controlledLocalMomentScale L.rank M δ)).carrier)
    (herror : M ^ 2 * (400 * (max L.rank 1 : ℕ) * ((kappa + kappa : ℝ≥0) : ℝ)) ≤ γ / 32)
    (hSlog : Real.exp (-R) ≤ S.radius)
    (hcomplexity : 2 * (S.rank : ℝ) + p + (D + 2) * p + R + 1612 ≤ P)
    (hprecision : (D + 2) * p + 2 + (S.rank : ℝ) * (R + 10) ≤ P)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp Q) (hQ : 0 ≤ Q) (hE : 0 ≤ E)
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    {matchingError : ℝ}
    (hmatching : ∀ origin : ZMod N, ∀ f g : ZMod N → ℝ,
      (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      |bilinearIntegral B₀.carrier B₀.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g -
        parentTruncatedIntegral B₀.carrier B₀.carrier L.carrier S.carrier
          (fun r => A (origin + r) - (1 + epsilon) * B (origin + r)) f g| ≤ matchingError)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + (D + 1) + Real.log 3) * p ≤ ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m'))
    {T : ℝ} (hT : 0 ≤ T)
    (hchildren : ∀ C, Peeling.admissibleBohrShape B₀ scale extra minimumWidth C →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T) :
    let rho := 1 - γ / (128 * (1 + Real.sqrt (K / c₀)) ^ 2)
    CellBilinearBound B₀.carrier (fun r => A r - (1 + epsilon) * B r)
      (T * ((1 + rho) / 2) + Real.exp (-(D * p)) +
        (Real.exp (-E) + matchingError) / cutoff ^ 2 +
        2 * (W * (400 * (max B₀.rank 1 : ℕ) * (scale : ℝ))) / (K * cutoff ^ 3)) := by
  intro rho
  have hgamma : 0 < γ := localMomentGain_pos δ
  have hgamma1 : γ ≤ 1 := (localMomentGain_le_half δ).trans (by norm_num)
  have hrho := (unbalanced_factor_bounds (M := K / c₀) hgamma hgamma1).1
  have hmatching0 : 0 ≤ matchingError := (abs_nonneg _).trans
    (hmatching 0 (fun _ => 0) (fun _ => 0) (by intro r; norm_num) (by intro r; norm_num))
  apply cellBilinearBound_of_refinement B₀.carrier B₀.carrier_nonempty
    (fun r => A r - (1 + epsilon) * B r) hW
    (fun r => (le_abs_self _).trans (ha r)) hcutoff hK
    (mul_nonneg hT (by linarith : 0 ≤ (1 + rho) / 2))
    (add_nonneg (Real.exp_nonneg _) hmatching0) (by positivity) htiny
  intro origin f g hf hg hfs hgs _ _
  have h := bilinear_refinement_step B₀ L S hB₀ hL hSpos hSwidth hSreg hSrank
    hfreq hlocalWidth hepsilon hp hD hR hH hSL hkappa hscale hSB hrank hwidth hLshape
    A B f g origin hA hB hf hg hfs hgs hc₀ hK hcutoff hKfactor hfactor hM hMcap hMcutoff
    htiny hSLmoment herror hSlog hcomplexity hprecision hcompare hW hWcap hQ hE ha
    (hmatching origin) m hm horder horders hT hchildren
  simpa only [add_assoc] using h

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution

theorem fixed_refinement_thresholds :
    2 ≤ (1 / 4 : ℝ) * (16 : ℝ) ^ (3 / 4 : ℝ) ∧
      ((1 / 256 : ℝ) * 16) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
  have hK := Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 4 (3 / 4 : ℝ)
  have hc := Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) 4 (1 / 4 : ℝ)
  norm_num at hK hc ⊢

noncomputable def refinementContraction (epsilon : ℝ) : ℝ :=
  1 - localMomentGain (flatComparisonDelta epsilon) / 1081600

theorem refinementContraction_eq (epsilon : ℝ) :
    refinementContraction epsilon =
      (1 + (1 - localMomentGain (flatComparisonDelta epsilon) /
        (128 * (1 + Real.sqrt ((16 : ℝ) / (1 / 256))) ^ 2))) / 2 := by
  norm_num [refinementContraction]
  ring

theorem refinementContraction_bounds (epsilon : ℝ) :
    0 ≤ refinementContraction epsilon ∧ refinementContraction epsilon < 1 := by
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hc1 := localMomentGain_le_half (flatComparisonDelta epsilon)
  unfold refinementContraction
  constructor <;> linarith

theorem refinement_cap_cutoff {p : ℝ} (hp : 512 ≤ p) :
    1 ≤ Real.exp p * ((1 / 256 : ℝ) * Real.exp (-p / 2)) := by
  have h : 256 ≤ Real.exp (p / 2) := by
    linarith [Real.add_one_le_exp (p / 2)]
  calc
    1 ≤ Real.exp (p / 2) / 256 := by linarith
    _ = _ := by
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf

theorem refinement_tiny_cutoff {p W : ℝ} (hW : W ≤ Real.exp (p / 8)) :
    W * (Real.exp (-p / 2)) ^ (3 / 4 : ℝ) ≤ Real.exp (-((1 / 4 : ℝ) * p)) := by
  calc
    _ ≤ Real.exp (p / 8) * (Real.exp (-p / 2)) ^ (3 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hW (Real.rpow_nonneg (Real.exp_nonneg _) _)
    _ = _ := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring

theorem refinement_return_error {p : ℝ} (hp : 0 ≤ p) :
    (Real.exp (-(2 * p)) + Real.exp (-(2 * p))) / (Real.exp (-p / 2)) ^ 2 ≤
      2 * Real.exp (-p / 4) := by
  have heq : (Real.exp (-(2 * p)) + Real.exp (-(2 * p))) / (Real.exp (-p / 2)) ^ 2 =
      2 * Real.exp (-p) := by
    rw [← Real.exp_nat_mul]
    rw [show Real.exp (-(2 * p)) + Real.exp (-(2 * p)) = 2 * Real.exp (-(2 * p)) by ring]
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    norm_num
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem refinement_peeling_error {p loss : ℝ} (hp : 0 ≤ p)
    (hloss : loss ≤ Real.exp (-(3 * p))) :
    2 * loss / (16 * (Real.exp (-p / 2)) ^ 3) ≤ Real.exp (-p / 4) := by
  calc
    _ ≤ 2 * Real.exp (-(3 * p)) / (16 * (Real.exp (-p / 2)) ^ 3) := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hloss (by norm_num))
        (by positivity)
    _ = Real.exp (-(3 * p / 2)) / 8 := by
      rw [← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat]
      rw [show 2 * Real.exp (-(3 * p)) / (16 * Real.exp (3 * (-p / 2))) =
        (Real.exp (-(3 * p)) / Real.exp (3 * (-p / 2))) / 8 by ring]
      rw [← Real.exp_sub]
      congr 2
      ring
    _ ≤ Real.exp (-(3 * p / 2)) := by nlinarith [Real.exp_pos (-(3 * p / 2))]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem refinement_total_error {p loss : ℝ} (hp : 0 ≤ p)
    (hloss : loss ≤ Real.exp (-(3 * p))) :
    Real.exp (-((1 / 4 : ℝ) * p)) +
      (Real.exp (-(2 * p)) + Real.exp (-(2 * p))) / (Real.exp (-p / 2)) ^ 2 +
      2 * loss / (16 * (Real.exp (-p / 2)) ^ 3) ≤ 4 * Real.exp (-p / 4) := by
  have hreturn := refinement_return_error hp
  have hpeeling := refinement_peeling_error hp hloss
  rw [show -((1 / 4 : ℝ) * p) = -p / 4 by ring]
  linarith

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

theorem refinement_enlargement_bounds {p : ℝ} (hp : 0 ≤ p) {A : ℕ} (hA : 512 ≤ A) :
    512 ≤ (A : ℝ) * (p + 1) ∧ p ≤ (A : ℝ) * (p + 1) ∧
      (A : ℝ) ≤ (A : ℝ) * (p + 1) := by
  have hAR : (512 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAR (by linarith : 0 ≤ p + 1)
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem refinement_enlargement_amplitude {p : ℝ} (hp : 0 ≤ p) {A : ℕ} (hA : 40 ≤ A) :
    2 * Real.exp p ≤ Real.exp (((A : ℝ) * (p + 1)) / 8) := by
  have hAR : (40 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAR (by linarith : 0 ≤ p + 1)
  calc
    _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (1 + p) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem refinement_enlargement_error {p : ℝ} (hp : 0 ≤ p) {A : ℕ} (hA : 40 ≤ A) :
    2 * Real.exp (-((A : ℝ) * (p + 1)) / 8) ≤ Real.exp (-4 * p) := by
  have hAR : (40 : ℝ) ≤ A := by exact_mod_cast hA
  have hm := mul_le_mul_of_nonneg_right hAR (by linarith : 0 ≤ p + 1)
  calc
    _ ≤ Real.exp 1 * Real.exp (-((A : ℝ) * (p + 1)) / 8) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (1 + -((A : ℝ) * (p + 1)) / 8) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem signed_comparison_amplitude {a b p epsilon : ℝ}
    (ha : 0 ≤ a ∧ a ≤ Real.exp p) (hb : 0 ≤ b ∧ b ≤ Real.exp p)
    (hepsilon : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) :
    |a - (1 + epsilon) * b| ≤ 2 * Real.exp p := by
  have hlo := mul_nonneg (show 0 ≤ 1 + epsilon by linarith) hb.1
  have hhi := mul_le_mul_of_nonneg_right (show 1 + epsilon ≤ 2 by linarith) hb.1
  exact abs_le.mpr ⟨by nlinarith, by nlinarith [Real.exp_pos p]⟩

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FixedRefinementBudget
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped NNReal

noncomputable def refinementScaleLoss (rank : ℕ) (p : ℝ) : ℝ :=
  (rank : ℝ) + p / 8 + 3 * p + 1600

noncomputable def refinementMatchingLoss (rank : ℕ) (p epsilon : ℝ) : ℝ :=
  5 * rank + (25 / 2 : ℝ) * p + localMomentErrorBudget (flatComparisonDelta epsilon) +
    unbalancedErrorBudget (localMomentGain (flatComparisonDelta epsilon)) + 8020

noncomputable def refinementRoundLoss (rank : ℕ) (p H epsilon : ℝ) : ℝ :=
  refinementMatchingLoss rank p epsilon +
    unbalancedReturnWidthLoss rank (localMomentGain (flatComparisonDelta epsilon)) p H (p / 8) (2 * p)

noncomputable def refinementComparisonBudget (rank : ℕ) (p R epsilon : ℝ) : ℝ :=
  max (2 * rank + p + ((1 / 4 : ℝ) + 2) * p +
      (R + refinementMatchingLoss rank p epsilon) + 1612)
    (((1 / 4 : ℝ) + 2) * p + 2 +
      rank * (R + refinementMatchingLoss rank p epsilon + 10))

theorem refinementMatchingLoss_eq (rank : ℕ) (p epsilon : ℝ) :
    matchingWidthLoss rank p (outerMatchingScaleLoss rank (p / 8) (2 * p)
      (refinementScaleLoss rank p)) (flatComparisonDelta epsilon)
        (localMomentGain (flatComparisonDelta epsilon)) = refinementMatchingLoss rank p epsilon := by
  rw [matchingWidthLoss_outer]
  unfold refinementScaleLoss refinementMatchingLoss
  ring

theorem refinementRoundLoss_eq (rank : ℕ) (p H epsilon : ℝ) :
    refinementMatchingWidthLoss rank p H (p / 8) (2 * p) (2 * p)
      (refinementScaleLoss rank p) (flatComparisonDelta epsilon) =
        refinementRoundLoss rank p H epsilon := by
  unfold refinementMatchingWidthLoss refinementRoundLoss
  rw [refinementMatchingLoss_eq]

theorem refinementMatchingLoss_nonneg (rank : ℕ) {p epsilon : ℝ}
    (hp : 0 ≤ p) (hepsilon : 0 < epsilon) : 0 ≤ refinementMatchingLoss rank p epsilon := by
  have hdelta := (flatComparisonDelta_spec hepsilon).1
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hc1 := (localMomentGain_le_half (flatComparisonDelta epsilon)).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hEd := (localMomentErrorBudget_spec hdelta).1
  have hEc := (unbalancedErrorBudget_spec hc hc1).1
  unfold refinementMatchingLoss
  positivity

theorem two_le_refinementRoundLoss (rank : ℕ) {p H epsilon : ℝ}
    (hp : 0 ≤ p) (hH : 0 ≤ H) (hepsilon : 0 < epsilon) :
    2 ≤ refinementRoundLoss rank p H epsilon := by
  have hm := refinementMatchingLoss_nonneg rank hp hepsilon
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hc1 := (localMomentGain_le_half (flatComparisonDelta epsilon)).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hu := unbalancedWidthLoss_nonneg rank hc hc1 hp hH
  have hrank : (0 : ℝ) ≤ rank := Nat.cast_nonneg rank
  unfold refinementRoundLoss unbalancedReturnWidthLoss
  linarith

theorem refinementMatchingLoss_mono_rank {r d : ℕ} (hrd : r ≤ d) (p epsilon : ℝ) :
    refinementMatchingLoss r p epsilon ≤ refinementMatchingLoss d p epsilon := by
  have hrdR : (r : ℝ) ≤ d := by exact_mod_cast hrd
  unfold refinementMatchingLoss
  linarith

theorem refinementRoundLoss_mono_rank {r d : ℕ} (hrd : r ≤ d) (p H epsilon : ℝ) :
    refinementRoundLoss r p H epsilon ≤ refinementRoundLoss d p H epsilon := by
  have hrdR : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hm := refinementMatchingLoss_mono_rank hrd p epsilon
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hK := CyclicCrootSisask.almostPeriodicityWidthConstant_pos (show 0 <
    localMomentGain (flatComparisonDelta epsilon) / 64 by positivity)
  have hlog : Real.log (2 + (r : ℝ)) ≤ Real.log (2 + (d : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog hK.le
  unfold refinementRoundLoss unbalancedReturnWidthLoss unbalancedWidthLoss
  push_cast
  nlinarith

theorem fixed_refinement_scale_spec (rank : ℕ) {p W : ℝ} (hp : 0 ≤ p)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp (p / 8)) :
    let scale := localizedAverageScale rank W (Real.exp (-(3 * p)))
    0 < scale ∧ scale ≤ 1 / (100 * (2 * max rank 1 : ℕ) : ℝ≥0) ∧
      W * (400 * (max rank 1 : ℕ) * (scale : ℝ)) ≤ Real.exp (-(3 * p)) ∧
      Real.exp (-refinementScaleLoss rank p) ≤ (scale : ℝ) := by
  intro scale
  obtain ⟨hs, hlim, herr⟩ := localizedAverageScale_spec rank hW (Real.exp_pos (-(3 * p)))
  refine ⟨hs, hlim, herr, ?_⟩
  exact localizedAverageScale_exp_lower_of_error rank hW hWcap (by positivity) (by positivity)
    (by nlinarith [Real.exp_pos (-(3 * p))])

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FixedBilinearRefinement
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution
open scoped NNReal

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem fixed_bilinear_refinement_step
    (B₀ : CyclicBohr.Set N) (hB₀ : B₀.IsRankRegular)
    (hBpos : 0 < B₀.radius) (hBwidth : B₀.radius ≤ 2) (hBrank : 1 ≤ B₀.rank)
    {p R H P W : ℝ} (hepsilon : 0 < epsilon) (hp : 512 ≤ p) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hBwide : Real.exp (-R) ≤ B₀.radius)
    (A B : ZMod N → ℝ)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp (p / 8))
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (hbudget : refinementComparisonBudget B₀.rank p R epsilon ≤ P)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + ((1 / 4 : ℝ) + 1) + Real.log 3) * p ≤
      ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m'))
    {T : ℝ} (hT : 0 ≤ T)
    (hchildren : ∀ C : CyclicBohr.Set N, C.IsRankRegular → 0 < C.radius →
      1 ≤ C.rank → C.rank ≤ B₀.rank + unbalancedRankExtra γ p H →
      Real.exp (-(R + refinementRoundLoss B₀.rank p H epsilon)) ≤ C.radius → C.radius ≤ 2 →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T) :
    CellBilinearBound B₀.carrier (fun r => A r - (1 + epsilon) * B r)
      (refinementContraction epsilon * T + 4 * Real.exp (-p / 4)) := by
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let scale := localizedAverageScale B₀.rank W (Real.exp (-(3 * p)))
  obtain ⟨_, hscale, hscaleError, hscaleLog⟩ := fixed_refinement_scale_spec B₀.rank hp0 hW hWcap
  have hscaleLoss : 0 ≤ refinementScaleLoss B₀.rank p := by
    unfold refinementScaleLoss
    positivity
  obtain ⟨hRD, L, S, hLfreq, hSfreq, hLreg, hSreg, hLpos, hSpos, hSLwidth, hSwidth,
      hSrank, hLshape, hSB, hrank, hwidth, hSwide, hSL, hmoment, hkappa, herror, hmatching⟩ :=
    exists_refinement_matching_geometry B₀ hBpos hB₀ hBwidth hBrank
      (E := 2 * p) (J := 2 * p) (M := Real.exp p) (p := p) (R := R)
      (T := refinementScaleLoss B₀.rank p) hW hWcap (by positivity) (by positivity)
      (Real.exp_nonneg p) le_rfl hp1 hH (by positivity) hscaleLoss hR
      (flatComparisonDelta_spec hepsilon).1 hBwide hscaleLog
  simp only [refinementMatchingLoss_eq, refinementRoundLoss_eq] at hRD hLshape hwidth hSwide
  have hSrankEq : S.rank = B₀.rank := congrArg Finset.card (hSfreq.trans hLfreq)
  let w := B₀.radius * Real.exp (-refinementRoundLoss B₀.rank p H epsilon)
  have hwpos : 0 < w := mul_pos hBpos (Real.exp_pos _)
  have hround := two_le_refinementRoundLoss B₀.rank hp0 hH hepsilon
  have hexp : Real.exp (-refinementRoundLoss B₀.rank p H epsilon) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        rw [Real.exp_neg]
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num)
          (show (2 : ℝ) ≤ Real.exp 2 by linarith [Real.add_one_le_exp 2])
  have hw1 : w ≤ 1 := by
    have h := mul_le_mul hBwidth hexp (Real.exp_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [w]
    linarith
  have hwlower : Real.exp (-(R + refinementRoundLoss B₀.rank p H epsilon)) ≤ w := by
    rw [neg_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right hBwide (Real.exp_nonneg _)
  have hchild : ∀ C, Peeling.admissibleBohrShape B₀ scale (unbalancedRankExtra γ p H) w C →
      CellBilinearBound C.carrier (fun r => A r - (1 + epsilon) * B r) T := by
    apply admissible_child_bound_of_bounded_shapes B₀ hwpos hw1 (by omega)
    intro C hCreg hCpos hCrank hCsize hCwidth hCwide
    exact hchildren C hCreg hCpos hCrank hCsize (hwlower.trans hCwidth) hCwide
  have hbud := max_le_iff.mp hbudget
  have hcomplexity : 2 * (S.rank : ℝ) + p + ((1 / 4 : ℝ) + 2) * p +
      (R + refinementMatchingLoss B₀.rank p epsilon) + 1612 ≤ P := by
    simpa only [hSrankEq] using hbud.1
  have hprecision : ((1 / 4 : ℝ) + 2) * p + 2 + (S.rank : ℝ) *
      (R + refinementMatchingLoss B₀.rank p epsilon + 10) ≤ P := by
    simpa only [hSrankEq] using hbud.2
  have h := normalized_bilinear_refinement_step B₀ L S hB₀ hLreg hSpos hSwidth hSreg hSrank
    hSfreq hSLwidth hepsilon hp1 (by norm_num : (0 : ℝ) ≤ 1 / 4) hRD hH
    hSL hkappa hscale hSB hrank hwidth hLshape A B hA hB
    (by norm_num : (0 : ℝ) < 1 / 256) (by norm_num : (0 : ℝ) < 16)
    (Real.exp_pos (-p / 2)) fixed_refinement_thresholds.1 fixed_refinement_thresholds.2
    (Real.exp_pos p) le_rfl (refinement_cap_cutoff hp) (refinement_tiny_cutoff hWcap)
    hmoment herror hSwide hcomplexity hprecision hcompare hW hWcap (by positivity) (by positivity) ha
    (fun origin f g hf hg => hmatching (fun r => A (origin + r) - (1 + epsilon) * B (origin + r))
      f g (fun r => ha (origin + r)) hf hg) m hm horder horders hT hchild
  apply h.mono
  have herr := refinement_total_error hp0 hscaleError
  rw [← refinementContraction_eq]
  nlinarith only [herr]

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.QuantitativeBohrBound
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution

theorem refinementComparisonBudget_mono {r d : ℕ} {p R R' epsilon : ℝ}
    (hrd : r ≤ d) (hp : 0 ≤ p) (hR : 0 ≤ R) (hRR' : R ≤ R')
    (hepsilon : 0 < epsilon) :
    refinementComparisonBudget r p R epsilon ≤ refinementComparisonBudget d p R' epsilon := by
  have hr : (r : ℝ) ≤ d := by exact_mod_cast hrd
  have hm := refinementMatchingLoss_mono_rank hrd p epsilon
  have hm0 := refinementMatchingLoss_nonneg r hp hepsilon
  have hi : R + refinementMatchingLoss r p epsilon + 10 ≤
      R' + refinementMatchingLoss d p epsilon + 10 := by linarith
  have hprod := mul_le_mul hr hi (by positivity : 0 ≤ R + refinementMatchingLoss r p epsilon + 10)
    (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  unfold refinementComparisonBudget
  apply max_le_max <;> linarith

variable {N : ℕ} [NeZero N] {epsilon : ℝ}

local notation "δ" => flatComparisonDelta epsilon
local notation "γ" => localMomentGain δ

theorem bohr_refinement_iteration
    (B₀ : CyclicBohr.Set N) (hB₀ : B₀.IsRankRegular)
    (hBpos : 0 < B₀.radius) (hBwidth : B₀.radius ≤ 2) (hBrank : 1 ≤ B₀.rank)
    {p R H P W : ℝ} (hepsilon : 0 < epsilon) (hp : 512 ≤ p) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hBwide : Real.exp (-R) ≤ B₀.radius) (n : ℕ)
    (A B : ZMod N → ℝ)
    (hA : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) (hB : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p)
    (hW : 0 ≤ W) (hWcap : W ≤ Real.exp (p / 8))
    (ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ W)
    (hcompare : CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B)
    (m : ℕ) (hm : 0 < m)
    (horder : (1 + 1 + ((1 / 4 : ℝ) + 1) + Real.log 3) * p ≤
      ((2 * m : ℕ) : ℝ) * Real.log 2)
    (horders : ∀ m' : ℕ, m ≤ m' → m' ≤ localMomentExponentFactor δ * m →
      ((2 * m' : ℕ) : ℝ) ≤ H * p ∧
      (1 + γ / 4) ^ (2 * m') ≤ (γ / 64) / 2 * (1 + γ / 2) ^ (2 * m'))
    (hbudget : let d := B₀.rank + n * unbalancedRankExtra γ p H
      let loss := refinementRoundLoss d p H epsilon
      refinementComparisonBudget d p (R + n * loss) epsilon ≤ P) :
    CellBilinearBound B₀.carrier (fun r => A r - (1 + epsilon) * B r)
      ((refinementContraction epsilon) ^ n * W +
        (4 * Real.exp (-p / 4)) / (1 - refinementContraction epsilon)) := by
  let extra := unbalancedRankExtra γ p H
  let d := B₀.rank + n * extra
  let loss := refinementRoundLoss d p H epsilon
  let family : ℕ → CyclicBohr.Set N → Prop := fun j C =>
    C.IsRankRegular ∧ 0 < C.radius ∧ C.radius ≤ 2 ∧ 1 ≤ C.rank ∧
      C.rank ≤ B₀.rank + j * extra ∧ Real.exp (-(R + (j : ℝ) * loss)) ≤ C.radius
  have hp0 : 0 ≤ p := by linarith
  have hloss : 0 ≤ loss := (by linarith : (0 : ℝ) ≤ 2).trans
    (two_le_refinementRoundLoss d hp0 hH hepsilon)
  have hroot : family 0 B₀ := by
    refine ⟨hB₀, hBpos, hBwidth, hBrank, ?_, ?_⟩
    · simp
    · simpa only [Nat.cast_zero, zero_mul, add_zero] using hBwide
  apply finite_cell_refinement CyclicBohr.Set.carrier family
    (fun r => A r - (1 + epsilon) * B r) n hW
    (refinementContraction_bounds epsilon).1 (refinementContraction_bounds epsilon).2
    (by positivity) (fun r => (le_abs_self _).trans (ha r))
    (fun _ C _ => C.carrier_nonempty) ?_ B₀ hroot
  intro j hj T hT hchildren C hC
  obtain ⟨hCreg, hCpos, hCwidth, hCrank, hCsize, hCwide⟩ := hC
  have hjn : j ≤ n := Nat.le_of_lt hj
  have hjnR : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
  have hCtotal : C.rank ≤ d := hCsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_right extra hjn) _)
  have hCround : refinementRoundLoss C.rank p H epsilon ≤ loss :=
    refinementRoundLoss_mono_rank hCtotal p H epsilon
  have hRj : 0 ≤ R + (j : ℝ) * loss := by positivity
  have hRjn : R + (j : ℝ) * loss ≤ R + (n : ℝ) * loss := by
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hjnR hloss)
  have hCbudget : refinementComparisonBudget C.rank p (R + (j : ℝ) * loss) epsilon ≤ P :=
    (refinementComparisonBudget_mono hCtotal hp0 hRj hRjn hepsilon).trans hbudget
  apply fixed_bilinear_refinement_step C hCreg hCpos hCwidth hCrank hepsilon hp hRj hH hCwide
    A B hA hB hW hWcap ha hcompare hCbudget m hm horder horders hT
  intro D hDreg hDpos hDrank hDsize hDwide hDwidth
  apply hchildren D
  refine ⟨hDreg, hDpos, hDwidth, hDrank, ?_, ?_⟩
  · change D.rank ≤ C.rank + extra at hDsize
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hnext : R + (j : ℝ) * loss + refinementRoundLoss C.rank p H epsilon ≤
        R + ((j + 1 : ℕ) : ℝ) * loss := by
      push_cast
      nlinarith
    exact (Real.exp_le_exp.mpr (neg_le_neg hnext)).trans hDwide

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution

theorem refinement_error_small {p gap : ℝ} (hgap : 0 < gap) (hp : 32 / gap ≤ p) :
    4 * Real.exp (-p / 4) ≤ gap * Real.exp (-p / 8) := by
  have hp' : 32 ≤ p * gap := (div_le_iff₀ hgap).mp hp
  have hscaled := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p / 8)) hgap.le
  have hfour : 4 ≤ gap * Real.exp (p / 8) := by nlinarith
  calc
    _ ≤ (gap * Real.exp (p / 8)) * Real.exp (-p / 4) :=
      mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

theorem exists_quantitative_bohr_bound {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (N : ℕ) [NeZero N] (B₀ : CyclicBohr.Set N) (p R P W : ℝ),
      B₀.IsRankRegular → 0 < B₀.radius → B₀.radius ≤ 2 → 1 ≤ B₀.rank →
      512 ≤ p → 32 / (1 - refinementContraction epsilon) ≤ p → 0 ≤ R →
      Real.exp (-R) ≤ B₀.radius →
      ∀ A B : ZMod N → ℝ,
      (∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) → (∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p) →
      0 ≤ W → W ≤ Real.exp (p / 8) → (∀ r, |A r - (1 + epsilon) * B r| ≤ W) →
      CyclicNiltestUpperComparison.{0} 1 N P (Real.exp (-P)) A B →
      (let n := ⌈(p / 4) / (1 - refinementContraction epsilon)⌉₊
       let d := B₀.rank + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H
       let loss := refinementRoundLoss d p H epsilon
       refinementComparisonBudget d p (R + n * loss) epsilon ≤ P) →
      CellBilinearBound B₀.carrier (fun r => A r - (1 + epsilon) * B r)
        (2 * Real.exp (-p / 8)) := by
  obtain ⟨C, H, _, hH, hmoment⟩ :=
    exists_refinement_moment_orders (epsilon := epsilon) (D := 1 / 4) (by norm_num)
  refine ⟨H, hH, ?_⟩
  intro N hN B₀ p R P W hB₀ hBpos hBwidth hBrank hp hplarge hR hBwide
    A B hA hB hW hWcap ha hcompare hbudget
  obtain ⟨m, hm, _, horder, horders⟩ := hmoment p (by linarith)
  let rho := refinementContraction epsilon
  let n := ⌈(p / 4) / (1 - rho)⌉₊
  have hrho : 0 ≤ rho := (refinementContraction_bounds epsilon).1
  have hrho1 : rho < 1 := (refinementContraction_bounds epsilon).2
  have hgap : 0 < 1 - rho := by linarith
  have hdepth : p / 8 + p / 8 ≤ (1 - rho) * (n : ℝ) := by
    have h := (div_le_iff₀ hgap).mp (Nat.le_ceil ((p / 4) / (1 - rho)))
    dsimp only [n]
    nlinarith
  have hnoise : 4 * Real.exp (-p / 4) ≤ (1 - rho) * Real.exp (-(p / 8)) := by
    simpa only [neg_div] using refinement_error_small hgap hplarge
  have h := bohr_refinement_iteration B₀ hB₀ hBpos hBwidth hBrank
    hepsilon hp hR hH hBwide n A B hA hB hW hWcap ha hcompare m hm horder horders hbudget
  apply h.mono
  simpa only [neg_div] using refinement_coefficient_le hrho hrho1 hW hWcap hdepth hnoise

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RefinementPolynomialBound
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open LocalConvolution Polynomial

noncomputable def refinementRankPolynomial (C : ℕ) : Polynomial ℕ :=
  Polynomial.C C * (1 + (3 * Polynomial.C C + 1) * X ^ 2) ^ 4 + 1

noncomputable def refinementDepthPolynomial (C : ℕ) : Polynomial ℕ := Polynomial.C C * X + 1

noncomputable def refinementFinalRankPolynomial (C : ℕ) : Polynomial ℕ :=
  1 + refinementDepthPolynomial C * refinementRankPolynomial C

noncomputable def refinementMatchPolynomial (C : ℕ) : Polynomial ℕ :=
  5 * refinementFinalRankPolynomial C + 13 * X + 2 * Polynomial.C C + 8020

noncomputable def refinementUnbalancedPolynomial (C : ℕ) : Polynomial ℕ :=
  2 * refinementFinalRankPolynomial C +
    Polynomial.C C * (1 + (3 * Polynomial.C C + 1) * X ^ 2) ^ 4 +
    2 * Polynomial.C C * X ^ 2 + 2 * X + 2 * Polynomial.C C + 3209 +
    Polynomial.C C * (3 + (3 * Polynomial.C C + 1) * X ^ 2 + refinementFinalRankPolynomial C)

noncomputable def refinementRoundPolynomial (C : ℕ) : Polynomial ℕ :=
  refinementMatchPolynomial C + refinementFinalRankPolynomial C + 3 * X + 1602 +
    refinementUnbalancedPolynomial C

noncomputable def refinementWidthPolynomial (C : ℕ) : Polynomial ℕ :=
  refinementDepthPolynomial C * refinementRoundPolynomial C

noncomputable def refinementCostPolynomial (C : ℕ) : Polynomial ℕ :=
  (2 * refinementFinalRankPolynomial C + 4 * X + refinementWidthPolynomial C +
    refinementMatchPolynomial C + 1612) +
  (3 * X + 2 + refinementFinalRankPolynomial C *
    (refinementWidthPolynomial C + refinementMatchPolynomial C + 10))

theorem refinementRankPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      (C : ℝ) * (1 + (3 * (C : ℝ) + 1) * p ^ 2) ^ 4 + 1 := by
  simp [refinementRankPolynomial, Polynomial.eval₂_pow]

theorem refinementDepthPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementDepthPolynomial C).eval₂ (Nat.castRingHom ℝ) p = (C : ℝ) * p + 1 := by
  simp [refinementDepthPolynomial]

theorem refinementFinalRankPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      1 + (refinementDepthPolynomial C).eval₂ (Nat.castRingHom ℝ) p *
        (refinementRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p := by
  simp [refinementFinalRankPolynomial]

theorem refinementMatchPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementMatchPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      5 * (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
        13 * p + 2 * (C : ℝ) + 8020 := by
  simp [refinementMatchPolynomial]

theorem refinementUnbalancedPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementUnbalancedPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      2 * (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
        (C : ℝ) * (1 + (3 * (C : ℝ) + 1) * p ^ 2) ^ 4 +
        2 * (C : ℝ) * p ^ 2 + 2 * p + 2 * (C : ℝ) + 3209 +
        (C : ℝ) * (3 + (3 * (C : ℝ) + 1) * p ^ 2 +
          (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p) := by
  simp [refinementUnbalancedPolynomial, Polynomial.eval₂_pow]

theorem refinementRoundPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementRoundPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      (refinementMatchPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
        (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p + 3 * p + 1602 +
          (refinementUnbalancedPolynomial C).eval₂ (Nat.castRingHom ℝ) p := by
  simp [refinementRoundPolynomial]

theorem refinementWidthPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementWidthPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      (refinementDepthPolynomial C).eval₂ (Nat.castRingHom ℝ) p *
        (refinementRoundPolynomial C).eval₂ (Nat.castRingHom ℝ) p := by
  simp [refinementWidthPolynomial]

theorem refinementCostPolynomial_eval (C : ℕ) (p : ℝ) :
    (refinementCostPolynomial C).eval₂ (Nat.castRingHom ℝ) p =
      (2 * (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p + 4 * p +
        (refinementWidthPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
          (refinementMatchPolynomial C).eval₂ (Nat.castRingHom ℝ) p + 1612) +
      (3 * p + 2 + (refinementFinalRankPolynomial C).eval₂ (Nat.castRingHom ℝ) p *
        ((refinementWidthPolynomial C).eval₂ (Nat.castRingHom ℝ) p +
          (refinementMatchPolynomial C).eval₂ (Nat.castRingHom ℝ) p + 10)) := by
  simp [refinementCostPolynomial]

theorem refinement_cost_le_polynomial {epsilon H p : ℝ} (hepsilon : 0 < epsilon)
    (hH : 0 ≤ H) (hp : 0 ≤ p) (C : ℕ)
    (hHC : H ≤ C)
    (hKC : CyclicCrootSisask.almostPeriodicityWidthConstant
      (localMomentGain (flatComparisonDelta epsilon) / 64) ≤ C)
    (hDC : localMomentErrorBudget (flatComparisonDelta epsilon) ≤ C)
    (hEC : unbalancedErrorBudget (localMomentGain (flatComparisonDelta epsilon)) ≤ C)
    (hgapC : 1 / (1 - refinementContraction epsilon) ≤ C) :
    let n := ⌈(p / 4) / (1 - refinementContraction epsilon)⌉₊
    let d := 1 + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H
    refinementComparisonBudget d p (n * refinementRoundLoss d p H epsilon) epsilon ≤
      (refinementCostPolynomial C).eval₂ (Nat.castRingHom ℝ) p := by
  intro n d
  let ev := fun Q : Polynomial ℕ => Q.eval₂ (Nat.castRingHom ℝ) p
  have hev (Q : Polynomial ℕ) : 0 ≤ ev Q := natPolynomial_eval_nonneg Q hp
  have hc := localMomentGain_pos (flatComparisonDelta epsilon)
  have hgap : 0 < 1 - refinementContraction epsilon := by
    linarith [(refinementContraction_bounds epsilon).2]
  have hK : 0 ≤ CyclicCrootSisask.almostPeriodicityWidthConstant
      (localMomentGain (flatComparisonDelta epsilon) / 64) :=
    (CyclicCrootSisask.almostPeriodicityWidthConstant_pos (by positivity)).le
  have haeq : ev (refinementRankPolynomial C) =
      (C : ℝ) * (1 + (3 * (C : ℝ) + 1) * p ^ 2) ^ 4 + 1 := by
    exact refinementRankPolynomial_eval C p
  have hneq : ev (refinementDepthPolynomial C) = (C : ℝ) * p + 1 := by
    exact refinementDepthPolynomial_eval C p
  have hdeq : ev (refinementFinalRankPolynomial C) =
      1 + ev (refinementDepthPolynomial C) * ev (refinementRankPolynomial C) := by
    exact refinementFinalRankPolynomial_eval C p
  have hmeq : ev (refinementMatchPolynomial C) =
      5 * ev (refinementFinalRankPolynomial C) + 13 * p + 2 * (C : ℝ) + 8020 := by
    exact refinementMatchPolynomial_eval C p
  have hueq : ev (refinementUnbalancedPolynomial C) =
      2 * ev (refinementFinalRankPolynomial C) +
        (C : ℝ) * (1 + (3 * (C : ℝ) + 1) * p ^ 2) ^ 4 +
        2 * (C : ℝ) * p ^ 2 + 2 * p + 2 * (C : ℝ) + 3209 +
        (C : ℝ) * (3 + (3 * (C : ℝ) + 1) * p ^ 2 + ev (refinementFinalRankPolynomial C)) := by
    exact refinementUnbalancedPolynomial_eval C p
  have hleq : ev (refinementRoundPolynomial C) =
      ev (refinementMatchPolynomial C) + ev (refinementFinalRankPolynomial C) +
        3 * p + 1602 + ev (refinementUnbalancedPolynomial C) := by
    exact refinementRoundPolynomial_eval C p
  have hreq : ev (refinementWidthPolynomial C) =
      ev (refinementDepthPolynomial C) * ev (refinementRoundPolynomial C) := by
    exact refinementWidthPolynomial_eval C p
  have hqeq : ev (refinementCostPolynomial C) =
      (2 * ev (refinementFinalRankPolynomial C) + 4 * p + ev (refinementWidthPolynomial C) +
        ev (refinementMatchPolynomial C) + 1612) +
      (3 * p + 2 + ev (refinementFinalRankPolynomial C) *
        (ev (refinementWidthPolynomial C) + ev (refinementMatchPolynomial C) + 10)) := by
    exact refinementCostPolynomial_eval C p
  have ha : (unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H : ℝ) ≤
      ev (refinementRankPolynomial C) := by
    apply (unbalancedRankExtra_le (p := p) (H := H) hc).trans
    rw [haeq]
    gcongr
  have hn : (n : ℝ) ≤ ev (refinementDepthPolynomial C) := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ (p / 4) / (1 - refinementContraction epsilon)
      by positivity)).le
    have hmul := mul_le_mul_of_nonneg_right hgapC hp
    have hscale : (p / 4) / (1 - refinementContraction epsilon) ≤ (C : ℝ) * p := by
      rw [show (p / 4) / (1 - refinementContraction epsilon) =
        (1 / (1 - refinementContraction epsilon) * p) / 4 by ring]
      have hprod : 0 ≤ 1 / (1 - refinementContraction epsilon) * p := by positivity
      linarith
    rw [hneq]
    exact hceil.trans (add_le_add hscale le_rfl)
  have hd : (d : ℝ) ≤ ev (refinementFinalRankPolynomial C) := by
    rw [hdeq]
    change ((1 + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H : ℕ) : ℝ) ≤ _
    push_cast
    exact add_le_add le_rfl (mul_le_mul hn ha (Nat.cast_nonneg _) (hev _))
  have hm : refinementMatchingLoss d p epsilon ≤ ev (refinementMatchPolynomial C) := by
    rw [hmeq]
    unfold refinementMatchingLoss
    linarith only [hd, hDC, hEC, hp]
  have hu : unbalancedWidthLoss d (localMomentGain (flatComparisonDelta epsilon)) p H ≤
      ev (refinementUnbalancedPolynomial C) := by
    apply (unbalancedWidthLoss_le_polynomial d (p := p) (H := H) hc).trans
    rw [hueq]
    gcongr
  have hl : refinementRoundLoss d p H epsilon ≤ ev (refinementRoundPolynomial C) := by
    rw [hleq]
    unfold refinementRoundLoss unbalancedReturnWidthLoss
    linarith only [hm, hd, hu, hp]
  have hl0 : 0 ≤ refinementRoundLoss d p H epsilon :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_refinementRoundLoss d hp hH hepsilon)
  have hr : (n : ℝ) * refinementRoundLoss d p H epsilon ≤ ev (refinementWidthPolynomial C) := by
    rw [hreq]
    exact mul_le_mul hn hl hl0 (hev _)
  have hm0 := refinementMatchingLoss_nonneg d hp hepsilon
  have hD0 := hev (refinementFinalRankPolynomial C)
  have hR0 := hev (refinementWidthPolynomial C)
  have hM0 := hev (refinementMatchPolynomial C)
  have hprod : (d : ℝ) * ((n : ℝ) * refinementRoundLoss d p H epsilon +
      refinementMatchingLoss d p epsilon + 10) ≤ ev (refinementFinalRankPolynomial C) *
        (ev (refinementWidthPolynomial C) + ev (refinementMatchPolynomial C) + 10) := by
    gcongr
  change refinementComparisonBudget d p (n * refinementRoundLoss d p H epsilon) epsilon ≤
    ev (refinementCostPolynomial C)
  rw [hqeq]
  unfold refinementComparisonBudget
  have hprod0 : 0 ≤ ev (refinementFinalRankPolynomial C) *
      (ev (refinementWidthPolynomial C) + ev (refinementMatchPolynomial C) + 10) := by positivity
  apply max_le <;> nlinarith only [hd, hm, hr, hprod, hp, hD0, hR0, hM0, hprod0]

end Erdos3.CellRefinement

end

section

namespace Erdos3.CellRefinement

open LocalConvolution

theorem exists_refinement_cost_polynomial {epsilon H : ℝ}
    (hepsilon : 0 < epsilon) (hH : 0 ≤ H) :
    ∃ Q : Polynomial ℕ, ∀ p : ℝ, 0 ≤ p →
      let n := ⌈(p / 4) / (1 - refinementContraction epsilon)⌉₊
      let d := 1 + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) p H
      refinementComparisonBudget d p (n * refinementRoundLoss d p H epsilon) epsilon ≤
        Q.eval₂ (Nat.castRingHom ℝ) p := by
  let c := localMomentGain (flatComparisonDelta epsilon)
  let K := CyclicCrootSisask.almostPeriodicityWidthConstant (c / 64)
  let D := localMomentErrorBudget (flatComparisonDelta epsilon)
  let E := unbalancedErrorBudget c
  let r := 1 / (1 - refinementContraction epsilon)
  have hc : 0 < c := localMomentGain_pos _
  have hc1 : c ≤ 1 := (localMomentGain_le_half _).trans (by norm_num)
  have hK : 0 ≤ K := (CyclicCrootSisask.almostPeriodicityWidthConstant_pos (by positivity)).le
  have hD : 0 ≤ D := (localMomentErrorBudget_spec (flatComparisonDelta_spec hepsilon).1).1
  have hE : 0 ≤ E := (unbalancedErrorBudget_spec hc hc1).1
  have hr : 0 ≤ r := by
    have hgap : 0 < 1 - refinementContraction epsilon := by
      linarith [(refinementContraction_bounds epsilon).2]
    exact (one_div_pos.mpr hgap).le
  obtain ⟨C, hC⟩ := exists_nat_ge (H + K + D + E + r)
  refine ⟨refinementCostPolynomial C, ?_⟩
  intro p hp
  exact refinement_cost_le_polynomial hepsilon hH hp C
    (by linarith) (by change K ≤ C; linarith) (by change D ≤ C; linarith)
    (by change E ≤ C; linarith) (by change r ≤ C; linarith)

theorem exists_rescaled_refinement_budget {epsilon H : ℝ}
    (hepsilon : 0 < epsilon) (hH : 0 ≤ H) (A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q := (A : ℝ) * (p + 1)
      let n := ⌈(q / 4) / (1 - refinementContraction epsilon)⌉₊
      let d := 1 + n * unbalancedRankExtra (localMomentGain (flatComparisonDelta epsilon)) q H
      refinementComparisonBudget d q (n * refinementRoundLoss d q H epsilon) epsilon ≤
        (p + 2) ^ C := by
  obtain ⟨Q, hQ⟩ := exists_refinement_cost_polynomial hepsilon hH
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_affine_budget Q A
  refine ⟨C, hC, ?_⟩
  intro p hp
  exact (hQ ((A : ℝ) * (p + 1)) (by positivity)).trans (hbound p hp)

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicBilinearBound
noncomputable section
namespace OAI

section

namespace Erdos3.CellRefinement

open scoped BigOperators

theorem realBilinearAverage_le_of_cellBilinearBound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {a : G → ℝ} {T : ℝ} (hT : 0 ≤ T) (hbound : CellBilinearBound Finset.univ a T)
    (f g : G → ℝ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) (hg : ∀ r, 0 ≤ g r ∧ g r ≤ 1) :
    realBilinearAverage a f g ≤ T := by
  have h := hbound 0 f g hf hg (by simp) (by simp)
  have hu : 0 ≤ 𝔼 r, f r := Finset.expect_nonneg (fun r _ => (hf r).1)
  have hv : 0 ≤ 𝔼 r, g r := Finset.expect_nonneg (fun r _ => (hg r).1)
  have hu1 : (𝔼 r, f r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ Finset.univ) => (hf r).2)).trans_eq
      (Finset.expect_const Finset.univ_nonempty 1)
  have hv1 : (𝔼 r, g r) ≤ 1 :=
    (Finset.expect_le_expect (fun r (_ : r ∈ Finset.univ) => (hg r).2)).trans_eq
      (Finset.expect_const Finset.univ_nonempty 1)
  have hPhi : ((𝔼 r, f r) * (𝔼 r, g r)) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (mul_nonneg hu hv) (by nlinarith) (by norm_num)
  have h' := h.trans (mul_le_mul_of_nonneg_left hPhi hT)
  simpa only [zero_add, mul_one, realBilinearAverage, bilinearIntegral] using h'

theorem exists_degree_one_bilinear_bound {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
      ∀ A B : ZMod N → ℝ,
      (∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) → (∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} 1 N ((p + 2) ^ C) (Real.exp (-((p + 2) ^ C))) A B →
      ∀ f g : ZMod N → ℝ, (∀ r, 0 ≤ f r ∧ f r ≤ 1) → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      realBilinearAverage (fun r => A r - (1 + epsilon) * B r) f g ≤ Real.exp (-4 * p) := by
  obtain ⟨H, hH, hquant⟩ := exists_quantitative_bohr_bound hepsilon
  have hgap : 0 < 1 - refinementContraction epsilon := by
    linarith [(refinementContraction_bounds epsilon).2]
  have hinv : 0 ≤ 32 / (1 - refinementContraction epsilon) := by positivity
  obtain ⟨K, hK⟩ := exists_nat_ge (512 + 32 / (1 - refinementContraction epsilon))
  have hK512 : 512 ≤ K := by
    have h : (512 : ℝ) ≤ K := by linarith
    exact_mod_cast h
  have hKgap : 32 / (1 - refinementContraction epsilon) ≤ (K : ℝ) := by linarith
  obtain ⟨C, hC, hcost⟩ := exists_rescaled_refinement_budget hepsilon hH K
  refine ⟨C, hC, ?_⟩
  intro N hN p hp A B hA hB hcompare f g hf hg
  have hp0 : 0 ≤ p := by linarith
  let q := (K : ℝ) * (p + 1)
  obtain ⟨hq512, hpq, hKq⟩ := refinement_enlargement_bounds hp0 hK512
  have hqgap : 32 / (1 - refinementContraction epsilon) ≤ q := hKgap.trans hKq
  have hAq : ∀ r, 0 ≤ A r ∧ A r ≤ Real.exp q := fun r =>
    ⟨(hA r).1, (hA r).2.trans (Real.exp_le_exp.mpr hpq)⟩
  have hBq : ∀ r, 0 ≤ B r ∧ B r ≤ Real.exp q := fun r =>
    ⟨(hB r).1, (hB r).2.trans (Real.exp_le_exp.mpr hpq)⟩
  have hWcap : 2 * Real.exp p ≤ Real.exp (q / 8) :=
    refinement_enlargement_amplitude hp0 (by omega)
  have ha : ∀ r, |A r - (1 + epsilon) * B r| ≤ 2 * Real.exp p := fun r =>
    signed_comparison_amplitude (hA r) (hB r) hepsilon.le hepsilon1.le
  have hcell := hquant N CyclicBohr.Set.whole q 0 ((p + 2) ^ C) (2 * Real.exp p)
    CyclicBohr.Set.isRankRegular_whole (by norm_num) (by norm_num) (by norm_num)
    hq512 hqgap (by norm_num) (by norm_num) A B hAq hBq (by positivity) hWcap ha hcompare
    (by simpa only [CyclicBohr.Set.rank_whole, zero_add] using hcost p hp0)
  have hwhole : CellBilinearBound Finset.univ (fun r => A r - (1 + epsilon) * B r)
      (2 * Real.exp (-q / 8)) := by
    simpa only [CyclicBohr.Set.carrier_whole] using hcell
  exact (realBilinearAverage_le_of_cellBilinearBound (by positivity) hwhole f g hf hg).trans
    (refinement_enlargement_error hp0 (by omega))

end Erdos3.CellRefinement

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.DegreeOneShiftComparison
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_degree_one_shift_comparison {epsilon : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon < 1) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (p : ℝ), 2 ≤ p →
      ∀ A B J : ZMod N → ℝ,
      (∀ r, 0 ≤ A r ∧ A r ≤ Real.exp p) → (∀ r, 0 ≤ B r ∧ B r ≤ Real.exp p) →
      (∀ r, 0 ≤ J r ∧ J r ≤ Real.exp p) →
      CyclicNiltestUpperComparison.{0} 1 N ((p + 2) ^ C) (Real.exp (-((p + 2) ^ C))) A B →
      ∃ E : Finset (ZMod N), (E.card : ℝ) ≤ Real.exp (-p) * N ∧
        CyclicNiltestShiftBound.{0} 0 N p (Real.exp (-p))
          (fun r => A r - (1 + epsilon) * B r) J E := by
  obtain ⟨C, hC, hbilinear⟩ := CellRefinement.exists_degree_one_bilinear_bound hepsilon hepsilon1
  refine ⟨C, hC, ?_⟩
  intro N hN p hp A B J hA hB hJ hcompare
  obtain ⟨E, hE, hshifts⟩ := exists_small_bad_shift_set
    (fun r => A r - (1 + epsilon) * B r) J (by linarith) hJ
    (hbilinear N p hp A B hA hB hcompare)
  refine ⟨E, ?_, cyclicNiltestShiftBound_zero_of_constants _ _ E hshifts⟩
  simpa using hE

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveRetainedDenominatorLog
noncomputable section
namespace OAI

section

namespace Erdos3

def positiveModerateLengthLog {A : Type*} [Semiring A] (n : ℕ) (p : A) : A :=
  majorArcLengthLog n p + majorArcLengthLog (n + 1) p + 2

def positiveModerateCoverLog {A : Type*} [Semiring A] (n j : ℕ) (p v : A) : A :=
  majorArcLengthLog (n + 1) p + 1 + majorArcCoverLog n j p (v + 4) +
    majorArcCoverLog (n + 1) j p v + 1

def positiveModerateSpectrumLog {A : Type*} [Semiring A] (n j : ℕ) (p v : A) : A :=
  j * (195 + 4 * positiveModerateCoverLog n j p v)

def positiveModerateAccuracyLog {A : Type*} [Semiring A] (n j t : ℕ) (p v w : A) : A :=
  1 + positiveModerateSpectrumLog n j p v + (positiveModerateSpectrumExponent n j : ℕ) +
    (w + t * ((positiveModerateLengthExponent n : ℕ) + positiveModerateLengthLog n p)) + 2

theorem positiveModerateLogs_nonneg (n j t : ℕ) {p v w : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ positiveModerateLengthLog n p ∧ 0 ≤ positiveModerateCoverLog n j p v ∧
      0 ≤ positiveModerateSpectrumLog n j p v ∧ 0 ≤ positiveModerateAccuracyLog n j t p v w := by
  have hn := (majorArcBaseLogs_nonneg n hp).2.2.1
  have hn1 := (majorArcBaseLogs_nonneg (n + 1) hp).2.2.1
  have hc := majorArcCoverLog_nonneg n j hp (by positivity : 0 ≤ v + 4)
  have hc1 := majorArcCoverLog_nonneg (n + 1) j hp hv
  have hL : 0 ≤ positiveModerateLengthLog n p := by unfold positiveModerateLengthLog; positivity
  have hC : 0 ≤ positiveModerateCoverLog n j p v := by unfold positiveModerateCoverLog; positivity
  have hS : 0 ≤ positiveModerateSpectrumLog n j p v := by unfold positiveModerateSpectrumLog; positivity
  refine ⟨hL, hC, hS, ?_⟩
  unfold positiveModerateAccuracyLog
  positivity

theorem positiveModerateLengthConstant_exp_bound (n : ℕ) {U p : ℝ}
    (hU : 0 ≤ U) (hp : 0 ≤ p) (hUp : U ≤ Real.exp p) :
    positiveModerateLengthConstant n U ≤ Real.exp (positiveModerateLengthLog n p) := by
  have hn := (majorArcConstants_exp_bounds n hU hp hUp).2.2.1
  have hn1 := (majorArcConstants_exp_bounds (n + 1) hU hp hUp).2.2.1
  have hn0 := (majorArcBaseLogs_nonneg n hp).2.2.1
  have hn10 := (majorArcBaseLogs_nonneg (n + 1) hp).2.2.1
  have hfirst := one_add_le_exp_succ hn0 hn
  have hsum := add_le_exp_add_one (by positivity : 0 ≤ majorArcLengthLog n p + 1) hn10 hfirst hn1
  exact hsum.trans_eq (by unfold positiveModerateLengthLog; congr 1; ring)

theorem positiveModerateCoverConstant_exp_bound (n j : ℕ) {U V p v : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) :
    positiveModerateCoverConstant n j U V ≤ Real.exp (positiveModerateCoverLog n j p v) := by
  have hl := (majorArcConstants_exp_bounds (n + 1) hU hp hUp).2.2.1
  have hl0 := (majorArcBaseLogs_nonneg (n + 1) hp).2.2.1
  have hplus := one_add_le_exp_succ hl0 hl
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h4V : 4 * V ≤ Real.exp (v + 4) :=
    (mul_le_mul hfour hVv hV (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, add_comm])
  have hc := majorArcCoverConstant_exp_bound n j hU hp (by positivity : 0 ≤ v + 4) hUp h4V
  have hc1 := majorArcCoverConstant_exp_bound (n + 1) j hU hp hv hUp hVv
  have hcc : 0 ≤ majorArcCoverConstant n j U (4 * V) := by
    simp only [majorArcCoverConstant, majorArcBiasConstant, majorArcErrorConstant, majorArcLocalizationConstant]
    positivity
  have hprod := (mul_le_mul hplus hc hcc (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have hc0 := majorArcCoverLog_nonneg n j hp (by positivity : 0 ≤ v + 4)
  have hc10 := majorArcCoverLog_nonneg (n + 1) j hp hv
  have hsum := add_le_exp_add_one
    (by positivity : 0 ≤ majorArcLengthLog (n + 1) p + 1 + majorArcCoverLog n j p (v + 4))
    hc10 hprod hc1
  exact hsum

theorem positiveModerateSpectrumConstant_exp_bound (n j : ℕ) {U V p v : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) :
    positiveModerateSpectrumConstant n j U V ≤ Real.exp (positiveModerateSpectrumLog n j p v) := by
  have hc := positiveModerateCoverConstant_exp_bound n j (zero_le_one.trans hU) hV hp hv hUp hVv
  have hc0 := (positiveModerateCoverConstant_one_le n j hU hV).trans' zero_le_one
  have hlog := (positiveModerateLogs_nonneg n j 0 hp hv (le_refl (0 : ℝ))).2.1
  have hp4 := pow_le_exp_mul_of_le_exp hc0 hc hlog 4 le_rfl
  have h195 : (195 : ℝ) ≤ Real.exp 195 := by linarith [Real.add_one_le_exp (195 : ℝ)]
  have hbase := (mul_le_mul h195 hp4 (pow_nonneg hc0 _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  exact pow_le_exp_mul_of_le_exp (by positivity) hbase (by positivity) j le_rfl

theorem positiveModerateAccuracyScale_exp_bound (n j t : ℕ) {U V W p v w : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w) :
    positiveModerateAccuracyScale n j t U V W ≤ Real.exp (positiveModerateAccuracyLog n j t p v w) := by
  have hlen := positiveModerateLengthConstant_exp_bound n (zero_le_one.trans hU) hp hUp
  have hspec := positiveModerateSpectrumConstant_exp_bound n j hU hV hp hv hUp hVv
  obtain ⟨hL, _, hS, _⟩ := positiveModerateLogs_nonneg n j t hp hv hw
  have hlen0 := (positiveModerateLengthConstant_pos n hU).le
  have hspec0 : 0 ≤ positiveModerateSpectrumConstant n j U V := by
    unfold positiveModerateSpectrumConstant
    positivity
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpowS : (2 : ℝ) ^ positiveModerateSpectrumExponent n j ≤
      Real.exp (positiveModerateSpectrumExponent n j : ℝ) := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (positiveModerateSpectrumExponent n j) le_rfl
  have hpowL : (2 : ℝ) ^ positiveModerateLengthExponent n ≤
      Real.exp (positiveModerateLengthExponent n : ℝ) := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (positiveModerateLengthExponent n) le_rfl
  have hfirst : 2 * positiveModerateSpectrumConstant n j U V * 2 ^ positiveModerateSpectrumExponent n j ≤
      Real.exp (1 + positiveModerateSpectrumLog n j p v + (positiveModerateSpectrumExponent n j : ℝ)) := by
    have hh := mul_le_mul (mul_le_mul htwo hspec hspec0 (Real.exp_pos _).le) hpowS
      (by positivity) (by positivity)
    simpa only [← Real.exp_add] using hh
  have hbase := (mul_le_mul hpowL hlen hlen0 (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have hbasepow := pow_le_exp_mul_of_le_exp (by positivity) hbase (by positivity) t le_rfl
  have hsecond := (mul_le_mul hWw hbasepow (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hsum := add_le_exp_add_one
    (by positivity : 0 ≤ 1 + positiveModerateSpectrumLog n j p v + (positiveModerateSpectrumExponent n j : ℝ))
    (by positivity : 0 ≤ w + (t : ℝ) * ((positiveModerateLengthExponent n : ℝ) + positiveModerateLengthLog n p))
    hfirst hsecond
  have hplus := one_add_le_exp_succ (by positivity) hsum
  exact hplus.trans_eq (by unfold positiveModerateAccuracyLog; congr 1; ring)

end Erdos3

end

section

namespace Erdos3

def positiveRetainedBiasLog {A : Type*} [Semiring A] (n j t : ℕ) (p v w E : A) : A :=
  positiveModerateAccuracyLog n j t p v w + E

def positiveSpectrumCardLog {A : Type*} [Semiring A] (n j t : ℕ) (p v w E : A) : A :=
  positiveModerateSpectrumLog n j p v + (positiveModerateSpectrumExponent n j : ℕ) *
      positiveRetainedBiasLog n j t p v w E +
    (w + t * positiveModerateLengthLog n p + (positiveModerateLengthExponent n * t : ℕ) *
      positiveRetainedBiasLog n j t p v w E) + 1

def positiveRetainedFrequencyLog {A : Type*} [Semiring A] (n j t : ℕ) (p v w E : A) : A :=
  positiveModerateCoverLog n j p v + (positiveModerateCoverExponent n j : ℕ) *
    positiveRetainedBiasLog n j t p v w E + 1

theorem positiveRetainedLogs_nonneg (n j t : ℕ) {p v w E : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    0 ≤ positiveRetainedBiasLog n j t p v w E ∧
      0 ≤ positiveSpectrumCardLog n j t p v w E ∧
      0 ≤ positiveRetainedFrequencyLog n j t p v w E := by
  obtain ⟨hL, hC, hS, hA⟩ := positiveModerateLogs_nonneg n j t hp hv hw
  have hB : 0 ≤ positiveRetainedBiasLog n j t p v w E := by
    unfold positiveRetainedBiasLog
    positivity
  refine ⟨hB, ?_, ?_⟩
  · unfold positiveSpectrumCardLog
    positivity
  · unfold positiveRetainedFrequencyLog
    positivity

theorem positiveModerateRetainedBias_inverse_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hε : 0 < ε)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    (positiveModerateRetainedBias n j t U V W ε)⁻¹ ≤
      Real.exp (positiveRetainedBiasLog n j t p v w E) := by
  have hA := positiveModerateAccuracyScale_exp_bound n j t hU hV hp hv hw hUp hVv hWw
  unfold positiveModerateRetainedBias positiveRetainedBiasLog
  rw [inv_div, div_eq_mul_inv]
  exact (mul_le_mul hA hεE (inv_nonneg.mpr hε.le) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm

theorem positiveModerateSpectrumCardBudget_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    positiveModerateSpectrumCardBudget n j t U V W ε ≤
      Real.exp (positiveSpectrumCardLog n j t p v w E) := by
  let ζ := positiveModerateRetainedBias n j t U V W ε
  have hζ : 0 ≤ ζ := div_nonneg hε.le
    (zero_le_one.trans (positiveModerateAccuracyScale_one_le n j t (V := V) hU hW))
  have hB := positiveModerateRetainedBias_inverse_exp_bound n j t hU hV hε hp hv hw
    hUp hVv hWw hεE
  have hB0 := (positiveRetainedLogs_nonneg n j t hp hv hw hE).1
  obtain ⟨hL0, _, hS0, _⟩ := positiveModerateLogs_nonneg n j t hp hv hw
  have hL := positiveModerateLengthConstant_exp_bound n (zero_le_one.trans hU) hp hUp
  have hLnonneg := (positiveModerateLengthConstant_pos n hU).le
  have hS := positiveModerateSpectrumConstant_exp_bound n j hU hV hp hv hUp hVv
  have hBS := pow_le_exp_mul_of_le_exp (inv_nonneg.mpr hζ) hB hB0
    (positiveModerateSpectrumExponent n j) le_rfl
  have hBL := pow_le_exp_mul_of_le_exp (inv_nonneg.mpr hζ) hB hB0
    (positiveModerateLengthExponent n * t) le_rfl
  have hLt := pow_le_exp_mul_of_le_exp hLnonneg hL hL0 t le_rfl
  have hfirst := (mul_le_mul hS hBS (pow_nonneg (inv_nonneg.mpr hζ) _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hsecond := mul_le_mul
    (mul_le_mul hWw hLt (pow_nonneg hLnonneg _) (Real.exp_pos _).le) hBL
    (pow_nonneg (inv_nonneg.mpr hζ) _) (by positivity)
  simp only [← Real.exp_add] at hsecond
  have hsum := add_le_exp_add_one
    (by positivity : 0 ≤ positiveModerateSpectrumLog n j p v +
      (positiveModerateSpectrumExponent n j : ℝ) * positiveRetainedBiasLog n j t p v w E)
    (by positivity : 0 ≤ w + (t : ℝ) * positiveModerateLengthLog n p +
      ((positiveModerateLengthExponent n * t : ℕ) : ℝ) * positiveRetainedBiasLog n j t p v w E)
    hfirst hsecond
  simpa only [positiveModerateSpectrumCardBudget, positiveSpectrumCardLog, div_eq_mul_inv, inv_pow] using hsum

theorem positiveRetainedFrequencyBound_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    positiveRetainedFrequencyBound n j U V (positiveModerateRetainedBias n j t U V W ε) ≤
      Real.exp (positiveRetainedFrequencyLog n j t p v w E) := by
  let ζ := positiveModerateRetainedBias n j t U V W ε
  have hζ : 0 ≤ ζ := div_nonneg hε.le
    (zero_le_one.trans (positiveModerateAccuracyScale_one_le n j t (V := V) hU hW))
  have hB := positiveModerateRetainedBias_inverse_exp_bound n j t hU hV hε hp hv hw
    hUp hVv hWw hεE
  have hB0 := (positiveRetainedLogs_nonneg n j t hp hv hw hE).1
  have hC := positiveModerateCoverConstant_exp_bound n j (zero_le_one.trans hU) hV hp hv hUp hVv
  have hC0 := (positiveModerateCoverConstant_one_le n j hU hV).trans' zero_le_one
  have hClog := (positiveModerateLogs_nonneg n j t hp hv hw).2.1
  have hpow := pow_le_exp_mul_of_le_exp (inv_nonneg.mpr hζ) hB hB0
    (positiveModerateCoverExponent n j) le_rfl
  have hraw := (mul_le_mul hC hpow (pow_nonneg (inv_nonneg.mpr hζ) _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hplus := one_add_le_exp_succ
    (by positivity : 0 ≤ positiveModerateCoverLog n j p v +
      (positiveModerateCoverExponent n j : ℝ) * positiveRetainedBiasLog n j t p v w E) hraw
  unfold positiveRetainedFrequencyBound
  calc
    _ ≤ positiveModerateCoverConstant n j U V / ζ ^ positiveModerateCoverExponent n j + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hC0 (pow_nonneg hζ _))).le
    _ ≤ Real.exp (positiveRetainedFrequencyLog n j t p v w E) := by
      simpa only [positiveRetainedFrequencyLog, div_eq_mul_inv, inv_pow, add_comm] using hplus

end Erdos3

end

section

namespace Erdos3

def positiveRetainedDenominatorLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w E : A) : A :=
  j * (positiveRetainedFrequencyLog n j t p v w E + 1) +
    (w + t * positiveModerateLengthLog n p + (positiveModerateLengthExponent n * t : ℕ) *
      positiveRetainedBiasLog n j t p v w E)

def positiveRetainedComplexityLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w E : A) : A :=
  positiveSpectrumCardLog n j t p v w E + positiveRetainedFrequencyLog n j t p v w E +
    positiveRetainedDenominatorLog n j t p v w E

theorem positiveRetainedDenominatorLog_nonneg (n j t : ℕ) {p v w E : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    0 ≤ positiveRetainedDenominatorLog n j t p v w E := by
  obtain ⟨hB, _, hF⟩ := positiveRetainedLogs_nonneg n j t hp hv hw hE
  have hL := (positiveModerateLogs_nonneg n j t hp hv hw).1
  unfold positiveRetainedDenominatorLog
  positivity

theorem positiveRetainedComplexityLog_bounds (n j t : ℕ) {p v w E : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    0 ≤ positiveRetainedComplexityLog n j t p v w E ∧
      positiveSpectrumCardLog n j t p v w E ≤ positiveRetainedComplexityLog n j t p v w E ∧
      positiveRetainedFrequencyLog n j t p v w E ≤ positiveRetainedComplexityLog n j t p v w E ∧
      positiveRetainedDenominatorLog n j t p v w E ≤ positiveRetainedComplexityLog n j t p v w E := by
  obtain ⟨_, hC, hF⟩ := positiveRetainedLogs_nonneg n j t hp hv hw hE
  have hD := positiveRetainedDenominatorLog_nonneg n j t hp hv hw hE
  unfold positiveRetainedComplexityLog
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem positiveRetainedDenominatorBound_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    positiveRetainedDenominatorBound n j t U V W (positiveModerateRetainedBias n j t U V W ε) ≤
      Real.exp (positiveRetainedDenominatorLog n j t p v w E) := by
  let ζ := positiveModerateRetainedBias n j t U V W ε
  have hζ : 0 ≤ ζ := div_nonneg hε.le
    (zero_le_one.trans (positiveModerateAccuracyScale_one_le n j t (V := V) hU hW))
  obtain ⟨hB0, _, hF0⟩ := positiveRetainedLogs_nonneg n j t hp hv hw hE
  have hL0 := (positiveModerateLogs_nonneg n j t hp hv hw).1
  have hF := positiveRetainedFrequencyBound_exp_bound n j t hU hV hW hε hp hv hw hE hUp hVv hWw hεE
  have hf0 := positiveRetainedFrequencyBound_nonneg n j U V ζ
  have hplus : positiveRetainedFrequencyBound n j U V ζ + 1 ≤
      Real.exp (positiveRetainedFrequencyLog n j t p v w E + 1) := by
    simpa only [add_comm] using one_add_le_exp_succ hF0 hF
  have hfirst := pow_le_exp_mul_of_le_exp (by positivity) hplus (by positivity) j le_rfl
  have hB := positiveModerateRetainedBias_inverse_exp_bound n j t hU hV hε hp hv hw hUp hVv hWw hεE
  have hpow := pow_le_exp_mul_of_le_exp (inv_nonneg.mpr hζ) hB hB0
    (positiveModerateLengthExponent n * t) le_rfl
  have hL := positiveModerateLengthConstant_exp_bound n (zero_le_one.trans hU) hp hUp
  have hlen0 := (positiveModerateLengthConstant_pos n hU).le
  have hLt := pow_le_exp_mul_of_le_exp hlen0 hL hL0 t le_rfl
  have hsecond := mul_le_mul
    (mul_le_mul hWw hLt (pow_nonneg hlen0 _) (Real.exp_pos _).le) hpow (by positivity) (by positivity)
  simp only [← Real.exp_add] at hsecond
  have hleft0 : 0 ≤ (j : ℝ) * (positiveRetainedFrequencyLog n j t p v w E + 1) := by positivity
  have hright0 : 0 ≤ w + (t : ℝ) * positiveModerateLengthLog n p +
      ((positiveModerateLengthExponent n * t : ℕ) : ℝ) * positiveRetainedBiasLog n j t p v w E := by positivity
  unfold positiveRetainedDenominatorBound positiveRetainedDenominatorLog
  apply max_le
  · exact hfirst.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right hright0))
  · have hb := hsecond.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hleft0))
    simpa only [div_eq_mul_inv, inv_pow] using hb

theorem positiveRetainedComplexity_exp_bounds (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    let ζ := positiveModerateRetainedBias n j t U V W ε
    let Q := positiveRetainedComplexityLog n j t p v w E
    positiveModerateSpectrumCardBudget n j t U V W ε ≤ Real.exp Q ∧
      positiveRetainedFrequencyBound n j U V ζ ≤ Real.exp Q ∧
      positiveRetainedDenominatorBound n j t U V W ζ ≤ Real.exp Q := by
  obtain ⟨_, hC, hF, hD⟩ := positiveRetainedComplexityLog_bounds n j t hp hv hw hE
  exact ⟨(positiveModerateSpectrumCardBudget_exp_bound n j t hU hV hW hε hp hv hw hE hUp hVv hWw hεE).trans
      (Real.exp_le_exp.mpr hC),
    (positiveRetainedFrequencyBound_exp_bound n j t hU hV hW hε hp hv hw hE hUp hVv hWw hεE).trans
      (Real.exp_le_exp.mpr hF),
    (positiveRetainedDenominatorBound_exp_bound n j t hU hV hW hε hp hv hw hE hUp hVv hWw hεE).trans
      (Real.exp_le_exp.mpr hD)⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ProjectedPotentialGroupIdentity
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

noncomputable def projectedSubalgebra (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (hA : Function.Injective A) (U : LieSubalgebra ℚ (PolynomialTranslationLie σ)) :
    LieSubalgebra ℚ (PolynomialTranslationLie τ) :=
  (U.comap (baseRange A).incl).map (projectedRestriction A hA)

theorem projected_pure_constant_zero
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (w : σ → ℕ) (d : ℕ) (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0)
    (P : MvPolynomial τ ℚ)
    (hP : (⟨0,P⟩ : PolynomialTranslationLie τ) ∈ projectedSubalgebra A hA U) :
    P.coeff 0 = 0 := by
  obtain ⟨x,hx,hxP⟩ := hP
  have hb : x.val.base = 0 := by
    rw [← apply_projectedBaseCoordinates A hA x]
    have hz : projectedBaseCoordinates A hA x = 0 := congrArg PolynomialTranslationLie.base hxP
    rw [hz, map_zero]
  have hpure : (⟨0,x.val.polynomial⟩ : PolynomialTranslationLie σ) ∈ U := by
    have he : (⟨0,x.val.polynomial⟩ : PolynomialTranslationLie σ) = x.val :=
      PolynomialTranslationLie.ext hb.symm rfl
    rw [he]
    exact hx
  have hz := pure_constant_zero_of_top_frequency w d U hgraded frequency hfrequency hkill
    x.val.polynomial hpure
  have hp : polynomialLinearRestriction A x.val.polynomial = P :=
    congrArg PolynomialTranslationLie.polynomial hxP
  rw [← hp, coeff_zero_polynomialLinearRestriction, hz]

noncomputable def projectedPotentialRelation
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (w : σ → ℕ) (d : ℕ) (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0) :
    Erdos3.PolynomialPotentialRelation τ where
  space := relationSpace (projectedSubalgebra A hA U)
  bracket_mem := by
    intro x P z Q hx hz
    exact (mem_relationSpace _ _ _).mpr (raw_lie_mem _ x z P Q
      ((mem_relationSpace _ _ _).mp hx) ((mem_relationSpace _ _ _).mp hz))
  pure_constant_zero := fun P hP => projected_pure_constant_zero A hA w d U hgraded
    frequency hfrequency hkill P ((mem_relationSpace _ _ _).mp hP)

theorem projectedSubalgebra_base_surjective
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hbase : ∀ z : τ → ℚ, ∃ x ∈ U, x.base = A z) :
    Function.Surjective (fun x : projectedSubalgebra A hA U => x.val.base) := by
  intro z
  obtain ⟨x,hx,hxz⟩ := hbase z
  have hr : x ∈ baseRange A := ⟨z,hxz.symm⟩
  let y : baseRange A := ⟨x,hr⟩
  refine ⟨⟨projectedRestriction A hA y, ⟨y,hx,rfl⟩⟩, ?_⟩
  apply hA
  change A (projectedBaseCoordinates A hA y) = A z
  rw [apply_projectedBaseCoordinates]
  exact hxz

theorem exists_potential_on_projected_base
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (w : σ → ℕ) (v : τ → ℕ) {d : ℕ} (hd : 0 < d)
    (hv : ∀ i, 0 < v i) (hvd : ∀ i, v i ≤ d)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hgraded : ∀ x ∈ U, topProjection w d x ∈ U)
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0)
    (hbase : ∀ z : τ → ℚ, ∃ x ∈ U, x.base = A z)
    (hbound : (projectedSubalgebra A hA U).toSubmodule ≤
      (weightedSubalgebra v d).toSubmodule)
    (hprojectedgraded : BasisGradedSubmodule (weightedBasis v d hv) (weightedBasisGrade v d)
      ((projectedSubalgebra A hA U).toSubmodule.comap (weightedSubalgebra v d).subtype)) :
    ∃ V : MvPolynomial τ ℚ, V.IsWeightedHomogeneous v d ∧
      ∀ x : baseRange A, x.val ∈ U →
        scalarDirectionalDerivative (projectedBaseCoordinates A hA x) V =
          polynomialLinearRestriction A x.val.polynomial := by
  classical
  obtain ⟨P,hlift,hhom⟩ := exists_ambient_homogeneous_coordinate_lifts v d hv
    (projectedSubalgebra A hA U).toSubmodule hbound hprojectedgraded
    (projectedSubalgebra_base_surjective A hA U hbase)
  let rel := projectedPotentialRelation A hA w d U hgraded frequency hfrequency hkill
  have hrel : ∀ i, (Pi.single i 1,P i) ∈ rel.space := hlift
  obtain ⟨V,hV,h⟩ := rel.exists_weighted_potential P hrel v hd hvd hhom
  refine ⟨V,hV,fun x hx => ?_⟩
  exact h _ _ (show projectedRestriction A hA x ∈ projectedSubalgebra A hA U from ⟨x,hx,rfl⟩)

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
variable {σ τ : Type*} [Fintype σ] [Fintype τ]

noncomputable def projectedFastGenerators (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ))
    (hA : Function.Injective A) (U : LieSubalgebra ℚ (PolynomialTranslationLie σ)) :
    Set (PolynomialTranslationGroup.baseRangeGroup A) :=
  {g | ∃ x : baseRange A, x.val ∈ U ∧ g =
    PolynomialTranslationGroup.baseRangeExponentialElement A
      (projectedBaseCoordinates A hA x) x.val.polynomial}

theorem projectedFastGenerators_mem_potential
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ)) (V : MvPolynomial τ ℚ)
    (hV : ∀ x : baseRange A, x.val ∈ U →
      scalarDirectionalDerivative (projectedBaseCoordinates A hA x) V =
        polynomialLinearRestriction A x.val.polynomial)
    {g : PolynomialTranslationGroup.baseRangeGroup A}
    (hg : g ∈ projectedFastGenerators A hA U) :
    PolynomialTranslationGroup.projectedGroupRestriction A hA g ∈
      PolynomialTranslationGroup.potentialSubgroup V := by
  obtain ⟨x,hx,rfl⟩ := hg
  rw [PolynomialTranslationGroup.projectedGroupRestriction_exponentialElement, ← hV x hx,
    PolynomialTranslationGroup.exponentialElement_potential]
  exact (PolynomialTranslationGroup.mem_potentialSubgroup V _).mpr rfl

theorem projectedFastSubgroup_potential_identity
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ)) (V : MvPolynomial τ ℚ)
    (hV : ∀ x : baseRange A, x.val ∈ U →
      scalarDirectionalDerivative (projectedBaseCoordinates A hA x) V =
        polynomialLinearRestriction A x.val.polynomial)
    {g : PolynomialTranslationGroup.baseRangeGroup A}
    (hg : g ∈ Subgroup.closure (projectedFastGenerators A hA U)) :
    polynomialLinearRestriction A g.val.polynomial =
      V - polynomialTranslate
        (-(PolynomialTranslationGroup.projectedGroupRestriction A hA g).base) V := by
  have hle : Subgroup.closure (projectedFastGenerators A hA U) ≤
      (PolynomialTranslationGroup.potentialSubgroup V).comap
        (PolynomialTranslationGroup.projectedGroupRestriction A hA) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact projectedFastGenerators_mem_potential A hA U V hV hx
  exact (PolynomialTranslationGroup.mem_potentialSubgroup V _).mp (hle hg)

omit [Fintype τ] in
private theorem eval_polynomialTranslate (x h : τ → ℚ) (P : MvPolynomial τ ℚ) :
    eval x (polynomialTranslate h P) = eval (x + h) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => simp [hp, Pi.add_apply]

theorem projectedFastSubgroup_eval_potential_identity
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ)) (V : MvPolynomial τ ℚ)
    (hV : ∀ x : baseRange A, x.val ∈ U →
      scalarDirectionalDerivative (projectedBaseCoordinates A hA x) V =
        polynomialLinearRestriction A x.val.polynomial)
    (W : MvPolynomial σ ℚ) (hW : polynomialLinearRestriction A W = V)
    {g : PolynomialTranslationGroup.baseRangeGroup A}
    (hg : g ∈ Subgroup.closure (projectedFastGenerators A hA U)) (z : τ → ℚ) :
    eval (A z) g.val.polynomial = eval (A z) W - eval (A z - g.val.base) W := by
  have h := congrArg (eval z) (projectedFastSubgroup_potential_identity A hA U V hV hg)
  rw [eval_polynomialLinearRestriction, map_sub, eval_polynomialTranslate, ← hW,
    eval_polynomialLinearRestriction, eval_polynomialLinearRestriction] at h
  simpa only [map_add, map_neg, sub_eq_add_neg,
    PolynomialTranslationGroup.projectedGroupRestriction_base,
    PolynomialTranslationGroup.apply_projectedGroupBaseCoordinates] using h

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MajorTranslationBaseCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial Module
open scoped TensorProduct

variable {U B : Type*} [Fintype B]

theorem bchRealTranslationHom_base_coordinate
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (g : (weightedFiltration w d hwd).realification.Group) (i : B) :
    (bchRealTranslationHom w d hwd g).base i =
      ((weightedBasis w d hw).baseChange ℝ).repr g.coord (Sum.inl i) := by
  obtain ⟨b, P, hb, _⟩ := realShearEmbedding_shape w d g.coord
  have hact := congrArg (fun f : MvPolynomial (B ⊕ Unit) ℝ ≃ₐ[ℝ]
      MvPolynomial (B ⊕ Unit) ℝ => f (X (Sum.inl i)))
    (bchRealTranslationHom_action w d hwd g)
  change PolynomialTranslationGroupOver.actionHom (bchRealTranslationHom w d hwd g)
    (X (Sum.inl i)) = polynomialShearExp (realShearEmbedding w d g.coord)
      (X (Sum.inl i)) at hact
  rw [PolynomialTranslationGroupOver.actionHom_X_inl,
    polynomialShearExp_X_of_derivation_eq_C _ _ _ (hb i)] at hact
  have hbase : (bchRealTranslationHom w d hwd g).base i = b i := by
    simpa using congrArg (fun polynomial : MvPolynomial (B ⊕ Unit) ℝ => polynomial.coeff 0) hact
  have hcoord := realShearEmbedding_base_coeff w d hw g.coord i
  rw [hb i] at hcoord
  exact hbase.trans (by simpa using hcoord)

theorem majorTranslationPolynomialOrbit_base_coordinate
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (D : MvPolynomial (U ⊕ B) ℝ)
    (hD : D ∈ weightedSupportLE (Sum.elim (fun _ : U => 1) w) d)
    (A : B → MvPolynomial U ℝ) (hA : ∀ i, (A i).totalDegree ≤ w i) (i : B) :
    VectorPolynomial.coordinate
      (((weightedBasis w d hw).baseChange ℝ).coord (Sum.inl i)).toAddMonoidHom
      (majorTranslationPolynomialOrbit w d hw hwd D hD A hA).log = A i := by
  apply MvPolynomial.funext
  intro u
  rw [← VectorPolynomial.coordinate_eval₂]
  change ((weightedBasis w d hw).baseChange ℝ).repr
    ((weightedFiltration w d hwd).realification.polynomialOrbitRealEval
      (fun _ : U => 1) u (majorTranslationPolynomialOrbit w d hw hwd D hD A hA)).coord
        (Sum.inl i) = eval u (A i)
  rw [← bchRealTranslationHom_base_coordinate w d hw hwd,
    majorTranslationPolynomialOrbit_realEval]
  rfl

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ControlledGradedBaseCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open Module

variable {σ : Type*} [fintypeSigma : Fintype σ]

noncomputable def weightedBaseLinear (w : σ → ℕ) (d : ℕ) :
    weightedSubalgebra w d →ₗ[ℚ] (σ → ℚ) :=
  baseLinear.comp (weightedSubalgebra w d).subtype

@[simp] theorem weightedBaseLinear_apply (w : σ → ℕ) (d : ℕ)
    (x : weightedSubalgebra w d) : weightedBaseLinear w d x = x.val.base := rfl

theorem base_gradeProjection (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    (j : ℕ) (x : weightedSubalgebra w d) :
    weightedBaseLinear w d
      (basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j x) =
      basisGradeProjection (Pi.basisFun ℚ σ) w j (weightedBaseLinear w d x) := by
  funext i
  rw [weightedBaseLinear_apply, weightedBasis_projection_base]
  have h := basisGradeProjection_repr (Pi.basisFun ℚ σ) w j x.val.base i
  simpa only [Pi.basisFun_repr, weightedBaseLinear_apply] using h.symm

theorem basisGradedSubmodule_base_image (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (U : Submodule ℚ (weightedSubalgebra w d))
    (hU : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) U) :
    BasisGradedSubmodule (Pi.basisFun ℚ σ) w (U.map (weightedBaseLinear w d)) := by
  intro j b hb
  obtain ⟨x, hx, rfl⟩ := hb
  exact ⟨_, hU j x hx, base_gradeProjection w d hw j x⟩

theorem basisGradedSubmodule_ambient_base_image (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (U : Submodule ℚ (PolynomialTranslationLie σ))
    (hU : U ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.comap (weightedSubalgebra w d).subtype)) :
    BasisGradedSubmodule (Pi.basisFun ℚ σ) w (U.map baseLinear) := by
  intro j b hb
  obtain ⟨x, hx, rfl⟩ := hb
  let y : weightedSubalgebra w d := ⟨x, hU hx⟩
  let z := basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j y
  have hz : z.val ∈ U := hgraded j y hx
  refine ⟨z.val, hz, ?_⟩
  exact base_gradeProjection w d hw j y

noncomputable def submoduleBasisCoordinates {τ : Type*} [Fintype τ]
    (K : Submodule ℚ (σ → ℚ)) (b : Basis τ ℚ K) : (τ → ℚ) →ₗ[ℚ] (σ → ℚ) :=
  K.subtype.comp b.equivFun.symm.toLinearMap

omit fintypeSigma in
theorem submoduleBasisCoordinates_injective [Fintype σ] {τ : Type*} [Fintype τ]
    (K : Submodule ℚ (σ → ℚ)) (b : Basis τ ℚ K) :
    Function.Injective (submoduleBasisCoordinates K b) :=
  Subtype.val_injective.comp b.equivFun.symm.injective

omit fintypeSigma in
@[simp] theorem submoduleBasisCoordinates_range [Fintype σ] {τ : Type*} [Fintype τ]
    (K : Submodule ℚ (σ → ℚ)) (b : Basis τ ℚ K) :
    (submoduleBasisCoordinates K b).range = K := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (b.equivFun.symm z).property
  · intro hx
    refine ⟨b.equivFun ⟨x, hx⟩, ?_⟩
    change (b.equivFun.symm (b.equivFun ⟨x, hx⟩)).val = x
    rw [b.equivFun.symm_apply_apply]

omit fintypeSigma in
@[simp] theorem submoduleBasisCoordinates_single [Fintype σ] {τ : Type*}
    [Fintype τ] [DecidableEq τ]
    (K : Submodule ℚ (σ → ℚ)) (b : Basis τ ℚ K) (j : τ) :
    submoduleBasisCoordinates K b (Pi.single j 1) = (b j).val := by
  change (b.equivFun.symm (Pi.single j 1)).val = _
  rw [b.equivFun_symm_apply]
  simp [Pi.single_apply]

theorem exists_graded_base_coordinates (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (K : Submodule ℚ (σ → ℚ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℚ σ) w K) :
    ∃ (n : ℕ) (v : Fin n → ℕ) (A : (Fin n → ℚ) →ₗ[ℚ] (σ → ℚ)),
      n ≤ Fintype.card σ ∧ (∀ j, 0 < v j) ∧ (∀ j, v j ≤ d) ∧
      Function.Injective A ∧ A.range = K ∧
      ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0 := by
  obtain ⟨n, v, b, hv, hvd, hb⟩ :=
    exists_basisGraded_coordinate_basis_bounded w K hK hw hwd
  refine ⟨n, v, submoduleBasisCoordinates K b, ?_, hv, hvd,
    submoduleBasisCoordinates_injective K b, submoduleBasisCoordinates_range K b, ?_⟩
  · have hn : Module.finrank ℚ K = n := by
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
    rw [← hn]
    simpa only [Module.finrank_pi] using Submodule.finrank_le K
  · intro j i hji
    rw [submoduleBasisCoordinates_single]
    exact hb j i hji

theorem exists_weighted_translation_base_coordinates (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (U : Submodule ℚ (weightedSubalgebra w d))
    (hU : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d) U) :
    ∃ (n : ℕ) (v : Fin n → ℕ) (A : (Fin n → ℚ) →ₗ[ℚ] (σ → ℚ)),
      n ≤ Fintype.card σ ∧ (∀ j, 0 < v j) ∧ (∀ j, v j ≤ d) ∧
      Function.Injective A ∧ A.range = U.map (weightedBaseLinear w d) ∧
      ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0 :=
  exists_graded_base_coordinates w d hw hwd _ (basisGradedSubmodule_base_image w d hw U hU)

theorem exists_ambient_translation_base_coordinates (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (U : Submodule ℚ (PolynomialTranslationLie σ))
    (hU : U ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.comap (weightedSubalgebra w d).subtype)) :
    ∃ (n : ℕ) (v : Fin n → ℕ) (A : (Fin n → ℚ) →ₗ[ℚ] (σ → ℚ)),
      n ≤ Fintype.card σ ∧ (∀ j, 0 < v j) ∧ (∀ j, v j ≤ d) ∧
      Function.Injective A ∧ A.range = U.map baseLinear ∧
      ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0 :=
  exists_graded_base_coordinates w d hw hwd _
    (basisGradedSubmodule_ambient_base_image w d hw U hU hgraded)

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3

open Module
open scoped BigOperators

variable {σ J : Type*} [Fintype σ]

theorem exists_controlled_basisGraded_coordinate_basis (w : σ → ℕ)
    (K : Submodule ℚ (σ → ℚ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℚ σ) w K)
    (g : J → (σ → ℚ)) (hspan : Submodule.span ℚ (Set.range g) = K)
    {H : ℕ} (hH : 1 ≤ H) (hentries : ∀ j i, RationalHeightLE (g j i) H) :
    ∃ (n : ℕ) (v : Fin n → ℕ) (b : Basis (Fin n) ℚ K),
      (∀ j, v j ∈ Set.range w) ∧
      (∀ j i, v j ≠ w i → (b j).val i = 0) ∧
      (∀ j i, RationalHeightLE ((b j).val i) H) ∧
      ∀ j, ∃ a : J, (b j).val =
        basisGradeProjection (Pi.basisFun ℚ σ) w (v j) (g a) := by
  classical
  have hgm : ∀ a, g a ∈ K := by
    intro a
    rw [← hspan]
    exact Submodule.subset_span ⟨a, rfl⟩
  let S : Set K := {x | ∃ a : J, ∃ j ∈ Set.range w,
    x.val = basisGradeProjection (Pi.basisFun ℚ σ) w j (g a)}
  have hspanK : Submodule.span ℚ (Set.range (fun a => (⟨g a, hgm a⟩ : K))) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff K hgm).mpr hspan
  have hS : ⊤ ≤ Submodule.span ℚ S := by
    rw [← hspanK]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    let y (j : ℕ) : K := ⟨basisGradeProjection (Pi.basisFun ℚ σ) w j (g a),
      hK j (g a) (hgm a)⟩
    have hsum : ∑ j ∈ Finset.univ.image w, y j = (⟨g a, hgm a⟩ : K) := by
      apply Subtype.ext
      simpa only [Submodule.coe_sum] using sum_basisGradeProjection_pi w (g a)
    change (⟨g a, hgm a⟩ : K) ∈ Submodule.span ℚ S
    rw [← hsum]
    apply Submodule.sum_mem
    intro j hj
    apply Submodule.subset_span
    refine ⟨a, j, ?_, rfl⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
    exact ⟨i, hi⟩
  let B := Basis.ofSpan hS
  let := FiniteDimensional.fintypeBasisIndex B
  let b := B.reindex (Fintype.equivFin _)
  have hb : ∀ j, b j ∈ S := by
    intro j
    dsimp only [b]
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset hS ⟨_, rfl⟩
  choose a v hv hproj using hb
  refine ⟨_, v, b, hv, ?_, ?_, fun j => ⟨a j, hproj j⟩⟩
  · intro j i hji
    rw [hproj j, basisGradeProjection_pi_apply, ite_eq_right (Ne.symm hji)]
  · intro j i
    rw [hproj j, basisGradeProjection_pi_apply]
    split_ifs
    · exact hentries (a j) i
    · simpa [RationalHeightLE] using hH

namespace PolynomialTranslationLie

theorem exists_controlled_graded_base_coordinates (w : σ → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (K : Submodule ℚ (σ → ℚ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℚ σ) w K)
    (g : J → (σ → ℚ)) (hspan : Submodule.span ℚ (Set.range g) = K)
    {H : ℕ} (hH : 1 ≤ H) (hentries : ∀ j i, RationalHeightLE (g j i) H) :
    ∃ (n : ℕ) (v : Fin n → ℕ) (A : (Fin n → ℚ) →ₗ[ℚ] (σ → ℚ)),
      n ≤ Fintype.card σ ∧ (∀ j, 0 < v j) ∧ (∀ j, v j ≤ d) ∧
      Function.Injective A ∧ A.range = K ∧
      (∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0) ∧
      (∀ j i, RationalHeightLE (A (Pi.single j 1) i) H) ∧
      ∀ j, ∃ a : J, A (Pi.single j 1) =
        basisGradeProjection (Pi.basisFun ℚ σ) w (v j) (g a) := by
  obtain ⟨n, v, b, hv, hcoord, hheight, hselected⟩ :=
    exists_controlled_basisGraded_coordinate_basis w K hK g hspan hH hentries
  refine ⟨n, v, submoduleBasisCoordinates K b, ?_, ?_, ?_,
    submoduleBasisCoordinates_injective K b, submoduleBasisCoordinates_range K b,
    ?_, ?_, ?_⟩
  · have hn : Module.finrank ℚ K = n := by
      simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
    rw [← hn]
    simpa only [Module.finrank_pi] using Submodule.finrank_le K
  · intro j
    obtain ⟨i, hi⟩ := hv j
    simpa only [← hi] using hw i
  · intro j
    obtain ⟨i, hi⟩ := hv j
    simpa only [← hi] using hwd i
  · intro j i hji
    rw [submoduleBasisCoordinates_single]
    exact hcoord j i hji
  · intro j i
    rw [submoduleBasisCoordinates_single]
    exact hheight j i
  · intro j
    rw [submoduleBasisCoordinates_single]
    exact hselected j

end PolynomialTranslationLie

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProjectedTranslationImageGrading
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

variable {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]

theorem projectedSubalgebra_bounded
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (d : ℕ) (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hbound : U.toSubmodule ≤ (weightedSubalgebra w d).toSubmodule) :
    (projectedSubalgebra A hA U).toSubmodule ≤ (weightedSubalgebra v d).toSubmodule := by
  rintro _ ⟨x, hx, rfl⟩
  exact projectedRestriction_mem_weightedSubalgebra A hA v w hweight d x (hbound hx)

theorem projectedSubalgebra_basisGraded
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    (d : ℕ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hwd : ∀ i, w i ≤ d) (hvd : ∀ i, v i ≤ d)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hbound : U.toSubmodule ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.toSubmodule.comap (weightedSubalgebra w d).subtype)) :
    BasisGradedSubmodule (weightedBasis v d hv) (weightedBasisGrade v d)
      ((projectedSubalgebra A hA U).toSubmodule.comap (weightedSubalgebra v d).subtype) := by
  intro j x hx
  change x.val ∈ projectedSubalgebra A hA U at hx
  obtain ⟨y, hy, he⟩ := hx
  let z : weightedSubalgebra w d := ⟨y.val, hbound hy⟩
  have hz : z.val ∈ baseRange A := y.property
  let zp := basisGradeProjection (weightedBasis w d hw) (weightedBasisGrade w d) j z
  have hzp : zp.val ∈ U := hgraded j z hy
  have hzpr := weightedBasis_projection_mem_baseRange A v w hweight d j hw z hz
  change (basisGradeProjection (weightedBasis v d hv) (weightedBasisGrade v d) j x).val ∈
    projectedSubalgebra A hA U
  refine ⟨⟨zp.val, hzpr⟩, hzp, ?_⟩
  have hcomm := projectedRestriction_basisGradeProjection A hA v w hweight d j hw hv hwd hvd z hz
  have hx' : (⟨projectedRestriction A hA ⟨z.val, hz⟩,
      projectedRestriction_mem_weightedSubalgebra A hA v w hweight d ⟨z.val, hz⟩ z.property⟩ :
      weightedSubalgebra v d) = x := Subtype.ext he
  rw [hx'] at hcomm
  exact hcomm

theorem exists_potential_on_projected_base_of_graded
    (A : (τ → ℚ) →ₗ[ℚ] (σ → ℚ)) (hA : Function.Injective A)
    (v : τ → ℕ) (w : σ → ℕ)
    (hweight : ∀ j i, v j ≠ w i → A (Pi.single j 1) i = 0)
    {d : ℕ} (hd : 0 < d) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hwd : ∀ i, w i ≤ d) (hvd : ∀ i, v i ≤ d)
    (U : LieSubalgebra ℚ (PolynomialTranslationLie σ))
    (hbound : U.toSubmodule ≤ (weightedSubalgebra w d).toSubmodule)
    (hgraded : BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (U.toSubmodule.comap (weightedSubalgebra w d).subtype))
    (frequency : PolynomialTranslationLie σ →ₗ[ℚ] ℚ)
    (hfrequency : frequency constantDirection ≠ 0)
    (hkill : ∀ x ∈ U, x ∈ weightedLayer w d d → frequency x = 0)
    (hbase : ∀ z : τ → ℚ, ∃ x ∈ U, x.base = A z) :
    ∃ V : MvPolynomial τ ℚ, V.IsWeightedHomogeneous v d ∧
      ∀ x : baseRange A, x.val ∈ U →
        scalarDirectionalDerivative (projectedBaseCoordinates A hA x) V =
          polynomialLinearRestriction A x.val.polynomial := by
  apply exists_potential_on_projected_base A hA w v hd hv hvd U
    (fun _ hx => topProjection_mem_of_basisGraded w d hw hd U.toSubmodule hbound hgraded hx)
    frequency hfrequency hkill hbase
  · exact projectedSubalgebra_bounded A hA v w hweight d U hbound
  · exact projectedSubalgebra_basisGraded A hA v w hweight d hw hv hwd hvd U hbound hgraded

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealTranslationEvaluationContinuity
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial Module
open scoped TensorProduct

theorem continuous_weightedSupportLE_eval {σ : Type*} [Fintype σ]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    let := moduleTopology ℝ (weightedSupportLE (R := ℝ) w n)
    Continuous fun z : weightedSupportLE (R := ℝ) w n × (σ → ℝ) =>
      eval z.2 z.1.val := by
  classical
  let W := weightedSupportLE (R := ℝ) w n
  let instTopoW : TopologicalSpace W := moduleTopology ℝ W
  let instFiniteW : Module.Finite ℝ W := weightedSupportLE_moduleFinite w hw n
  let b := Module.finBasis ℝ W
  have hb : Continuous fun z : W × (σ → ℝ) =>
      ∑ i, b.repr z.1 i * eval z.2 (b i).val := by
    apply continuous_finsetSum
    intro i _
    exact ((IsModuleTopology.continuous_of_linearMap
      ((Finsupp.lapply i).comp b.repr.toLinearMap)).comp continuous_fst).mul
      ((MvPolynomial.continuous_eval (b i).val).comp continuous_snd)
  convert hb using 1
  ext z
  have h := congrArg (fun Q : W => eval z.2 Q.val) (b.sum_repr z.1)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, smul_eval,
    smul_eq_mul] using h.symm

theorem continuous_polynomialShearExp_eval {σ X : Type*} [Fintype σ]
    [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [T2Space X] [FiniteDimensional ℝ X]
    (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (D : X →ₗ[ℝ] PolynomialShearLieAlgebra w ℝ) (P : MvPolynomial σ ℝ) :
    Continuous fun z : X × (σ → ℝ) => eval z.2 (polynomialShearExp (D z.1) P) := by
  classical
  let n := P.weightedTotalDegree w
  let W := weightedSupportLE (R := ℝ) w n
  let instFiniteW : Module.Finite ℝ W := weightedSupportLE_moduleFinite w hw n
  let instTopoW : TopologicalSpace W := moduleTopology ℝ W
  let instTopAddW : IsTopologicalAddGroup W := IsModuleTopology.isTopologicalAddGroup ℝ W
  let p : W := ⟨P, (mem_weightedSupportLE_iff w n P).mpr le_rfl⟩
  let L : X →ₗ[ℝ] Module.End ℝ W :=
    { toFun := fun x => polynomialShearEnd (D x) n
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro Q
        apply Subtype.ext
        change (D (x + y)).val Q.val = _
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro Q
        apply Subtype.ext
        change (D (c • x)).val Q.val = _
        rw [map_smul]
        rfl }
  let instModuleTopoX : IsModuleTopology ℝ X := isModuleTopologyOfFiniteDimensional
  have hL : Continuous (fun z : X × W => L z.1 z.2) :=
    IsModuleTopology.continuous_bilinear_of_finite_left L
  have hpower (k : ℕ) : Continuous fun x : X => (L x ^ k) p := by
    induction k with
    | zero => simpa only [pow_zero, Module.End.one_apply] using
        (continuous_const : Continuous fun _ : X => p)
    | succ k ih =>
      simpa only [pow_succ', Module.End.mul_apply, Function.comp_def, id_eq] using
        hL.comp (continuous_id.prodMk ih)
  have hexp : Continuous fun x : X =>
      ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) • (L x ^ k) p := by
    apply continuous_finsetSum
    intro k _
    exact (hpower k).const_smul ((k.factorial : ℝ)⁻¹)
  have heval := (continuous_weightedSupportLE_eval w hw n).comp
    ((hexp.comp continuous_fst).prodMk continuous_snd)
  convert heval using 1
  ext z
  rw [polynomialShearExp_eq_sum (D z.1) p.property]
  simp only [Function.comp_apply, Submodule.coe_sum, Submodule.coe_smul, map_sum, smul_eval]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show ((L z.1 ^ k) p : MvPolynomial σ ℝ) =
    ((D z.1).val.toLinearMap ^ k) P from polynomialShearEnd_pow_coe _ _ _ _]
  rw [← Rat.cast_smul_eq_qsmul ℝ]
  simp only [smul_eval, Rat.cast_inv, Rat.cast_natCast]
  rfl

namespace PolynomialTranslationLie

variable {σ : Type*} [Fintype σ]

theorem bchRealTranslationHom_polynomial_eval (w : σ → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (g : (weightedFiltration w d hwd).realification.Group)
    (a : σ → ℝ) :
    eval a (bchRealTranslationHom w d hwd g).polynomial =
      -eval (Sum.elim a (fun _ : Unit => (0 : ℝ)))
        (polynomialShearExp (-realShearEmbedding w d g.coord) (X (Sum.inr ()))) := by
  have h := PolynomialTranslationGroupOver.action_inverse_X_inr_eval
    (bchRealTranslationHom w d hwd g) a 0
  have hi : (PolynomialTranslationGroupOver.actionMonoidHom
      (bchRealTranslationHom w d hwd g)).symm =
      PolynomialTranslationGroupOver.actionMonoidHom
        (bchRealTranslationHom w d hwd g⁻¹) := by
    rw [map_inv]
    exact (map_inv PolynomialTranslationGroupOver.actionMonoidHom _).symm
  rw [hi, bchRealTranslationHom_action] at h
  change eval (Sum.elim a (fun _ : Unit => (0 : ℝ)))
    (polynomialShearExp (realShearEmbedding w d (-g.coord)) (X (Sum.inr ()))) =
    0 - eval a (bchRealTranslationHom w d hwd g).polynomial at h
  rw [map_neg] at h
  linarith

theorem continuous_bchRealTranslationHom_polynomial_eval
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d)
    [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)] :
    Continuous fun z : (ℝ ⊗[ℚ] weightedSubalgebra w d) × (σ → ℝ) =>
      eval z.2 (bchRealTranslationHom w d hwd ⟨z.1⟩).polynomial := by
  classical
  let := weightedBasisIndex_finite w d hw
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    ((weightedBasis w d hw).baseChange ℝ).finiteDimensional_of_finite
  have hpos : ∀ i, 0 < shearWeight w d i := by
    intro i
    cases i with
    | inl i => exact hw i
    | inr _ => exact hd
  have hc := continuous_polynomialShearExp_eval (shearWeight w d) hpos
    (-(realShearEmbedding w d).toLinearMap) (X (Sum.inr ()))
  have he : Continuous fun z : (ℝ ⊗[ℚ] weightedSubalgebra w d) × (σ → ℝ) =>
      (z.1, Sum.elim z.2 (fun _ : Unit => (0 : ℝ))) := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro i
    cases i with
    | inl i => exact (continuous_apply i).comp continuous_snd
    | inr _ => exact continuous_const
  convert (hc.comp he).neg using 1
  ext z
  exact bchRealTranslationHom_polynomial_eval w d hwd ⟨z.1⟩ z.2

theorem continuous_bchRealTranslationHom_base
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d)
    [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)] :
    Continuous fun x : ℝ ⊗[ℚ] weightedSubalgebra w d =>
      (bchRealTranslationHom w d hwd ⟨x⟩).base := by
  classical
  let := weightedBasisIndex_finite w d hw
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    ((weightedBasis w d hw).baseChange ℝ).finiteDimensional_of_finite
  have hpos : ∀ i, 0 < shearWeight w d i := by
    intro i
    cases i with
    | inl i => exact hw i
    | inr _ => exact hd
  apply continuous_pi
  intro i
  have hc := continuous_polynomialShearExp_eval (shearWeight w d) hpos
    (realShearEmbedding w d).toLinearMap (X (Sum.inl i))
  have he := hc.comp (continuous_id.prodMk
    (continuous_const : Continuous fun _ : ℝ ⊗[ℚ] weightedSubalgebra w d =>
      (0 : σ ⊕ Unit → ℝ)))
  convert he using 1
  ext x
  have ha := bchRealTranslationHom_action w d hwd ⟨x⟩
  have hx := congrArg (fun f : MvPolynomial (σ ⊕ Unit) ℝ ≃ₐ[ℝ]
    MvPolynomial (σ ⊕ Unit) ℝ => eval 0 (f (X (Sum.inl i)))) ha
  change eval 0 (PolynomialTranslationGroupOver.actionHom
    (bchRealTranslationHom w d hwd ⟨x⟩) (X (Sum.inl i))) =
    eval 0 (polynomialShearExp (realShearEmbedding w d x) (X (Sum.inl i))) at hx
  simpa only [PolynomialTranslationGroupOver.actionHom_X_inl, map_add, eval_X,
    Pi.zero_apply, eval_C, zero_add, Function.comp_apply, id_eq, LieHom.coe_toLinearMap] using hx

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationLogCoordinatePolynomials
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
open scoped BigOperators TensorProduct

variable {U B κ : Type*} [Fintype B] [Fintype κ]

private theorem shear_sum_apply {S I : Type*} [CommRing S] {w : I → ℕ}
    (D : κ → PolynomialShearLieAlgebra w S) (P : MvPolynomial I S) :
    (∑ k, D k).val P = ∑ k, (D k).val P := by
  classical
  have h (t : Finset κ) : (∑ k ∈ t, D k).val P = ∑ k ∈ t, (D k).val P := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert k t hk ih =>
      simp only [Finset.sum_insert hk]
      change (D k).val P + (∑ k ∈ t, D k).val P = _
      rw [ih]
  exact h Finset.univ

noncomputable def translationLogPolynomialShear (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) :
    PolynomialShearLieAlgebra (shearWeight w d) (MvPolynomial U ℝ) :=
  ∑ k, f k • polynomialShearMap (MvPolynomial.C.comp (algebraMap ℚ ℝ))
    (weightedShearEmbedding w d (x k))

noncomputable def translationLogBasePolynomial (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) (i : B) :
    MvPolynomial U ℝ := ∑ k, f k * C ((x k).val.base i : ℝ)

noncomputable def translationLogPhasePolynomial (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) :
    MvPolynomial B (MvPolynomial U ℝ) :=
  ∑ k, C (f k) * MvPolynomial.map (MvPolynomial.C.comp (algebraMap ℚ ℝ))
    (x k).val.polynomial

theorem translationLogPolynomialShear_base (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) (i : B) :
    (translationLogPolynomialShear w d x f).val (X (Sum.inl i)) =
      C (translationLogBasePolynomial w d x f i) := by
  classical
  simp only [translationLogPolynomialShear, translationLogBasePolynomial,
    shear_sum_apply, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro k _
  change f k • (polynomialShearMap ((C (σ := U)).comp (algebraMap ℚ ℝ))
    (weightedShearEmbedding w d (x k))).val (X (Sum.inl i)) = _
  rw [polynomialShearMap_X]
  change f k • MvPolynomial.map ((C (σ := U)).comp (algebraMap ℚ ℝ))
    (shearDerivation (x k).val (X (Sum.inl i))) = _
  rw [shearDerivation_X_inl, map_C]
  rw [← MvPolynomial.C_mul']
  rfl

theorem translationLogPolynomialShear_phase (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) :
    (translationLogPolynomialShear w d x f).val (X (Sum.inr ())) =
      rename Sum.inl (translationLogPhasePolynomial w d x f) := by
  classical
  simp only [translationLogPolynomialShear, translationLogPhasePolynomial,
    shear_sum_apply, map_sum, map_mul, rename_C]
  apply Finset.sum_congr rfl
  intro k _
  change f k • (polynomialShearMap ((C (σ := U)).comp (algebraMap ℚ ℝ))
    (weightedShearEmbedding w d (x k))).val (X (Sum.inr ())) = _
  rw [polynomialShearMap_X]
  change f k • MvPolynomial.map ((C (σ := U)).comp (algebraMap ℚ ℝ))
    (shearDerivation (x k).val (X (Sum.inr ()))) = _
  rw [shearDerivation_X_inr, MvPolynomial.map_rename]
  exact MvPolynomial.C_mul'.symm

theorem translationLogPolynomialShear_specialize (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) (u : U → ℝ) :
    polynomialShearMap (MvPolynomial.eval u) (translationLogPolynomialShear w d x f) =
      realShearEmbedding w d (∑ k, (MvPolynomial.eval u (f k)) ⊗ₜ[ℚ] x k) := by
  classical
  have hc : (MvPolynomial.eval u).comp (C.comp (algebraMap ℚ ℝ)) = algebraMap ℚ ℝ := by
    ext r
    simp
  simp only [translationLogPolynomialShear, polynomialShearMap_sum, polynomialShearMap_smul,
    polynomialShearMap_comp, hc, map_sum, realShearEmbedding_tmul]

noncomputable def translationLogGroupPolynomial (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) :
    PolynomialTranslationGroupOver (MvPolynomial U ℝ) B :=
  translationShearCoordinates (translationLogPolynomialShear w d x f)
    (translationLogBasePolynomial w d x f) (translationLogPhasePolynomial w d x f)
    (translationLogPolynomialShear_base w d x f) (translationLogPolynomialShear_phase w d x f)

theorem translationLogGroupPolynomial_base (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) :
    (translationLogGroupPolynomial w d x f).base = translationLogBasePolynomial w d x f :=
  translationShearCoordinates_base _ _ _ _ _

theorem translationLogGroupPolynomial_specialize (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (x : κ → weightedSubalgebra w d)
    (f : κ → MvPolynomial U ℝ) (u : U → ℝ) :
    PolynomialTranslationGroupOver.map (MvPolynomial.eval u) (translationLogGroupPolynomial w d x f) =
      bchRealTranslationHom w d hwd
        ⟨∑ k, (MvPolynomial.eval u (f k)) ⊗ₜ[ℚ] x k⟩ := by
  apply PolynomialTranslationGroupOver.actionMonoidHom_injective
  rw [translationLogGroupPolynomial, translationShearCoordinates_map_action,
    bchRealTranslationHom_action, weightedShearRealGroupHom_apply]
  rw [translationLogPolynomialShear_specialize]
  rfl

noncomputable def translationLogMixedGroupPolynomial (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) :
    MvPolynomial (U ⊕ B) ℝ :=
  packTranslationPolynomial (translationLogGroupPolynomial w d x f).polynomial

theorem translationLogMixedGroupPolynomial_specialize (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (x : κ → weightedSubalgebra w d)
    (f : κ → MvPolynomial U ℝ) (u : U → ℝ) :
    aeval (Sum.elim (fun i => C (u i)) X)
      (translationLogMixedGroupPolynomial w d x f) =
      (bchRealTranslationHom w d hwd
        ⟨∑ k, (MvPolynomial.eval u (f k)) ⊗ₜ[ℚ] x k⟩).polynomial := by
  rw [translationLogMixedGroupPolynomial, packTranslationPolynomial_specialize]
  exact congrArg PolynomialTranslationGroupOver.polynomial
    (translationLogGroupPolynomial_specialize w d hwd x f u)

theorem translationLogMixedGroupPolynomial_eval (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (x : κ → weightedSubalgebra w d)
    (f : κ → MvPolynomial U ℝ) (u : U → ℝ) (a : B → ℝ) :
    eval (Sum.elim u a) (translationLogMixedGroupPolynomial w d x f) =
      eval a (bchRealTranslationHom w d hwd
        ⟨∑ k, (MvPolynomial.eval u (f k)) ⊗ₜ[ℚ] x k⟩).polynomial := by
  rw [translationLogMixedGroupPolynomial, packTranslationPolynomial_eval]
  congr 1
  exact congrArg PolynomialTranslationGroupOver.polynomial
    (translationLogGroupPolynomial_specialize w d hwd x f u)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RealProjectedPotentialGroupIdentity
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
open scoped TensorProduct

variable {σ : Type*} [Fintype σ]

omit [Fintype σ] in
private theorem continuous_pair_pullback {X B : Type*} [TopologicalSpace X]
    [TopologicalSpace B] {f : X × B → ℝ} {b : X → B}
    (hf : Continuous f) (hb : Continuous b) :
    Continuous (fun z : X × X => f (z.1, b z.2)) :=
  hf.comp (continuous_id.prodMap hb)

omit [Fintype σ] in
private theorem continuous_pair_potential_difference {X B : Type*}
    [TopologicalSpace X] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] {a b : X → B} {v : B → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hv : Continuous v) :
    Continuous (fun z : X × X => v (b z.2) - v (b z.2 - a z.1)) :=
  (hv.comp (hb.comp continuous_snd)).sub
    (hv.comp ((hb.comp continuous_snd).sub (ha.comp continuous_fst)))

omit [Fintype σ] in
theorem realification_pair_eq_of_rational
    {V Y : Type*} [AddCommGroup V] [Module ℚ V]
    [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [TopologicalSpace Y] [T2Space Y]
    (U : Submodule ℚ V)
    {f g : (ℝ ⊗[ℚ] V) × (ℝ ⊗[ℚ] V) → Y}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x y : U, f ((1 : ℝ) ⊗ₜ[ℚ] (x : V), (1 : ℝ) ⊗ₜ[ℚ] (y : V)) =
      g ((1 : ℝ) ⊗ₜ[ℚ] (x : V), (1 : ℝ) ⊗ₜ[ℚ] (y : V)))
    {x y : ℝ ⊗[ℚ] V} (hx : x ∈ U.baseChange ℝ) (hy : y ∈ U.baseChange ℝ) :
    f (x, y) = g (x, y) := by
  apply realification_submodule_eq_of_rational U
    (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id)) _ hy
  intro y
  exact realification_submodule_eq_of_rational U
    (hf.comp (continuous_id.prodMk continuous_const))
    (hg.comp (continuous_id.prodMk continuous_const)) (fun x => h x y) hx

omit [Fintype σ] in
theorem eval_real_map_at_rational (P : MvPolynomial σ ℚ) (z : σ → ℚ) :
    eval (fun i => (z i : ℝ)) (MvPolynomial.map (algebraMap ℚ ℝ) P) =
      (eval z P : ℝ) := by
  rw [eval_map]
  exact (eval₂_comp (algebraMap ℚ ℝ) z P).symm

theorem bchRealTranslationHom_rational_eval_potential
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (U : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial σ ℚ)
    (hderiv : ∀ x ∈ U, ∀ z ∈ U.toSubmodule.map
        (baseLinear.comp (weightedSubalgebra w d).subtype),
      eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial)
    (x : weightedSubalgebra w d) (hx : x ∈ U) (z : σ → ℚ)
    (hz : z ∈ U.toSubmodule.map (baseLinear.comp (weightedSubalgebra w d).subtype)) :
    eval (fun i => (z i : ℝ))
        (bchRealTranslationHom w d hwd ⟨(1 : ℝ) ⊗ₜ[ℚ] x⟩).polynomial =
      eval (fun i => (z i : ℝ)) (MvPolynomial.map (algebraMap ℚ ℝ) V) -
        eval ((fun i => (z i : ℝ)) -
          (bchRealTranslationHom w d hwd ⟨(1 : ℝ) ⊗ₜ[ℚ] x⟩).base)
          (MvPolynomial.map (algebraMap ℚ ℝ) V) := by
  have hq := polynomialExponentialCoordinate_eval_potential_on_submodule
    (U.toSubmodule.map (baseLinear.comp (weightedSubalgebra w d).subtype))
    x.val.base ⟨x, hx, rfl⟩ x.val.polynomial V (hderiv x hx) z hz
  have hr : bchRealTranslationHom w d hwd ⟨(1 : ℝ) ⊗ₜ[ℚ] x⟩ =
      PolynomialTranslationGroupOver.map (algebraMap ℚ ℝ)
        (PolynomialTranslationGroupOver.rationalEquiv
          (bchTranslationHom w d hw hwd ⟨x⟩)) :=
    bchRealTranslationHom_rational w d hw hwd ⟨x⟩
  rw [hr]
  change eval (fun i => (z i : ℝ))
    (MvPolynomial.map (algebraMap ℚ ℝ) (polynomialExponentialCoordinate x.val.base x.val.polynomial)) =
    eval (fun i => (z i : ℝ)) (MvPolynomial.map (algebraMap ℚ ℝ) V) -
      eval ((fun i => (z i : ℝ)) - (fun i => (x.val.base i : ℝ)))
        (MvPolynomial.map (algebraMap ℚ ℝ) V)
  have hzsub : ((fun i => (z i : ℝ)) - (fun i => (x.val.base i : ℝ))) =
      (fun i => ((z - x.val.base) i : ℝ)) := by
    ext i
    simp only [Pi.sub_apply, Rat.cast_sub]
  rw [hzsub, eval_real_map_at_rational, eval_real_map_at_rational, eval_real_map_at_rational]
  exact_mod_cast hq

theorem bchRealTranslationHom_eval_potential_on_real_base_image
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d)
    [TopologicalSpace (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    [T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d)]
    (U : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial σ ℚ)
    (hderiv : ∀ x ∈ U, ∀ z ∈ U.toSubmodule.map
        (baseLinear.comp (weightedSubalgebra w d).subtype),
      eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial)
    (g : (weightedFiltration w d hwd).realification.Group)
    (hg : g.coord ∈ U.toSubmodule.baseChange ℝ) (b : σ → ℝ)
    (hb : b ∈ (U.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) :
    eval b (bchRealTranslationHom w d hwd g).polynomial =
      eval b (MvPolynomial.map (algebraMap ℚ ℝ) V) -
        eval (b - (bchRealTranslationHom w d hwd g).base)
          (MvPolynomial.map (algebraMap ℚ ℝ) V) := by
  classical
  let := weightedBasisIndex_finite w d hw
  let : FiniteDimensional ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    ((weightedBasis w d hw).baseChange ℝ).finiteDimensional_of_finite
  let ℓ := baseLinear.comp (weightedSubalgebra w d).subtype
  let B := realifyCoordinateMap ℓ
  have hB : Continuous B := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ) B
  obtain ⟨y, hy, rfl⟩ := hb
  let f : (ℝ ⊗[ℚ] weightedSubalgebra w d) × (ℝ ⊗[ℚ] weightedSubalgebra w d) → ℝ :=
    fun z => eval (B z.2) (bchRealTranslationHom w d hwd ⟨z.1⟩).polynomial
  let r : (ℝ ⊗[ℚ] weightedSubalgebra w d) × (ℝ ⊗[ℚ] weightedSubalgebra w d) → ℝ :=
    fun z => eval (B z.2) (MvPolynomial.map (algebraMap ℚ ℝ) V) -
      eval (B z.2 - (bchRealTranslationHom w d hwd ⟨z.1⟩).base)
        (MvPolynomial.map (algebraMap ℚ ℝ) V)
  have hf0 := continuous_bchRealTranslationHom_polynomial_eval w d hw hd hwd
  have hf : Continuous f := continuous_pair_pullback hf0 hB
  have hr : Continuous r := continuous_pair_potential_difference
    (continuous_bchRealTranslationHom_base w d hw hd hwd) hB
    (MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap ℚ ℝ) V))
  have hrat (x y : U.toSubmodule) :
      f ((1 : ℝ) ⊗ₜ[ℚ] (x : weightedSubalgebra w d),
        (1 : ℝ) ⊗ₜ[ℚ] (y : weightedSubalgebra w d)) =
      r ((1 : ℝ) ⊗ₜ[ℚ] (x : weightedSubalgebra w d),
        (1 : ℝ) ⊗ₜ[ℚ] (y : weightedSubalgebra w d)) := by
    have hBy : B ((1 : ℝ) ⊗ₜ[ℚ] (y : weightedSubalgebra w d)) =
        (fun i => (y.val.val.base i : ℝ)) := by
      funext i
      exact (realifyCoordinateMap_tmul ℓ 1 y.val i).trans (one_mul _)
    dsimp only [f, r]
    rw [hBy]
    exact bchRealTranslationHom_rational_eval_potential w d hw hwd U V hderiv
      x.val x.property y.val.val.base ⟨y.val, y.property, rfl⟩
  exact realification_pair_eq_of_rational U.toSubmodule hf hr hrat hg hy

theorem bchRealTranslationHom_eval_potential
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hd : 0 < d)
    (hwd : ∀ i, w i ≤ d)
    (U : LieSubalgebra ℚ (weightedSubalgebra w d)) (V : MvPolynomial σ ℚ)
    (hderiv : ∀ x ∈ U, ∀ z ∈ U.toSubmodule.map
        (baseLinear.comp (weightedSubalgebra w d).subtype),
      eval z (scalarDirectionalDerivative x.val.base V) = eval z x.val.polynomial)
    (g : (weightedFiltration w d hwd).realification.Group)
    (hg : g.coord ∈ U.toSubmodule.baseChange ℝ) (b : σ → ℝ)
    (hb : b ∈ (U.toSubmodule.baseChange ℝ).map
      (realifyCoordinateMap (baseLinear.comp (weightedSubalgebra w d).subtype))) :
    eval b (bchRealTranslationHom w d hwd g).polynomial =
      eval b (MvPolynomial.map (algebraMap ℚ ℝ) V) -
        eval (b - (bchRealTranslationHom w d hwd g).base)
          (MvPolynomial.map (algebraMap ℚ ℝ) V) := by
  classical
  let := weightedBasisIndex_finite w d hw
  let : Fintype (WeightedBasisIndex w d) := Fintype.ofFinite _
  let := moduleTopology ℝ (ℝ ⊗[ℚ] weightedSubalgebra w d)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] weightedSubalgebra w d) :=
    realification_moduleTopology_t2 (weightedBasis w d hw)
  exact bchRealTranslationHom_eval_potential_on_real_base_image
    w d hw hd hwd U V hderiv g hg b hb

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TranslationLogCoordinateInputBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

theorem packTranslationPolynomial_map_C {U B R : Type*} [CommSemiring R]
    (P : MvPolynomial B R) :
    packTranslationPolynomial (U := U) (MvPolynomial.map C P) = rename Sum.inr P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, map_X, packTranslationPolynomial_X, rename_X, hP]

namespace PolynomialTranslationLie

variable {U B κ : Type*} [Fintype B] [Fintype κ]

theorem pack_translationLogPhasePolynomial (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ) :
    packTranslationPolynomial (translationLogPhasePolynomial w d x f) =
      ∑ k, rename Sum.inl (f k) *
        rename Sum.inr (MvPolynomial.map (algebraMap ℚ ℝ) (x k).val.polynomial) := by
  classical
  unfold translationLogPhasePolynomial
  simp only [map_sum, map_mul, packTranslationPolynomial_C]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [← MvPolynomial.map_map, packTranslationPolynomial_map_C]

theorem realPolynomialMass_translationLogBasePolynomial (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    {M B₀ : ℝ} (hM : 0 ≤ M) (hf : ∀ k, realPolynomialMass (f k) ≤ M)
    (hx : ∀ k i, |((x k).val.base i : ℝ)| ≤ B₀) (i : B) :
    realPolynomialMass (translationLogBasePolynomial w d x f i) ≤
      (Fintype.card κ : ℝ) * M * B₀ := by
  classical
  unfold translationLogBasePolynomial
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _k : κ, M * B₀ := by
      apply Finset.sum_le_sum
      intro k _
      apply (realPolynomialMass_mul_le _ _).trans
      rw [realPolynomialMass_C]
      exact mul_le_mul (hf k) (hx k i) (abs_nonneg _) hM
    _ = _ := by simp; ring

theorem realPolynomialMass_pack_translationLogPhasePolynomial (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    {M B₀ : ℝ} (hM : 0 ≤ M) (hf : ∀ k, realPolynomialMass (f k) ≤ M)
    (hx : ∀ k, realPolynomialMass
      (MvPolynomial.map (algebraMap ℚ ℝ) (x k).val.polynomial) ≤ B₀) :
    realPolynomialMass (packTranslationPolynomial (translationLogPhasePolynomial w d x f)) ≤
      (Fintype.card κ : ℝ) * M * B₀ := by
  classical
  rw [pack_translationLogPhasePolynomial]
  apply (realPolynomialMass_sum_le _ _).trans
  calc
    _ ≤ ∑ _k : κ, M * B₀ := by
      apply Finset.sum_le_sum
      intro k _
      exact (realPolynomialMass_mul_le _ _).trans
        (mul_le_mul ((realPolynomialMass_rename_le _ _).trans (hf k))
          ((realPolynomialMass_rename_le _ _).trans (hx k)) (realPolynomialMass_nonneg _) hM)
    _ = _ := by simp; ring

theorem weightedSubalgebra_realPolynomial_degreeOf_le (w : B → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (x : weightedSubalgebra w d) (i : B) :
    (MvPolynomial.map (algebraMap ℚ ℝ) x.val.polynomial).degreeOf i ≤ d := by
  classical
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro α hα
  have hs := MvPolynomial.support_map_subset (algebraMap ℚ ℝ) x.val.polynomial hα
  have hx := x.property.2 hs
  change Finsupp.weight w α + 1 ≤ d at hx
  have hαi := Finsupp.le_weight w (hw i).ne' α
  exact hαi.trans (by omega)

theorem degreeOf_pack_translationLogPhasePolynomial (w : B → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (x : κ → weightedSubalgebra w d)
    (f : κ → MvPolynomial U ℝ) (i : B) :
    (packTranslationPolynomial (translationLogPhasePolynomial w d x f)).degreeOf
      (Sum.inr i) ≤ d := by
  classical
  rw [pack_translationLogPhasePolynomial]
  apply (degreeOf_sum_le _ _ _).trans
  apply Finset.sup_le
  intro k _
  apply (degreeOf_mul_le _ _ _).trans
  rw [degreeOf_rename_inl_inr, zero_add,
    degreeOf_rename_of_injective Sum.inr_injective i]
  exact weightedSubalgebra_realPolynomial_degreeOf_le w d hw (x k) i

theorem realPolynomialMass_translationLogDirectionalSeries (w : B → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (x : κ → weightedSubalgebra w d)
    (f : κ → MvPolynomial U ℝ) {M B₀ : ℝ} (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hf : ∀ k, realPolynomialMass (f k) ≤ M)
    (hbase : ∀ k i, |((x k).val.base i : ℝ)| ≤ B₀)
    (hphase : ∀ k, realPolynomialMass
      (MvPolynomial.map (algebraMap ℚ ℝ) (x k).val.polynomial) ≤ B₀) :
    realPolynomialMass (translationDirectionalSeries d (translationLogBasePolynomial w d x f)
      (packTranslationPolynomial (translationLogPhasePolynomial w d x f))) ≤
      ((d : ℝ) + 1) * ((Fintype.card κ : ℝ) * M * B₀) *
        (1 + (Fintype.card B : ℝ) * d * ((Fintype.card κ : ℝ) * M * B₀)) ^ d := by
  exact realPolynomialMass_translationDirectionalSeries d _ _
    (degreeOf_pack_translationLogPhasePolynomial w d hw x f) (by positivity)
    (realPolynomialMass_translationLogBasePolynomial w d x f hM hf hbase)
    (realPolynomialMass_pack_translationLogPhasePolynomial w d x f hM hf hphase)

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationLogCoordinateWeightedDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {U B : Type*}

theorem weightedSupportLE_rename_inl (v : U → ℕ) (w : B → ℕ)
    {P : MvPolynomial U ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE v n) :
    rename (Sum.inl : U → U ⊕ B) P ∈ weightedSupportLE (Sum.elim v w) n := by
  rw [rename_eq_aeval]
  exact weightedSupportLE_aeval v (Sum.elim v w) (X ∘ Sum.inl)
    (fun i => weightedSupportLE_X (Sum.elim v w) (Sum.inl i)) hP

theorem weightedSupportLE_rename_inr (v : U → ℕ) (w : B → ℕ)
    {P : MvPolynomial B ℝ} {n : ℕ} (hP : P ∈ weightedSupportLE w n) :
    rename (Sum.inr : B → U ⊕ B) P ∈ weightedSupportLE (Sum.elim v w) n := by
  rw [rename_eq_aeval]
  exact weightedSupportLE_aeval w (Sum.elim v w) (X ∘ Sum.inr)
    (fun i => weightedSupportLE_X (Sum.elim v w) (Sum.inr i)) hP

namespace PolynomialTranslationLie

variable [Fintype B] (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    [Fintype (WeightedBasisIndex w d)]

theorem translationLogBasePolynomial_weightedBasis
    (f : WeightedBasisIndex w d → MvPolynomial U ℝ) (i : B) :
    translationLogBasePolynomial w d (weightedBasis w d hw) f i = f (Sum.inl i) := by
  classical
  unfold translationLogBasePolynomial
  rw [Finset.sum_eq_single (Sum.inl i)]
  · simp
  · intro k _ hki
    cases k with
    | inl j =>
      have hji : j ≠ i := fun h => hki (congrArg Sum.inl h)
      simp [Ne.symm hji]
    | inr α => simp
  · intro hi
    exact (hi (Finset.mem_univ _)).elim

theorem translationLogBasePolynomial_weightedSupportLE (v : U → ℕ)
    (f : WeightedBasisIndex w d → MvPolynomial U ℝ)
    (hf : ∀ k, f k ∈ weightedSupportLE v (weightedBasisGrade w d k)) (i : B) :
    translationLogBasePolynomial w d (weightedBasis w d hw) f i ∈ weightedSupportLE v (w i) := by
  rw [translationLogBasePolynomial_weightedBasis]
  exact hf (Sum.inl i)

theorem pack_translationLogPhasePolynomial_weightedSupportLE (v : U → ℕ)
    (f : WeightedBasisIndex w d → MvPolynomial U ℝ)
    (hf : ∀ k, f k ∈ weightedSupportLE v (weightedBasisGrade w d k)) :
    packTranslationPolynomial (translationLogPhasePolynomial w d (weightedBasis w d hw) f) ∈
      weightedSupportLE (Sum.elim v w) d := by
  rw [pack_translationLogPhasePolynomial]
  apply (weightedSupportLE (Sum.elim v w) d).sum_mem
  intro k _
  cases k with
  | inl i =>
    simp only [weightedBasis_inl_polynomial, map_zero, mul_zero]
    exact Submodule.zero_mem _
  | inr α =>
    simp only [weightedBasis_inr_polynomial, map_monomial, map_one]
    have hleft := weightedSupportLE_rename_inl v w (hf (Sum.inr α))
    have hright := weightedSupportLE_rename_inr v w
      (weightedSupportLE_monomial w α.val (1 : ℝ))
    have hh := weightedSupportLE_mul hleft hright
    have hsum : weightedBasisGrade w d (Sum.inr α) + Finsupp.weight w α.val = d := by
      exact Nat.sub_add_cancel α.property.le
    rwa [hsum] at hh

end PolynomialTranslationLie
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.TranslationLogCoordinateInputGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {σ U B : Type*}

theorem realPolynomialCoefficientGrid_zero (q : ℕ) :
    realPolynomialCoefficientGrid q (0 : MvPolynomial σ ℝ) := by
  apply (realPolynomialCoefficientGrid_iff q _).mpr
  simp

theorem realPolynomialCoefficientGrid_sum {ι : Type*} (s : Finset ι)
    (P : ι → MvPolynomial σ ℝ) {q : ℕ}
    (hP : ∀ i ∈ s, realPolynomialCoefficientGrid q (P i)) :
    realPolynomialCoefficientGrid q (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using realPolynomialCoefficientGrid_zero q
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact realPolynomialCoefficientGrid_add (hP i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)))

theorem realPolynomialCoefficientGrid_mul {q r : ℕ} {P Q : MvPolynomial σ ℝ}
    (hP : realPolynomialCoefficientGrid q P) (hQ : realPolynomialCoefficientGrid r Q) :
    realPolynomialCoefficientGrid (q * r) (P * Q) := by
  apply (realPolynomialCoefficientGrid_iff _ _).mpr
  have h := (integralRealPolynomialSubring σ).mul_mem
    ((realPolynomialCoefficientGrid_iff _ _).mp hP)
    ((realPolynomialCoefficientGrid_iff _ _).mp hQ)
  simpa only [Nat.cast_mul, map_mul, mul_mul_mul_comm] using h

theorem realPolynomialCoefficientGrid_pderiv (i : σ) {q : ℕ}
    {P : MvPolynomial σ ℝ} (hP : realPolynomialCoefficientGrid q P) :
    realPolynomialCoefficientGrid q (pderiv i P) := by
  obtain ⟨I, hI⟩ := (realPolynomialCoefficientGrid_iff _ _).mp hP
  apply (realPolynomialCoefficientGrid_iff _ _).mpr
  refine ⟨pderiv i I, ?_⟩
  rw [← pderiv_map, hI, pderiv_C_mul]

theorem realPolynomialCoefficientGrid_rat_smul (z : ℤ) {t r : ℕ} (ht : 0 < t)
    {P : MvPolynomial σ ℝ} (hP : realPolynomialCoefficientGrid r P) :
    realPolynomialCoefficientGrid (t * r) (((z : ℝ) / (t : ℝ)) • P) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  apply (realPolynomialCoefficientGrid_iff _ _).mpr
  have h := (integralRealPolynomialSubring σ).mul_mem
    (C_int_mem_integralRealPolynomialSubring z)
    ((realPolynomialCoefficientGrid_iff _ _).mp hP)
  have heq : C ((t * r : ℕ) : ℝ) * (((z : ℝ) / (t : ℝ)) • P) =
      C (z : ℝ) * (C (r : ℝ) * P) := by
    rw [← C_mul', ← mul_assoc, ← map_mul]
    have hs : ((t * r : ℕ) : ℝ) * ((z : ℝ) / (t : ℝ)) = (z : ℝ) * (r : ℝ) := by
      push_cast
      field_simp
    rw [hs, map_mul, mul_assoc]
  rw [heq]
  exact h

variable [Fintype B]

theorem translationDirectionalDerivative_coefficientGrid
    (b : B → MvPolynomial U ℝ) (P : MvPolynomial (U ⊕ B) ℝ)
    {q r : ℕ} (hb : ∀ i, realPolynomialCoefficientGrid q (b i))
    (hP : realPolynomialCoefficientGrid r P) :
    realPolynomialCoefficientGrid (q * r) (translationDirectionalDerivative b P) := by
  rw [translationDirectionalDerivative_apply]
  exact realPolynomialCoefficientGrid_sum Finset.univ _ fun i _ =>
    realPolynomialCoefficientGrid_mul (realPolynomialCoefficientGrid_rename Sum.inl (hb i))
      (realPolynomialCoefficientGrid_pderiv (Sum.inr i) hP)

theorem translationDirectionalDerivative_pow_coefficientGrid
    (b : B → MvPolynomial U ℝ) (P : MvPolynomial (U ⊕ B) ℝ)
    {q : ℕ} (hb : ∀ i, realPolynomialCoefficientGrid q (b i))
    (hP : realPolynomialCoefficientGrid q P) (i : ℕ) :
    realPolynomialCoefficientGrid (q ^ (i + 1)) (((translationDirectionalDerivative b) ^ i) P) := by
  induction i with
  | zero => simpa using hP
  | succ i ih =>
      simpa only [pow_succ', Module.End.mul_apply] using
        translationDirectionalDerivative_coefficientGrid b _ hb ih

theorem translationDirectionalSeries_coefficientGrid (d : ℕ)
    (b : B → MvPolynomial U ℝ) (P : MvPolynomial (U ⊕ B) ℝ)
    {q : ℕ} (hb : ∀ i, realPolynomialCoefficientGrid q (b i))
    (hP : realPolynomialCoefficientGrid q P) :
    realPolynomialCoefficientGrid (d.factorial * q ^ (d + 1))
      (translationDirectionalSeries d b P) := by
  unfold translationDirectionalSeries
  apply realPolynomialCoefficientGrid_sum
  intro i hi
  have hid : i + 1 ≤ d := Finset.mem_range.mp hi
  have hterm := realPolynomialCoefficientGrid_rat_smul ((-1 : ℤ) ^ i)
    (Nat.factorial_pos (i + 1))
    (translationDirectionalDerivative_pow_coefficientGrid b P hb hP i)
  have hdiv : (i + 1).factorial * q ^ (i + 1) ∣ d.factorial * q ^ (d + 1) :=
    Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hid) (pow_dvd_pow q (by omega))
  apply realPolynomialCoefficientGrid_mono hdiv
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using hterm

end Erdos3

end

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
open scoped BigOperators

variable {U B κ : Type*} [Fintype B] [Fintype κ]

private theorem constant_coefficientGrid {l : ℕ} {a : ℝ}
    (ha : ∃ z : ℤ, (z : ℝ) = (l : ℝ) * a) :
    realPolynomialCoefficientGrid l (C a : MvPolynomial U ℝ) := by
  obtain ⟨z, hz⟩ := ha
  apply (realPolynomialCoefficientGrid_iff _ _).mpr
  rw [← map_mul, ← hz]
  exact C_int_mem_integralRealPolynomialSubring z

theorem translationLogBasePolynomial_coefficientGrid (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    {q l : ℕ} (hf : ∀ k, realPolynomialCoefficientGrid q (f k))
    (hbase : ∀ k i, ∃ z : ℤ, (z : ℝ) = (l : ℝ) * ((x k).val.base i : ℝ))
    (i : B) :
    realPolynomialCoefficientGrid (q * l) (translationLogBasePolynomial w d x f i) := by
  unfold translationLogBasePolynomial
  exact realPolynomialCoefficientGrid_sum Finset.univ _ fun k _ =>
    realPolynomialCoefficientGrid_mul (hf k) (constant_coefficientGrid (hbase k i))

theorem pack_translationLogPhasePolynomial_coefficientGrid (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    {q l : ℕ} (hf : ∀ k, realPolynomialCoefficientGrid q (f k))
    (hphase : ∀ k, realPolynomialCoefficientGrid l
      (MvPolynomial.map (algebraMap ℚ ℝ) (x k).val.polynomial)) :
    realPolynomialCoefficientGrid (q * l)
      (packTranslationPolynomial (translationLogPhasePolynomial w d x f)) := by
  rw [pack_translationLogPhasePolynomial]
  exact realPolynomialCoefficientGrid_sum Finset.univ _ fun k _ =>
    realPolynomialCoefficientGrid_mul (realPolynomialCoefficientGrid_rename Sum.inl (hf k))
      (realPolynomialCoefficientGrid_rename Sum.inr (hphase k))

theorem translationLogDirectionalSeries_coefficientGrid (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    {q l : ℕ} (hf : ∀ k, realPolynomialCoefficientGrid q (f k))
    (hbase : ∀ k i, ∃ z : ℤ, (z : ℝ) = (l : ℝ) * ((x k).val.base i : ℝ))
    (hphase : ∀ k, realPolynomialCoefficientGrid l
      (MvPolynomial.map (algebraMap ℚ ℝ) (x k).val.polynomial)) :
    realPolynomialCoefficientGrid (d.factorial * (q * l) ^ (d + 1))
      (translationDirectionalSeries d (translationLogBasePolynomial w d x f)
        (packTranslationPolynomial (translationLogPhasePolynomial w d x f))) :=
  translationDirectionalSeries_coefficientGrid d _ _
    (translationLogBasePolynomial_coefficientGrid w d x f hf hbase)
    (pack_translationLogPhasePolynomial_coefficientGrid w d x f hf hphase)

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TranslationLogCoordinateHomogeneous
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie

open MvPolynomial
open scoped BigOperators

variable {U B : Type*} [Fintype B]

theorem translationLogBasePolynomial_weightedBasis_isWeightedHomogeneous
    (v : U → ℕ) (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    [Fintype (WeightedBasisIndex w d)]
    (f : WeightedBasisIndex w d → MvPolynomial U ℝ)
    (hf : ∀ k, (f k).IsWeightedHomogeneous v (weightedBasisGrade w d k)) (i : B) :
    (translationLogBasePolynomial w d (weightedBasis w d hw) f i).IsWeightedHomogeneous
      v (w i) := by
  rw [translationLogBasePolynomial_weightedBasis]
  exact hf (Sum.inl i)

theorem pack_translationLogPhasePolynomial_weightedBasis_isWeightedHomogeneous
    (v : U → ℕ) (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i)
    [Fintype (WeightedBasisIndex w d)]
    (f : WeightedBasisIndex w d → MvPolynomial U ℝ)
    (hf : ∀ k, (f k).IsWeightedHomogeneous v (weightedBasisGrade w d k)) :
    (packTranslationPolynomial (translationLogPhasePolynomial w d (weightedBasis w d hw) f)).IsWeightedHomogeneous
      (Sum.elim v w) d := by
  classical
  rw [pack_translationLogPhasePolynomial]
  apply (weightedHomogeneousSubmodule ℝ (Sum.elim v w) d).sum_mem
  intro k _
  cases k with
  | inl i =>
    simp only [weightedBasis_inl_polynomial, map_zero, mul_zero]
    exact isWeightedHomogeneous_zero ℝ _ _
  | inr a =>
    simp only [weightedBasis_inr_polynomial, map_monomial, map_one]
    have hleft : (rename Sum.inl (f (Sum.inr a))).IsWeightedHomogeneous (Sum.elim v w)
        (d - Finsupp.weight w a.val) := by
      rw [rename_eq_aeval]
      exact aeval_isWeightedHomogeneous v (Sum.elim v w) _
        (fun i => isWeightedHomogeneous_X ℝ (Sum.elim v w) (Sum.inl i)) (hf (Sum.inr a))
    have hright : (rename Sum.inr (monomial a.val (1 : ℝ))).IsWeightedHomogeneous
        (Sum.elim v w) (Finsupp.weight w a.val) := by
      rw [rename_eq_aeval]
      exact aeval_isWeightedHomogeneous w (Sum.elim v w) _
        (fun i => isWeightedHomogeneous_X ℝ (Sum.elim v w) (Sum.inr i))
        (isWeightedHomogeneous_monomial w a.val 1 rfl)
    simpa only [mem_weightedHomogeneousSubmodule, Nat.sub_add_cancel a.property.le]
      using hleft.mul hright

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.TranslationLogCoordinateScaling
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie
open MvPolynomial
open scoped BigOperators
variable {U B κ : Type*} [Fintype B] [Fintype κ]

theorem translationLogMixedGroupPolynomial_eq_series (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (x : κ → weightedSubalgebra w d)
    (f : κ → MvPolynomial U ℝ) :
    translationLogMixedGroupPolynomial w d x f =
      translationDirectionalSeries d (translationLogBasePolynomial w d x f)
        (packTranslationPolynomial (translationLogPhasePolynomial w d x f)) := by
  have hweights : ∀ i, shearWeight w d i ≤ d := by
    intro i
    cases i with
    | inl i => exact hwd i
    | inr i => exact le_rfl
  unfold translationLogMixedGroupPolynomial translationLogGroupPolynomial
  rw [translationShearCoordinates_polynomial_series (shearWeight w d) d hweights]
  simp only [shearWeight, translationDirectionalSeries, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_rat_smul, packTranslationPolynomial_baseDerivative_pow]
  rw [← algebraMap_smul ℝ ((-1 : ℚ) ^ k / ((k + 1).factorial : ℚ))]
  congr 1
  simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]

theorem realPolynomialMass_translationLogMixedGroupPolynomial (w : B → ℕ) (d : ℕ)
    (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    {M B₀ : ℝ} (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hf : ∀ k, realPolynomialMass (f k) ≤ M)
    (hbase : ∀ k i, |((x k).val.base i : ℝ)| ≤ B₀)
    (hphase : ∀ k, realPolynomialMass
      (MvPolynomial.map (algebraMap ℚ ℝ) (x k).val.polynomial) ≤ B₀) :
    realPolynomialMass (translationLogMixedGroupPolynomial w d x f) ≤
      ((d : ℝ) + 1) * ((Fintype.card κ : ℝ) * M * B₀) *
        (1 + (Fintype.card B : ℝ) * d * ((Fintype.card κ : ℝ) * M * B₀)) ^ d := by
  rw [translationLogMixedGroupPolynomial_eq_series w d hwd]
  exact realPolynomialMass_translationLogDirectionalSeries w d hw x f hM hB₀ hf hbase hphase

theorem translationLogMixedGroupPolynomial_coefficientGrid (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (x : κ → weightedSubalgebra w d)
    (f : κ → MvPolynomial U ℝ) {q : ℕ}
    (hb : ∀ i, realPolynomialCoefficientGrid q (translationLogBasePolynomial w d x f i))
    (hP : realPolynomialCoefficientGrid q
      (packTranslationPolynomial (translationLogPhasePolynomial w d x f))) :
    realPolynomialCoefficientGrid (d.factorial * q ^ (d + 1))
      (translationLogMixedGroupPolynomial w d x f) := by
  rw [translationLogMixedGroupPolynomial_eq_series w d hwd]
  exact translationDirectionalSeries_coefficientGrid d _ _ hb hP

theorem translationLogMixedGroupPolynomial_coefficientGrid_of_inputs
    (w : B → ℕ) (d : ℕ) (hwd : ∀ i, w i ≤ d)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    {q l : ℕ} (hf : ∀ k, realPolynomialCoefficientGrid q (f k))
    (hbase : ∀ k i, ∃ z : ℤ, (z : ℝ) = (l : ℝ) * ((x k).val.base i : ℝ))
    (hphase : ∀ k, realPolynomialCoefficientGrid l
      (MvPolynomial.map (algebraMap ℚ ℝ) (x k).val.polynomial)) :
    realPolynomialCoefficientGrid (d.factorial * (q * l) ^ (d + 1))
      (translationLogMixedGroupPolynomial w d x f) := by
  rw [translationLogMixedGroupPolynomial_eq_series w d hwd]
  exact translationLogDirectionalSeries_coefficientGrid w d x f hf hbase hphase

end Erdos3.PolynomialTranslationLie

end

section

namespace Erdos3.PolynomialTranslationLie
open MvPolynomial
open scoped BigOperators
variable {U B κ : Type*} [Fintype B] [Fintype κ]

theorem translationLogBasePolynomial_scale (w : B → ℕ) (d : ℕ)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    (H : U → ℝ) (i : B) :
    scaleMvPolynomialAxes H (translationLogBasePolynomial w d x f i) =
      translationLogBasePolynomial w d x (fun k => scaleMvPolynomialAxes H (f k)) i := by
  simp only [translationLogBasePolynomial, scaleMvPolynomialAxes_eq_aeval, map_sum,
    map_mul, aeval_C, algebraMap_eq]

theorem translationLogMixedGroupPolynomial_scale (w : B → ℕ) (d : ℕ)
    (hwd : ∀ i, w i ≤ d) (x : κ → weightedSubalgebra w d)
    (f : κ → MvPolynomial U ℝ) (H : U → ℝ) :
    scaleMvPolynomialAxes (Sum.elim H (fun _ : B => 1))
      (translationLogMixedGroupPolynomial w d x f) =
    translationLogMixedGroupPolynomial w d x (fun k => scaleMvPolynomialAxes H (f k)) := by
  apply MvPolynomial.funext
  intro z
  let u : U → ℝ := fun i => z (Sum.inl i)
  let a : B → ℝ := fun i => z (Sum.inr i)
  have hz : z = Sum.elim u a := by funext i; cases i <;> rfl
  rw [hz, scaleMvPolynomialAxes_eval]
  have he : (fun i => Sum.elim H (fun _ : B => (1 : ℝ)) i * Sum.elim u a i) =
      Sum.elim (fun i => H i * u i) a := by
    funext i
    cases i <;> simp
  rw [he, translationLogMixedGroupPolynomial_eval w d hwd,
    translationLogMixedGroupPolynomial_eval w d hwd]
  simp only [scaleMvPolynomialAxes_eval]

theorem realPolynomialMass_translationLogMixedGroupPolynomial_scale
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (x : κ → weightedSubalgebra w d) (f : κ → MvPolynomial U ℝ)
    (H : U → ℝ) {M B₀ : ℝ} (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hf : ∀ k, realPolynomialMass (scaleMvPolynomialAxes H (f k)) ≤ M)
    (hbase : ∀ k i, |((x k).val.base i : ℝ)| ≤ B₀)
    (hphase : ∀ k, realPolynomialMass
      (MvPolynomial.map (algebraMap ℚ ℝ) (x k).val.polynomial) ≤ B₀) :
    realPolynomialMass (scaleMvPolynomialAxes (Sum.elim H (fun _ : B => 1))
      (translationLogMixedGroupPolynomial w d x f)) ≤
      ((d : ℝ) + 1) * ((Fintype.card κ : ℝ) * M * B₀) *
        (1 + (Fintype.card B : ℝ) * d * ((Fintype.card κ : ℝ) * M * B₀)) ^ d := by
  rw [translationLogMixedGroupPolynomial_scale w d hwd]
  exact realPolynomialMass_translationLogMixedGroupPolynomial w d hw hwd x _
    hM hB₀ hf hbase hphase

end Erdos3.PolynomialTranslationLie

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CoefficientIntegerFloorRemainder
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

noncomputable def coefficientIntegerFloorPolynomial
    (a : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (j : Fin m) (i : J j) : MvPolynomial K ℤ :=
  integerMonomialArrayPolynomial Subtype.val
    (fun d : BoundedCoefficientExponent K (j.val + 1) =>
      ⌊(c ⟨j, d⟩).val i - mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) (a j) d i⌋)

theorem coefficientIntegerFloorPolynomial_degree
    (a : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (j : Fin m) (i : J j) :
    (coefficientIntegerFloorPolynomial U b o a c j i).totalDegree ≤ j.val + 1 :=
  integerMonomialArrayPolynomial_degree Subtype.val _ (fun d => d.property)

theorem canonicalCoefficientSample_floor_coefficient_remainder
    (a : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (hc : canonicalCoefficientSample U b hb o a = QuotientAddGroup.mk' (coefficientIntegerLattice U) c)
    (j : Fin m) (d : BoundedCoefficientExponent K (j.val + 1)) (i : J j) :
    (c ⟨j, d⟩).val i - mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) (a j) d i =
      (⌊(c ⟨j, d⟩).val i - mixedLiftCoefficient (euclideanSubspace (U j)) (b j) (o j) (a j) d i⌋ : ℤ) := by
  obtain ⟨z, hz⟩ := canonicalCoefficientSample_integer_remainder U b hb o a c hc j d i
  rw [mixedLiftCoefficient_eq, hz, Int.floor_intCast]

theorem canonicalCoefficientSample_floor_polynomial_remainder
    (a : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (hc : canonicalCoefficientSample U b hb o a = QuotientAddGroup.mk' (coefficientIntegerLattice U) c)
    (j : Fin m) (i : J j) :
    coefficientRowPolynomial U c j i =
      mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val (a j) i +
        MvPolynomial.map (Int.castRingHom ℝ) (coefficientIntegerFloorPolynomial U b o a c j i) ∧
      (coefficientIntegerFloorPolynomial U b o a c j i).totalDegree ≤ j.val + 1 := by
  refine ⟨?_, coefficientIntegerFloorPolynomial_degree U b o a c j i⟩
  rw [coefficientIntegerFloorPolynomial, integerMonomialArrayPolynomial_map]
  change (∑ d : BoundedCoefficientExponent K (j.val + 1), MvPolynomial.monomial d.val ((c ⟨j,d⟩).val i)) = _
  unfold mixedLiftPolynomial monomialArrayPolynomial
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← map_add]
  apply congrArg (MvPolynomial.monomial d.val)
  have hd := canonicalCoefficientSample_floor_coefficient_remainder U b hb o a c hc j d i
  linarith

theorem canonicalCoefficientSample_floor_integer_evaluation
    (a : CoefficientSamplerArrays (K := K) I n) (c : CoefficientArray (K := K) U)
    (hc : canonicalCoefficientSample U b hb o a = QuotientAddGroup.mk' (coefficientIntegerLattice U) c)
    (j : Fin m) (i : J j) (x : K → ℤ) :
    MvPolynomial.eval (fun v => (x v : ℝ)) (coefficientRowPolynomial U c j i) =
      mixedPolynomialPoint (euclideanSubspace (U j)) (b j) (o j) Subtype.val
        (a j).1 (a j).2 (fun v => (x v : ℝ)) i +
          (MvPolynomial.eval x (coefficientIntegerFloorPolynomial U b o a c j i) : ℝ) := by
  have h := integerPolynomial_remainder_eval _ _ _
    (canonicalCoefficientSample_floor_polynomial_remainder U b hb o a c hc j i).1 x
  rwa [mixedLiftPolynomial_eval] at h

end Erdos3.VectorPolynomial

end

end OAI
end

