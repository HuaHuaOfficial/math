import Conjectures.Erdos.ProgressionsPort.G0076
import Conjectures.Erdos.ProgressionsPort.G0077

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.AllocatedKernelScaleWithCutoff
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

noncomputable def kernelExponentEmbedding (G X : Type*) (h : ℕ) :
    BoundedIntegerExponent G h ↪ BoundedCoefficientExponent (G ⊕ X) h where
  toFun d := ⟨d.val.embDomain Function.Embedding.inl, by
    change (d.val.embDomain Function.Embedding.inl).sum (fun _ n => n) ≤ h
    rw [Finsupp.sum_embDomain]
    exact d.property⟩
  inj' := by
    intro d e hde
    exact Subtype.ext ((Finsupp.embDomain_injective Function.Embedding.inl) (congrArg Subtype.val hde))

abbrev NonkernelCoefficient (G X : Type*) (h : ℕ) :=
  UnselectedColumn (kernelExponentEmbedding G X h)

noncomputable def kernelCoefficientEquiv (G X : Type*) [Fintype G] (h : ℕ) :
    BoundedIntegerExponent G h ⊕ NonkernelCoefficient G X h ≃ BoundedCoefficientExponent (G ⊕ X) h :=
  selectedColumnEquiv (kernelExponentEmbedding G X h)

theorem kernelCoefficientEquiv_inl (G X : Type*) [Fintype G] (h : ℕ) (d : BoundedIntegerExponent G h) :
    kernelCoefficientEquiv G X h (.inl d) = kernelExponentEmbedding G X h d := rfl

theorem kernelCoefficientEquiv_inr (G X : Type*) [Fintype G] (h : ℕ) (d : NonkernelCoefficient G X h) :
    kernelCoefficientEquiv G X h (.inr d) = d.val := rfl

theorem monomialScale_kernelExponent {G X : Type*} {h : ℕ} (T : G ⊕ X → ℝ)
    (d : BoundedIntegerExponent G h) :
    monomialScale T (kernelExponentEmbedding G X h d).val =
      monomialScale (fun g => T (.inl g)) d.val :=
  Finsupp.prod_embDomain

theorem kernelExponent_eval_monomial {G X : Type*} {h : ℕ} (x : G ⊕ X → ℤ)
    (d : BoundedIntegerExponent G h) :
    MvPolynomial.eval x (MvPolynomial.monomial (kernelExponentEmbedding G X h d).val 1) =
      MvPolynomial.eval (fun g => x (.inl g)) (MvPolynomial.monomial d.val 1) := by
  change MvPolynomial.eval x (MvPolynomial.monomial (d.val.embDomain Function.Embedding.inl) 1) = _
  simp only [MvPolynomial.eval_monomial, Finsupp.prod_embDomain]
  rfl

theorem integerMappedCubeTuple_kernel {G X Z Y α : Type*}
    (input : G ⊕ X → Option α → Z ⊕ Y) (z : Z → ℤ) (y : Y → ℤ)
    {L : ℕ} (x : G → IntegerScalarCubeBox α L)
    (hfixed : ∀ g a, Sum.elim z y (input (.inl g) a) = (x g a : ℤ)) (t : Finset α) :
    (fun g => integerMappedCubeTuple input z y t (.inl g)) =
      integerAffineCube (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x) t := by
  funext g
  simp only [integerMappedCubeTuple, integerAffineCube, hfixed, scalarCubeDifferenceMatrix, sampledColumnMatrix]

theorem integerMappedJetMatrix_kernel {G X Z Y α O : Type*} [Fintype G] [DecidableEq α]
    (h : ℕ) (input : G ⊕ X → Option α → Z ⊕ Y) (z : Z → ℤ) (y : Y → ℤ)
    {L : ℕ} (x : G → IntegerScalarCubeBox α L)
    (hfixed : ∀ g a, Sum.elim z y (input (.inl g) a) = (x g a : ℤ)) (rows : O → Finset α) :
    (integerMappedJetMatrix (fun d : BoundedCoefficientExponent (G ⊕ X) h => d.val)
      input z rows y).submatrix id (kernelExponentEmbedding G X h) = scalarKernelIntegerJet x h rows := by
  ext o d
  change booleanCoefficient (fun t => MvPolynomial.eval (integerMappedCubeTuple input z y t)
      (MvPolynomial.monomial (kernelExponentEmbedding G X h d).val 1)) (rows o) =
    booleanCoefficient (fun t => MvPolynomial.eval
      (integerAffineCube (fun g => (x g none : ℤ)) (scalarCubeDifferenceMatrix x) t)
      (MvPolynomial.monomial d.val 1)) (rows o)
  apply congrArg (fun f : Finset α → ℤ => booleanCoefficient f (rows o))
  funext t
  rw [kernelExponent_eval_monomial, integerMappedCubeTuple_kernel input z y x hfixed t]

theorem integerMappedJetMatrix_kernel_split {G X Z Y α O : Type*} [Fintype G] [DecidableEq α]
    (h : ℕ) (input : G ⊕ X → Option α → Z ⊕ Y) (z : Z → ℤ) (y : Y → ℤ)
    {L : ℕ} (x : G → IntegerScalarCubeBox α L)
    (hfixed : ∀ g a, Sum.elim z y (input (.inl g) a) = (x g a : ℤ)) (rows : O → Finset α) :
    (integerMappedJetMatrix (fun d : BoundedCoefficientExponent (G ⊕ X) h => d.val)
      input z rows y).submatrix id (kernelCoefficientEquiv G X h) =
      Matrix.fromCols (scalarKernelIntegerJet x h rows)
        (integerMappedJetMatrix (fun d : NonkernelCoefficient G X h => d.val.val) input z rows y) := by
  ext o d
  cases d with
  | inl d => exact congrFun (congrFun (integerMappedJetMatrix_kernel h input z y x hfixed rows) o) d
  | inr d => rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem normalizedIntegerColumns_eq_of_instances {I J : Type*}
    [Fintype I] [instI : DecidableEq I] [Fintype J] [instJ : DecidableEq J]
    {dI : DecidableEq I} {dJ : DecidableEq J}
    {M : Matrix I J ℤ} {T : J → ℝ} {P : I → ℝ} {A : Matrix I J ℝ}
    (h : @normalizedIntegerColumns I J ‹Fintype I› dI ‹Fintype J› dJ M T P = A) :
    @normalizedIntegerColumns I J ‹Fintype I› instI ‹Fintype J› instJ M T P = A := by
  have hi : dI = instI := Subsingleton.elim _ _
  have hj : dJ = instJ := Subsingleton.elim _ _
  cases hi
  cases hj
  exact h

theorem kernelExponent_eval_real {G X : Type*} {h : ℕ} (x : G ⊕ X → ℝ)
    (d : BoundedIntegerExponent G h) :
    MvPolynomial.eval x (MvPolynomial.monomial (kernelExponentEmbedding G X h d).val 1) =
      MvPolynomial.eval (fun g => x (.inl g)) (MvPolynomial.monomial d.val 1) := by
  change MvPolynomial.eval x (MvPolynomial.monomial (d.val.embDomain Function.Embedding.inl) 1) = _
  simp only [MvPolynomial.eval_monomial, Finsupp.prod_embDomain]
  rfl

theorem normalizedMappedKernelJet_eq {G X Z Y α O : Type*}
    [Fintype G] [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
    (h : ℕ) (input : G ⊕ X → Option α → Z ⊕ Y) (z : Z → ℝ) (y : Y → ℝ)
    {L : ℕ} (x : G → IntegerScalarCubeBox α L)
    (hfixed : ∀ g a, Sum.elim z y (input (.inl g) a) = (x g a : ℝ) / L)
    (rows : O → Finset α) {H : ℝ} (hH : H ≠ 0) :
    normalizedIntegerColumns (scalarKernelIntegerJet x h rows)
        (kernelJetCoefficientScale G h L H) (fun _ => H) =
      realJetMatrix (fun d => MvPolynomial.monomial (kernelExponentEmbedding G X h d).val 1)
        (normalizedCubeTuple input z y) rows := by
  have hc (t : Finset α) : (fun g => normalizedCubeTuple input z y t (.inl g)) =
      realAffineCube (fun g => (x g none : ℝ) / L)
        (fun a g => (x g (some a) : ℝ) / L) t := by
    funext g
    simp only [normalizedCubeTuple, hfixed, Fintype.sum_option, booleanFeature,
      one_mul, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, realAffineCube]
  apply (normalizedScalarKernelJet_eq x h rows hH).trans
  funext o d
  change booleanCoefficient (fun t => MvPolynomial.eval
      (realAffineCube (fun g => (x g none : ℝ) / L) (fun a g => (x g (some a) : ℝ) / L) t)
      (MvPolynomial.monomial d.val 1)) (rows o) = _
  apply congrArg (fun f : Finset α → ℝ => booleanCoefficient f (rows o))
  funext t
  rw [kernelExponent_eval_real, hc]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory
open scoped Matrix NNReal

theorem normalizedJoinedMatrix_affineJetUnitMap {Z X K α O J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix O J ℤ) (C : Matrix O N ℤ) (s : O ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (T : N → ℝ) (hS : ∀ j, 0 < S j)
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : O → Finset α) (x : X → ℝ)
    (hC : matrixSupCLM (normalizedIntegerColumns C T (fun _ => 1)) =
      polynomialColumns (fun o n => normalizedJetColumn (e n) input z (rows o)) x)
    (c w r : J ⊕ N → ℝ) :
    normalizedIntegerColumns (Matrix.fromCols A C) (Sum.elim S T) (fun _ => 1) *ᵥ
      (fun j => c j+w j*r j) =
      affineJetUnitMap s
        (normalizedPivotEquiv (A.submatrix id s) hA (fun j => S (s j)) (fun _ => 1)
          (fun j => hS (s j)) (fun _ => zero_lt_one))
        (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
          (fun j => S j.val) (fun _ => 1))) e input z rows c w x r := by
  let v : J ⊕ N → ℝ := fun j => c j+w j*r j
  have hv : selectedSplitCoefficients s ((selectedSplitMeasurableEquiv s).symm v) = v :=
    (selectedSplitMeasurableEquiv s).apply_symm_apply v
  have hm := selectedSplitCoefficients_normalized_matrix A C s hA S T (fun _ => 1) hS
    (fun _ => zero_lt_one) ((selectedSplitMeasurableEquiv s).symm v)
  rw [hv, hC] at hm
  simpa only [v, selectedSplitMeasurableEquiv_symm_apply, splitFreeColumns_apply,
    Sum.elim_inl, Sum.elim_inr, affineJetUnitMap, add_assoc] using hm

theorem normalizedJoinedMatrix_affineDensity_law {Z X K α O J N : Type*}
    [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
    [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (A : Matrix O J ℤ) (C : Matrix O N ℤ) (s : O ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (T : N → ℝ) (hS : ∀ j, 0 < S j)
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℝ)
    (rows : O → Finset α) (x : X → ℝ)
    (hC : matrixSupCLM (normalizedIntegerColumns C T (fun _ => 1)) =
      polynomialColumns (fun o n => normalizedJetColumn (e n) input z (rows o)) x)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R) :
    (unitCoefficientSource (J ⊕ N)).map (fun r =>
      normalizedIntegerColumns (Matrix.fromCols A C) (Sum.elim S T) (fun _ => 1) *ᵥ
        (fun j => c j+w j*r j)) =
      realDensityMeasure volume
        (affineSelectedJetDensity s
          (normalizedPivotEquiv (A.submatrix id s) hA (fun j => S (s j)) (fun _ => 1)
            (fun j => hS (s j)) (fun _ => zero_lt_one))
          (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s)
            (fun j => S j.val) (fun _ => 1))) e input z rows c w x) := by
  simp_rw [normalizedJoinedMatrix_affineJetUnitMap A C s hA S T hS e input z rows x hC]
  exact affineSelectedJetDensity_unit_law s _ _ e input z rows c w hw R hsupport x

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

abbrev AllocatedNonkernelCoefficient (j : Fin m) :=
  NonkernelCoefficient G (PrincipalTupleIndex B (layerSamplerDegree I n)) (j.val+1)

noncomputable def allocatedKernelCoefficientEquiv (j : Fin m) :
    BoundedIntegerExponent G (j.val+1) ⊕ AllocatedNonkernelCoefficient (G := G) B j ≃
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) :=
  kernelCoefficientEquiv G (PrincipalTupleIndex B (layerSamplerDegree I n)) (j.val+1)

def allocatedNonkernelExponent (j : Fin m) (d : AllocatedNonkernelCoefficient (G := G) B j) :
    LayerSamplerVariables G I n B →₀ ℕ := d.val.val

omit [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)] in
theorem allocatedNonkernelExponent_degree (j : Fin m) (d : AllocatedNonkernelCoefficient (G := G) B j) :
    (allocatedNonkernelExponent B j d).sum (fun _ r => r) ≤ j.val+1 := d.val.property

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

theorem allocatedKernelCoefficientScale (j : Fin m) (i : Fin (n j))
    (d : BoundedIntegerExponent G (j.val+1)) :
    allocatedIntegerProfileScales B U basis S j i (allocatedKernelCoefficientEquiv B j (.inl d)) =
      kernelJetCoefficientScale G (j.val+1) S.value (basisAxisScale (basis j) i) d := by
  change (basisAxisScale (basis j) i : ℝ) /
      monomialScale (layerSamplerBox B U basis S)
        (kernelExponentEmbedding G (PrincipalTupleIndex B (layerSamplerDegree I n)) (j.val+1) d).val = _
  rw [monomialScale_kernelExponent]
  rfl

theorem allocatedKernelCoefficientScales_split (j : Fin m) (i : Fin (n j)) :
    allocatedIntegerProfileScales B U basis S j i ∘ allocatedKernelCoefficientEquiv B j =
      Sum.elim (kernelJetCoefficientScale G (j.val+1) S.value (basisAxisScale (basis j) i))
        (fun d => (basisAxisScale (basis j) i : ℝ) /
          monomialScale (layerSamplerBox B U basis S) (allocatedNonkernelExponent B j d)) := by
  funext d
  cases d with
  | inl d => exact allocatedKernelCoefficientScale B U basis S j i d
  | inr d => rfl

variable (j : Fin m) (i : Fin (n j)) (hσ1 : σ j ≤ 1)
variable (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i)

local notation "centers" => allocatedIntegerProfileCenters (G := G) B R j i
local notation "widths" => allocatedIntegerProfileWidths (G := G) B R σ j i
local notation "scales" => allocatedIntegerProfileScales B U basis S j i
local notation "reindex" => allocatedKernelCoefficientEquiv (G := G) B j

include hR hσ hσ1 in
theorem allocatedKernelProfile_bound (d) : |centers d|+widths d ≤ R j :=
  (allocatedProfile_term_bound (layerIntegerPrincipalSlots B j i) (constantCoefficientSlot _ _)
    (layerIntegerPrincipalSlots_not_constant B j i) (hR j) (hσ j) hσ1 d).trans (by linarith [hR j])

include hR hσ hσ1 henormous in
theorem allocatedKernelProfile_sum_pos :
    0 < coefficientWeightSum (affineProductProfile (centers ∘ reindex) (widths ∘ reindex)) (scales ∘ reindex) := by
  rw [affineCoefficientWeightSum_reindex]
  exact allocatedEnormous_profile_sum_pos B U basis hR hσ S j i hσ1 henormous

theorem allocatedKernel_image_law {O : Type*} [Fintype O]
    (A : Matrix O (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) ℤ) :
    (allocatedCoefficientAxisLaw B U basis hR hσ S ⟨j, Sum.inr i⟩).map (fun a => A *ᵥ a) =
      (coefficientImagePMF (A.submatrix id reindex) (affineProductProfile (centers ∘ reindex) (widths ∘ reindex))
        (affineProductProfile_nonneg _ _ (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)))
        (scales ∘ reindex) (fun d => allocatedIntegerProfileScales_pos B U basis S j i (reindex d))
        (affineProductProfile_zero_outside _ _
          (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)) (hR j).le
          (fun d => allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d)))
        (allocatedKernelProfile_sum_pos B U basis hR hσ S j i hσ1 henormous)).toMeasure := by
  rw [allocatedEnormous_image_law B U basis hR hσ S j i hσ1 henormous]
  have hlaw := coefficientImagePMF_affine_reindex A reindex centers widths scales
    (allocatedIntegerProfileWidths_pos B hR hσ j i) (allocatedIntegerProfileScales_pos B U basis S j i)
    (hR j).le (allocatedKernelProfile_bound B hR hσ j i hσ1)
    (allocatedEnormous_profile_sum_pos B U basis hR hσ S j i hσ1 henormous)
  exact congrArg PMF.toMeasure hlaw.symm

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)

theorem allocatedKernelJet_split {α O : Type*} [DecidableEq α]
    (x : G → IntegerScalarCubeBox α S.value)
    (u : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) grid → ℤ)
    (v : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℤ)
    (rows : O → Finset α) :
    (integerMappedJetMatrix (fun d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) => d.val)
      (partitionedPrincipalInput grid (fun g a => (g, a)))
      (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) u) rows v).submatrix id reindex =
      Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) rows)
        (integerMappedJetMatrix (allocatedNonkernelExponent B j)
          (partitionedPrincipalInput grid (fun g a => (g, a)))
          (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) u) rows v) :=
  integerMappedJetMatrix_kernel_split (j.val+1) _ _ _ x (fun _ _ => rfl) rows

theorem allocatedKernelJet_full_image {α O : Type*} [DecidableEq α]
    (x : G → IntegerScalarCubeBox α S.value)
    (u : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) grid → ℤ)
    (v : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℤ)
    (rows : O → Finset α) :
    (Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) rows)
      (integerMappedJetMatrix (allocatedNonkernelExponent B j)
        (partitionedPrincipalInput grid (fun g a => (g, a)))
        (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) u) rows v)).mulVecLin.range =
      (integerMappedJetMatrix (fun d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) => d.val)
        (partitionedPrincipalInput grid (fun g a => (g, a)))
        (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) u) rows v).mulVecLin.range := by
  rw [← allocatedKernelJet_split B U basis S j x u v rows]
  exact integerColumnEquiv_range _ reindex

theorem allocatedKernelJet_image_law {α O : Type*} [DecidableEq α] [Fintype O]
    (x : G → IntegerScalarCubeBox α S.value)
    (u : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) grid → ℤ)
    (v : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℤ)
    (rows : O → Finset α) :
    (allocatedCoefficientAxisLaw B U basis hR hσ S ⟨j, Sum.inr i⟩).map
      (fun a => integerMappedJetMatrix
        (fun d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) => d.val)
        (partitionedPrincipalInput grid (fun g a => (g, a)))
        (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) u) rows v *ᵥ a) =
      (coefficientImagePMF
        (Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) rows)
          (integerMappedJetMatrix (allocatedNonkernelExponent B j)
            (partitionedPrincipalInput grid (fun g a => (g, a)))
            (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) u) rows v))
        (affineProductProfile (centers ∘ reindex) (widths ∘ reindex))
        (affineProductProfile_nonneg _ _ (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)))
        (scales ∘ reindex) (fun d => allocatedIntegerProfileScales_pos B U basis S j i (reindex d))
        (affineProductProfile_zero_outside _ _
          (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)) (hR j).le
          (fun d => allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d)))
        (allocatedKernelProfile_sum_pos B U basis hR hσ S j i hσ1 henormous)).toMeasure := by
  have hlaw := allocatedKernel_image_law B U basis hR hσ S j i hσ1 henormous
    (integerMappedJetMatrix
      (fun d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) => d.val)
      (partitionedPrincipalInput grid (fun g a => (g, a)))
      (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) u) rows v)
  rw [allocatedKernelJet_split B U basis S j x u v rows] at hlaw
  exact hlaw

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedContinuousProfileCenters (R : Fin m → ℝ) (j : Fin m) (i : I j) :
    BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℝ :=
  coefficientProfileCenter (layerContinuousPrincipalSlots B j i)
    (principalProfileSize (R j) (layerContinuousPrincipalSlots (G := G) B j i).card)

noncomputable def allocatedContinuousProfileWidths (R σ : Fin m → ℝ) (j : Fin m) (i : I j) :
    BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℝ :=
  coefficientProfileWidth (layerContinuousPrincipalSlots B j i) (constantCoefficientSlot _ _)
    (R j/4) (principalProfileSize (R j) (layerContinuousPrincipalSlots (G := G) B j i).card)
    (tailProfileSize (R j) (σ j)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))))

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

noncomputable def allocatedContinuousProfileScales (j : Fin m) :
    BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) → ℝ :=
  fun d => 1 / monomialScale (layerSamplerBox B U basis S) d.val

theorem allocatedContinuousProfileScales_pos (j : Fin m) (d) :
    0 < allocatedContinuousProfileScales B U basis S j d :=
  one_div_pos.mpr (monomialScale_pos _
    (fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S v)) d.val)

include hR hσ in
theorem allocatedContinuousProfileWidths_pos (j : Fin m) (i : I j) (d) :
    0 < allocatedContinuousProfileWidths (G := G) B R σ j i d :=
  coefficientProfileWidth_pos _ _ (div_pos (hR j) (by norm_num))
    (principalProfileSize_pos (hR j) _) (tailProfileSize_pos (hR j) (hσ j) _) d

include hR hσ in
theorem allocatedContinuousProfile_bound (j : Fin m) (i : I j) (hσ1 : σ j ≤ 1) (d) :
    |allocatedContinuousProfileCenters (G := G) B R j i d| +
      allocatedContinuousProfileWidths B R σ j i d ≤ R j :=
  (allocatedProfile_term_bound (layerContinuousPrincipalSlots B j i) (constantCoefficientSlot _ _)
    (layerContinuousPrincipalSlots_not_constant B j i) (hR j) (hσ j) hσ1 d).trans (by linarith [hR j])

theorem allocatedLayerCenters_scale (j : Fin m) (i : I j) (d) :
    allocatedLayerCenters B U basis S j i d =
      allocatedContinuousProfileScales B U basis S j d * allocatedContinuousProfileCenters B R j i d := by
  unfold allocatedLayerCenters allocatedArrayCenters allocatedContinuousProfileScales
    allocatedContinuousProfileCenters
  ring

theorem allocatedLayerWidths_scale (j : Fin m) (i : I j) (d) :
    allocatedLayerWidths B U basis S j i d =
      allocatedContinuousProfileScales B U basis S j d * allocatedContinuousProfileWidths B R σ j i d := by
  unfold allocatedLayerWidths allocatedArrayWidths allocatedContinuousProfileScales
    allocatedContinuousProfileWidths
  ring

theorem allocatedContinuousProfileScales_split (j : Fin m) :
    allocatedContinuousProfileScales B U basis S j ∘ allocatedKernelCoefficientEquiv B j =
      Sum.elim (kernelJetCoefficientScale G (j.val+1) S.value 1)
        (fun d => 1 / monomialScale (layerSamplerBox B U basis S) (allocatedNonkernelExponent B j d)) := by
  funext d
  cases d with
  | inl d =>
    change 1 / monomialScale (layerSamplerBox B U basis S)
      (kernelExponentEmbedding G (PrincipalTupleIndex B (layerSamplerDegree I n)) (j.val+1) d).val = _
    rw [monomialScale_kernelExponent]
    rfl
  | inr d => rfl

variable (j : Fin m) (i : I j)

local notation "centers" => allocatedContinuousProfileCenters (G := G) B R j i
local notation "widths" => allocatedContinuousProfileWidths (G := G) B R σ j i
local notation "scales" => allocatedContinuousProfileScales B U basis S j
local notation "reindex" => allocatedKernelCoefficientEquiv (G := G) B j

theorem allocatedContinuous_reindexed_image_law {O : Type*} [Fintype O] [DecidableEq O]
    (A : Matrix O (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) ℤ) :
    (allocatedCoefficientAxisLaw B U basis hR hσ S ⟨j, Sum.inl i⟩).map
      (fun a => A.map (Int.cast : ℤ → ℝ) *ᵥ a) =
      (unitCoefficientSource (BoundedIntegerExponent G (j.val+1) ⊕ AllocatedNonkernelCoefficient B j)).map
        (fun r => normalizedIntegerColumns (A.submatrix id reindex) (scales ∘ reindex) (fun _ => 1) *ᵥ
          (fun d => centers (reindex d)+widths (reindex d)*r d)) := by
  change (Measure.pi (fun d => affineCoefficientMeasure
    (allocatedLayerCenters B U basis S j i d) (allocatedLayerWidths B U basis S j i d))).map _ = _
  simp_rw [allocatedLayerCenters_scale, allocatedLayerWidths_scale]
  exact affineCoefficientProduct_scaled_image reindex A centers widths scales
    (allocatedContinuousProfileWidths_pos B hR hσ j i) (allocatedContinuousProfileScales_pos B U basis S j)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

variable {α O : Type*} [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ((scalarKernelIntegerJet x (j.val+1) rows).submatrix id s).det ≠ 0)

local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))
local notation "fixedInteger" => Sum.elim
  (fun ga : G × Option α => (x (Prod.fst ga) (Prod.snd ga) : ℤ)) (principalTupleIntegers u)
local notation "fixedReal" => Sum.elim
  (fun ga : G × Option α => ((x (Prod.fst ga) (Prod.snd ga) : ℤ) : ℝ) / (S.value : ℝ))
  (principalTupleNormalized (principalAxisLength grid sides) u)
local notation "kernelScale" => kernelJetCoefficientScale G (j.val+1) (S.value : ℝ) 1

omit [Fintype α] [DecidableEq α] in
theorem allocatedPartitionedInput_normalized
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (k : LayerSamplerVariables G I n B) (a : Option α) :
    ((Sum.elim fixedInteger (principalTupleIntegers v) (input k a) : ℤ) : ℝ) /
      layerSamplerBox B U basis S k =
      Sum.elim fixedReal (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
        (input k a) := by
  have hbox : layerSamplerBox B U basis S =
      Sum.elim (fun _ : G => (S.value : ℝ)) (fun d => (sides d : ℝ)) := by
    funext k
    cases k <;> rfl
  rw [hbox]
  exact partitionedPrincipalInput_normalized grid (fun g a => (g, a))
    (fun ga : G × Option α => (x ga.1 ga.2 : ℤ))
    (fun ga : G × Option α => ((x ga.1 ga.2 : ℤ) : ℝ) / (S.value : ℝ))
    (fun _ => (S.value : ℝ)) (fun _ _ => rfl) sides u v k a

noncomputable def allocatedContinuousKernelDensity
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) :
    (O → ℝ) → ℝ :=
  affineSelectedJetDensity s
    (normalizedPivotEquiv ((scalarKernelIntegerJet x (j.val+1) rows).submatrix id s) hA
      (fun o => kernelScale (s o)) (fun _ => 1)
      (fun o => kernelJetCoefficientScale_pos G (j.val+1) (by exact_mod_cast S.positive) zero_lt_one (s o))
      (fun _ => zero_lt_one))
    (matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns (scalarKernelIntegerJet x (j.val+1) rows) s)
      (fun d => kernelScale d.val) (fun _ => 1)))
    (allocatedNonkernelExponent B j) input fixedReal rows (centers ∘ reindex) (widths ∘ reindex) y

theorem allocatedContinuousKernel_image_law (hσ1 : σ j ≤ 1)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    (allocatedCoefficientAxisLaw B U basis hR hσ S ⟨j, Sum.inl i⟩).map
      (fun a => (integerMappedJetMatrix
        (fun d : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1) => d.val)
        input fixedInteger rows (principalTupleIntegers v)).map (Int.cast : ℤ → ℝ) *ᵥ a) =
      realDensityMeasure volume
        (allocatedContinuousKernelDensity B U basis S j i x u rows s hA
          (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)) := by
  rw [allocatedContinuous_reindexed_image_law B U basis hR hσ S j i,
    allocatedKernelJet_split B U basis S j x (principalTupleIntegers u) (principalTupleIntegers v) rows,
    allocatedContinuousProfileScales_split]
  have hn := integerMappedCubeTuple_normalized input fixedInteger (principalTupleIntegers v) fixedReal
    (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v) (layerSamplerBox B U basis S)
    (allocatedPartitionedInput_normalized B U basis S x u v)
  have hc := normalizedIntegerJetColumns_eq (allocatedNonkernelExponent B j) input fixedReal rows
    (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
    (integerMappedCubeTuple input fixedInteger (principalTupleIntegers v)) (layerSamplerBox B U basis S)
    hn (H := 1) one_ne_zero
  have hlaw := normalizedJoinedMatrix_affineDensity_law (scalarKernelIntegerJet x (j.val+1) rows)
    (integerMappedJetMatrix (allocatedNonkernelExponent B j) input fixedInteger rows (principalTupleIntegers v))
    s hA kernelScale (fun d => 1 / monomialScale (layerSamplerBox B U basis S) (allocatedNonkernelExponent B j d))
    (kernelJetCoefficientScale_pos G (j.val+1) (by exact_mod_cast S.positive) zero_lt_one)
    (allocatedNonkernelExponent B j) input fixedReal rows
    (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v) hc
    (centers ∘ reindex) (widths ∘ reindex)
    (fun d => allocatedContinuousProfileWidths_pos B hR hσ j i (reindex d))
    ⟨R j, (hR j).le⟩ (fun d => allocatedContinuousProfile_bound B hR hσ j i hσ1 (reindex d))
  refine Eq.trans ?_ hlaw
  congr 1
  funext r
  apply congrArg (fun M => M *ᵥ (fun d => centers (reindex d)+widths (reindex d)*r d))
  congr 1
  exact Subsingleton.elim _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

theorem allocatedInteger_replacementScale_le {α O : Type*} [Fintype α] [Fintype O]
    (j : Fin m) (i : Fin (n j)) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hq : Fintype.card α ≤ m+1) (s : O ↪ BoundedIntegerExponent G (j.val+1))
    {b t e ε : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (he : 0 ≤ e) (hε : 0 < ε)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hfront : Real.exp (coefficientFrontLog (Fintype.card O)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))) b t e) ≤ S.value)
    (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i) :
    coefficientReplacementScale
      (J := BoundedIntegerExponent G (j.val+1) ⊕ AllocatedNonkernelCoefficient (G := G) B j)
      (s.trans Function.Embedding.inl) b t ε S.value (j.val+1) ≤ (basisAxisScale (basis j) i : ℝ) := by
  have hcard := Fintype.card_congr (allocatedKernelCoefficientEquiv (G := G) B j)
  have hf : Real.exp (coefficientFrontLog (Fintype.card O)
      (Fintype.card (BoundedIntegerExponent G (j.val+1) ⊕ AllocatedNonkernelCoefficient (G := G) B j))
      b t e) ≤ S.value := by simpa only [hcard] using hfront
  have hL : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hd := layerTailDegree_row_bound rows hinj (Nat.succ_le_of_lt j.isLt) hq
  apply (coefficientReplacementScale_le_power (s.trans Function.Embedding.inl) (j.val+1)
    hb ht he hε (zero_le_one.trans hL) hεe hf).trans
  calc
    _ ≤ (S.value : ℝ)^(layerTailDegree m+1) :=
      pow_le_pow_right₀ hL (Nat.succ_le_of_lt hd)
    _ ≤ (basisAxisScale (basis j) i : ℝ) := by exact_mod_cast henormous.le

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators Matrix Classical

noncomputable def allocatedUnitProfileWidth (R σ : ℝ) (a : ℕ) : ℝ :=
  allocatedWidthFloor R σ 1 0 a

theorem allocatedUnitProfileWidth_pos {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (a : ℕ) :
    0 < allocatedUnitProfileWidth R σ a :=
  allocatedWidthFloor_pos hR hσ zero_lt_one 0 a

theorem allocatedUnitProfileWidth_le {J : Type*} [Fintype J] (P : Finset J) (j₀ : J)
    {R σ : ℝ} (hR : 0 < R) (j : J) :
    allocatedUnitProfileWidth R σ (Fintype.card J) ≤
      coefficientProfileWidth P j₀ (R/4) (principalProfileSize R P.card)
        (tailProfileSize R σ (Fintype.card J)) j := by
  have hp : principalProfileSize R (Fintype.card J) ≤ principalProfileSize R P.card := by
    unfold principalProfileSize
    apply div_le_div_of_nonneg_left hR.le (by positivity)
    gcongr
    exact_mod_cast P.card_le_univ
  simp only [allocatedUnitProfileWidth, allocatedWidthFloor, pow_zero, div_one]
  unfold coefficientProfileWidth
  split_ifs
  · exact min_le_left _ _
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans
      (div_le_div_of_nonneg_right hp (by norm_num))
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem allocatedUnitProfileWidth_inverse_exp (a : ℕ) {R σ P : ℝ}
    (hP : 0 ≤ P) (hR : 0 < R) (hσ : 0 < σ)
    (hRP : R⁻¹ ≤ Real.exp P) (hσP : σ⁻¹ ≤ Real.exp P) (haP : (a : ℝ)+1 ≤ Real.exp P) :
    (allocatedUnitProfileWidth R σ a)⁻¹ ≤ Real.exp (4*(P+8)) := by
  let X := Real.exp (P+8)
  have hPX : Real.exp P ≤ X := Real.exp_le_exp.mpr (by linarith)
  have hX : 8 ≤ X := by dsimp [X]; linarith [Real.add_one_le_exp (P+8)]
  have hLX : ((1 : ℕ) : ℝ) ≤ X := by norm_num; linarith
  have h := allocatedWidthFloor_inverse_power_bound 1 0 0 a le_rfl hR hσ hX
    (hRP.trans hPX) (hσP.trans hPX) (haP.trans hPX) hLX
  simpa only [allocatedUnitProfileWidth, X, ← Real.exp_nat_mul, Nat.zero_add, Nat.cast_ofNat] using h

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (j : Fin m) (i : I j)

local notation "unitWidth" => allocatedUnitProfileWidth (R j) (σ j)
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))

include hR in
theorem allocatedContinuousProfileWidths_floor (d) :
    unitWidth ≤ allocatedContinuousProfileWidths (G := G) B R σ j i d :=
  allocatedUnitProfileWidth_le _ _ (hR j) d

local notation "centers" => allocatedContinuousProfileCenters (G := G) B R j i
local notation "widths" => allocatedContinuousProfileWidths (G := G) B R σ j i
local notation "reindex" => allocatedKernelCoefficientEquiv (G := G) B j
local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

variable {α O : Type*} [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ((scalarKernelIntegerJet x (j.val+1) rows).submatrix id s).det ≠ 0)

local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))
local notation "fixedReal" => Sum.elim
  (fun ga : G × Option α => ((x (Prod.fst ga) (Prod.snd ga) : ℤ) : ℝ) / (S.value : ℝ))
  (principalTupleNormalized (principalAxisLength grid sides) u)
local notation "kernelScale" => kernelJetCoefficientScale G (j.val+1) (S.value : ℝ) 1
local notation "pivot" => normalizedPivotEquiv (Matrix.submatrix (scalarKernelIntegerJet x (j.val+1) rows) id s) hA
  (fun o => kernelScale (s o)) (fun _ => 1)
  (fun o => kernelJetCoefficientScale_pos G (j.val+1)
    (Nat.cast_pos.mpr (LayerSamplerScale.positive S)) zero_lt_one (s o))
  (fun _ => zero_lt_one)
local notation "free" => matrixSupCLM (normalizedIntegerColumns
  (remainingMatrixColumns (scalarKernelIntegerJet x (j.val+1) rows) s)
  (fun d => kernelScale (Subtype.val d)) (fun _ => 1))
local notation "radius" => NNReal.mk (R j) (le_of_lt (hR j))
local notation "delta" => NNReal.mk unitWidth (le_of_lt (allocatedUnitProfileWidth_pos (hR j) (hσ j) _))

theorem allocatedPartitionedInput_frozen_bound (t) : |fixedReal t| ≤ 1 := by
  apply partitionedPrincipalInput_frozen_bound grid _ _ sides (allocatedPrincipalSides_pos B U basis S) u t
  intro ga
  have h := (norm_le_pi_norm (fun a => ((x ga.1 a : ℤ) : ℝ)/(S.value : ℝ)) ga.2).trans
    (integerScalarCubeBox_normalized_norm_le S.positive (x ga.1))
  simpa only [Real.norm_eq_abs] using h

include hR hσ in
theorem allocatedContinuousKernelDensity_measurable (hσ1 : σ j ≤ 1) :
    Measurable (Function.uncurry (allocatedContinuousKernelDensity B U basis S j i x u rows s hA)) := by
  have hw (d) := allocatedContinuousProfileWidths_pos B hR hσ j i (reindex d)
  have hb (d) := allocatedContinuousProfile_bound B hR hσ j i hσ1 (reindex d)
  exact normalizedJetDensity_measurable pivot free (allocatedNonkernelExponent B j) input fixedReal rows
    ((affineProductProfile_contDiff _ _).continuous.comp (selectedCoefficientEquiv_lipschitz s).continuous)
    (affineProductProfile_contDiff _ _).continuous
    (selectedCoefficientProfile_zero_outside s
      (affineProductProfile_zero_outside _ _ (fun d => hw (.inl d)) (hR j).le (fun d => hb (.inl d))))
    (affineProductProfile_zero_outside _ _ (fun d => hw (.inr d)) (hR j).le (fun d => hb (.inr d)))

include hR hσ in
theorem allocatedContinuousKernelDensity_probability_data (hσ1 : σ j ≤ 1)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) :
    (∀ v, 0 ≤ allocatedContinuousKernelDensity B U basis S j i x u rows s hA y v) ∧
      Integrable (allocatedContinuousKernelDensity B U basis S j i x u rows s hA y) ∧
      (∫ v, allocatedContinuousKernelDensity B U basis S j i x u rows s hA y v) = 1 :=
  affineSelectedJetDensity_probability_data s pivot free (allocatedNonkernelExponent B j) input fixedReal rows
    (centers ∘ reindex) (widths ∘ reindex)
    (fun d => allocatedContinuousProfileWidths_pos B hR hσ j i (reindex d)) radius
    (fun d => allocatedContinuousProfile_bound B hR hσ j i hσ1 (reindex d)) y

include hR hσ in
theorem allocatedContinuousKernelDensity_bounds (hσ1 : σ j ≤ 1) (v : O → ℝ) :
    (∀ y, |allocatedContinuousKernelDensity B U basis S j i x u rows s hA y v| ≤
      pivotKernelCap (UnselectedColumn s) pivot radius
        (delta⁻¹^Fintype.card (BoundedIntegerExponent G (j.val+1)))) ∧
      LipschitzOnWith
        (pivotKernelLip (UnselectedColumn s) pivot radius
          (affineProductProfileLip (BoundedIntegerExponent G (j.val+1)) delta) *
          (Fintype.card (AllocatedNonkernelCoefficient (G := G) B j) *
            polynomialBoxLip
              (Fintype.card (PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
                (α := α) (fun a => ¬grid a))) (j.val+1) (normalizedJetMass α (j.val+1))) * radius)
        (fun y => allocatedContinuousKernelDensity B U basis S j i x u rows s hA y v)
        (Metric.closedBall 0 1) := by
  have hδ : 0 < delta := allocatedUnitProfileWidth_pos (hR j) (hσ j) _
  have he := affineSelectedJetDensity_bounds s pivot free (allocatedNonkernelExponent B j)
    input fixedReal (allocatedPartitionedInput_frozen_bound B U basis S x u) rows
    (allocatedNonkernelExponent_degree B j) (centers ∘ reindex) (widths ∘ reindex)
    (fun d => allocatedContinuousProfileWidths_pos B hR hσ j i (reindex d)) hδ
    (fun d => allocatedContinuousProfileWidths_floor B hR j i (reindex (.inl d))) radius
    (fun d => allocatedContinuousProfile_bound B hR hσ j i hσ1 (reindex d)) v
  simpa only [allocatedContinuousKernelDensity, Real.norm_eq_abs] using he

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

def AllocatedTailCutoffCompatible (L d : ℕ) : Prop :=
  ∀ j (i : Fin (n j)), L ^ (layerTailDegree m + 1) < basisAxisScale (basis j) i →
    L ^ (layerTailDegree (max m d) + 1) < basisAxisScale (basis j) i

theorem allocatedTailCutoffCompatible_of_le (L d : ℕ) (hd : d ≤ m) :
    AllocatedTailCutoffCompatible U basis L d := by
  unfold AllocatedTailCutoffCompatible
  simpa only [max_eq_left hd] using
    (fun j (i : Fin (n j)) (h : L ^ (layerTailDegree m + 1) < basisAxisScale (basis j) i) => h)

theorem allocatedTailCutoffCompatible_of_moderate (L d : ℕ)
    (hmoderate : ∀ j (i : Fin (n j)), basisAxisScale (basis j) i ≤ L ^ (layerTailDegree m + 1)) :
    AllocatedTailCutoffCompatible U basis L d := by
  intro j i h
  exact False.elim (Nat.not_lt_of_ge (hmoderate j i) h)

variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

theorem allocatedInteger_replacementScale_le_withCutoff (d : ℕ) {α O : Type*} [Fintype α] [Fintype O]
    (j : Fin m) (i : Fin (n j)) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hq : Fintype.card α ≤ d+1) (s : O ↪ BoundedIntegerExponent G (j.val+1))
    {b t e ε : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (he : 0 ≤ e) (hε : 0 < ε)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hfront : Real.exp (coefficientFrontLog (Fintype.card O)
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1))) b t e) ≤ S.value)
    (henormous : S.value^(layerTailDegree (max m d)+1) < basisAxisScale (basis j) i) :
    coefficientReplacementScale
      (J := BoundedIntegerExponent G (j.val+1) ⊕ AllocatedNonkernelCoefficient (G := G) B j)
      (s.trans Function.Embedding.inl) b t ε S.value (j.val+1) ≤ (basisAxisScale (basis j) i : ℝ) := by
  have hcard := Fintype.card_congr (allocatedKernelCoefficientEquiv (G := G) B j)
  have hf : Real.exp (coefficientFrontLog (Fintype.card O)
      (Fintype.card (BoundedIntegerExponent G (j.val+1) ⊕ AllocatedNonkernelCoefficient (G := G) B j))
      b t e) ≤ S.value := by simpa only [hcard] using hfront
  have hL : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hd := layerTailDegree_row_bound rows hinj
    ((Nat.succ_le_of_lt j.isLt).trans (le_max_left m d))
    (hq.trans (Nat.succ_le_succ (le_max_right m d)))
  apply (coefficientReplacementScale_le_power (s.trans Function.Embedding.inl) (j.val+1)
    hb ht he hε (zero_le_one.trans hL) hεe hf).trans
  calc
    _ ≤ (S.value : ℝ)^(layerTailDegree (max m d)+1) :=
      pow_le_pow_right₀ hL (Nat.succ_le_of_lt hd)
    _ ≤ (basisAxisScale (basis j) i : ℝ) := by exact_mod_cast henormous.le

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialChoiceEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

theorem smoothSpatialDensityCap_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (B : ℕ) {R : ℝ} (hU : scalarSpatialInverseAllowance I B ≤ Real.exp R) :
    smoothSpatialDensityCap s B ≤ Real.exp
      ((Fintype.card (Unit ⊕ I) : ℝ)^2 + Fintype.card (Unit ⊕ I) * R +
        2 * Fintype.card (UnselectedColumn s)) := by
  have hU0 : 0 ≤ scalarSpatialInverseAllowance I B := by unfold scalarSpatialInverseAllowance; positivity
  have hfact := factorial_le_exp_sq (Fintype.card (Unit ⊕ I))
  have htwo : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  unfold smoothSpatialDensityCap
  calc
    _ ≤ Real.exp ((Fintype.card (Unit ⊕ I) : ℝ)^2) *
        (Real.exp R)^Fintype.card (Unit ⊕ I) * (Real.exp 2)^Fintype.card (UnselectedColumn s) := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem smoothSpatialDensityLip_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (B : ℕ) {R : ℝ} (hU : scalarSpatialInverseAllowance I B ≤ Real.exp R) :
    smoothSpatialDensityLip s B ≤ Real.exp
      ((Fintype.card (Unit ⊕ I) : ℝ)^2 + (Fintype.card (Unit ⊕ I) + 1) * R +
        3 * Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) + probabilityProfileLipschitz) := by
  have hcap := smoothSpatialDensityCap_le_exp s B hU
  have hn : (Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) : ℝ) ≤
      Real.exp (Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) : ℝ)]
  have hA : (probabilityProfileLipschitz : ℝ) ≤ Real.exp (probabilityProfileLipschitz : ℝ) := by
    linarith [Real.add_one_le_exp (probabilityProfileLipschitz : ℝ)]
  have hcap0 := smoothSpatialDensityCap_nonneg s B
  have hU0 : 0 ≤ scalarSpatialInverseAllowance I B := by unfold scalarSpatialInverseAllowance; positivity
  unfold smoothSpatialDensityLip
  calc
    _ ≤ Real.exp ((Fintype.card (Unit ⊕ I) : ℝ)^2 + Fintype.card (Unit ⊕ I) * R +
        2 * Fintype.card (UnselectedColumn s)) *
        (Real.exp (Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) : ℝ) *
          Real.exp (probabilityProfileLipschitz : ℝ)) * Real.exp R := by gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def spatialGridAccuracy (n j : ℕ) (τ : ℝ) : ℝ := τ/(4*5^(n*j))

theorem spatialGridAccuracy_pos (n j : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    0 < spatialGridAccuracy n j τ := by unfold spatialGridAccuracy; positivity

theorem spatialGridAccuracy_le (n j : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    spatialGridAccuracy n j τ ≤ τ/4 := by
  have hpow : (1 : ℝ) ≤ 5^(n*j) := one_le_pow₀ (by norm_num)
  unfold spatialGridAccuracy
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*5^(n*j))).mpr
  nlinarith

noncomputable def smoothSpatialPointAccuracy {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (s : I ↪ J) (M smax : ℕ) (τ : ℝ) : ℝ :=
  vectorSpatialAccuracy n
    (2+((M^smax : ℕ) : ℝ)^Fintype.card (Unit ⊕ I)*smoothSpatialDensityCap s M)
    (spatialGridAccuracy n (Fintype.card (Unit ⊕ I)) τ)

theorem smoothSpatialPointAccuracy_pos {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (s : I ↪ J) (M smax : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    0 < smoothSpatialPointAccuracy n s M smax τ := by
  have hC := smoothSpatialDensityCap_nonneg s M
  exact vectorSpatialAccuracy_pos n (by positivity) (spatialGridAccuracy_pos _ _ hτ)

noncomputable def smoothJointResolution {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (n : ℕ) (s : I ↪ J) (M L smax : ℕ) (τ : ℝ) : ℝ :=
  twoTermErrorResolution (smoothSpatialMeshThreshold I J N L)
    (smoothSpatialDiscretizationCost N s M L) (smoothSpatialPointAccuracy n s M smax τ)

noncomputable def smoothJointWidth {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (n : ℕ) (s : I ↪ J) (M smax : ℕ) (τ : ℝ) : ℝ :=
  twoTermErrorWidth (smoothSpatialDisplacementCost N s M) (smoothSpatialPointAccuracy n s M smax τ)

noncomputable def smoothJointRadius {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (s : I ↪ J) (M smax : ℕ) (τ : ℝ) : ℝ :=
  spatialSiteRadius (((M^smax : ℕ) : ℝ)^Fintype.card (Unit ⊕ I))
    (smoothSpatialDensityLip s M) (smoothSpatialPointAccuracy n s M smax τ)

theorem smoothSpatial_output_choices {A I J N U : Type*}
    [Fintype A] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (M smax : ℕ) {ℓ : ℕ} (hℓ : 0 < ℓ) {τ : ℝ} (hτ : 0 < τ)
    (L : U → ℕ) (c : A → N → ℤ) (index : A → N → U) :
    let ρ := smoothJointResolution N (Fintype.card A) s M ℓ smax τ
    let ξ := smoothJointWidth N (Fintype.card A) s M smax τ
    let W := fun a n => ((|c a n| : ℤ)+(L (index a n) : ℤ) : ℝ)
    let H := fun a => spatialOutputScale ℓ ρ ξ (W a)
    let Q := fun (_ : A) (_ : N) => ρ
    (∀ a, 0 < H a) ∧ (∀ a, 1 ≤ H a) ∧ (∀ a, ρ ≤ H a/ℓ) ∧
    (∀ a n, 0 < Q a n) ∧ (∀ a n, ρ ≤ Q a n) ∧
    ∀ a n, W a n*Q a n ≤ ξ*H a := by
  have hp := smoothSpatialPointAccuracy_pos (Fintype.card A) s M smax hτ
  obtain ⟨hρ, _, hξ, _, _⟩ := smoothSpatial_error_choices N s M ℓ hp
  let W := fun a n => ((|c a n| : ℤ)+(L (index a n) : ℤ) : ℝ)
  have hW (a) (n) : 0 ≤ W a n := by dsimp only [W]; positivity
  have hs (a) := spatialOutputScale_spec hℓ hρ hξ (W a) (hW a)
  exact ⟨fun a => (hs a).1, fun a => (hs a).2.1, fun a => (hs a).2.2.1,
    fun _ _ => hρ, fun _ _ => le_rfl, fun a n => (hs a).2.2.2 n⟩

theorem smoothSpatial_grid_tolerance {A I J N : Type*}
    [Fintype A] [Fintype I] [Fintype J] [Fintype N]
    (s : I ↪ J) (M L smax : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    {m : ℕ} (hm : m ≤ M^smax)
    (H : A → ℝ) (hH : ∀ a, 1 ≤ H a)
    (grid : Finset (A → (Unit ⊕ I) → ℤ))
    (hbox : ∀ v ∈ grid, ∀ a i, |((spatialStar (v a) i : ℤ) : ℝ)/H a| ≤ 1) :
    let ρ := smoothJointResolution N (Fintype.card A) s M L smax τ
    let ξ := smoothJointWidth N (Fintype.card A) s M smax τ
    let r := smoothJointRadius (Fintype.card A) s M smax τ
    let E := smoothSpatialError N s M L ρ ξ
    let G := (m : ℝ)^Fintype.card (Unit ⊕ I)
    let S := Fintype.card A*(E+4*G*smoothSpatialDensityLip s M*r)*
      (1+G*smoothSpatialDensityCap s M+E)^Fintype.card A
    let Δ := S/(∏ a, ∏ _i : Unit ⊕ I, H a)*grid.card
    0 < ρ ∧ smoothSpatialMeshThreshold I J N L ≤ ρ ∧
    0 < ξ ∧ ξ ≤ 1 ∧ 0 < r ∧ Δ ≤ τ/4 ∧ Δ+(1+Δ)*(τ/4) ≤ τ := by
  let ε := spatialGridAccuracy (Fintype.card A) (Fintype.card (Unit ⊕ I)) τ
  let δ := smoothSpatialPointAccuracy (Fintype.card A) s M smax τ
  let ρ := smoothJointResolution N (Fintype.card A) s M L smax τ
  let ξ := smoothJointWidth N (Fintype.card A) s M smax τ
  let r := smoothJointRadius (Fintype.card A) s M smax τ
  let E := smoothSpatialError N s M L ρ ξ
  let G := (m : ℝ)^Fintype.card (Unit ⊕ I)
  let G₀ := ((M^smax : ℕ) : ℝ)^Fintype.card (Unit ⊕ I)
  have hC := smoothSpatialDensityCap_nonneg s M
  have hK := smoothSpatialDensityLip_nonneg s M
  have hε : 0 < ε := spatialGridAccuracy_pos _ _ hτ
  have hε1 : ε ≤ 1 := (spatialGridAccuracy_le _ _ hτ.le).trans (by linarith)
  have hδ : 0 < δ := smoothSpatialPointAccuracy_pos _ s M smax hτ
  obtain ⟨hρ, hmesh, hξ, hξ1, hE⟩ := smoothSpatial_error_choices N s M L hδ
  have hG : 0 ≤ G := by positivity
  have hG₀ : 0 ≤ G₀ := by positivity
  have hGG : G ≤ G₀ := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm) _
  have hr : 0 < r := spatialSiteRadius_pos hG₀ hK hδ
  have hE0 : 0 ≤ E := smoothSpatialError_nonneg N s M L hρ.le hξ.le
  have hS : Fintype.card A*(E+4*G*smoothSpatialDensityLip s M*r)*
      (1+G*smoothSpatialDensityCap s M+E)^Fintype.card A ≤ ε := by
    calc
      _ ≤ Fintype.card A*(E+4*G₀*smoothSpatialDensityLip s M*r)*
          (1+G₀*smoothSpatialDensityCap s M+E)^Fintype.card A := by gcongr
      _ ≤ ε := vectorSpatialSiteError_le _ hG₀ hC hK hE0 hε hε1 hE
  have hΔ : (Fintype.card A*(E+4*G*smoothSpatialDensityLip s M*r)*
      (1+G*smoothSpatialDensityCap s M+E)^Fintype.card A)/
      (∏ a, ∏ _i : Unit ⊕ I, H a)*grid.card ≤ τ/4 := by
    calc
      _ ≤ 5^(Fintype.card A*Fintype.card (Unit ⊕ I))*
          (Fintype.card A*(E+4*G*smoothSpatialDensityLip s M*r)*
            (1+G*smoothSpatialDensityCap s M+E)^Fintype.card A) :=
        spatialGrid_error_le H hH grid hbox (by positivity)
      _ ≤ 5^(Fintype.card A*Fintype.card (Unit ⊕ I))*ε :=
        mul_le_mul_of_nonneg_left hS (by positivity)
      _ = τ/4 := by
        dsimp only [ε, spatialGridAccuracy]
        have hp : (5 : ℝ)^(Fintype.card A*Fintype.card (Unit ⊕ I)) ≠ 0 := by positivity
        field_simp
  refine ⟨hρ, hmesh, hξ, hξ1, hr, hΔ, ?_⟩
  have hδ1 : (Fintype.card A*(E+4*G*smoothSpatialDensityLip s M*r)*
      (1+G*smoothSpatialDensityCap s M+E)^Fintype.card A)/
      (∏ a, ∏ _i : Unit ⊕ I, H a)*grid.card ≤ 1 := by linarith
  have hh := mul_le_mul_of_nonneg_right (add_le_add (le_refl (1 : ℝ)) hδ1)
    (show 0 ≤ τ/4 by positivity)
  linarith

end Erdos3

end

section

namespace Erdos3

noncomputable def spatialDensityCapLog (j e : ℕ) (p : ℝ) : ℝ :=
  (j : ℝ)^2+j*(j+(j : ℝ)^2+p)+2*e

noncomputable def spatialDensityLipLog (j e : ℕ) (p : ℝ) : ℝ :=
  (j : ℝ)^2+(j+1)*(j+(j : ℝ)^2+p)+3*e+j+probabilityProfileLipschitz

theorem smoothSpatialDensity_log_bounds {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {M : ℕ} {p : ℝ} (hM : (M : ℝ) ≤ Real.exp p) :
    smoothSpatialDensityCap s M ≤ Real.exp
      (spatialDensityCapLog (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s)) p) ∧
    smoothSpatialDensityLip s M ≤ Real.exp
      (spatialDensityLipLog (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s)) p) := by
  have hU := scalarSpatialInverseAllowance_le_exp I hM
  have hj : (Fintype.card I+1 : ℝ) = Fintype.card (Unit ⊕ I) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Nat.cast_add, Nat.cast_one]
    ring
  rw [hj] at hU
  exact ⟨smoothSpatialDensityCap_le_exp s M hU, smoothSpatialDensityLip_le_exp s M hU⟩

theorem spatialModulusPower_le_exp (j s : ℕ) {M : ℕ} {p : ℝ}
    (hM : (M : ℝ) ≤ Real.exp p) :
    (((M^s : ℕ) : ℝ)^j) ≤ Real.exp ((j : ℝ)*s*p) := by
  push_cast
  calc
    _ ≤ ((Real.exp p)^s)^j := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      ring

theorem spatialGridAccuracy_inverse_le_exp (n j : ℕ) {τ u : ℝ}
    (hτ : 0 < τ) (hτu : τ⁻¹ ≤ Real.exp u) :
    (spatialGridAccuracy n j τ)⁻¹ ≤ Real.exp (4+5*((n : ℝ)*j)+u) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have h5 : (5 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  rw [spatialGridAccuracy, inv_div, div_eq_mul_inv]
  calc
    _ ≤ Real.exp 4*(Real.exp 5)^(n*j)*Real.exp u := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      push_cast
      congr 1
      ring

noncomputable def spatialPointLog (n j e s : ℕ) (p u : ℝ) : ℝ :=
  (n+1)*((j : ℝ)*s*p+spatialDensityCapLog j e p+7+5*((n : ℝ)*j)+u)+n+1

theorem smoothSpatialPointAccuracy_inverse_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (s : I ↪ J) (smax : ℕ) {M : ℕ} {p u τ : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hM : (M : ℝ) ≤ Real.exp p)
    (hτ : 0 < τ) (hτu : τ⁻¹ ≤ Real.exp u) :
    (smoothSpatialPointAccuracy n s M smax τ)⁻¹ ≤
      Real.exp (spatialPointLog n (Fintype.card (Unit ⊕ I))
        (Fintype.card (UnselectedColumn s)) smax p u) := by
  let j := Fintype.card (Unit ⊕ I)
  let e := Fintype.card (UnselectedColumn s)
  let G : ℝ := ((M^smax : ℕ) : ℝ)^j
  let g : ℝ := j*smax*p
  let c := spatialDensityCapLog j e p
  let P := g+c+7+5*((n : ℝ)*j)+u
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hc : 0 ≤ c := by dsimp [c, spatialDensityCapLog]; positivity
  have hG : G ≤ Real.exp g := spatialModulusPower_le_exp j smax hM
  have hC := (smoothSpatialDensity_log_bounds s hM).1
  have hC0 := smoothSpatialDensityCap_nonneg s M
  have hm : G*smoothSpatialDensityCap s M ≤ Real.exp (g+c) := by
    rw [Real.exp_add]
    exact mul_le_mul hG hC hC0 (Real.exp_pos _).le
  have hbase : 2+G*smoothSpatialDensityCap s M ≤ Real.exp P := by
    have hone : 1 ≤ Real.exp (g+c) := Real.one_le_exp_iff.mpr (by positivity)
    have hthree : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
    calc
      _ ≤ 3*Real.exp (g+c) := by linarith
      _ ≤ Real.exp 3*Real.exp (g+c) := mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
      _ = Real.exp (g+c+3) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp P := by
        apply Real.exp_le_exp.mpr
        dsimp [P]
        have hn : 0 ≤ 5*((n : ℝ)*j) := by positivity
        linarith
  have hε : (spatialGridAccuracy n j τ)⁻¹ ≤ Real.exp P := by
    apply (spatialGridAccuracy_inverse_le_exp n j hτ hτu).trans
    apply Real.exp_le_exp.mpr
    dsimp [P]
    linarith
  exact vectorSpatialAccuracy_inverse_le_exp n (by positivity)
    (spatialGridAccuracy_pos n j hτ) hbase hε

noncomputable def spatialChoiceLog (a b n v e s : ℕ) (p l u : ℝ) : ℝ :=
  spatialMeshLog a b n l+spatialDiscretizationLog (a+1) (e+n) p l+
    spatialDisplacementLog (a+1) (e+n) e n p+spatialPointLog v (a+1) e s p u

theorem spatialChoiceLog_nonneg (a b n v e s : ℕ) {p l u : ℝ}
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hu : 0 ≤ u) :
    0 ≤ spatialChoiceLog a b n v e s p l u := by
  unfold spatialChoiceLog spatialMeshLog spatialDiscretizationLog spatialDisplacementLog
    spatialPointLog spatialDensityCapLog spatialProfileLog
  positivity

theorem smoothJointResolution_width_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (N : Type*) [Fintype N] (n : ℕ) (s : I ↪ J) (smax : ℕ)
    {M L : ℕ} {p l u τ : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) (hu : 0 ≤ u)
    (hM : (M : ℝ) ≤ Real.exp p) (hL : (L : ℝ) ≤ Real.exp l)
    (hτ : 0 < τ) (hτu : τ⁻¹ ≤ Real.exp u) :
    let P := spatialChoiceLog (Fintype.card I) (Fintype.card J) (Fintype.card N)
      n (Fintype.card (UnselectedColumn s)) smax p l u
    smoothJointResolution N n s M L smax τ ≤ Real.exp (2*P+4) ∧
    (smoothJointWidth N n s M smax τ)⁻¹ ≤ Real.exp (2*P+4) := by
  let T := spatialMeshLog (Fintype.card I) (Fintype.card J) (Fintype.card N) l
  let A := spatialDiscretizationLog (Fintype.card (Unit ⊕ I))
    (Fintype.card (UnselectedColumn s ⊕ N)) p l
  let B := spatialDisplacementLog (Fintype.card (Unit ⊕ I))
    (Fintype.card (UnselectedColumn s ⊕ N)) (Fintype.card (UnselectedColumn s)) (Fintype.card N) p
  let D := spatialPointLog n (Fintype.card (Unit ⊕ I))
    (Fintype.card (UnselectedColumn s)) smax p u
  have hT : 0 ≤ T := by dsimp [T, spatialMeshLog]; positivity
  have hA : 0 ≤ A := by dsimp [A, spatialDiscretizationLog, spatialProfileLog]; positivity
  have hB : 0 ≤ B := by dsimp [B, spatialDisplacementLog, spatialProfileLog]; positivity
  have hD : 0 ≤ D := by dsimp [D, spatialPointLog, spatialDensityCapLog]; positivity
  have hP : 0 ≤ T+A+B+D := by positivity
  have ht : smoothSpatialMeshThreshold I J N L ≤ Real.exp (T+A+B+D) := by
    apply (smoothSpatialMeshThreshold_le_exp I J N hL).trans
    exact Real.exp_le_exp.mpr (by change T ≤ T+A+B+D; linarith)
  have ha : smoothSpatialDiscretizationCost N s M L ≤ Real.exp (T+A+B+D) := by
    apply (smoothSpatialDiscretizationCost_le_exp N s hp hM hL).trans
    exact Real.exp_le_exp.mpr (by change A ≤ T+A+B+D; linarith)
  have hb : smoothSpatialDisplacementCost N s M ≤ Real.exp (T+A+B+D) := by
    apply (smoothSpatialDisplacementCost_le_exp N s hp hM).trans
    exact Real.exp_le_exp.mpr (by change B ≤ T+A+B+D; linarith)
  have hd : (smoothSpatialPointAccuracy n s M smax τ)⁻¹ ≤ Real.exp (T+A+B+D) := by
    apply (smoothSpatialPointAccuracy_inverse_le_exp n s smax hp hu hM hτ hτu).trans
    exact Real.exp_le_exp.mpr (by change D ≤ T+A+B+D; linarith)
  have hh := twoTermErrorChoices_log_bounds (smoothSpatialDiscretizationCost_nonneg N s M L)
    (smoothSpatialDisplacementCost_nonneg N s M) (smoothSpatialPointAccuracy_pos n s M smax hτ)
    hP ht ha hb hd
  simpa only [smoothJointResolution, smoothJointWidth, spatialChoiceLog, T, A, B, D,
    Fintype.card_sum, Fintype.card_unit, Nat.add_comm 1] using hh

theorem smoothJointRadius_inverse_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (n : ℕ) (s : I ↪ J) (smax : ℕ) {M : ℕ} {p u τ : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hM : (M : ℝ) ≤ Real.exp p)
    (hτ : 0 < τ) (hτu : τ⁻¹ ≤ Real.exp u) :
    let j := Fintype.card (Unit ⊕ I)
    let e := Fintype.card (UnselectedColumn s)
    let P := (j : ℝ)*smax*p+spatialDensityLipLog j e p+spatialPointLog n j e smax p u
    (smoothJointRadius n s M smax τ)⁻¹ ≤ Real.exp (3*P+16) := by
  dsimp only
  let j := Fintype.card (Unit ⊕ I)
  let e := Fintype.card (UnselectedColumn s)
  let g : ℝ := j*smax*p
  let k := spatialDensityLipLog j e p
  let d := spatialPointLog n j e smax p u
  have hg : 0 ≤ g := by dsimp [g]; positivity
  have hk : 0 ≤ k := by dsimp [k, spatialDensityLipLog]; positivity
  have hd : 0 ≤ d := by dsimp [d, spatialPointLog, spatialDensityCapLog]; positivity
  have hG : (((M^smax : ℕ) : ℝ)^j) ≤ Real.exp (g+k+d) := by
    apply (spatialModulusPower_le_exp j smax hM).trans
    exact Real.exp_le_exp.mpr (by change g ≤ g+k+d; linarith)
  have hK : smoothSpatialDensityLip s M ≤ Real.exp (g+k+d) := by
    apply (smoothSpatialDensity_log_bounds s hM).2.trans
    exact Real.exp_le_exp.mpr (by change k ≤ g+k+d; linarith)
  have hD : 1/smoothSpatialPointAccuracy n s M smax τ ≤ Real.exp (g+k+d) := by
    rw [one_div]
    apply (smoothSpatialPointAccuracy_inverse_le_exp n s smax hp hu hM hτ hτu).trans
    exact Real.exp_le_exp.mpr (by change d ≤ g+k+d; linarith)
  simpa only [one_div, smoothJointRadius, g, k, d, j, e] using spatialSiteRadius_inverse_le_exp
    (by positivity : (0 : ℝ) ≤ ((M^smax : ℕ) : ℝ)^j) (smoothSpatialDensityLip_nonneg s M)
    (smoothSpatialPointAccuracy_pos n s M smax hτ) (by positivity : 0 ≤ g+k+d) hG hK hD

theorem smoothSpatialOutputScale_le_exp {I J N : Type*}
    [Fintype I] [Fintype J] [Fintype N] (n : ℕ) (s : I ↪ J) (smax : ℕ)
    {M L : ℕ} {p l u w τ : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hM : (M : ℝ) ≤ Real.exp p) (hL : (L : ℝ) ≤ Real.exp l)
    (hτ : 0 < τ) (hτu : τ⁻¹ ≤ Real.exp u)
    (W : N → ℝ) (hW0 : ∀ i, 0 ≤ W i) (hW : ∀ i, W i ≤ Real.exp w) :
    let P := spatialChoiceLog (Fintype.card I) (Fintype.card J) (Fintype.card N)
      n (Fintype.card (UnselectedColumn s)) smax p l u
    spatialOutputScale L (smoothJointResolution N n s M L smax τ)
      (smoothJointWidth N n s M smax τ) W ≤
        Real.exp (Fintype.card N+3*(l+2*P+4+w)+3) := by
  let P := spatialChoiceLog (Fintype.card I) (Fintype.card J) (Fintype.card N)
    n (Fintype.card (UnselectedColumn s)) smax p l u
  have hP : 0 ≤ P := spatialChoiceLog_nonneg _ _ _ _ _ _ hp hl hu
  obtain ⟨hρ, hξ⟩ := smoothJointResolution_width_le_exp N n s smax hp hl hu hM hL hτ hτu
  obtain ⟨hρ0, _, hξ0, _, _⟩ := smoothSpatial_error_choices N s M L
    (smoothSpatialPointAccuracy_pos n s M smax hτ)
  apply spatialOutputScale_log_bound L hρ0.le hξ0 (by positivity : 0 ≤ l+2*P+4+w) W hW0
  · intro i
    exact (hW i).trans (Real.exp_le_exp.mpr (by linarith))
  · exact hL.trans (Real.exp_le_exp.mpr (by linarith))
  · exact hρ.trans (Real.exp_le_exp.mpr (by change 2*P+4 ≤ l+2*P+4+w; linarith))
  · exact hξ.trans (Real.exp_le_exp.mpr (by change 2*P+4 ≤ l+2*P+4+w; linarith))

end Erdos3

end

section

namespace Erdos3

noncomputable def smoothVectorSpatialError {α G : Type*} [Fintype α] [Fintype G]
    (D N : Type*) [Fintype D] [Fintype N] (selection : α ↪ G)
    (M L modulus : ℕ) (ρ ξ r : ℝ) : ℝ :=
  Fintype.card D * (smoothSpatialError N selection M L ρ ξ+
    4*(modulus : ℝ)^Fintype.card (Unit ⊕ α)*smoothSpatialDensityLip selection M*r) *
    (1+(modulus : ℝ)^Fintype.card (Unit ⊕ α)*smoothSpatialDensityCap selection M+
      smoothSpatialError N selection M L ρ ξ)^Fintype.card D

theorem smoothVectorSpatialError_nonneg {α G : Type*} [Fintype α] [Fintype G]
    (D N : Type*) [Fintype D] [Fintype N] (selection : α ↪ G)
    (M L modulus : ℕ) {ρ ξ r : ℝ} (hρ : 0 ≤ ρ) (hξ : 0 ≤ ξ) (hr : 0 ≤ r) :
    0 ≤ smoothVectorSpatialError D N selection M L modulus ρ ξ r := by
  have hE := smoothSpatialError_nonneg N selection M L hρ hξ
  have hC := smoothSpatialDensityCap_nonneg selection M
  have hK := smoothSpatialDensityLip_nonneg selection M
  unfold smoothVectorSpatialError
  positivity

namespace VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {D N : Type*} [Fintype D] [Fintype N]
variable (c : D → N → ℤ) (index : D → N → PrincipalTupleIndex B (layerSamplerDegree I n))

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

noncomputable def allocatedSpatialColumns
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) : D → Matrix (Unit ⊕ α) N ℤ :=
  fun d => principalSpatialColumns (c d) (index d) (principalAxisJoin grid u v)

noncomputable def allocatedSpatialResidueColumns (modulus : ℕ)
    (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus) :
    D → Matrix (Unit ⊕ α) N (ZMod modulus) :=
  fun d => principalSpatialResidueColumns modulus (c d) (index d)
    (principalAxisResidueJoin grid u modulus r)

omit [Fintype α] [DecidableEq α] [Fintype D] [Fintype N] in
theorem allocatedSpatialColumns_residue (modulus : ℕ)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) (d : D) :
    integerResidueMatrix (allocatedSpatialColumns B U basis S u c index v d) modulus =
      allocatedSpatialResidueColumns B U basis S u c index modulus (principalResidueLabel modulus v) d :=
  principalSpatialColumns_join_residue grid u v modulus (c d) (index d)

omit [Fintype α] [DecidableEq α] [Fintype D] [Fintype N] in
theorem allocatedSpatialColumns_scaled_bound (H : D → ℝ) (Q : D → N → ℝ)
    (hQ : ∀ d j, 0 ≤ Q d j) {ξ : ℝ}
    (hwidth : ∀ d j, ((|c d j| : ℤ)+(sides (index d j) : ℤ) : ℝ)*Q d j ≤ ξ*H d)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) (d : D) (i : Unit ⊕ α) (j : N) :
    |(allocatedSpatialColumns B U basis S u c index v d i j : ℝ)| * Q d j ≤ ξ*H d :=
  principalSpatialColumns_scaled_bound (c d) (index d) (Q d) (hQ d) (hwidth d)
    (principalAxisJoin grid u v) i j

variable (x : G → IntegerScalarCubeBox α S.value) (root : G → ℤ)
variable (selection : α ↪ G)
variable (hP : (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection).det ≠ 0)
variable (H : D → ℝ) (Q : D → N → ℝ) (hH : ∀ d, 0 < H d) (hQ : ∀ d j, 0 < Q d j)

noncomputable def allocatedSpatialOutputLaw
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) : PMF (D → (Unit ⊕ α) → ℤ) :=
  smoothVectorSpatialOutputLaw root (scalarCubeDifferenceMatrix x)
    (allocatedSpatialColumns B U basis S u c index v) H S.value Q hH
    (Nat.cast_pos.mpr S.positive) hQ

variable [DecidableEq G]

noncomputable def allocatedSpatialProxy (modulus : ℕ) [NeZero modulus]
    (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus)
    (mesh : ℝ) (v : D → (Unit ⊕ α) → ℤ) : ℂ :=
  ∏ d, spatialSiteApprox
    (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
    (Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)
      (liftResidueMatrix (allocatedSpatialResidueColumns B U basis S u c index modulus r d)))
    modulus (smoothSpatialKernelDensity selection root (scalarCubeDifferenceMatrix x) hP
      (H d) S.value (hH d) (Nat.cast_pos.mpr S.positive)) (H d) 1 mesh (v d)

variable [DecidableEq N]

theorem allocatedSpatial_site_error {M : ℕ} (hM : 0 < M)
    (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hroot : ∀ j, |root j| ≤ (S.value : ℤ)) (modulus : ℕ) [NeZero modulus]
    (hp : integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection))
    {ρ ξ mesh : ℝ} (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hwidth : ∀ d j, ((|c d j| : ℤ)+(sides (index d j) : ℤ) : ℝ)*Q d j ≤ ξ*H d)
    (hρ : 0 < ρ) (hscale : ∀ d, ρ ≤ H d/S.value) (hscaleQ : ∀ d j, ρ ≤ Q d j)
    (hlarge : smoothSpatialMeshThreshold α G N S.value ≤ ρ) (hmesh : 0 < mesh)
    (y : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (v : D → (Unit ⊕ α) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ)/H d| ≤ 1) :
    ‖(((∏ d, ∏ _i : Unit ⊕ α, H d)*
        (allocatedSpatialOutputLaw B U basis S u c index x root H Q hH hQ y v).toReal : ℝ) : ℂ)-
      allocatedSpatialProxy B U basis S u c index x root selection hP H hH modulus
        (principalResidueLabel modulus y) mesh v‖ ≤
      smoothVectorSpatialError D N selection M S.value modulus ρ ξ mesh := by
  have he := smoothVectorSpatial_site_error selection x root hM S.positive hx hroot modulus hp
    (allocatedSpatialColumns B U basis S u c index y) H Q hH hQ hξ0 hξ1
    (allocatedSpatialColumns_scaled_bound B U basis S u c index H Q (fun d j => (hQ d j).le) hwidth y)
    hρ hscale hscaleQ hlarge hmesh v hv
  simpa only [allocatedSpatialOutputLaw, allocatedSpatialProxy, allocatedSpatialColumns_residue,
    smoothVectorSpatialError] using he

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem smoothJointParameters_spec {α G : Type*} [Fintype α] [Fintype G]
    (D N : Type*) [Fintype D] [Fintype N] (selection : α ↪ G)
    (M L smax : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    0 < smoothJointResolution N (Fintype.card D) selection M L smax τ ∧
    smoothSpatialMeshThreshold α G N L ≤ smoothJointResolution N (Fintype.card D) selection M L smax τ ∧
    0 < smoothJointWidth N (Fintype.card D) selection M smax τ ∧
    smoothJointWidth N (Fintype.card D) selection M smax τ ≤ 1 ∧
    0 < smoothJointRadius (Fintype.card D) selection M smax τ := by
  have hδ := smoothSpatialPointAccuracy_pos (Fintype.card D) selection M smax hτ
  obtain ⟨hρ, ht, hξ, hξ1, _⟩ := smoothSpatial_error_choices N selection M L hδ
  exact ⟨hρ, ht, hξ, hξ1, spatialSiteRadius_pos (by positivity)
    (smoothSpatialDensityLip_nonneg selection M) hδ⟩

noncomputable def spatialChosenHeightLog {α G : Type*} [Fintype α] [Fintype G]
    (D N : Type*) [Fintype D] [Fintype N] (selection : α ↪ G)
    (smax : ℕ) (P L E : ℝ) : ℝ :=
  Fintype.card N+3*(L+2*spatialChoiceLog (Fintype.card α) (Fintype.card G)
    (Fintype.card N) (Fintype.card D) (Fintype.card (UnselectedColumn selection))
    smax P L E+4+(P+L+1))+3

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

theorem allocatedPrincipalSides_le_scale (j : PrincipalTupleIndex B (layerSamplerDegree I n)) :
    allocatedPrincipalSides B U basis S j ≤ S.value :=
  layerSamplerSides_le (G := G) B U basis R S.positive (.inr j)

variable {D N : Type*} [Fintype D] [Fintype N]
variable (c : D → N → ℤ) (index : D → N → PrincipalTupleIndex B (layerSamplerDegree I n))

noncomputable def allocatedSpatialColumnWidth (d : D) (j : N) : ℝ :=
  ((|c d j| : ℤ)+(allocatedPrincipalSides B U basis S (index d j) : ℤ) : ℝ)

omit [Fintype D] [Fintype N] in
theorem allocatedSpatialColumnWidth_nonneg (d : D) (j : N) :
    0 ≤ allocatedSpatialColumnWidth B U basis S c index d j := by
  unfold allocatedSpatialColumnWidth
  positivity

omit [Fintype D] [Fintype N] in
theorem allocatedSpatialColumnWidth_le_exp {P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L)
    (hS : (S.value : ℝ) ≤ Real.exp L) (hc : ∀ d j, |(c d j : ℝ)| ≤ Real.exp P)
    (d : D) (j : N) :
    allocatedSpatialColumnWidth B U basis S c index d j ≤ Real.exp (P+L+1) := by
  have hs : (allocatedPrincipalSides B U basis S (index d j) : ℝ) ≤ Real.exp L :=
    (Nat.cast_le.mpr (allocatedPrincipalSides_le_scale B U basis S (index d j))).trans hS
  have hp' : Real.exp P ≤ Real.exp (P+L) := Real.exp_le_exp.mpr (by linarith)
  have hl' : Real.exp L ≤ Real.exp (P+L) := Real.exp_le_exp.mpr (by linarith)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  unfold allocatedSpatialColumnWidth
  push_cast
  calc
    _ ≤ Real.exp P+Real.exp L := add_le_add (hc d j) hs
    _ ≤ 2*Real.exp (P+L) := by linarith
    _ ≤ Real.exp 1*Real.exp (P+L) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable {α : Type*} [Fintype α] (selection : α ↪ G) (M : ℕ) (τ : ℝ)

noncomputable def allocatedSpatialHeight (d : D) : ℝ :=
  spatialOutputScale S.value
    (smoothJointResolution N (Fintype.card D) selection M S.value (m+1) τ)
    (smoothJointWidth N (Fintype.card D) selection M (m+1) τ)
    (allocatedSpatialColumnWidth B U basis S c index d)

local notation "H" => allocatedSpatialHeight B U basis S c index selection M τ
local notation "ρ" => smoothJointResolution N (Fintype.card D) selection M (LayerSamplerScale.value S) (m+1) τ
local notation "ξ" => smoothJointWidth N (Fintype.card D) selection M (m+1) τ

theorem allocatedSpatialHeight_spec (hτ : 0 < τ) :
    (∀ d, 0 < H d) ∧ (∀ d, 1 ≤ H d) ∧ (∀ d, ρ ≤ H d/S.value) ∧
    ∀ d j, allocatedSpatialColumnWidth B U basis S c index d j*ρ ≤ ξ*H d := by
  obtain ⟨h0, h1, hr, _, _, hw⟩ := smoothSpatial_output_choices selection M (m+1) S.positive hτ
    (allocatedPrincipalSides B U basis S) c index
  exact ⟨h0, h1, hr, hw⟩

theorem allocatedSpatialHeight_pos (hτ : 0 < τ) (d : D) : 0 < H d :=
  (allocatedSpatialHeight_spec B U basis S c index selection M τ hτ).1 d

theorem allocatedSpatialHeight_one_le (hτ : 0 < τ) (d : D) : 1 ≤ H d :=
  (allocatedSpatialHeight_spec B U basis S c index selection M τ hτ).2.1 d

theorem allocatedSpatialHeight_le_exp {P L E : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (hM : (M : ℝ) ≤ Real.exp P) (hS : (S.value : ℝ) ≤ Real.exp L)
    (hτ : 0 < τ) (hτE : τ⁻¹ ≤ Real.exp E) (hc : ∀ d j, |(c d j : ℝ)| ≤ Real.exp P)
    (d : D) : H d ≤ Real.exp (spatialChosenHeightLog D N selection (m+1) P L E) := by
  exact smoothSpatialOutputScale_le_exp (Fintype.card D) selection (m+1) hP hL hE (by positivity)
    hM hS hτ hτE (allocatedSpatialColumnWidth B U basis S c index d)
    (allocatedSpatialColumnWidth_nonneg B U basis S c index d)
    (allocatedSpatialColumnWidth_le_exp B U basis S c index hP hL hS hc d)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

def spatialProfileEnvelope {A : Type*} [Semiring A] (Z : A) : A :=
  (Z+1+1)*Z+(Z+1)^2+2*(Z+1)+(Z+Z)+Z+1

def spatialCapEnvelope {A : Type*} [Semiring A] (Z : A) : A :=
  (Z+1)^2+(Z+1)*((Z+1)+(Z+1)^2+Z)+2*Z

def spatialLipEnvelope {A : Type*} [Semiring A] (Z : A) : A :=
  (Z+1)^2+(Z+1+1)*((Z+1)+(Z+1)^2+Z)+3*Z+(Z+1)+Z

def spatialPointEnvelope {A : Type*} [Semiring A] (Z : A) : A :=
  (Z+1)*((Z+1)*Z*Z+spatialCapEnvelope Z+7+5*(Z*(Z+1))+Z)+Z+1

def spatialChoiceEnvelope {A : Type*} [Semiring A] (Z : A) : A :=
  (2+5*(1+Z+Z)+Z+Z^2+Z*Z)+
  (2*(Z+1)^2+(2*(Z+1)+4)*spatialProfileEnvelope Z+
    ((Z+1)+2*(Z+Z))*(spatialProfileEnvelope Z+4)+4+(Z+1)*Z)+
  ((Z+1)^2+(Z+1+3)*spatialProfileEnvelope Z+2*Z+Z)+spatialPointEnvelope Z

def spatialHeightEnvelope {A : Type*} [Semiring A] (Z : A) : A :=
  Z+3*(Z+2*spatialChoiceEnvelope Z+4+(Z+Z+1))+3

def spatialRadiusEnvelope {A : Type*} [Semiring A] (Z : A) : A :=
  3*((Z+1)*Z*Z+spatialLipEnvelope Z+spatialPointEnvelope Z)+16

def spatialParameterEnvelope {A : Type*} [Semiring A] (Z : A) : A :=
  spatialHeightEnvelope Z+(2*spatialChoiceEnvelope Z+4)+spatialRadiusEnvelope Z

theorem spatialEnvelopes_nonneg {Z : ℝ} (hZ : 0 ≤ Z) :
    0 ≤ spatialProfileEnvelope Z ∧ 0 ≤ spatialCapEnvelope Z ∧
    0 ≤ spatialLipEnvelope Z ∧ 0 ≤ spatialPointEnvelope Z ∧
    0 ≤ spatialChoiceEnvelope Z ∧ 0 ≤ spatialHeightEnvelope Z ∧
    0 ≤ spatialRadiusEnvelope Z := by
  simp only [spatialProfileEnvelope, spatialCapEnvelope, spatialLipEnvelope,
    spatialPointEnvelope, spatialChoiceEnvelope, spatialHeightEnvelope, spatialRadiusEnvelope]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

theorem spatialProfileLog_le_envelope {a e n : ℕ} {p Z : ℝ}
    (hp : 0 ≤ p) (hZ : 0 ≤ Z) (ha : (a : ℝ) ≤ Z) (he : (e : ℝ) ≤ Z)
    (hn : (n : ℝ) ≤ Z) (hpZ : p ≤ Z) (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Z) :
    spatialProfileLog (a+1) (e+n) p ≤ spatialProfileEnvelope Z := by
  unfold spatialProfileLog spatialProfileEnvelope
  push_cast
  gcongr

theorem spatialCapLog_le_envelope {a e : ℕ} {p Z : ℝ}
    (hp : 0 ≤ p) (hZ : 0 ≤ Z) (ha : (a : ℝ) ≤ Z) (he : (e : ℝ) ≤ Z) (hpZ : p ≤ Z) :
    spatialDensityCapLog (a+1) e p ≤ spatialCapEnvelope Z := by
  unfold spatialDensityCapLog spatialCapEnvelope
  push_cast
  gcongr

theorem spatialLipLog_le_envelope {a e : ℕ} {p Z : ℝ}
    (hp : 0 ≤ p) (hZ : 0 ≤ Z) (ha : (a : ℝ) ≤ Z) (he : (e : ℝ) ≤ Z)
    (hpZ : p ≤ Z) (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Z) :
    spatialDensityLipLog (a+1) e p ≤ spatialLipEnvelope Z := by
  unfold spatialDensityLipLog spatialLipEnvelope
  push_cast
  gcongr

theorem spatialPointLog_le_envelope {v a e s : ℕ} {p u Z : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hZ : 0 ≤ Z)
    (hv : (v : ℝ) ≤ Z) (ha : (a : ℝ) ≤ Z) (he : (e : ℝ) ≤ Z) (hs : (s : ℝ) ≤ Z)
    (hpZ : p ≤ Z) (huZ : u ≤ Z) :
    spatialPointLog v (a+1) e s p u ≤ spatialPointEnvelope Z := by
  have hcap := spatialCapLog_le_envelope hp hZ ha he hpZ
  have hc0 : 0 ≤ spatialDensityCapLog (a+1) e p := by unfold spatialDensityCapLog; positivity
  have he0 := (spatialEnvelopes_nonneg hZ).2.1
  unfold spatialPointLog spatialPointEnvelope
  push_cast
  gcongr

theorem spatialChoiceLog_le_envelope {a b n v e s : ℕ} {p l u Z : ℝ}
    (hp : 0 ≤ p) (hl : 0 ≤ l) (hu : 0 ≤ u) (hZ : 0 ≤ Z)
    (ha : (a : ℝ) ≤ Z) (hb : (b : ℝ) ≤ Z) (hn : (n : ℝ) ≤ Z)
    (hv : (v : ℝ) ≤ Z) (he : (e : ℝ) ≤ Z) (hs : (s : ℝ) ≤ Z)
    (hpZ : p ≤ Z) (hlZ : l ≤ Z) (huZ : u ≤ Z)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Z) :
    spatialChoiceLog a b n v e s p l u ≤ spatialChoiceEnvelope Z := by
  have hf := spatialProfileLog_le_envelope hp hZ ha he hn hpZ hprofile
  have hf0 := spatialProfileLog_nonneg (a+1) (e+n) hp
  have he0 := (spatialEnvelopes_nonneg hZ).1
  have ht := spatialPointLog_le_envelope hp hu hZ hv ha he hs hpZ huZ
  unfold spatialChoiceLog spatialChoiceEnvelope spatialMeshLog
    spatialDiscretizationLog spatialDisplacementLog
  push_cast
  gcongr

theorem spatialChosenHeightLog_le_envelope {α G D N : Type*}
    [Fintype α] [Fintype G] [Fintype D] [Fintype N] (selection : α ↪ G)
    {s : ℕ} {p l u Z : ℝ} (hp : 0 ≤ p) (hl : 0 ≤ l) (hu : 0 ≤ u) (hZ : 0 ≤ Z)
    (ha : (Fintype.card α : ℝ) ≤ Z) (hg : (Fintype.card G : ℝ) ≤ Z)
    (hn : (Fintype.card N : ℝ) ≤ Z) (hd : (Fintype.card D : ℝ) ≤ Z)
    (he : (Fintype.card (UnselectedColumn selection) : ℝ) ≤ Z) (hs : (s : ℝ) ≤ Z)
    (hpZ : p ≤ Z) (hlZ : l ≤ Z) (huZ : u ≤ Z)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Z) :
    spatialChosenHeightLog D N selection s p l u ≤ spatialHeightEnvelope Z := by
  have hc := spatialChoiceLog_le_envelope hp hl hu hZ ha hg hn hd he hs hpZ hlZ huZ hprofile
  have hc0 := spatialChoiceLog_nonneg (Fintype.card α) (Fintype.card G) (Fintype.card N)
    (Fintype.card D) (Fintype.card (UnselectedColumn selection)) s hp hl hu
  have he0 := (spatialEnvelopes_nonneg hZ).2.2.2.2.1
  unfold spatialChosenHeightLog spatialHeightEnvelope
  gcongr

theorem spatialRadiusLog_le_envelope {v a e s : ℕ} {p u Z : ℝ}
    (hp : 0 ≤ p) (hu : 0 ≤ u) (hZ : 0 ≤ Z)
    (hv : (v : ℝ) ≤ Z) (ha : (a : ℝ) ≤ Z) (he : (e : ℝ) ≤ Z) (hs : (s : ℝ) ≤ Z)
    (hpZ : p ≤ Z) (huZ : u ≤ Z) (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Z) :
    3*((a+1 : ℕ)*s*p+spatialDensityLipLog (a+1) e p+spatialPointLog v (a+1) e s p u)+16 ≤
      spatialRadiusEnvelope Z := by
  have hL := spatialLipLog_le_envelope hp hZ ha he hpZ hprofile
  have hT := spatialPointLog_le_envelope hp hu hZ hv ha he hs hpZ huZ
  unfold spatialRadiusEnvelope
  push_cast
  gcongr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedIntegerKernelComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))
local notation "fixedInteger" => Sum.elim
  (fun ga : G × Option α => (x (Prod.fst ga) (Prod.snd ga) : ℤ)) (principalTupleIntegers u)

noncomputable def allocatedPartitionedJetMatrix (j : Fin m) :
    Matrix (O j) (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) ℤ :=
  integerMappedJetMatrix Subtype.val input fixedInteger (rows j) (principalTupleIntegers v)

noncomputable def allocatedIntegerKernelPMF (j : Fin m) (i : Fin (n j)) (hσ1 : σ j ≤ 1)
    (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i) : PMF (O j → ℤ) :=
  (allocatedEnormousProfilePMF B U basis hR hσ S j i hσ1 henormous).map
    (fun a => allocatedPartitionedJetMatrix B U basis S x u v rows j *ᵥ a)

theorem allocatedIntegerKernelPMF_law [∀ j, Fintype (O j)]
    (j : Fin m) (i : Fin (n j)) (hσ1 : σ j ≤ 1)
    (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i) :
    (allocatedCoefficientAxisLaw B U basis hR hσ S ⟨j, Sum.inr i⟩).map
      (fun a => allocatedPartitionedJetMatrix B U basis S x u v rows j *ᵥ a) =
      (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i hσ1 henormous).toMeasure :=
  allocatedEnormous_image_law B U basis hR hσ S j i hσ1 henormous
    (allocatedPartitionedJetMatrix B U basis S x u v rows j)

variable (j : Fin m) (i : Fin (n j)) (hσ1 : σ j ≤ 1)
variable (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i)

local notation "centers" => allocatedIntegerProfileCenters (G := G) B R j i
local notation "widths" => allocatedIntegerProfileWidths (G := G) B R σ j i
local notation "scales" => allocatedIntegerProfileScales B U basis S j i
local notation "reindex" => allocatedKernelCoefficientEquiv (G := G) B j

theorem allocatedIntegerKernelPMF_reindexed :
    allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i hσ1 henormous =
      coefficientImagePMF
        (Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) (rows j))
          (integerMappedJetMatrix (allocatedNonkernelExponent B j) input fixedInteger (rows j)
            (principalTupleIntegers v)))
        (affineProductProfile (centers ∘ reindex) (widths ∘ reindex))
        (affineProductProfile_nonneg _ _ (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)))
        (scales ∘ reindex) (fun d => allocatedIntegerProfileScales_pos B U basis S j i (reindex d))
        (affineProductProfile_zero_outside _ _
          (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)) (hR j).le
          (fun d => allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d)))
        (allocatedKernelProfile_sum_pos B U basis hR hσ S j i hσ1 henormous) := by
  have he := coefficientImagePMF_affine_reindex (allocatedPartitionedJetMatrix B U basis S x u v rows j)
    reindex centers widths scales (allocatedIntegerProfileWidths_pos B hR hσ j i)
    (allocatedIntegerProfileScales_pos B U basis S j i) (hR j).le
    (allocatedKernelProfile_bound B hR hσ j i hσ1)
    (allocatedEnormous_profile_sum_pos B U basis hR hσ S j i hσ1 henormous)
  change coefficientImagePMF ((integerMappedJetMatrix _ _ _ _ _).submatrix id reindex) _ _ _ _ _ _ = _ at he
  rw [allocatedKernelJet_split B U basis S j x (principalTupleIntegers u) (principalTupleIntegers v) (rows j)] at he
  exact he.symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (j : Fin m) (i : Fin (n j))

local notation "unitWidth" => allocatedUnitProfileWidth (R j) (σ j)
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))

include hR in
theorem allocatedIntegerProfileWidths_floor (d) :
    unitWidth ≤ allocatedIntegerProfileWidths (G := G) B R σ j i d :=
  allocatedUnitProfileWidth_le _ _ (hR j) d

local notation "centers" => allocatedIntegerProfileCenters (G := G) B R j i
local notation "widths" => allocatedIntegerProfileWidths (G := G) B R σ j i
local notation "reindex" => allocatedKernelCoefficientEquiv (G := G) B j
local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

variable {α O : Type*} [Fintype α] [DecidableEq α] [Fintype O] [DecidableEq O]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ((scalarKernelIntegerJet x (j.val+1) rows).submatrix id s).det ≠ 0)

local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))
local notation "fixedReal" => Sum.elim
  (fun ga : G × Option α => ((x (Prod.fst ga) (Prod.snd ga) : ℤ) : ℝ) / (S.value : ℝ))
  (principalTupleNormalized (principalAxisLength grid sides) u)
local notation "height" => (basisAxisScale (basis j) i : ℝ)
local notation "heightPos" => Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
local notation "kernelScale" => kernelJetCoefficientScale G (j.val+1) (S.value : ℝ) height
local notation "pivot" => normalizedPivotEquiv (Matrix.submatrix (scalarKernelIntegerJet x (j.val+1) rows) id s) hA
  (fun o => kernelScale (s o)) (fun _ => height)
  (fun o => kernelJetCoefficientScale_pos G (j.val+1)
    (Nat.cast_pos.mpr (LayerSamplerScale.positive S)) heightPos (s o))
  (fun _ => heightPos)
local notation "free" => matrixSupCLM (normalizedIntegerColumns
  (remainingMatrixColumns (scalarKernelIntegerJet x (j.val+1) rows) s)
  (fun d => kernelScale (Subtype.val d)) (fun _ => height))
local notation "radius" => NNReal.mk (R j) (le_of_lt (hR j))
local notation "delta" => NNReal.mk unitWidth (le_of_lt (allocatedUnitProfileWidth_pos (hR j) (hσ j) _))

noncomputable def allocatedIntegerKernelDensity
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) :
    (O → ℝ) → ℝ :=
  affineSelectedJetDensity s pivot free (allocatedNonkernelExponent B j) input fixedReal rows
    (centers ∘ reindex) (widths ∘ reindex) y

include hR hσ in
theorem allocatedIntegerKernelDensity_measurable (hσ1 : σ j ≤ 1) :
    Measurable (Function.uncurry (allocatedIntegerKernelDensity B U basis S j i x u rows s hA)) := by
  have hw (d) := allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)
  have hb (d) := allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d)
  exact normalizedJetDensity_measurable pivot free (allocatedNonkernelExponent B j) input fixedReal rows
    ((affineProductProfile_contDiff _ _).continuous.comp (selectedCoefficientEquiv_lipschitz s).continuous)
    (affineProductProfile_contDiff _ _).continuous
    (selectedCoefficientProfile_zero_outside s
      (affineProductProfile_zero_outside _ _ (fun d => hw (.inl d)) (hR j).le (fun d => hb (.inl d))))
    (affineProductProfile_zero_outside _ _ (fun d => hw (.inr d)) (hR j).le (fun d => hb (.inr d)))

include hR hσ in
theorem allocatedIntegerKernelDensity_probability_data (hσ1 : σ j ≤ 1)
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) :
    (∀ z, 0 ≤ allocatedIntegerKernelDensity B U basis S j i x u rows s hA y z) ∧
      Integrable (allocatedIntegerKernelDensity B U basis S j i x u rows s hA y) ∧
      (∫ z, allocatedIntegerKernelDensity B U basis S j i x u rows s hA y z) = 1 :=
  affineSelectedJetDensity_probability_data s pivot free (allocatedNonkernelExponent B j) input fixedReal rows
    (centers ∘ reindex) (widths ∘ reindex)
    (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)) radius
    (fun d => allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d)) y

include hR hσ in
theorem allocatedIntegerKernelDensity_bounds (hσ1 : σ j ≤ 1) (z : O → ℝ) :
    (∀ y, |allocatedIntegerKernelDensity B U basis S j i x u rows s hA y z| ≤
      pivotKernelCap (UnselectedColumn s) pivot radius
        (delta⁻¹^Fintype.card (BoundedIntegerExponent G (j.val+1)))) ∧
      LipschitzOnWith
        (pivotKernelLip (UnselectedColumn s) pivot radius
          (affineProductProfileLip (BoundedIntegerExponent G (j.val+1)) delta) *
          (Fintype.card (AllocatedNonkernelCoefficient (G := G) B j) *
            polynomialBoxLip
              (Fintype.card (PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
                (α := α) (fun a => ¬grid a))) (j.val+1) (normalizedJetMass α (j.val+1))) * radius)
        (fun y => allocatedIntegerKernelDensity B U basis S j i x u rows s hA y z)
        (Metric.closedBall 0 1) := by
  have hδ : 0 < delta := allocatedUnitProfileWidth_pos (hR j) (hσ j) _
  have he := affineSelectedJetDensity_bounds s pivot free (allocatedNonkernelExponent B j)
    input fixedReal (allocatedPartitionedInput_frozen_bound B U basis S x u) rows
    (allocatedNonkernelExponent_degree B j) (centers ∘ reindex) (widths ∘ reindex)
    (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)) hδ
    (fun d => allocatedIntegerProfileWidths_floor B hR j i (reindex (.inl d))) radius
    (fun d => allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d)) z
  simpa only [allocatedIntegerKernelDensity, Real.norm_eq_abs] using he

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem coefficientImagePMF_congr_scale {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (f : (J → ℝ) → ℝ) (hf : ∀ x, 0 ≤ f x)
    {S T : J → ℝ} (hST : S = T) (hS : ∀ j, 0 < S j) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0)
    (hZS : 0 < coefficientWeightSum f S) (hZT : 0 < coefficientWeightSum f T) :
    coefficientImagePMF A f hf S hS hsupport hZS = coefficientImagePMF A f hf T hT hsupport hZT := by
  subst T
  rfl

end Erdos3

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α) (j : Fin m)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))
local notation "fixedInteger" => Sum.elim
  (fun ga : G × Option α => (x (Prod.fst ga) (Prod.snd ga) : ℤ)) (principalTupleIntegers u)
local notation "fixedReal" => Sum.elim
  (fun ga : G × Option α => ((x (Prod.fst ga) (Prod.snd ga) : ℤ) : ℝ) / (S.value : ℝ))
  (principalTupleNormalized (principalAxisLength grid sides) u)

noncomputable def allocatedNonkernelJetMatrix
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) ℤ :=
  integerMappedJetMatrix (allocatedNonkernelExponent B j) input fixedInteger (rows j)
    (principalTupleIntegers v)

noncomputable def allocatedIntegerKernelMask (modulus : ℕ)
    (residue : Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) :
    (O j → ℤ) → ℝ :=
  coefficientResidueMultiplier (scalarKernelIntegerJet x (j.val+1) (rows j)) residue

variable (i : Fin (n j)) (s : O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id s).det ≠ 0)
variable (hσ1 : σ j ≤ 1) (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i)

local notation "height" => (basisAxisScale (basis j) i : ℝ)
local notation "heightPos" => Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
local notation "kernelScale" => kernelJetCoefficientScale G (j.val+1) (S.value : ℝ) height
local notation "nonkernelScale" => fun d => height / monomialScale (layerSamplerBox B U basis S)
  (allocatedNonkernelExponent B j d)
local notation "centers" => allocatedIntegerProfileCenters (G := G) B R j i
local notation "widths" => allocatedIntegerProfileWidths (G := G) B R σ j i
local notation "reindex" => allocatedKernelCoefficientEquiv (G := G) B j
local notation "unitWidth" => allocatedUnitProfileWidth (R j) (σ j)
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))
local notation "radius" => NNReal.mk (R j) (le_of_lt (hR j))
local notation "delta" => NNReal.mk unitWidth (le_of_lt (allocatedUnitProfileWidth_pos (hR j) (hσ j) _))

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedIntegerKernelPMF_split_scale
    (hZ : 0 < coefficientWeightSum (affineProductProfile (centers ∘ reindex) (widths ∘ reindex))
      (Sum.elim kernelScale nonkernelScale))
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i hσ1 henormous =
      coefficientImagePMF
        (Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) (rows j))
          (allocatedNonkernelJetMatrix B U basis S x u rows j v))
        (affineProductProfile (centers ∘ reindex) (widths ∘ reindex))
        (affineProductProfile_nonneg _ _ (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)))
        (Sum.elim kernelScale nonkernelScale)
        (Sum.rec (kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr S.positive) heightPos)
          (fun _d => div_pos heightPos (monomialScale_pos _
            (fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S k)) _)))
        (affineProductProfile_zero_outside _ _
          (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d)) (hR j).le
          (fun d => allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d))) hZ := by
  apply (allocatedIntegerKernelPMF_reindexed B U basis hR hσ S x u v rows j i hσ1 henormous).trans
  exact coefficientImagePMF_congr_scale _ _ _ (allocatedKernelCoefficientScales_split B U basis S j i) _ _ _ _ _

private theorem kernelCoefficientDensity_decidable {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype N]
    {d₁ d₂ : DecidableEq J} {e₁ e₂ : DecidableEq N}
    {A : Matrix I J ℤ} {s : I ↪ J} {hA : (A.submatrix id s).det ≠ 0}
    {S : J → ℝ} {P : I → ℝ} {hS : ∀ j, 0 < S j} {hP : ∀ i, 0 < P i}
    {C : Matrix I N ℤ} {T : N → ℝ} {c w : J ⊕ N → ℝ} {f : (I → ℝ) → ℝ}
    (h : @kernelCoefficientDensity I J N _ _ _ d₂ _ e₂ A s hA S P hS hP C T c w = f) :
    @kernelCoefficientDensity I J N _ _ _ d₁ _ e₁ A s hA S P hS hP C T c w = f := by
  rw [Subsingleton.elim d₁ d₂, Subsingleton.elim e₁ e₂]
  exact h

open scoped Classical in
private theorem allocatedIntegerKernelDensity_canonical
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    kernelCoefficientDensity (scalarKernelIntegerJet x (j.val+1) (rows j)) s hA
      kernelScale (fun _ => height)
      (kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr S.positive) heightPos)
      (fun _ => heightPos) (allocatedNonkernelJetMatrix B U basis S x u rows j v) nonkernelScale
      (centers ∘ reindex) (widths ∘ reindex) =
    allocatedIntegerKernelDensity B U basis S j i x u (rows j) s hA
      (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v) := by
  have hn := integerMappedCubeTuple_normalized input fixedInteger (principalTupleIntegers v) fixedReal
    (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
    (layerSamplerBox B U basis S) (allocatedPartitionedInput_normalized B U basis S x u v)
  have he := kernelCoefficientDensity_eq_jet (scalarKernelIntegerJet x (j.val+1) (rows j)) s hA
    kernelScale (kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr S.positive) heightPos)
    heightPos (allocatedNonkernelExponent B j) input fixedReal (rows j)
    (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
    (integerMappedCubeTuple input fixedInteger (principalTupleIntegers v)) (layerSamplerBox B U basis S)
    hn (centers ∘ reindex) (widths ∘ reindex)
  exact he

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable [DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedIntegerKernelDensity_of_matrix
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    kernelCoefficientDensity (scalarKernelIntegerJet x (j.val+1) (rows j)) s hA
      kernelScale (fun _ => height)
      (kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr S.positive) heightPos)
      (fun _ => heightPos) (allocatedNonkernelJetMatrix B U basis S x u rows j v) nonkernelScale
      (centers ∘ reindex) (widths ∘ reindex) =
    allocatedIntegerKernelDensity B U basis S j i x u (rows j) s hA
      (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v) := by
  exact kernelCoefficientDensity_decidable
    (allocatedIntegerKernelDensity_canonical B U basis S x u rows j i s hA v)

theorem allocatedIntegerKernel_residue_family
    (p : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (modulus : ℕ)
    (residue : Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (hperiod : integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (hresidue : ∀ v, p.weight v ≠ 0 →
      integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue)
    {C V M b t ε : ℝ} (hC0 : 0 ≤ C) (hV0 : 0 ≤ V) (hM0 : 0 ≤ M)
    (ctrl : ∀ v, p.weight v ≠ 0 → CoefficientFiberControl
      (Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) (rows j))
        (allocatedNonkernelJetMatrix B U basis S x u rows j v))
      (s.trans Function.Embedding.inl) (Sum.elim kernelScale nonkernelScale)
      height S.value (j.val+1) C V M)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (hε : 0 < ε)
    (hM : M ≤ Real.exp b) (hV : V ≤ Real.exp b) (hC : C ≤ Real.exp b)
    (hRb : R j ≤ Real.exp b) (hwidth : unitWidth⁻¹ ≤ Real.exp t)
    (hlarge : coefficientReplacementScale
      (J := BoundedIntegerExponent G (j.val+1) ⊕ AllocatedNonkernelCoefficient (G := G) B j)
      (s.trans Function.Embedding.inl) b t ε S.value (j.val+1) ≤ height) :
    (∀ z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus residue z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus residue z ≤ M) ∧
    ∀ v, p.weight v ≠ 0 → ∀ z,
      |height^Fintype.card (O j) *
          (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i hσ1 henormous z).toReal -
        allocatedIntegerKernelMask B U basis S x rows j modulus residue z *
          allocatedIntegerKernelDensity B U basis S j i x u (rows j) s hA
            (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
            (fun o => (z o : ℝ)/height)| ≤ ε := by
  have hscale := kernelJetCoefficientScale_pos G (j.val+1) (Nat.cast_pos.mpr S.positive) heightPos
  have hT d : 0 < nonkernelScale d := div_pos heightPos
    (monomialScale_pos _ (fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S k)) _)
  obtain ⟨hZ, hm, he⟩ := affineCoefficientImage_residue_family p
    (scalarKernelIntegerJet x (j.val+1) (rows j)) s hA
    (allocatedNonkernelJetMatrix B U basis S x u rows j) kernelScale nonkernelScale hscale hT
    (j.val+1) ctrl (Nat.cast_pos.mpr S.positive) heightPos hC0 hV0 hM0
    (centers ∘ reindex) (widths ∘ reindex)
    (fun d => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex d))
    (show 0 < delta from allocatedUnitProfileWidth_pos (hR j) (hσ j) _)
    (fun d => allocatedIntegerProfileWidths_floor B hR j i (reindex d)) radius
    (fun d => allocatedKernelProfile_bound B hR hσ j i hσ1 (reindex d))
    hb ht hε hM hV hC hRb hwidth hlarge modulus residue hperiod hresidue
  refine ⟨hm, ?_⟩
  intro v hv z
  rw [allocatedIntegerKernelPMF_split_scale B U basis hR hσ S x u rows j i hσ1 henormous hZ v,
    ← allocatedIntegerKernelDensity_of_matrix B U basis S x u rows j i s hA v]
  exact he v hv z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedLongJetMixture
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

abbrev AllocatedLongJetRows (O : Fin m → Type*) :=
  ∀ a : {a // ¬grid a}, CoefficientJetAxisRow O a.val

noncomputable def allocatedLongJetReference (O : Fin m → Type*) [∀ j, Fintype (O j)] :
    Measure (AllocatedLongJetRows B U basis S O) :=
  Measure.pi (fun a : {a // ¬grid a} => coefficientJetAxisReference O a.val)

instance allocatedLongJetReference_sigmaFinite (O : Fin m → Type*) [∀ j, Fintype (O j)] :
    SigmaFinite (allocatedLongJetReference B U basis S O) := by
  unfold allocatedLongJetReference
  infer_instance

variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

noncomputable def allocatedLongJetMap (c : AllocatedLongCoefficients B U basis S) :
    AllocatedLongJetRows B U basis S O :=
  fun a => coefficientJetAxisMap (allocatedPartitionedJetMatrix B U basis S x u v rows) a.val (c a)

omit [Fintype α] [∀ j, DecidableEq (O j)] in
theorem allocatedLongJetMap_measurable : Measurable (allocatedLongJetMap B U basis S x u v rows) :=
  Measurable.of_eval (fun a =>
    (coefficientJetAxisMap_measurable (allocatedPartitionedJetMatrix B U basis S x u v rows) a.val).comp
      (measurable_pi_apply a))

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedLongJetMap_reconstruct (c₀ : AllocatedFrozenCoefficients B U basis S)
    (c₁ : AllocatedLongCoefficients B U basis S) (a : {a // ¬grid a}) :
    coefficientJetAxisMap (allocatedPartitionedJetMatrix B U basis S x u v rows) a.val
      (coefficientAxisEquiv (LayerSamplerVariables G I n B) I n
        ((allocatedCoefficientSplit B U basis S).symm (c₀, c₁)) a.val) =
      allocatedLongJetMap B U basis S x u v rows c₁ a := by
  rw [allocatedCoefficientReconstruct_long]
  rfl

variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)

noncomputable def allocatedLongJetFactor :
    ∀ a : {a // ¬grid a}, CoefficientJetAxisRow O a.val → ℝ
  | ⟨⟨j, .inl i⟩, _⟩ =>
      allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j)
        (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
  | ⟨⟨j, .inr i⟩, ha⟩ =>
      fun z => (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j)
        (Nat.lt_of_not_ge ha) z).toReal

theorem allocatedLongJetFactor_law (a : {a // ¬grid a}) :
    (allocatedCoefficientAxisLaw B U basis hR hσ S a.val).map
      (coefficientJetAxisMap (allocatedPartitionedJetMatrix B U basis S x u v rows) a.val) =
      realDensityMeasure (coefficientJetAxisReference O a.val)
        (allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a) := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    exact allocatedContinuousKernel_image_law B U basis hR hσ S j i x u
      (rows j) (s j) (hA j) (hσ1 j) v
  | inr i =>
    change (allocatedCoefficientAxisLaw B U basis hR hσ S ⟨j, Sum.inr i⟩).map
      (fun c => allocatedPartitionedJetMatrix B U basis S x u v rows j *ᵥ c) =
      realDensityMeasure Measure.count (fun z =>
        (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j) (Nat.lt_of_not_ge ha) z).toReal)
    rw [← pmf_realDensity_count]
    exact allocatedIntegerKernelPMF_law B U basis hR hσ S x u v rows j i (hσ1 j) (Nat.lt_of_not_ge ha)

theorem allocatedLongJetFactor_measurable (a : {a // ¬grid a}) :
    Measurable (allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a) := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    change Measurable (allocatedContinuousKernelDensity B U basis S j i x u
      (rows j) (s j) (hA j) (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v))
    exact (allocatedContinuousKernelDensity_measurable B U basis hR hσ S j i x u
      (rows j) (s j) (hA j) (hσ1 j)).of_uncurry_left
  | inr i =>
    change Measurable (fun z : O j → ℤ =>
      (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j) (Nat.lt_of_not_ge ha) z).toReal)
    exact measurable_of_countable _

theorem allocatedLongJetFactor_probability_data (a : {a // ¬grid a}) :
    (∀ z, 0 ≤ allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a z) ∧
      Integrable (allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a)
        (coefficientJetAxisReference O a.val) ∧
      (∫ z, allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a z
        ∂coefficientJetAxisReference O a.val) = 1 := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    exact allocatedContinuousKernelDensity_probability_data B U basis hR hσ S j i x u
      (rows j) (s j) (hA j) (hσ1 j)
      (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
  | inr i =>
    let p := allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j) (Nat.lt_of_not_ge ha)
    change (∀ z, 0 ≤ (p z).toReal) ∧ Integrable (fun z => (p z).toReal) Measure.count ∧
      (∫ z, (p z).toReal ∂Measure.count) = 1
    exact ⟨fun _ => ENNReal.toReal_nonneg, pmf_real_integrable p, pmf_real_integral_count p⟩

noncomputable def allocatedLongJetDensity (z : AllocatedLongJetRows B U basis S O) : ℝ :=
  ∏ a, allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a (z a)

theorem allocatedLongJetDensity_measurable :
    Measurable (allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1) :=
  Finset.measurable_prod _ (fun a _ =>
    (allocatedLongJetFactor_measurable B U basis hR hσ S x u v rows s hA hσ1 a).comp (measurable_pi_apply a))

theorem allocatedLongJetDensity_probability_data :
    (∀ z, 0 ≤ allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) ∧
      Integrable (allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1)
        (allocatedLongJetReference B U basis S O) ∧
      (∫ z, allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z
        ∂allocatedLongJetReference B U basis S O) = 1 := by
  have hp := allocatedLongJetFactor_probability_data B U basis hR hσ S x u v rows s hA hσ1
  refine ⟨fun z => Finset.prod_nonneg (fun a _ => (hp a).1 (z a)),
    Integrable.fintype_prod_dep (fun a => (hp a).2.1), ?_⟩
  change (∫ z, (∏ a, allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a (z a))
    ∂Measure.pi (fun a : {a // ¬grid a} => coefficientJetAxisReference O a.val)) = 1
  rw [integral_fintype_prod_eq_prod]
  exact Finset.prod_eq_one (fun a _ => (hp a).2.2)

theorem allocatedLongJetDensity_law :
    (allocatedLongCoefficientSource B U basis hR hσ S).map
      (allocatedLongJetMap B U basis S x u v rows) =
      realDensityMeasure (allocatedLongJetReference B U basis S O)
        (allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1) := by
  let : ∀ a : {a // ¬grid a}, IsProbabilityMeasure (allocatedCoefficientAxisLaw B U basis hR hσ S a.val) :=
    fun a => allocatedCoefficientAxisLaw_probability B U basis hR hσ S a.val
  unfold allocatedLongCoefficientSource allocatedLongJetMap
  rw [Measure.pi_map_pi (fun a =>
    (coefficientJetAxisMap_measurable (allocatedPartitionedJetMatrix B U basis S x u v rows) a.val).aemeasurable)]
  simp_rw [allocatedLongJetFactor_law B U basis hR hσ S x u v rows s hA hσ1]
  exact realDensityMeasure_pi (fun a : {a // ¬grid a} => coefficientJetAxisReference O a.val) _
    (fun a => (allocatedLongJetFactor_probability_data B U basis hR hσ S x u v rows s hA hσ1 a).2.1)
    (fun a => (allocatedLongJetFactor_probability_data B U basis hR hσ S x u v rows s hA hσ1 a).1)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α) (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "source" => allocatedLongCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S O

theorem allocatedLongJet_test_integral
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (φ : AllocatedLongJetRows B U basis S O → ℂ) (hφ : Measurable φ) :
    (∫ c, φ (allocatedLongJetMap B U basis S x u v rows c) ∂source) =
      ∫ z, (allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z : ℂ) * φ z ∂reference := by
  rw [← integral_map (allocatedLongJetMap_measurable B U basis S x u v rows).aemeasurable hφ.aestronglyMeasurable,
    allocatedLongJetDensity_law B U basis hR hσ S x u v rows s hA hσ1,
    realDensityMeasure_integral_complex _ _
      (allocatedLongJetDensity_measurable B U basis hR hσ S x u v rows s hA hσ1)
      (allocatedLongJetDensity_probability_data B U basis hR hσ S x u v rows s hA hσ1).1]

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

theorem allocatedLongJet_variable_test_mean
    (w : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (φ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides → AllocatedLongJetRows B U basis S O → ℂ)
    (hφ : ∀ v, Measurable (φ v)) {C : ℝ} (hbound : ∀ v z, ‖φ v z‖ ≤ C) :
    (∫ c, w.complexMean (fun v => φ v (allocatedLongJetMap B U basis S x u v rows c)) ∂source) =
      ∫ z, w.complexMean (fun v =>
        (allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z : ℂ) * φ v z) ∂reference := by
  let : IsProbabilityMeasure source := allocatedLongCoefficientSource_probability B U basis hR hσ S
  have hi (v) : Integrable (fun c => φ v (allocatedLongJetMap B U basis S x u v rows c)) source :=
    (integrable_const C).mono'
      ((hφ v).comp (allocatedLongJetMap_measurable B U basis S x u v rows)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun c => hbound v _))
  rw [w.integral_complexMean _ _ hi]
  simp_rw [allocatedLongJet_test_integral B U basis hR hσ S x u rows s hA hσ1 _ _ (hφ _)]
  symm
  apply w.integral_complexMean
  intro v
  exact (allocatedLongJetDensity_probability_data B U basis hR hσ S x u v rows s hA hσ1).2.1.ofReal.mul_bdd
    (hφ v).aestronglyMeasurable (Filter.Eventually.of_forall (hbound v))

theorem allocatedLongJet_test_mean
    (w : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (φ : AllocatedLongJetRows B U basis S O → ℂ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ z, ‖φ z‖ ≤ C) :
    (∫ c, w.complexMean (fun v => φ (allocatedLongJetMap B U basis S x u v rows c)) ∂source) =
      ∫ z, (w.mean (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) : ℂ) * φ z
        ∂reference := by
  rw [allocatedLongJet_variable_test_mean B U basis hR hσ S x u rows s hA hσ1 w
    (fun _ => φ) (fun _ => hφ) (fun _ => hbound)]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun z => w.complexMean_ofReal_mul _ (φ z)))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedFrozenTupleGrouping
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem dependentProductPMF_sigma_curry
    {A : Type*} [Fintype A] {B C : A → Type*}
    [∀ a, Fintype (B a)] [∀ a, Fintype (C a)]
    {X : ∀ a, B a → C a → Type*}
    [∀ a b c, Countable (X a b c)] [∀ a b c, MeasurableSpace (X a b c)]
    [∀ a b c, MeasurableSingletonClass (X a b c)]
    (p : ∀ a b c, PMF (X a b c)) :
    (dependentProductPMF (fun i : Σ a, B a × C a => p i.1 i.2.1 i.2.2)).map
      (fun x a b c => x ⟨a, b, c⟩) =
      dependentProductPMF (fun a => dependentProductPMF (fun b => dependentProductPMF (p a b))) := by
  have hinj : Function.Injective
      (fun (x : ∀ i : Σ a, B a × C a, X i.1 i.2.1 i.2.2) a b c => x ⟨a, b, c⟩) := by
    intro x y h
    funext i
    exact congrFun (congrFun (congrFun h i.1) i.2.1) i.2.2
  ext y
  let x : ∀ i : Σ a, B a × C a, X i.1 i.2.1 i.2.2 := fun i => y i.1 i.2.1 i.2.2
  change (dependentProductPMF (fun i : Σ a, B a × C a => p i.1 i.2.1 i.2.2)).map
    (fun z a b c => z ⟨a, b, c⟩) (fun a b c => x ⟨a, b, c⟩) = _
  rw [pmf_map_injective_at _ _ hinj]
  simp only [dependentProductPMF_apply, Fintype.prod_sigma, Fintype.prod_prod_type, x]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem dependentProductPMF_curry {B C : Type*} [Fintype B] [Fintype C]
    {X : B → C → Type*} [∀ b c, Countable (X b c)] [∀ b c, MeasurableSpace (X b c)]
    [∀ b c, MeasurableSingletonClass (X b c)] (p : ∀ b c, PMF (X b c)) :
    (dependentProductPMF (fun bc : B × C => p bc.1 bc.2)).map
      (fun x b c => x (b, c)) = dependentProductPMF (fun b => dependentProductPMF (p b)) := by
  have hinj : Function.Injective (fun (x : ∀ bc : B × C, X bc.1 bc.2) b c => x (b, c)) := by
    intro x y h
    funext bc
    exact congrFun (congrFun h bc.1) bc.2
  ext y
  let x : ∀ bc : B × C, X bc.1 bc.2 := fun bc => y bc.1 bc.2
  change (dependentProductPMF (fun bc : B × C => p bc.1 bc.2)).map
    (fun z b c => z (b, c)) (fun b c => x (b, c)) = _
  rw [pmf_map_injective_at _ _ hinj]
  simp only [dependentProductPMF_apply, Fintype.prod_prod_type, x]

end Erdos3

end

section

namespace Erdos3

open scoped Classical

private theorem pmf_map_congr_law {X Y : Type*} {p q : PMF X}
    (f : X → Y) (h : p = q) : p.map f = q.map f :=
  congrArg (fun r : PMF X => r.map f) h

private theorem finiteWeights_pi_marginal
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {X : I → Type*}
    [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    (p : ∀ i, FiniteProbabilityWeights (X i)) (e : J → I) (he : Function.Injective e) :
    (FiniteProbabilityWeights.pi p).toPMF.map (fun u v => u (e v)) =
      dependentProductPMF (fun v => (p (e v)).toPMF) := by
  have hp : (FiniteProbabilityWeights.pi p).toPMF =
      dependentProductPMF (fun i => (p i).toPMF) := FiniteProbabilityWeights.toPMF_pi p
  have hm := congrArg (fun r : PMF (∀ i, X i) => r.map (fun u v => u (e v))) hp
  exact hm.trans (dependentProductPMF_marginal (fun i => (p i).toPMF) e he)

private theorem finiteWeights_pi_full_blocks
    {A : Type*} [Fintype A] {B C : A → Type*}
    [∀ a, Fintype (B a)] [∀ a, Fintype (C a)]
    [DecidableEq (Σ a, B a × C a)]
    {X : ∀ a, B a → C a → Type*}
    [∀ a b c, Fintype (X a b c)] [∀ a b c, MeasurableSpace (X a b c)]
    [∀ a b c, MeasurableSingletonClass (X a b c)]
    (p : ∀ a b c, FiniteProbabilityWeights (X a b c)) :
    (FiniteProbabilityWeights.pi (fun i : Σ a, B a × C a => p i.1 i.2.1 i.2.2)).toPMF.map
      (fun x a b c => x ⟨a, b, c⟩) =
      dependentProductPMF (fun a => dependentProductPMF (fun b =>
        dependentProductPMF (fun c => (p a b c).toPMF))) := by
  let w := fun i : Σ a, B a × C a => p i.1 i.2.1 i.2.2
  have hp : (FiniteProbabilityWeights.pi w).toPMF =
      dependentProductPMF (fun i => (w i).toPMF) := FiniteProbabilityWeights.toPMF_pi w
  have hm := congrArg (fun r : PMF (∀ i : Σ a, B a × C a, X i.1 i.2.1 i.2.2) =>
    r.map (fun x a b c => x ⟨a, b, c⟩)) hp
  exact hm.trans (dependentProductPMF_sigma_curry (fun a b c => (p a b c).toPMF))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

variable (a : {a : LayerSamplerAxis I n // allocatedGridAxis (I := I) U basis S.value a})

theorem allocatedFrozenTuple_axis_marginal :
    ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (q : B a.val × Fin (layerSamplerDegree I n a.val)) => u ⟨a, q⟩) =
      dependentProductPMF (fun q : B a.val × Fin (layerSamplerDegree I n a.val) =>
        (integerScalarCubeWeights α (sides ⟨a.val, q⟩)
          (allocatedPrincipalSides_pos B U basis S ⟨a.val, q⟩)).toPMF) := by
  let w := fun k : PrincipalTupleIndex
    (fun d : {d // grid d} => B d.val) (fun d => layerSamplerDegree I n d.val) =>
      integerScalarCubeWeights α (sides ⟨k.1.val, k.2⟩)
        (allocatedPrincipalSides_pos B U basis S ⟨k.1.val, k.2⟩)
  exact finiteWeights_pi_marginal w (fun q => ⟨a, q⟩) (by intro q r h; simpa using h)

theorem allocatedFrozenTuple_block_marginal :
    ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (b : B a.val) (v : Fin (layerSamplerDegree I n a.val)) => u ⟨a, b, v⟩) =
      dependentProductPMF (fun b : B a.val => dependentProductPMF
        (fun v : Fin (layerSamplerDegree I n a.val) =>
          (integerScalarCubeWeights α (sides ⟨a.val, b, v⟩)
            (allocatedPrincipalSides_pos B U basis S ⟨a.val, b, v⟩)).toPMF)) := by
  have h := congrArg (fun p => p.map (fun z b v => z (b, v)))
    (allocatedFrozenTuple_axis_marginal (α := α) B U basis S a)
  rw [PMF.map_comp] at h
  exact h.trans (dependentProductPMF_curry
    (fun (b : B a.val) (v : Fin (layerSamplerDegree I n a.val)) =>
      (integerScalarCubeWeights α (sides ⟨a.val, b, v⟩)
        (allocatedPrincipalSides_pos B U basis S ⟨a.val, b, v⟩)).toPMF))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedFrozenTuple_full_blocks :
    ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (a : {a : LayerSamplerAxis I n // grid a}) (b : B a.val)
        (v : Fin (layerSamplerDegree I n a.val)) => u ⟨a, b, v⟩) =
      dependentProductPMF (fun a : {a : LayerSamplerAxis I n // grid a} =>
        dependentProductPMF (fun b : B a.val => dependentProductPMF
          (fun v : Fin (layerSamplerDegree I n a.val) =>
            (integerScalarCubeWeights α (sides ⟨a.val, b, v⟩)
              (allocatedPrincipalSides_pos B U basis S ⟨a.val, b, v⟩)).toPMF))) := by
  exact finiteWeights_pi_full_blocks
    (fun (a : {a : LayerSamplerAxis I n // grid a}) (b : B a.val) (v : Fin (layerSamplerDegree I n a.val)) =>
      integerScalarCubeWeights α (sides ⟨a.val, b, v⟩)
        (allocatedPrincipalSides_pos B U basis S ⟨a.val, b, v⟩))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedActiveAxisSourceLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

theorem normalizedUniformCubeSource_toPMF (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) :
    (normalizedUniformCubeSource I L M hL m r hm hmM hsize).source.toPMF =
      (scalarCubeResidueWeights I L M hL m r hm hmM hsize).toPMF := by
  ext x
  change ENNReal.ofReal ((scalarCubeResidueWeights I L M hL m r hm hmM hsize).weight x * 1) =
    ENNReal.ofReal ((scalarCubeResidueWeights I L M hL m r hm hmM hsize).weight x)
  rw [mul_one]

theorem integerScalarCubeWeights_normalized_source (I : Type*) [Fintype I] [DecidableEq I]
    (L : ℕ) (hL : 0 < L) (hsize : Fintype.card I + 1 ≤ L) :
    (normalizedUniformCubeSource I L 1 hL (fun _ => 1) (fun _ => 0)
      (fun _ => by norm_num) (fun _ => le_rfl) (by simpa using hsize)).source.toPMF =
      (integerScalarCubeWeights I L hL).toPMF := by
  rw [normalizedUniformCubeSource_toPMF]
  have hr : scalarCubeResidueSet I L (fun _ => 1) (fun _ => 0) = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    apply (mem_scalarCubeResidueSet L (fun _ => 1) (fun _ => 0) x).mpr
    intro i
    exact Subsingleton.elim _ _
  have hm : (integerScalarCubeWeights I L hL).mass Finset.univ = 1 :=
    (integerScalarCubeWeights I L hL).total
  ext x
  change ENNReal.ofReal ((if x ∈ scalarCubeResidueSet I L (fun _ => 1) (fun _ => 0)
    then (integerScalarCubeWeights I L hL).weight x else 0) /
      (integerScalarCubeWeights I L hL).mass (scalarCubeResidueSet I L (fun _ => 1) (fun _ => 0))) =
    ENNReal.ofReal ((integerScalarCubeWeights I L hL).weight x)
  rw [hr, hm]
  simp

end Erdos3

end

section

namespace Erdos3

open scoped Classical

universe uX uY uZ uW

theorem pmf_pair_law_map {X : Type uX} {Y : Type uY} {Z : Type uZ} {W : Type uW}
    (p : PMF X) (c : PMF Y) (q : PMF Z) (f : X → Y × Z) (g : Y × Z → W)
    (h : p.map f = c.bind (fun y => q.map (fun z => (y, z)))) :
    p.map (g ∘ f) = c.bind (fun y => q.map (fun z => g (y, z))) := by
  rw [← PMF.map_comp, h, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]

variable {K T γ : ℝ} (hK : 0 < K) (hT : 0 < T) (hγ : 0 < γ)
variable (hlarge : 8 * (probabilityProfileLipschitz : ℝ) ≤ (γ / 2) * (K / T))
variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

local notation "csource" => principalNormalizedSource hK hT hγ hlarge
local notation "pcoeff" => principalIntegerPMF K T γ hK hT hγ hlarge

theorem principalModerateSource_pair_law (s : Fin n → NormalizedScalarCubeSource I) :
    ((weightedModerateIntegerSource csource s).toPMF).map
      (fun x => ((x.1 none : ℤ), x.2)) =
      (pcoeff).bind (fun a =>
        (dependentProductPMF (fun j => (s j).source.toPMF)).map (fun y => (a, y))) := by
  rw [weightedModerateIntegerSource, FiniteProbabilityWeights.toPMF_prod, PMF.map_bind]
  simp_rw [PMF.map_comp]
  rw [← principalNormalizedSource_law hK hT hγ hlarge, PMF.bind_map]
  simp only [Function.comp_def]
  exact congrArg (fun q : PMF (∀ j, IntegerScalarCubeBox I (s j).length) =>
    (csource).source.toPMF.bind (fun x => q.map (fun y => ((x none : ℤ), y))))
    (FiniteProbabilityWeights.toPMF_pi (fun j => (s j).source))

theorem principalModerateSource_jet_law (s : Fin n → NormalizedScalarCubeSource I)
    (J : Finset (Finset I)) :
    ((weightedModerateIntegerSource csource s).toPMF).map
      (weightedModerateIntegerBlock csource s J 0) =
      (pcoeff).bind (fun a =>
        (dependentProductPMF (fun j => (s j).source.toPMF)).map
          (fun y r => a * integerBooleanBlockJet (fun j q => (y j q : ℤ)) (r : J))) := by
  have hp := congrArg (fun p : PMF (ℤ × (∀ j, IntegerScalarCubeBox I (s j).length)) =>
    p.map (fun ay (r : J) => ay.1 *
      integerBooleanBlockJet (fun j q => (ay.2 j q : ℤ)) r))
    (principalModerateSource_pair_law hK hT hγ hlarge s)
  rw [PMF.map_comp, PMF.map_bind] at hp
  simp only [PMF.map_comp] at hp
  change ((weightedModerateIntegerSource csource s).toPMF).map
    (fun x (r : J) => (0 + (x.1 none : ℤ)) *
      integerBooleanBlockJet (fun j q => (x.2 j q : ℤ)) r) = _
  simpa only [Function.comp_def, zero_add] using hp

section UniformTuples

variable (L : Fin n → ℕ) (hL : ∀ j, 0 < L j) (hsize : ∀ j, Fintype.card I + 1 ≤ L j)

noncomputable def normalizedUniformTupleSources : Fin n → NormalizedScalarCubeSource I :=
  fun j => normalizedUniformCubeSource I (L j) 1 (hL j)
    (fun _ => 1) (fun _ => 0) (fun _ => by norm_num) (fun _ => le_rfl) (by simpa using hsize j)

local notation "usources" => normalizedUniformTupleSources L hL hsize

theorem normalizedUniformTupleSources_law :
    dependentProductPMF (fun j => ((usources) j).source.toPMF) =
      dependentProductPMF (fun j => (integerScalarCubeWeights I (L j) (hL j)).toPMF) :=
  congrArg (fun p : ∀ j, PMF (IntegerScalarCubeBox I (L j)) => dependentProductPMF p)
    (funext (fun j => integerScalarCubeWeights_normalized_source I (L j) (hL j) (hsize j)))

theorem principalModerateSource_uniform_pair_law :
    ((weightedModerateIntegerSource csource usources).toPMF).map
      (fun x => ((x.1 none : ℤ), x.2)) =
      (pcoeff).bind (fun a =>
        (dependentProductPMF (fun j => (integerScalarCubeWeights I (L j) (hL j)).toPMF)).map
          (fun y => (a, y))) := by
  rw [principalModerateSource_pair_law]
  exact congrArg (fun q : PMF (∀ j, IntegerScalarCubeBox I (L j)) =>
    (pcoeff).bind (fun a => q.map (fun y => (a, y))))
    (normalizedUniformTupleSources_law L hL hsize)

theorem principalModerateSource_uniform_jet_law (J : Finset (Finset I)) :
    ((weightedModerateIntegerSource csource usources).toPMF).map
      (weightedModerateIntegerBlock csource usources J 0) =
      (pcoeff).bind (fun a =>
        (dependentProductPMF (fun j => (integerScalarCubeWeights I (L j) (hL j)).toPMF)).map
          (fun y r => a * integerBooleanBlockJet (fun j q => (y j q : ℤ)) (r : J))) := by
  have hp := pmf_pair_law_map
    ((weightedModerateIntegerSource csource usources).toPMF) (pcoeff)
    (dependentProductPMF (fun j => (integerScalarCubeWeights I (L j) (hL j)).toPMF))
    (fun x => ((x.1 none : ℤ), x.2))
    (fun ay : ℤ × (∀ j, IntegerScalarCubeBox I (L j)) => fun r : J => ay.1 *
      integerBooleanBlockJet (fun j q => (ay.2 j q : ℤ)) r)
    (principalModerateSource_uniform_pair_law hK hT hγ hlarge L hL hsize)
  change ((weightedModerateIntegerSource csource usources).toPMF).map
    (fun x (r : J) => (0 + (x.1 none : ℤ)) *
      integerBooleanBlockJet (fun j q => (x.2 j q : ℤ)) r) = _
  simpa only [Function.comp_def, zero_add] using hp

end UniformTuples

end Erdos3

end

section

namespace Erdos3

theorem weightedModerateSource_pair_law {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I) :
    ((weightedModerateIntegerSource c s).toPMF).map (fun x => ((x.1 none : ℤ), x.2)) =
      (c.source.toPMF.map (fun x => (x none : ℤ))).bind (fun a =>
        (dependentProductPMF (fun j => (s j).source.toPMF)).map (fun y => (a, y))) := by
  rw [weightedModerateIntegerSource, FiniteProbabilityWeights.toPMF_prod, PMF.map_bind, PMF.bind_map]
  simp_rw [PMF.map_comp]
  simp only [Function.comp_def]
  exact congrArg (fun q : PMF (∀ j, IntegerScalarCubeBox I (s j).length) =>
    c.source.toPMF.bind (fun x => q.map (fun y => ((x none : ℤ), y))))
    (FiniteProbabilityWeights.toPMF_pi (fun j => (s j).source))

theorem weightedModerateSource_integer_pair_law {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I) :
    ((weightedModerateIntegerSource c s).toPMF).map
      (fun x => ((x.1 none : ℤ), fun j q => (x.2 j q : ℤ))) =
      (c.source.toPMF.map (fun x => (x none : ℤ))).bind (fun a =>
        (dependentProductPMF (fun j => (s j).source.toPMF)).map
          (fun y => (a, fun j q => (y j q : ℤ)))) := by
  have hp := congrArg (fun p : PMF (ℤ × (∀ j, IntegerScalarCubeBox I (s j).length)) =>
    p.map (fun ay => (ay.1, fun j q => (ay.2 j q : ℤ))))
    (weightedModerateSource_pair_law c s)
  rw [PMF.map_comp, PMF.map_bind] at hp
  simpa only [PMF.map_comp, Function.comp_def] using hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

universe uB uX uY uZ

theorem dependentProductPMF_pair_transport
    {B : Type uB} [Fintype B] {X : B → Type uX} {Y : B → Type uY} {Z : B → Type uZ}
    [∀ b, Countable (X b)] [∀ b, Countable (Y b)] [∀ b, Countable (Z b)]
    [∀ b, MeasurableSpace (X b)] [∀ b, MeasurableSpace (Y b)] [∀ b, MeasurableSpace (Z b)]
    [∀ b, MeasurableSingletonClass (X b)] [∀ b, MeasurableSingletonClass (Y b)]
    [∀ b, MeasurableSingletonClass (Z b)]
    (p : ∀ b, PMF (X b)) (c : ∀ b, PMF (Y b)) (q : ∀ b, PMF (Z b))
    (f : ∀ b, X b → Y b × Z b)
    (h : ∀ b, (p b).map (f b) = (c b).bind (fun y => (q b).map (fun z => (y, z)))) :
    (dependentProductPMF p).map (fun x b => f b (x b)) =
      (dependentProductPMF c).bind (fun y => (dependentProductPMF q).map
        (fun z b => (y b, z b))) := by
  exact (dependentProductPMF_map p f).trans
    ((congrArg (fun r : ∀ b, PMF (Y b × Z b) => dependentProductPMF r) (funext h)).trans
      (dependentProductPMF_pair c q).symm)

theorem finiteWeights_pi_pair_transport
    {B : Type uB} [Fintype B] [DecidableEq B]
    {X : B → Type uX} {Y : B → Type uY} {Z : B → Type uZ}
    [∀ b, Fintype (X b)] [∀ b, Countable (Y b)] [∀ b, Countable (Z b)]
    [∀ b, MeasurableSpace (X b)] [∀ b, MeasurableSpace (Y b)] [∀ b, MeasurableSpace (Z b)]
    [∀ b, MeasurableSingletonClass (X b)] [∀ b, MeasurableSingletonClass (Y b)]
    [∀ b, MeasurableSingletonClass (Z b)]
    (p : ∀ b, FiniteProbabilityWeights (X b)) (c : ∀ b, PMF (Y b)) (q : ∀ b, PMF (Z b))
    (f : ∀ b, X b → Y b × Z b)
    (h : ∀ b, (p b).toPMF.map (f b) = (c b).bind (fun y => (q b).map (fun z => (y, z)))) :
    (FiniteProbabilityWeights.pi p).toPMF.map (fun x b => f b (x b)) =
      (dependentProductPMF c).bind (fun y => (dependentProductPMF q).map
        (fun z b => (y b, z b))) := by
  have hp : (FiniteProbabilityWeights.pi p).toPMF =
      dependentProductPMF (fun b => (p b).toPMF) := FiniteProbabilityWeights.toPMF_pi p
  have hm := congrArg (fun r : PMF (∀ b, X b) => r.map (fun x b => f b (x b))) hp
  exact hm.trans (dependentProductPMF_pair_transport (fun b => (p b).toPMF) c q f h)

variable {B : Type*} [Fintype B] [DecidableEq B]
variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (c : B → NormalizedScalarCubeSource Empty)
variable (s : B → Fin n → NormalizedScalarCubeSource I)

theorem weightedModerateProductSource_pair_law :
    ((weightedModerateIntegerProductSource c s).toPMF).map
      (fun x b => (((x b).1 none : ℤ), fun j q => ((x b).2 j q : ℤ))) =
      (dependentProductPMF (fun b => (c b).source.toPMF.map (fun x => (x none : ℤ)))).bind
        (fun a => (dependentProductPMF (fun b =>
          (dependentProductPMF (fun j => (s b j).source.toPMF)).map
            (fun y j q => (y j q : ℤ)))).map (fun y b => (a b, y b))) := by
  apply finiteWeights_pi_pair_transport
    (X := fun b => IntegerScalarCubeBox Empty (c b).length ×
      (∀ j, IntegerScalarCubeBox I (s b j).length))
    (Y := fun _ => ℤ) (Z := fun _ => Fin n → Option I → ℤ)
    (fun b => weightedModerateIntegerSource (c b) (s b))
    (fun b => (c b).source.toPMF.map (fun x => (x none : ℤ)))
    (fun b => (dependentProductPMF (fun j => (s b j).source.toPMF)).map
      (fun y j q => (y j q : ℤ)))
    (fun b (x : IntegerScalarCubeBox Empty (c b).length ×
      (∀ j, IntegerScalarCubeBox I (s b j).length)) =>
        ((x.1 none : ℤ), fun j q => (x.2 j q : ℤ)))
  intro b
  simpa only [PMF.map_comp, Function.comp_def] using
    (weightedModerateSource_integer_pair_law (c b) (s b))

theorem weightedModerateProductSource_jet_sum_law
    (J : Finset (Finset I)) (offset : B → ℤ) (shift : J → ℤ) :
    ((weightedModerateIntegerProductSource c s).toPMF).map
      (weightedModerateIntegerJetSum c s J offset shift) =
      (dependentProductPMF (fun b => (c b).source.toPMF.map (fun x => (x none : ℤ)))).bind
        (fun a => (dependentProductPMF (fun b =>
          (dependentProductPMF (fun j => (s b j).source.toPMF)).map
            (fun y j q => (y j q : ℤ)))).map
              (fun y => shift + ∑ b, fun r : J => (offset b + a b) * integerBooleanBlockJet (y b) r)) := by
  have hp := congrArg (fun p : PMF (B → ℤ × (Fin n → Option I → ℤ)) =>
    p.map (fun z => shift + ∑ b, fun r : J =>
      (offset b + (z b).1) * integerBooleanBlockJet (z b).2 r))
    (weightedModerateProductSource_pair_law c s)
  rw [PMF.map_comp, PMF.map_bind] at hp
  change ((weightedModerateIntegerProductSource c s).toPMF).map
    (fun x => shift + ∑ b, fun r : J => (offset b + ((x b).1 none : ℤ)) *
      integerBooleanBlockJet (fun j q => ((x b).2 j q : ℤ)) r) = _
  simpa only [PMF.map_comp, Function.comp_def] using hp

end Erdos3

end

section

namespace Erdos3

open scoped Classical

universe uP uQ uV

theorem pmf_map_law_transport {X : Type uP} {Y : Type uQ} {Z : Type uV}
    (p : PMF X) (q : PMF Y) (f : X → Y) (g : Y → Z) (h : p.map f = q) :
    p.map (g ∘ f) = q.map g :=
  (PMF.map_comp f p g).symm.trans (congrArg (fun r : PMF Y => r.map g) h)

theorem integerScalarTuplePMF_congr {V α : Type*} [Fintype V] [Fintype α] [DecidableEq α]
    (L₁ L₂ : V → ℕ) (h₁ : ∀ v, 0 < L₁ v) (h₂ : ∀ v, 0 < L₂ v)
    (hL : L₁ = L₂) :
    (dependentProductPMF (fun v => (integerScalarCubeWeights α (L₁ v) (h₁ v)).toPMF)).map
      (fun x v q => (x v q : ℤ)) =
    (dependentProductPMF (fun v => (integerScalarCubeWeights α (L₂ v) (h₂ v)).toPMF)).map
      (fun x v q => (x v q : ℤ)) := by
  subst L₂
  rfl

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedFrozenTuple_single_block_marginal
    (a : {a : LayerSamplerAxis I n // grid a}) (b : B a.val) :
    ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (v : Fin (layerSamplerDegree I n a.val)) => u ⟨a, b, v⟩) =
      dependentProductPMF (fun v : Fin (layerSamplerDegree I n a.val) =>
        (integerScalarCubeWeights α (sides ⟨a.val, b, v⟩)
          (allocatedPrincipalSides_pos B U basis S ⟨a.val, b, v⟩)).toPMF) := by
  let w := fun k : PrincipalTupleIndex
    (fun d : {d // grid d} => B d.val) (fun d => layerSamplerDegree I n d.val) =>
      integerScalarCubeWeights α (sides ⟨k.1.val, k.2⟩)
        (allocatedPrincipalSides_pos B U basis S ⟨k.1.val, k.2⟩)
  exact finiteWeights_pi_marginal w (fun v => ⟨a, b, v⟩) (by intro v z h; simpa using h)

theorem allocatedFrozenTuple_single_block_integer_law
    (a : {a : LayerSamplerAxis I n // grid a}) (b : B a.val) :
    ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (v : Fin (layerSamplerDegree I n a.val)) q => (u ⟨a, b, v⟩ q : ℤ)) =
      (dependentProductPMF (fun v : Fin (layerSamplerDegree I n a.val) =>
        (integerScalarCubeWeights α (sides ⟨a.val, b, v⟩)
          (allocatedPrincipalSides_pos B U basis S ⟨a.val, b, v⟩)).toPMF)).map
            (fun x v q => (x v q : ℤ)) := by
  exact pmf_map_law_transport
    (allocatedFrozenTupleWeights (α := α) B U basis S).toPMF
    (dependentProductPMF (fun v : Fin (layerSamplerDegree I n a.val) =>
      (integerScalarCubeWeights α (sides ⟨a.val, b, v⟩)
        (allocatedPrincipalSides_pos B U basis S ⟨a.val, b, v⟩)).toPMF))
    (fun u (v : Fin (layerSamplerDegree I n a.val)) => u ⟨a, b, v⟩)
    (fun x v q => (x v q : ℤ))
    (allocatedFrozenTuple_single_block_marginal (α := α) B U basis S a b)

theorem allocatedFrozenTuple_active_block_law (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (hgrid : grid ⟨j, Sum.inr i⟩) (b : B ⟨j, Sum.inr i⟩) :
    ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (v : Fin (j.val + 1)) q => (u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩ q : ℤ)) =
      (dependentProductPMF (fun _ : Fin (j.val + 1) =>
        (integerScalarCubeWeights α S.value S.positive).toPMF)).map
          (fun x v q => (x v q : ℤ)) := by
  exact (allocatedFrozenTuple_single_block_integer_law (α := α) B U basis S
    ⟨⟨j, Sum.inr i⟩, hgrid⟩ b).trans
      (integerScalarTuplePMF_congr
        (fun v => sides ⟨⟨j, Sum.inr i⟩, b, v⟩) (fun _ => S.value)
        (fun v => allocatedPrincipalSides_pos B U basis S ⟨⟨j, Sum.inr i⟩, b, v⟩)
        (fun _ => S.positive)
        (funext (fun v => allocatedPrincipalSides_active B U basis S j i hactive b v)))

private theorem normalizedIntegerTupleLaw
    {n L : ℕ} (hL : 0 < L) (hsize : Fintype.card α + 1 ≤ L) :
    (dependentProductPMF (fun _ : Fin n =>
      (integerScalarCubeWeights α L hL).toPMF)).map (fun x v q => (x v q : ℤ)) =
    (dependentProductPMF (fun v => ((normalizedUniformTupleSources
      (fun _ : Fin n => L) (fun _ => hL) (fun _ => hsize)) v).source.toPMF)).map
      (fun x v q => (x v q : ℤ)) := by
  exact pmf_map_congr_law
    (fun (x : ∀ _ : Fin n, IntegerScalarCubeBox α L) v q => (x v q : ℤ))
      (normalizedUniformTupleSources_law
        (fun _ : Fin n => L) (fun _ => hL) (fun _ => hsize)).symm

theorem allocatedFrozenTuple_active_normalized_block_law (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (hgrid : grid ⟨j, Sum.inr i⟩) (b : B ⟨j, Sum.inr i⟩)
    (hsize : Fintype.card α + 1 ≤ S.value) :
    ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (v : Fin (j.val + 1)) q => (u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩ q : ℤ)) =
      (dependentProductPMF (fun v => ((normalizedUniformTupleSources
        (fun _ : Fin (j.val + 1) => S.value) (fun _ => S.positive) (fun _ => hsize)) v).source.toPMF)).map
          (fun x v q => (x v q : ℤ)) := by
  exact (allocatedFrozenTuple_active_block_law (α := α) B U basis S j i hactive hgrid b).trans
    (normalizedIntegerTupleLaw (n := j.val + 1) S.positive hsize)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedFrozenTuple_active_axis_normalized_law (j : Fin m) (i : Fin (n j))
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hsize : Fintype.card α + 1 ≤ S.value) :
    ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) q =>
        (u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩ q : ℤ)) =
      dependentProductPMF (fun _ : B ⟨j, Sum.inr i⟩ =>
        (dependentProductPMF (fun v => ((normalizedUniformTupleSources
          (fun _ : Fin (j.val + 1) => S.value) (fun _ => S.positive) (fun _ => hsize)) v).source.toPMF)).map
            (fun x v q => (x v q : ℤ))) := by
  have hs : ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
      (fun u (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) q =>
        (u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩ q : ℤ)) =
      (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        dependentProductPMF (fun v : Fin (j.val + 1) =>
          (integerScalarCubeWeights α (sides ⟨⟨j, Sum.inr i⟩, b, v⟩)
            (allocatedPrincipalSides_pos B U basis S ⟨⟨j, Sum.inr i⟩, b, v⟩)).toPMF))).map
              (fun x b v q => (x b v q : ℤ)) :=
    pmf_map_law_transport
      (allocatedFrozenTupleWeights (α := α) B U basis S).toPMF
      (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        dependentProductPMF (fun v : Fin (j.val + 1) =>
          (integerScalarCubeWeights α (sides ⟨⟨j, Sum.inr i⟩, b, v⟩)
            (allocatedPrincipalSides_pos B U basis S ⟨⟨j, Sum.inr i⟩, b, v⟩)).toPMF)))
      (fun u (b : B ⟨j, Sum.inr i⟩) (v : Fin (j.val + 1)) =>
        u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩)
      (fun x b v q => (x b v q : ℤ))
      (allocatedFrozenTuple_block_marginal (α := α) B U basis S
        ⟨⟨j, Sum.inr i⟩, hgrid⟩)
  refine hs.trans ((dependentProductPMF_map
    (fun b : B ⟨j, Sum.inr i⟩ => dependentProductPMF (fun v : Fin (j.val + 1) =>
      (integerScalarCubeWeights α (sides ⟨⟨j, Sum.inr i⟩, b, v⟩)
        (allocatedPrincipalSides_pos B U basis S ⟨⟨j, Sum.inr i⟩, b, v⟩)).toPMF))
    (fun _ x v q => (x v q : ℤ))).trans ?_)
  apply congrArg (fun p : B ⟨j, Sum.inr i⟩ → PMF (Fin (j.val + 1) → Option α → ℤ) =>
    dependentProductPMF p)
  funext b
  exact (integerScalarTuplePMF_congr
    (fun v => sides ⟨⟨j, Sum.inr i⟩, b, v⟩) (fun _ => S.value)
    (fun v => allocatedPrincipalSides_pos B U basis S ⟨⟨j, Sum.inr i⟩, b, v⟩)
    (fun _ => S.positive)
    (funext (fun v => allocatedPrincipalSides_active B U basis S j i hactive b v))).trans
      (normalizedIntegerTupleLaw (n := j.val + 1) S.positive hsize)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
variable (b : B ⟨j, Sum.inr i⟩)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (hsize : Fintype.card α + 1 ≤ S.value)

local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "usources" => normalizedUniformTupleSources
  (fun _ : Fin (j.val + 1) => S.value) (fun _ => S.positive) (fun _ => hsize)
local notation "pcoeff" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientSlot (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) b)

theorem allocatedActiveBlockSource_pair_law :
    ((weightedModerateIntegerSource csource usources).toPMF).map
      (fun x => ((x.1 none : ℤ), fun v q => (x.2 v q : ℤ))) =
      (pcoeff).bind (fun a => ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
        (fun u => (a, fun v : Fin (j.val + 1) => fun q =>
          (u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩ q : ℤ)))) := by
  rw [weightedModerateSource_integer_pair_law,
    allocatedPrincipalNormalizedSource_law B U basis hR hσ S j i hactive b]
  have hp := congrArg (fun p : PMF (Fin (j.val + 1) → Option α → ℤ) =>
    (pcoeff).bind (fun a => p.map (fun y => (a, y))))
    (allocatedFrozenTuple_active_normalized_block_law B U basis S j i hactive hgrid b hsize).symm
  simpa only [PMF.map_comp, Function.comp_def] using hp

theorem allocatedActiveBlockSource_jet_law (rows : Finset (Finset α)) :
    ((weightedModerateIntegerSource csource usources).toPMF).map
      (weightedModerateIntegerBlock csource usources rows 0) =
      (pcoeff).bind (fun a => ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
        (fun u (r : rows) => a * integerBooleanBlockJet
          (fun v : Fin (j.val + 1) => fun q =>
            (u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩ q : ℤ)) r)) := by
  have hp := congrArg (fun p : PMF (ℤ × (Fin (j.val + 1) → Option α → ℤ)) =>
    p.map (fun ay (r : rows) => ay.1 * integerBooleanBlockJet ay.2 r))
    (allocatedActiveBlockSource_pair_law B U basis hR hσ S j i hactive hgrid b hsize)
  rw [PMF.map_comp, PMF.map_bind] at hp
  change ((weightedModerateIntegerSource csource usources).toPMF).map
    (fun x (r : rows) => (0 + (x.1 none : ℤ)) *
      integerBooleanBlockJet (fun v q => (x.2 v q : ℤ)) r) = _
  simpa only [PMF.map_comp, Function.comp_def, zero_add] using hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (hsize : Fintype.card α + 1 ≤ S.value)

local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "usources" => normalizedUniformTupleSources
  (fun _ : Fin (j.val + 1) => S.value) (fun _ => S.positive) (fun _ => hsize)

theorem allocatedActiveAxisSource_jet_sum_law (rows : Finset (Finset α)) (shift : rows → ℤ) :
    ((weightedModerateIntegerProductSource
      (fun _ : B ⟨j, Sum.inr i⟩ => csource) (fun _ => usources)).toPMF).map
        (weightedModerateIntegerJetSum (fun _ => csource) (fun _ => usources)
          rows (fun _ => 0) shift) =
      (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))).bind
            (fun a => ((allocatedFrozenTupleWeights (α := α) B U basis S).toPMF).map
              (fun u => shift + ∑ b, fun r : rows => a b * integerBooleanBlockJet
                (fun v : Fin (j.val + 1) => fun q =>
                  (u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩ q : ℤ)) r)) := by
  have hp := weightedModerateProductSource_jet_sum_law
    (fun _ : B ⟨j, Sum.inr i⟩ => csource) (fun _ => usources) rows (fun _ => 0) shift
  have hc :
      (dependentProductPMF (fun _ : B ⟨j, Sum.inr i⟩ =>
        (csource).source.toPMF.map (fun x => (x none : ℤ)))) =
      dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b)) :=
    congrArg (fun p : B ⟨j, Sum.inr i⟩ → PMF ℤ => dependentProductPMF p)
      (funext (fun b => allocatedPrincipalNormalizedSource_law B U basis hR hσ S j i hactive b))
  rw [hc] at hp
  refine hp.trans ?_
  have ht := congrArg
    (fun p : PMF (B ⟨j, Sum.inr i⟩ → Fin (j.val + 1) → Option α → ℤ) =>
      (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))).bind
        (fun a => p.map (fun y => shift + ∑ b, fun r : rows =>
          a b * integerBooleanBlockJet (y b) r)))
    (allocatedFrozenTuple_active_axis_normalized_law B U basis S j i hactive hgrid hsize).symm
  simpa only [PMF.map_comp, Function.comp_def, zero_add] using ht

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineModeratePlateauModel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

variable {A J : Type*} [Fintype A] [Fintype J]
variable (D : A → ℕ) [∀ a, NeZero (D a)] (frequency : A → J → ℤ)
variable (coefficient : A → ℂ) (mode : A → (J → ℝ) → ℂ)

noncomputable def finiteResidueModeModel (residue : ∀ a, J → ZMod (D a)) (x : J → ℝ) : ℂ :=
  ∑ a, coefficient a * (star (rationalGridPhase (D a) (frequency a) (residue a)) * mode a x)

theorem finiteResidueModeModel_norm {C : ℝ}
    (hcap : (∑ a, ‖coefficient a‖) ≤ C) (hmode : ∀ a x, ‖mode a x‖ ≤ 1)
    (residue : ∀ a, J → ZMod (D a)) (x : J → ℝ) :
    ‖finiteResidueModeModel D frequency coefficient mode residue x‖ ≤ C := by
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun a _ => ?_)).trans hcap
  rw [norm_mul, norm_mul, norm_star, rationalGridPhase_norm, one_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hmode a x)

theorem finiteResidueModeModel_lipschitz (C L : ℝ≥0)
    (hcap : (∑ a, ‖coefficient a‖) ≤ C) (hmode : ∀ a, LipschitzWith L (mode a))
    (residue : ∀ a, J → ZMod (D a)) :
    LipschitzWith (C * L) (finiteResidueModeModel D frequency coefficient mode residue) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  unfold finiteResidueModeModel
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, ‖coefficient a * (star (rationalGridPhase (D a) (frequency a) (residue a)) * mode a x) -
        coefficient a * (star (rationalGridPhase (D a) (frequency a) (residue a)) * mode a y)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ a, ‖coefficient a‖ * ((L : ℝ) * dist x y) := by
      apply Finset.sum_le_sum
      intro a _
      rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, norm_star, rationalGridPhase_norm, one_mul]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using (hmode a).dist_le_mul x y) (norm_nonneg _)
    _ = (∑ a, ‖coefficient a‖) * ((L : ℝ) * dist x y) := (Finset.sum_mul _ _ _).symm
    _ ≤ (C : ℝ) * ((L : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_right hcap (mul_nonneg L.coe_nonneg dist_nonneg)
    _ = _ := by rw [NNReal.coe_mul, mul_assoc]

theorem finiteResidueModeModel_residue_card [DecidableEq A] [DecidableEq J]
    (Q : ℕ) (hQ : ∀ a, D a ≤ Q) :
    Fintype.card (∀ a, J → ZMod (D a)) ≤ Q ^ (Fintype.card A * Fintype.card J) := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, ZMod.card]
  calc
    ∏ a, D a ^ Fintype.card J ≤ ∏ _a : A, Q ^ Fintype.card J :=
      Finset.prod_le_prod (fun a _ => Nat.pow_le_pow_left (hQ a) _)
    _ = Q ^ (Fintype.card A * Fintype.card J) := by
      simp only [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

noncomputable def weightedAffineModerateIntegerBlock {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (u : Fin n → Option I → ℤ) (v : Fin n → Option I → ℕ)
    (J : Finset (Finset I)) (offset : ℤ)
    (x : IntegerScalarCubeBox Empty c.length × (∀ j, IntegerScalarCubeBox I (s j).length)) : J → ℤ :=
  fun S => (offset + (x.1 none : ℤ)) * integerBooleanBlockJet (fun j => affineIntegerCubeCoordinates (u j) (v j) (fun r => (x.2 j r : ℤ))) S

theorem weightedAffineModerateGridCoefficient_eq_image {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (u : Fin n → Option I → ℤ) (v : Fin n → Option I → ℕ)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : ℤ) (k : J → Fin M) :
    integerGridCoefficient (weightedModerateIntegerSource c s) (weightedAffineModerateIntegerBlock c s u v J offset) M k =
      weightedAffineModerateGridCoefficient c s (fun j i => (u j i : ℝ)) v (offset : ℝ) M J k := by
  unfold integerGridCoefficient weightedModerateIntegerSource
  rw [FiniteProbabilityWeights.complexMean_prod]
  change c.source.complexMean _ = c.source.complexMean _
  congr 1
  funext z
  congr 1
  funext x
  rw [rectangularGridCharacter_eq]
  simp only [weightedAffineModerateIntegerBlock, integerBooleanBlockJet_scaled_pairing]
  simp only [affineIntegerCubeCoordinates, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  rfl

noncomputable def weightedAffineModerateIntegerJetSum {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (J : Finset (Finset I)) (offset : B → ℤ) (shift : J → ℤ)
    (x : ∀ b, IntegerScalarCubeBox Empty (c b).length × (∀ j, IntegerScalarCubeBox I (s b j).length)) : J → ℤ :=
  shift + ∑ b, weightedAffineModerateIntegerBlock (c b) (s b) (u b) (v b) J (offset b) (x b)

theorem weightedAffineModerateIntegerJetSum_coefficient {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (shift : J → ℤ) (k : J → Fin M) :
    integerGridCoefficient (weightedModerateIntegerProductSource c s)
      (weightedAffineModerateIntegerJetSum c s u v J offset shift) M k =
        rectangularGridCharacter M k shift * ∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M J k := by
  have h := independent_integerGridCoefficient (fun b => weightedModerateIntegerSource (c b) (s b))
    (fun b => weightedAffineModerateIntegerBlock (c b) (s b) (u b) (v b) J (offset b)) shift M k
  unfold weightedModerateIntegerProductSource weightedAffineModerateIntegerJetSum
  simpa only [weightedAffineModerateGridCoefficient_eq_image] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem containedProgressionCoordinate_mem {L H step : ℕ} (c z : ℤ)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (hz : z ∈ Finset.Ico (0 : ℤ) (H : ℤ)) :
    c + (step : ℤ) * z ∈ Finset.Ico (0 : ℤ) (L : ℤ) := by
  apply hsubset
  rw [integerProgressionSupport, mem_translateSupport]
  exact Finset.mem_image.mpr ⟨z, hz, by change (step : ℤ) * z = _; ring⟩

theorem NormalizedScalarCubeSource.source_cube {I : Type*} [Fintype I] [DecidableEq I]
    (s : NormalizedScalarCubeSource I) (x : IntegerScalarCubeBox I s.length)
    (hx : s.source.weight x ≠ 0) : IntegerScalarCube s.length (fun i => (x i : ℤ)) := by
  have hb : s.baseLaw.weight x ≠ 0 := (mul_ne_zero_iff.mp hx).1
  have hp := lt_of_le_of_ne (s.baseLaw.nonneg x) hb.symm
  rw [NormalizedScalarCubeSource.baseLaw, scalarCubeResidueWeights,
    FiniteProbabilityWeights.condition_weight_pos_iff] at hp
  have h1 := hp.2
  rw [integerScalarCubeWeights, FiniteProbabilityWeights.condition_weight_pos_iff] at h1
  exact (mem_integerScalarCubeSet s.length x).mp h1.1

theorem containedProgressionCoordinate_bound {I : Type*} [Fintype I] [DecidableEq I]
    {L H step : ℕ} (c : ℤ)
    (hsubset : integerProgressionSupport c (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ))
    (x : IntegerScalarCubeBox I H) (hx : IntegerScalarCube H (fun i => (x i : ℤ))) (i : Option I) :
    |(if i = none then c else 0) + (step : ℤ) * (x i : ℤ)| ≤ L := by
  have hb := integerScalarCube_coordinates (integerScalarCube_progression c hsubset _ hx) i
  exact abs_le.mpr ⟨hb.1.le, hb.2.le⟩

theorem weightedAffineModerateIntegerJetSum_box_bound
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (T : ℕ) (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hvol : ∀ b, ((c b).length : ℝ) * (T : ℝ) ^ n ≤ A * K)
    (shift : rows → ℤ)
    (x : ∀ b, IntegerScalarCubeBox Empty (c b).length × (∀ j, IntegerScalarCubeBox I (s b j).length))
    (hcoord : ∀ b j i,
      |affineIntegerCubeCoordinates (u b j) (v b j) (fun i => ((x b).2 j i : ℤ)) i| ≤ T)
    (t : rows) :
    |(weightedAffineModerateIntegerJetSum c s u v rows (fun _ => 0) shift x t : ℝ) - shift t| ≤
      blockJetScaleBound (Fintype.card I) n (Fintype.card B) A * K := by
  have hb (b : B) : |weightedAffineModerateIntegerBlock (c b) (s b) (u b) (v b) rows 0 (x b) t| ≤
      ((c b).length : ℤ) * ((2 : ℤ) ^ t.val.card *
        ∏ _j : Fin n, ((Fintype.card I + 1 : ℕ) : ℤ) * T) := by
    unfold weightedAffineModerateIntegerBlock
    rw [zero_add, abs_mul]
    exact mul_le_mul (integerScalarCubeBox_coordinate_abs (x b).1 none)
      (integerBooleanBlockJet_bound _ (fun _ => T) (fun j i => hcoord b j i) t)
      (abs_nonneg _) (Nat.cast_nonneg _)
  have hs : |weightedAffineModerateIntegerJetSum c s u v rows (fun _ => 0) shift x t - shift t| ≤
      ∑ b, ((c b).length : ℤ) * ((2 : ℤ) ^ t.val.card *
        ∏ _j : Fin n, ((Fintype.card I + 1 : ℕ) : ℤ) * T) := by
    simp only [weightedAffineModerateIntegerJetSum, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => hb b))
  have hs' : |(weightedAffineModerateIntegerJetSum c s u v rows (fun _ => 0) shift x t : ℝ) - shift t| ≤
      ∑ b, ((c b).length : ℝ) * ((2 : ℝ) ^ t.val.card *
        (((Fintype.card I + 1 : ℕ) : ℝ) ^ n * (T : ℝ) ^ n)) := by
    have hh : |(weightedAffineModerateIntegerJetSum c s u v rows (fun _ => 0) shift x t : ℝ) - shift t| ≤
        ∑ b, ((c b).length : ℝ) * ((2 : ℝ) ^ t.val.card *
          ∏ _j : Fin n, ((Fintype.card I + 1 : ℕ) : ℝ) * T) := by
      exact_mod_cast hs
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
  apply hs'.trans
  calc
    _ = ∑ b, (2 : ℝ) ^ t.val.card * ((Fintype.card I + 1 : ℕ) : ℝ) ^ n *
        (((c b).length : ℝ) * (T : ℝ) ^ n) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ ≤ ∑ _b : B, (2 : ℝ) ^ n * ((Fintype.card I + 1 : ℕ) : ℝ) ^ n * (A * K) := by
      apply Finset.sum_le_sum
      intro b _
      apply (mul_le_mul_of_nonneg_left (hvol b) (by positivity)).trans
      have hp := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hrows t t.property)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (by positivity)) (mul_nonneg hA hK)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, blockJetScaleBound]
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {B : Type*} [Fintype B] [DecidableEq B]
variable {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
variable (c : B → NormalizedScalarCubeSource Empty)
variable (s : B → Fin n → NormalizedScalarCubeSource I)

theorem weightedAffineModerateProductSource_jet_sum_law
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (J : Finset (Finset I)) (offset : B → ℤ) (shift : J → ℤ) :
    ((weightedModerateIntegerProductSource c s).toPMF).map
      (weightedAffineModerateIntegerJetSum c s u v J offset shift) =
      (dependentProductPMF (fun b => (c b).source.toPMF.map (fun x => (x none : ℤ)))).bind
        (fun a => (dependentProductPMF (fun b =>
          (dependentProductPMF (fun j => (s b j).source.toPMF)).map
            (fun y j q => (y j q : ℤ)))).map
              (fun y => shift + ∑ b, fun r : J => (offset b + a b) * integerBooleanBlockJet (fun j => affineIntegerCubeCoordinates (u b j) (v b j) (y b j)) r)) := by
  have hp := congrArg (fun p : PMF (B → ℤ × (Fin n → Option I → ℤ)) =>
    p.map (fun z => shift + ∑ b, fun r : J =>
      (offset b + (z b).1) * integerBooleanBlockJet (fun j => affineIntegerCubeCoordinates (u b j) (v b j) ((z b).2 j)) r))
    (weightedModerateProductSource_pair_law c s)
  rw [PMF.map_comp, PMF.map_bind] at hp
  change ((weightedModerateIntegerProductSource c s).toPMF).map
    (fun x => shift + ∑ b, fun r : J => (offset b + ((x b).1 none : ℤ)) *
      integerBooleanBlockJet (fun j => affineIntegerCubeCoordinates (u b j) (v b j) (fun q => ((x b).2 j q : ℤ))) r) = _
  simpa only [PMF.map_comp, Function.comp_def] using hp

theorem weightedAffineModerateProductSource_affine_law
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (J : Finset (Finset I)) (offset : B → ℤ) (shift : J → ℤ) :
    (weightedModerateIntegerProductSource c s).toPMF.map
      (weightedAffineModerateIntegerJetSum c s u v J offset shift) =
      (dependentProductPMF (fun b => (c b).source.toPMF.map (fun x => (x none : ℤ)))).bind
        (fun a => (dependentProductPMF (fun b =>
          (dependentProductPMF (fun j => (s b j).source.toPMF)).map
            (fun y j => affineIntegerCubeCoordinates (u b j) (v b j) (fun i => (y j i : ℤ))))).map
              (fun y => shift + ∑ b, fun r : J => (offset b + a b) * integerBooleanBlockJet (y b) r)) := by
  have hm := dependentProductPMF_map
    (fun b => (dependentProductPMF (fun j => (s b j).source.toPMF)).map
      (fun y j i => (y j i : ℤ)))
    (fun b y j => affineIntegerCubeCoordinates (u b j) (v b j) (y j))
  simp only [PMF.map_comp, Function.comp_def] at hm
  have ht := congrArg (fun p : PMF (B → Fin n → Option I → ℤ) =>
    (dependentProductPMF (fun b => (c b).source.toPMF.map (fun x => (x none : ℤ)))).bind
      (fun a => p.map (fun y => shift + ∑ b, fun r : J =>
        (offset b + a b) * integerBooleanBlockJet (y b) r))) hm
  refine (weightedAffineModerateProductSource_jet_sum_law c s u v J offset shift).trans ?_
  simpa only [PMF.map_comp, Function.comp_def] using ht

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem affineWeightedCubeIntegerSum_box_bound
    {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I] {n : ℕ}
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (T : ℕ) (rows : Finset (Finset I)) (hrows : ∀ t ∈ rows, t.card ≤ n + 1)
    {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hvol : (T : ℝ) ^ (n + 1) ≤ A * K)
    (shift : rows → ℤ) (x : ∀ b j, IntegerScalarCubeBox I (s b j).length)
    (hcoord : ∀ b j i,
      |affineIntegerCubeCoordinates (u b j) (v b j) (fun i => (x b j i : ℤ)) i| ≤ T)
    (t : rows) :
    |(affineWeightedCubeIntegerSum s u v rows shift x t : ℝ) - shift t| ≤
      blockJetScaleBound (Fintype.card I) (n + 1) (Fintype.card B) A * K := by
  have hs : |affineWeightedCubeIntegerSum s u v rows shift x t - shift t| ≤
      ∑ _b : B, (2 : ℤ) ^ t.val.card *
        ∏ _j : Fin (n + 1), ((Fintype.card I + 1 : ℕ) : ℤ) * T := by
    simp only [affineWeightedCubeIntegerSum, Pi.add_apply, Finset.sum_apply, add_sub_cancel_left]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    exact Finset.sum_le_sum (fun b _ =>
      integerBooleanBlockJet_bound _ (fun _ => T) (fun j i => hcoord b j i) t)
  have hs' : |(affineWeightedCubeIntegerSum s u v rows shift x t : ℝ) - shift t| ≤
      ∑ _b : B, (2 : ℝ) ^ t.val.card *
        (((Fintype.card I + 1 : ℕ) : ℝ) ^ (n + 1) * (T : ℝ) ^ (n + 1)) := by
    have hh : |(affineWeightedCubeIntegerSum s u v rows shift x t : ℝ) - shift t| ≤
        ∑ _b : B, (2 : ℝ) ^ t.val.card *
          ∏ _j : Fin (n + 1), ((Fintype.card I + 1 : ℕ) : ℝ) * T := by exact_mod_cast hs
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
  apply hs'.trans
  calc
    _ ≤ ∑ _b : B, (2 : ℝ) ^ (n + 1) * ((Fintype.card I + 1 : ℕ) : ℝ) ^ (n + 1) * (A * K) := by
      apply Finset.sum_le_sum
      intro b _
      rw [← mul_assoc]
      apply (mul_le_mul_of_nonneg_left hvol (by positivity)).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hrows t t.property)) (by positivity))
        (mul_nonneg hA hK)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, blockJetScaleBound]
      ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def weightedAffineModerateGridApproximation {B : Type*} [Fintype B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (shift z : J → ℤ)
    (S : Finset (J → Fin M)) : ℂ :=
  ((K : ℂ) / M) ^ J.card * ∑ k ∈ S,
    (∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M J k) *
      (rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z))

theorem weightedAffineModerateGridDensity_fourier {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (shift z : J → ℤ) :
    (integerGridDensity (weightedModerateIntegerProductSource c s)
      (weightedAffineModerateIntegerJetSum c s u v J offset shift) K M z : ℂ) =
        weightedAffineModerateGridApproximation c s u v K M J offset shift z Finset.univ := by
  rw [integerGridDensity_fourier]
  simp only [weightedAffineModerateGridApproximation, Fintype.card_coe]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [weightedAffineModerateIntegerJetSum_coefficient]
  ring

theorem weightedAffineModerateGridDensity_error_of_tail {B : Type*} [Fintype B] [DecidableEq B]
    {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (S : Finset (J → Fin M))
    {ε : ℝ} (htail : spectrumTail S (fun k =>
      ‖∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M J k‖) ≤ ε)
    (shift z : J → ℤ) :
    ‖(integerGridDensity (weightedModerateIntegerProductSource c s)
        (weightedAffineModerateIntegerJetSum c s u v J offset shift) K M z : ℂ) -
      weightedAffineModerateGridApproximation c s u v K M J offset shift z S‖ ≤ ((K : ℝ) / M) ^ J.card * ε := by
  let ψ k := rectangularGridCharacter M k shift * star (rectangularGridCharacter M k z)
  have hψ k : ‖ψ k‖ ≤ 1 := by
    simp only [ψ, norm_mul, norm_star, rectangularGridCharacter_norm, one_mul, le_refl]
  have hb := (finite_series_truncation_le S
    (fun k => ∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M J k) ψ hψ).trans htail
  rw [weightedAffineModerateGridDensity_fourier]
  unfold weightedAffineModerateGridApproximation
  rw [← mul_sub, norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {B I T : Type*} [Fintype B] [Fintype I] [DecidableEq I]
variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
variable {n K M : ℕ} [NeZero M]
variable (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
variable (u : B → Fin n → Option I → ℤ) (v : B → Fin n → Option I → ℕ)
variable (offset : B → ℤ)

noncomputable def weightedAffineModeratePlateauApproximation (K : ℕ) (H : ℝ)
    (rows : Finset (Finset I)) (shift z : rows → ℤ) (F : Finset (rows → Fin M)) : ℂ :=
  (normalizedSupportPlateau H (fun t => ((z t : ℝ) - shift t) / K) : ℂ) *
    weightedAffineModerateGridApproximation c s u v K M rows offset shift z F

theorem weightedAffineModeratePlateauApproximation_split_periods
    (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I)) (shift z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K) :
    weightedAffineModeratePlateauApproximation c s u v offset K H rows shift z F =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M rows k) *
          (rationalGridPhase (D k) (a k) (integerGridResidue (D k) (shift - z)) *
            plateauFourierMode H (fun t => -ω k t) (fun t => ((z t : ℝ) - shift t) / K)) := by
  unfold weightedAffineModeratePlateauApproximation weightedAffineModerateGridApproximation
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← plateau_grid_character_split H hK k (a k) (ω k) (hfreq k hk) shift z]
  ring

theorem weightedAffineModeratePlateauMixture_expansion
    (p : PMF T) (hK : 0 < K) (H : ℝ) (rows : Finset (Finset I))
    (shift : T → rows → ℤ) (z : rows → ℤ)
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K) :
    (∫ zeta, weightedAffineModeratePlateauApproximation c s u v offset K H rows (shift zeta) z F ∂p.toMeasure) =
      ((K : ℂ) / M) ^ rows.card * ∑ k ∈ F,
        (∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M rows k) *
          (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
            plateauModeMixture p H (D k) K (a k) (ω k) shift (fun t => (z t : ℝ) / K)) := by
  simp_rw [weightedAffineModeratePlateauApproximation_split_periods c s u v offset hK H rows _ z F D a ω hfreq]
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

noncomputable def weightedAffinePlateauModeCoefficient (K M : ℕ) (rows : Finset (Finset I))
    (k : rows → Fin M) : ℂ :=
  ((K : ℂ) / M) ^ rows.card *
    ∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M rows k

omit [NeZero M] in
theorem weightedAffinePlateauModeCoefficient_sum_le (rows : Finset (Finset I))
    (F : Finset (rows → Fin M)) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M rows k‖) ≤ C) :
    (∑ k : F, ‖weightedAffinePlateauModeCoefficient c s u v offset K M rows k‖) ≤ C := by
  rw [← Finset.sum_subtype F (fun _ => Iff.rfl)
    (fun k => ‖weightedAffinePlateauModeCoefficient c s u v offset K M rows k‖)]
  simp only [weightedAffinePlateauModeCoefficient, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, ← Finset.mul_sum]
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  apply (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans hcap) (by positivity)).trans
  exact mul_le_of_le_one_left hC hscale

noncomputable def weightedAffinePlateauModeModel (p : PMF T) (H : ℝ) (K : ℕ)
    (rows : Finset (Finset I)) (F : Finset (rows → Fin M))
    (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (shift : T → rows → ℤ) (residue : ∀ k : F, rows → ZMod (D k)) (x : rows → ℝ) : ℂ :=
  finiteResidueModeModel (fun k : F => D k) (fun k => a k)
    (fun k => weightedAffinePlateauModeCoefficient c s u v offset K M rows k)
    (fun k => plateauModeMixture p H (D k) K (a k) (ω k) shift) residue x

theorem weightedAffinePlateauModeModel_grid_value (p : PMF T) (hK : 0 < K) (H : ℝ)
    (rows : Finset (Finset I)) (F : Finset (rows → Fin M))
    (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K)
    (shift : T → rows → ℤ) (z : rows → ℤ) :
    (∫ zeta, weightedAffineModeratePlateauApproximation c s u v offset K H rows (shift zeta) z F ∂p.toMeasure) =
      weightedAffinePlateauModeModel c s u v offset p H K rows F D a ω shift
        (fun k => integerGridResidue (D k) z) (fun t => (z t : ℝ) / K) := by
  rw [weightedAffineModeratePlateauMixture_expansion c s u v offset p hK H rows shift z F D a ω hfreq]
  let term (k : rows → Fin M) := weightedAffinePlateauModeCoefficient c s u v offset K M rows k *
    (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
      plateauModeMixture p H (D k) K (a k) (ω k) shift (fun t => (z t : ℝ) / K))
  calc
    _ = ∑ k ∈ F, term k := by
      simp only [term, weightedAffinePlateauModeCoefficient, Finset.mul_sum, mul_assoc]
    _ = ∑ k : F, term k := Finset.sum_subtype F (fun _ => Iff.rfl) term
    _ = _ := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedPlateauSiteApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {A : Type*} [Fintype A] {I : A → Type*} [∀ a, Fintype (I a)]

theorem sigma_sum_coefficient_norm_le (w : A → ℂ) (c : ∀ a, I a → ℂ)
    {C B : ℝ} (hB : 0 ≤ B) (hw : (∑ a, ‖w a‖) ≤ C)
    (hc : ∀ a, (∑ i, ‖c a i‖) ≤ B) :
    (∑ p : Σ a, I a, ‖w p.1 * c p.1 p.2‖) ≤ C * B := by
  rw [Fintype.sum_sigma]
  simp only [norm_mul, ← Finset.mul_sum]
  calc
    _ ≤ ∑ a, ‖w a‖ * B :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hc a) (norm_nonneg _))
    _ = (∑ a, ‖w a‖) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ C * B := mul_le_mul_of_nonneg_right hw hB

theorem sigma_sum_approximation_error (w g : A → ℂ) (c v : ∀ a, I a → ℂ)
    {C ε : ℝ} (hε : 0 ≤ ε) (hw : (∑ a, ‖w a‖) ≤ C)
    (he : ∀ a, ‖g a - ∑ i, c a i * v a i‖ ≤ ε) :
    ‖(∑ a, w a * g a) -
      ∑ p : Σ a, I a, (w p.1 * c p.1 p.2) * v p.1 p.2‖ ≤ C * ε := by
  rw [Fintype.sum_sigma]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, ‖w a * g a - w a * ∑ i, c a i * v a i‖ := norm_sum_le _ _
    _ ≤ ∑ a, ‖w a‖ * ε := by
      apply Finset.sum_le_sum
      intro a _
      rw [← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (he a) (norm_nonneg _)
    _ = (∑ a, ‖w a‖) * ε := (Finset.sum_mul _ _ _).symm
    _ ≤ C * ε := mul_le_mul_of_nonneg_right hw hε

theorem sigma_partition_card_le {S : Type*} [Fintype S] [DecidableEq S]
    (n : A → ℕ) {B : ℝ} (hn : ∀ a, (n a : ℝ) ≤ B) :
    (Fintype.card (Σ a, S → Fin (n a)) : ℝ) ≤ Fintype.card A * B ^ Fintype.card S := by
  simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Nat.cast_sum, Nat.cast_pow]
  calc
    _ ≤ ∑ _a : A, B ^ Fintype.card S := by
      apply Finset.sum_le_sum
      intro a _
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hn a) _
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {T K L S U : Type*} [Fintype T] [Fintype K] [Fintype L] [Fintype S]
variable (c : T → ℂ) (a : K → L → ℂ)
variable (g : T → S → U → ℂ) (f : K → L → S → U → ℂ) (v : S → U)

theorem finiteSitePrefactor_substitution_identity :
    (∑ t, c t * ((∑ k, ∑ l, a k l * ∏ s, f k l s (v s)) * ∏ s, g t s (v s))) =
      ∑ t, ∑ k, ∑ l, (c t * a k l) * ∏ s, g t s (v s) * f k l s (v s) := by
  simp only [Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem finiteSitePrefactor_substitution_error (P : ℂ) {ε : ℝ}
    (hg : ∀ t s u, ‖g t s u‖ ≤ 1)
    (he : ‖P - ∑ k, ∑ l, a k l * ∏ s, f k l s (v s)‖ ≤ ε) :
    ‖(∑ t, c t * (P * ∏ s, g t s (v s))) -
      ∑ t, ∑ k, ∑ l, (c t * a k l) * ∏ s, g t s (v s) * f k l s (v s)‖ ≤
        (∑ t, ‖c t‖) * ε := by
  rw [← finiteSitePrefactor_substitution_identity c a g f v, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ t, ‖c t‖ * ε := by
      apply Finset.sum_le_sum
      intro t _
      rw [← mul_sub, ← sub_mul, norm_mul, norm_mul]
      have hp : ‖∏ s, g t s (v s)‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun s _ => hg t s (v s))
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans (by simpa using he)) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem finiteSitePrefactor_coefficient_mass :
    (∑ t, ∑ k, ∑ l, ‖c t * a k l‖) = (∑ t, ‖c t‖) * ∑ k, ∑ l, ‖a k l‖ := by
  simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {B I T : Type*} [Fintype B] [Fintype I] [DecidableEq I]
variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
variable {n K M : ℕ} [NeZero M]
variable (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
variable (offset : B → ℤ)

noncomputable def weightedPlateauModeCoefficient (K M : ℕ) (rows : Finset (Finset I))
    (k : rows → Fin M) : ℂ :=
  ((K : ℂ) / M) ^ rows.card *
    ∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k

omit [NeZero M] in
theorem weightedPlateauModeCoefficient_sum_le (rows : Finset (Finset I))
    (F : Finset (rows → Fin M)) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖) ≤ C) :
    (∑ k : F, ‖weightedPlateauModeCoefficient c s offset K M rows k‖) ≤ C := by
  rw [← Finset.sum_subtype F (fun _ => Iff.rfl)
    (fun k => ‖weightedPlateauModeCoefficient c s offset K M rows k‖)]
  simp only [weightedPlateauModeCoefficient, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, ← Finset.mul_sum]
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  apply (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans hcap) (by positivity)).trans
  exact mul_le_of_le_one_left hC hscale

noncomputable def weightedPlateauModeModel (p : PMF T) (H : ℝ) (K : ℕ)
    (rows : Finset (Finset I)) (F : Finset (rows → Fin M))
    (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (shift : T → rows → ℤ) (residue : ∀ k : F, rows → ZMod (D k)) (x : rows → ℝ) : ℂ :=
  finiteResidueModeModel (fun k : F => D k) (fun k => a k)
    (fun k => weightedPlateauModeCoefficient c s offset K M rows k)
    (fun k => plateauModeMixture p H (D k) K (a k) (ω k) shift) residue x

omit [NeZero M] [Countable T] [MeasurableSingletonClass T] in
theorem weightedPlateauModeModel_norm (p : PMF T) (H : ℝ) (rows : Finset (Finset I))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (shift : T → rows → ℤ) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖) ≤ C)
    (residue : ∀ k : F, rows → ZMod (D k)) (x : rows → ℝ) :
    ‖weightedPlateauModeModel c s offset p H K rows F D a ω shift residue x‖ ≤ C := by
  unfold weightedPlateauModeModel
  exact finiteResidueModeModel_norm (fun k : F => D k) (fun k => a k)
    (fun k => weightedPlateauModeCoefficient c s offset K M rows k)
    (fun k => plateauModeMixture p H (D k) K (a k) (ω k) shift)
    (weightedPlateauModeCoefficient_sum_le c s offset rows F hscale hcap)
    (fun k y => plateauModeMixture_norm p H (D k) K (a k) (ω k) shift y) residue x

omit [NeZero M] in
theorem weightedPlateauModeModel_lipschitz (p : PMF T) (H : ℝ) (rows : Finset (Finset I))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (shift : T → rows → ℤ) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) (C W : ℝ≥0)
    (hcap : (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M rows k‖) ≤ C)
    (hW : ∀ k ∈ F, ∀ t, |ω k t| ≤ W) (residue : ∀ k : F, rows → ZMod (D k)) :
    LipschitzWith (C * (CircleFourier.characterLipConstant * (rows.card * W) + 4))
      (weightedPlateauModeModel c s offset p H K rows F D a ω shift residue) := by
  unfold weightedPlateauModeModel
  have h := finiteResidueModeModel_lipschitz (fun k : F => D k) (fun k => a k)
    (fun k => weightedPlateauModeCoefficient c s offset K M rows k)
    (fun k => plateauModeMixture p H (D k) K (a k) (ω k) shift) C
    (CircleFourier.characterLipConstant * (Fintype.card rows * W) + 4)
    (weightedPlateauModeCoefficient_sum_le c s offset rows F hscale hcap)
    (fun k => plateauModeMixture_lipschitz p H (D k) K (a k) (ω k) shift W (hW k k.property)) residue
  simpa only [Fintype.card_coe] using h

theorem weightedPlateauModeModel_grid_value (p : PMF T) (hK : 0 < K) (H : ℝ)
    (rows : Finset (Finset I)) (F : Finset (rows → Fin M))
    (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K)
    (shift : T → rows → ℤ) (z : rows → ℤ) :
    (∫ v, weightedModeratePlateauApproximation c s offset K H rows (shift v) z F ∂p.toMeasure) =
      weightedPlateauModeModel c s offset p H K rows F D a ω shift
        (fun k => integerGridResidue (D k) z) (fun t => (z t : ℝ) / K) := by
  rw [weightedModeratePlateauMixture_expansion c s offset p hK H rows shift z F D a ω hfreq]
  let term (k : rows → Fin M) := weightedPlateauModeCoefficient c s offset K M rows k *
    (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
      plateauModeMixture p H (D k) K (a k) (ω k) shift (fun t => (z t : ℝ) / K))
  calc
    _ = ∑ k ∈ F, term k := by
      simp only [term, weightedPlateauModeCoefficient, Finset.mul_sum, mul_assoc]
    _ = ∑ k : F, term k := Finset.sum_subtype F (fun _ => Iff.rfl) term
    _ = _ := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

variable {α A T : Type*} [Fintype α] [DecidableEq α] [Fintype A] [DecidableEq A]

noncomputable def selectedBooleanSiteRows (axis : A) (rows : Finset (Finset α))
    (x : Finset α → A → ℝ) : rows → ℝ :=
  fun t => booleanCoefficient (fun s => x s axis) t

omit [DecidableEq A] in
theorem selectedBooleanSiteRows_lipschitz (axis : A) (rows : Finset (Finset α)) :
    LipschitzWith ((2 : ℝ≥0) ^ Fintype.card α) (selectedBooleanSiteRows axis rows) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply (dist_pi_le_iff (by positivity)).mpr
  intro t
  change |booleanCoefficient (fun s => x s axis) t - booleanCoefficient (fun s => y s axis) t| ≤ _
  apply (booleanCoefficient_sub_bound _ _ _ (H := dist x y) ?_).trans
  · simp only [NNReal.coe_pow, NNReal.coe_ofNat]
    gcongr
    · norm_num
    · exact Finset.card_le_univ _
  · intro s _
    exact (show |x s axis - y s axis| ≤ dist (x s) (y s) from
      dist_le_pi_dist (x s) (y s) axis).trans (dist_le_pi_dist x y s)

omit [Fintype α] [Fintype A] [DecidableEq A] in
theorem selectedBooleanSiteRows_integer (axis : A) (rows : Finset (Finset α))
    (N : A → ℕ) (y : Finset α → A → ℤ) :
    selectedBooleanSiteRows axis rows (fun s d => (y s d : ℝ) / N d) =
      fun t : rows => ((booleanCoefficient (fun s => y s axis) t : ℤ) : ℝ) / N axis := by
  funext t
  rw [selectedBooleanSiteRows, booleanCoefficient_div]
  congr 1
  exact (booleanCoefficient_map (Int.castRingHom ℝ) (fun s => y s axis) t).symm

noncomputable def rationalBooleanSitePhase (D : ℕ) [NeZero D]
    (rows : Finset (Finset α)) (a : rows → ℤ) (s : Finset α) (v : ZMod D) : ℂ :=
  rationalGridPhase D a (fun t => booleanCoefficient (Pi.single s v) t)

omit [Fintype α] in
theorem rationalBooleanSitePhase_norm (D : ℕ) [NeZero D]
    (rows : Finset (Finset α)) (a : rows → ℤ) (s : Finset α) (v : ZMod D) :
    ‖rationalBooleanSitePhase D rows a s v‖ = 1 := rationalGridPhase_norm _ _ _

theorem rationalBooleanSitePhase_prod (D : ℕ) [NeZero D]
    (rows : Finset (Finset α)) (a : rows → ℤ) (r : Finset α → ZMod D) :
    rationalGridPhase D a (fun t => booleanCoefficient r t) =
      ∏ s, rationalBooleanSitePhase D rows a s (r s) := by
  have hsum (t : rows) : booleanCoefficient r t =
      ∑ s : Finset α, booleanCoefficient (Pi.single s (r s)) t := by
    rw [← booleanCoefficient_sum]
    congr 1
    funext u
    simp [Pi.single_apply]
  unfold rationalBooleanSitePhase rationalGridPhase
  simp_rw [hsum]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, map_sum, CircleFourier.character_fintype_sum]

variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem exists_plateau_mode_site_approximation (p : PMF T) (H : ℝ) (D K : ℕ) [NeZero D]
    (axis : A) (rows : Finset (Finset α)) (a : rows → ℤ) (ω : rows → ℝ)
    (shift : T → rows → ℤ) (W : ℝ≥0) (hW : ∀ t, |ω t| ≤ W)
    {R ε P : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * P + 8) ∧
      ∃ (c : (Finset α × A → Fin n) → ℂ)
        (f : (Finset α × A → Fin n) → Finset α → (A → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card A : ℕ) * (4 * P + 8) + P) ∧
        (∀ k s x, ‖f k s x‖ ≤ 1) ∧
        (∀ k s, LipschitzWith ⟨Real.exp (Fintype.card A + 6 * P + 12), Real.exp_nonneg _⟩ (f k s)) ∧
        ∀ x : Finset α → A → ℝ, (∀ s d, |x s d| ≤ R) →
          ‖plateauModeMixture p H D K a ω shift (selectedBooleanSiteRows axis rows x) -
            ∑ k, c k * ∏ s, f k s (x s)‖ ≤ ε := by
  apply exists_grouped_site_approximation _ 1
    ((CircleFourier.characterLipConstant * (rows.card * W) + 4) * (2 : ℝ≥0) ^ Fintype.card α)
    (fun x => plateauModeMixture_norm p H D K a ω shift _) _ hR hε hP hRP
    (by simpa only [NNReal.coe_one] using Real.one_le_exp hP) hLP hεP
  have h := (plateauModeMixture_lipschitz p H D K a ω shift W hW).comp
    (selectedBooleanSiteRows_lipschitz axis rows)
  simpa only [Fintype.card_coe, Function.comp_def] using h

theorem exists_residue_plateau_site_approximation (p : PMF T) (H : ℝ) (D K : ℕ) [NeZero D]
    (axis : A) (rows : Finset (Finset α)) (a : rows → ℤ) (ω : rows → ℝ)
    (shift : T → rows → ℤ) (W : ℝ≥0) (hW : ∀ t, |ω t| ≤ W)
    {R ε P : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * P + 8) ∧
      ∃ (c : (Finset α × A → Fin n) → ℂ)
        (f : (Finset α × A → Fin n) → Finset α → ZMod D → (A → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card A : ℕ) * (4 * P + 8) + P) ∧
        (∀ k s r x, ‖f k s r x‖ ≤ 1) ∧
        (∀ k s r, LipschitzWith ⟨Real.exp (Fintype.card A + 6 * P + 12), Real.exp_nonneg _⟩ (f k s r)) ∧
        ∀ (r : Finset α → ZMod D) (x : Finset α → A → ℝ), (∀ s d, |x s d| ≤ R) →
          ‖star (rationalGridPhase D a (fun t => booleanCoefficient r t)) *
              plateauModeMixture p H D K a ω shift (selectedBooleanSiteRows axis rows x) -
            ∑ k, c k * ∏ s, f k s (r s) (x s)‖ ≤ ε := by
  obtain ⟨n, hn, c, f, hc, hf, hLf, he⟩ :=
    exists_plateau_mode_site_approximation p H D K axis rows a ω shift W hW hR hε hP hRP hεP hLP
  refine ⟨n, hn, c, (fun k s r x => star (rationalBooleanSitePhase D rows a s r) * f k s x),
    hc, ?_, ?_, ?_⟩
  · intro k s r x
    rw [norm_mul, norm_star, rationalBooleanSitePhase_norm, one_mul]
    exact hf k s x
  · intro k s r
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← mul_sub, norm_mul, norm_star, rationalBooleanSitePhase_norm, one_mul]
    simpa only [dist_eq_norm] using (hLf k s).dist_le_mul x y
  · intro r x hx
    have hp : (∏ s, star (rationalBooleanSitePhase D rows a s (r s))) =
        star (rationalGridPhase D a (fun t => booleanCoefficient r t)) := by
      rw [← star_prod, ← rationalBooleanSitePhase_prod]
    have hs : (∑ k, c k * ∏ s, star (rationalBooleanSitePhase D rows a s (r s)) * f k s (x s)) =
        star (rationalGridPhase D a (fun t => booleanCoefficient r t)) *
          ∑ k, c k * ∏ s, f k s (x s) := by
      simp only [Finset.prod_mul_distrib, hp, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hs, ← mul_sub, norm_mul, norm_star, rationalGridPhase_norm, one_mul]
    exact he x hx

theorem exists_integer_plateau_site_approximation (p : PMF T) (H : ℝ) (D : ℕ) [NeZero D]
    (axis : A) (N : A → ℕ) (rows : Finset (Finset α)) (a : rows → ℤ) (ω : rows → ℝ)
    (shift : T → rows → ℤ) (W : ℝ≥0) (hW : ∀ t, |ω t| ≤ W)
    {R ε P : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * P + 8) ∧
      ∃ (c : (Finset α × A → Fin n) → ℂ)
        (f : (Finset α × A → Fin n) → Finset α → ZMod D → (A → ℝ) → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp ((Fintype.card (Finset α) * Fintype.card A : ℕ) * (4 * P + 8) + P) ∧
        (∀ k s r x, ‖f k s r x‖ ≤ 1) ∧
        (∀ k s r, LipschitzWith ⟨Real.exp (Fintype.card A + 6 * P + 12), Real.exp_nonneg _⟩ (f k s r)) ∧
        ∀ y : Finset α → A → ℤ, (∀ s d, |(y s d : ℝ) / N d| ≤ R) →
          ‖star (rationalGridPhase D a (integerGridResidue D
                (fun t => booleanCoefficient (fun s => y s axis) t))) *
              plateauModeMixture p H D (N axis) a ω shift
                (fun t => ((booleanCoefficient (fun s => y s axis) t : ℤ) : ℝ) / N axis) -
            ∑ k, c k * ∏ s, f k s (y s axis : ZMod D) (fun d => (y s d : ℝ) / N d)‖ ≤ ε := by
  obtain ⟨n, hn, c, f, hc, hf, hLf, he⟩ := exists_residue_plateau_site_approximation
    p H D (N axis) axis rows a ω shift W hW hR hε hP hRP hεP hLP
  refine ⟨n, hn, c, f, hc, hf, hLf, ?_⟩
  intro y hy
  have hb := he (fun s => (y s axis : ZMod D)) (fun s d => (y s d : ℝ) / N d) hy
  rw [selectedBooleanSiteRows_integer] at hb
  have hcast : (fun t : rows => booleanCoefficient (fun s => (y s axis : ZMod D)) t) =
      integerGridResidue D (fun t : rows => booleanCoefficient (fun s => y s axis) t) := by
    funext t
    exact (booleanCoefficient_map (Int.castRingHom (ZMod D)) (fun s => y s axis) t).symm
  rw [hcast] at hb
  exact hb

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

variable {α T : Type*} [Fintype α] [DecidableEq α]
variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem exists_scalar_residue_plateau_site_approximation
    (p : PMF T) (H : ℝ) (D K : ℕ) [NeZero D]
    (rows : Finset (Finset α)) (a : rows → ℤ) (ω : rows → ℝ)
    (shift : T → rows → ℤ) (W : ℝ≥0) (hW : ∀ t, |ω t| ≤ W)
    {R ε P : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * P + 8) ∧
      ∃ (c : (Finset α × Unit → Fin n) → ℂ)
        (f : (Finset α × Unit → Fin n) → Finset α → ZMod D → ℝ → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P) ∧
        (∀ k s r x, ‖f k s r x‖ ≤ 1) ∧
        (∀ k s r, LipschitzWith ⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ (f k s r)) ∧
        ∀ (r : Finset α → ZMod D) (x : Finset α → ℝ), (∀ s, |x s| ≤ R) →
          ‖star (rationalGridPhase D a (fun t => booleanCoefficient r t)) *
              plateauModeMixture p H D K a ω shift (fun t => booleanCoefficient x t) -
            ∑ k, c k * ∏ s, f k s (r s) (x s)‖ ≤ ε := by
  obtain ⟨n, hn, c, f, hc, hf, hLf, he⟩ :=
    exists_residue_plateau_site_approximation p H D K () rows a ω shift W hW hR hε hP hRP hεP hLP
  refine ⟨n, hn, c, (fun k s r x => f k s r (fun _ => x)), ?_, ?_, ?_, ?_⟩
  · simpa only [Fintype.card_unit, mul_one] using hc
  · intro k s r x
    exact hf k s r _
  · intro k s r
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Fintype.card_unit, Nat.cast_one, dist_pi_const] using
      (hLf k s r).dist_le_mul (fun _ => x) (fun _ => y)
  · intro r x hx
    exact he r (fun s _ => x s) (fun s _ => hx s)

theorem exists_scalar_integer_plateau_site_approximation
    (p : PMF T) (H : ℝ) (D K : ℕ) [NeZero D]
    (rows : Finset (Finset α)) (a : rows → ℤ) (ω : rows → ℝ)
    (shift : T → rows → ℤ) (W : ℝ≥0) (hW : ∀ t, |ω t| ≤ W)
    {R ε P : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp (4 * P + 8) ∧
      ∃ (c : (Finset α × Unit → Fin n) → ℂ)
        (f : (Finset α × Unit → Fin n) → Finset α → ZMod D → ℝ → ℂ),
        (∑ k, ‖c k‖) ≤ Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P) ∧
        (∀ k s r x, ‖f k s r x‖ ≤ 1) ∧
        (∀ k s r, LipschitzWith ⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ (f k s r)) ∧
        ∀ y : Finset α → ℤ, (∀ s, |(y s : ℝ) / K| ≤ R) →
          ‖star (rationalGridPhase D a (integerGridResidue D
                (fun t => booleanCoefficient y t))) *
              plateauModeMixture p H D K a ω shift
                (fun t => ((booleanCoefficient y t : ℤ) : ℝ) / K) -
            ∑ k, c k * ∏ s, f k s (y s : ZMod D) ((y s : ℝ) / K)‖ ≤ ε := by
  obtain ⟨n, hn, c, f, hc, hf, hLf, he⟩ := exists_scalar_residue_plateau_site_approximation
    p H D K rows a ω shift W hW hR hε hP hRP hεP hLP
  refine ⟨n, hn, c, f, hc, hf, hLf, ?_⟩
  intro y hy
  have h := he (fun s => (y s : ZMod D)) (fun s => (y s : ℝ) / K) hy
  have hr : (fun t : rows => booleanCoefficient (fun s => (y s : ZMod D)) t) =
      integerGridResidue D (fun t : rows => booleanCoefficient y t) := by
    funext t
    exact (booleanCoefficient_map (Int.castRingHom (ZMod D)) y t).symm
  have hx : (fun t : rows => booleanCoefficient (fun s => (y s : ℝ) / K) t) =
      (fun t : rows => ((booleanCoefficient y t : ℤ) : ℝ) / K) := by
    funext t
    rw [booleanCoefficient_div]
    congr 1
    exact (booleanCoefficient_map (Int.castRingHom ℝ) y t).symm
  rwa [hr, hx] at h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

abbrev PlateauSiteIndex (α A : Type*) (n : A → ℕ) :=
  Σ a, (Finset α × Unit → Fin (n a))

variable {α A T : Type*} [Fintype α] [DecidableEq α] [Fintype A]

theorem plateauSiteIndex_card_le (n : A → ℕ) {P : ℝ}
    (hn : ∀ m, (n m : ℝ) ≤ Real.exp (4 * P + 8)) :
    (Fintype.card (PlateauSiteIndex α A n) : ℝ) ≤
      Fintype.card A * Real.exp (Fintype.card (Finset α) * (4 * P + 8)) := by
  have hb := sigma_partition_card_le (A := A) (S := Finset α × Unit) n hn
  rw [Fintype.card_prod, Fintype.card_unit, mul_one, ← Real.exp_nat_mul] at hb
  exact hb

variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem exists_integer_plateau_sum_site_approximation
    (p : PMF T) (H : ℝ) (K : ℕ) (rows : Finset (Finset α))
    (D : A → ℕ) [∀ a, NeZero (D a)]
    (a : A → rows → ℤ) (ω : A → rows → ℝ) (shift : T → rows → ℤ)
    (coefficient : A → ℂ) {C : ℝ} (hcap : (∑ m, ‖coefficient m‖) ≤ C)
    (W : ℝ≥0) (hW : ∀ m t, |ω m t| ≤ W)
    {R ε P : ℝ} (hR : 0 < R) (hε : 0 < ε) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hεP : ε⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ n : A → ℕ, (∀ m, (n m : ℝ) ≤ Real.exp (4 * P + 8)) ∧
      (Fintype.card (PlateauSiteIndex α A n) : ℝ) ≤
        Fintype.card A * Real.exp (Fintype.card (Finset α) * (4 * P + 8)) ∧
      ∃ (c : PlateauSiteIndex α A n → ℂ)
        (f : (k : PlateauSiteIndex α A n) → Finset α → ZMod (D k.1) → ℝ → ℂ),
        (∑ k, ‖c k‖) ≤ C * Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P) ∧
        (∀ k s r x, ‖f k s r x‖ ≤ 1) ∧
        (∀ k s r, LipschitzWith ⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ (f k s r)) ∧
        ∀ y : Finset α → ℤ, (∀ s, |(y s : ℝ) / K| ≤ R) →
          ‖finiteResidueModeModel D a coefficient
              (fun m => plateauModeMixture p H (D m) K (a m) (ω m) shift)
              (fun m => integerGridResidue (D m) (fun t => booleanCoefficient y t))
              (fun t => ((booleanCoefficient y t : ℤ) : ℝ) / K) -
            ∑ k, c k * ∏ s, f k s (y s : ZMod (D k.1)) ((y s : ℝ) / K)‖ ≤ C * ε := by
  have hex (m : A) := exists_scalar_integer_plateau_site_approximation
    p H (D m) K rows (a m) (ω m) shift W (hW m) hR hε hP hRP hεP hLP
  choose n hn c f hc hf hLf he using hex
  refine ⟨n, hn, ?_, (fun k => coefficient k.1 * c k.1 k.2), (fun k => f k.1 k.2),
    ?_, ?_, ?_, ?_⟩
  · exact plateauSiteIndex_card_le (α := α) n hn
  · exact sigma_sum_coefficient_norm_le coefficient c (Real.exp_nonneg _) hcap hc
  · intro k s r x
    exact hf k.1 k.2 s r x
  · intro k s r
    exact hLf k.1 k.2 s r
  · intro y hy
    exact sigma_sum_approximation_error coefficient _ c
      (fun m k => ∏ s, f m k s (y s : ZMod (D m)) ((y s : ℝ) / K))
      hε.le hcap (fun m => he m y hy)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {B α T : Type*} [Fintype B] [Fintype α] [DecidableEq α]
variable {n K M : ℕ} [NeZero M]
variable (s : B → Fin (n + 1) → NormalizedScalarCubeSource α)

noncomputable def weightedCubePlateauCoefficient (K M : ℕ) (rows : Finset (Finset α))
    (k : rows → Fin M) : ℂ :=
  ((K : ℂ) / M) ^ rows.card * ∏ b, weightedCubeGridCoefficient (s b) M rows k

omit [NeZero M] in
theorem weightedCubePlateauCoefficient_sum_le (rows : Finset (Finset α))
    (F : Finset (rows → Fin M)) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, weightedCubeGridCoefficient (s b) M rows k‖) ≤ C) :
    (∑ k : F, ‖weightedCubePlateauCoefficient s K M rows k‖) ≤ C := by
  rw [← Finset.sum_subtype F (fun _ => Iff.rfl)
    (fun k => ‖weightedCubePlateauCoefficient s K M rows k‖)]
  simp only [weightedCubePlateauCoefficient, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, ← Finset.mul_sum]
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  apply (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans hcap) (by positivity)).trans
  exact mul_le_of_le_one_left hC hscale

variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem weightedCubePlateauMixture_model
    (p : PMF T) (hK : 0 < K) (H : ℝ) (rows : Finset (Finset α))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K)
    (shift : T → rows → ℤ) (z : rows → ℤ) :
    (∫ v, weightedCubePlateauApproximation s K H rows (shift v) z F ∂p.toMeasure) =
      finiteResidueModeModel (fun k : F => D k) (fun k => a k)
        (fun k => weightedCubePlateauCoefficient s K M rows k)
        (fun k => plateauModeMixture p H (D k) K (a k) (ω k) shift)
        (fun k => integerGridResidue (D k) z) (fun t => (z t : ℝ) / K) := by
  rw [weightedCubePlateauMixture_expansion s p hK H rows shift z F D a ω hfreq]
  let term (k : rows → Fin M) := weightedCubePlateauCoefficient s K M rows k *
    (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
      plateauModeMixture p H (D k) K (a k) (ω k) shift (fun t => (z t : ℝ) / K))
  calc
    _ = ∑ k ∈ F, term k := by
      simp only [term, weightedCubePlateauCoefficient, Finset.mul_sum, mul_assoc]
    _ = ∑ k : F, term k := Finset.sum_subtype F (fun _ => Iff.rfl) term
    _ = _ := rfl

theorem exists_weightedCube_plateau_site_approximation
    (p : PMF T) (hK : 0 < K) (H : ℝ) (rows : Finset (Finset α))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K)
    (shift : T → rows → ℤ) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, weightedCubeGridCoefficient (s b) M rows k‖) ≤ C)
    (W : ℝ≥0) (hW : ∀ k ∈ F, ∀ t, |ω k t| ≤ W)
    {R δ P : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hδP : (δ / (C + 1))⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ N : F → ℕ, (∀ k, (N k : ℝ) ≤ Real.exp (4 * P + 8)) ∧
      (Fintype.card (PlateauSiteIndex α F N) : ℝ) ≤
        F.card * Real.exp (Fintype.card (Finset α) * (4 * P + 8)) ∧
      ∃ (β : PlateauSiteIndex α F N → ℂ)
        (f : (k : PlateauSiteIndex α F N) → Finset α → ZMod (D k.1) → ℝ → ℂ),
        (∑ k, ‖β k‖) ≤ C * Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P) ∧
        (∀ k u r x, ‖f k u r x‖ ≤ 1) ∧
        (∀ k u r, LipschitzWith ⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ (f k u r)) ∧
        ∀ y : Finset α → ℤ, (∀ u, |(y u : ℝ) / K| ≤ R) →
          ‖(∫ v, weightedCubePlateauApproximation s K H rows (shift v)
                (fun t => booleanCoefficient y t) F ∂p.toMeasure) -
            ∑ k, β k * ∏ u, f k u (y u : ZMod (D k.1)) ((y u : ℝ) / K)‖ ≤ δ := by
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  have htol : 0 < δ / (C + 1) := div_pos hδ (by positivity)
  obtain ⟨N, hN, hcard, β, f, hβ, hf, hLf, he⟩ :=
    exists_integer_plateau_sum_site_approximation p H K rows (fun k : F => D k)
      (fun k => a k) (fun k => ω k) shift
      (fun k => weightedCubePlateauCoefficient s K M rows k)
      (weightedCubePlateauCoefficient_sum_le s rows F hscale hcap)
      W (fun k => hW k k.property) hR htol hP hRP hδP hLP
  refine ⟨N, hN, ?_, β, f, hβ, hf, hLf, ?_⟩
  · simpa only [Fintype.card_coe] using hcard
  · intro y hy
    rw [weightedCubePlateauMixture_model s p hK H rows F D a ω hfreq shift]
    apply (he y hy).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < C + 1)).mpr
    nlinarith only [hC, hδ]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {B α T : Type*} [Fintype B] [Fintype α] [DecidableEq α]
variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
variable {b K M : ℕ} [NeZero M]

theorem exists_weighted_plateau_site_approximation
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin b → NormalizedScalarCubeSource α)
    (offset : B → ℤ) (p : PMF T) (hK : 0 < K) (H : ℝ)
    (rows : Finset (Finset α)) (F : Finset (rows → Fin M))
    (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K)
    (shift : T → rows → ℤ) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ u, weightedModerateGridCoefficient (c u) (s u) (offset u : ℝ) M rows k‖) ≤ C)
    (W : ℝ≥0) (hW : ∀ k ∈ F, ∀ t, |ω k t| ≤ W)
    {R δ P : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hδP : (δ / (C + 1))⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ n : F → ℕ, (∀ k, (n k : ℝ) ≤ Real.exp (4 * P + 8)) ∧
      (Fintype.card (PlateauSiteIndex α F n) : ℝ) ≤
        F.card * Real.exp (Fintype.card (Finset α) * (4 * P + 8)) ∧
      ∃ (β : PlateauSiteIndex α F n → ℂ)
        (f : (k : PlateauSiteIndex α F n) → Finset α → ZMod (D k.1) → ℝ → ℂ),
        (∑ k, ‖β k‖) ≤ C * Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P) ∧
        (∀ k u r x, ‖f k u r x‖ ≤ 1) ∧
        (∀ k u r, LipschitzWith ⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ (f k u r)) ∧
        ∀ y : Finset α → ℤ, (∀ u, |(y u : ℝ) / K| ≤ R) →
          ‖(∫ v, weightedModeratePlateauApproximation c s offset K H rows (shift v)
                (fun t => booleanCoefficient y t) F ∂p.toMeasure) -
            ∑ k, β k * ∏ u, f k u (y u : ZMod (D k.1)) ((y u : ℝ) / K)‖ ≤ δ := by
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  have htol : 0 < δ / (C + 1) := div_pos hδ (by positivity)
  obtain ⟨n, hn, hcard, β, f, hβ, hf, hLf, he⟩ :=
    exists_integer_plateau_sum_site_approximation p H K rows (fun k : F => D k)
      (fun k => a k) (fun k => ω k) shift
      (fun k => weightedPlateauModeCoefficient c s offset K M rows k)
      (weightedPlateauModeCoefficient_sum_le c s offset rows F hscale hcap)
      W (fun k => hW k k.property) hR htol hP hRP hδP hLP
  refine ⟨n, hn, ?_, β, f, hβ, hf, hLf, ?_⟩
  · simpa only [Fintype.card_coe] using hcard
  · intro y hy
    rw [weightedPlateauModeModel_grid_value c s offset p hK H rows F D a ω hfreq shift]
    apply (he y hy).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < C + 1)).mpr
    nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RebasedUnitVerticalObservable
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open Module
open scoped TensorProduct NNReal

variable {L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {T : Subgroup D.RealGroup} {p q : ℝ}

noncomputable def rebase (V : D.UnitVerticalObservable T I p) (F : D.AdaptedModelData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H)
    (hLip : (V.lipBound * coordinateLipschitzBound d (finrank ℚ L) H : ℝ) ≤ Real.exp q)
    (hFreq : ∀ i, rationalLogHeight (V.frequency (F.basis i)) ≤ q) :
    F.model.UnitVerticalObservable T I q where
  observable := V.observable
  unit := V.unit
  norm := V.norm
  lipBound := V.lipBound * coordinateLipschitzBound d (finrank ℚ L) H
  lip_bound := hLip
  lipschitz := by
    let := F.model.metricSpace
    intro i
    let U : D.Niltest (fun _ : Unit => 1) := {
      orbit := 1
      observable := V.observable i
      normBound := 1
      lipBound := V.lipBound
      norm_le := V.norm i
      lipschitz := V.lipschitz i
    }
    exact (F.rebaseNiltest H hH U).lipschitz
  frequency := V.frequency
  height := hFreq
  vertical := V.vertical
  integral := V.integral

theorem rebase_observable (V : D.UnitVerticalObservable T I p) (F : D.AdaptedModelData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H)
    (hLip : (V.lipBound * coordinateLipschitzBound d (finrank ℚ L) H : ℝ) ≤ Real.exp q)
    (hFreq : ∀ i, rationalLogHeight (V.frequency (F.basis i)) ≤ q) :
    (V.rebase F H hH hLip hFreq).observable = V.observable := rfl

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AdaptedRankCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

open Module
open scoped TensorProduct NNReal

theorem exists_controlled_rank_rebase :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d r : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {D : RationalFilteredNilmanifold L s d} (R : D.DegreeRankStructure r) {p : ℝ},
      0 ≤ p → R.ComplexityLE p → ∃ (F : R.AdaptedData) (H : ℕ)
        (_hH : ∀ i j, RationalHeightLE (D.basis.repr (F.basis i) j) H),
        p ≤ (p + C) ^ C ∧ F.rank.ComplexityLE ((p + C) ^ C) ∧
        (∀ K : ℝ≥0, (K : ℝ) ≤ Real.exp p →
          (K * coordinateLipschitzBound d (finrank ℚ L) H : ℝ) ≤ Real.exp ((p + C) ^ C)) ∧
        ∀ eta : L →ₗ[ℚ] ℚ, (∀ i, rationalLogHeight (eta (D.basis i)) ≤ p) →
          ∀ j, rationalLogHeight (eta (F.basis j)) ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + 3) ^ 11 + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + 2) ^ 2 + (X + 3) ^ 4 + X)
  refine ⟨C, hC, ?_⟩
  intro L _ _ s d r _ _ _ _ D R p hp hR
  obtain ⟨F, hF, hb, _⟩ := R.exists_rank_adapted_data hp hR
  let H := ⌈Real.exp (p + 1)⌉₊
  have hH (i j) : RationalHeightLE (D.basis.repr (F.basis i) j) H :=
    rationalHeightLE_ceil_exp (hb i j)
  let q := (p + 3) ^ 11 + p + 2
  have hpow : 0 ≤ (p + 3) ^ 11 := by positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hfq : (p + 3) ^ 11 ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hHq : (H : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one (by linarith : 0 ≤ p + 1)).trans
      (Real.exp_le_exp.mpr (by dsimp [q]; linarith))
  have hcost : q + (q + 2) ^ 2 + (p + 3) ^ 4 + p ≤ (p + C) ^ C := by
    simpa [P, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hfreq0 : 0 ≤ (p + 3) ^ 4 := by positivity
  have hcomp : q + (q + 2) ^ 2 ≤ (p + C) ^ C := by linarith
  have hqC : q ≤ (p + C) ^ C := (le_add_of_nonneg_right (sq_nonneg _)).trans hcomp
  have hfreq : (p + 3) ^ 4 ≤ (p + C) ^ C := by nlinarith [sq_nonneg (q + 2)]
  have hgeom : F.model.GeometryComplexityLE q := hF.1.mono F.model hfq
  refine ⟨F, H, hH, hpq.trans hqC, hF.mono F.rank (hfq.trans hqC), ?_, ?_⟩
  · intro K hK
    have hcoord := coordinateLipschitzBound_le_exp d (finrank ℚ L) (H : ℝ≥0) hq
      (hR.1.1.trans hpq) hgeom.1 hHq
    calc
      (K * coordinateLipschitzBound d (finrank ℚ L) H : ℝ) ≤
          Real.exp q * Real.exp ((q + 2) ^ 2) :=
        mul_le_mul (hK.trans (Real.exp_le_exp.mpr hpq)) hcoord (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (q + (q + 2) ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hcomp
  · intro eta heta j
    have hdim : (Fintype.card (Fin d) : ℝ) ≤ p + 1 := by
      simpa only [Fintype.card_fin] using hR.1.1.trans (show p ≤ p + 1 by linarith)
    have hval := rational_functional_value_logHeight D.basis eta
      (by linarith : 0 ≤ p + 1) hdim (fun i => (heta i).trans (by linarith : p ≤ p + 1))
      (F.basis j) (hb j)
    apply le_trans _ hfreq
    simpa only [show p + 1 + 2 = p + 3 by ring] using hval

end Erdos3.RationalFilteredNilmanifold.DegreeRankStructure

end

section

namespace Erdos3.NativeDegreeRankFamily

open Module
open scoped NNReal

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

variable {s r : ℕ} {A : Type*} {p q : ℝ} (W : NativeDegreeRankFamily s r A p)

def AdaptedCoordinates : Prop := IsCentralLieBasis W.model.basis ∧
  ∀ i j, ∃ c ≤ W.dim, W.rank.filtration.layer i j = basisTail W.model.basis c

noncomputable def rebase (F : W.rank.AdaptedData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (W.model.basis.repr (F.basis i) j) H)
    (hpq : p ≤ q) (hRank : F.rank.ComplexityLE q)
    (hLip : (W.vertical.lipBound * coordinateLipschitzBound W.dim (finrank ℚ W.L) H : ℝ) ≤ Real.exp q)
    (hFreq : ∀ i, rationalLogHeight (W.vertical.frequency (F.basis i)) ≤ q) :
    NativeDegreeRankFamily s r A q where
  L := W.L
  dim := finrank ℚ W.L
  model := F.model
  rank := F.rank
  complexity := hRank
  orbit := W.orbit
  normalized := W.normalized
  outputDim := W.outputDim
  output_pos := W.output_pos
  output_bound := W.output_bound.trans (Real.exp_le_exp.mpr hpq)
  vertical := W.vertical.rebase F.toAdaptedModelData H hH hLip hFreq

theorem rebase_eval (F : W.rank.AdaptedData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (W.model.basis.repr (F.basis i) j) H)
    (hpq : p ≤ q) (hRank : F.rank.ComplexityLE q)
    (hLip : (W.vertical.lipBound * coordinateLipschitzBound W.dim (finrank ℚ W.L) H : ℝ) ≤ Real.exp q)
    (hFreq : ∀ i, rationalLogHeight (W.vertical.frequency (F.basis i)) ≤ q)
    (i : Fin W.outputDim) (a : A) (n : ℤ) :
    (W.rebase F H hH hpq hRank hLip hFreq).eval i a n = W.eval i a n := rfl

theorem rebase_adapted (F : W.rank.AdaptedData) (H : ℕ)
    (hH : ∀ i j, RationalHeightLE (W.model.basis.repr (F.basis i) j) H)
    (hpq : p ≤ q) (hRank : F.rank.ComplexityLE q)
    (hLip : (W.vertical.lipBound * coordinateLipschitzBound W.dim (finrank ℚ W.L) H : ℝ) ≤ Real.exp q)
    (hFreq : ∀ i, rationalLogHeight (W.vertical.frequency (F.basis i)) ≤ q) :
    (W.rebase F H hH hpq hRank hLip hFreq).AdaptedCoordinates :=
  ⟨F.central, F.rank_layers⟩

end Erdos3.NativeDegreeRankFamily

end

section

namespace Erdos3

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff

theorem exists_adapted_rank_family :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s r : ℕ} {A : Type*} {p : ℝ} (W : NativeDegreeRankFamily s r A p),
      ∃ (V : NativeDegreeRankFamily s r A ((p + C) ^ C)) (hdim : V.outputDim = W.outputDim),
        V.AdaptedCoordinates ∧
        ∀ i a n, V.eval i a n = W.eval (Fin.cast hdim i) a n := by
  obtain ⟨C, hC, hbase⟩ := RationalFilteredNilmanifold.DegreeRankStructure.exists_controlled_rank_rebase
  refine ⟨C, hC, ?_⟩
  intro s r A p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨F, H, hH, hpq, hRank, hLip, hFreq⟩ := hbase W.rank hp W.complexity
  let V := W.rebase F H hH hpq hRank (hLip W.vertical.lipBound W.vertical.lip_bound)
    (hFreq W.vertical.frequency W.vertical.height)
  refine ⟨V, rfl, ?_, ?_⟩
  · exact W.rebase_adapted F H hH hpq hRank _ _
  · intro i a n
    rfl

theorem exists_adapted_correlation_structure :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f),
      ∃ V : NativeCorrelationStructure s r N ((p + C) ^ C) f,
        V.family.AdaptedCoordinates ∧ V.shifts = W.shifts := by
  obtain ⟨C, hC, hbase⟩ := RationalFilteredNilmanifold.DegreeRankStructure.exists_controlled_rank_rebase
  refine ⟨C, hC, ?_⟩
  intro s r N _ p f W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  obtain ⟨F, H, hH, hpq, hRank, hLip, hFreq⟩ := hbase W.family.rank hp W.family.complexity
  let family := W.family.rebase F H hH hpq hRank
    (hLip W.family.vertical.lipBound W.family.vertical.lip_bound)
    (hFreq W.family.vertical.frequency W.family.vertical.height)
  let V : NativeCorrelationStructure s r N ((p + C) ^ C) f := {
    shifts := W.shifts
    nonempty := W.nonempty
    density := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpq))
      (Nat.cast_nonneg _)).trans W.density
    mixed := W.mixed.mono hpq
    family := family
    correlation := by
      intro h hh
      obtain ⟨U⟩ := W.correlation h hh
      exact ⟨U.mono hpq⟩
  }
  exact ⟨V, W.family.rebase_adapted F H hH hpq hRank _ _, rfl⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointComparisonTolerance
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def jointQuadratureAccuracy (n : ℕ) (G δ : ℝ) : ℝ :=
  δ / (2*(1+G)^n)

theorem jointQuadratureAccuracy_pos (n : ℕ) {G δ : ℝ} (hG : 0 ≤ G) (hδ : 0 < δ) :
    0 < jointQuadratureAccuracy n G δ := by unfold jointQuadratureAccuracy; positivity

theorem jointComparisonError_le (n : ℕ) {C G ε η δ : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : ε ≤ vectorSpatialAccuracy n (2+G*C) δ)
    (hη : η ≤ jointQuadratureAccuracy n G δ) :
    n*ε*(1+G*C+ε)^n+G^n*η ≤ δ := by
  have hGC := mul_nonneg hG hC
  have hA : 1 ≤ 2+G*C := by linarith
  have hacc := vectorSpatialAccuracy_pos n (show 0 < 2+G*C by positivity) hδ
  have hε1 := he.trans ((vectorSpatialAccuracy_le n hA hδ.le).trans hδ1)
  have hp : (1+G*C+ε)^n ≤ (2+G*C)^n :=
    pow_le_pow_left₀ (by positivity) (by linarith) n
  have hfirst : n*ε*(1+G*C+ε)^n ≤ δ/2 := by
    have hb : n*ε*(1+G*C+ε)^n ≤ n*vectorSpatialAccuracy n (2+G*C) δ*(2+G*C)^n :=
      mul_le_mul (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)) hp
        (by positivity) (by positivity)
    have hh := vectorSpatialAccuracy_error n (show 0 < 2+G*C by positivity) hδ.le
    nlinarith
  have hsecond : G^n*η ≤ δ/2 := by
    calc
      _ ≤ G^n*jointQuadratureAccuracy n G δ := mul_le_mul_of_nonneg_left hη (pow_nonneg hG n)
      _ ≤ (1+G)^n*jointQuadratureAccuracy n G δ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hG (by linarith) n) (jointQuadratureAccuracy_pos n hG hδ).le
      _ = δ/2 := by
        unfold jointQuadratureAccuracy
        have hz : (1+G)^n ≠ 0 := by positivity
        field_simp
  linarith

theorem jointQuadratureAccuracy_inverse_le_exp (n : ℕ) {G δ P : ℝ}
    (hG : 0 ≤ G) (hδ : 0 < δ) (hP : 0 ≤ P)
    (hGP : G ≤ Real.exp P) (hδP : δ⁻¹ ≤ Real.exp P) :
    (jointQuadratureAccuracy n G δ)⁻¹ ≤ Real.exp ((n+1)*(P+1)+n+1) := by
  have hA : 1+G ≤ Real.exp (P+1) := by
    rw [Real.exp_add]
    have hh := Real.one_le_exp_iff.mpr hP
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    nlinarith [Real.exp_pos P]
  have hi := vectorSpatialAccuracy_inverse_le_exp n (show 0 < 1+G by positivity) hδ hA
    (hδP.trans (Real.exp_le_exp.mpr (by linarith : P ≤ P+1)))
  apply le_trans _ hi
  unfold jointQuadratureAccuracy vectorSpatialAccuracy
  rw [inv_div, inv_div]
  apply div_le_div_of_nonneg_right _ hδ.le
  have hp : 0 ≤ (1+G)^n := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MixedAccuracyBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def mixedCoefficientAccuracy (S τ : ℝ) : ℝ := τ/(2*(1+S))

theorem mixedCoefficientAccuracy_pos {S τ : ℝ} (hS : 0 ≤ S) (hτ : 0 < τ) :
    0 < mixedCoefficientAccuracy S τ := by unfold mixedCoefficientAccuracy; positivity

theorem mixedCoefficientAccuracy_le {S τ : ℝ} (hS : 0 ≤ S) (hτ : 0 ≤ τ) :
    mixedCoefficientAccuracy S τ ≤ τ := by
  exact div_le_self hτ (by linarith : 1 ≤ 2*(1+S))

theorem mixedComparisonError_le {S τ δ E : ℝ} (hS : 0 ≤ S) (hτ : 0 ≤ τ)
    (hδ : δ ≤ τ/2) (hE : E ≤ mixedCoefficientAccuracy S τ) : δ+E*S ≤ τ := by
  have hden : 0 < 2*(1+S) := by positivity
  have hmul : mixedCoefficientAccuracy S τ*S ≤ τ/2 := by
    unfold mixedCoefficientAccuracy
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hh := mul_le_mul_of_nonneg_right hE hS
  linarith

theorem mixedJointComparisonError_le (n : ℕ) {C G S τ δ ε η : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hS : 0 ≤ S) (hε : 0 ≤ ε)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : δ ≤ τ/2)
    (he : ε ≤ vectorSpatialAccuracy n (2+G*C) (mixedCoefficientAccuracy S τ))
    (hη : η ≤ jointQuadratureAccuracy n G (mixedCoefficientAccuracy S τ)) :
    δ+(n*ε*(1+G*C+ε)^n+G^n*η)*S ≤ τ := by
  apply mixedComparisonError_le hS hτ.le hδ
  exact jointComparisonError_le n hC hG hε (mixedCoefficientAccuracy_pos hS hτ)
    ((mixedCoefficientAccuracy_le hS hτ.le).trans hτ1) he hη

theorem mixedCoefficientAccuracy_inverse_le_exp {S τ P : ℝ}
    (_hS : 0 ≤ S) (hτ : 0 < τ) (hP : 0 ≤ P)
    (hSP : S ≤ Real.exp P) (hτP : τ⁻¹ ≤ Real.exp P) :
    (mixedCoefficientAccuracy S τ)⁻¹ ≤ Real.exp (2*P+4) := by
  have hone : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  calc
    _ = 2*(1+S)*τ⁻¹ := by simp only [mixedCoefficientAccuracy, inv_div]; ring
    _ ≤ (4*Real.exp P)*Real.exp P :=
      mul_le_mul (by linarith) hτP (inv_nonneg.mpr hτ.le) (by positivity)
    _ = 4*Real.exp (2*P) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp 4*Real.exp (2*P) := mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.MixedGridBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def outputGridAccuracy (G C τ : ℝ) : ℝ := τ/(2*(1+G)*(1+C))

theorem outputGridAccuracy_pos {G C τ : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) (hτ : 0 < τ) :
    0 < outputGridAccuracy G C τ := by unfold outputGridAccuracy; positivity

theorem outputGridAccuracy_le {G C τ : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) (hτ : 0 ≤ τ) :
    outputGridAccuracy G C τ ≤ τ := by
  apply div_le_self hτ
  nlinarith [mul_nonneg hG hC]

theorem outputGridError_le {G C τ ε δ : ℝ} (hG : 0 ≤ G) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (he : ε ≤ mixedCoefficientAccuracy G τ) (hd : δ ≤ outputGridAccuracy G C τ) :
    G*(ε+C*δ) ≤ τ := by
  have hμ : 0 ≤ mixedCoefficientAccuracy G τ := by unfold mixedCoefficientAccuracy; positivity
  have hcδ : C*δ ≤ mixedCoefficientAccuracy G τ := by
    apply (mul_le_mul_of_nonneg_left hd hC).trans
    unfold outputGridAccuracy mixedCoefficientAccuracy
    have heq : C*(τ/(2*(1+G)*(1+C))) = (τ/(2*(1+G)))*(C/(1+C)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq]
    apply mul_le_of_le_one_right (by positivity)
    exact (div_le_one (by positivity : 0 < 1+C)).mpr (by linarith)
  calc
    _ ≤ G*(2*mixedCoefficientAccuracy G τ) := mul_le_mul_of_nonneg_left (by linarith) hG
    _ = τ*G/(1+G) := by unfold mixedCoefficientAccuracy; field_simp
    _ ≤ τ := (div_le_iff₀ (by positivity : 0 < 1+G)).mpr (by nlinarith)

theorem outputGridAccuracy_inverse_le_exp {G C τ P : ℝ}
    (_hG : 0 ≤ G) (hC : 0 ≤ C) (hτ : 0 < τ) (hP : 0 ≤ P)
    (hGP : G ≤ Real.exp P) (hCP : C ≤ Real.exp P) (hτP : τ⁻¹ ≤ Real.exp P) :
    (outputGridAccuracy G C τ)⁻¹ ≤ Real.exp (3*P+8) := by
  have hone : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have h8 : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  calc
    _ = 2*(1+G)*(1+C)*τ⁻¹ := by simp only [outputGridAccuracy, inv_div]; ring
    _ ≤ 2*(2*Real.exp P)*(2*Real.exp P)*Real.exp P := by
      gcongr <;> linarith
    _ = 8*Real.exp (3*P) := by
      have he : Real.exp (3*P) = Real.exp P*Real.exp P*Real.exp P := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ Real.exp 8*Real.exp (3*P) := mul_le_mul_of_nonneg_right h8 (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem outputGridQuadratureAllowance_le_exp (n : ℕ) {R K P : ℝ}
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hKP : K ≤ Real.exp P) :
    (2*R+2)^n*K ≤ Real.exp (n*(P+4)+P) := by
  have hone : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hbase : 2*R+2 ≤ Real.exp (P+4) := by
    calc
      _ ≤ 4*Real.exp P := by linarith
      _ ≤ Real.exp 4*Real.exp P := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [Real.add_one_le_exp (4 : ℝ)]
      _ = _ := by rw [← Real.exp_add, add_comm]
  calc
    _ ≤ (Real.exp (P+4))^n*Real.exp P :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hbase n) hKP hK (by positivity)
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem selectedOutput_card_split {I J : Type*} [Fintype I] [Fintype J] (s : J ↪ I) :
    Fintype.card (UnselectedColumn s)+Fintype.card J = Fintype.card I := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (selectedFreeFirstEquiv s)

noncomputable def mixedOutputGridAllowance {I J : Type*} [Fintype I] [Fintype J]
    (s : J ↪ I) (R K : ℝ) : ℝ :=
  (2*R)^Fintype.card (UnselectedColumn s)*((2*R+2)^Fintype.card J*K)

theorem mixedOutputGridAllowance_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (s : J ↪ I) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) :
    0 ≤ mixedOutputGridAllowance s R K := by
  unfold mixedOutputGridAllowance
  positivity

theorem mixedOutputGridAllowance_le {I J : Type*} [Fintype I] [Fintype J]
    (s : J ↪ I) {R K : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) :
    mixedOutputGridAllowance s R K ≤ (2*R+2)^Fintype.card I*K := by
  unfold mixedOutputGridAllowance
  calc
    _ ≤ (2*R+2)^Fintype.card (UnselectedColumn s)*((2*R+2)^Fintype.card J*K) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith : 2*R ≤ 2*R+2) _) (by positivity)
    _ = _ := by rw [← mul_assoc, ← pow_add, selectedOutput_card_split]

theorem mixedOutputGridAllowance_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (s : J ↪ I) {R K P : ℝ} (hR : 0 ≤ R) (hK : 0 ≤ K) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hKP : K ≤ Real.exp P) :
    mixedOutputGridAllowance s R K ≤ Real.exp (Fintype.card I*(P+4)+P) :=
  (mixedOutputGridAllowance_le s hR hK).trans
    (outputGridQuadratureAllowance_le_exp (Fintype.card I) hR hK hP hRP hKP)

theorem mixedOutputGridAccuracy_inverse_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (s : J ↪ I) {M R K τ P : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hτ : 0 < τ) (hP : 0 ≤ P) (hMP : M ≤ Real.exp P)
    (hRP : R ≤ Real.exp P) (hKP : K ≤ Real.exp P) (hτP : τ⁻¹ ≤ Real.exp P) :
    (outputGridAccuracy M (mixedOutputGridAllowance s R K) τ)⁻¹ ≤
      Real.exp (3*(Fintype.card I*(P+4)+P)+8) := by
  have hlarge : P ≤ Fintype.card I*(P+4)+P := by
    have hn : 0 ≤ (Fintype.card I : ℝ)*(P+4) := by positivity
    linarith
  exact outputGridAccuracy_inverse_le_exp hM (mixedOutputGridAllowance_nonneg s hR hK) hτ
    (hP.trans hlarge) (hMP.trans (Real.exp_le_exp.mpr hlarge))
    (mixedOutputGridAllowance_le_exp s hR hK hP hRP hKP)
    (hτP.trans (Real.exp_le_exp.mpr hlarge))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointTupleTolerance
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def coefficientRowAccuracy (n : ℕ) (η : ℝ) : ℝ := η/(4*(n+1))

theorem coefficientRowAccuracy_pos (n : ℕ) {η : ℝ} (hη : 0 < η) :
    0 < coefficientRowAccuracy n η := by unfold coefficientRowAccuracy; positivity

theorem coefficientRowAccuracy_sum (Q : Type*) [Fintype Q] {η : ℝ} (hη : 0 ≤ η) :
    2 * (∑ _q : Q, coefficientRowAccuracy (Fintype.card Q) η) ≤ η/2 := by
  simp only [coefficientRowAccuracy, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4*(Fintype.card Q+1))).mpr
  nlinarith

noncomputable def scalarTupleToleranceCutoff (α T : Type*)
    [Fintype α] [DecidableEq α] [Fintype T] (m : ℕ) (K ε : ℝ) : ℕ :=
  max 1 (max ((Fintype.card α+1)*m)
    (max ⌈2*scalarCubeGridBoundaryConstant α*m/volume.real (scalarCubeDomain α)⌉₊
      ⌈(Fintype.card T+1 : ℝ)*m*K/ε⌉₊))

theorem scalarTupleToleranceCutoff_mono_modulus (α T : Type*)
    [Fintype α] [DecidableEq α] [Fintype T] {m M : ℕ} {K ε : ℝ}
    (hm : m ≤ M) (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    scalarTupleToleranceCutoff α T m K ε ≤ scalarTupleToleranceCutoff α T M K ε := by
  have hB := (scalarCubeGridBoundaryConstant_pos α).le
  have hV := (scalarCubeDomain_volumeReal_pos α).le
  unfold scalarTupleToleranceCutoff
  gcongr

theorem scalarTupleToleranceCutoff_le (α T : Type*)
    [Fintype α] [DecidableEq α] [Fintype T] {m L : ℕ} {K ε : ℝ}
    (hL : 0 < L) (hsize : (Fintype.card α+1)*m ≤ L)
    (hboundary : 2*scalarCubeGridBoundaryConstant α*m/volume.real (scalarCubeDomain α) ≤ L)
    (htest : (Fintype.card T+1 : ℝ)*m*K/ε ≤ L) :
    scalarTupleToleranceCutoff α T m K ε ≤ L := by
  unfold scalarTupleToleranceCutoff
  exact max_le hL (max_le hsize (max_le (Nat.ceil_le.mpr hboundary) (Nat.ceil_le.mpr htest)))

theorem scalarTupleToleranceCutoff_mul (α T : Type*)
    [Fintype α] [DecidableEq α] [Fintype T] {m : ℕ} (hm : 0 < m) (K ε : ℝ) :
    scalarTupleToleranceCutoff α T m K ε ≤ m*scalarTupleToleranceCutoff α T 1 K ε := by
  let L := scalarTupleToleranceCutoff α T 1 K ε
  have hpos : 0 < L := (le_max_left _ _ : 1 ≤ L)
  have hs : (Fintype.card α+1)*1 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hb : ⌈2*scalarCubeGridBoundaryConstant α*1/volume.real (scalarCubeDomain α)⌉₊ ≤ L := by
    simpa only [Nat.cast_one] using
      (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (le_refl L)).2).2).1
  have ht : ⌈(Fintype.card T+1 : ℝ)*1*K/ε⌉₊ ≤ L := by
    simpa only [Nat.cast_one] using
      (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (le_refl L)).2).2).2
  apply scalarTupleToleranceCutoff_le α T (Nat.mul_pos hm hpos)
  · simpa only [Nat.mul_one, Nat.one_mul, Nat.mul_comm] using Nat.mul_le_mul_left m hs
  · have hbr := (Nat.le_ceil _).trans (show (⌈2*scalarCubeGridBoundaryConstant α*1 /
        volume.real (scalarCubeDomain α)⌉₊ : ℝ) ≤ L by exact_mod_cast hb)
    calc
      _ = (2*scalarCubeGridBoundaryConstant α*1/volume.real (scalarCubeDomain α)) * m := by ring
      _ ≤ (L : ℝ) * m := mul_le_mul_of_nonneg_right hbr (Nat.cast_nonneg m)
      _ = (m*L : ℕ) := by push_cast; ring
  · have htr := (Nat.le_ceil _).trans (show (⌈(Fintype.card T+1 : ℝ)*1*K/ε⌉₊ : ℝ) ≤ L by exact_mod_cast ht)
    calc
      _ = ((Fintype.card T+1 : ℝ)*1*K/ε) * m := by ring
      _ ≤ (L : ℝ) * m := mul_le_mul_of_nonneg_right htr (Nat.cast_nonneg m)
      _ = (m*L : ℕ) := by push_cast; ring

theorem scalarTupleToleranceCutoff_spec (α T : Type*)
    [Fintype α] [DecidableEq α] [Fintype T] {m : ℕ} {K ε : ℝ}
    {L : T → ℕ} (hε : 0 < ε) (h : ∀ j, scalarTupleToleranceCutoff α T m K ε ≤ L j) :
    (∀ j, 0 < L j) ∧ (∀ j, (Fintype.card α+1)*m ≤ L j) ∧
    (∀ j, scalarCubeGridBoundaryConstant α*((m : ℝ)/L j) < volume.real (scalarCubeDomain α)) ∧
    K * (∑ j, (m : ℝ)/L j) ≤ ε := by
  have hl (j) := (max_le_iff.mp (h j)).1
  have hs (j) := (max_le_iff.mp (max_le_iff.mp (h j)).2).1
  have hr (j) := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (h j)).2).2).1
  have ht (j) := (max_le_iff.mp (max_le_iff.mp (max_le_iff.mp (h j)).2).2).2
  have hL (j) : 0 < L j := hl j
  refine ⟨hL, hs, fun j => scalarCubeGrid_small_error_of_length α (hL j)
    ((Nat.le_ceil _).trans (by exact_mod_cast hr j)), ?_⟩
  have hn : (0 : ℝ) < Fintype.card T+1 := by positivity
  have hterm (j) : K*((m : ℝ)/L j) ≤ ε/(Fintype.card T+1) := by
    have hlen : (Fintype.card T+1 : ℝ)*m*K/ε ≤ L j :=
      (Nat.le_ceil _).trans (by exact_mod_cast ht j)
    have hh := (div_le_iff₀ hε).mp hlen
    have hp : (0 : ℝ) < L j := by exact_mod_cast hL j
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn).mpr
    nlinarith
  calc
    _ = ∑ j, K*((m : ℝ)/L j) := Finset.mul_sum ..
    _ ≤ ∑ _j : T, ε/(Fintype.card T+1) := Finset.sum_le_sum (fun j _ => hterm j)
    _ ≤ ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hn).mpr
      nlinarith

theorem coefficientComparisonError_le (Q T : Type*) [Fintype Q] [Fintype T]
    {η G D K K₀ mesh : ℝ} {m : ℕ} {L : T → ℕ}
    (hη : 0 < η) (hG : 0 ≤ G) (hD : 0 ≤ D) (hK : K ≤ K₀)
    (hL : K₀*(∑ j, (m : ℝ)/L j) ≤ mixedCoefficientAccuracy G (η/2))
    (hmesh : mesh ≤ outputGridAccuracy G D (η/2)) :
    2 * (∑ _q : Q, coefficientRowAccuracy (Fintype.card Q) η) +
      G * (K*(∑ j, (m : ℝ)/L j) + D*mesh) ≤ η := by
  have hs : 0 ≤ ∑ j, (m : ℝ)/L j := Finset.sum_nonneg (fun _ _ => by positivity)
  have ht := (mul_le_mul_of_nonneg_right hK hs).trans hL
  have ho := outputGridError_le hG hD (half_pos hη).le ht hmesh
  have hr := coefficientRowAccuracy_sum Q hη.le
  linarith

noncomputable def coefficientToleranceScale {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (b t ε L mesh : ℝ) (d : ℕ) : ℝ :=
  max 1 (max mesh⁻¹ (Real.exp
    (coefficientLogAllowance (Fintype.card I) (Fintype.card (UnselectedColumn s))
      (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card (UnselectedColumn s)) b t) +
      (Fintype.card I : ℝ)*(Fintype.card J+2*b+3)) * (1+ε⁻¹) * L^(d*(Fintype.card I+1))))

theorem coefficientToleranceScale_spec {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {C R b t ε L mesh H : ℝ} (d : ℕ)
    (hb : 0 ≤ b) (hC0 : 0 ≤ C) (hR0 : 0 ≤ R) (hε : 0 < ε) (hL : 0 ≤ L)
    (hC : C ≤ Real.exp b) (hR : R ≤ Real.exp b) (hmesh : 0 < mesh)
    (h : coefficientToleranceScale s b t ε L mesh d ≤ H) :
    0 < H ∧ 1 ≤ H ∧ 1/H ≤ mesh ∧ coefficientGridReplacementScale s C R b t ε L d ≤ H := by
  obtain ⟨h1, hrest⟩ := max_le_iff.mp h
  obtain ⟨hi, he⟩ := max_le_iff.mp hrest
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one h1
  refine ⟨hH, h1, ?_, (coefficientGridReplacementScale_le s d hb hC0 hR0 hε hL hC hR).trans he⟩
  apply (div_le_iff₀ hH).mpr
  have hh := mul_le_mul_of_nonneg_right hi hmesh.le
  rw [inv_mul_cancel₀ hmesh.ne'] at hh
  linarith

end Erdos3

end

section

namespace Erdos3

noncomputable def maskedProductAccuracy (N : ℕ) (W C η : ℝ) : ℝ :=
  η / (2*((N : ℝ)+1)*(2+W*C)^N)

theorem maskedProductAccuracy_pos (N : ℕ) {W C η : ℝ}
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hη : 0 < η) :
    0 < maskedProductAccuracy N W C η := by
  unfold maskedProductAccuracy
  positivity

theorem maskedProductAccuracy_le_one (N : ℕ) {W C η : ℝ}
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hη : η ≤ 1) :
    maskedProductAccuracy N W C η ≤ 1 := by
  have hbase : (1 : ℝ) ≤ 2+W*C := by nlinarith
  have hpow : (1 : ℝ) ≤ (2+W*C)^N := one_le_pow₀ hbase
  unfold maskedProductAccuracy
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

theorem maskedProductAccuracy_error {n N : ℕ} (hn : n ≤ N) {W C η : ℝ}
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hη : 0 < η) (hη1 : η ≤ 1) :
    n * maskedProductAccuracy N W C η *
      (1+W*C+maskedProductAccuracy N W C η)^n ≤ η/2 := by
  have he := maskedProductAccuracy_pos N hW hC hη
  have he1 := maskedProductAccuracy_le_one N hW hC hη1
  have hbase : (1 : ℝ) ≤ 2+W*C := by nlinarith
  have hpow : (1+W*C+maskedProductAccuracy N W C η)^n ≤ (2+W*C)^N :=
    (pow_le_pow_left₀ (by positivity) (by linarith) n).trans (pow_le_pow_right₀ hbase hn)
  have hn' : (n : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast hn.trans (Nat.le_succ N)
  calc
    _ ≤ ((N : ℝ)+1)*maskedProductAccuracy N W C η*(2+W*C)^N :=
      mul_le_mul (mul_le_mul_of_nonneg_right hn' he.le) hpow (by positivity) (by positivity)
    _ = η/2 := by
      unfold maskedProductAccuracy
      have hb : 2+W*C ≠ 0 := ne_of_gt (by positivity)
      have hN : (N : ℝ)+1 ≠ 0 := ne_of_gt (by positivity)
      field_simp

theorem maskedProductAccuracy_inverse_exp (N : ℕ) {W C η w q E : ℝ}
    (hW : 0 ≤ W) (hC : 0 ≤ C) (hη : 0 < η) (hw : 0 ≤ w) (hq : 0 ≤ q)
    (hWw : W ≤ Real.exp w) (hCq : C ≤ Real.exp q) (hηE : η⁻¹ ≤ Real.exp E) :
    (maskedProductAccuracy N W C η)⁻¹ ≤ Real.exp (E+N+3+N*(2+w+q)) := by
  have hWC : W*C ≤ Real.exp (w+q) := by
    rw [Real.exp_add]
    exact mul_le_mul hWw hCq hC (Real.exp_pos _).le
  have h1 : (1 : ℝ) ≤ Real.exp (w+q) := Real.one_le_exp_iff.mpr (add_nonneg hw hq)
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hb : 2+W*C ≤ Real.exp (2+w+q) := by
    calc
      _ ≤ 3*Real.exp (w+q) := by linarith
      _ ≤ Real.exp 2 * Real.exp (w+q) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hf : 2*((N : ℝ)+1) ≤ Real.exp ((N : ℝ)+3) := by
    calc
      _ ≤ Real.exp 3 * Real.exp (N : ℝ) :=
        mul_le_mul (by linarith [Real.add_one_le_exp (3 : ℝ)]) (Real.add_one_le_exp (N : ℝ))
          (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hp : (2+W*C)^N ≤ Real.exp (N*(2+w+q)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hb N
  rw [maskedProductAccuracy, inv_div, div_eq_mul_inv]
  calc
    _ ≤ Real.exp ((N : ℝ)+3) * Real.exp (N*(2+w+q)) * Real.exp E :=
      mul_le_mul (mul_le_mul hf hp (by positivity) (Real.exp_pos _).le)
        hηE (inv_nonneg.mpr hη.le) (by positivity)
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem principalAxisTupleIndex_card_le {D : Type*} [Fintype D]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] :
    Fintype.card (PrincipalTupleIndex (fun d : {d // P d} => B d.val) (fun d => h d.val)) ≤
      Fintype.card (PrincipalTupleIndex B h) := by
  apply Fintype.card_le_of_injective
    (fun z : PrincipalTupleIndex (fun d : {d // P d} => B d.val) (fun d => h d.val) =>
      (⟨z.1.val, z.2⟩ : PrincipalTupleIndex B h))
  intro a b hab
  rcases a with ⟨⟨a, ha⟩, x⟩
  rcases b with ⟨⟨b, hb⟩, y⟩
  cases hab
  rfl

theorem scalarTupleToleranceCutoff_card_le (α T V : Type*)
    [Fintype α] [DecidableEq α] [Fintype T] [Fintype V]
    (hcard : Fintype.card T ≤ Fintype.card V) (m : ℕ) {K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    scalarTupleToleranceCutoff α T m K ε ≤ scalarTupleToleranceCutoff α V m K ε := by
  unfold scalarTupleToleranceCutoff
  gcongr

noncomputable def maskedJointTupleBudget (α : Type*) [Fintype α] [DecidableEq α]
    (N : ℕ) (W C : ℝ) : ℝ :=
  (W*C)^N * (2*scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + N*C)

theorem maskedJointTupleBudget_nonneg (α : Type*) [Fintype α] [DecidableEq α]
    (N : ℕ) {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) :
    0 ≤ maskedJointTupleBudget α N W C := by
  have hB := (scalarCubeGridBoundaryConstant_pos α).le
  have hV := (scalarCubeDomain_volumeReal_pos α).le
  unfold maskedJointTupleBudget
  positivity

theorem maskedJointTupleQuadrature_le {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ)
    {n N : ℕ} (hn : n ≤ N) {W : ℝ} (hW : 1 ≤ W) (C : ℝ≥0) (hC : 1 ≤ C)
    (L : PrincipalTupleIndex B h → ℕ) (m : ℕ) :
    W^n * jointTupleQuadratureError (α := α) B h n C C L m ≤
      maskedJointTupleBudget α N W C * ∑ j, (m : ℝ)/L j := by
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hWC : (1 : ℝ) ≤ W*C := by nlinarith [C.coe_nonneg]
  have hB := (scalarCubeGridBoundaryConstant_pos α).le
  have hV := (scalarCubeDomain_volumeReal_pos α).le
  have hfactor : 0 ≤ 2*scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + n*(C : ℝ) :=
    by positivity
  have hfac : 2*scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + n*(C : ℝ) ≤
      2*scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + N*(C : ℝ) := by
    gcongr
  have hsum : 0 ≤ ∑ j : PrincipalTupleIndex B h, (m : ℝ)/L j :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    _ = ((W*(C : ℝ))^n *
        (2*scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + n*(C : ℝ))) *
          ∑ j : PrincipalTupleIndex B h, (m : ℝ)/L j := by
      simp only [jointTupleQuadratureError, mul_pow, div_eq_mul_inv]
      ring
    _ ≤ ((W*(C : ℝ))^N *
        (2*scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + N*(C : ℝ))) *
          ∑ j : PrincipalTupleIndex B h, (m : ℝ)/L j :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (pow_le_pow_right₀ hWC hn) hfac hfactor (by positivity)) hsum
    _ = _ := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelCoefficientLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem kernelJetInterpolationAllowance_le_exp (q h : ℕ) {κ b : ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hi : κ⁻¹ ≤ Real.exp b) :
    kernelJetInterpolationAllowance q h κ ≤
      Real.exp ((h : ℝ) * ((q : ℝ)^2 + q + b + 2)) := by
  have hq : (q : ℝ) ≤ Real.exp q := by linarith [Real.add_one_le_exp (q : ℝ)]
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hterm : (q : ℝ) * (2 * (q.factorial / κ)) ≤
      Real.exp ((q : ℝ)^2 + q + b + 1) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp q * (Real.exp 1 * (Real.exp ((q : ℝ)^2) * Real.exp b)) := by
        gcongr
        exact factorial_le_exp_sq q
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have he : 1 ≤ Real.exp ((q : ℝ)^2 + q + b + 1) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have hbase : 1 + (q : ℝ) * (2 * (q.factorial / κ)) ≤
      Real.exp ((q : ℝ)^2 + q + b + 2) := by
    calc
      _ ≤ 2 * Real.exp ((q : ℝ)^2 + q + b + 1) := by linarith
      _ ≤ Real.exp 1 * Real.exp ((q : ℝ)^2 + q + b + 1) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  unfold kernelJetInterpolationAllowance
  calc
    _ ≤ (Real.exp ((q : ℝ)^2 + q + b + 2)) ^ h := by gcongr
    _ = _ := (Real.exp_nat_mul _ _).symm

theorem kernelJetEntryAllowance_le_exp (q h : ℕ) :
    kernelJetEntryAllowance q h ≤ Real.exp ((q : ℝ) * (h + 1)) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq := Real.add_one_le_exp (q : ℝ)
  unfold kernelJetEntryAllowance
  calc
    _ ≤ (Real.exp 1) ^ q * (Real.exp q) ^ h := by gcongr
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

theorem kernelJetMinorThreshold_inv_le_exp (q n j h : ℕ) {κ b : ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hi : κ⁻¹ ≤ Real.exp b) :
    (kernelJetMinorThreshold q n j h κ)⁻¹ ≤
      Real.exp ((j : ℝ) * (h * n + h * ((q : ℝ)^2 + q + b + 2))) := by
  have hn := Real.add_one_le_exp (n : ℝ)
  have hQ := kernelJetInterpolationAllowance_le_exp q h hκ hb hi
  have hQpos := (kernelJetInterpolationAllowance_pos q h hκ).le
  simp only [kernelJetMinorThreshold, one_div, inv_inv]
  calc
    _ ≤ ((Real.exp n) ^ h *
        Real.exp ((h : ℝ) * ((q : ℝ)^2 + q + b + 2))) ^ j := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]

theorem kernelJetInverseAllowance_le_exp (q n j h : ℕ) {κ b : ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hi : κ⁻¹ ≤ Real.exp b) :
    kernelJetInverseAllowance q n j h κ ≤
      Real.exp ((j : ℝ) + (j : ℝ)^2 +
        (j - 1 : ℕ) * ((q : ℝ) * (h + 1)) +
        j * (h * n + h * ((q : ℝ)^2 + q + b + 2))) := by
  have hj : (j : ℝ) ≤ Real.exp j := by linarith [Real.add_one_le_exp (j : ℝ)]
  have hE := kernelJetEntryAllowance_le_exp q h
  have hEin := (kernelJetEntryAllowance_pos q h).le
  have hminor := kernelJetMinorThreshold_inv_le_exp q n j h hκ hb hi
  have hminorpos := (kernelJetMinorThreshold_pos q n j h hκ).le
  unfold kernelJetInverseAllowance
  rw [div_eq_mul_inv]
  calc
    _ ≤ Real.exp j * ((Real.exp ((j : ℝ)^2) *
        (Real.exp ((q : ℝ) * (h + 1))) ^ (j - 1)) *
        Real.exp ((j : ℝ) * (h * n + h * ((q : ℝ)^2 + q + b + 2)))) := by
      gcongr
      exact factorial_le_exp_sq j
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

end Erdos3

end

section

namespace Erdos3

theorem goodKernel_common_period {Q α J : Type*}
    [Fintype α] [DecidableEq α] [Fintype J]
    {O : Q → Type*} [∀ q, Fintype (O q)]
    {L B : ℕ} {κ : ℝ} (selection : α ↪ J)
    (x : J → IntegerScalarCubeBox α L) (hx : GoodScalarKernelTuple selection κ B x)
    (smax : ℕ) (hsmax : 1 ≤ smax) (degree : Q → ℕ) (hdegree : ∀ q, degree q ≤ smax)
    (rows : ∀ q, O q → Finset α) (hinj : ∀ q, Function.Injective (rows q))
    (hrows : ∀ q i, (rows q i).card ≤ degree q) :
    ∃ m : ℕ, 0 < m ∧ m ≤ B^smax ∧
      (∀ root : J → ℤ, integerScalarLattice (Unit ⊕ α) (m : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ q, integerScalarLattice (O q) (m : ℤ) ≤
        (scalarKernelIntegerJet x (degree q) (rows q)).mulVecLin.range) := by
  obtain ⟨a, ha, haB, hp⟩ := hx.2
  refine ⟨a^smax, pow_pos ha _, Nat.pow_le_pow_left haB _, ?_, ?_⟩
  · intro root
    rw [selectedSpatial_full_image, Nat.cast_pow]
    apply (integerScalarLattice_pow_le (a : ℤ) hsmax).trans
    simpa only [pow_one] using rootDifferenceMatrix_period root (scalarCubeDifferenceMatrix x) (a : ℤ) hp
  · intro q
    rw [Nat.cast_pow]
    exact boundedDegreeIntegerJetMatrix_common_period _ _ (a : ℤ) hp smax (degree q)
      (hdegree q) (rows q) (hinj q) (hrows q)

theorem goodKernel_mapped_pivots {Q α J K Z X : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    {O N : Q → Type*} [∀ q, Fintype (O q)] [∀ q, DecidableEq (O q)]
    [∀ q, Fintype (N q)] [∀ q, DecidableEq (N q)]
    {L B : ℕ} {κ : ℝ} (hL : 0 < L) (selection : α ↪ J) (hκ : 0 < κ)
    (x : J → IntegerScalarCubeBox α L) (hx : GoodScalarKernelTuple selection κ B x)
    (degree : Q → ℕ) (rows : ∀ q, O q → Finset α)
    (hinj : ∀ q, Function.Injective (rows q)) (hrows : ∀ q i, (rows q i).card ≤ degree q) :
    ∃ s : ∀ q, O q ↪ BoundedIntegerExponent J (degree q),
      (∀ q, ((scalarKernelIntegerJet x (degree q) (rows q)).submatrix id (s q)).det ≠ 0) ∧
      ∀ (H : Q → ℝ), (∀ q, 0 < H q) →
      ∀ (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ X)
        (z : Z → ℤ) (y : X → ℤ) (T : K → ℝ),
      (∀ k, 0 < T k) → (∀ k, T k ≤ (L : ℝ)) →
      (∀ q n, (e q n).sum (fun _ d => d) ≤ degree q) →
      (∀ k a, |((Sum.elim z y (input k a) : ℤ) : ℝ)/T k| ≤ 1) →
      ∀ G : ℝ, (∀ q, (((B^degree q)^Fintype.card (O q) : ℕ) : ℝ) ≤ G) →
      ∀ q, CoefficientFiberControl
        (Matrix.fromCols (scalarKernelIntegerJet x (degree q) (rows q))
          (integerMappedJetMatrix (e q) input z (rows q) y))
        ((s q).trans Function.Embedding.inl)
        (Sum.elim (kernelJetCoefficientScale J (degree q) L (H q))
          (fun n => H q / monomialScale T (e q n)))
        (H q) L (degree q) (kernelJetEntryAllowance (Fintype.card α) (degree q))
        (kernelJetInverseAllowance (Fintype.card α) (Fintype.card J) (Fintype.card (O q)) (degree q) κ) G := by
  classical
  have hchoice (q) := goodScalarKernelTuple_fixed_jet_pivot hL selection hκ x hx
    (degree q) (rows q) (hinj q) (hrows q)
  choose s hd hi using hchoice
  refine ⟨s, hd, ?_⟩
  intro H hH e input z y T hT hTL he hn G hG q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [fromCols_left_pivot] using hd q
  · intro j
    cases j with
    | inl a => exact kernelJetCoefficientScale_lower J (degree q) (by exact_mod_cast hL) (hH q).le a
    | inr n => exact kernelCoefficientScale_lower T hT (hH q).le (by exact_mod_cast hL) hTL (e q n) (he q n)
  · intro i j
    exact scalarKernelJet_integer_entry hL x (degree q) (rows q) i (s q j)
  · intro i j
    rw [normalizedIntegerColumns_fromCols]
    cases j with
    | inl a =>
      simpa only [Matrix.fromCols_apply_inl, normalizedIntegerColumns_entry_div] using
        scalarKernelJet_normalized_entry hL x (degree q) (rows q) (hH q).ne' i a
    | inr n =>
      simpa only [Matrix.fromCols_apply_inr, normalizedIntegerColumns_entry_div,
        integerMappedJetMatrix, integerMappedCubeTuple] using
        normalizedAffineMonomialJetMatrix_bound
        (fun k => Sum.elim z y (input k none)) (fun a k => Sum.elim z y (input k (some a)))
        (e q) (rows q) T (he q) (fun k => hn k none) (fun a k => hn k (some a)) (hH q).ne' i n
  · rw [fromCols_left_pivot]
    exact hi q (H q) (hH q).ne'
  · have hb := scalarKernelJet_extended_index selection x hx (degree q) (rows q)
      (hinj q) (hrows q) (integerMappedJetMatrix (e q) input z (rows q) y)
    have hb' : ((Matrix.fromCols (scalarKernelIntegerJet x (degree q) (rows q))
        (integerMappedJetMatrix (e q) input z (rows q) y)).mulVecLin.range.toAddSubgroup.index : ℝ) ≤
        (((B^degree q)^Fintype.card (O q) : ℕ) : ℝ) := by exact_mod_cast hb
    exact hb'.trans (hG q)

end Erdos3

end

section

namespace Erdos3

theorem scalarKernel_real_entry_bound {α J O : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] {L : ℕ} (hL : 0 < L)
    (x : J → IntegerScalarCubeBox α L) (degree : ℕ) (rows : O → Finset α)
    (i : O) (a : BoundedIntegerExponent J degree) :
    |normalizedScalarKernelJet x degree rows i a| ≤ kernelJetEntryAllowance (Fintype.card α) degree := by
  have hc (j : J) (i : Option α) : |(x j i : ℝ) / L| ≤ 1 :=
    (norm_le_pi_norm (fun i => (x j i : ℝ) / L) i).trans
      (integerScalarCubeBox_normalized_norm_le hL (x j))
  exact boundedDegreeRealJetMatrix_entry_bound _ _ (fun j => hc j none)
    (fun i j => hc j (some i)) degree rows i a

theorem scalarKernelFixed_operator_bounds {α J O : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L : ℕ} (hL : 0 < L)
    (x : J → IntegerScalarCubeBox α L) (degree : ℕ) (rows : O → Finset α)
    (s : O ↪ BoundedIntegerExponent J degree)
    (hs : ((scalarKernelIntegerJet x degree rows).submatrix id s).det ≠ 0) :
    ‖(scalarKernelFixedPivot hL x degree rows s hs).toContinuousLinearMap‖ ≤
      Fintype.card O * kernelJetEntryAllowance (Fintype.card α) degree ∧
    ‖scalarKernelFixedFree x degree rows s‖ ≤
      Fintype.card (UnselectedColumn s) * kernelJetEntryAllowance (Fintype.card α) degree := by
  constructor
  · rw [scalarKernelFixedPivot, normalizedPivotEquiv_coe,
      normalized_scalarKernel_pivot x degree rows s one_ne_zero]
    exact matrixSupCLM_norm_le _ (kernelJetEntryAllowance_pos _ _).le
      (fun i j => scalarKernel_real_entry_bound hL x degree rows i (s j))
  · exact matrixSupCLM_norm_le _ (kernelJetEntryAllowance_pos _ _).le
      (fun i j => scalarKernel_real_entry_bound hL x degree rows i j.val)

theorem goodKernel_fixed_pivots {Q α J : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    {O : Q → Type*} [∀ q, Fintype (O q)] [∀ q, DecidableEq (O q)]
    {L B : ℕ} {κ : ℝ} (hL : 0 < L) (selection : α ↪ J) (hκ : 0 < κ)
    (x : J → IntegerScalarCubeBox α L) (hx : GoodScalarKernelTuple selection κ B x)
    (degree : Q → ℕ) (rows : ∀ q, O q → Finset α)
    (hinj : ∀ q, Function.Injective (rows q)) (hrows : ∀ q i, (rows q i).card ≤ degree q) :
    ∃ s : ∀ q, O q ↪ BoundedIntegerExponent J (degree q),
    ∃ hs : ∀ q, ((scalarKernelIntegerJet x (degree q) (rows q)).submatrix id (s q)).det ≠ 0,
      ∀ q, ‖(scalarKernelFixedPivot hL x (degree q) (rows q) (s q) (hs q)).symm.toContinuousLinearMap‖ ≤
        kernelJetInverseAllowance (Fintype.card α) (Fintype.card J) (Fintype.card (O q)) (degree q) κ := by
  classical
  have hc (q) := goodScalarKernelTuple_fixed_jet_pivot hL selection hκ x hx
    (degree q) (rows q) (hinj q) (hrows q)
  choose s hs hi using hc
  refine ⟨s, hs, fun q => ?_⟩
  rw [scalarKernelFixedPivot, normalizedPivotEquiv_inverse_eq]
  exact hi q 1 one_ne_zero

theorem fixedKernel_mapped_control {α J O N K Z X : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype N] [DecidableEq N]
    {L B : ℕ} {κ H U G : ℝ} (hL : 0 < L) (selection : α ↪ J)
    (x : J → IntegerScalarCubeBox α L) (hx : GoodScalarKernelTuple selection κ B x)
    (degree : ℕ) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hrows : ∀ i, (rows i).card ≤ degree) (s : O ↪ BoundedIntegerExponent J degree)
    (hs : ((scalarKernelIntegerJet x degree rows).submatrix id s).det ≠ 0)
    (hi : ‖(scalarKernelFixedPivot hL x degree rows s hs).symm.toContinuousLinearMap‖ ≤ U)
    (hH : 0 < H) (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X)
    (z : Z → ℤ) (y : X → ℤ) (T : K → ℝ) (hT : ∀ k, 0 < T k)
    (hTL : ∀ k, T k ≤ (L : ℝ)) (he : ∀ n, (e n).sum (fun _ d => d) ≤ degree)
    (hn : ∀ k a, |((Sum.elim z y (input k a) : ℤ) : ℝ)/T k| ≤ 1)
    (hG : (((B^degree)^Fintype.card O : ℕ) : ℝ) ≤ G) :
    CoefficientFiberControl
      (Matrix.fromCols (scalarKernelIntegerJet x degree rows) (integerMappedJetMatrix e input z rows y))
      (s.trans Function.Embedding.inl)
      (Sum.elim (kernelJetCoefficientScale J degree L H) (fun n => H / monomialScale T (e n)))
      H L degree (kernelJetEntryAllowance (Fintype.card α) degree) U G := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [fromCols_left_pivot] using hs
  · intro j
    cases j with
    | inl a => exact kernelJetCoefficientScale_lower J degree (by exact_mod_cast hL) hH.le a
    | inr n => exact kernelCoefficientScale_lower T hT hH.le (by exact_mod_cast hL) hTL (e n) (he n)
  · intro i j
    exact scalarKernelJet_integer_entry hL x degree rows i (s j)
  · intro i j
    rw [normalizedIntegerColumns_fromCols]
    cases j with
    | inl a =>
      simpa only [Matrix.fromCols_apply_inl, normalizedIntegerColumns_entry_div] using
        scalarKernelJet_normalized_entry hL x degree rows hH.ne' i a
    | inr n =>
      simpa only [Matrix.fromCols_apply_inr, normalizedIntegerColumns_entry_div,
        integerMappedJetMatrix, integerMappedCubeTuple] using
        normalizedAffineMonomialJetMatrix_bound
          (fun k => Sum.elim z y (input k none)) (fun a k => Sum.elim z y (input k (some a)))
          e rows T he (fun k => hn k none) (fun a k => hn k (some a)) hH.ne' i n
  · rw [fromCols_left_pivot]
    change ‖(matrixSupCLM (normalizedIntegerPivot ((scalarKernelIntegerJet x degree rows).submatrix id s)
      (fun i => kernelJetCoefficientScale J degree L H (s i)) (fun _ => H))).inverse‖ ≤ U
    rw [← normalizedPivotEquiv_inverse_eq _ hs
      (fun i => kernelJetCoefficientScale J degree L H (s i)) (fun _ => H)
      (fun i => kernelJetCoefficientScale_pos J degree (by exact_mod_cast hL) hH (s i)) (fun _ => hH),
      scalarKernel_pivot_scale_independent hL x degree rows s hs hH]
    exact hi
  · have hb := scalarKernelJet_extended_index selection x hx degree rows hinj hrows
      (integerMappedJetMatrix e input z rows y)
    have hb' : ((Matrix.fromCols (scalarKernelIntegerJet x degree rows)
        (integerMappedJetMatrix e input z rows y)).mulVecLin.range.toAddSubgroup.index : ℝ) ≤
        (((B^degree)^Fintype.card O : ℕ) : ℝ) := by exact_mod_cast hb
    exact hb'.trans hG

end Erdos3

end

section

namespace Erdos3

def kernelPeriodCandidate {B : ℕ} (degree : ℕ) (a : Fin B) : ℕ :=
  (a.val + 1) ^ degree

theorem kernelPeriodCandidate_pos {B : ℕ} (degree : ℕ) (a : Fin B) :
    0 < kernelPeriodCandidate degree a :=
  pow_pos (Nat.succ_pos _) _

instance kernelPeriodCandidate_neZero {B : ℕ} (degree : ℕ) (a : Fin B) :
    NeZero (kernelPeriodCandidate degree a) :=
  ⟨(kernelPeriodCandidate_pos degree a).ne'⟩

theorem kernelPeriodCandidate_le {B : ℕ} (degree : ℕ) (a : Fin B) :
    kernelPeriodCandidate degree a ≤ B ^ degree :=
  Nat.pow_le_pow_left (Nat.succ_le_of_lt a.isLt) _

theorem kernelPeriodCandidate_le_exp {B : ℕ} {p : ℝ}
    (hB : (B : ℝ) ≤ Real.exp p) (degree : ℕ) (a : Fin B) :
    (kernelPeriodCandidate degree a : ℝ) ≤ Real.exp (degree * p) := by
  calc
    _ ≤ (B : ℝ) ^ degree := by exact_mod_cast kernelPeriodCandidate_le degree a
    _ ≤ (Real.exp p) ^ degree := pow_le_pow_left₀ (Nat.cast_nonneg _) hB _
    _ = _ := (Real.exp_nat_mul p degree).symm

theorem goodKernel_periodFamily {Q α J : Type*}
    [Fintype α] [DecidableEq α] [Fintype J]
    {O : Q → Type*} [∀ q, Fintype (O q)]
    {L B : ℕ} {κ : ℝ} (selection : α ↪ J)
    (x : J → IntegerScalarCubeBox α L) (hx : GoodScalarKernelTuple selection κ B x)
    (smax : ℕ) (hsmax : 1 ≤ smax) (degree : Q → ℕ) (hdegree : ∀ q, degree q ≤ smax)
    (rows : ∀ q, O q → Finset α) (hinj : ∀ q, Function.Injective (rows q))
    (hrows : ∀ q i, (rows q i).card ≤ degree q) :
    ∃ a : Fin B,
      (∀ root : J → ℤ, integerScalarLattice (Unit ⊕ α) (kernelPeriodCandidate smax a : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ q, integerScalarLattice (O q) (kernelPeriodCandidate smax a : ℤ) ≤
        (scalarKernelIntegerJet x (degree q) (rows q)).mulVecLin.range) := by
  obtain ⟨a, ha, haB, hp⟩ := hx.2
  let candidate : Fin B := ⟨a - 1, by omega⟩
  have hc : candidate.val + 1 = a := by dsimp [candidate]; omega
  refine ⟨candidate, ?_, ?_⟩
  · intro root
    rw [selectedSpatial_full_image, kernelPeriodCandidate, hc, Nat.cast_pow]
    apply (integerScalarLattice_pow_le (a : ℤ) hsmax).trans
    simpa only [pow_one] using
      rootDifferenceMatrix_period root (scalarCubeDifferenceMatrix x) (a : ℤ) hp
  · intro q
    rw [kernelPeriodCandidate, hc, Nat.cast_pow]
    exact boundedDegreeIntegerJetMatrix_common_period _ _ (a : ℤ) hp smax (degree q)
      (hdegree q) (rows q) (hinj q) (hrows q)

end Erdos3

end

section

namespace Erdos3

theorem goodKernel_periodFamily_uniform_rows {α J : Type*}
    [Fintype α] [DecidableEq α] [Fintype J]
    {L B : ℕ} {κ : ℝ} (selection : α ↪ J)
    (x : J → IntegerScalarCubeBox α L) (hx : GoodScalarKernelTuple selection κ B x)
    (smax : ℕ) (hsmax : 1 ≤ smax) :
    ∃ candidate : Fin B,
      (∀ root : J → ℤ, integerScalarLattice (Unit ⊕ α) (kernelPeriodCandidate smax candidate : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      ∀ (O : Type*) [Fintype O] (degree : ℕ), degree ≤ smax →
        ∀ rows : O → Finset α, Function.Injective rows →
          (∀ o, (rows o).card ≤ degree) →
            integerScalarLattice O (kernelPeriodCandidate smax candidate : ℤ) ≤
              (scalarKernelIntegerJet x degree rows).mulVecLin.range := by
  obtain ⟨a, ha, haB, hp⟩ := hx.2
  let candidate : Fin B := ⟨a - 1, by omega⟩
  have hc : candidate.val + 1 = a := by dsimp [candidate]; omega
  refine ⟨candidate, ?_, ?_⟩
  · intro root
    rw [selectedSpatial_full_image, kernelPeriodCandidate, hc, Nat.cast_pow]
    apply (integerScalarLattice_pow_le (a : ℤ) hsmax).trans
    simpa only [pow_one] using rootDifferenceMatrix_period root (scalarCubeDifferenceMatrix x) (a : ℤ) hp
  · intro O hO degree hdegree rows hinj hrows
    rw [kernelPeriodCandidate, hc, Nat.cast_pow]
    exact boundedDegreeIntegerJetMatrix_common_period _ _ (a : ℤ) hp smax degree
      hdegree rows hinj hrows

noncomputable def goodKernelUniformCandidate {α J : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] {L B : ℕ} {κ : ℝ}
    (selection : α ↪ J) (x : J → IntegerScalarCubeBox α L)
    (hx : GoodScalarKernelTuple selection κ B x) (_height : ℕ) : Fin B :=
  ⟨Classical.choose hx.2 - 1, by
    have h := Classical.choose_spec hx.2
    omega⟩

theorem goodKernelUniformCandidate_spec {α J : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] {L B : ℕ} {κ : ℝ}
    (selection : α ↪ J) (x : J → IntegerScalarCubeBox α L)
    (hx : GoodScalarKernelTuple selection κ B x) (height : ℕ) :
    let period := kernelPeriodCandidate (height + 1) (goodKernelUniformCandidate selection x hx height)
    (∀ root : J → ℤ, integerScalarLattice (Unit ⊕ α) (period : ℤ) ≤
      pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
        (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
    ∀ (O : Type*) [Fintype O] (degree : ℕ), degree ≤ height + 1 →
      ∀ rows : O → Finset α, Function.Injective rows →
        (∀ o, (rows o).card ≤ degree) →
          integerScalarLattice O (period : ℤ) ≤ (scalarKernelIntegerJet x degree rows).mulVecLin.range :=
by
  let a := Classical.choose hx.2
  obtain ⟨ha, haB, hp⟩ := Classical.choose_spec hx.2
  have hc : (goodKernelUniformCandidate selection x hx height).val + 1 = a := by
    dsimp only [goodKernelUniformCandidate, a]
    omega
  refine ⟨?_, ?_⟩
  · intro root
    rw [selectedSpatial_full_image, kernelPeriodCandidate, hc, Nat.cast_pow]
    apply (integerScalarLattice_pow_le (a : ℤ) (by omega : 1 ≤ height + 1)).trans
    simpa only [pow_one] using rootDifferenceMatrix_period root (scalarCubeDifferenceMatrix x) (a : ℤ) hp
  · intro O hO degree hdegree rows hinj hrows
    rw [kernelPeriodCandidate, hc, Nat.cast_pow]
    exact boundedDegreeIntegerJetMatrix_common_period _ _ (a : ℤ) hp (height + 1) degree
      hdegree rows hinj hrows

theorem integerScalarLattice_le_of_nat_dvd {O : Type*} [Fintype O] {a b : ℕ}
    (h : a ∣ b) : integerScalarLattice O (b : ℤ) ≤ integerScalarLattice O (a : ℤ) := by
  obtain ⟨c, rfl⟩ := h
  rintro y ⟨z, rfl⟩
  refine ⟨(c : ℤ) • z, ?_⟩
  change (a : ℤ) • ((c : ℤ) • z) = ((a * c : ℕ) : ℤ) • z
  rw [smul_smul, Nat.cast_mul]

theorem kernelPeriodCandidate_cover {B : ℕ} (smax : ℕ) (candidate : Fin B)
    {d₀ : ℕ} (hd₀ : 0 < d₀) {D P : ℝ}
    (hd : (d₀ : ℝ) ≤ Real.exp D) (hB : (B : ℝ) ≤ Real.exp P) :
    ∃ d : ℕ, 0 < d ∧ d₀ ∣ d ∧ kernelPeriodCandidate smax candidate ∣ d ∧
      d₀ ≤ d ∧ (d : ℝ) ≤ Real.exp (D + smax * P) := by
  refine ⟨d₀ * kernelPeriodCandidate smax candidate,
    Nat.mul_pos hd₀ (kernelPeriodCandidate_pos _ _), dvd_mul_right _ _, dvd_mul_left _ _, ?_, ?_⟩
  · exact Nat.le_mul_of_pos_right _ (kernelPeriodCandidate_pos _ _)
  · rw [Nat.cast_mul, Real.exp_add]
    exact mul_le_mul hd (kernelPeriodCandidate_le_exp hB smax candidate)
      (Nat.cast_nonneg _) (Real.exp_nonneg _)

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

def kernelInverseLog (q n j d : ℕ) (p : ℝ) : ℝ :=
  (j : ℝ) + (j : ℝ)^2 + (j - 1 : ℕ) * ((q : ℝ) * (d + 1)) +
    j * (d * n + d * ((q : ℝ)^2 + q + p + 2))

def kernelGeometryLog (q n j k d : ℕ) (p : ℝ) : ℝ :=
  p + j + k + (q : ℝ) * (d + 1) + kernelInverseLog q n j d p

theorem kernelGeometryLog_bounds (q n j k d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ kernelGeometryLog q n j k d p ∧ p ≤ kernelGeometryLog q n j k d p ∧
    kernelInverseLog q n j d p ≤ kernelGeometryLog q n j k d p ∧
    (j : ℝ) + (q : ℝ) * (d + 1) ≤ kernelGeometryLog q n j k d p ∧
    (k : ℝ) + (q : ℝ) * (d + 1) ≤ kernelGeometryLog q n j k d p := by
  have hi : 0 ≤ kernelInverseLog q n j d p := by unfold kernelInverseLog; positivity
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have he : 0 ≤ (q : ℝ) * (d + 1) := by positivity
  unfold kernelGeometryLog
  constructor
  · positivity
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem nat_mul_kernelEntry_le_exp (a q d : ℕ) :
    (a : ℝ) * kernelJetEntryAllowance q d ≤ Real.exp ((a : ℝ) + (q : ℝ) * (d + 1)) := by
  have ha : (a : ℝ) ≤ Real.exp a := by linarith [Real.add_one_le_exp (a : ℝ)]
  calc
    _ ≤ Real.exp a * Real.exp ((q : ℝ) * (d + 1)) :=
      mul_le_mul ha (kernelJetEntryAllowance_le_exp q d) (kernelJetEntryAllowance_pos q d).le (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm

theorem fixedKernel_geometry_le_exp {α J O : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] {L M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (x : J → IntegerScalarCubeBox α L) (d : ℕ) (rows : O → Finset α)
    (s : O ↪ BoundedIntegerExponent J d)
    (hs : ((scalarKernelIntegerJet x d rows).submatrix id s).det ≠ 0)
    (hi : ‖(scalarKernelFixedPivot hL x d rows s hs).symm.toContinuousLinearMap‖ ≤
      kernelJetInverseAllowance (Fintype.card α) (Fintype.card J) (Fintype.card O) d (1/(M : ℝ)))
    {p : ℝ} (hp : 0 ≤ p) (hMp : (M : ℝ) ≤ Real.exp p) :
    let P := kernelGeometryLog (Fintype.card α) (Fintype.card J) (Fintype.card O)
      (Fintype.card (BoundedIntegerExponent J d)) d p
    ‖(scalarKernelFixedPivot hL x d rows s hs).toContinuousLinearMap‖ ≤ Real.exp P ∧
    ‖(scalarKernelFixedPivot hL x d rows s hs).symm.toContinuousLinearMap‖ ≤ Real.exp P ∧
    ‖scalarKernelFixedFree x d rows s‖ ≤ Real.exp P := by
  dsimp only
  have hb := kernelGeometryLog_bounds (Fintype.card α) (Fintype.card J) (Fintype.card O)
    (Fintype.card (BoundedIntegerExponent J d)) d hp
  have he := scalarKernelFixed_operator_bounds hL x d rows s hs
  have hcard : Fintype.card (UnselectedColumn s) ≤ Fintype.card (BoundedIntegerExponent J d) :=
    Fintype.card_subtype_le _
  refine ⟨he.1.trans ((nat_mul_kernelEntry_le_exp _ _ _).trans (Real.exp_le_exp.mpr hb.2.2.2.1)), ?_, ?_⟩
  · apply hi.trans
    apply (kernelJetInverseAllowance_le_exp (Fintype.card α) (Fintype.card J) (Fintype.card O) d
      (one_div_pos.mpr (by exact_mod_cast hM)) hp (by simpa only [one_div, inv_inv] using hMp)).trans
    exact Real.exp_le_exp.mpr hb.2.2.1
  · apply he.2.trans
    apply (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard : (Fintype.card (UnselectedColumn s) : ℝ) ≤
      Fintype.card (BoundedIntegerExponent J d)) (kernelJetEntryAllowance_pos _ _).le).trans
    exact (nat_mul_kernelEntry_le_exp _ _ _).trans (Real.exp_le_exp.mpr hb.2.2.2.2)

noncomputable def kernelRowOutputLog (q n j k u d : ℕ) (p : ℝ) : ℝ :=
  let P := kernelGeometryLog q n j k d p
  (j : ℝ)^2 + (j + 1) * P + affineProfileLogBound k p + k * (P + 1) +
    jetOutputRadiusLog q u d P + 1

theorem kernelRowOutputLog_nonneg (q n j k u d : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ kernelRowOutputLog q n j k u d p := by
  have hP := (kernelGeometryLog_bounds q n j k d hp).1
  have hf := affineProfileLogBound_nonneg k hp
  have hr := jetOutputRadiusLog_nonneg q u d hP
  unfold kernelRowOutputLog
  positivity

theorem fixedKernel_output_le_exp {α J O N : Type*}
    [Fintype α] [DecidableEq α] [Fintype J] [DecidableEq J]
    [Fintype O] [DecidableEq O] [Fintype N]
    {L M : ℕ} (hL : 0 < L) (hM : 0 < M)
    (x : J → IntegerScalarCubeBox α L) (d : ℕ) (rows : O → Finset α)
    (s : O ↪ BoundedIntegerExponent J d)
    (hs : ((scalarKernelIntegerJet x d rows).submatrix id s).det ≠ 0)
    (hi : ‖(scalarKernelFixedPivot hL x d rows s hs).symm.toContinuousLinearMap‖ ≤
      kernelJetInverseAllowance (Fintype.card α) (Fintype.card J) (Fintype.card O) d (1/(M : ℝ)))
    (δ R : ℝ≥0) (hδ : 0 < δ) {p : ℝ} (hp : 0 ≤ p) (hMp : (M : ℝ) ≤ Real.exp p)
    (hR : (R : ℝ) ≤ Real.exp p) (hδp : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    let E := scalarKernelFixedPivot hL x d rows s hs
    let F := scalarKernelFixedFree x d rows s
    let B := kernelRowOutputLog (Fintype.card α) (Fintype.card J) (Fintype.card O)
      (Fintype.card (BoundedIntegerExponent J d)) (Fintype.card N) d p
    (pivotKernelCap (UnselectedColumn s) E R (δ⁻¹^Fintype.card (BoundedIntegerExponent J d)) : ℝ) ≤ Real.exp B ∧
    (pivotKernelLip (UnselectedColumn s) E R (affineProductProfileLip (BoundedIntegerExponent J d) δ) : ℝ) ≤ Real.exp B ∧
    (normalizedJetOutputRadius α N E F d R R : ℝ) ≤ Real.exp B := by
  dsimp only
  let P := kernelGeometryLog (Fintype.card α) (Fintype.card J) (Fintype.card O)
    (Fintype.card (BoundedIntegerExponent J d)) d p
  have hb := kernelGeometryLog_bounds (Fintype.card α) (Fintype.card J) (Fintype.card O)
    (Fintype.card (BoundedIntegerExponent J d)) d hp
  have hnorm := fixedKernel_geometry_le_exp hL hM x d rows s hs hi hp hMp
  have hP : 0 ≤ P := hb.1
  have hRP : (R : ℝ) ≤ Real.exp P := hR.trans (Real.exp_le_exp.mpr hb.2.1)
  have hprof := affineProfileLogBound_nonneg (Fintype.card (BoundedIntegerExponent J d)) hp
  have hrad := jetOutputRadiusLog_nonneg (Fintype.card α) (Fintype.card N) d hb.1
  have hcard : (Fintype.card (UnselectedColumn s) : ℝ) ≤ Fintype.card (BoundedIntegerExponent J d) :=
    by exact_mod_cast Fintype.card_subtype_le (fun a : BoundedIntegerExponent J d => a ∉ Set.range s)
  have hmul := mul_le_mul_of_nonneg_right hcard (by linarith : 0 ≤ P + 1)
  have hcap : ((δ⁻¹^Fintype.card (BoundedIntegerExponent J d) : ℝ≥0) : ℝ) ≤
      Real.exp (affineProfileLogBound (Fintype.card (BoundedIntegerExponent J d)) p) := by
    simpa only [NNReal.coe_pow, NNReal.coe_inv] using
      affineProductProfile_cap_le_exp _ (show (0 : ℝ) < δ from hδ) hp hδp
  refine ⟨?_, ?_, ?_⟩
  · apply (pivotKernelCap_le_exp _ _ R _ hnorm.2.1 hRP hcap).trans
    apply Real.exp_le_exp.mpr
    dsimp [kernelRowOutputLog]
    nlinarith [hb.1]
  · apply (pivotKernelLip_le_exp _ _ R _ hnorm.2.1 hRP
      (affineProductProfileLip_le_exp (BoundedIntegerExponent J d) hδp)).trans
    apply Real.exp_le_exp.mpr
    dsimp [kernelRowOutputLog]
    linarith
  · apply (normalizedJetOutputRadius_le_exp α N _ _ d R R hb.1 hnorm.1 hnorm.2.2 hRP hRP).trans
    apply Real.exp_le_exp.mpr
    have hbase : 0 ≤ (Fintype.card O : ℝ)^2 + (Fintype.card O + 1) * P +
        affineProfileLogBound (Fintype.card (BoundedIntegerExponent J d)) p +
        Fintype.card (BoundedIntegerExponent J d) * (P + 1) := by positivity
    dsimp [kernelRowOutputLog]
    linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def kernelFamilyIndexLog {Q : Type*} [Fintype Q]
    (O : Q → Type*) [∀ q, Fintype (O q)] (smax : ℕ) (p : ℝ) : ℝ :=
  p * smax * ∑ q, (Fintype.card (O q) : ℝ)

theorem kernelFamilyIndexLog_nonneg {Q : Type*} [Fintype Q]
    (O : Q → Type*) [∀ q, Fintype (O q)] (smax : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ kernelFamilyIndexLog O smax p := by unfold kernelFamilyIndexLog; positivity

theorem kernelFamilyIndexLog_row {Q : Type*} [Fintype Q]
    (O : Q → Type*) [∀ q, Fintype (O q)] (smax : ℕ) (degree : Q → ℕ)
    (hdegree : ∀ q, degree q ≤ smax) {M : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hMp : (M : ℝ) ≤ Real.exp p) (q : Q) :
    (((M^degree q)^Fintype.card (O q) : ℕ) : ℝ) ≤ Real.exp (kernelFamilyIndexLog O smax p) := by
  have hc : (Fintype.card (O q) : ℝ) ≤ ∑ r, (Fintype.card (O r) : ℝ) :=
    Finset.single_le_sum (f := fun r => (Fintype.card (O r) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ q)
  have hd : (degree q : ℝ) ≤ smax := by exact_mod_cast hdegree q
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul hd hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hp
  calc
    _ = (M : ℝ)^(degree q * Fintype.card (O q)) := by simp only [Nat.cast_pow, pow_mul]
    _ ≤ (Real.exp p)^(degree q * Fintype.card (O q)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hMp _
    _ = Real.exp (((degree q * Fintype.card (O q) : ℕ) : ℝ) * p) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      unfold kernelFamilyIndexLog
      push_cast
      nlinarith

def kernelCoefficientLog (q n j k d : ℕ) (p g : ℝ) : ℝ :=
  g + kernelGeometryLog q n j k d p

theorem kernelCoefficientLog_bounds (q n j k d : ℕ) {M : ℕ} (hM : 0 < M)
    {p g : ℝ} (hp : 0 ≤ p) (hg : 0 ≤ g) (hMp : (M : ℝ) ≤ Real.exp p) :
    let b := kernelCoefficientLog q n j k d p g
    0 ≤ b ∧ Real.exp g ≤ Real.exp b ∧
    kernelJetInverseAllowance q n j d (1/(M : ℝ)) ≤ Real.exp b ∧
    kernelJetEntryAllowance q d ≤ Real.exp b ∧ Real.exp p ≤ Real.exp b := by
  dsimp only
  have hb := kernelGeometryLog_bounds q n j k d hp
  have hP : kernelGeometryLog q n j k d p ≤ kernelCoefficientLog q n j k d p g := by
    unfold kernelCoefficientLog
    linarith
  refine ⟨add_nonneg hg hb.1, ?_, ?_, ?_, ?_⟩
  · apply Real.exp_le_exp.mpr
    unfold kernelCoefficientLog
    linarith [hb.1]
  · apply (kernelJetInverseAllowance_le_exp q n j d
      (one_div_pos.mpr (by exact_mod_cast hM)) hp (by simpa only [one_div, inv_inv] using hMp)).trans
    exact Real.exp_le_exp.mpr (hb.2.2.1.trans hP)
  · apply (kernelJetEntryAllowance_le_exp q d).trans
    apply Real.exp_le_exp.mpr
    have he := hb.2.2.2.1.trans hP
    linarith [Nat.cast_nonneg j (α := ℝ)]
  · exact Real.exp_le_exp.mpr (hb.2.1.trans hP)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CoefficientScaleLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem coefficientRowAccuracy_inverse_le_exp (n : ℕ) {η e : ℝ}
    (hη : 0 < η) (hi : η⁻¹ ≤ Real.exp e) :
    (coefficientRowAccuracy n η)⁻¹ ≤ Real.exp (n+e+4) := by
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hn := Real.add_one_le_exp (n : ℝ)
  calc
    _ = 4*((n : ℝ)+1)*η⁻¹ := by simp only [coefficientRowAccuracy, inv_div]; ring
    _ ≤ Real.exp 4*Real.exp n*Real.exp e := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

noncomputable def coefficientToleranceLog (i j d : ℕ) (b t e l z : ℝ) : ℝ :=
  z+coefficientLogAllowance i j (affineCoefficientCommonBudget j j b t)+
    (i : ℝ)*(j+2*b+3)+e+1+(d*(i+1) : ℕ)*l

theorem coefficientToleranceLog_nonneg (i j d : ℕ) {b t e l z : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (he : 0 ≤ e) (hl : 0 ≤ l) (hz : 0 ≤ z) :
    0 ≤ coefficientToleranceLog i j d b t e l z := by
  have hc := affineCoefficientCommonBudget_nonneg j j hb ht
  unfold coefficientToleranceLog coefficientLogAllowance
  positivity

theorem coefficientToleranceScale_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (d : ℕ) {b t e l z ε L mesh : ℝ}
    (hb : 0 ≤ b) (ht : 0 ≤ t) (he : 0 ≤ e) (hl : 0 ≤ l) (hz : 0 ≤ z)
    (hε : 0 < ε) (hL0 : 0 ≤ L)
    (hεe : ε⁻¹ ≤ Real.exp e) (hLl : L ≤ Real.exp l) (hmz : mesh⁻¹ ≤ Real.exp z) :
    coefficientToleranceScale s b t ε L mesh d ≤
      Real.exp (coefficientToleranceLog (Fintype.card I) (Fintype.card J) d b t e l z) := by
  have hcard : (Fintype.card (UnselectedColumn s) : ℝ) ≤ Fintype.card J := by
    exact_mod_cast Fintype.card_subtype_le (fun j : J => j ∉ Set.range s)
  have hB0 := affineCoefficientCommonBudget_nonneg (Fintype.card J) (Fintype.card (UnselectedColumn s)) hb ht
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
  let E := coefficientLogAllowance (Fintype.card I) (Fintype.card J)
    (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card J) b t) +
    (Fintype.card I : ℝ)*(Fintype.card J+2*b+3)
  have hE0 : 0 ≤ E := by
    have hC := affineCoefficientCommonBudget_nonneg (Fintype.card J) (Fintype.card J) hb ht
    unfold E coefficientLogAllowance
    positivity
  have hbound : Real.exp
      (coefficientLogAllowance (Fintype.card I) (Fintype.card (UnselectedColumn s))
        (affineCoefficientCommonBudget (Fintype.card J) (Fintype.card (UnselectedColumn s)) b t) +
        (Fintype.card I : ℝ)*(Fintype.card J+2*b+3)) * (1+ε⁻¹) * L^(d*(Fintype.card I+1)) ≤
      Real.exp (E+e+1+(d*(Fintype.card I+1) : ℕ)*l) := by
    calc
      _ ≤ Real.exp E*Real.exp (e+1)*(Real.exp l)^(d*(Fintype.card I+1)) := by
        gcongr
        · exact add_le_add hE le_rfl
        · exact one_add_le_exp_succ he hεe
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have heq : coefficientToleranceLog (Fintype.card I) (Fintype.card J) d b t e l z =
      z+E+e+1+(d*(Fintype.card I+1) : ℕ)*l := by
    unfold coefficientToleranceLog
    dsimp only [E]
    ring
  unfold coefficientToleranceScale
  refine max_le (Real.one_le_exp_iff.mpr (coefficientToleranceLog_nonneg _ _ _ hb ht he hl hz)) (max_le ?_ ?_)
  · apply hmz.trans
    apply Real.exp_le_exp.mpr
    rw [heq]
    have hd : 0 ≤ (d*(Fintype.card I+1) : ℕ)*l := by positivity
    linarith
  · apply hbound.trans
    apply Real.exp_le_exp.mpr
    rw [heq]
    linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PrincipalTestMixture
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem principal_mixed_test_comparison {D α V : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j) (s : Finset V)
    (c : PrincipalIntegerTuples B h α L → V → ℝ)
    (a : PrincipalIntegerTuples B h α L → V → ℂ)
    (b : (PrincipalTupleIndex B h → Option α → ZMod m) → V → ℂ)
    (T : (PrincipalTupleIndex B h → Option α → ZMod m) → (V → ℂ) → ℂ)
    (hT : ∀ r z ψ, T r (fun v => z * ψ v) = z * T r ψ)
    (M ε : (PrincipalTupleIndex B h → Option α → ZMod m) → ℝ)
    (hM : ∀ r, 0 < M r) (hb : ∀ r v, v ∈ s → ‖b r v‖ ≤ M r)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 → ∀ v ∈ s, 0 ≤ c y v)
    (hmass : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 → (∑ v ∈ s, c y v) ≤ 1)
    (hspatial : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 →
      ∀ v ∈ s, ‖a y v - b (principalResidueLabel m y) v‖ ≤ δ)
    (hcoeff : ∀ r ψ, (∀ v ∈ s, ‖ψ v‖ ≤ 1) →
      ‖(principalResidueWeights B h L hL m hm r hsize).complexMean
        (fun y => ∑ v ∈ s, (c y v : ℂ) * ψ v) - T r ψ‖ ≤ ε r)
    (φ : V → ℂ) (hφ : ∀ v ∈ s, ‖φ v‖ ≤ 1) :
    let p := principalTupleWeights (α := α) B h L hL
    let q := p.fiberLaw (principalResidueLabel m)
    ‖p.complexMean (fun y => ∑ v ∈ s, (c y v : ℂ) * a y v * φ v) -
      q.complexMean (fun r => T r (fun v => b r v * φ v))‖ ≤ δ + q.mean (fun r => M r * ε r) := by
  dsimp only
  let p := principalTupleWeights (α := α) B h L hL
  let q := p.fiberLaw (principalResidueLabel m)
  have hfirst := finiteMean_spatial_error_of_mass p s c a
    (fun y => b (principalResidueLabel m y)) φ hδ hc hmass hφ hspatial
  have hmid : p.complexMean (fun y => ∑ v ∈ s, (c y v : ℂ) * b (principalResidueLabel m y) v * φ v) =
      q.complexMean (fun r => (principalResidueWeights B h L hL m hm r hsize).complexMean
        (fun y => ∑ v ∈ s, (c y v : ℂ) * (b r v * φ v))) := by
    simpa only [mul_assoc] using principalTuple_complex_disintegrate B h L hL m hm hsize
      (fun r y => ∑ v ∈ s, (c y v : ℂ) * b r v * φ v)
  rw [hmid] at hfirst
  have hsecond := q.norm_complexMean_sub_le _ _ (fun r => M r * ε r) (fun r _ =>
    finiteMean_density_test_bound (principalResidueWeights B h L hL m hm r hsize) s c
      (T r) (hT r) (hcoeff r) (hM r) (fun v => b r v * φ v) (by
        intro v hv
        rw [norm_mul]
        exact (mul_le_mul (hb r v hv) (hφ v hv) (norm_nonneg _) (hM r).le).trans_eq (mul_one _)))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hfirst hsecond)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedPartitionedProfileJet
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable (R σ : Fin m → ℝ)

theorem allocatedContinuousProfileCenters_dilation (j : Fin m) (i : I j)
    (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
    allocatedContinuousProfileCenters B R j i e =
      nonprincipalDilation Subtype.val
        (canonicalPrincipalExponent (layerSamplerDegree I n) ⟨j, Sum.inl i⟩) (σ j) e *
      allocatedContinuousProfileCenters B R j i e :=
  boundedProfileCenter_dilation (layerSamplerDegree I n) ⟨j, Sum.inl i⟩ _ (σ j) e

theorem allocatedContinuousProfileWidths_dilation (j : Fin m) (i : I j)
    (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
    allocatedContinuousProfileWidths B R σ j i e =
      nonprincipalDilation Subtype.val
        (canonicalPrincipalExponent (layerSamplerDegree I n) ⟨j, Sum.inl i⟩) (σ j) e *
      allocatedContinuousProfileWidths B R (fun _ => 1) j i e := by
  have ht (N : ℕ) : tailProfileSize (R j) (σ j) N = σ j * tailProfileSize (R j) 1 N := by
    unfold tailProfileSize
    ring
  unfold allocatedContinuousProfileWidths
  rw [ht]
  exact boundedProfileWidth_dilation (layerSamplerDegree I n) ⟨j, Sum.inl i⟩ _ _ _ _ e

theorem allocatedIntegerProfileCenters_dilation (j : Fin m) (i : Fin (n j))
    (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
    allocatedIntegerProfileCenters B R j i e =
      nonprincipalDilation Subtype.val
        (canonicalPrincipalExponent (layerSamplerDegree I n) ⟨j, Sum.inr i⟩) (σ j) e *
      allocatedIntegerProfileCenters B R j i e :=
  boundedProfileCenter_dilation (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ _ (σ j) e

theorem allocatedIntegerProfileWidths_dilation (j : Fin m) (i : Fin (n j))
    (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) :
    allocatedIntegerProfileWidths B R σ j i e =
      nonprincipalDilation Subtype.val
        (canonicalPrincipalExponent (layerSamplerDegree I n) ⟨j, Sum.inr i⟩) (σ j) e *
      allocatedIntegerProfileWidths B R (fun _ => 1) j i e := by
  have ht (N : ℕ) : tailProfileSize (R j) (σ j) N = σ j * tailProfileSize (R j) 1 N := by
    unfold tailProfileSize
    ring
  unfold allocatedIntegerProfileWidths
  rw [ht]
  exact boundedProfileWidth_dilation (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ _ _ _ _ e

theorem allocatedContinuousProfile_polynomial_split (j : Fin m) (i : I j)
    (r : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℝ) :
    let γ := principalProfileSize (R j) (layerContinuousPrincipalSlots (G := G) B j i).card
    let ε := tailProfileSize (R j) 1
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)))
    monomialArrayPolynomial Subtype.val (fun e =>
      allocatedContinuousProfileCenters B R j i e + allocatedContinuousProfileWidths B R σ j i e * r e) =
      MvPolynomial.C (R j / 4 * r (constantCoefficientSlot _ _)) +
      (∑ b, MvPolynomial.monomial (canonicalPrincipalExponent (layerSamplerDegree I n) ⟨j, Sum.inl i⟩ b)
        (3 * γ / 2 + γ / 2 * r (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inl i⟩ b))) +
      ∑ e ∈ nonprincipalCoefficientSlots Subtype.val
          (canonicalPrincipalExponent (layerSamplerDegree I n) ⟨j, Sum.inl i⟩),
        MvPolynomial.monomial e.val (σ j * (ε * r e)) := by
  have ht (N : ℕ) : tailProfileSize (R j) (σ j) N = σ j * tailProfileSize (R j) 1 N := by
    unfold tailProfileSize
    ring
  dsimp only
  unfold allocatedContinuousProfileCenters allocatedContinuousProfileWidths
  rw [ht]
  exact boundedProfile_polynomial_split (layerSamplerDegree I n) ⟨j, Sum.inl i⟩
    (Nat.zero_lt_succ _) _ _ _ _ r

theorem allocatedIntegerProfile_polynomial_split (j : Fin m) (i : Fin (n j))
    (r : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℝ) :
    let γ := principalProfileSize (R j) (layerIntegerPrincipalSlots (G := G) B j i).card
    let ε := tailProfileSize (R j) 1
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)))
    monomialArrayPolynomial Subtype.val (fun e =>
      allocatedIntegerProfileCenters B R j i e + allocatedIntegerProfileWidths B R σ j i e * r e) =
      MvPolynomial.C (R j / 4 * r (constantCoefficientSlot _ _)) +
      (∑ b, MvPolynomial.monomial (canonicalPrincipalExponent (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b)
        (3 * γ / 2 + γ / 2 * r (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))) +
      ∑ e ∈ nonprincipalCoefficientSlots Subtype.val
          (canonicalPrincipalExponent (layerSamplerDegree I n) ⟨j, Sum.inr i⟩),
        MvPolynomial.monomial e.val (σ j * (ε * r e)) := by
  have ht (N : ℕ) : tailProfileSize (R j) (σ j) N = σ j * tailProfileSize (R j) 1 N := by
    unfold tailProfileSize
    ring
  dsimp only
  unfold allocatedIntegerProfileCenters allocatedIntegerProfileWidths
  rw [ht]
  exact boundedProfile_polynomial_split (layerSamplerDegree I n) ⟨j, Sum.inr i⟩
    (Nat.zero_lt_succ _) _ _ _ _ r

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedAxisProfilePolynomial (R σ : Fin m → ℝ) :
    (a : LayerSamplerAxis I n) → (SamplerCoefficientSlot G B (layerSamplerDegree I n) a → ℝ) →
    MvPolynomial (LayerSamplerVariables G I n B) ℝ
  | ⟨j, .inl i⟩, r => monomialArrayPolynomial Subtype.val (fun e =>
      allocatedContinuousProfileCenters B R j i e + allocatedContinuousProfileWidths B R σ j i e * r e)
  | ⟨j, .inr i⟩, r => monomialArrayPolynomial Subtype.val (fun e =>
      allocatedIntegerProfileCenters B R j i e + allocatedIntegerProfileWidths B R σ j i e * r e)

theorem allocatedAxisProfilePolynomial_eq (R σ : Fin m → ℝ) (a : LayerSamplerAxis I n)
    (r : SamplerCoefficientSlot G B (layerSamplerDegree I n) a → ℝ) :
    allocatedAxisProfilePolynomial B R σ a r =
      monomialArrayPolynomial Subtype.val (fun e =>
        coefficientProfileCenter (principalCoefficientSlots (layerSamplerDegree I n) a)
          (principalProfileSize (R a.1) (Fintype.card (B a))) e +
        coefficientProfileWidth (principalCoefficientSlots (layerSamplerDegree I n) a)
          (constantCoefficientSlot _ _) (R a.1 / 4)
          (principalProfileSize (R a.1) (Fintype.card (B a)))
          (tailProfileSize (R a.1) (σ a.1)
            (Fintype.card (SamplerCoefficientSlot G B (layerSamplerDegree I n) a))) e * r e) := by
  rcases a with ⟨j, i⟩
  cases i with
  | inl i =>
    simp only [allocatedAxisProfilePolynomial, allocatedContinuousProfileCenters,
      allocatedContinuousProfileWidths, layerContinuousPrincipalSlots_card]
    rfl
  | inr i =>
    simp only [allocatedAxisProfilePolynomial, allocatedIntegerProfileCenters,
      allocatedIntegerProfileWidths, layerIntegerPrincipalSlots_card]
    rfl

theorem allocatedPartitionedProfileJet_eq {Z α : Type*} [Fintype α] [DecidableEq α]
    (P : LayerSamplerAxis I n → Prop) [DecidablePred P] (extra : G → Option α → Z)
    {O : {a // ¬P a} → Type*} (sets : ∀ a, O a → Finset α) (R : Fin m → ℝ) (t : ℝ)
    (y : PartitionedProfileNoiseIndex G Z α B (layerSamplerDegree I n) P → ℝ)
    (x : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬P a) → ℝ)
    (o : Σ a, O a) :
    partitionedAllocatedProfileJet (layerSamplerDegree I n) P extra sets (fun a => R a.1) t y x o =
      booleanCoefficient (fun s => MvPolynomial.eval
        (normalizedCubeTuple (partitionedPrincipalInput P extra) (fun j => y (.inl j)) x s)
        (allocatedAxisProfilePolynomial B R (fun _ => t) o.1.val
          (fun e => y (.inr ⟨o.1.val, e⟩)))) (sets o.1 o.2) := by
  have ht (j : Fin m) (N : ℕ) : tailProfileSize (R j) t N = t * tailProfileSize (R j) 1 N := by
    unfold tailProfileSize
    ring
  have hs (s : Finset α) : normalizedCubeTuple (partitionedProfileInput P extra) y x s =
      normalizedCubeTuple (partitionedPrincipalInput P extra) (fun j => y (.inl j)) x s :=
    funext (fun k => partitionedProfileInput_source P extra y x s k)
  unfold partitionedAllocatedProfileJet partitionedProfileJet
  simp only [allocatedAxisProfilePolynomial_eq, ht, hs]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PrincipalGridMixture
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def principalResidueLift {D α : Type*} {B : D → Type*} {h : D → ℕ}
    (m : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod m) : JointBlockParameter B h α → ℤ :=
  Classical.choose (principalTupleResidues_has_lift m r)

theorem principalResidueLift_spec {D α : Type*} {B : D → Type*} {h : D → ℕ}
    (m : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod m) :
    integerResidueMap _ m (principalResidueLift m r) = principalTupleResidues r :=
  Classical.choose_spec (principalTupleResidues_has_lift m r)

theorem independentPMF_grid_mass_le_one {Q : Type*} [Fintype Q]
    (I : Q → Type*) [∀ q, Fintype (I q)] (p : ∀ q, PMF (I q → ℤ))
    (grid : Finset ((Σ q, I q) → ℤ)) :
    (∑ v ∈ grid, ∏ q, (p q (fun i => v ⟨q, i⟩)).toReal) ≤ 1 := by
  classical
  let E : ((Σ q, I q) → ℤ) ↪ (∀ q, I q → ℤ) :=
    ⟨fun v q i => v ⟨q, i⟩, fun v w he => funext (fun j => congrFun (congrFun he j.1) j.2)⟩
  have he := pmf_sum_toReal_le_one (dependentProductPMF p) (grid.map E)
  have hE (v : (Σ q, I q) → ℤ) (q) : E v q = fun i => v ⟨q, i⟩ := rfl
  simpa only [Finset.sum_map, dependentProductPMF_apply, ENNReal.toReal_prod, hE] using he

theorem principalResidueWeights_nonzero_source {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) (hm : 0 < m)
    (r : PrincipalTupleIndex B h → Option α → ZMod m) (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (y : PrincipalIntegerTuples B h α L) (hy : (principalResidueWeights B h L hL m hm r hsize).weight y ≠ 0) :
    (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 := by
  classical
  intro hz
  apply hy
  rw [principalResidueWeights_eq_condition]
  simp [FiniteProbabilityWeights.condition, hz]

theorem principal_jointPMF_grid_mixture {Q D α : Type*}
    [Fintype Q] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) [NeZero m] (hm : 0 < m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (I : Q → Type*) [∀ q, Fintype (I q)]
    (P : PrincipalIntegerTuples B h α L → ∀ q, PMF (I q → ℤ))
    (grid : Finset ((Σ q, I q) → ℤ))
    (a : PrincipalIntegerTuples B h α L → ((Σ q, I q) → ℤ) → ℂ)
    (b : (PrincipalTupleIndex B h → Option α → ZMod m) → ((Σ q, I q) → ℤ) → ℂ)
    (f : (PrincipalTupleIndex B h → Option α → ZMod m) → ((Σ q, I q) → ℝ) → ℝ)
    (shift scale : (Σ q, I q) → ℝ)
    (mask : (PrincipalTupleIndex B h → Option α → ZMod m) → ((Σ q, I q) → ℤ) → ℝ)
    (M ε : (PrincipalTupleIndex B h → Option α → ZMod m) → ℝ)
    (hM : ∀ r, 0 < M r) (hb : ∀ r v, v ∈ grid → ‖b r v‖ ≤ M r)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hspatial : ∀ y, (principalTupleWeights (α := α) B h L hL).weight y ≠ 0 →
      ∀ v ∈ grid, ‖a y v - b (principalResidueLabel m y) v‖ ≤ δ)
    (hcoeff : ∀ r ψ, (∀ v ∈ grid, ‖ψ v‖ ≤ 1) →
      ‖(principalResidueWeights B h L hL m hm r hsize).complexMean
        (fun y => ∑ v ∈ grid, ((∏ q, (P y q (fun i => v ⟨q, i⟩)).toReal : ℝ) : ℂ) * ψ v) -
          gridDensityTest (f r) shift scale grid (mask r) ψ‖ ≤ ε r)
    (φ : ((Σ q, I q) → ℤ) → ℂ) (hφ : ∀ v ∈ grid, ‖φ v‖ ≤ 1) :
    let p := principalTupleWeights (α := α) B h L hL
    let q := p.fiberLaw (principalResidueLabel m)
    ‖p.complexMean (fun y => ∑ v ∈ grid,
        ((∏ q, (P y q (fun i => v ⟨q, i⟩)).toReal : ℝ) : ℂ) * a y v * φ v) -
      q.complexMean (fun r => gridDensityTest (f r) shift scale grid (mask r) (fun v => b r v * φ v))‖ ≤
        δ + q.mean (fun r => M r * ε r) := by
  apply principal_mixed_test_comparison B h L hL m hm hsize grid
    (fun y v => ∏ q, (P y q (fun i => v ⟨q, i⟩)).toReal) a b
    (fun r ψ => gridDensityTest (f r) shift scale grid (mask r) ψ)
    (fun r z ψ => gridDensityTest_smul (f r) shift scale grid (mask r) z ψ)
    M ε hM hb hδ _ _ hspatial hcoeff φ hφ
  · intro y _ v _
    exact Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)
  · intro y _
    exact independentPMF_grid_mass_le_one I (P y) grid

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveShiftNativePartners
noncomputable section
namespace OAI

section

namespace Erdos3.PositiveShiftBasis

open CircleFourier
open scoped TensorProduct BigOperators

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_fixed_native_partners :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis s N q a J)
      {I : Type*} {K : I → Type*} [Fintype I] [∀ i, Fintype (K i)]
      {L : I → Type*} {M : ∀ i, K i → Type*}
      [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i k, LieRing (M i k)] [∀ i k, LieAlgebra ℚ (M i k)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      [∀ i k, TopologicalSpace (ℝ ⊗[ℚ] M i k)] [∀ i k, IsTopologicalAddGroup (ℝ ⊗[ℚ] M i k)]
      [∀ i k, ContinuousSMul ℝ (ℝ ⊗[ℚ] M i k)] [∀ i k, T2Space (ℝ ⊗[ℚ] M i k)]
      {d : I → ℕ} {e : ∀ i, K i → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i))
      (E : ∀ i k, RationalFilteredNilmanifold (M i k) (s + 1) (e i k))
      (Q : ∀ i, (D i).Niltest (fun _ : Unit => 1))
      (R : ∀ i k, (E i k).Niltest (fun _ : Unit => 1))
      (ea : ZMod N → ℂ) (eb : I → ZMod N → ℂ) (c : I → ℂ) (b : ∀ i, K i → ℂ),
      (∀ n, (a n : ℂ) = (∑ i, c i * (Q i).evalCyclic N (fun _ => n)) + ea n) →
      (∀ i n, (J n : ℂ) = (∑ k, b i k * (R i k).evalCyclic N (fun _ => n)) + eb i n) →
      ∀ {p cap : ℝ}, q ≤ p →
      (∑ i, ‖c i‖) ≤ Real.exp p → (∀ i, (∑ k, ‖b i k‖) ≤ Real.exp p) →
      (∀ n, |J n| ≤ cap) →
      (∀ i, (Q i).ComplexityLE p) → (∀ i k, (R i k).ComplexityLE p) →
      (∀ i, (Q i).normBound ≤ 1) → (∀ i k, (R i k).normBound ≤ 1) →
      (shiftTestingSeminorm (fun n => (J n : ℂ)) B.testingFamily ea +
        ∑ i, ‖c i‖ * shiftTestingSeminorm (fun n => (Q i).evalCyclic N (fun _ => n))
          (translatedTestFamily B.testingFamily) (eb i) ≤ Real.exp (-(2 * q + 2))) →
      (Fintype.card (Sigma K) : ℝ) ≤ Real.exp p →
      ∃ (choice : Fin B.count → Sigma K)
        (freq : ∀ j, L (choice j).1 →ₗ[ℚ] ℚ)
        (freq' : ∀ j, M (choice j).1 (choice j).2 →ₗ[ℚ] ℚ)
        (V : ∀ j, (D (choice j).1).Niltest (fun _ : Unit => 1))
        (W : ∀ j, (E (choice j).1 (choice j).2).Niltest (fun _ : Unit => 1))
        (S : Finset (ZMod N)), S ⊆ B.shifts ∧ S.Nonempty ∧
        Real.exp (-((p + C) ^ C)) * N ≤ (S.card : ℝ) ∧
        (∀ j, (V j).ComplexityLE ((p + C) ^ C) ∧ (V j).orbit = (Q (choice j).1).orbit ∧
          (V j).normBound ≤ 1) ∧
        (∀ j, (W j).ComplexityLE ((p + C) ^ C) ∧
          (W j).orbit = (R (choice j).1 (choice j).2).orbit ∧ (W j).normBound ≤ 1) ∧
        (∀ j i, rationalLogHeight (freq j ((D (choice j).1).basis i)) ≤ (p + C) ^ C) ∧
        (∀ j i, rationalLogHeight (freq' j ((E (choice j).1 (choice j).2).basis i)) ≤ (p + C) ^ C) ∧
        (∀ j z, z ∈ (D (choice j).1).filtration.realification.subgroup (s + 1) → ∀ x,
          (V j).observable (z • x) = character
            ((realifyFunctional (freq j) z.coord : ℝ) : CircleFourier.Circle) * (V j).observable x) ∧
        (∀ j z, z ∈ (E (choice j).1 (choice j).2).filtration.realification.subgroup (s + 1) → ∀ x,
          (W j).observable (z • x) = character
            ((realifyFunctional (freq' j) z.coord : ℝ) : CircleFourier.Circle) * (W j).observable x) ∧
        ∀ h ∈ S, ∀ j, Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n,
          (B.mode h j).evalCyclic N (fun _ => n) * (V j).evalCyclic N (fun _ => n) *
            (W j).evalCyclic N (fun _ => n + h)‖ := by
  classical
  obtain ⟨k, _, hvertical⟩ := exists_fixed_native_vertical_power
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + (T + Polynomial.C k) ^ k)
  refine ⟨C, hC, ?_⟩
  intro s N _ q a J B I K _ _ L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E Q R ea eb c b
    ha hb p cap hqp hc hbcoeff hJ hQc hRc hQcap hRcap herror hcount
  have hq : 0 ≤ q := (Nat.cast_nonneg B.dim).trans B.geometry.1
  have hp : 0 ≤ p := hq.trans hqp
  let t := (p + 2) ^ 2
  have hpt : p ≤ t := by dsimp [t]; nlinarith [sq_nonneg p]
  have ht : 0 ≤ t := hp.trans hpt
  have hbud : t + (t + k) ^ k ≤ (p + C) ^ C := by
    simpa [T, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hVC : (t + k) ^ k ≤ (p + C) ^ C := by linarith
  obtain ⟨choice, H, hHsub, hHn, hHsize, hHbias⟩ := B.exists_fixed_partners
    (fun i n => (Q i).evalCyclic N (fun _ => n))
    (fun i j n => (R i j).evalCyclic N (fun _ => n)) ea eb c b ha hb hqp hc hbcoeff hJ
    (fun i n => ((Q i).norm_evalCyclic_le N _).trans (hQcap i)) herror hcount
  have hK : (Fintype.card (Fin B.count) : ℝ) ≤ t := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr B.count_le_dim).trans (B.geometry.1.trans (hqp.trans hpt))
  obtain ⟨freq, freq', V, W, S, hsub, hSn, hsize, hV, hW, hheightV, hheightW, hvertV, hvertW, hbias⟩ :=
    hvertical (fun j => D (choice j).1) (fun j => E (choice j).1 (choice j).2)
      (fun j => Q (choice j).1) (fun j => R (choice j).1 (choice j).2) ht hK
      (fun j => (hQc (choice j).1).mono hpt) (fun j => (hRc (choice j).1 (choice j).2).mono hpt)
      (fun j => hQcap (choice j).1) (fun j => hRcap (choice j).1 (choice j).2)
      N H hHn (fun h j n => (B.mode h j).evalCyclic N (fun _ => n))
      (fun h hh j n => ((B.mode h j).norm_evalCyclic_le N _).trans (B.mode_norm h (hHsub hh) j)) hHbias
  refine ⟨choice, freq, freq', V, W, S, hsub.trans hHsub, hSn, ?_, ?_, ?_, ?_, ?_, hvertV, hvertW, ?_⟩
  · calc
      _ ≤ Real.exp (-(t + (t + k) ^ k)) * N :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hbud)) (Nat.cast_nonneg N)
      _ = Real.exp (-((t + k) ^ k)) * (Real.exp (-t) * N) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-((t + k) ^ k)) * H.card :=
        mul_le_mul_of_nonneg_left hHsize (Real.exp_pos _).le
      _ ≤ S.card := hsize
  · exact fun j => ⟨(hV j).1.mono hVC, (hV j).2⟩
  · exact fun j => ⟨(hW j).1.mono hVC, (hW j).2⟩
  · exact fun j i => (hheightV j i).trans hVC
  · exact fun j i => (hheightW j i).trans hVC
  · exact fun h hh j => (Real.exp_le_exp.mpr (neg_le_neg hVC)).trans (hbias h hh j)

end Erdos3.PositiveShiftBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.PositiveShiftTestingNiltests
noncomputable section
namespace OAI

section

namespace Erdos3.PositiveShiftBasis

open scoped TensorProduct NNReal

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

variable {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}

noncomputable def testingNiltest (B : PositiveShiftBasis s N q a J)
    (hk : ZMod N × Fin B.count) : B.model.Niltest (fun _ : Fin 1 => 1) := by
  classical
  exact if hk.1 ∈ B.shifts then
    (B.mode hk.1 hk.2).linearPullbackHom (fun _ : Unit =>
      { toFun := fun x => x 0, map_zero' := rfl, map_add' := fun _ _ => rfl })
  else RationalFilteredNilmanifold.Niltest.const B.model (fun _ : Fin 1 => 1) 0

theorem testingNiltest_eval (B : PositiveShiftBasis s N q a J)
    (hk : ZMod N × Fin B.count) (x : ZMod N) :
    (B.testingNiltest hk).eval (fun _ => (x.val : ℤ)) = B.testingFamily hk x := by
  classical
  by_cases hh : hk.1 ∈ B.shifts
  · simp only [testingNiltest, testingFamily, ite_eq_left hh,
      RationalFilteredNilmanifold.Niltest.eval_linearPullbackHom,
      RationalFilteredNilmanifold.Niltest.evalCyclic,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  · simp only [testingNiltest, testingFamily, ite_eq_right hh,
      RationalFilteredNilmanifold.Niltest.eval_const]

theorem testingNiltest_norm (B : PositiveShiftBasis s N q a J)
    (hk : ZMod N × Fin B.count) : (B.testingNiltest hk).normBound ≤ 1 := by
  classical
  by_cases hh : hk.1 ∈ B.shifts
  · simp only [testingNiltest, ite_eq_left hh]
    change (B.mode hk.1 hk.2).normBound ≤ 1
    exact B.mode_norm hk.1 hh hk.2
  · simp [testingNiltest, hh, RationalFilteredNilmanifold.Niltest.const]

theorem testingNiltest_complexity (B : PositiveShiftBasis s N q a J)
    (hk : ZMod N × Fin B.count) : (B.testingNiltest hk).ComplexityLE (q + 2) := by
  classical
  by_cases hh : hk.1 ∈ B.shifts
  · simp only [testingNiltest, ite_eq_left hh,
      RationalFilteredNilmanifold.Niltest.linearPullbackHom_complexityLE]
    exact (B.mode_complexity hk.1 hh hk.2).mono (by linarith)
  · simp only [testingNiltest, ite_eq_right hh]
    refine ⟨RationalFilteredNilmanifold.GeometryComplexityLE.mono B.model B.geometry
      (by linarith), ?_⟩
    change Real.log (2 + (‖(0 : ℂ)‖₊ : ℝ) + (0 : ℝ)) ≤ q + 2
    simp only [nnnorm_zero, NNReal.coe_zero, add_zero]
    have hq : 0 ≤ q := (Nat.cast_nonneg B.dim).trans B.geometry.1
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith

end Erdos3.PositiveShiftBasis

end

end OAI
end

