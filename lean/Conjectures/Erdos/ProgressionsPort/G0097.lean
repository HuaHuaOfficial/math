import Conjectures.Erdos.ProgressionsPort.G0094

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Fourier.MarkedQuotientFrequencyBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s r : ℕ} (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
  (hv : ∀ i, v i ∈ F.layer (w i) 1) {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hH hc hgen in
theorem markedShiftPolynomialGenerator_quotient_height (hω : ∀ i, ω i ≤ s) (t : ℕ)
    (e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
      (markedShiftSubalgebra F v w marked t))
    (he : ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (e i).val j) (lieTreeHeight (Fintype.card ι) H s))
    {q Q : ℕ} (f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t))
    (hf : ∀ i j, RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q)
    (d k l : ℕ) (p : finiteMarkedPolynomialValues (σ := Fin t) v w marked s d k l)
    (j : Fin q) :
    let T := lieTreeHeight (Fintype.card ι) H s
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let n := finrank ℚ (markedShiftSubalgebra F v w marked t)
    let C := (a + 1) * (rationalSolveHeight n T * T) ^ a
    RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t)
        (markedShiftPolynomialGenerator F v w marked hw hv t d k l p)) j)
      ((n + 1) * (C * Q) ^ n) := by
  classical
  dsimp only
  let _ : Fintype (NilpotentLieFiltration.AdaptedBasisIndex (fun _ : Fin t => 1) ω) :=
    NilpotentLieFiltration.adaptedBasisIndexFintype (fun _ : Fin t => 1) ω s (by simp) hω
  let g := markedShiftPolynomialGenerator F v w marked hw hv t d k l p
  have hg (i) := markedShiftPolynomialGenerator_coordinate_height F v w marked hw hv
    b ω hF hH hc hgen t d k l p i
  have hcoords (i) := embedding_basis_coordinate_height e
    (F.associatedDegree.polynomialShiftBasis b ω hF t)
    (markedShiftSubalgebra F v w marked t).incl.toLinearMap
    (fun _ _ h => Subtype.ext h) (hH.trans (lieTreeHeight_ge_input _ _ _))
    (fun j i => he i j) g hg i
  have h := linearMap_coordinate_height e f
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap
    (fun i j => hf j i) g hcoords j
  simpa only [LieHom.coe_toLinearMap, g, Fintype.card_fin,
    ← finrank_eq_card_basis (F.associatedDegree.polynomialShiftBasis b ω hF t)] using h

include hw hv hH hc hgen in
theorem exists_markedShift_bounded_quotient_frequency (hω : ∀ i, ω i ≤ s) (t : ℕ)
    (e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
      (markedShiftSubalgebra F v w marked t))
    (he : ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (e i).val j) (lieTreeHeight (Fintype.card ι) H s))
    {q Q K A : ℕ} (f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t))
    (hQ : 1 ≤ Q)
    (hf : ∀ i j, RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q)
    (η : L →ₗ[ℚ] ℚ) (hη : ∀ i, RationalHeightLE (η (b i)) K)
    (a : Fin t → ℚ) (hA : 1 ≤ A) (ha : ∀ i, RationalHeightLE (a i) A)
    (d k l : ℕ)
    (hann : markedShiftPolynomialSubmodule F v w marked t d k l ⊓
      (markedShiftSecondIdeal F v w marked t).toSubmodule ≤
        (η.comp (markedShiftEval F v w marked t a)).ker) :
    let T := lieTreeHeight (Fintype.card ι) H s
    let z := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let n := finrank ℚ (markedShiftSubalgebra F v w marked t)
    let C := (z + 1) * (rationalSolveHeight n T * T) ^ z
    let E := (n + 1) * (C * Q) ^ n
    let V := A ^ s * ((Fintype.card ι + 1) * (T * K) ^ Fintype.card ι)
    let m := finrank ℚ ((markedShiftPolynomialSubmodule F v w marked t d k l).map
      (markedShiftSecondIdeal F v w marked t).toSubmodule.mkQ)
    ∃ ξ : MarkedShiftQuotient F v w marked t →ₗ[ℚ] ℚ,
      (∀ x ∈ markedShiftPolynomialSubmodule F v w marked t d k l,
        ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) x) =
          η (markedShiftEval F v w marked t a x)) ∧
      ∀ i, RationalHeightLE (ξ (f i)) ((m + 1) * (rationalSolveHeight m E * V) ^ m) := by
  dsimp only
  have hT : 0 < lieTreeHeight (Fintype.card ι) H s :=
    Nat.zero_lt_of_lt (hH.trans (lieTreeHeight_ge_input _ _ _))
  have hsolve := rationalSolveHeight_pos
    (finrank ℚ (markedShiftSubalgebra F v w marked t)) (Nat.succ_le_iff.mpr hT)
  have hQpos : 0 < Q := Nat.zero_lt_of_lt hQ
  apply exists_bounded_quotient_functional
    (markedShiftPolynomialSubmodule F v w marked t d k l)
    (markedShiftSecondIdeal F v w marked t).toSubmodule f
    (markedShiftPolynomialGenerator F v w marked hw hv t d k l)
    (markedShiftPolynomialGenerator_span F v w marked hw hv t d k l)
    (η.comp (markedShiftEval F v w marked t a)) hann
  · exact Nat.succ_le_iff.mpr (by positivity)
  · intro p j
    exact markedShiftPolynomialGenerator_quotient_height F b ω hF v w marked hw hv
      hH hc hgen hω t e he f hf d k l p j
  · intro p
    exact finiteMarkedPolynomialValues_functional_height v w marked b η hA hc hgen hη
      t d k l a ha p.property

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CommonShiftQuotientFrequency
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.markedShift_top_inter_le_ker (t : ℕ) (a : Fin t → ℚ) :
    markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t s 1 r ⊓
      (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t).toSubmodule ≤
      ((B.freeFrequency D).comp (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t a)).ker := by
  intro x hx
  change B.freeFrequency D (VectorPolynomial.eval a x.val.left.val) = 0
  exact B.dependentPolynomial_top_inter_le_ker D a ⟨hx.1.2, hx.2.2⟩

theorem CoefficientBases.exists_markedShift_quotient_frequency (t : ℕ) (a : Fin t → ℚ) :
    ∃ ξ : MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t →ₗ[ℚ] ℚ,
      ∀ x ∈ markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t s 1 r,
        ξ (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent t) x) =
          B.freeFrequency D (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent t a x) :=
  exists_quotient_functional_preserving_subspace
    (markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t s 1 r)
    (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t).toSubmodule
    ((B.freeFrequency D).comp (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t a)) (B.markedShift_top_inter_le_ker D t a)

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MarkedEvaluationJointBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)

include hω hH hc in
theorem markedShiftBasis_structure_height (t : ℕ)
    (e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
      (markedShiftSubalgebra F v w marked t))
    (he : ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (e i).val j) (lieTreeHeight (Fintype.card ι) H s)) :
    let U := max (lieTreeHeight (Fintype.card ι) H s) (s + 1)
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∀ i j k, RationalHeightLE (lieStructureConstants e i j k)
      (rationalLieStructureHeight a (max U (rationalSolveHeight d U))) := by
  classical
  let U := max (lieTreeHeight (Fintype.card ι) H s) (s + 1)
  have hHU : H ≤ U := (lieTreeHeight_ge_input _ _ _).trans (Nat.le_max_left _ _)
  have hU : 1 ≤ U := hH.trans hHU
  let _ : Fintype (NilpotentLieFiltration.AdaptedBasisIndex (fun _ : Fin t => 1) ω) :=
    NilpotentLieFiltration.adaptedBasisIndexFintype (fun _ : Fin t => 1) ω s (by simp) hω
  let E := F.associatedDegree.polynomialShiftBasis b ω hF t
  have hCE (i j k) : RationalHeightLE (lieStructureConstants E i j k) U :=
    (F.associatedDegree.polynomialShiftBasis_structure_height b ω hF hω hH hc t i j k).mono
      (max_le hHU (Nat.le_max_right _ _))
  have hmatrix (i j) : RationalHeightLE
      (LinearMap.toMatrix e E (markedShiftSubalgebra F v w marked t).incl.toLinearMap i j) U := by
    rw [LinearMap.toMatrix_apply]
    exact (he j i).mono (Nat.le_max_left _ _)
  obtain ⟨_, _, _, hstructure⟩ := exists_bounded_lie_embedding_retraction e E
    (markedShiftSubalgebra F v w marked t).incl (fun _ _ h => Subtype.ext h) hU hCE hmatrix
  dsimp only
  intro i j k
  simpa only [Fintype.card_fin, ← finrank_eq_card_basis E] using hstructure i j k

end Erdos3

end

section

namespace Erdos3

open Module

def markedQuotientHeight (s n a d m q H : ℕ) : ℕ :=
  let T := lieTreeHeight n H s
  let U := max T (s + 1)
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let C := rationalLieStructureHeight a (max U (rationalSolveHeight d U))
  let Q := rationalKernelHeight m B
  let J := max 1 (max C Q)
  max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
    ((d + 1) * (B * Q) ^ d)

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hw hv hH hc hgen in
theorem exists_markedShiftQuotient_bounded_data (t : ℕ) :
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∃ m : ℕ, m ≤ finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ∧
      ∃ q : ℕ, q ≤ d ∧ ∃ f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t),
        (∀ i j k, RationalHeightLE (lieStructureConstants f i j k)
          (markedQuotientHeight s (Fintype.card ι) a d m q H)) ∧
        ∀ α : Fin 2 → ℕ,
          ∃ c : Basis (Fin (finrank ℚ (markedShiftQuotientLayer F v w marked t α))) ℚ
              (markedShiftQuotientLayer F v w marked t α),
            ∀ i j, RationalHeightLE (f.repr (c i).val j)
              (markedQuotientHeight s (Fintype.card ι) a d m q H) := by
  classical
  let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
  let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
  let T := lieTreeHeight (Fintype.card ι) H s
  let U := max T (s + 1)
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let C := rationalLieStructureHeight a (max U (rationalSolveHeight d U))
  obtain ⟨e, he⟩ := exists_markedShift_bounded_basis F b ω hF v w marked hw hv hH hc hgen hω t
  obtain ⟨m, hm, q, hq, f, hf⟩ := exists_markedShiftQuotient_bounded_coordinates
    F b ω hF v w marked hw hv hH hc hgen hω t e he
  let Q := rationalKernelHeight m B
  let J := max 1 (max C Q)
  have hC : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) C :=
    markedShiftBasis_structure_height F b ω hF hω v w marked hH hc t e he
  have hQ : ∀ i j, RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q := hf
  have hmatrix (i j) : RationalHeightLE
      (LinearMap.toMatrix e f (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap i j) J := by
    rw [LinearMap.toMatrix_apply]
    exact (hQ i j).mono ((Nat.le_max_right C Q).trans (Nat.le_max_right 1 _))
  obtain ⟨_, _, _, hstructure⟩ := exists_bounded_lie_quotient_section e f
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)) (lieQuotientMap_surjective _)
    (Nat.le_max_left 1 (max C Q))
    (fun i j k => (hC i j k).mono ((Nat.le_max_left C Q).trans (Nat.le_max_right 1 _))) hmatrix
  refine ⟨m, hm, q, hq, f, ?_, ?_⟩
  · intro i j k
    change RationalHeightLE _ (max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
      ((d + 1) * (B * Q) ^ d))
    apply RationalHeightLE.mono _ (Nat.le_max_left _ _)
    simpa only [Fintype.card_fin] using hstructure i j k
  · intro α
    obtain ⟨c, hc'⟩ := exists_markedShiftQuotientLayer_bounded_basis
      F b ω hF v w marked hw hv hH hc hgen hω t e he f hQ α
    refine ⟨c, ?_⟩
    intro i j
    change RationalHeightLE _ (max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
      ((d + 1) * (B * Q) ^ d))
    exact (hc' i j).mono (Nat.le_max_right _ _)

end Erdos3

end

section

namespace Erdos3

open Module

def markedQuotientFrequencyHeight (s n a d m u H K A : ℕ) : ℕ :=
  let T := lieTreeHeight n H s
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let Q := rationalKernelHeight m B
  let E := (d + 1) * (B * Q) ^ d
  let V := A ^ s * ((n + 1) * (T * K) ^ n)
  (u + 1) * (rationalSolveHeight u E * V) ^ u

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hw hv hH hc hgen in
theorem exists_markedShiftQuotient_bounded_frequency_data (t : ℕ)
    (η : L →ₗ[ℚ] ℚ) {K A : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) K)
    (x : Fin t → ℚ) (hA : 1 ≤ A) (hx : ∀ i, RationalHeightLE (x i) A)
    (d₀ k₀ l₀ : ℕ)
    (hann : markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀ ⊓
      (markedShiftSecondIdeal F v w marked t).toSubmodule ≤
        (η.comp (markedShiftEval F v w marked t x)).ker) :
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∃ m : ℕ, m ≤ finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ∧
      ∃ q : ℕ, q ≤ d ∧ ∃ u : ℕ, u ≤ q ∧
        ∃ f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t),
          (∀ i j k, RationalHeightLE (lieStructureConstants f i j k)
            (markedQuotientHeight s (Fintype.card ι) a d m q H)) ∧
          (∀ α : Fin 2 → ℕ,
            ∃ c : Basis (Fin (finrank ℚ (markedShiftQuotientLayer F v w marked t α))) ℚ
                (markedShiftQuotientLayer F v w marked t α),
              ∀ i j, RationalHeightLE (f.repr (c i).val j)
                (markedQuotientHeight s (Fintype.card ι) a d m q H)) ∧
          ∃ ξ : MarkedShiftQuotient F v w marked t →ₗ[ℚ] ℚ,
            (∀ z ∈ markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀,
              ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) z) =
                η (markedShiftEval F v w marked t x z)) ∧
            ∀ i, RationalHeightLE (ξ (f i))
              (markedQuotientFrequencyHeight s (Fintype.card ι) a d m u H K A) := by
  classical
  let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
  let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
  let T := lieTreeHeight (Fintype.card ι) H s
  let U := max T (s + 1)
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let C := rationalLieStructureHeight a (max U (rationalSolveHeight d U))
  obtain ⟨e, he⟩ := exists_markedShift_bounded_basis F b ω hF v w marked hw hv hH hc hgen hω t
  obtain ⟨m, hm, q, hq, f, hf⟩ := exists_markedShiftQuotient_bounded_coordinates
    F b ω hF v w marked hw hv hH hc hgen hω t e he
  let Q := rationalKernelHeight m B
  let J := max 1 (max C Q)
  have hT : 1 ≤ T := hH.trans (lieTreeHeight_ge_input _ _ _)
  have hsolve := rationalSolveHeight_pos d hT
  have hB : 1 ≤ B := by dsimp [B]; have := Nat.zero_lt_of_lt hT; exact Nat.succ_le_iff.mpr (by positivity)
  have hQ : 1 ≤ Q := rationalKernelHeight_pos m hB
  have hC : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) C :=
    markedShiftBasis_structure_height F b ω hF hω v w marked hH hc t e he
  have hproj : ∀ i j, RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q := hf
  have hmatrix (i j) : RationalHeightLE
      (LinearMap.toMatrix e f (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap i j) J := by
    rw [LinearMap.toMatrix_apply]
    exact (hproj i j).mono ((Nat.le_max_right C Q).trans (Nat.le_max_right 1 _))
  obtain ⟨_, _, _, hstructure⟩ := exists_bounded_lie_quotient_section e f
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)) (lieQuotientMap_surjective _)
    (Nat.le_max_left 1 (max C Q))
    (fun i j k => (hC i j k).mono ((Nat.le_max_left C Q).trans (Nat.le_max_right 1 _))) hmatrix
  let u := finrank ℚ ((markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀).map
    (markedShiftSecondIdeal F v w marked t).toSubmodule.mkQ)
  let _ : FiniteDimensional ℚ (MarkedShiftQuotient F v w marked t) := f.finiteDimensional_of_finite
  have hu : u ≤ q := by
    have h := Submodule.finrank_le ((markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀).map
      (markedShiftSecondIdeal F v w marked t).toSubmodule.mkQ)
    have heq : finrank ℚ (MarkedShiftQuotient F v w marked t) = q := by
      simpa only [Fintype.card_fin] using finrank_eq_card_basis f
    exact h.trans_eq heq
  obtain ⟨ξ, hξ, hheight⟩ := exists_markedShift_bounded_quotient_frequency
    F b ω hF v w marked hw hv hH hc hgen hω t e he f hQ hproj η hη x hA hx d₀ k₀ l₀ hann
  refine ⟨m, hm, q, hq, u, hu, f, ?_, ?_, ξ, hξ, hheight⟩
  · intro i j k
    change RationalHeightLE _ (max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
      ((d + 1) * (B * Q) ^ d))
    apply RationalHeightLE.mono _ (Nat.le_max_left _ _)
    simpa only [Fintype.card_fin] using hstructure i j k
  · intro α
    obtain ⟨c, hc'⟩ := exists_markedShiftQuotientLayer_bounded_basis
      F b ω hF v w marked hw hv hH hc hgen hω t e he f hproj α
    refine ⟨c, ?_⟩
    intro i j
    change RationalHeightLE _ (max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
      ((d + 1) * (B * Q) ^ d))
    exact (hc' i j).mono (Nat.le_max_right _ _)

end Erdos3

end

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hw hv hH hc hgen in
theorem exists_markedShiftQuotient_bounded_direction_data (t : ℕ)
    (η : L →ₗ[ℚ] ℚ) {K A : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) K)
    (x : Fin t → ℚ) (hA : 1 ≤ A) (hx : ∀ i, RationalHeightLE (x i) A)
    (d₀ k₀ l₀ : ℕ)
    (hann : markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀ ⊓
      (markedShiftSecondIdeal F v w marked t).toSubmodule ≤
        (η.comp (markedShiftEval F v w marked t x)).ker) :
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∃ m : ℕ, m ≤ finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ∧
      ∃ q : ℕ, q ≤ d ∧ ∃ u : ℕ, u ≤ q ∧
        ∃ f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t),
          (∀ i j k, RationalHeightLE (lieStructureConstants f i j k)
            (markedQuotientHeight s (Fintype.card ι) a d m q H)) ∧
          (∀ α : Fin 2 → ℕ,
            ∃ c : Basis (Fin (finrank ℚ (markedShiftQuotientLayer F v w marked t α))) ℚ
                (markedShiftQuotientLayer F v w marked t α),
              ∀ i j, RationalHeightLE (f.repr (c i).val j)
                (markedQuotientHeight s (Fintype.card ι) a d m q H)) ∧
          (∀ i j, RationalHeightLE
            (f.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j)
            (markedQuotientHeight s (Fintype.card ι) a d m q H)) ∧
          ∃ ξ : MarkedShiftQuotient F v w marked t →ₗ[ℚ] ℚ,
            (∀ z ∈ markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀,
              ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) z) =
                η (markedShiftEval F v w marked t x z)) ∧
            ∀ i, RationalHeightLE (ξ (f i))
              (markedQuotientFrequencyHeight s (Fintype.card ι) a d m u H K A) := by
  classical
  let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
  let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
  let T := lieTreeHeight (Fintype.card ι) H s
  let U := max T (s + 1)
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let C := rationalLieStructureHeight a (max U (rationalSolveHeight d U))
  obtain ⟨e, he⟩ := exists_markedShift_bounded_basis F b ω hF v w marked hw hv hH hc hgen hω t
  obtain ⟨m, hm, q, hq, f, hf⟩ := exists_markedShiftQuotient_bounded_coordinates
    F b ω hF v w marked hw hv hH hc hgen hω t e he
  let Q := rationalKernelHeight m B
  let J := max 1 (max C Q)
  have hT : 1 ≤ T := hH.trans (lieTreeHeight_ge_input _ _ _)
  have hsolve := rationalSolveHeight_pos d hT
  have hB : 1 ≤ B := by dsimp [B]; have := Nat.zero_lt_of_lt hT; exact Nat.succ_le_iff.mpr (by positivity)
  have hQ : 1 ≤ Q := rationalKernelHeight_pos m hB
  have hC : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) C :=
    markedShiftBasis_structure_height F b ω hF hω v w marked hH hc t e he
  have hproj : ∀ i j, RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q := hf
  have hmatrix (i j) : RationalHeightLE
      (LinearMap.toMatrix e f (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap i j) J := by
    rw [LinearMap.toMatrix_apply]
    exact (hproj i j).mono ((Nat.le_max_right C Q).trans (Nat.le_max_right 1 _))
  obtain ⟨_, _, _, hstructure⟩ := exists_bounded_lie_quotient_section e f
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)) (lieQuotientMap_surjective _)
    (Nat.le_max_left 1 (max C Q))
    (fun i j k => (hC i j k).mono ((Nat.le_max_left C Q).trans (Nat.le_max_right 1 _))) hmatrix
  let u := finrank ℚ ((markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀).map
    (markedShiftSecondIdeal F v w marked t).toSubmodule.mkQ)
  let _ : FiniteDimensional ℚ (MarkedShiftQuotient F v w marked t) := f.finiteDimensional_of_finite
  have hu : u ≤ q := by
    have h := Submodule.finrank_le ((markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀).map
      (markedShiftSecondIdeal F v w marked t).toSubmodule.mkQ)
    have heq : finrank ℚ (MarkedShiftQuotient F v w marked t) = q := by
      simpa only [Fintype.card_fin] using finrank_eq_card_basis f
    exact h.trans_eq heq
  obtain ⟨ξ, hξ, hheight⟩ := exists_markedShift_bounded_quotient_frequency
    F b ω hF v w marked hw hv hH hc hgen hω t e he f hQ hproj η hη x hA hx d₀ k₀ l₀ hann
  refine ⟨m, hm, q, hq, u, hu, f, ?_, ?_, ?_, ξ, hξ, hheight⟩
  · intro i j k
    change RationalHeightLE _ (max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
      ((d + 1) * (B * Q) ^ d))
    apply RationalHeightLE.mono _ (Nat.le_max_left _ _)
    simpa only [Fintype.card_fin] using hstructure i j k
  · intro α
    obtain ⟨c, hc'⟩ := exists_markedShiftQuotientLayer_bounded_basis
      F b ω hF v w marked hw hv hH hc hgen hω t e he f hproj α
    refine ⟨c, ?_⟩
    intro i j
    change RationalHeightLE _ (max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
      ((d + 1) * (B * Q) ^ d))
    exact (hc' i j).mono (Nat.le_max_right _ _)

  · intro i j
    change RationalHeightLE _ (max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
      ((d + 1) * (B * Q) ^ d))
    exact (markedQuotientDirection_coordinate_height F v w marked t b ω hF hω hT
      e he f hproj i j).mono (Nat.le_max_right _ _)

end Erdos3

end

section

namespace Erdos3

open Module

def markedEvaluationHeight (s n a d m q H K : ℕ) : ℕ :=
  let T := lieTreeHeight n H s
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let Q := rationalKernelHeight m B
  max (markedQuotientHeight s n a d m q H)
    ((d + 1) * (rationalSolveHeight q Q * max T ((n + 1) * (T * K) ^ n)) ^ d)

variable {I ι ν L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hw hv hH hc hgen in
theorem exists_markedShiftQuotient_bounded_evaluation_data (t : ℕ)
    (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
    (c : Basis ν ℚ (L ⧸ J)) {K : ℕ}
    (hcoef : ∀ i j, RationalHeightLE (c.repr (lieQuotientMap J (b j)) i) K) :
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∃ m : ℕ, m ≤ finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ∧
      ∃ q : ℕ, q ≤ d ∧ ∃ f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t),
        let R := markedEvaluationHeight s (Fintype.card ι) a d m q H K
        (∀ i j k, RationalHeightLE (lieStructureConstants f i j k) R) ∧
        (∀ α : Fin 2 → ℕ,
          ∃ e : Basis (Fin (finrank ℚ (markedShiftQuotientLayer F v w marked t α))) ℚ
              (markedShiftQuotientLayer F v w marked t α),
            ∀ i j, RationalHeightLE (f.repr (e i).val j) R) ∧
        (∀ i j, RationalHeightLE
          (f.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) R) ∧
        (∀ i j, RationalHeightLE (markedQuotientPhase F v w marked t (f j) i) R) ∧
        ∀ i j, RationalHeightLE (c.repr (markedBaseEvaluation F v w marked t J hJ 0 (f j)) i) R := by
  classical
  let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
  let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
  let T := lieTreeHeight (Fintype.card ι) H s
  let U := max T (s + 1)
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let C := rationalLieStructureHeight a (max U (rationalSolveHeight d U))
  obtain ⟨e, he⟩ := exists_markedShift_bounded_basis F b ω hF v w marked hw hv hH hc hgen hω t
  obtain ⟨m, hm, q, hq, f, hf⟩ := exists_markedShiftQuotient_bounded_coordinates
    F b ω hF v w marked hw hv hH hc hgen hω t e he
  let Q := rationalKernelHeight m B
  let V := max 1 (max C Q)
  let A := max T ((Fintype.card ι + 1) * (T * K) ^ Fintype.card ι)
  let G := markedQuotientHeight s (Fintype.card ι) a d m q H
  let R := markedEvaluationHeight s (Fintype.card ι) a d m q H K
  have hGR : G ≤ R := Nat.le_max_left _ _
  have hT : 1 ≤ T := hH.trans (lieTreeHeight_ge_input _ _ _)
  have hsolve := rationalSolveHeight_pos d hT
  have hB : 1 ≤ B := by
    dsimp [B]
    have := Nat.zero_lt_of_lt hT
    exact Nat.succ_le_iff.mpr (by positivity)
  have hQ : 1 ≤ Q := rationalKernelHeight_pos m hB
  have hC : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) C :=
    markedShiftBasis_structure_height F b ω hF hω v w marked hH hc t e he
  have hproj : ∀ i j, RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q := hf
  have hmatrix (i j) : RationalHeightLE
      (LinearMap.toMatrix e f (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap i j) V := by
    rw [LinearMap.toMatrix_apply]
    exact (hproj i j).mono ((Nat.le_max_right C Q).trans (Nat.le_max_right 1 _))
  obtain ⟨_, _, _, hstructure⟩ := exists_bounded_lie_quotient_section e f
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)) (lieQuotientMap_surjective _)
    (Nat.le_max_left 1 (max C Q))
    (fun i j k => (hC i j k).mono ((Nat.le_max_left C Q).trans (Nat.le_max_right 1 _))) hmatrix
  have hphaseR : (d + 1) * (rationalSolveHeight q Q * T) ^ d ≤ R := by
    apply le_trans _ (Nat.le_max_right G _)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)) _)
  have hevalR : (d + 1) *
      (rationalSolveHeight q Q * ((Fintype.card ι + 1) * (T * K) ^ Fintype.card ι)) ^ d ≤ R := by
    apply le_trans _ (Nat.le_max_right G _)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)) _)
  refine ⟨m, hm, q, hq, f, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    apply RationalHeightLE.mono _ hGR
    change RationalHeightLE _ (max (rationalLieStructureHeight d (max V (rationalSolveHeight q V)))
      ((d + 1) * (B * Q) ^ d))
    apply RationalHeightLE.mono _ (Nat.le_max_left _ _)
    simpa only [Fintype.card_fin] using hstructure i j k
  · intro α
    obtain ⟨e', he'⟩ := exists_markedShiftQuotientLayer_bounded_basis
      F b ω hF v w marked hw hv hH hc hgen hω t e he f hproj α
    refine ⟨e', ?_⟩
    intro i j
    exact (he' i j).mono ((Nat.le_max_right _ _).trans hGR)
  · intro i j
    exact (markedQuotientDirection_coordinate_height F v w marked t b ω hF hω hT
      e he f hproj i j).mono ((Nat.le_max_right _ _).trans hGR)
  · intro i j
    exact (markedQuotientPhase_coordinate_height F v w marked t b ω hF e he f hQ hproj i j).mono hphaseR
  · intro i j
    exact (markedBaseEvaluation_zero_coordinate_height F v w marked t b ω hF e he f hQ hproj
      J hJ c hcoef i j).mono hevalR

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonMarkedMultidegree
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem mixedCorrelationDegree_sum (s : ℕ) : (∑ i, mixedCorrelationDegree s i) = s + 1 := by
  rw [Fin.sum_univ_two]
  change 1 + s = s + 1
  omega

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)

noncomputable def markedShiftMultidegree (t : ℕ) :
    MultidegreeLieFiltration (Fin 2) (MarkedShiftQuotient F v w marked t) (s + 1)
      (mixedCorrelationDegree s) :=
  MultidegreeLieFiltration.ofLayers (markedShiftQuotientLayer F v w marked t)
    (markedShiftQuotientLayer_antitone F v w marked t) (markedShiftQuotientLayer_zero F v w marked t)
    (markedShiftQuotientLayer_lie_mem F v w marked t) (markedShiftQuotientLayer_total_one F v w marked hw t)
    (mixedCorrelationDegree s) (markedShiftQuotientLayer_terminal F v w marked hv t) (s + 1)
    (by rw [mixedCorrelationDegree_sum])

@[simp] theorem markedShiftMultidegree_layer (t : ℕ) (a : Fin 2 → ℕ) :
    (markedShiftMultidegree F v w marked hw hv t).layer a = markedShiftQuotientLayer F v w marked t a := rfl

include hw hv in
theorem markedShiftMultidegree_lowerCentralSeries_eq_bot (t : ℕ) :
    LieModule.lowerCentralSeries ℚ (MarkedShiftQuotient F v w marked t)
      (MarkedShiftQuotient F v w marked t) (s + 1) = ⊥ :=
  (markedShiftMultidegree F v w marked hw hv t).ordinary.lowerCentralSeries_eq_bot

abbrev MarkedMixedGroup (t : ℕ) := (markedShiftMultidegree F v w marked hw hv t).Group

theorem markedMixedGroup_nilpotencyClass_le (t : ℕ) :
    _root_.Group.nilpotencyClass (MarkedMixedGroup F v w marked hw hv t) ≤ s + 1 :=
  (markedShiftMultidegree F v w marked hw hv t).ordinary.nilpotencyClass_le

theorem markedShiftMultidegree_top_central (t : ℕ)
    (x y : MarkedShiftQuotient F v w marked t)
    (hy : y ∈ (markedShiftMultidegree F v w marked hw hv t).layer (mixedCorrelationDegree s)) :
    ⁅x, y⁆ = 0 := by
  let M := markedShiftMultidegree F v w marked hw hv t
  have hx : x ∈ M.ordinary.layer 1 := by rw [M.ordinary.one_eq_top]; trivial
  have hy' : y ∈ M.ordinary.layer (s + 1) := by
    have h := M.layer_le_ordinary (mixedCorrelationDegree s) hy
    simpa only [mixedCorrelationDegree_sum] using h
  have h := M.ordinary.lie_mem hx hy'
  have he : 1 + (s + 1) = (s + 1) + 1 := by omega
  rw [he, M.ordinary.terminal, Submodule.mem_bot] at h
  exact h

theorem markedShiftMultidegree_top_rank_mem (t : ℕ)
    {x : markedShiftSubalgebra F v w marked t}
    (hx : x ∈ markedShiftPolynomialSubmodule F v w marked t s 1 r) :
    lieQuotientMap (markedShiftSecondIdeal F v w marked t) x ∈
      (markedShiftMultidegree F v w marked hw hv t).layer (mixedCorrelationDegree s) := by
  refine ⟨x, ?_, rfl⟩
  constructor
  · exact markedPolynomialLayer_antitone v w marked le_rfl le_rfl (Nat.zero_le r) hx.2
  · intro _
    exact hx.1

end Erdos3

end

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ)

noncomputable def realMarkedDirection (h : Fin t → ℚ) : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t :=
  rationalLieInclusion (markedQuotientDirection F v w marked t h)

theorem realMarkedDirection_double_lie (h : Fin t → ℚ) (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    ⁅realMarkedDirection F v w marked t h, ⁅realMarkedDirection F v w marked t h, x⁆⁆ = 0 := by
  change ⁅(1 : ℝ) ⊗ₜ[ℚ] markedQuotientDirection F v w marked t h,
    ⁅(1 : ℝ) ⊗ₜ[ℚ] markedQuotientDirection F v w marked t h, x⁆⁆ = 0
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      markedQuotientDirection_double_lie, TensorProduct.tmul_zero]
  | add x y hx hy => rw [LieRing.lie_add, LieRing.lie_add, hx, hy, add_zero]

theorem realMarkedTranslate_first_order (h : Fin t → ℚ) (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    (markedQuotientTranslate F v w marked hw hv t h).baseChange ℝ x =
      x + ⁅realMarkedDirection F v w marked t h, x⁆ := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, markedQuotientTranslate_first_order, TensorProduct.tmul_add]
    change a ⊗ₜ[ℚ] x + a ⊗ₜ[ℚ] ⁅markedQuotientDirection F v w marked t h, x⁆ =
      a ⊗ₜ[ℚ] x + ⁅(1 : ℝ) ⊗ₜ[ℚ] markedQuotientDirection F v w marked t h, a ⊗ₜ[ℚ] x⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  | add x y hx hy =>
    rw [map_add, hx, hy, LieRing.lie_add]
    abel

theorem realMarkedTranslate_conjugation (hs : 1 ≤ s) (h : Fin t → ℚ)
    (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    conjugationCoord (⟨realMarkedDirection F v w marked t h⟩ :
      (markedShiftMultidegree F v w marked hw hv t).realification.Group) x =
        (markedQuotientTranslate F v w marked hw hv t h).baseChange ℝ x := by
  exact (conjugationCoord_eq_add_lie (by omega)
    (⟨realMarkedDirection F v w marked t h⟩ :
      (markedShiftMultidegree F v w marked hw hv t).realification.Group) x
        (realMarkedDirection_double_lie F v w marked t h x)).trans
          (realMarkedTranslate_first_order F v w marked hw hv t h x).symm

theorem realMarkedTranslate_quotient (h : Fin t → ℚ)
    (x : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ
        ((markedShiftTranslate F v w marked hw hv t h).baseChange ℝ x) =
      (markedQuotientTranslate F v w marked hw hv t h).baseChange ℝ
        ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [LinearMap.baseChange_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realMarkedShiftEval_translate (h a : Fin t → ℚ)
    (x : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    (markedShiftEval F v w marked t a).baseChange ℝ
        ((markedShiftTranslate F v w marked hw hv t h).baseChange ℝ x) =
      (markedShiftEval F v w marked t (a + h)).baseChange ℝ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, markedShiftEval_translate]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realMarkedTranslate_conjugation_lift (hs : 1 ≤ s) (h : Fin t → ℚ)
    (x : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    conjugationCoord (⟨realMarkedDirection F v w marked t h⟩ :
      (markedShiftMultidegree F v w marked hw hv t).realification.Group)
        ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ x) =
      (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ
        ((markedShiftTranslate F v w marked hw hv t h).baseChange ℝ x) := by
  rw [realMarkedTranslate_conjugation F v w marked hw hv t hs]
  exact (realMarkedTranslate_quotient F v w marked hw hv t h x).symm

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (t : ℕ)

theorem markedQuotientDirection_smul (q : ℚ) (a : Fin t → ℚ) :
    markedQuotientDirection F v w marked t (q • a) =
      q • markedQuotientDirection F v w marked t a :=
  (markedQuotientDirectionLinear F v w marked t).map_smul q a

theorem realMarkedDirection_smul (q : ℚ) (a : Fin t → ℚ) :
    realMarkedDirection F v w marked t (q • a) =
      q • realMarkedDirection F v w marked t a := by
  exact (congrArg rationalLieInclusion (markedQuotientDirection_smul F v w marked t q a)).trans
    (rationalLieInclusion.map_smul q (markedQuotientDirection F v w marked t a))

theorem markedDirection_mem_realLattice_of_smul {k d : ℕ}
    (E : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) k d)
    (q : ℚ) (a : Fin t → ℚ)
    (ha : (⟨q • markedQuotientDirection F v w marked t a⟩ : E.filtration.Group) ∈ E.lattice) :
    (⟨realMarkedDirection F v w marked t (q • a)⟩ : E.RealGroup) ∈ E.realLattice := by
  refine Subgroup.mem_map.mpr ⟨⟨q • markedQuotientDirection F v w marked t a⟩, ha, ?_⟩
  apply NilpotentLieBCHGroup.ext
  exact congrArg rationalLieInclusion (markedQuotientDirection_smul F v w marked t q a).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ)

noncomputable def rationalMarkedDirectionMap :
    (Fin t → ℚ) →ₗ[ℚ] (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :=
  rationalLieInclusion.toLinearMap.comp (markedQuotientDirectionLinear F v w marked t)

theorem rationalMarkedDirectionMap_apply (a : Fin t → ℚ) :
    rationalMarkedDirectionMap F v w marked t a = realMarkedDirection F v w marked t a := rfl

noncomputable def realMarkedParameterDirection :
    (Fin t → ℝ) →ₗ[ℝ] (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :=
  realDirectionExtension (rationalMarkedDirectionMap F v w marked t)

theorem realMarkedParameterDirection_apply (a : Fin t → ℝ) :
    realMarkedParameterDirection F v w marked t a =
      ∑ i, a i • realMarkedDirection F v w marked t (Pi.single i 1) := by
  rw [realMarkedParameterDirection, realDirectionExtension_apply]
  simp only [rationalMarkedDirectionMap_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun h : Fin t → ℚ => a i • realMarkedDirection F v w marked t h)
  funext j
  by_cases hij : i = j <;> simp [hij, eq_comm]

theorem realMarkedParameterDirection_rat (a : Fin t → ℚ) :
    realMarkedParameterDirection F v w marked t (fun i => (a i : ℝ)) =
      realMarkedDirection F v w marked t a :=
  realDirectionExtension_rat (rationalMarkedDirectionMap F v w marked t) a

theorem markedQuotientDirection_mem_first (a : Fin t → ℚ) :
    markedQuotientDirection F v w marked t a ∈
      markedShiftQuotientLayer F v w marked t (correlationInput 1 0) := by
  refine ⟨markedShiftDirection F v w marked t a, ?_, rfl⟩
  refine ⟨(markedPolynomialLayer v w marked 0 1 0).zero_mem, ?_⟩
  intro h
  change 0 ≠ 0 ∨ 1 < 1 at h
  omega

theorem realMarkedDirection_mem_first (a : Fin t → ℚ) :
    realMarkedDirection F v w marked t a ∈
      (markedShiftMultidegree F v w marked hw hv t).realification.layer (correlationInput 1 0) :=
  Submodule.tmul_mem_baseChange_of_mem 1 (markedQuotientDirection_mem_first F v w marked t a)

theorem realMarkedParameterDirection_mem_first (a : Fin t → ℝ) :
    realMarkedParameterDirection F v w marked t a ∈
      (markedShiftMultidegree F v w marked hw hv t).realification.layer (correlationInput 1 0) := by
  change realMarkedParameterDirection F v w marked t a ∈
    (markedShiftQuotientLayer F v w marked t (correlationInput 1 0)).baseChange ℝ
  rw [realMarkedParameterDirection_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (realMarkedDirection_mem_first F v w marked hw hv t (Pi.single i 1))

end Erdos3

end

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ)

theorem marked_first_layer_bracket_zero
    {x y : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t}
    (hx : x ∈ (markedShiftMultidegree F v w marked hw hv t).realification.layer (correlationInput 1 0))
    (hy : y ∈ (markedShiftMultidegree F v w marked hw hv t).realification.layer (correlationInput 1 0)) :
    ⁅x, y⁆ = 0 := by
  let M := (markedShiftMultidegree F v w marked hw hv t).realification
  have h := M.lie_mem hx hy
  have he : correlationInput (1 : ℕ) 0 + correlationInput 1 0 = correlationInput 2 0 := by
    funext i
    fin_cases i <;> rfl
  have ht : M.layer (correlationInput 2 0) = ⊥ := M.terminal _ (by
    intro hle
    have hh := hle 0
    exact Nat.not_succ_le_self 1 hh)
  rw [he, ht] at h
  exact h

include hw hv in
theorem realMarkedParameterDirection_lie (a b : Fin t → ℝ) :
    ⁅realMarkedParameterDirection F v w marked t a, realMarkedParameterDirection F v w marked t b⁆ = 0 :=
  marked_first_layer_bracket_zero F v w marked hw hv t
    (realMarkedParameterDirection_mem_first F v w marked hw hv t a)
    (realMarkedParameterDirection_mem_first F v w marked hw hv t b)

include hw hv in
theorem realMarkedParameterDirection_double_lie (a : Fin t → ℝ)
    (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    ⁅realMarkedParameterDirection F v w marked t a,
      ⁅realMarkedParameterDirection F v w marked t a, x⁆⁆ = 0 := by
  let M := (markedShiftMultidegree F v w marked hw hv t).realification
  have ha := realMarkedParameterDirection_mem_first F v w marked hw hv t a
  have hx : x ∈ M.layer 0 := by rw [M.zero_eq_top]; trivial
  have hb := M.lie_mem ha hx
  rw [add_zero] at hb
  exact marked_first_layer_bracket_zero F v w marked hw hv t ha hb

noncomputable def realMarkedParameterElement (a : Fin t → ℝ) :
    (markedShiftMultidegree F v w marked hw hv t).realification.Group :=
  ⟨realMarkedParameterDirection F v w marked t a⟩

theorem realMarkedParameterElement_mul (a b : Fin t → ℝ) :
    realMarkedParameterElement F v w marked hw hv t a *
      realMarkedParameterElement F v w marked hw hv t b =
        realMarkedParameterElement F v w marked hw hv t (a + b) := by
  apply NilpotentLieBCHGroup.ext
  change lieBCH (s + 1) (realMarkedParameterDirection F v w marked t a)
    (realMarkedParameterDirection F v w marked t b) = _
  rw [lieBCH_eq_add_of_lie_eq_zero
    (markedShiftMultidegree F v w marked hw hv t).realification.ordinary.lowerCentralSeries_eq_bot
    (realMarkedParameterDirection_lie F v w marked hw hv t a b)]
  exact ((realMarkedParameterDirection F v w marked t).map_add a b).symm

theorem realMarkedParameterElement_inv (a : Fin t → ℝ) :
    (realMarkedParameterElement F v w marked hw hv t a)⁻¹ =
      realMarkedParameterElement F v w marked hw hv t (-a) := by
  apply NilpotentLieBCHGroup.ext
  exact ((realMarkedParameterDirection F v w marked t).map_neg a).symm

theorem realMarkedParameterElement_conjugation (hs : 1 ≤ s) (a : Fin t → ℝ)
    (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    conjugationCoord (realMarkedParameterElement F v w marked hw hv t a) x =
      x + ⁅realMarkedParameterDirection F v w marked t a, x⁆ :=
  conjugationCoord_eq_add_lie (by omega) _ x
    (realMarkedParameterDirection_double_lie F v w marked hw hv t a x)

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

noncomputable def markedQuotientMultidegree (t : ℕ) :
    MultidegreeLieFiltration (Fin 2)
      (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t) (s + 1) (mixedCorrelationDegree s) :=
  markedShiftMultidegree D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t

abbrev MarkedQuotientGroup (t : ℕ) := (D.markedQuotientMultidegree t).Group

theorem markedQuotientGroup_nilpotencyClass_le (t : ℕ) :
    _root_.Group.nilpotencyClass (D.MarkedQuotientGroup t) ≤ s + 1 :=
  (D.markedQuotientMultidegree t).ordinary.nilpotencyClass_le

variable {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.exists_marked_multidegree_top_frequency (t : ℕ) (a : Fin t → ℚ) :
    ∃ ξ : MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t →ₗ[ℚ] ℚ,
      ∀ x ∈ markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t s 1 r,
        let qx := lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration
          D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t) x
        qx ∈ (D.markedQuotientMultidegree t).layer (mixedCorrelationDegree s) ∧
          (∀ y : MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
              D.coefficientWeight D.coefficientIsDependent t, ⁅y, qx⁆ = 0) ∧
          ξ qx = B.freeFrequency D (markedShiftEval D.coefficientFreeFiltration
            D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t a x) := by
  obtain ⟨ξ, hξ⟩ := B.exists_markedShift_quotient_frequency D t a
  refine ⟨ξ, ?_⟩
  intro x hx
  have htop := markedShiftMultidegree_top_rank_mem D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer t hx
  refine ⟨htop, ?_, hξ x hx⟩
  intro y
  exact markedShiftMultidegree_top_central D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer t y _ htop

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MarkedEvaluationHeightBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem markedQuotient_source_height_bound (s n a d H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hs : (s + 1 : ℕ) ≤ p) (hn : (n : ℝ) ≤ p) (ha : (a : ℝ) ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    let T := lieTreeHeight n H s
    let U := max T (s + 1)
    (((a + 1) * (rationalSolveHeight d T * T) ^ a : ℕ) : ℝ) ≤
        Real.exp ((p + 2) ^ ((6 * s + 4) * 11)) ∧
      (rationalLieStructureHeight a (max U (rationalSolveHeight d U)) : ℝ) ≤
        Real.exp ((p + 2) ^ ((6 * s + 4) * 11)) := by
  let k := 6 * s + 2
  let K := (p + 2) ^ k
  let T := lieTreeHeight n H s
  let U := max T (s + 1)
  have hpK : p ≤ K := le_power_budget hp (by dsimp [k]; omega)
  have hT : (T : ℝ) ≤ Real.exp K := lieTreeHeight_le_exp n H s hp hn hH
  have hU : (U : ℝ) ≤ Real.exp K := by
    change ((max T (s + 1) : ℕ) : ℝ) ≤ _
    rw [Nat.cast_max]
    refine max_le hT ?_
    calc
      (s + 1 : ℕ) ≤ p := hs
      _ ≤ p + 1 := by linarith
      _ ≤ Real.exp p := Real.add_one_le_exp p
      _ ≤ Real.exp K := Real.exp_le_exp.mpr hpK
  have hB₀ := embedding_coordinate_height_budget a d T T
    (show 0 ≤ K by dsimp [K]; positivity) (ha.trans hpK) (hd.trans hpK) hT hT
  have hB := exponential_budget_comp hp (show 0 ≤ K by dsimp [K]; positivity) k 8 le_rfl hB₀
  have hC₀ := rationalLieStructureHeight_inverse_budget a d U
    (show 0 ≤ K by dsimp [K]; positivity) (ha.trans hpK) (hd.trans hpK) hU
  have hC := exponential_budget_comp hp (show 0 ≤ K by dsimp [K]; positivity) k 11 le_rfl hC₀
  refine ⟨hB.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) ?_)), ?_⟩
  · dsimp [k]
    omega
  · simpa only [k, show 6 * s + 2 + 2 = 6 * s + 4 by omega] using hC

theorem markedQuotient_projection_height_bound (m B C v : ℕ) (hv : 1 ≤ v)
    {p : ℝ} (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hB : (B : ℝ) ≤ Real.exp ((p + 2) ^ v))
    (hC : (C : ℝ) ≤ Real.exp ((p + 2) ^ v)) :
    (rationalKernelHeight m B : ℝ) ≤ Real.exp ((p + 2) ^ ((v + 2) * 7)) ∧
      ((max 1 (max C (rationalKernelHeight m B)) : ℕ) : ℝ) ≤
        Real.exp ((p + 2) ^ ((v + 2) * 7)) := by
  have hQ₀ := rationalKernelHeight_le_budget m B
    (show 0 ≤ (p + 2) ^ v by positivity) (hm.trans (le_power_budget hp hv)) hB
  have hQ := exponential_budget_comp hp (show 0 ≤ (p + 2) ^ v by positivity) v 7 le_rfl hQ₀
  refine ⟨hQ, ?_⟩
  rw [Nat.cast_max, Nat.cast_max, Nat.cast_one]
  refine max_le (Real.one_le_exp (by positivity)) (max_le ?_ hQ)
  exact hC.trans (Real.exp_le_exp.mpr
    (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by omega : v ≤ (v + 2) * 7)))

theorem markedQuotient_final_height_bound (d q B Q J w : ℕ) (hw : 1 ≤ w)
    {p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hq : (q : ℝ) ≤ p)
    (hB : (B : ℝ) ≤ Real.exp ((p + 2) ^ w))
    (hQ : (Q : ℝ) ≤ Real.exp ((p + 2) ^ w))
    (hJ : (J : ℝ) ≤ Real.exp ((p + 2) ^ w)) :
    ((max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
      ((d + 1) * (B * Q) ^ d) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ ((w + 2) * 11)) := by
  let W := (p + 2) ^ w
  have hpW : p ≤ W := le_power_budget hp hw
  have hCQ₀ := rationalLieStructureHeight_inverse_budget d q J
    (show 0 ≤ W by dsimp [W]; positivity) (hd.trans hpW) (hq.trans hpW) hJ
  have hCQ := exponential_budget_comp hp (show 0 ≤ W by dsimp [W]; positivity) w 11 le_rfl hCQ₀
  have hproduct : ((B * Q : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (w + 1)) := by
    rw [Nat.cast_mul]
    calc
      (B : ℝ) * Q ≤ Real.exp W * Real.exp W :=
        mul_le_mul hB hQ (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (W + W) := (Real.exp_add W W).symm
      _ ≤ Real.exp ((p + 2) ^ (w + 1)) := by
        apply Real.exp_le_exp.mpr
        calc
          W + W = 2 * W := by ring
          _ ≤ (p + 2) * W := mul_le_mul_of_nonneg_right (by linarith) (by dsimp [W]; positivity)
          _ = (p + 2) ^ (w + 1) := by dsimp [W]; rw [pow_succ]; ring
  have hLQ := rational_sum_cost_le_exp d (B * Q) hp (w + 1) 1 hproduct
    (by simpa only [pow_one] using hd.trans (by linarith : p ≤ p + 2))
  rw [Nat.cast_max]
  refine max_le hCQ (hLQ.trans (Real.exp_le_exp.mpr ?_))
  exact pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by omega : w + 1 + 1 + 1 ≤ (w + 2) * 11)

theorem markedQuotientHeight_le_exp (s n a d m q H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hs : (s + 1 : ℕ) ≤ p) (hn : (n : ℝ) ≤ p) (ha : (a : ℝ) ≤ p)
    (hd : (d : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) (hq : (q : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    (markedQuotientHeight s n a d m q H : ℝ) ≤ Real.exp ((p + 2) ^ (5082 * s + 3564)) := by
  let v := (6 * s + 4) * 11
  let w := (v + 2) * 7
  let T := lieTreeHeight n H s
  let U := max T (s + 1)
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let C := rationalLieStructureHeight a (max U (rationalSolveHeight d U))
  let Q := rationalKernelHeight m B
  let J := max 1 (max C Q)
  obtain ⟨hB, hC⟩ := markedQuotient_source_height_bound s n a d H hp hs hn ha hd hH
  obtain ⟨hQ, hJ⟩ := markedQuotient_projection_height_bound m B C v
    (by dsimp [v]; omega) hp hm hB hC
  have hBW : (B : ℝ) ≤ Real.exp ((p + 2) ^ w) := hB.trans (Real.exp_le_exp.mpr
    (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by dsimp [w]; omega : v ≤ w)))
  have h := markedQuotient_final_height_bound d q B Q J w (by dsimp [w]; omega) hp hd hq hBW hQ hJ
  have he : (w + 2) * 11 = 5082 * s + 3564 := by dsimp [w, v]; omega
  change ((max (rationalLieStructureHeight d (max J (rationalSolveHeight q J)))
    ((d + 1) * (B * Q) ^ d) : ℕ) : ℝ) ≤ _
  simpa only [he] using h

end Erdos3

end

section

namespace Erdos3

noncomputable def markedShiftInputBudget (s : ℕ) (p : ℝ) : ℝ :=
  p * (s + 1 : ℕ) * (p + 1) ^ s + p + (s + 1 : ℕ)

noncomputable def markedShiftHeightBudget (s : ℕ) (p : ℝ) : ℝ :=
  (markedShiftInputBudget s p + 2) ^ (5082 * s + 3564)

noncomputable def markedShiftModelBudget (s : ℕ) (p : ℝ) : ℝ :=
  markedShiftHeightBudget s p +
    (markedShiftHeightBudget s p + (bchIntegralDenominatorBound (s + 1) + 5 : ℕ)) ^
      (bchIntegralDenominatorBound (s + 1) + 5)

theorem markedShiftInputBudget_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ markedShiftInputBudget s p := by
  unfold markedShiftInputBudget
  positivity

theorem le_markedShiftInputBudget (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ markedShiftInputBudget s p := by
  unfold markedShiftInputBudget
  exact (le_add_of_nonneg_left (by positivity)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem step_le_markedShiftInputBudget (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    (s + 1 : ℕ) ≤ markedShiftInputBudget s p := by
  unfold markedShiftInputBudget
  exact le_add_of_nonneg_left (by positivity)

theorem markedShift_dimension_budget (s n t : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (ht : (t : ℝ) ≤ p) :
    ((n * (s + 1) * (t + 1) ^ s + t : ℕ) : ℝ) ≤ markedShiftInputBudget s p := by
  calc
    _ ≤ p * (s + 1 : ℕ) * (p + 1) ^ s + p := by
      push_cast
      gcongr
    _ ≤ _ := le_add_of_nonneg_right (Nat.cast_nonneg (s + 1))

theorem markedShiftInputBudget_le_height (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    markedShiftInputBudget s p ≤ markedShiftHeightBudget s p :=
  le_power_budget (markedShiftInputBudget_nonneg s hp) (by omega)

theorem markedShiftHeightBudget_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ markedShiftHeightBudget s p :=
  (markedShiftInputBudget_nonneg s hp).trans (markedShiftInputBudget_le_height s hp)

theorem markedShiftHeightBudget_le_model (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    markedShiftHeightBudget s p ≤ markedShiftModelBudget s p :=
  le_add_of_nonneg_right (pow_nonneg
    (add_nonneg (markedShiftHeightBudget_nonneg s hp) (Nat.cast_nonneg _)) _)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 510000 in
theorem exists_markedShiftModel_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → markedShiftModelBudget s p ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := Polynomial.X * Polynomial.C (s + 1) * (Polynomial.X + 1) ^ s +
    Polynomial.X + Polynomial.C (s + 1)
  let U : Polynomial ℕ := (Q + 2) ^ (5082 * s + 3564)
  let K := bchIntegralDenominatorBound (s + 1) + 5
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget (U + (U + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa only [markedShiftModelBudget, markedShiftHeightBudget, markedShiftInputBudget,
    Q, U, K, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
    Nat.coe_castRingHom] using h p hp

end Erdos3

end

section

namespace Erdos3

theorem markedEvaluation_extra_height_bound (n d q T Q K w : ℕ) (hw : 1 ≤ w)
    {p : ℝ} (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hd : (d : ℝ) ≤ p) (hq : (q : ℝ) ≤ p)
    (hT : (T : ℝ) ≤ Real.exp ((p + 2) ^ w))
    (hQ : (Q : ℝ) ≤ Real.exp ((p + 2) ^ w))
    (hK' : (K : ℝ) ≤ Real.exp ((p + 2) ^ w)) :
    (((d + 1) * (rationalSolveHeight q Q * max T ((n + 1) * (T * K) ^ n)) ^ d : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ ((w + 3 + 2) * 8)) := by
  let W := (p + 2) ^ w
  have hpW : p ≤ W := le_power_budget hp hw
  have hW : 0 ≤ W := hp.trans hpW
  have hproduct : ((T * K : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (w + 1)) := by
    rw [Nat.cast_mul]
    calc
      (T : ℝ) * K ≤ Real.exp W * Real.exp W :=
        mul_le_mul hT hK' (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (W + W) := (Real.exp_add W W).symm
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          W + W = 2 * W := by ring
          _ ≤ (p + 2) * W := mul_le_mul_of_nonneg_right (by linarith) hW
          _ = (p + 2) ^ (w + 1) := by dsimp [W]; rw [pow_succ]; ring
  have hinner : (((n + 1) * (T * K) ^ n : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (w + 3)) := by
    simpa only [show w + 1 + 1 + 1 = w + 3 by omega] using
      rational_sum_cost_le_exp n (T * K) hp (w + 1) 1 hproduct
        (by simpa only [pow_one] using hn.trans (by linarith : p ≤ p + 2))
  have hWW : W ≤ (p + 2) ^ (w + 3) :=
    pow_le_pow_right₀ (by linarith) (by omega : w ≤ w + 3)
  have hA : ((max T ((n + 1) * (T * K) ^ n) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (w + 3)) := by
    rw [Nat.cast_max]
    exact max_le (hT.trans (Real.exp_le_exp.mpr hWW)) hinner
  have hpV : p ≤ (p + 2) ^ (w + 3) := hpW.trans hWW
  have hV : 0 ≤ (p + 2) ^ (w + 3) := hp.trans hpV
  have heval := embedding_coordinate_height_budget d q Q (max T ((n + 1) * (T * K) ^ n))
    hV (hd.trans hpV) (hq.trans hpV) (hQ.trans (Real.exp_le_exp.mpr hWW)) hA
  exact exponential_budget_comp hp hV (w + 3) 8 le_rfl heval

theorem markedEvaluationHeight_le_exp (s n a d m q H K : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hs : (s + 1 : ℕ) ≤ p) (hn : (n : ℝ) ≤ p) (ha : (a : ℝ) ≤ p)
    (hd : (d : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) (hq : (q : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p) :
    (markedEvaluationHeight s n a d m q H K : ℝ) ≤
      Real.exp ((p + 2) ^ (5082 * s + 3564)) := by
  let v := (6 * s + 4) * 11
  let w := (v + 2) * 7
  let T := lieTreeHeight n H s
  let U := max T (s + 1)
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let C := rationalLieStructureHeight a (max U (rationalSolveHeight d U))
  let Q := rationalKernelHeight m B
  have hw : 1 ≤ w := by dsimp [w, v]; omega
  have hpW : p ≤ (p + 2) ^ w := le_power_budget hp hw
  obtain ⟨hB, hC⟩ := markedQuotient_source_height_bound s n a d H hp hs hn ha hd hH
  obtain ⟨hQ, _⟩ := markedQuotient_projection_height_bound m B C v
    (by dsimp [v]; omega) hp hm hB hC
  have hT : (T : ℝ) ≤ Real.exp ((p + 2) ^ w) :=
    (lieTreeHeight_le_exp n H s hp hn hH).trans (Real.exp_le_exp.mpr
      (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (by dsimp [w, v]; omega : 6 * s + 2 ≤ w)))
  have heval := markedEvaluation_extra_height_bound n d q T Q K w hw hp hn hd hq hT hQ
    (hK.trans (Real.exp_le_exp.mpr hpW))
  change ((max (markedQuotientHeight s n a d m q H)
    ((d + 1) * (rationalSolveHeight q Q * max T ((n + 1) * (T * K) ^ n)) ^ d) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max]
  refine max_le (markedQuotientHeight_le_exp s n a d m q H hp hs hn ha hd hm hq hH) ?_
  exact heval.trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith)
    (by dsimp [w, v]; omega : (w + 3 + 2) * 8 ≤ 5082 * s + 3564)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CommonMarkedFrequencyModel
noncomputable section
namespace OAI

section

namespace Erdos3.MultidegreeLieFiltration

open Module

theorem exists_bounded_integral_model_with_frequency
    {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    {s d : ℕ} {bound : σ → ℕ} (F : MultidegreeLieFiltration σ L s bound)
    (e : Basis (Fin d) ℚ L)
    (b : ∀ a, Basis (Fin (finrank ℚ (F.layer a))) ℚ (F.layer a))
    {H : ℕ} (hb : ∀ a i j, RationalHeightLE (e.repr ((b a) i).val j) H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (ξ : L →ₗ[ℚ] ℚ) (hξ : ∀ i, RationalHeightLE (ξ (e i)) H)
    (l : ℕ) (hl : 0 < l) :
    ∃ B : ℕ, 0 < B ∧ l ∣ B ∧ B ≤ bchIntegralDenominatorBound s * H ^ (d ^ 3) * (l * H ^ d) ∧
      ∃ D : RationalFilteredNilmanifold L s d, ∃ M : D.MultidegreeStructure bound,
        M.filtration = F ∧ D.basis = e ∧ D.grid = B ∧
        bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B ∧
        (∀ z : D.filtration.Group, z ∈ D.lattice → ∃ n : ℤ, ξ z.coord = n) ∧
        ∀ p : ℝ, (d : ℝ) ≤ p → (B : ℝ) ≤ Real.exp p → (H : ℝ) ≤ Real.exp p → M.ComplexityLE p := by
  classical
  let k := arrayDenominator (fun i => ξ (e i))
  have hk : 0 < k := arrayDenominator_pos _
  have hkH : k ≤ H ^ d := by
    simpa only [Fintype.card_fin] using arrayDenominator_le (fun i => ξ (e i)) (fun i => (hξ i).2)
  obtain ⟨B, hB, hdiv, hbound, D, M, hMF, hDe, hDB, hcoords, hcomplex⟩ :=
    F.exists_bounded_integral_model e b hb hc (l * k) (Nat.mul_pos hl hk)
  refine ⟨B, hB, (dvd_mul_right l k).trans hdiv,
    hbound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left l hkH)),
    D, M, hMF, hDe, hDB, hcoords, ?_, hcomplex⟩
  intro z hz
  have hgrid : D.basis.equivFun z.coord ∈ scaledIntegerGrid B := by
    rw [← hcoords]
    change (⟨D.basis.equivFun.symm (D.basis.equivFun z.coord)⟩ : D.filtration.Group) ∈ D.lattice
    simpa only [LinearEquiv.symm_apply_apply] using hz
  rw [hDe] at hgrid
  apply coordinateGrid_functional_integral e ξ k B ((dvd_mul_left k l).trans hdiv)
    (fun i => ⟨clearedArray (fun j => ξ (e j)) i, (clearedArray_cast _ i).symm⟩) hgrid

end Erdos3.MultidegreeLieFiltration

end

section

namespace Erdos3

theorem markedPolynomialValueHeight_le_exp (s n T K A : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hs : (s : ℝ) ≤ p) (hn : (n : ℝ) ≤ p)
    (hT : (T : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hA : (A : ℝ) ≤ Real.exp p) :
    ((A ^ s * ((n + 1) * (T * K) ^ n) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  have hpower : ((A ^ s : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ s := pow_le_pow_left₀ (Nat.cast_nonneg _) hA _
      _ = Real.exp ((s : ℝ) * p) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hs, hp, sq_nonneg p])
  have hproduct : ((T * K : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hT hK (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (p + p) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hp, sq_nonneg p])
  have hsum := rational_sum_cost_le_exp n (T * K) hp 2 1 hproduct
    (by simpa only [pow_one] using hn.trans (by linarith only [hp] : p ≤ p + 2))
  rw [Nat.cast_mul]
  calc
    _ ≤ Real.exp ((p + 2) ^ 2) * Real.exp ((p + 2) ^ 4) :=
      mul_le_mul hpower hsum (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((p + 2) ^ 2 + (p + 2) ^ 4) := (Real.exp_add _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hpow : (p + 2) ^ 2 ≤ (p + 2) ^ 4 :=
        pow_le_pow_right₀ (by linarith only [hp]) (by decide)
      calc
        _ ≤ 2 * (p + 2) ^ 4 := by linarith only [hpow]
        _ ≤ (p + 2) * (p + 2) ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
        _ = (p + 2) ^ 5 := by ring

theorem markedQuotientFrequencyHeight_le_exp (s n a d m u H K A : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hs : (s + 1 : ℕ) ≤ p)
    (hn : (n : ℝ) ≤ p) (ha : (a : ℝ) ≤ p) (hd : (d : ℝ) ≤ p)
    (hm : (m : ℝ) ≤ p) (hu : (u : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hA : (A : ℝ) ≤ Real.exp p) :
    (markedQuotientFrequencyHeight s n a d m u H K A : ℝ) ≤
      Real.exp ((p + 2) ^ ((5082 * s + 3566) * 8)) := by
  let g := 5082 * s + 3564
  let R := (p + 2) ^ g
  let T := lieTreeHeight n H s
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  let Q := rationalKernelHeight m B
  let E := (d + 1) * (B * Q) ^ d
  let V := A ^ s * ((n + 1) * (T * K) ^ n)
  have hpR : p ≤ R := le_power_budget hp (by dsimp [g]; omega)
  have hR : 0 ≤ R := hp.trans hpR
  have hE : (E : ℝ) ≤ Real.exp R := by
    have he : E ≤ markedQuotientHeight s n a d m 0 H := Nat.le_max_right _ _
    exact (Nat.cast_le.mpr he).trans
      (markedQuotientHeight_le_exp s n a d m 0 H hp hs hn ha hd hm (by simpa using hp) hH)
  let z := 6 * s + 2
  let S := (p + 2) ^ z
  have hpS : p ≤ S := le_power_budget hp (by dsimp [z]; omega)
  have hS : 0 ≤ S := hp.trans hpS
  have hsS : (s : ℝ) ≤ S := by
    have hss : (s : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast Nat.le_succ s
    exact hss.trans (hs.trans hpS)
  have hV₀ := markedPolynomialValueHeight_le_exp s n T K A hS hsS (hn.trans hpS)
    (lieTreeHeight_le_exp n H s hp hn hH)
    (hK.trans (Real.exp_le_exp.mpr hpS)) (hA.trans (Real.exp_le_exp.mpr hpS))
  have hV : (V : ℝ) ≤ Real.exp R := by
    have hb := exponential_budget_comp hp hS z 5 le_rfl hV₀
    apply hb.trans (Real.exp_le_exp.mpr ?_)
    exact pow_le_pow_right₀ (by linarith only [hp]) (by dsimp [g, z]; omega)
  have hfreq := embedding_coordinate_height_budget u u E V hR (hu.trans hpR) (hu.trans hpR) hE hV
  have hout := exponential_budget_comp hp hR g 8 le_rfl hfreq
  exact hout

theorem markedQuotientJointHeight_le_exp (s n a d m q u H K A : ℕ)
    {p : ℝ} (hp : 0 ≤ p) (hs : (s + 1 : ℕ) ≤ p)
    (hn : (n : ℝ) ≤ p) (ha : (a : ℝ) ≤ p) (hd : (d : ℝ) ≤ p)
    (hm : (m : ℝ) ≤ p) (hq : (q : ℝ) ≤ p) (hu : (u : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hK : (K : ℝ) ≤ Real.exp p)
    (hA : (A : ℝ) ≤ Real.exp p) :
    ((max (markedQuotientHeight s n a d m q H)
      (markedQuotientFrequencyHeight s n a d m u H K A) : ℕ) : ℝ) ≤
        Real.exp ((p + 2) ^ ((5082 * s + 3566) * 8)) := by
  rw [Nat.cast_max]
  apply max_le
  · apply (markedQuotientHeight_le_exp s n a d m q H hp hs hn ha hd hm hq hH).trans
      (Real.exp_le_exp.mpr ?_)
    exact pow_le_pow_right₀ (by linarith only [hp]) (by omega)
  · exact markedQuotientFrequencyHeight_le_exp s n a d m u H K A hp hs hn ha hd hm hu hH hK hA

end Erdos3

end

section

namespace Erdos3

open Module

def markedQuotientJointHeight (s n a d m q u H K A : ℕ) : ℕ :=
  max (markedQuotientHeight s n a d m q H) (markedQuotientFrequencyHeight s n a d m u H K A)

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hH hc hgen in
theorem exists_markedShift_integral_frequency_model (t : ℕ)
    (η : L →ₗ[ℚ] ℚ) {K A : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) K)
    (x : Fin t → ℚ) (hA : 1 ≤ A) (hx : ∀ i, RationalHeightLE (x i) A)
    (d₀ k₀ l₀ : ℕ)
    (hann : markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀ ⊓
      (markedShiftSecondIdeal F v w marked t).toSubmodule ≤
        (η.comp (markedShiftEval F v w marked t x)).ker)
    (l : ℕ) (hl : 0 < l) :
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∃ m : ℕ, m ≤ finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ∧
      ∃ q : ℕ, q ≤ d ∧ ∃ u : ℕ, u ≤ q ∧ ∃ B : ℕ, 0 < B ∧ l ∣ B ∧
        B ≤ bchIntegralDenominatorBound (s + 1) *
          markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A ^ (q ^ 3) *
            (l * markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A ^ q) ∧
        ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) q,
          ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
            ∃ ξ : MarkedShiftQuotient F v w marked t →ₗ[ℚ] ℚ,
              M.filtration = markedShiftMultidegree F v w marked hw hv t ∧ D.grid = B ∧
              bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B ∧
              (∀ i, RationalHeightLE (ξ (D.basis i))
                (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A)) ∧
              (∀ z ∈ markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀,
                ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) z) =
                  η (markedShiftEval F v w marked t x z)) ∧
              (∀ z : D.filtration.Group, z ∈ D.lattice → ∃ n : ℤ, ξ z.coord = n) ∧
              ∀ p : ℝ, (q : ℝ) ≤ p → (B : ℝ) ≤ Real.exp p →
                (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A : ℝ) ≤ Real.exp p →
                  M.ComplexityLE p := by
  classical
  obtain ⟨m, hm, q, hq, u, hu, f, hstructure, hlayers, ξ, hξ, hheight⟩ :=
    exists_markedShiftQuotient_bounded_frequency_data F b ω hF hω v w marked hw hv hH hc hgen
      t η hη x hA hx d₀ k₀ l₀ hann
  let J := markedQuotientJointHeight s (Fintype.card ι)
    (finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t))
    (finrank ℚ (markedShiftSubalgebra F v w marked t)) m q u H K A
  choose c hc' using hlayers
  have hcJ (α i j) : RationalHeightLE (f.repr ((c α) i).val j) J :=
    (hc' α i j).mono (Nat.le_max_left _ _)
  have hξJ (i) : RationalHeightLE (ξ (f i)) J := (hheight i).mono (Nat.le_max_right _ _)
  let M₀ := markedShiftMultidegree F v w marked hw hv t
  obtain ⟨B, hB, hdiv, hbound, D, M, hMF, hDf, hDB, hcoords, hintegral, hcomplex⟩ :=
    M₀.exists_bounded_integral_model_with_frequency f c hcJ
      (fun i j k => (hstructure i j k).mono (Nat.le_max_left _ _)) ξ hξJ l hl
  refine ⟨m, hm, q, hq, u, hu, B, hB, hdiv, hbound, D, M, ξ,
    hMF, hDB, hcoords, ?_, hξ, hintegral, hcomplex⟩
  simpa only [hDf] using hξJ

end Erdos3

end

section

namespace Erdos3

theorem integral_frequency_grid_allowance_le_exp (K d H l : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) (hl : (l : ℝ) ≤ Real.exp p) :
    ((K * H ^ (d ^ 3) * (l * H ^ d) : ℕ) : ℝ) ≤
      Real.exp (((p + 2) ^ 2 + (K + 5 : ℕ)) ^ (K + 5)) := by
  have hpQ : p ≤ (p + 2) ^ 2 := le_power_budget hp (by decide)
  have hlQ : ((l * H ^ d : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ Real.exp p * Real.exp p ^ d :=
        mul_le_mul hl (pow_le_pow_left₀ (Nat.cast_nonneg _) hH _) (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (p + (d : ℝ) * p) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hp, hd, sq_nonneg p])
  exact integral_grid_allowance_le_exp K d H (l * H ^ d) (hp.trans hpQ) (hd.trans hpQ)
    (hH.trans (Real.exp_le_exp.mpr hpQ)) hlQ

noncomputable def markedFrequencyHeightBudget (s : ℕ) (p : ℝ) : ℝ :=
  (markedShiftInputBudget s p + 2) ^ ((5082 * s + 3566) * 8)

noncomputable def markedFrequencyModelBudget (s : ℕ) (p : ℝ) : ℝ :=
  markedFrequencyHeightBudget s p +
    ((markedFrequencyHeightBudget s p + 2) ^ 2 + (bchIntegralDenominatorBound (s + 1) + 5 : ℕ)) ^
      (bchIntegralDenominatorBound (s + 1) + 5)

theorem markedShiftInputBudget_le_frequencyHeight (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    markedShiftInputBudget s p ≤ markedFrequencyHeightBudget s p :=
  le_power_budget (markedShiftInputBudget_nonneg s hp) (by omega)

theorem markedFrequencyHeightBudget_nonneg (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ markedFrequencyHeightBudget s p :=
  (markedShiftInputBudget_nonneg s hp).trans (markedShiftInputBudget_le_frequencyHeight s hp)

theorem markedFrequencyHeightBudget_le_model (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    markedFrequencyHeightBudget s p ≤ markedFrequencyModelBudget s p := by
  have hQ := markedFrequencyHeightBudget_nonneg s hp
  exact le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 5500 in
set_option maxHeartbeats 510000 in
theorem exists_markedFrequencyModel_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → markedFrequencyModelBudget s p ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := Polynomial.X * Polynomial.C (s + 1) * (Polynomial.X + 1) ^ s +
    Polynomial.X + Polynomial.C (s + 1)
  let U : Polynomial ℕ := (Q + 2) ^ ((5082 * s + 3566) * 8)
  let K := bchIntegralDenominatorBound (s + 1) + 5
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget (U + ((U + 2) ^ 2 + Polynomial.C K) ^ K)
  refine ⟨C, hC, ?_⟩
  intro p hp
  simpa only [markedFrequencyModelBudget, markedFrequencyHeightBudget, markedShiftInputBudget,
    Q, U, K, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one, Polynomial.eval₂_ofNat,
    Nat.coe_castRingHom] using h p hp

end Erdos3

end

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hH hc hgen in
theorem exists_markedShift_frequency_model_with_budget (t : ℕ)
    (η : L →ₗ[ℚ] ℚ) {K A : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) K)
    (x : Fin t → ℚ) (hA : 1 ≤ A) (hx : ∀ i, RationalHeightLE (x i) A)
    (d₀ k₀ l₀ : ℕ)
    (hann : markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀ ⊓
      (markedShiftSecondIdeal F v w marked t).toSubmodule ≤
        (η.comp (markedShiftEval F v w marked t x)).ker)
    (l : ℕ) (hl : 0 < l) {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card ι : ℝ) ≤ p) (ht : (t : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hKp : (K : ℝ) ≤ Real.exp p)
    (hAp : (A : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ q : ℕ, q ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t ∧
      ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) q,
        ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
          ∃ ξ : MarkedShiftQuotient F v w marked t →ₗ[ℚ] ℚ,
            M.filtration = markedShiftMultidegree F v w marked hw hv t ∧
            M.ComplexityLE (markedFrequencyModelBudget s p) ∧ l ∣ D.grid ∧
            bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid D.grid ∧
            (∀ i, rationalLogHeight (ξ (D.basis i)) ≤ markedFrequencyModelBudget s p) ∧
            (∀ z ∈ markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀,
              ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) z) =
                η (markedShiftEval F v w marked t x z)) ∧
            ∀ z : D.filtration.Group, z ∈ D.lattice → ∃ n : ℤ, ξ z.coord = n := by
  let _ := F.associatedDegree.polynomialShift_finiteDimensional b ω hF hω t
  let _ : FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t) :=
    inferInstanceAs (FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t).toSubmodule)
  let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
  let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
  have ha : a ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t :=
    F.associatedDegree.polynomialShift_finrank_le b ω hF hω t
  have hd : d ≤ a := (markedShiftSubalgebra F v w marked t).toSubmodule.finrank_le
  have hi : finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ≤ d :=
    (markedShiftSecondIdeal F v w marked t).toSubmodule.finrank_le
  let R := markedShiftInputBudget s p
  let Q := markedFrequencyHeightBudget s p
  have hpR : p ≤ R := le_markedShiftInputBudget s hp
  have hR : 0 ≤ R := markedShiftInputBudget_nonneg s hp
  have hRQ : R ≤ Q := markedShiftInputBudget_le_frequencyHeight s hp
  have hQS : Q ≤ markedFrequencyModelBudget s p := markedFrequencyHeightBudget_le_model s hp
  have haR : (a : ℝ) ≤ R := (Nat.cast_le.mpr ha).trans
    (markedShift_dimension_budget s (Fintype.card ι) t hp hn ht)
  have hdR : (d : ℝ) ≤ R := (Nat.cast_le.mpr hd).trans haR
  obtain ⟨m, hm, q, hq, u, hu, B, hB, hdiv, hbound, D, M, ξ,
      hMF, hgrid, hcoords, hfreq, hpreserve, hintegral, hcomplex⟩ :=
    exists_markedShift_integral_frequency_model F b ω hF hω v w marked hw hv hH hc hgen
      t η hη x hA hx d₀ k₀ l₀ hann l hl
  have hmR : (m : ℝ) ≤ R := (Nat.cast_le.mpr (hm.trans hi)).trans hdR
  have hqR : (q : ℝ) ≤ R := (Nat.cast_le.mpr hq).trans hdR
  have huR : (u : ℝ) ≤ R := (Nat.cast_le.mpr hu).trans hqR
  have hheight : (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A : ℝ) ≤ Real.exp Q :=
    markedQuotientJointHeight_le_exp s (Fintype.card ι) a d m q u H K A hR
      (step_le_markedShiftInputBudget s hp) (hn.trans hpR) haR hdR hmR hqR huR
      (hHp.trans (Real.exp_le_exp.mpr hpR)) (hKp.trans (Real.exp_le_exp.mpr hpR))
      (hAp.trans (Real.exp_le_exp.mpr hpR))
  have hgridS : (B : ℝ) ≤ Real.exp (markedFrequencyModelBudget s p) := by
    have hb := integral_frequency_grid_allowance_le_exp (bchIntegralDenominatorBound (s + 1)) q
      (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A) l
      (hR.trans hRQ) (hqR.trans hRQ) hheight
      (hlp.trans (Real.exp_le_exp.mpr (hpR.trans hRQ)))
    exact (Nat.cast_le.mpr hbound).trans (hb.trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hR.trans hRQ))))
  refine ⟨q, hq.trans (hd.trans ha), D, M, ξ, hMF,
    hcomplex _ (hqR.trans (hRQ.trans hQS)) hgridS
      (hheight.trans (Real.exp_le_exp.mpr hQS)), ?_, ?_, ?_, hpreserve, hintegral⟩
  · rw [hgrid]
    exact hdiv
  · simpa only [hgrid] using hcoords
  · exact fun i => (rationalLogHeight_le_of_height (hfreq i) hheight).trans hQS

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_marked_common_frequency_model (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P M : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases M) (t : ℕ) (x : Fin t → ℚ) (l : ℕ),
      0 ≤ M → b ≤ M → (t : ℝ) ≤ M → (∀ i, rationalLogHeight (x i) ≤ M) →
      0 < l → (l : ℝ) ≤ Real.exp M →
      ∃ d : ℕ,
        ∃ E : RationalFilteredNilmanifold
          (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent t) (s + 1) d,
          ∃ T : E.MultidegreeStructure (mixedCorrelationDegree s),
            ∃ ξ : MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
              D.coefficientWeight D.coefficientIsDependent t →ₗ[ℚ] ℚ,
              T.filtration = D.markedQuotientMultidegree t ∧
              T.ComplexityLE ((M + C) ^ C) ∧ l ∣ E.grid ∧
              bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
              (∀ i, rationalLogHeight (ξ (E.basis i)) ≤ (M + C) ^ C) ∧
              (∀ z ∈ markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
                  D.coefficientWeight D.coefficientIsDependent t s 1 r,
                ξ (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t) z) =
                  B.freeFrequency D (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t x z)) ∧
              ∀ z : E.filtration.Group, z ∈ E.lattice → ∃ n : ℤ, ξ z.coord = n := by
  obtain ⟨a, _, hsource⟩ := exists_common_marked_source_basis s hs
  obtain ⟨c, _, hmodel⟩ := exists_markedFrequencyModel_budget s
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P M W out H R D B t x l hM hbM ht hx hl hlM
  let U := (M + a) ^ a
  let V := M + U + 1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hMV : M ≤ V := by dsimp [V]; linarith only [hU]
  have hUV : U ≤ V := by dsimp [V]; linarith only [hM]
  have hU1V : U + 1 ≤ V := by dsimp [V]; linarith only [hM]
  have hM1V : M + 1 ≤ V := by dsimp [V]; linarith only [hU]
  have hV : 0 ≤ V := hM.trans hMV
  have hbound : markedFrequencyModelBudget s V ≤ (M + C) ^ C := by
    apply (hmodel V hV).trans
    simpa [Q, U, V, Polynomial.eval₂_pow] using hbudget M hM
  obtain ⟨e, ω, hF, hω, hdim, hstructure, hgen, hfreq⟩ := hsource D B hM hbM
  obtain ⟨d, _, E, T, ξ, hTF, hT, hdiv, hcoords, hξ, hpreserve, hintegral⟩ :=
    exists_markedShift_frequency_model_with_budget D.coefficientFreeFiltration e ω hF hω
      D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
      D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer (one_le_ceil_exp U)
      (fun i j k => rationalHeightLE_ceil_exp (hstructure i j k))
      (fun z i => rationalHeightLE_ceil_exp (hgen z i)) t (B.freeFrequency D)
      (fun i => rationalHeightLE_ceil_exp (hfreq i)) x (one_le_ceil_exp M)
      (fun i => rationalHeightLE_ceil_exp (hx i)) s 1 r (B.markedShift_top_inter_le_ker D t x)
      l hl hV (by simpa only [Fintype.card_fin] using hdim.trans hUV) (ht.trans hMV)
      ((ceil_exp_le_exp_add_one hU).trans (Real.exp_le_exp.mpr hU1V))
      ((ceil_exp_le_exp_add_one hU).trans (Real.exp_le_exp.mpr hU1V))
      ((ceil_exp_le_exp_add_one hM).trans (Real.exp_le_exp.mpr hM1V))
      (hlM.trans (Real.exp_le_exp.mpr hMV))
  exact ⟨d, E, T, ξ, hTF, hT.mono T hbound, hdiv, hcoords,
    fun i => (hξ i).trans hbound, hpreserve, hintegral⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledMarkedDirectionModel
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hH hc hgen in
theorem exists_markedShift_integral_direction_model (t : ℕ)
    (η : L →ₗ[ℚ] ℚ) {K A : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) K)
    (x : Fin t → ℚ) (hA : 1 ≤ A) (hx : ∀ i, RationalHeightLE (x i) A)
    (d₀ k₀ l₀ : ℕ)
    (hann : markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀ ⊓
      (markedShiftSecondIdeal F v w marked t).toSubmodule ≤
        (η.comp (markedShiftEval F v w marked t x)).ker)
    (l : ℕ) (hl : 0 < l) :
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∃ m : ℕ, m ≤ finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ∧
      ∃ q : ℕ, q ≤ d ∧ ∃ u : ℕ, u ≤ q ∧ ∃ B : ℕ, 0 < B ∧ l ∣ B ∧
        B ≤ bchIntegralDenominatorBound (s + 1) *
          markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A ^ (q ^ 3) *
            (l * markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A ^ q) ∧
        ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) q,
          ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
            ∃ ξ : MarkedShiftQuotient F v w marked t →ₗ[ℚ] ℚ,
              M.filtration = markedShiftMultidegree F v w marked hw hv t ∧ D.grid = B ∧
              bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B ∧
              (∀ i j, RationalHeightLE
                (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j)
                (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A)) ∧
              (∀ i, RationalHeightLE (ξ (D.basis i))
                (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A)) ∧
              (∀ z ∈ markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀,
                ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) z) =
                  η (markedShiftEval F v w marked t x z)) ∧
              (∀ z : D.filtration.Group, z ∈ D.lattice → ∃ n : ℤ, ξ z.coord = n) ∧
              ∀ p : ℝ, (q : ℝ) ≤ p → (B : ℝ) ≤ Real.exp p →
                (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A : ℝ) ≤ Real.exp p →
                  M.ComplexityLE p := by
  classical
  obtain ⟨m, hm, q, hq, u, hu, f, hstructure, hlayers, hdirection, ξ, hξ, hheight⟩ :=
    exists_markedShiftQuotient_bounded_direction_data F b ω hF hω v w marked hw hv hH hc hgen
      t η hη x hA hx d₀ k₀ l₀ hann
  let J := markedQuotientJointHeight s (Fintype.card ι)
    (finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t))
    (finrank ℚ (markedShiftSubalgebra F v w marked t)) m q u H K A
  choose c hc' using hlayers
  have hcJ (α i j) : RationalHeightLE (f.repr ((c α) i).val j) J :=
    (hc' α i j).mono (Nat.le_max_left _ _)
  have hξJ (i) : RationalHeightLE (ξ (f i)) J := (hheight i).mono (Nat.le_max_right _ _)
  let M₀ := markedShiftMultidegree F v w marked hw hv t
  obtain ⟨B, hB, hdiv, hbound, D, M, hMF, hDf, hDB, hcoords, hintegral, hcomplex⟩ :=
    M₀.exists_bounded_integral_model_with_frequency f c hcJ
      (fun i j k => (hstructure i j k).mono (Nat.le_max_left _ _)) ξ hξJ l hl
  refine ⟨m, hm, q, hq, u, hu, B, hB, hdiv, hbound, D, M, ξ,
    hMF, hDB, hcoords, ?_, ?_, hξ, hintegral, hcomplex⟩
  · intro i j
    rw [hDf]
    exact (hdirection i j).mono (Nat.le_max_left _ _)
  · simpa only [hDf] using hξJ

end Erdos3

end

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hH hc hgen in
theorem exists_markedShift_direction_model_with_budget (t : ℕ)
    (η : L →ₗ[ℚ] ℚ) {K A : ℕ} (hη : ∀ i, RationalHeightLE (η (b i)) K)
    (x : Fin t → ℚ) (hA : 1 ≤ A) (hx : ∀ i, RationalHeightLE (x i) A)
    (d₀ k₀ l₀ : ℕ)
    (hann : markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀ ⊓
      (markedShiftSecondIdeal F v w marked t).toSubmodule ≤
        (η.comp (markedShiftEval F v w marked t x)).ker)
    (l : ℕ) (hl : 0 < l) {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card ι : ℝ) ≤ p) (ht : (t : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hKp : (K : ℝ) ≤ Real.exp p)
    (hAp : (A : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ q : ℕ, q ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t ∧
      ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) q,
        ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
          ∃ ξ : MarkedShiftQuotient F v w marked t →ₗ[ℚ] ℚ,
            M.filtration = markedShiftMultidegree F v w marked hw hv t ∧
            M.ComplexityLE (markedFrequencyModelBudget s p) ∧ l ∣ D.grid ∧
            bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid D.grid ∧
            (∀ i j, rationalLogHeight
              (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤
                markedFrequencyModelBudget s p) ∧
            (∀ i, rationalLogHeight (ξ (D.basis i)) ≤ markedFrequencyModelBudget s p) ∧
            (∀ z ∈ markedShiftPolynomialSubmodule F v w marked t d₀ k₀ l₀,
              ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) z) =
                η (markedShiftEval F v w marked t x z)) ∧
            ∀ z : D.filtration.Group, z ∈ D.lattice → ∃ n : ℤ, ξ z.coord = n := by
  let _ := F.associatedDegree.polynomialShift_finiteDimensional b ω hF hω t
  let _ : FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t) :=
    inferInstanceAs (FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t).toSubmodule)
  let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
  let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
  have ha : a ≤ Fintype.card ι * (s + 1) * (t + 1) ^ s + t :=
    F.associatedDegree.polynomialShift_finrank_le b ω hF hω t
  have hd : d ≤ a := (markedShiftSubalgebra F v w marked t).toSubmodule.finrank_le
  have hi : finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ≤ d :=
    (markedShiftSecondIdeal F v w marked t).toSubmodule.finrank_le
  let R := markedShiftInputBudget s p
  let Q := markedFrequencyHeightBudget s p
  have hpR : p ≤ R := le_markedShiftInputBudget s hp
  have hR : 0 ≤ R := markedShiftInputBudget_nonneg s hp
  have hRQ : R ≤ Q := markedShiftInputBudget_le_frequencyHeight s hp
  have hQS : Q ≤ markedFrequencyModelBudget s p := markedFrequencyHeightBudget_le_model s hp
  have haR : (a : ℝ) ≤ R := (Nat.cast_le.mpr ha).trans
    (markedShift_dimension_budget s (Fintype.card ι) t hp hn ht)
  have hdR : (d : ℝ) ≤ R := (Nat.cast_le.mpr hd).trans haR
  obtain ⟨m, hm, q, hq, u, hu, B, hB, hdiv, hbound, D, M, ξ,
      hMF, hgrid, hcoords, hdirection, hfreq, hpreserve, hintegral, hcomplex⟩ :=
    exists_markedShift_integral_direction_model F b ω hF hω v w marked hw hv hH hc hgen
      t η hη x hA hx d₀ k₀ l₀ hann l hl
  have hmR : (m : ℝ) ≤ R := (Nat.cast_le.mpr (hm.trans hi)).trans hdR
  have hqR : (q : ℝ) ≤ R := (Nat.cast_le.mpr hq).trans hdR
  have huR : (u : ℝ) ≤ R := (Nat.cast_le.mpr hu).trans hqR
  have hheight : (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A : ℝ) ≤ Real.exp Q :=
    markedQuotientJointHeight_le_exp s (Fintype.card ι) a d m q u H K A hR
      (step_le_markedShiftInputBudget s hp) (hn.trans hpR) haR hdR hmR hqR huR
      (hHp.trans (Real.exp_le_exp.mpr hpR)) (hKp.trans (Real.exp_le_exp.mpr hpR))
      (hAp.trans (Real.exp_le_exp.mpr hpR))
  have hgridS : (B : ℝ) ≤ Real.exp (markedFrequencyModelBudget s p) := by
    have hb := integral_frequency_grid_allowance_le_exp (bchIntegralDenominatorBound (s + 1)) q
      (markedQuotientJointHeight s (Fintype.card ι) a d m q u H K A) l
      (hR.trans hRQ) (hqR.trans hRQ) hheight
      (hlp.trans (Real.exp_le_exp.mpr (hpR.trans hRQ)))
    exact (Nat.cast_le.mpr hbound).trans (hb.trans
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hR.trans hRQ))))
  refine ⟨q, hq.trans (hd.trans ha), D, M, ξ, hMF,
    hcomplex _ (hqR.trans (hRQ.trans hQS)) hgridS
      (hheight.trans (Real.exp_le_exp.mpr hQS)), ?_, ?_, ?_, ?_, hpreserve, hintegral⟩
  · rw [hgrid]
    exact hdiv
  · simpa only [hgrid] using hcoords
  · exact fun i j => (rationalLogHeight_le_of_height (hdirection i j) hheight).trans hQS
  · exact fun i => (rationalLogHeight_le_of_height (hfreq i) hheight).trans hQS

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealCoefficientKernel
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem coefficientFourSpace_eq_sup (d : Fin (s + 1)) :
    D.coefficientFourSpace d = D.spaces d ⊔
      Submodule.pi Set.univ (fun _ : Fin 4 => W.rank.filtration.layer d.val 2) := by
  let F := W.rank.filtration
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    change F.fourHorizontalMap d.val w ∈ F.horizontalImageOfSubmodule (D.spaces d) d.val at hw
    obtain ⟨z, hz, he⟩ := hw
    apply Submodule.mem_sup.mpr
    refine ⟨z.val, hz, w.val - z.val, ?_, by abel⟩
    apply Submodule.mem_pi.mpr
    intro k _
    exact (F.higherHorizontalMk_eq d.val _ _).mp (congrFun he.symm k)
  · intro hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    have hx' := D.spaces_le_fourHorizontalLayer d hx
    have hy' : y ∈ F.fourHorizontalLayer d.val := by
      apply (F.mem_fourHorizontalLayer d.val y).mpr
      intro k
      exact F.lex_antitone (Or.inr ⟨rfl, by omega⟩) ((Submodule.mem_pi.mp hy) k (Set.mem_univ k))
    let z : F.fourHorizontalLayer d.val := ⟨x, hx'⟩
    let w : F.fourHorizontalLayer d.val := ⟨x + y, (F.fourHorizontalLayer d.val).add_mem hx' hy'⟩
    apply (D.mem_coefficientFourSpace d w).mpr
    change F.fourHorizontalMap d.val w ∈ F.horizontalImageOfSubmodule (D.spaces d) d.val
    refine ⟨z, hx, ?_⟩
    funext k
    apply (F.higherHorizontalMk_eq d.val _ _).mpr
    change x k - (x k + y k) ∈ F.layer d.val 2
    simpa only [sub_add_cancel_left] using
      (F.layer d.val 2).neg_mem ((Submodule.mem_pi.mp hy) k (Set.mem_univ k))

theorem spaces_le_coefficientFourSpace (d : Fin (s + 1)) :
    D.spaces d ≤ D.coefficientFourSpace d := by
  rw [D.coefficientFourSpace_eq_sup]
  exact le_sup_left

theorem fourKernel_le_coefficientFourSpace (d : Fin (s + 1)) :
    Submodule.pi Set.univ (fun _ : Fin 4 => W.rank.filtration.layer d.val 2) ≤
      D.coefficientFourSpace d := by
  rw [D.coefficientFourSpace_eq_sup]
  exact le_sup_right

theorem coefficientFourSpace_add_kernel_iff (d : Fin (s + 1))
    (v z : Fin 4 → W.L) (hz : ∀ k, z k ∈ W.rank.filtration.layer d.val 2) :
    v + z ∈ D.coefficientFourSpace d ↔ v ∈ D.coefficientFourSpace d := by
  have hz' := D.fourKernel_le_coefficientFourSpace d
    (Submodule.mem_pi.mpr (fun k _ => hz k))
  exact Submodule.add_mem_iff_left _ hz'

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem real_fourKernel_le_coefficientFourSpace (d : Fin (s + 1))
    (v : Fin 4 → ℝ ⊗[ℚ] W.L)
    (hv : ∀ k, v k ∈ (W.rank.filtration.layer d.val 2).baseChange ℝ) :
    v ∈ D.realCoefficientFourSpace d := by
  let e := TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)
  have hbase : e.symm v ∈
      (Submodule.pi Set.univ (fun _ : Fin 4 => W.rank.filtration.layer d.val 2)).baseChange ℝ := by
    apply (mem_realified_four_product_iff _ _).mpr
    intro k
    change e (e.symm v) k ∈ _
    rw [e.apply_symm_apply]
    exact hv k
  exact ⟨e.symm v, Submodule.baseChange_mono ℝ (D.fourKernel_le_coefficientFourSpace d) hbase,
    e.apply_symm_apply v⟩

theorem realCoefficientFourSpace_add_kernel_iff (d : Fin (s + 1))
    (v z : Fin 4 → ℝ ⊗[ℚ] W.L)
    (hz : ∀ k, z k ∈ (W.rank.filtration.layer d.val 2).baseChange ℝ) :
    v + z ∈ D.realCoefficientFourSpace d ↔ v ∈ D.realCoefficientFourSpace d :=
  Submodule.add_mem_iff_left _ (D.real_fourKernel_le_coefficientFourSpace d z hz)

theorem realCoefficientFourSpace_congr_mod_kernel (d : Fin (s + 1))
    (v z : Fin 4 → ℝ ⊗[ℚ] W.L)
    (hz : ∀ k, v k - z k ∈ (W.rank.filtration.layer d.val 2).baseChange ℝ) :
    v ∈ D.realCoefficientFourSpace d ↔ z ∈ D.realCoefficientFourSpace d := by
  have h := D.real_fourKernel_le_coefficientFourSpace d (v - z) hz
  constructor
  · intro hv
    simpa only [sub_sub_cancel] using (D.realCoefficientFourSpace d).sub_mem hv h
  · intro hz
    simpa only [sub_add_cancel] using (D.realCoefficientFourSpace d).add_mem h hz

theorem realCoefficientFourSpace_log_product_correction_iff
    {κ : Type*} (hs : 1 ≤ s) (c : Basis κ ℚ W.L) (τ : κ → ℕ)
    (hG : ∀ j, W.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (d : Fin (s + 1)) (α : Unit →₀ ℕ) (hα : Finsupp.weight (fun _ : Unit => 1) α = d.val)
    (g h : Fin 4 → W.rank.filtration.associatedDegree.realification.PolynomialOrbit
      (fun _ : Unit => 1)) (E Q : Fin 4 → ℝ ⊗[ℚ] W.L) :
    (fun k => coefficients ((g k) * (h k)).log α) - E - Q ∈ D.realCoefficientFourSpace d ↔
      (fun k => coefficients (g k).log α + coefficients (h k).log α) - E - Q ∈
        D.realCoefficientFourSpace d := by
  apply D.realCoefficientFourSpace_congr_mod_kernel d
  intro k
  change (coefficients ((g k) * (h k)).log α - E k - Q k) -
    (coefficients (g k).log α + coefficients (h k).log α - E k - Q k) ∈ _
  have heq : (coefficients ((g k) * (h k)).log α - E k - Q k) -
      (coefficients (g k).log α + coefficients (h k).log α - E k - Q k) =
      coefficients ((g k) * (h k)).log α -
        (coefficients (g k).log α + coefficients (h k).log α) := by abel
  rw [heq]
  simpa only [hα] using W.rank.filtration.polynomialOrbit_log_mul_mod_rank_two hs c τ hG
    (fun _ : Unit => 1) α (g k) (h k)

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MarkedDirectionLatticeScale
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

theorem direction_lattice_scale_bound (d t B H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p)
    (hB : (B : ℝ) ≤ Real.exp p) (hH : (H : ℝ) ≤ Real.exp p) :
    ((B * H ^ (d * t) : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
  rw [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ Real.exp p * (Real.exp p) ^ (d * t) :=
      mul_le_mul hB (pow_le_pow_left₀ (Nat.cast_nonneg _) hH _) (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (p + (d * t : ℕ) * p) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hdt : (d : ℝ) * t ≤ p * p :=
        mul_le_mul hd ht (Nat.cast_nonneg _) hp
      have hmul := mul_le_mul_of_nonneg_right hdt hp
      push_cast
      nlinarith only [hp, hmul, sq_nonneg p]

namespace RationalFilteredNilmanifold

variable {L V : Type*} [LieRing L] [LieAlgebra ℚ L] [AddCommGroup V] [Module ℚ V]
  {s d t : ℕ} (E : RationalFilteredNilmanifold L s d) (e : Basis (Fin t) ℚ V)
  (φ : V →ₗ[ℚ] L)

theorem exists_direction_lattice_scale {H : ℕ}
    (hφ : ∀ i j, RationalHeightLE (E.basis.repr (φ (e i)) j) H) :
    ∃ m : ℕ, 0 < m ∧ m ≤ E.grid * H ^ (d * t) ∧
      ∀ x : V, IntegralVector (e.equivFun x) →
        (⟨(m : ℚ) • φ x⟩ : E.filtration.Group) ∈ E.lattice := by
  classical
  let A := LinearMap.toMatrix e E.basis φ
  let m := E.grid * matrixDenominator A
  have hA : ∀ j i, RationalHeightLE (A j i) H := by
    intro j i
    simpa only [A, LinearMap.toMatrix_apply] using hφ i j
  have hm : m ≤ E.grid * H ^ (d * t) := by
    exact Nat.mul_le_mul_left _ (by simpa only [Fintype.card_fin] using matrixDenominator_le A hA)
  refine ⟨m, Nat.mul_pos E.grid_pos (matrixDenominator_pos A), hm, ?_⟩
  intro x hx
  apply (bchSubgroupCoordinates_repr E.basis E.lattice _).mp
  apply E.inner_grid
  have he : A *ᵥ e.equivFun x = E.basis.equivFun (φ x) :=
    LinearMap.toMatrix_mulVec_repr e E.basis φ x
  have hint := integralVector_denominator_mulVec A (e.equivFun x) hx
  rw [he] at hint
  obtain ⟨z, hz⟩ := hint
  refine ⟨z, ?_⟩
  change E.basis.equivFun ((m : ℚ) • φ x) = _
  calc
    _ = (E.grid : ℚ) • ((matrixDenominator A : ℚ) • E.basis.equivFun (φ x)) := by
      simp only [m, Nat.cast_mul, map_smul, mul_smul]
    _ = _ := congrArg (fun v : Fin d → ℚ => (E.grid : ℚ) • v) (funext hz)

theorem exists_direction_lattice_scale_with_budget {H : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p)
    (hgrid : (E.grid : ℝ) ≤ Real.exp p) (hH : (H : ℝ) ≤ Real.exp p)
    (hφ : ∀ i j, RationalHeightLE (E.basis.repr (φ (e i)) j) H) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
      ∀ x : V, IntegralVector (e.equivFun x) →
        (⟨(m : ℚ) • φ x⟩ : E.filtration.Group) ∈ E.lattice := by
  obtain ⟨m, hm, hmb, hmem⟩ := E.exists_direction_lattice_scale e φ hφ
  exact ⟨m, hm, (Nat.cast_le.mpr hmb).trans
    (direction_lattice_scale_bound d t E.grid H hp hd ht hgrid hH), hmem⟩

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r k d : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (t : ℕ) (E : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) k d)

theorem exists_marked_direction_lattice_scale {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p) (hgrid : (E.grid : ℝ) ≤ Real.exp p)
    (hdir : ∀ i j, rationalLogHeight
      (E.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 3) ^ 3) ∧
      ∀ a : Fin t → ℤ,
        (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
          E.filtration.Group) ∈ E.lattice := by
  have hp1 : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨m, hm, hmb, hmem⟩ := E.exists_direction_lattice_scale_with_budget (RationalTorus.basis t)
    (markedQuotientDirectionLinear F v w marked t)
    (p := p + 1) (hp.trans hp1) (hd.trans hp1) (ht.trans hp1)
    (hgrid.trans (Real.exp_le_exp.mpr hp1)) (ceil_exp_le_exp_add_one hp)
    (fun i j => rationalHeightLE_ceil_exp (hdir i j))
  refine ⟨m, hm, ?_, ?_⟩
  · simpa only [add_assoc, show (1 : ℝ) + 2 = 3 by norm_num] using hmb
  · intro a
    exact hmem (fun i => (a i : ℚ))
      ⟨a, fun i => congrFun (RationalTorus.basis_equivFun t (fun j => (a j : ℚ))) i⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CommonAffineOrbitEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators TensorProduct

namespace VectorPolynomial

variable {σ L : Type*} [AddCommGroup L] [Module ℚ L]

noncomputable def monomialLinearMap (α : σ →₀ ℕ) : L →ₗ[ℚ] VectorPolynomial σ ℚ L where
  toFun := monomial α
  map_add' x y := by simp only [monomial, TensorProduct.tmul_add]
  map_smul' a x := by
    change monomial α (a • x) = a • monomial α x
    simp only [monomial, TensorProduct.tmul_smul]

theorem realMonomial_eval (α : σ →₀ ℕ) (x : ℝ ⊗[ℚ] L) (a : σ → ℚ) :
    (eval a).baseChange ℝ ((monomialLinearMap α).baseChange ℝ x) =
      (α.prod (fun i n => a i ^ n)) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] eval a (monomial α x) = (α.prod (fun i n => a i ^ n)) • (r ⊗ₜ[ℚ] x)
    rw [eval_monomial, TensorProduct.tmul_smul]
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

noncomputable def realAffinePolynomial [Fintype σ] (x : ℝ ⊗[ℚ] L) (y : σ → ℝ ⊗[ℚ] L) :
    ℝ ⊗[ℚ] VectorPolynomial σ ℚ L :=
  (monomialLinearMap (0 : σ →₀ ℕ)).baseChange ℝ x +
    ∑ i, (monomialLinearMap (Finsupp.single i 1)).baseChange ℝ (y i)

theorem realAffinePolynomial_eval [Fintype σ] (x : ℝ ⊗[ℚ] L) (y : σ → ℝ ⊗[ℚ] L) (a : σ → ℚ) :
    (eval a).baseChange ℝ (realAffinePolynomial x y) = x + ∑ i, a i • y i := by
  classical
  simp only [realAffinePolynomial, map_add, map_sum, realMonomial_eval,
    Finsupp.prod_zero_index, one_smul, Finsupp.prod_single_index, pow_one, pow_zero]

end VectorPolynomial

variable {I σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem realMonomial_mem_markedPolynomialLayer
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (d k l : ℕ) (α : σ →₀ ℕ)
    {x : ℝ ⊗[ℚ] L}
    (hx : x ∈ (markedLieSpan v w marked d (k + Finsupp.weight (fun _ : σ => 1) α) l).baseChange ℝ) :
    (monomialLinearMap α).baseChange ℝ x ∈
      (markedPolynomialLayer v w marked d k l).baseChange ℝ := by
  have hmap : (markedLieSpan v w marked d (k + Finsupp.weight (fun _ : σ => 1) α) l).map
      (monomialLinearMap α) ≤ markedPolynomialLayer v w marked d k l := by
    rintro z ⟨y, hy, rfl⟩
    exact monomial_mem_markedPolynomialLayer v w marked d k l α hy
  have h := Submodule.baseChange_mono ℝ hmap
  rw [realification_map] at h
  exact h ⟨x, hx, rfl⟩

theorem realAffinePolynomial_mem_marked [Fintype σ]
    (v : I → L) (w : I → ℕ) (marked : I → Bool) {d k l : ℕ}
    {x : ℝ ⊗[ℚ] L} {y : σ → ℝ ⊗[ℚ] L}
    (hx : x ∈ (markedLieSpan v w marked d k l).baseChange ℝ)
    (hy : ∀ i, y i ∈ (markedLieSpan v w marked d (k + 1) l).baseChange ℝ) :
    realAffinePolynomial x y ∈ (markedPolynomialLayer v w marked d k l).baseChange ℝ := by
  apply Submodule.add_mem
  · apply realMonomial_mem_markedPolynomialLayer v w marked d k l 0
    simpa only [map_zero, Nat.add_zero] using hx
  · apply Submodule.sum_mem
    intro i _
    apply realMonomial_mem_markedPolynomialLayer v w marked d k l (Finsupp.single i 1)
    simpa only [Finsupp.weight_single, one_smul] using hy i

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

noncomputable def correlationExponent (h n : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 h + Finsupp.single 1 n

@[simp] theorem correlationExponent_apply (h n : ℕ) (i : Fin 2) :
    correlationExponent h n i = correlationInput h n i := by
  fin_cases i
  · change correlationExponent h n 0 = h
    simp [correlationExponent]
  · change correlationExponent h n 1 = n
    simp [correlationExponent]

theorem eval_correlation_monomial {L : Type*} [AddCommGroup L] [Module ℚ L]
    (h n : ℕ) (v : L) (x : Fin 2 → ℚ) :
    eval x (monomial (correlationExponent h n) v) = (x 0 ^ h * x 1 ^ n) • v := by
  classical
  rw [eval_monomial]
  simp [correlationExponent, Finsupp.prod_add_index, pow_add]

noncomputable def affineMixedLog {L : Type*} [AddCommGroup L] [Module ℚ L]
    {m : ℕ} (c d : Fin m → L) : VectorPolynomial (Fin 2) ℚ L :=
  ∑ j, (monomial (correlationExponent 0 (j.val + 1)) (c j) +
    monomial (correlationExponent 1 (j.val + 1)) (d j))

theorem affineMixedLog_eval {L : Type*} [AddCommGroup L] [Module ℚ L]
    {m : ℕ} (c d : Fin m → L) (x : Fin 2 → ℚ) :
    eval x (affineMixedLog c d) =
      ∑ j, x 1 ^ (j.val + 1) • (c j + x 0 • d j) := by
  simp only [affineMixedLog, map_sum, map_add, eval_correlation_monomial,
    pow_zero, one_mul, pow_one, smul_add, smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (x 0)]

namespace MultidegreeLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m : ℕ} {bound : Fin 2 → ℕ}
  (F : MultidegreeLieFiltration (Fin 2) L s bound)
  (c d : Fin m → L)
  (hc : ∀ j, c j ∈ F.layer (correlationInput 0 (j.val + 1)))
  (hd : ∀ j, d j ∈ F.layer (correlationInput 1 (j.val + 1)))

include hc hd in
theorem affineMixedLog_adapted : F.Adapted (affineMixedLog c d) := by
  apply F.adaptedSubmodule.sum_mem
  intro j _
  apply F.adaptedSubmodule.add_mem
  · apply F.monomial_mem_adaptedSubmodule
    simpa only [correlationExponent_apply] using hc j
  · apply F.monomial_mem_adaptedSubmodule
    simpa only [correlationExponent_apply] using hd j

noncomputable def affineMixedOrbit : F.PolynomialOrbit :=
  F.polynomialOrbitOfLog (affineMixedLog c d) (F.affineMixedLog_adapted c d hc hd)

theorem affineMixedOrbit_eval (x : Fin 2 → ℤ) :
    (F.polynomialOrbitEval x (F.affineMixedOrbit c d hc hd)).coord =
      ∑ j, (x 1 : ℚ) ^ (j.val + 1) • (c j + (x 0 : ℚ) • d j) :=
  affineMixedLog_eval c d _

theorem affineMixedOrbit_at_zero (h : ℤ) :
    F.polynomialOrbitEval (correlationInput h 0) (F.affineMixedOrbit c d hc hd) = 1 := by
  apply NilpotentLieBCHGroup.ext
  rw [F.affineMixedOrbit_eval]
  have hz : correlationInput h (0 : ℤ) 1 = 0 := rfl
  rw [hz]
  simp

theorem affineMixedOrbit_normalized :
    F.polynomialOrbitEval 0 (F.affineMixedOrbit c d hc hd) = 1 := by
  have hz : correlationInput (0 : ℤ) 0 = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [← hz]
  exact F.affineMixedOrbit_at_zero c d hc hd 0

end MultidegreeLieFiltration

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)

theorem markedShiftLayerPolynomialMap_mem (t d k l : ℕ)
    (p : markedPolynomialLayer (σ := Fin t) v w marked d k l) :
    markedShiftLayerPolynomialMap F v w marked hw hv t d k l p ∈
      markedShiftBiLayer F v w marked t k d := by
  refine ⟨?_, fun _ => rfl⟩
  exact markedPolynomialLayer_antitone v w marked le_rfl le_rfl (Nat.zero_le l) p.property

theorem markedShiftLayerPolynomialMap_quotient_mem (t d k l : ℕ)
    (p : markedPolynomialLayer (σ := Fin t) v w marked d k l) :
    lieQuotientMap (markedShiftSecondIdeal F v w marked t)
      (markedShiftLayerPolynomialMap F v w marked hw hv t d k l p) ∈
        (markedShiftMultidegree F v w marked hw hv t).layer (correlationInput k d) := by
  refine ⟨_, ?_, rfl⟩
  exact markedShiftLayerPolynomialMap_mem F v w marked hw hv t d k l p

noncomputable def markedAffineShiftCoefficient (t d k l : ℕ) (x : L) (y : Fin t → L)
    (hx : x ∈ markedLieSpan v w marked d k l)
    (hy : ∀ i, y i ∈ markedLieSpan v w marked d (k + 1) l) :
    markedShiftSubalgebra F v w marked t :=
  markedShiftLayerPolynomialMap F v w marked hw hv t d k l
    ⟨markedAffinePolynomial x y, markedAffinePolynomial_mem v w marked hx hy⟩

noncomputable def markedDirectionalShiftCoefficient (t d k l : ℕ) (u : Fin t → ℚ) (y : Fin t → L)
    (hy : ∀ i, y i ∈ markedLieSpan v w marked d k l) :
    markedShiftSubalgebra F v w marked t :=
  markedShiftLayerPolynomialMap F v w marked hw hv t d k l
    ⟨monomial 0 (∑ i, u i • y i), markedPolynomialLayer_constant v w marked
      ((markedLieSpan v w marked d k l).sum_mem
        (fun i _ => (markedLieSpan v w marked d k l).smul_mem (u i) (hy i)))⟩

theorem markedAffineShiftCoefficient_quotient_mem (t d k l : ℕ) (x : L) (y : Fin t → L)
    (hx : x ∈ markedLieSpan v w marked d k l)
    (hy : ∀ i, y i ∈ markedLieSpan v w marked d (k + 1) l) :
    lieQuotientMap (markedShiftSecondIdeal F v w marked t)
      (markedAffineShiftCoefficient F v w marked hw hv t d k l x y hx hy) ∈
        (markedShiftMultidegree F v w marked hw hv t).layer (correlationInput k d) :=
  markedShiftLayerPolynomialMap_quotient_mem F v w marked hw hv t d k l _

theorem markedDirectionalShiftCoefficient_quotient_mem (t d k l : ℕ)
    (u : Fin t → ℚ) (y : Fin t → L)
    (hy : ∀ i, y i ∈ markedLieSpan v w marked d k l) :
    lieQuotientMap (markedShiftSecondIdeal F v w marked t)
      (markedDirectionalShiftCoefficient F v w marked hw hv t d k l u y hy) ∈
        (markedShiftMultidegree F v w marked hw hv t).layer (correlationInput k d) :=
  markedShiftLayerPolynomialMap_quotient_mem F v w marked hw hv t d k l _

theorem markedAffineShiftCoefficient_eval (t d k l : ℕ) (x : L) (y : Fin t → L)
    (hx : x ∈ markedLieSpan v w marked d k l)
    (hy : ∀ i, y i ∈ markedLieSpan v w marked d (k + 1) l) (a : Fin t → ℚ) :
    markedShiftEval F v w marked t a (markedAffineShiftCoefficient F v w marked hw hv t d k l x y hx hy) =
      x + ∑ i, a i • y i := markedAffinePolynomial_eval x y a

theorem markedDirectionalShiftCoefficient_eval (t d k l : ℕ) (u : Fin t → ℚ) (y : Fin t → L)
    (hy : ∀ i, y i ∈ markedLieSpan v w marked d k l) (a : Fin t → ℚ) :
    markedShiftEval F v w marked t a
      (markedDirectionalShiftCoefficient F v w marked hw hv t d k l u y hy) = ∑ i, u i • y i := by
  change eval a (monomial 0 (∑ i, u i • y i)) = _
  rw [eval_monomial, Finsupp.prod_zero_index, one_smul]

theorem markedAffineShiftCoefficient_shift_eval (t d k l : ℕ)
    (x : L) (y : Fin t → L) (hx : x ∈ markedLieSpan v w marked d k l)
    (hy : ∀ i, y i ∈ markedLieSpan v w marked d (k + 1) l)
    (a u : Fin t → ℚ) (h : ℚ) :
    markedShiftEval F v w marked t a
      (markedAffineShiftCoefficient F v w marked hw hv t d k l x y hx hy +
        h • markedDirectionalShiftCoefficient F v w marked hw hv t d (k + 1) l u y hy) =
      x + ∑ i, (a i + h * u i) • y i := by
  rw [map_add, map_smul, markedAffineShiftCoefficient_eval, markedDirectionalShiftCoefficient_eval]
  simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, add_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  (t l : ℕ) (x : Fin s → L) (y : Fin s → Fin t → L)
  (hx : ∀ j, x j ∈ markedLieSpan v w marked (j.val + 1) 0 l)
  (hy : ∀ j i, y j i ∈ markedLieSpan v w marked (j.val + 1) 1 l)
  (u : Fin t → ℚ)

noncomputable def markedAffineBaseCoefficient (j : Fin s) : markedShiftSubalgebra F v w marked t :=
  markedAffineShiftCoefficient F v w marked hw hv t (j.val + 1) 0 l (x j) (y j) (hx j) (hy j)

noncomputable def markedAffineSlopeCoefficient (j : Fin s) : markedShiftSubalgebra F v w marked t :=
  markedDirectionalShiftCoefficient F v w marked hw hv t (j.val + 1) 1 l u (y j) (hy j)

noncomputable def markedAffineMixedLift (h n : ℚ) : markedShiftSubalgebra F v w marked t :=
  ∑ j, n ^ (j.val + 1) • (markedAffineBaseCoefficient F v w marked hw hv t l x y hx hy j +
    h • markedAffineSlopeCoefficient F v w marked hw hv t l y hy u j)

theorem markedAffineMixedLift_eval (a : Fin t → ℚ) (h n : ℚ) :
    markedShiftEval F v w marked t a (markedAffineMixedLift F v w marked hw hv t l x y hx hy u h n) =
      ∑ j, n ^ (j.val + 1) • (x j + ∑ i, (a i + h * u i) • y j i) := by
  simp only [markedAffineMixedLift, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact markedAffineShiftCoefficient_shift_eval F v w marked hw hv
    t (j.val + 1) 0 l (x j) (y j) (hx j) (hy j) a u h

noncomputable def markedAffineMixedOrbit :
    (markedShiftMultidegree F v w marked hw hv t).PolynomialOrbit :=
  (markedShiftMultidegree F v w marked hw hv t).affineMixedOrbit
    (fun j => lieQuotientMap (markedShiftSecondIdeal F v w marked t)
      (markedAffineBaseCoefficient F v w marked hw hv t l x y hx hy j))
    (fun j => lieQuotientMap (markedShiftSecondIdeal F v w marked t)
      (markedAffineSlopeCoefficient F v w marked hw hv t l y hy u j))
    (fun j => markedAffineShiftCoefficient_quotient_mem F v w marked hw hv
      t (j.val + 1) 0 l (x j) (y j) (hx j) (hy j))
    (fun j => markedDirectionalShiftCoefficient_quotient_mem F v w marked hw hv
      t (j.val + 1) 1 l u (y j) (hy j))

theorem markedAffineMixedOrbit_eval (h n : ℤ) :
    ((markedShiftMultidegree F v w marked hw hv t).polynomialOrbitEval (correlationInput h n)
      (markedAffineMixedOrbit F v w marked hw hv t l x y hx hy u)).coord =
        lieQuotientMap (markedShiftSecondIdeal F v w marked t)
          (markedAffineMixedLift F v w marked hw hv t l x y hx hy u (h : ℚ) (n : ℚ)) := by
  calc
    _ = ∑ j, (n : ℚ) ^ (j.val + 1) •
        (lieQuotientMap (markedShiftSecondIdeal F v w marked t)
          (markedAffineBaseCoefficient F v w marked hw hv t l x y hx hy j) +
        (h : ℚ) • lieQuotientMap (markedShiftSecondIdeal F v w marked t)
          (markedAffineSlopeCoefficient F v w marked hw hv t l y hy u j)) :=
      MultidegreeLieFiltration.affineMixedOrbit_eval _ _ _ _ _ (correlationInput h n)
    _ = _ := by simp only [markedAffineMixedLift, map_sum, map_smul, map_add]

theorem markedAffineMixedOrbit_at_zero (h : ℤ) :
    (markedShiftMultidegree F v w marked hw hv t).polynomialOrbitEval (correlationInput h 0)
      (markedAffineMixedOrbit F v w marked hw hv t l x y hx hy u) = 1 :=
  MultidegreeLieFiltration.affineMixedOrbit_at_zero _ _ _ _ _ h

theorem markedAffineMixedOrbit_normalized :
    (markedShiftMultidegree F v w marked hw hv t).polynomialOrbitEval 0
      (markedAffineMixedOrbit F v w marked hw hv t l x y hx hy u) = 1 :=
  MultidegreeLieFiltration.affineMixedOrbit_normalized _ _ _ _ _

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)

noncomputable def realMarkedPolynomialLift (t d k l : ℕ) :
    (markedPolynomialLayer (σ := Fin t) v w marked d k l).baseChange ℝ →ₗ[ℝ]
      ℝ ⊗[ℚ] (markedShiftSubalgebra F v w marked t) :=
  ((markedShiftLayerPolynomialMap F v w marked hw hv t d k l).baseChange ℝ).comp
    (realificationSubmoduleEquiv (markedPolynomialLayer (σ := Fin t) v w marked d k l)).symm.toLinearMap

theorem realMarkedPolynomialLift_mem (t d k l : ℕ)
    (p : (markedPolynomialLayer (σ := Fin t) v w marked d k l).baseChange ℝ) :
    realMarkedPolynomialLift F v w marked hw hv t d k l p ∈
      (markedShiftBiLayer F v w marked t k d).baseChange ℝ := by
  obtain ⟨z, rfl⟩ := (realificationSubmoduleEquiv _).surjective p
  change (markedShiftLayerPolynomialMap F v w marked hw hv t d k l).baseChange ℝ
    ((realificationSubmoduleEquiv _).symm (realificationSubmoduleEquiv _ z)) ∈ _
  rw [LinearEquiv.symm_apply_apply]
  induction z using TensorProduct.inductionOn with
  | tmul a z =>
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem a
      (markedShiftLayerPolynomialMap_mem F v w marked hw hv t d k l z)
  | add z z' hz hz' => simpa only [map_add] using Submodule.add_mem _ hz hz'

theorem realMarkedPolynomialLift_eval (t d k l : ℕ)
    (p : (markedPolynomialLayer (σ := Fin t) v w marked d k l).baseChange ℝ) (a : Fin t → ℚ) :
    (markedShiftEval F v w marked t a).baseChange ℝ
      (realMarkedPolynomialLift F v w marked hw hv t d k l p) =
        (eval a).baseChange ℝ p.val := by
  obtain ⟨z, rfl⟩ := (realificationSubmoduleEquiv _).surjective p
  change (markedShiftEval F v w marked t a).baseChange ℝ
    ((markedShiftLayerPolynomialMap F v w marked hw hv t d k l).baseChange ℝ
      ((realificationSubmoduleEquiv _).symm (realificationSubmoduleEquiv _ z))) = _
  rw [LinearEquiv.symm_apply_apply]
  rw [realificationSubmoduleEquiv_coe]
  induction z using TensorProduct.inductionOn with
  | tmul a z => rfl
  | add z z' hz hz' => simp only [map_add, hz, hz']

noncomputable def realMarkedQuotientCoefficient (t d k l : ℕ) :
    (markedPolynomialLayer (σ := Fin t) v w marked d k l).baseChange ℝ →ₗ[ℝ]
      ℝ ⊗[ℚ] (MarkedShiftQuotient F v w marked t) :=
  ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ).comp
    (realMarkedPolynomialLift F v w marked hw hv t d k l)

theorem realMarkedPolynomialLift_quotient_mem (t d k l : ℕ)
    (p : (markedPolynomialLayer (σ := Fin t) v w marked d k l).baseChange ℝ) :
    realMarkedQuotientCoefficient F v w marked hw hv t d k l p ∈
        (markedShiftMultidegree F v w marked hw hv t).realification.layer (correlationInput k d) := by
  change _ ∈ ((markedShiftBiLayer F v w marked t k d).map
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap).baseChange ℝ
  rw [realification_map]
  exact ⟨_, realMarkedPolynomialLift_mem F v w marked hw hv t d k l p, rfl⟩

variable (t l : ℕ)
  (c : ∀ j : Fin s, (markedPolynomialLayer (σ := Fin t) v w marked (j.val + 1) 0 l).baseChange ℝ)
  (d : ∀ j : Fin s, (markedPolynomialLayer (σ := Fin t) v w marked (j.val + 1) 1 l).baseChange ℝ)

noncomputable def realMarkedAffineMixedOrbit :
    (markedShiftMultidegree F v w marked hw hv t).realification.PolynomialOrbit :=
  (markedShiftMultidegree F v w marked hw hv t).realification.affineMixedOrbit
    (fun j => realMarkedQuotientCoefficient F v w marked hw hv t (j.val + 1) 0 l (c j))
    (fun j => realMarkedQuotientCoefficient F v w marked hw hv t (j.val + 1) 1 l (d j))
    (fun j => realMarkedPolynomialLift_quotient_mem F v w marked hw hv t (j.val + 1) 0 l (c j))
    (fun j => realMarkedPolynomialLift_quotient_mem F v w marked hw hv t (j.val + 1) 1 l (d j))

theorem realMarkedAffineMixedOrbit_eval (h n : ℤ) :
    ((markedShiftMultidegree F v w marked hw hv t).realification.polynomialOrbitEval
      (correlationInput h n) (realMarkedAffineMixedOrbit F v w marked hw hv t l c d)).coord =
        ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
          (realMarkedQuotientCoefficient F v w marked hw hv t (j.val + 1) 0 l (c j) +
          (h : ℚ) • realMarkedQuotientCoefficient F v w marked hw hv t (j.val + 1) 1 l (d j)) :=
  MultidegreeLieFiltration.affineMixedOrbit_eval _ _ _ _ _ (correlationInput h n)

theorem realMarkedAffineMixedOrbit_at_zero (h : ℤ) :
    (markedShiftMultidegree F v w marked hw hv t).realification.polynomialOrbitEval
      (correlationInput h 0) (realMarkedAffineMixedOrbit F v w marked hw hv t l c d) = 1 :=
  MultidegreeLieFiltration.affineMixedOrbit_at_zero _ _ _ _ _ h

theorem realMarkedAffineMixedOrbit_normalized :
    (markedShiftMultidegree F v w marked hw hv t).realification.polynomialOrbitEval 0
      (realMarkedAffineMixedOrbit F v w marked hw hv t l c d) = 1 :=
  MultidegreeLieFiltration.affineMixedOrbit_normalized _ _ _ _ _

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ) (u : Fin t → ℝ)

noncomputable def realAffineMarkedBase (j : Fin s) :
    (D.dependentPolynomialLayer (σ := Fin t) (j.val + 1) 0 1).baseChange ℝ :=
  ⟨realAffinePolynomial (x j).val (fun i => (y j i).val),
    realAffinePolynomial_mem_marked D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
      (Submodule.baseChange_mono ℝ (D.coefficientFreeSpan_le_dependentWordLayer j) (x j).property)
      (fun i => Submodule.baseChange_mono ℝ (D.dependentFreeSpan_le_dependentWordLayer j) (y j i).property)⟩

noncomputable def realAffineMarkedSlope (j : Fin s) :
    (D.dependentPolynomialLayer (σ := Fin t) (j.val + 1) 1 1).baseChange ℝ := by
  let z := ∑ i, u i • (y j i).val
  refine ⟨(monomialLinearMap (0 : Fin t →₀ ℕ)).baseChange ℝ z, ?_⟩
  apply realMonomial_mem_markedPolynomialLayer
  simp only [map_zero, Nat.add_zero]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.baseChange_mono ℝ (D.dependentFreeSpan_le_dependentWordLayer j) (y j i).property

theorem realAffineMarkedBase_eval (j : Fin s) (a : Fin t → ℚ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t a).baseChange ℝ
        (realMarkedPolynomialLift D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
          D.coefficientFreeGenerator_mem_layer t (j.val + 1) 0 1 (D.realAffineMarkedBase t x y j)) =
            (x j).val + ∑ i, a i • (y j i).val := by
  exact (realMarkedPolynomialLift_eval D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t (j.val + 1) 0 1 (D.realAffineMarkedBase t x y j) a).trans
      (realAffinePolynomial_eval (x j).val (fun i => (y j i).val) a)

theorem realAffineMarkedSlope_eval (j : Fin s) (a : Fin t → ℚ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t a).baseChange ℝ
        (realMarkedPolynomialLift D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
          D.coefficientFreeGenerator_mem_layer t (j.val + 1) 1 1 (D.realAffineMarkedSlope t y u j)) =
            ∑ i, u i • (y j i).val := by
  apply (realMarkedPolynomialLift_eval D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t (j.val + 1) 1 1 (D.realAffineMarkedSlope t y u j) a).trans
  change (eval a).baseChange ℝ ((monomialLinearMap 0).baseChange ℝ (∑ i, u i • (y j i).val)) = _
  rw [realMonomial_eval, Finsupp.prod_zero_index, one_smul]

noncomputable def commonAffineMarkedOrbit : (D.markedQuotientMultidegree t).realification.PolynomialOrbit :=
  realMarkedAffineMixedOrbit D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t 1 (D.realAffineMarkedBase t x y) (D.realAffineMarkedSlope t y u)

theorem commonAffineMarkedOrbit_at_zero (h : ℤ) :
    (D.markedQuotientMultidegree t).realification.polynomialOrbitEval (correlationInput h 0)
      (D.commonAffineMarkedOrbit t x y u) = 1 :=
  realMarkedAffineMixedOrbit_at_zero _ _ _ _ _ _ _ _ _ _ h

theorem commonAffineMarkedOrbit_normalized :
    (D.markedQuotientMultidegree t).realification.polynomialOrbitEval 0
      (D.commonAffineMarkedOrbit t x y u) = 1 :=
  realMarkedAffineMixedOrbit_normalized _ _ _ _ _ _ _ _ _ _

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ) (u : Fin t → ℝ)

noncomputable def commonAffineMarkedLift (h n : ℤ) :
    ℝ ⊗[ℚ] markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t :=
  ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
    (realMarkedPolynomialLift D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
      D.coefficientFreeGenerator_mem_layer t (j.val + 1) 0 1 (D.realAffineMarkedBase t x y j) +
    (h : ℚ) • realMarkedPolynomialLift D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
      D.coefficientFreeGenerator_mem_layer t (j.val + 1) 1 1 (D.realAffineMarkedSlope t y u j))

theorem commonAffineMarkedOrbit_eval (h n : ℤ) :
    ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval (correlationInput h n)
      (D.commonAffineMarkedOrbit t x y u)).coord =
        (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
            (D.commonAffineMarkedLift t x y u h n) := by
  have he := realMarkedAffineMixedOrbit_eval D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t 1 (D.realAffineMarkedBase t x y) (D.realAffineMarkedSlope t y u) h n
  apply he.trans
  simp only [commonAffineMarkedLift, map_sum, LinearMap.map_smul_of_tower, map_add]
  rfl

theorem commonAffineMarkedLift_eval (a : Fin t → ℚ) (h n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t a).baseChange ℝ
        (D.commonAffineMarkedLift t x y u h n) =
          ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
            ((x j).val + ∑ i, ((a i : ℝ) + (h : ℝ) * u i) • (y j i).val) := by
  simp only [commonAffineMarkedLift, map_sum, LinearMap.map_smul_of_tower, map_add]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra => (n : ℚ) ^ (j.val + 1) • z)
  calc
    _ = ((x j).val + ∑ i, a i • (y j i).val) + (h : ℚ) • (∑ i, u i • (y j i).val) :=
      congrArg₂ (fun z z' : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra => z + (h : ℚ) • z')
        (D.realAffineMarkedBase_eval t x y j a) (D.realAffineMarkedSlope_eval t y u j a)
    _ = _ := by
      simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum,
        ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_intCast, smul_smul, add_assoc]

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CommonMarkedDirectionCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_marked_common_direction_coordinates (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P M : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases M) (t : ℕ) (x : Fin t → ℚ) (l : ℕ),
      0 ≤ M → b ≤ M → (t : ℝ) ≤ M → (∀ i, rationalLogHeight (x i) ≤ M) →
      0 < l → (l : ℝ) ≤ Real.exp M →
      ∃ d : ℕ,
        ∃ E : RationalFilteredNilmanifold
          (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent t) (s + 1) d,
          ∃ T : E.MultidegreeStructure (mixedCorrelationDegree s),
            ∃ ξ : MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
              D.coefficientWeight D.coefficientIsDependent t →ₗ[ℚ] ℚ,
              T.filtration = D.markedQuotientMultidegree t ∧
              T.ComplexityLE ((M + C) ^ C) ∧ l ∣ E.grid ∧
              bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
              (∀ i j, rationalLogHeight
                (E.basis.repr (markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
                  D.coefficientWeight D.coefficientIsDependent t (RationalTorus.basis t i)) j) ≤
                    (M + C) ^ C) ∧
              (∀ i, rationalLogHeight (ξ (E.basis i)) ≤ (M + C) ^ C) ∧
              (∀ z ∈ markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
                  D.coefficientWeight D.coefficientIsDependent t s 1 r,
                ξ (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t) z) =
                  B.freeFrequency D (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t x z)) ∧
              ∀ z : E.filtration.Group, z ∈ E.lattice → ∃ n : ℤ, ξ z.coord = n := by
  obtain ⟨a, _, hsource⟩ := exists_common_marked_source_basis s hs
  obtain ⟨c, _, hmodel⟩ := exists_markedFrequencyModel_budget s
  let Q : Polynomial ℕ := Polynomial.X + (Polynomial.X + Polynomial.C a) ^ a + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P M W out H R D B t x l hM hbM ht hx hl hlM
  let U := (M + a) ^ a
  let V := M + U + 1
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hMV : M ≤ V := by dsimp [V]; linarith only [hU]
  have hUV : U ≤ V := by dsimp [V]; linarith only [hM]
  have hU1V : U + 1 ≤ V := by dsimp [V]; linarith only [hM]
  have hM1V : M + 1 ≤ V := by dsimp [V]; linarith only [hU]
  have hV : 0 ≤ V := hM.trans hMV
  have hbound : markedFrequencyModelBudget s V ≤ (M + C) ^ C := by
    apply (hmodel V hV).trans
    simpa [Q, U, V, Polynomial.eval₂_pow] using hbudget M hM
  obtain ⟨e, ω, hF, hω, hdim, hstructure, hgen, hfreq⟩ := hsource D B hM hbM
  obtain ⟨d, _, E, T, ξ, hTF, hT, hdiv, hcoords, hdirection, hξ, hpreserve, hintegral⟩ :=
    exists_markedShift_direction_model_with_budget D.coefficientFreeFiltration e ω hF hω
      D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
      D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer (one_le_ceil_exp U)
      (fun i j k => rationalHeightLE_ceil_exp (hstructure i j k))
      (fun z i => rationalHeightLE_ceil_exp (hgen z i)) t (B.freeFrequency D)
      (fun i => rationalHeightLE_ceil_exp (hfreq i)) x (one_le_ceil_exp M)
      (fun i => rationalHeightLE_ceil_exp (hx i)) s 1 r (B.markedShift_top_inter_le_ker D t x)
      l hl hV (by simpa only [Fintype.card_fin] using hdim.trans hUV) (ht.trans hMV)
      ((ceil_exp_le_exp_add_one hU).trans (Real.exp_le_exp.mpr hU1V))
      ((ceil_exp_le_exp_add_one hU).trans (Real.exp_le_exp.mpr hU1V))
      ((ceil_exp_le_exp_add_one hM).trans (Real.exp_le_exp.mpr hM1V))
      (hlM.trans (Real.exp_le_exp.mpr hMV))
  exact ⟨d, E, T, ξ, hTF, hT.mono T hbound, hdiv, hcoords,
    (fun i j => (hdirection i j).trans hbound), (fun i => (hξ i).trans hbound), hpreserve, hintegral⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonCoefficientFourAnnihilators
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {R V ι κ : Type*} [Field R] [AddCommGroup V] [Module R V]

noncomputable def fourBasisVectors (D : Submodule R V) (b : Basis κ R D) :
    (Σ _ : Fin 4, κ) → (Fin 4 → V) :=
  (LinearMap.pi (fun k => D.subtype.comp (LinearMap.proj k))) ∘
    Pi.basis (fun _ : Fin 4 => b)

theorem fourBasisVectors_apply (D : Submodule R V) (b : Basis κ R D) (a : Σ _ : Fin 4, κ) :
    fourBasisVectors D b a = LinearMap.single R (fun _ : Fin 4 => V) a.1 (b a.2 : V) := by
  classical
  funext k
  simp only [fourBasisVectors, Function.comp_apply, LinearMap.pi_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, Pi.basis_apply, LinearMap.single_apply]
  by_cases h : k = a.1
  · subst k
    simp only [Pi.single_eq_same]
    rfl
  · simp only [Pi.single_eq_of_ne h]
    rfl

theorem fourBasisVectors_span (D : Submodule R V) (b : Basis κ R D) :
    Submodule.span R (Set.range (fourBasisVectors D b)) =
      Submodule.pi Set.univ (fun _ : Fin 4 => D) := by
  classical
  rw [fourBasisVectors, Set.range_comp, ← Submodule.map_span,
    (Pi.basis (fun _ : Fin 4 => b)).span_eq, Submodule.map_top]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact Submodule.mem_pi.mpr (fun k _ => (y k).property)
  · intro hx
    exact ⟨fun k => ⟨x k, (Submodule.mem_pi.mp hx) k (Set.mem_univ k)⟩, rfl⟩

theorem fourCommonModulo_eq_sup (C D : Submodule R V) (hDC : D ≤ C) :
    fourCommonModulo C D = C.map (fourDiagonalMap (R := R)) ⊔
      Submodule.pi Set.univ (fun _ : Fin 4 => D) := by
  ext v
  constructor
  · intro hv
    obtain ⟨hc, hd⟩ := (mem_fourCommonModulo C D v).mp hv
    apply Submodule.mem_sup.mpr
    exact ⟨fourDiagonalMap (R := R) (v 0), ⟨v 0, hc 0, rfl⟩,
      v - fourDiagonalMap (R := R) (v 0), Submodule.mem_pi.mpr (fun k _ => hd k),
      by abel⟩
  · intro hv
    obtain ⟨_, ⟨x, hx, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    apply (mem_fourCommonModulo C D _).mpr
    refine ⟨fun k => C.add_mem hx (hDC ((Submodule.mem_pi.mp hy) k (Set.mem_univ k))), ?_⟩
    intro k
    change (x + y k) - (x + y 0) ∈ D
    have he : (x + y k) - (x + y 0) = y k - y 0 := by abel
    rw [he]
    exact D.sub_mem ((Submodule.mem_pi.mp hy) k (Set.mem_univ k))
      ((Submodule.mem_pi.mp hy) 0 (Set.mem_univ 0))

theorem fourCommonGenerators_span (C D : Submodule R V) (hDC : D ≤ C)
    (c : Basis ι R C) (b : Basis κ R D) :
    Submodule.span R (Set.range (Sum.elim (fun i => fourDiagonalMap (R := R) (c i : V))
      (fourBasisVectors D b))) = fourCommonModulo C D := by
  rw [span_range_sumElim, fourBasisVectors_span, fourCommonModulo_eq_sup C D hDC]
  congr 1
  change Submodule.span R (Set.range ((fourDiagonalMap (R := R)).comp C.subtype ∘ c)) = _
  rw [Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top,
    LinearMap.range_comp, Submodule.range_subtype]

end Erdos3

end

section

namespace Erdos3

open Module

variable {R V κ : Type*} [Field R] [AddCommGroup V] [Module R V]

def fourBalanceProjection : (Fin 4 → V) →ₗ[R] (Fin 4 → V) :=
  LinearMap.id + (LinearMap.single R (fun _ : Fin 4 => V) 3).comp (fourAlternatingMap (R := R))

theorem fourBalanceProjection_apply (v : Fin 4 → V) :
    fourBalanceProjection (R := R) v = ![v 0, v 1, v 2, v 0 + v 1 - v 2] := by
  ext k
  fin_cases k <;>
    simp [fourBalanceProjection, fourAlternatingMap_apply]

theorem fourBalanceProjection_image (D : Submodule R V) :
    (Submodule.pi Set.univ (fun _ : Fin 4 => D)).map (fourBalanceProjection (R := R)) =
      fourBalancedDependent D := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    have h (k : Fin 4) : v k ∈ D := (Submodule.mem_pi.mp hv) k (Set.mem_univ k)
    apply (mem_fourBalancedDependent D _).mpr
    constructor
    · intro k
      rw [fourBalanceProjection_apply]
      fin_cases k
      · exact h 0
      · exact h 1
      · exact h 2
      · exact D.sub_mem (D.add_mem (h 0) (h 1)) (h 2)
    · rw [fourBalanceProjection_apply]
      dsimp
      abel
  · intro hz
    obtain ⟨hmem, hzero⟩ := (mem_fourBalancedDependent D z).mp hz
    refine ⟨z, Submodule.mem_pi.mpr (fun k _ => hmem k), ?_⟩
    change z + LinearMap.single R (fun _ : Fin 4 => V) 3 (fourAlternatingMap (R := R) z) = z
    rw [fourAlternatingMap_apply, hzero, map_zero, add_zero]

theorem fourBalancedGenerators_span (D : Submodule R V) (b : Basis κ R D) :
    Submodule.span R (Set.range ((fourBalanceProjection (R := R)) ∘ fourBasisVectors D b)) =
      fourBalancedDependent D := by
  rw [Set.range_comp, ← Submodule.map_span, fourBasisVectors_span]
  exact fourBalanceProjection_image D

end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_bounded_four_annihilator
    {V ι κ : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ]
    (e : Basis ι ℚ V) (K : Submodule ℚ (Fin 4 → V)) (v : κ → Fin 4 → V)
    (hspan : Submodule.span ℚ (Set.range v) = K) {p : ℝ} (hp : 0 ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hv : ∀ a k i, rationalLogHeight (e.repr (v a k) i) ≤ p) :
    ∃ m : ℕ, m ≤ 4 * Fintype.card ι ∧ ∃ ℓ : (Fin 4 → V) →ₗ[ℚ] (Fin m → ℚ),
      Function.Surjective ℓ ∧ LinearMap.ker ℓ = K ∧
      ∀ k i j, rationalLogHeight (ℓ (LinearMap.single ℚ (fun _ : Fin 4 => V) k (e i)) j) ≤
        (p + 3) ^ 7 := by
  classical
  let b := Pi.basis (fun _ : Fin 4 => e)
  obtain ⟨H, _, hH, m, hm, f, hf⟩ := exists_submodule_quotient_basis_exp b K v hspan
    (one_le_ceil_exp p) (fun a i => rationalHeightLE_ceil_exp (hv a i.1 i.2))
    (by linarith : 0 ≤ p + 1) (hκ.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
  let ℓ : (Fin 4 → V) →ₗ[ℚ] (Fin m → ℚ) := f.equivFun.toLinearMap.comp K.mkQ
  have hker : LinearMap.ker ℓ = K := by
    ext x
    change f.equivFun (K.mkQ x) = 0 ↔ x ∈ K
    rw [f.equivFun.map_eq_zero_iff]
    exact Submodule.Quotient.mk_eq_zero K
  refine ⟨m, ?_, ℓ, f.equivFun.surjective.comp K.mkQ_surjective, hker, ?_⟩
  · simpa only [Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] using hm
  · intro k i j
    have he : b ⟨k, i⟩ = LinearMap.single ℚ (fun _ : Fin 4 => V) k (e i) := by
      simp only [b, Pi.basis_apply, LinearMap.single_apply]
    rw [← he]
    change rationalLogHeight (f.repr (K.mkQ (b ⟨k, i⟩)) j) ≤ _
    have h := rationalLogHeight_le_of_height (hf j ⟨k, i⟩) hH
    simpa only [show p + 1 + 2 = p + 3 by ring] using h

theorem fourPetalSpace_eq_inf_ker
    {R V E : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup E] [Module R E] (D : Submodule R V)
    (K : Submodule R (Fin 4 → V)) (ℓ : (Fin 4 → V) →ₗ[R] E)
    (hℓ : LinearMap.ker ℓ = K) :
    fourPetalSpace D K = D ⊓ LinearMap.ker
      (ℓ.comp (LinearMap.single R (fun _ : Fin 4 => V) 0)) := by
  rw [LinearMap.ker_comp, hℓ]
  rfl

theorem exists_bounded_refined_four_annihilator
    {V ι κ : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ]
    (e : Basis ι ℚ V) (C D : Submodule ℚ V) (hDC : D ≤ C)
    (K : Submodule ℚ (Fin 4 → V)) (v : κ → Fin 4 → V)
    (hspan : Submodule.span ℚ (Set.range v) = fourRefinedRelation C D K)
    {p : ℝ} (hp : 0 ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hv : ∀ a k i, rationalLogHeight (e.repr (v a k) i) ≤ p) :
    ∃ m : ℕ, m ≤ 4 * Fintype.card ι ∧ ∃ ℓ : (Fin 4 → V) →ₗ[ℚ] (Fin m → ℚ),
      Function.Surjective ℓ ∧ LinearMap.ker ℓ = fourRefinedRelation C D K ∧
      (∀ k i j, rationalLogHeight (ℓ (LinearMap.single ℚ (fun _ : Fin 4 => V) k (e i)) j) ≤
        (p + 3) ^ 7) ∧
      (∀ x ∈ D, ℓ (fourDiagonalMap (R := ℚ) x) = 0) ∧
      (∀ z ∈ fourRefinedRelation C D K,
        ℓ (fourDiagonalMap (R := ℚ) (z 0)) +
          ℓ (LinearMap.single ℚ (fun _ : Fin 4 => V) 0 (z 0 + z 1 - z 2 - z 3)) = 0) ∧
      fourPetalSpace D (fourRefinedRelation C D K) =
        D ⊓ LinearMap.ker (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0)) := by
  obtain ⟨m, hm, ℓ, hsurj, hker, hheight⟩ :=
    exists_bounded_four_annihilator e _ v hspan hp hκ hv
  have hzero (z) (hz : z ∈ fourRefinedRelation C D K) : ℓ z = 0 := by
    exact LinearMap.mem_ker.mp (hker.symm ▸ hz)
  refine ⟨m, hm, ℓ, hsurj, hker, hheight, ?_, ?_, fourPetalSpace_eq_inf_ker D _ ℓ hker⟩
  · exact fun x hx => four_annihilator_common_zero D ℓ
      (fun z hz => hzero z (fourBalancedDependent_le_refined C D K hz)) x hx
  · exact fun z hz => four_refined_annihilator_identity C D hDC K ℓ hzero z hz

end Erdos3

end

section

namespace Erdos3

open Module

variable {V μ ι κ : Type*} [AddCommGroup V] [Module ℚ V]

theorem fourBasisVectors_logHeight (e : Basis μ ℚ V) (D : Submodule ℚ V)
    (b : Basis κ ℚ D) {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ p)
    (a : Σ _ : Fin 4, κ) (k : Fin 4) (i : μ) :
    rationalLogHeight (e.repr (fourBasisVectors D b a k) i) ≤ p := by
  classical
  rw [fourBasisVectors_apply, LinearMap.single_apply]
  by_cases h : k = a.1
  · rw [h, Pi.single_eq_same]
    exact hb a.2 i
  · rw [Pi.single_eq_of_ne h]
    simpa [rationalLogHeight] using hp

theorem fourBalancedGenerators_logHeight (e : Basis μ ℚ V) (D : Submodule ℚ V)
    (b : Basis κ ℚ D) {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ p)
    (a : Σ _ : Fin 4, κ) (k : Fin 4) (i : μ) :
    rationalLogHeight (e.repr (fourBalanceProjection (R := ℚ) (fourBasisVectors D b a) k) i) ≤ p := by
  classical
  rcases a with ⟨a, j⟩
  rw [fourBasisVectors_apply, fourBalanceProjection_apply]
  fin_cases a <;> fin_cases k <;>
    first
    | simpa [LinearMap.single_apply, rationalLogHeight] using hb j i
    | simpa [LinearMap.single_apply, rationalLogHeight] using hp

theorem exists_fourCommonModulo_basis_logHeight [Fintype μ]
    (e : Basis μ ℚ V) (C D : Submodule ℚ V) (hDC : D ≤ C)
    (c : Basis ι ℚ C) (b : Basis κ ℚ D) {p : ℝ} (hp : 0 ≤ p)
    (hc : ∀ a i, rationalLogHeight (e.repr (c a : V) i) ≤ p)
    (hb : ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ p) :
    ∃ a : Basis (Fin (finrank ℚ (fourCommonModulo C D))) ℚ (fourCommonModulo C D),
      ∀ j i, rationalLogHeight ((Pi.basis (fun _ : Fin 4 => e)).repr (a j : Fin 4 → V) i) ≤ p := by
  apply exists_submodule_basis_of_spanning_logHeight (Pi.basis (fun _ : Fin 4 => e)) _
    (Sum.elim (fun i => fourDiagonalMap (R := ℚ) (c i : V)) (fourBasisVectors D b))
    (fourCommonGenerators_span C D hDC c b)
  intro a i
  cases a with
  | inl a => exact hc a i.2
  | inr a => exact fourBasisVectors_logHeight e D b hp hb a i.1 i.2

theorem exists_fourBalancedDependent_basis_logHeight [Fintype μ]
    (e : Basis μ ℚ V) (D : Submodule ℚ V) (b : Basis κ ℚ D) {p : ℝ} (hp : 0 ≤ p)
    (hb : ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ p) :
    ∃ a : Basis (Fin (finrank ℚ (fourBalancedDependent D))) ℚ (fourBalancedDependent D),
      ∀ j i, rationalLogHeight ((Pi.basis (fun _ : Fin 4 => e)).repr (a j : Fin 4 → V) i) ≤ p := by
  apply exists_submodule_basis_of_spanning_logHeight (Pi.basis (fun _ : Fin 4 => e)) _
    ((fourBalanceProjection (R := ℚ)) ∘ fourBasisVectors D b) (fourBalancedGenerators_span D b)
  intro a i
  exact fourBalancedGenerators_logHeight e D b hp hb a i.1 i.2

end Erdos3

end

section

namespace Erdos3

open Module

noncomputable def fourRefinementBasisBudget (p : ℝ) : ℝ :=
  p + preimageBasisBudget (4 * p)

noncomputable def fourRefinementAnnihilatorBudget (p : ℝ) : ℝ :=
  (4 * p + fourRefinementBasisBudget p + 3) ^ 7

theorem fourRefinementBasisBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ fourRefinementBasisBudget p :=
  add_nonneg hp (preimageBasisBudget_nonneg (by positivity))

theorem fourRefinementAnnihilatorBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ fourRefinementAnnihilatorBudget p := by
  have h := fourRefinementBasisBudget_nonneg hp
  unfold fourRefinementAnnihilatorBudget
  positivity

theorem fourRefinementBasisBudget_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → fourRefinementBasisBudget p ≤ (p + C) ^ C := by
  let A : Polynomial ℕ := 4 * Polynomial.X
  let B : Polynomial ℕ := A + (A + (A + 3) ^ 7 + 2) ^ 4 + 1
  obtain ⟨C, hC, hbound⟩ :=
    exists_natPolynomial_eval_budget (Polynomial.X + (B + B * ((B + 2) ^ 7 + B)))
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [A, B, fourRefinementBasisBudget, preimageBasisBudget, sparseGeneratorBudget,
    Polynomial.eval₂_pow] using hbound p hp

theorem fourRefinementAnnihilatorBudget_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → fourRefinementAnnihilatorBudget p ≤ (p + C) ^ C := by
  let A : Polynomial ℕ := 4 * Polynomial.X
  let B : Polynomial ℕ := A + (A + (A + 3) ^ 7 + 2) ^ 4 + 1
  let F : Polynomial ℕ := Polynomial.X + (B + B * ((B + 2) ^ 7 + B))
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget ((A + F + 3) ^ 7)
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [A, B, F, fourRefinementAnnihilatorBudget, fourRefinementBasisBudget,
    preimageBasisBudget, sparseGeneratorBudget, Polynomial.eval₂_pow] using hbound p hp

variable {V μ : Type*} [AddCommGroup V] [Module ℚ V] [Fintype μ]

theorem four_submodule_finrank_le (e : Basis μ ℚ V)
    (U : Submodule ℚ (Fin 4 → V)) : finrank ℚ U ≤ 4 * Fintype.card μ := by
  let e4 := Pi.basis (fun _ : Fin 4 => e)
  let : FiniteDimensional ℚ (Fin 4 → V) := e4.finiteDimensional_of_finite
  calc
    finrank ℚ U ≤ finrank ℚ (Fin 4 → V) := U.finrank_le
    _ = Fintype.card (Σ _ : Fin 4, μ) := finrank_eq_card_basis e4
    _ = 4 * Fintype.card μ := by simp

theorem exists_fourRefinedRelation_basis_logHeight
    (e : Basis μ ℚ V) (C D : Submodule ℚ V) (hDC : D ≤ C)
    (K : Submodule ℚ (Fin 4 → V))
    (c : Basis (Fin (finrank ℚ C)) ℚ C) (b : Basis (Fin (finrank ℚ D)) ℚ D)
    (k : Basis (Fin (finrank ℚ K)) ℚ K) {p : ℝ} (hp : 0 ≤ p)
    (hdim : (Fintype.card μ : ℝ) ≤ p)
    (hc : ∀ a i, rationalLogHeight (e.repr (c a : V) i) ≤ p)
    (hb : ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ p)
    (hk : ∀ a i,
      rationalLogHeight ((Pi.basis (fun _ : Fin 4 => e)).repr (k a : Fin 4 → V) i) ≤ p) :
    ∃ a : Basis (Fin (finrank ℚ (fourRefinedRelation C D K))) ℚ (fourRefinedRelation C D K),
      ∀ j i, rationalLogHeight ((Pi.basis (fun _ : Fin 4 => e)).repr
        (a j : Fin 4 → V) i) ≤ fourRefinementBasisBudget p := by
  classical
  let e4 := Pi.basis (fun _ : Fin 4 => e)
  have hspan (U : Submodule ℚ (Fin 4 → V)) (a : Basis (Fin (finrank ℚ U)) ℚ U) :
      Submodule.span ℚ (Set.range (fun j => (a j : Fin 4 → V))) = U := by
    change Submodule.span ℚ (Set.range (U.subtype ∘ a)) = U
    rw [Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hdim4 : (Fintype.card (Σ _ : Fin 4, μ) : ℝ) ≤ 4 * p := by
    simpa using mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4)
  have hcard (U : Submodule ℚ (Fin 4 → V)) :
      (Fintype.card (Fin (finrank ℚ U)) : ℝ) ≤ 4 * p := by
    have h := (Nat.cast_le (α := ℝ)).mpr (four_submodule_finrank_le e U)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    simpa using h.trans (mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4))
  have hp4 : p ≤ 4 * p := by linarith
  obtain ⟨s, hs⟩ := exists_fourCommonModulo_basis_logHeight e C D hDC c b hp hc hb
  have hu := exists_preimage_basis_logHeight e4 e4 K (fourCommonModulo C D)
    LinearMap.id (fun j => (k j : Fin 4 → V)) (fun j => (s j : Fin 4 → V))
    (hspan K k) (hspan _ s) (by positivity : 0 ≤ 4 * p) hdim4 (hcard K) (hcard _)
    (fun a i => (hk a i).trans hp4) (fun a i => (hs a i).trans hp4)
    (fun a i => (hk a i).trans hp4)
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := exists_fourBalancedDependent_basis_logHeight e D b hp hb
  have hsum : Submodule.span ℚ (Set.range (Sum.elim
      (fun j => (u j : Fin 4 → V)) (fun j => (v j : Fin 4 → V)))) =
      fourRefinedRelation C D K := by
    rw [span_range_sumElim, hspan _ u, hspan _ v]
    rfl
  apply exists_submodule_basis_of_spanning_logHeight e4 _ _ hsum
  intro a i
  cases a with
  | inl a => exact (hu a i).trans (le_add_of_nonneg_left hp)
  | inr a =>
    exact (hv a i).trans
      (le_add_of_nonneg_right (preimageBasisBudget_nonneg (by positivity)))

theorem exists_fourRefinedRelation_annihilator
    (e : Basis μ ℚ V) (C D : Submodule ℚ V) (hDC : D ≤ C)
    (K : Submodule ℚ (Fin 4 → V))
    (c : Basis (Fin (finrank ℚ C)) ℚ C) (b : Basis (Fin (finrank ℚ D)) ℚ D)
    (k : Basis (Fin (finrank ℚ K)) ℚ K) {p : ℝ} (hp : 0 ≤ p)
    (hdim : (Fintype.card μ : ℝ) ≤ p)
    (hc : ∀ a i, rationalLogHeight (e.repr (c a : V) i) ≤ p)
    (hb : ∀ a i, rationalLogHeight (e.repr (b a : V) i) ≤ p)
    (hk : ∀ a i,
      rationalLogHeight ((Pi.basis (fun _ : Fin 4 => e)).repr (k a : Fin 4 → V) i) ≤ p) :
    ∃ m : ℕ, m ≤ 4 * Fintype.card μ ∧ ∃ ℓ : (Fin 4 → V) →ₗ[ℚ] (Fin m → ℚ),
      Function.Surjective ℓ ∧ LinearMap.ker ℓ = fourRefinedRelation C D K ∧
      (∀ k i j, rationalLogHeight (ℓ (LinearMap.single ℚ (fun _ : Fin 4 => V) k (e i)) j) ≤
        fourRefinementAnnihilatorBudget p) ∧
      (∀ x ∈ D, ℓ (fourDiagonalMap (R := ℚ) x) = 0) ∧
      (∀ z ∈ fourRefinedRelation C D K,
        ℓ (fourDiagonalMap (R := ℚ) (z 0)) +
          ℓ (LinearMap.single ℚ (fun _ : Fin 4 => V) 0 (z 0 + z 1 - z 2 - z 3)) = 0) ∧
      fourPetalSpace D (fourRefinedRelation C D K) =
        D ⊓ LinearMap.ker (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0)) := by
  obtain ⟨a, ha⟩ := exists_fourRefinedRelation_basis_logHeight e C D hDC K c b k hp hdim hc hb hk
  have hspan : Submodule.span ℚ (Set.range (fun j => (a j : Fin 4 → V))) =
      fourRefinedRelation C D K := by
    change Submodule.span ℚ (Set.range ((fourRefinedRelation C D K).subtype ∘ a)) = _
    rw [Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hB := fourRefinementBasisBudget_nonneg hp
  have hcard : (Fintype.card (Fin (finrank ℚ (fourRefinedRelation C D K))) : ℝ) ≤
      4 * p + fourRefinementBasisBudget p := by
    have h := (Nat.cast_le (α := ℝ)).mpr (four_submodule_finrank_le e (fourRefinedRelation C D K))
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    simpa using (h.trans (mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4))).trans
      (le_add_of_nonneg_right hB)
  exact exists_bounded_refined_four_annihilator e C D hDC K (fun j => (a j : Fin 4 → V))
    hspan (by positivity) hcard
    (fun j k i => (ha j ⟨k, i⟩).trans (le_add_of_nonneg_left (by positivity)))

end Erdos3

end

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem exists_fourRefinedRelation_correction
    {L μ σ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype μ]
    (e : Basis μ ℚ L) (C D : Submodule ℚ L) (hDC : D ≤ C)
    (K : Submodule ℚ (Fin 4 → L))
    (c : Basis (Fin (finrank ℚ C)) ℚ C) (b : Basis (Fin (finrank ℚ D)) ℚ D)
    (k : Basis (Fin (finrank ℚ K)) ℚ K) {p : ℝ} (hp : 0 ≤ p)
    (hdim : (Fintype.card μ : ℝ) ≤ p)
    (hc : ∀ a i, rationalLogHeight (e.repr (c a : L) i) ≤ p)
    (hb : ∀ a i, rationalLogHeight (e.repr (b a : L) i) ≤ p)
    (hk : ∀ a i, rationalLogHeight
      ((Pi.basis (fun _ : Fin 4 => e)).repr (k a : Fin 4 → L) i) ≤ p)
    (l : ℕ) (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget (8 * p + 1)) ≤ T i) :
    let q := 8 * p + 1
    let B := ((Pi.basis (fun _ : Fin 4 => e)).baseChange ℝ).equivFun
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (q + ((q + 2) ^ 3 + (q + 2) ^ 36)) ∧
      l ∣ m ∧ ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (x u v : ℝ ⊗[ℚ] (Fin 4 → L)),
        x - u - v ∈ K.baseChange ℝ → x ∈ (fourCommonModulo C D).baseChange ℝ →
        ‖B u‖ ≤ Real.exp q / monomialScale T α → B v ∈ realDenominatorGrid l →
        ∃ E Q : ℝ ⊗[ℚ] (Fin 4 → L),
          ‖B E‖ ≤ (Real.exp q + Real.exp ((q + 2) ^ 3 + (q + 2) ^ 18 + q)) /
            monomialScale T α ∧ B Q ∈ realDenominatorGrid m ∧
          x - E - Q ∈ (fourRefinedRelation C D K).baseChange ℝ := by
  intro q B
  classical
  let e4 := Pi.basis (fun _ : Fin 4 => e)
  obtain ⟨a, ha⟩ := exists_fourCommonModulo_basis_logHeight e C D hDC c b hp hc hb
  have hdim4 : (Fintype.card (Σ _ : Fin 4, μ) : ℝ) ≤ 4 * p := by
    simpa using mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4)
  have hcard (U : Submodule ℚ (Fin 4 → L)) :
      (finrank ℚ U : ℝ) ≤ 4 * p := by
    have h := (Nat.cast_le (α := ℝ)).mpr (four_submodule_finrank_le e U)
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4))
  have hcols : (Fintype.card
      (Fin (finrank ℚ K) ⊕ Fin (finrank ℚ (fourCommonModulo C D))) : ℝ) ≤ q := by
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add]
    have hK := hcard K
    have hS := hcard (fourCommonModulo C D)
    dsimp only [q]
    linarith
  have hpq : p ≤ q := by dsimp only [q]; linarith
  have hHp : (⌈Real.exp p⌉₊ : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one hp).trans (Real.exp_le_exp.mpr (by dsimp only [q]; linarith))
  have hkspan : Submodule.span ℚ (Set.range (fun j => (k j : Fin 4 → L))) = K := by
    change Submodule.span ℚ (Set.range (K.subtype ∘ k)) = K
    rw [Set.range_comp, ← Submodule.map_span, k.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have haspan : Submodule.span ℚ (Set.range (fun j => (a j : Fin 4 → L))) =
      fourCommonModulo C D := by
    change Submodule.span ℚ (Set.range ((fourCommonModulo C D).subtype ∘ a)) = _
    rw [Set.range_comp, ← Submodule.map_span, a.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hkH : ∀ j i, RationalHeightLE (e4.repr (k j : Fin 4 → L) i) ⌈Real.exp p⌉₊ :=
    fun j i => rationalHeightLE_ceil_exp (hk j i)
  have haH : ∀ j i, RationalHeightLE (e4.repr (a j : Fin 4 → L) i) ⌈Real.exp p⌉₊ :=
    fun j i => rationalHeightLE_ceil_exp (ha j i)
  have hdimq : (Fintype.card (Σ _ : Fin 4, μ) : ℝ) ≤ q :=
    hdim4.trans (by dsimp only [q]; linarith)
  have hlq : (l : ℝ) ≤ Real.exp q := hlp.trans (Real.exp_le_exp.mpr hpq)
  obtain ⟨m, hm, hmp, hlm, hsolve⟩ := exists_basis_intersection_correction
    (μ := Σ _ : Fin 4, μ) (κ := Fin (finrank ℚ K))
    (ν := Fin (finrank ℚ (fourCommonModulo C D))) (σ := σ) (L := Fin 4 → L)
    (H := ⌈Real.exp p⌉₊) (p := q) (l := l) e4 K
    (fourCommonModulo C D) (fun j => (k j : Fin 4 → L)) (fun j => (a j : Fin 4 → L))
    hkspan haspan (one_le_ceil_exp p) hl hkH haH
    (hp.trans hpq) hdimq hcols hHp hlq T hT
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro α hα x u v hx hS hu hv
  obtain ⟨E, Q, hE, hQ, hmem⟩ := hsolve α hα x u v hx hS hu hv
  exact ⟨E, Q, hE, hQ, Submodule.baseChange_mono ℝ
    (show K ⊓ fourCommonModulo C D ≤ fourRefinedRelation C D K from le_sup_left) hmem⟩

end Erdos3

end

section

namespace Erdos3

def coefficientFourHeightBudget (p : ℝ) : ℝ := p + refiltrationCoordinateBudget p + 2

theorem coefficientFourHeightBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ coefficientFourHeightBudget p := by
  have h := refiltrationCoordinateBudget_nonneg hp
  unfold coefficientFourHeightBudget
  linarith

namespace NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem exists_coefficientFour_generators (hs : 2 ≤ s) (hP : 0 ≤ P) (hbP : b ≤ P)
    (d : Fin (s + 1)) :
    ∃ v : Fin (Fintype.card (Σ _ : Fin 4, Fin W.dim)) → (Fin 4 → W.L),
      Submodule.span ℚ (Set.range v) = D.coefficientFourSpace d ∧
      ∀ a j, rationalLogHeight (W.fourRankBasis.repr (v a) j) ≤ coefficientFourHeightBudget P := by
  classical
  obtain ⟨v, hv, hvH⟩ := (mem_heightBoundedSubspaces W.fourRankBasis _ _ _).mp
    (D.spaces_mem_candidates hP d)
  let K := W.rank.filtration.layer d.val 2
  let e := W.rank.basis d ⟨2, by omega⟩
  let φ : (Fin 4 → K) →ₗ[ℚ] (Fin 4 → W.L) :=
    LinearMap.pi (fun k => K.subtype.comp (LinearMap.proj k))
  let u : (Σ _ : Fin 4, Fin (finrank ℚ K)) → (Fin 4 → W.L) :=
    φ ∘ Pi.basis (fun _ : Fin 4 => e)
  have hu : Submodule.span ℚ (Set.range u) = Submodule.pi Set.univ (fun _ : Fin 4 => K) := by
    rw [show u = φ ∘ Pi.basis (fun _ : Fin 4 => e) from rfl, Set.range_comp,
      ← Submodule.map_span, (Pi.basis (fun _ : Fin 4 => e)).span_eq, Submodule.map_top]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact Submodule.mem_pi.mpr (fun k _ => (y k).property)
    · intro hx
      exact ⟨fun k => ⟨x k, (Submodule.mem_pi.mp hx) k (Set.mem_univ k)⟩, rfl⟩
  let Q := P + refiltrationCoordinateBudget P + 1
  have hcost := refiltrationCoordinateBudget_nonneg hP
  have hQ : 0 ≤ Q := by dsimp only [Q]; linarith
  have hPQ : P ≤ Q := by dsimp only [Q]; linarith
  have hvQ (a) (j) : rationalLogHeight (W.fourRankBasis.repr (v a) j) ≤ Q := by
    have h := rationalLogHeight_le_of_height (hvH a j) (ceil_exp_le_exp_add_one hcost)
    exact h.trans (by dsimp only [Q]; linarith)
  have huQ (a) (j) : rationalLogHeight (W.fourRankBasis.repr (u a) j) ≤ Q := by
    rw [NativeDegreeRankFamily.fourRankBasis, Pi.basis_repr]
    change rationalLogHeight (W.model.basis.repr
      ((Pi.basis (fun _ : Fin 4 => e) a j.1 : K) : W.L) j.2) ≤ Q
    rw [Pi.basis_apply]
    by_cases hja : j.1 = a.1
    · rw [hja, Pi.single_eq_same]
      exact ((W.complexity.mono W.rank hbP).2 d ⟨2, by omega⟩ a.2 j.2).trans hPQ
    · rw [Pi.single_eq_of_ne hja]
      simpa [rationalLogHeight] using hQ
  have hspan : Submodule.span ℚ (Set.range (Sum.elim v u)) = D.coefficientFourSpace d := by
    rw [span_range_sumElim, hv, hu, D.coefficientFourSpace_eq_sup]
  obtain ⟨z, hz, hzH⟩ := exists_bounded_submodule_ambient_spanning W.fourRankBasis
    (D.coefficientFourSpace d) (Sum.elim v u) hspan (one_le_ceil_exp Q)
    (fun a j => rationalHeightLE_ceil_exp (by
      cases a with
      | inl a => exact hvQ a j
      | inr a => exact huQ a j))
  refine ⟨z, hz, fun a j => ?_⟩
  have h := rationalLogHeight_le_of_height (hzH a j) (ceil_exp_le_exp_add_one hQ)
  simpa only [Q, coefficientFourHeightBudget, add_assoc, one_add_one_eq_two] using h

theorem exists_coefficientFour_basis (hs : 2 ≤ s) (hP : 0 ≤ P) (hbP : b ≤ P)
    (d : Fin (s + 1)) :
    ∃ e : Basis (Fin (finrank ℚ (D.coefficientFourSpace d))) ℚ (D.coefficientFourSpace d),
      ∀ a j, rationalLogHeight (W.fourRankBasis.repr (e a : Fin 4 → W.L) j) ≤
        coefficientFourHeightBudget P := by
  classical
  let : FiniteDimensional ℚ (Fin 4 → W.L) := W.fourRankBasis.finiteDimensional_of_finite
  obtain ⟨v, hv, hvH⟩ := D.exists_coefficientFour_generators hs hP hbP d
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
  rw [hv] at hex
  obtain ⟨z, hz, hzspan, hzli⟩ := hex
  refine ⟨(Basis.span hzli).map (LinearEquiv.ofEq _ _ hzspan), ?_⟩
  intro a j
  simp only [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  obtain ⟨k, hk⟩ := hz a
  rw [← hk]
  exact hvH k j

end NativeRankRelation.CommonData
end Erdos3

end

section

namespace Erdos3

def coefficientFourAnnihilatorBudget (p : ℝ) : ℝ :=
  (4 * p + coefficientFourHeightBudget p + 3) ^ 7

theorem coefficientFourAnnihilatorBudget_nonneg {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ coefficientFourAnnihilatorBudget p := by
  have h := coefficientFourHeightBudget_nonneg hp
  unfold coefficientFourAnnihilatorBudget
  positivity

theorem coefficientFourAnnihilatorBudget_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → coefficientFourAnnihilatorBudget p ≤ (p + C) ^ C := by
  let A : Polynomial ℕ :=
    ((Polynomial.X + 1 + (Polynomial.X + 3) ^ 7 + 2) ^ 9 + Polynomial.X + 4) ^ 4
  obtain ⟨C, hC, hbound⟩ :=
    exists_natPolynomial_eval_budget ((4 * Polynomial.X + (Polynomial.X + A + 2) + 3) ^ 7)
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [A, coefficientFourAnnihilatorBudget, coefficientFourHeightBudget,
    refiltrationCoordinateBudget, Polynomial.eval₂_pow] using hbound p hp

namespace NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem exists_coefficientFour_annihilator (hs : 2 ≤ s) (hP : 0 ≤ P) (hbP : b ≤ P)
    (d : Fin (s + 1)) :
    ∃ m : ℕ, m ≤ 4 * W.dim ∧ ∃ ℓ : (Fin 4 → W.L) →ₗ[ℚ] (Fin m → ℚ),
      Function.Surjective ℓ ∧ LinearMap.ker ℓ = D.coefficientFourSpace d ∧
      ∀ k i j, rationalLogHeight
        (ℓ (LinearMap.single ℚ (fun _ : Fin 4 => W.L) k (W.model.basis i)) j) ≤
          coefficientFourAnnihilatorBudget P := by
  obtain ⟨v, hv, hvH⟩ := D.exists_coefficientFour_generators hs hP hbP d
  let A := 4 * P + coefficientFourHeightBudget P
  have hB := coefficientFourHeightBudget_nonneg hP
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hBA : coefficientFourHeightBudget P ≤ A := le_add_of_nonneg_left (by positivity)
  have hdim : (W.dim : ℝ) ≤ P := W.complexity.1.1.trans hbP
  have hcount : (Fintype.card (Fin (Fintype.card (Σ _ : Fin 4, Fin W.dim))) : ℝ) ≤ A := by
    simp only [Fintype.card_fin, Fintype.card_sigma, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left hdim (by norm_num : (0 : ℝ) ≤ 4)).trans
      (le_add_of_nonneg_right hB)
  obtain ⟨m, hm, ℓ, hsurj, hker, hheight⟩ :=
    exists_bounded_four_annihilator W.model.basis _ v hv hA hcount (fun a k i =>
      (show rationalLogHeight (W.model.basis.repr (v a k) i) ≤ coefficientFourHeightBudget P from
        hvH a ⟨k, i⟩).trans hBA)
  exact ⟨m, by simpa only [Fintype.card_fin] using hm, ℓ, hsurj, hker, hheight⟩

theorem exists_controlled_coefficientFour_annihilator :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s r N : ℕ} [NeZero N] {b p q P : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P), 2 ≤ s → 0 ≤ P → b ≤ P → ∀ d : Fin (s + 1),
      ∃ m : ℕ, m ≤ 4 * W.dim ∧ ∃ ℓ : (Fin 4 → W.L) →ₗ[ℚ] (Fin m → ℚ),
        Function.Surjective ℓ ∧ LinearMap.ker ℓ = D.coefficientFourSpace d ∧
        ∀ k i j, rationalLogHeight
          (ℓ (LinearMap.single ℚ (fun _ : Fin 4 => W.L) k (W.model.basis i)) j) ≤ (P + C) ^ C := by
  obtain ⟨C, hC, hbound⟩ := coefficientFourAnnihilatorBudget_bound
  refine ⟨C, hC, ?_⟩
  intro s r N _ b p q P W out H R D hs hP hbP d
  obtain ⟨m, hm, ℓ, hsurj, hker, hheight⟩ := D.exists_coefficientFour_annihilator hs hP hbP d
  exact ⟨m, hm, ℓ, hsurj, hker, fun k i j => (hheight k i j).trans (hbound P hP)⟩

end NativeRankRelation.CommonData
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.MarkedRealFrequencyCompatibility
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (t : ℕ) (a : Fin t → ℚ) (d k l : ℕ)
  (ξ : MarkedShiftQuotient F v w marked t →ₗ[ℚ] ℚ) (η : L →ₗ[ℚ] ℚ)

theorem marked_frequency_realification
    (hξ : ∀ z ∈ markedShiftPolynomialSubmodule F v w marked t d k l,
      ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) z) =
        η (markedShiftEval F v w marked t a z))
    (z : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t)
    (hz : z ∈ (markedShiftPolynomialSubmodule F v w marked t d k l).baseChange ℝ) :
    realifyFunctional ξ
        ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ z) =
      realifyFunctional η ((markedShiftEval F v w marked t a).baseChange ℝ z) := by
  have h := realifyFunctional_eq_on_submodule
    (markedShiftPolynomialSubmodule F v w marked t d k l)
    (ξ.comp (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap)
    (η.comp (markedShiftEval F v w marked t a)) hξ z hz
  simpa only [realifyFunctional_comp] using h

theorem marked_frequency_character_eq
    (hξ : ∀ z ∈ markedShiftPolynomialSubmodule F v w marked t d k l,
      ξ (lieQuotientMap (markedShiftSecondIdeal F v w marked t) z) =
        η (markedShiftEval F v w marked t a z))
    (z : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t)
    (hz : z ∈ (markedShiftPolynomialSubmodule F v w marked t d k l).baseChange ℝ) :
    CircleFourier.character ((realifyFunctional ξ
        ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ z) : ℝ) :
          CircleFourier.Circle) =
      CircleFourier.character ((realifyFunctional η
        ((markedShiftEval F v w marked t a).baseChange ℝ z) : ℝ) : CircleFourier.Circle) :=
  congrArg (fun x : ℝ => CircleFourier.character (x : CircleFourier.Circle))
    (marked_frequency_realification F v w marked t a d k l ξ η hξ z hz)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RealMarkedAffineShift
noncomputable section
namespace OAI

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped BigOperators TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ)

noncomputable def realMarkedAffineShift (a : Fin t → ℝ) :
    (ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) →ₗ[ℝ]
      (ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :=
  LinearMap.id + ∑ i, a i •
    ((markedShiftTranslate F v w marked hw hv t (Pi.single i 1)).baseChange ℝ - LinearMap.id)

theorem realMarkedAffineShift_apply (a : Fin t → ℝ)
    (p : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    realMarkedAffineShift F v w marked hw hv t a p =
      p + ∑ i, a i •
        ((markedShiftTranslate F v w marked hw hv t (Pi.single i 1)).baseChange ℝ p - p) := by
  simp only [realMarkedAffineShift, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]

theorem realMarkedAffineShift_quotient (a : Fin t → ℝ)
    (p : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ
        (realMarkedAffineShift F v w marked hw hv t a p) =
      (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ p +
        ⁅realMarkedParameterDirection F v w marked t a,
          (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ p⁆ := by
  let q := (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ
  have hb : ⁅realMarkedParameterDirection F v w marked t a, q p⁆ =
      ∑ i, a i • ⁅realMarkedDirection F v w marked t (Pi.single i 1), q p⁆ := by
    apply (congrArg (fun z : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t => ⁅z, q p⁆)
      (realMarkedParameterDirection_apply F v w marked t a)).trans
    apply (sum_lie Finset.univ
      (fun i => a i • realMarkedDirection F v w marked t (Pi.single i 1)) (q p)).trans
    apply Finset.sum_congr rfl
    intro i _
    exact smul_lie (R := ℝ) (a i) (realMarkedDirection F v w marked t (Pi.single i 1)) (q p)
  calc
    q (realMarkedAffineShift F v w marked hw hv t a p) = q p +
        ∑ i, a i • (q ((markedShiftTranslate F v w marked hw hv t (Pi.single i 1)).baseChange ℝ p) - q p) := by
      rw [realMarkedAffineShift_apply F v w marked hw hv t a p]
      simp only [map_add, map_sum, map_smul, map_sub]
    _ = q p + ∑ i, a i • ⁅realMarkedDirection F v w marked t (Pi.single i 1), q p⁆ := by
      apply congrArg (q p + ·)
      apply Finset.sum_congr rfl
      intro i _
      have he := (realMarkedTranslate_quotient F v w marked hw hv t (Pi.single i 1) p).trans
        (realMarkedTranslate_first_order F v w marked hw hv t (Pi.single i 1) (q p))
      rw [he, add_sub_cancel_left]
    _ = _ := congrArg (q p + ·) hb.symm

theorem realMarkedAffineShift_conjugation (hs : 1 ≤ s) (a : Fin t → ℝ)
    (p : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    conjugationCoord (realMarkedParameterElement F v w marked hw hv t a)
        ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ p) =
      (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ
        (realMarkedAffineShift F v w marked hw hv t a p) :=
  (realMarkedParameterElement_conjugation F v w marked hw hv t hs a _).trans
    (realMarkedAffineShift_quotient F v w marked hw hv t a p).symm

theorem realMarkedAffineShift_eval (a : Fin t → ℝ)
    (p : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    (markedShiftEval F v w marked t 0).baseChange ℝ
        (realMarkedAffineShift F v w marked hw hv t a p) =
      (markedShiftEval F v w marked t 0).baseChange ℝ p +
        ∑ i, a i • ((markedShiftEval F v w marked t (Pi.single i 1)).baseChange ℝ p -
          (markedShiftEval F v w marked t 0).baseChange ℝ p) := by
  rw [realMarkedAffineShift_apply, map_add, map_sum]
  apply congrArg ((markedShiftEval F v w marked t 0).baseChange ℝ p + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, map_sub, realMarkedShiftEval_translate, zero_add]

theorem realMarkedAffineShift_eval_affine (a : Fin t → ℝ)
    (p : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t)
    (x : ℝ ⊗[ℚ] L) (y : Fin t → ℝ ⊗[ℚ] L)
    (hp : ∀ b : Fin t → ℚ, (markedShiftEval F v w marked t b).baseChange ℝ p =
      x + ∑ i, (b i : ℝ) • y i) :
    (markedShiftEval F v w marked t 0).baseChange ℝ
        (realMarkedAffineShift F v w marked hw hv t a p) = x + ∑ i, a i • y i := by
  have h0 : (markedShiftEval F v w marked t 0).baseChange ℝ p = x := by
    simpa only [Pi.zero_apply, Rat.cast_zero, zero_smul, Finset.sum_const_zero, add_zero] using hp 0
  have hi (i : Fin t) : (markedShiftEval F v w marked t (Pi.single i 1)).baseChange ℝ p = x + y i := by
    simpa [Pi.single_apply, apply_ite] using hp (Pi.single i 1)
  rw [realMarkedAffineShift_eval, h0]
  simp only [hi, add_sub_cancel_left]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MarkedUnitOrbit
noncomputable section
namespace OAI


namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
  (u c : Fin t → ℝ) (h₀ : ZMod N)

noncomputable def localAffineMarkedBase (j : Fin s) : (D.coefficientFreeSpan j).baseChange ℝ :=
  ⟨(x j).val + ∑ i, (-(h₀.val : ℝ) * u i - c i) • (y j i).val,
    Submodule.add_mem _ (x j).property (Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.baseChange_mono ℝ
        (D.dependentFreeSpan_le_coefficientFreeSpan j) (y j i).property)))⟩

noncomputable def localAffineMarkedOrbit :
    (D.markedQuotientMultidegree t).realification.PolynomialOrbit :=
  D.commonAffineMarkedOrbit t (D.localAffineMarkedBase t x y u c h₀) y u

noncomputable def localAffineMarkedLift (h : ZMod N) (n : ℤ) :
    ℝ ⊗[ℚ] markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t :=
  D.commonAffineMarkedLift t (D.localAffineMarkedBase t x y u c h₀) y u h.val n

theorem localAffineMarkedOrbit_eval (h : ZMod N) (n : ℤ) :
    ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localAffineMarkedOrbit t x y u c h₀)).coord =
        (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
            (D.localAffineMarkedLift t x y u c h₀ h n) :=
  D.commonAffineMarkedOrbit_eval t (D.localAffineMarkedBase t x y u c h₀) y u h.val n

theorem localAffineMarkedOrbit_at_zero (h : ℤ) :
    (D.markedQuotientMultidegree t).realification.polynomialOrbitEval (correlationInput h 0)
      (D.localAffineMarkedOrbit t x y u c h₀) = 1 :=
  D.commonAffineMarkedOrbit_at_zero t (D.localAffineMarkedBase t x y u c h₀) y u h

theorem localAffineMarkedLift_eval (h : ZMod N) (n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t
        (fun i => (-affineCyclicTorusCarry u c h₀ h i : ℤ))).baseChange ℝ
          (D.localAffineMarkedLift t x y u c h₀ h n) =
            ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
              ((x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val) := by
  apply (D.commonAffineMarkedLift_eval t (D.localAffineMarkedBase t x y u c h₀) y u
    (fun i => (-affineCyclicTorusCarry u c h₀ h i : ℤ)) h.val n).trans
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra => (n : ℚ) ^ (j.val + 1) • z)
  change ((x j).val + ∑ i, (-(h₀.val : ℝ) * u i - c i) • (y j i).val) + _ = _
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply congrArg ((x j).val + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_smul]
  apply congrArg (fun a : ℝ => a • (y j i).val)
  simpa only [Int.cast_natCast, add_assoc] using affineCyclicTorusCarry_identity u c h₀ h i

theorem localAffineMarkedLift_eq_polynomial_eval
    (A : ZMod N → VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra))
    (h : ZMod N) (hA : A h = positiveUnivariate (fun j =>
      (x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val)) (n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t
        (fun i => (-affineCyclicTorusCarry u c h₀ h i : ℤ))).baseChange ℝ
          (D.localAffineMarkedLift t x y u c h₀ h n) = eval (fun _ => (n : ℚ)) (A h) := by
  rw [D.localAffineMarkedLift_eval, hA]
  simp only [positiveUnivariate, map_sum, eval_monomial, Finsupp.prod_single_index, pow_zero]

end Erdos3.NativeRankRelation.CommonData


namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial NilpotentLieBCHGroup
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
  (u c : Fin t → ℝ) (h₀ : ZMod N)

noncomputable def localAffineConjugatedLift (h : ZMod N) (n : ℤ) :
    ℝ ⊗[ℚ] markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t :=
  (markedShiftTranslate D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t (fun i => (-affineCyclicTorusCarry u c h₀ h i : ℤ))).baseChange ℝ
      (D.localAffineMarkedLift t x y u c h₀ h n)

noncomputable def localAffineCorrectingElement (h : ZMod N) :
    (D.markedQuotientMultidegree t).realification.Group :=
  ⟨realMarkedDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t (fun i => (-affineCyclicTorusCarry u c h₀ h i : ℤ))⟩

theorem localAffineConjugatedLift_eval (h : ZMod N) (n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t 0).baseChange ℝ
        (D.localAffineConjugatedLift t x y u c h₀ h n) =
          ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
            ((x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val) := by
  have he := realMarkedShiftEval_translate D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t (fun i => (-affineCyclicTorusCarry u c h₀ h i : ℤ)) 0
    (D.localAffineMarkedLift t x y u c h₀ h n)
  rw [zero_add] at he
  exact he.trans (D.localAffineMarkedLift_eval t x y u c h₀ h n)

theorem localAffineMarkedOrbit_conjugation (hs : 1 ≤ s) (h : ZMod N) (n : ℤ) :
    (D.localAffineCorrectingElement t u c h₀ h *
      (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
        (correlationInput (h.val : ℤ) n) (D.localAffineMarkedOrbit t x y u c h₀) *
      (D.localAffineCorrectingElement t u c h₀ h)⁻¹).coord =
        (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
            (D.localAffineConjugatedLift t x y u c h₀ h n) := by
  change conjugationCoord (D.localAffineCorrectingElement t u c h₀ h)
    (((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localAffineMarkedOrbit t x y u c h₀)).coord) = _
  exact (congrArg (conjugationCoord (D.localAffineCorrectingElement t u c h₀ h))
    (D.localAffineMarkedOrbit_eval t x y u c h₀ h n)).trans
      (realMarkedTranslate_conjugation_lift D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
        D.coefficientFreeGenerator_mem_layer t hs
        (fun i => (-affineCyclicTorusCarry u c h₀ h i : ℤ)) (D.localAffineMarkedLift t x y u c h₀ h n))

theorem localAffineConjugatedLift_eq_polynomial_eval
    (A : ZMod N → VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra))
    (h : ZMod N) (hA : A h = positiveUnivariate (fun j =>
      (x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val)) (n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t 0).baseChange ℝ
        (D.localAffineConjugatedLift t x y u c h₀ h n) = eval (fun _ => (n : ℚ)) (A h) := by
  rw [D.localAffineConjugatedLift_eval, hA]
  simp only [positiveUnivariate, map_sum, eval_monomial, Finsupp.prod_single_index, pow_zero]

end Erdos3.NativeRankRelation.CommonData


namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
  (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ)

noncomputable def scaledLocalAffineMarkedOrbit :
    (D.markedQuotientMultidegree t).realification.PolynomialOrbit :=
  D.commonAffineMarkedOrbit t (D.localAffineMarkedBase t x y u c h₀)
    (fun j i => (m : ℝ)⁻¹ • y j i) (fun i => (m : ℝ) * u i)

noncomputable def scaledLocalAffineMarkedLift (h : ZMod N) (n : ℤ) :
    ℝ ⊗[ℚ] markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t :=
  D.commonAffineMarkedLift t (D.localAffineMarkedBase t x y u c h₀)
    (fun j i => (m : ℝ)⁻¹ • y j i) (fun i => (m : ℝ) * u i) h.val n

theorem scaledLocalAffineMarkedOrbit_eval (h : ZMod N) (n : ℤ) :
    ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.scaledLocalAffineMarkedOrbit t x y u c h₀ m)).coord =
        (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
            (D.scaledLocalAffineMarkedLift t x y u c h₀ m h n) :=
  D.commonAffineMarkedOrbit_eval t (D.localAffineMarkedBase t x y u c h₀)
    (fun j i => (m : ℝ)⁻¹ • y j i) (fun i => (m : ℝ) * u i) h.val n

theorem scaledLocalAffineMarkedOrbit_at_zero (h : ℤ) :
    (D.markedQuotientMultidegree t).realification.polynomialOrbitEval (correlationInput h 0)
      (D.scaledLocalAffineMarkedOrbit t x y u c h₀ m) = 1 :=
  D.commonAffineMarkedOrbit_at_zero t (D.localAffineMarkedBase t x y u c h₀)
    (fun j i => (m : ℝ)⁻¹ • y j i) (fun i => (m : ℝ) * u i) h

theorem scaledLocalAffineMarkedLift_eval (hm : 0 < m) (h : ZMod N) (n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t
        ((m : ℚ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ))).baseChange ℝ
          (D.scaledLocalAffineMarkedLift t x y u c h₀ m h n) =
            ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
              ((x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  let a : Fin t → ℚ := (m : ℚ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ)
  apply (D.commonAffineMarkedLift_eval t (D.localAffineMarkedBase t x y u c h₀)
    (fun j i => (m : ℝ)⁻¹ • y j i) (fun i => (m : ℝ) * u i)
    ((m : ℚ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ)) h.val n).trans
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra => (n : ℚ) ^ (j.val + 1) • z)
  change ((x j).val + ∑ i, (-(h₀.val : ℝ) * u i - c i) • (y j i).val) +
    (∑ i, ((a i : ℝ) + (h.val : ℝ) * ((m : ℝ) * u i)) •
      ((m : ℝ)⁻¹ • (y j i).val)) = _
  rw [add_assoc, ← Finset.sum_add_distrib]
  apply congrArg ((x j).val + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, ← add_smul]
  apply congrArg (fun a : ℝ => a • (y j i).val)
  have hscale : (((a i : ℝ) + (h.val : ℝ) * ((m : ℝ) * u i)) * (m : ℝ)⁻¹) =
      ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ) + (h.val : ℝ) * u i := by
    dsimp only [a, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp [hm0]
  rw [hscale]
  simpa only [add_assoc] using affineCyclicTorusCarry_identity u c h₀ h i

end Erdos3.NativeRankRelation.CommonData


namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial NilpotentLieBCHGroup
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
  (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ)

noncomputable def scaledLocalAffineConjugatedLift (h : ZMod N) (n : ℤ) :
    ℝ ⊗[ℚ] markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t :=
  (markedShiftTranslate D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t ((m : ℚ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ))).baseChange ℝ
      (D.scaledLocalAffineMarkedLift t x y u c h₀ m h n)

noncomputable def scaledLocalAffineCorrectingElement (h : ZMod N) :
    (D.markedQuotientMultidegree t).realification.Group :=
  ⟨realMarkedDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t ((m : ℚ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ))⟩

theorem scaledLocalAffineConjugatedLift_eval (hm : 0 < m) (h : ZMod N) (n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t 0).baseChange ℝ
        (D.scaledLocalAffineConjugatedLift t x y u c h₀ m h n) =
          ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
            ((x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val) := by
  have he := realMarkedShiftEval_translate D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t ((m : ℚ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ)) 0
    (D.scaledLocalAffineMarkedLift t x y u c h₀ m h n)
  rw [zero_add] at he
  exact he.trans (D.scaledLocalAffineMarkedLift_eval t x y u c h₀ m hm h n)

theorem scaledLocalAffineMarkedOrbit_conjugation (hs : 1 ≤ s) (h : ZMod N) (n : ℤ) :
    (D.scaledLocalAffineCorrectingElement t u c h₀ m h *
      (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
        (correlationInput (h.val : ℤ) n) (D.scaledLocalAffineMarkedOrbit t x y u c h₀ m) *
      (D.scaledLocalAffineCorrectingElement t u c h₀ m h)⁻¹).coord =
        (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
            (D.scaledLocalAffineConjugatedLift t x y u c h₀ m h n) := by
  change conjugationCoord (D.scaledLocalAffineCorrectingElement t u c h₀ m h)
    (((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.scaledLocalAffineMarkedOrbit t x y u c h₀ m)).coord) = _
  exact (congrArg (conjugationCoord (D.scaledLocalAffineCorrectingElement t u c h₀ m h))
    (D.scaledLocalAffineMarkedOrbit_eval t x y u c h₀ m h n)).trans
      (realMarkedTranslate_conjugation_lift D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
        D.coefficientFreeGenerator_mem_layer t hs
        ((m : ℚ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ)) (D.scaledLocalAffineMarkedLift t x y u c h₀ m h n))

theorem scaledLocalAffineConjugatedLift_eq_polynomial_eval (hm : 0 < m)
    (A : ZMod N → VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra))
    (h : ZMod N) (hA : A h = positiveUnivariate (fun j =>
      (x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val)) (n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t 0).baseChange ℝ
        (D.scaledLocalAffineConjugatedLift t x y u c h₀ m h n) = eval (fun _ => (n : ℚ)) (A h) := by
  rw [D.scaledLocalAffineConjugatedLift_eval t x y u c h₀ m hm, hA]
  simp only [positiveUnivariate, map_sum, eval_monomial, Finsupp.prod_single_index, pow_zero]

end Erdos3.NativeRankRelation.CommonData


namespace Erdos3.NativeRankRelation.CommonData

open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) {d : ℕ}
  (E : RationalFilteredNilmanifold
    (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t) (s + 1) d)
  (T : E.MultidegreeStructure (mixedCorrelationDegree s))
  (hT : T.filtration = D.markedQuotientMultidegree t)

variable [TopologicalSpace (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
  D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)]
  [T2Space (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)]

include hT in
theorem exists_scaled_marked_nilcharacter {B : ℝ} (hB : T.ComplexityLE B) {k : ℕ}
    (V : E.UnitVerticalObservable (E.filtration.realification.subgroup (s + 1)) (Fin k) B)
    (hk : (k : ℝ) ≤ Real.exp B)
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ) :
    ∃ A : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) B,
      ∃ e : Fin k ≃ Fin A.outputDim, A.dim = d ∧
        ∀ i (h n : ℤ), A.eval (e i) (correlationInput h n) =
          V.observable i (QuotientGroup.mk
            ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval (correlationInput h n)
              (D.scaledLocalAffineMarkedOrbit t x y u c h₀ m))) := by
  let F := (D.markedQuotientMultidegree t).realification
  have hF : F = T.filtration.realification := congrArg MultidegreeLieFiltration.realification hT.symm
  let g := F.orbitEquivOfEq hF (D.scaledLocalAffineMarkedOrbit t x y u c h₀ m)
  classical
  let result := NativeMultidegreeNilcharacter.exists_of_unit_data E T
    (mixedCorrelationDegree_sum s).symm hB g V (by simpa only [Fintype.card_fin] using hk)
  let A := result.choose
  let equivalence := result.choose_spec
  let e := equivalence.choose
  have hdim := equivalence.choose_spec.1
  have heval := equivalence.choose_spec.2
  refine ⟨A, e, hdim, ?_⟩
  intro i h n
  exact (heval i (correlationInput h n)).trans (congrArg (fun z : E.RealGroup =>
    V.observable i (QuotientGroup.mk z)) (F.orbitEquivOfEq_eval hF
      (D.scaledLocalAffineMarkedOrbit t x y u c h₀ m) (correlationInput h n)))

end Erdos3.NativeRankRelation.CommonData

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MarkedParameterOrbit
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ)

noncomputable def realMarkedParameterOrbit (b a : Fin t → ℝ) :
    (markedShiftMultidegree F v w marked hw hv t).realification.PolynomialOrbit :=
  (markedShiftMultidegree F v w marked hw hv t).realification.polynomialOrbitOfLog
    (monomial 0 (realMarkedParameterDirection F v w marked t b) +
      monomial (correlationExponent 1 0) (realMarkedParameterDirection F v w marked t a)) (by
        apply (markedShiftMultidegree F v w marked hw hv t).realification.adaptedSubmodule.add_mem
        · apply MultidegreeLieFiltration.monomial_mem_adaptedSubmodule
          change _ ∈ (markedShiftMultidegree F v w marked hw hv t).realification.layer 0
          rw [MultidegreeLieFiltration.zero_eq_top]
          trivial
        · apply MultidegreeLieFiltration.monomial_mem_adaptedSubmodule
          simpa only [correlationExponent_apply] using
            realMarkedParameterDirection_mem_first F v w marked hw hv t a)

theorem realMarkedParameterOrbit_eval (b a : Fin t → ℝ) (h n : ℤ) :
    (markedShiftMultidegree F v w marked hw hv t).realification.polynomialOrbitEval
      (correlationInput h n) (realMarkedParameterOrbit F v w marked hw hv t b a) =
        realMarkedParameterElement F v w marked hw hv t (b + (h : ℝ) • a) := by
  apply NilpotentLieBCHGroup.ext
  change eval (fun i => ((correlationInput h n i : ℤ) : ℚ))
    (monomial 0 (realMarkedParameterDirection F v w marked t b) +
      monomial (correlationExponent 1 0) (realMarkedParameterDirection F v w marked t a)) =
        realMarkedParameterDirection F v w marked t (b + (h : ℝ) • a)
  rw [map_add, eval_correlation_monomial, eval_monomial]
  simp only [Finsupp.prod_zero_index, one_smul, pow_one, pow_zero, mul_one]
  change realMarkedParameterDirection F v w marked t b +
    (h : ℚ) • realMarkedParameterDirection F v w marked t a =
      realMarkedParameterDirection F v w marked t (b + (h : ℝ) • a)
  rw [map_add, map_smul]
  apply congrArg (realMarkedParameterDirection F v w marked t b + ·)
  simpa only [Rat.cast_intCast] using
    (Rat.cast_smul_eq_qsmul ℝ (h : ℚ) (realMarkedParameterDirection F v w marked t a)).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonMarkedDirectionModel
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_common_marked_direction_lattice_scale
    {s r N : ℕ} [NeZero N] {b p q P : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
    (D : R.CommonData P) (t : ℕ) {d : ℕ}
    (E : RationalFilteredNilmanifold
      (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t) (s + 1) d)
    {M : ℝ} (hM : 0 ≤ M) (hd : (d : ℝ) ≤ M) (ht : (t : ℝ) ≤ M)
    (hgrid : (E.grid : ℝ) ≤ Real.exp M)
    (hdir : ∀ i j, rationalLogHeight
      (E.basis.repr (markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (RationalTorus.basis t i)) j) ≤ M) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((M + 3) ^ 3) ∧
      ∀ a : Fin t → ℤ,
        (⟨(m : ℚ) • markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t (fun i => (a i : ℚ))⟩ :
            E.filtration.Group) ∈ E.lattice := by
  exact exists_marked_direction_lattice_scale D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t E hM hd ht hgrid hdir

theorem exists_native_marked_common_direction_model (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P M : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases M) (t : ℕ) (x : Fin t → ℚ) (l : ℕ),
      0 ≤ M → b ≤ M → (t : ℝ) ≤ M → (∀ i, rationalLogHeight (x i) ≤ M) →
      0 < l → (l : ℝ) ≤ Real.exp M →
      ∃ d : ℕ,
        ∃ E : RationalFilteredNilmanifold
          (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent t) (s + 1) d,
          ∃ T : E.MultidegreeStructure (mixedCorrelationDegree s),
            ∃ ξ : MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
              D.coefficientWeight D.coefficientIsDependent t →ₗ[ℚ] ℚ,
              T.filtration = D.markedQuotientMultidegree t ∧
              T.ComplexityLE ((M + C) ^ C) ∧ l ∣ E.grid ∧
              bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
              (∀ i j, rationalLogHeight
                (E.basis.repr (markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
                  D.coefficientWeight D.coefficientIsDependent t (RationalTorus.basis t i)) j) ≤
                    (M + C) ^ C) ∧
              (∀ i, rationalLogHeight (ξ (E.basis i)) ≤ (M + C) ^ C) ∧
              (∀ z ∈ markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
                  D.coefficientWeight D.coefficientIsDependent t s 1 r,
                ξ (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t) z) =
                  B.freeFrequency D (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t x z)) ∧
              (∀ z : E.filtration.Group, z ∈ E.lattice → ∃ n : ℤ, ξ z.coord = n) ∧
              ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (((M + C) ^ C + 3) ^ 3) ∧
                ∀ a : Fin t → ℤ,
                  (⟨(m : ℚ) • markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t (fun i => (a i : ℚ))⟩ :
                      E.filtration.Group) ∈ E.lattice := by
  obtain ⟨C, hC, hmodel⟩ := exists_native_marked_common_direction_coordinates s hs
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P M W out H R D B t x l hM hbM ht hx hl hlM
  obtain ⟨d, E, T, ξ, hTF, hT, hdiv, hcoords, hdirection, hξ, hpreserve, hintegral⟩ :=
    hmodel D B t x l hM hbM ht hx hl hlM
  have hS : 0 ≤ (M + C) ^ C := by positivity
  have hMS : M ≤ (M + C) ^ C := by
    have hMc : M + 2 ≤ M + C := add_le_add le_rfl (Nat.cast_le.mpr hC)
    exact (le_power_budget hM (a := C) (by omega)).trans (pow_le_pow_left₀ (by positivity) hMc C)
  obtain ⟨m, hm, hmb, hmem⟩ := D.exists_common_marked_direction_lattice_scale
    t E hS hT.1.1 (ht.trans hMS) hT.1.2.1 hdirection
  exact ⟨d, E, T, ξ, hTF, hT, hdiv, hcoords, hdirection, hξ,
    hpreserve, hintegral, m, hm, hmb, hmem⟩

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealFourAnnihilatorKernel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem mem_realified_coordinate_kernel_iff
    {V J : Type*} [AddCommGroup V] [Module ℚ V] [Fintype J]
    (ℓ : V →ₗ[ℚ] (J → ℚ)) (x : ℝ ⊗[ℚ] V) :
    x ∈ (LinearMap.ker ℓ).baseChange ℝ ↔
      ∀ j, realifyFunctional ((LinearMap.proj j).comp ℓ) x = 0 := by
  have hker : LinearMap.ker ℓ = ⨅ j, LinearMap.ker ((LinearMap.proj j).comp ℓ) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_iInf, LinearMap.comp_apply, LinearMap.proj_apply]
    exact funext_iff
  rw [hker, real_baseChange_iInf]
  simp only [Submodule.mem_iInf, mem_realified_frequency_kernel_iff]

theorem mem_real_four_annihilator_iff
    {V J : Type*} [AddCommGroup V] [Module ℚ V] [Fintype J]
    (K : Submodule ℚ (Fin 4 → V)) (ℓ : (Fin 4 → V) →ₗ[ℚ] (J → ℚ))
    (hker : LinearMap.ker ℓ = K) (v : Fin 4 → ℝ ⊗[ℚ] V) :
    v ∈ (K.baseChange ℝ).map (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).toLinearMap ↔
      ∀ j, realifyFunctional ((LinearMap.proj j).comp ℓ)
        ((TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).symm v) = 0 := by
  rw [← mem_realified_coordinate_kernel_iff, hker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).symm
      ((TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)) x) ∈ K.baseChange ℝ
    rw [LinearEquiv.symm_apply_apply]
    exact hx
  · intro hv
    exact ⟨(TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).symm v, hv,
      (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).apply_symm_apply v⟩

theorem mem_real_petal_annihilator_iff
    {V J : Type*} [AddCommGroup V] [Module ℚ V] [Fintype J]
    (D : Submodule ℚ V) (K : Submodule ℚ (Fin 4 → V))
    (ℓ : (Fin 4 → V) →ₗ[ℚ] (J → ℚ)) (hker : LinearMap.ker ℓ = K)
    (v : ℝ ⊗[ℚ] V) :
    v ∈ (fourPetalSpace D K).baseChange ℝ ↔
      v ∈ D.baseChange ℝ ∧ ∀ j, realifyFunctional
        (((LinearMap.proj j).comp ℓ).comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0)) v = 0 := by
  rw [fourPetalSpace_eq_inf_ker D K ℓ hker, realification_inf, Submodule.mem_inf,
    mem_realified_coordinate_kernel_iff]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.LocalPhaseMarkedObservable
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
  (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ)

noncomputable def localPhaseMarkedOrbit :
    (D.markedQuotientMultidegree t).realification.PolynomialOrbit :=
  Mul.mul (α := (D.markedQuotientMultidegree t).realification.PolynomialOrbit)
    (D.commonAffineMarkedOrbit t x (fun j i => (m : ℝ)⁻¹ • y j i) 0)
    (realMarkedParameterOrbit D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
      D.coefficientFreeGenerator_mem_layer t
        (fun i => (m : ℝ) * ((h₀.val : ℝ) * u i + c i)) (fun i => -(m : ℝ) * u i) :
      (D.markedQuotientMultidegree t).realification.PolynomialOrbit)

noncomputable def localPhaseMarkedSmallElement (h : ZMod N) :
    (D.markedQuotientMultidegree t).realification.Group :=
  realMarkedParameterElement D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t
      (fun i => -(m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i)

theorem localPhaseMarkedOrbit_eval (h : ZMod N) (n : ℤ) :
    (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m) =
        (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
          (correlationInput (h.val : ℤ) n)
          (D.commonAffineMarkedOrbit t x (fun j i => (m : ℝ)⁻¹ • y j i) 0) *
        realMarkedParameterElement D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
          D.coefficientFreeGenerator_mem_layer t
            (fun i => -(m : ℝ) * (((h.val : ℝ) - h₀.val) * u i - c i)) := by
  let E := (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
    (correlationInput (h.val : ℤ) n)
  let g := D.commonAffineMarkedOrbit t x (fun j i => (m : ℝ)⁻¹ • y j i) 0
  let a₀ : Fin t → ℝ := fun i => (m : ℝ) * ((h₀.val : ℝ) * u i + c i)
  let a₁ : Fin t → ℝ := fun i => -(m : ℝ) * u i
  let phase : (D.markedQuotientMultidegree t).realification.PolynomialOrbit :=
    realMarkedParameterOrbit D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
      D.coefficientFreeGenerator_mem_layer t a₀ a₁
  have hm : E (D.localPhaseMarkedOrbit t x y u c h₀ m) = E g * E phase := E.map_mul g phase
  apply hm.trans
  apply congrArg (fun z : (D.markedQuotientMultidegree t).realification.Group => E g * z)
  apply (realMarkedParameterOrbit_eval D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t a₀ a₁ (h.val : ℤ) n).trans
  apply congrArg (realMarkedParameterElement D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer t)
  funext i
  simp only [a₀, a₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_natCast]
  ring

theorem scaledLocalAffineCorrectingElement_eq_parameter (h : ZMod N) :
    D.scaledLocalAffineCorrectingElement t u c h₀ m h =
      realMarkedParameterElement D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
        D.coefficientFreeGenerator_mem_layer t
          (fun i => -(m : ℝ) * (affineCyclicTorusCarry u c h₀ h i : ℝ)) := by
  apply NilpotentLieBCHGroup.ext
  have he := realMarkedParameterDirection_rat D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t
      ((m : ℚ) • fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ))
  change realMarkedDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t _ =
      realMarkedParameterDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t _
  simpa only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast,
    Rat.cast_intCast, Int.cast_neg, mul_neg, neg_mul] using he.symm

theorem localPhaseMarkedOrbit_right_normalization (h : ZMod N) (n : ℤ) :
    (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m) *
        (D.scaledLocalAffineCorrectingElement t u c h₀ m h)⁻¹ =
      (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
        (correlationInput (h.val : ℤ) n)
        (D.commonAffineMarkedOrbit t x (fun j i => (m : ℝ)⁻¹ • y j i) 0) *
          D.localPhaseMarkedSmallElement t u c h₀ m h := by
  let par : (Fin t → ℝ) → (D.markedQuotientMultidegree t).realification.Group :=
    realMarkedParameterElement D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
      D.coefficientFreeGenerator_mem_layer t
  let a : Fin t → ℝ := fun i => -(m : ℝ) * (((h.val : ℝ) - h₀.val) * u i - c i)
  let b : Fin t → ℝ := fun i => -(m : ℝ) * (affineCyclicTorusCarry u c h₀ h i : ℝ)
  let g := (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
    (correlationInput (h.val : ℤ) n)
    (D.commonAffineMarkedOrbit t x (fun j i => (m : ℝ)⁻¹ • y j i) 0)
  have hi : (par b)⁻¹ = par (-b) :=
    realMarkedParameterElement_inv D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
      D.coefficientFreeGenerator_mem_layer t b
  have hab : par a * par (-b) = D.localPhaseMarkedSmallElement t u c h₀ m h := by
    apply (realMarkedParameterElement_mul D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
      D.coefficientFreeGenerator_mem_layer t a (-b)).trans
    apply congrArg par
    funext i
    simp only [a, b, Pi.add_apply, Pi.neg_apply, affineCyclicTorusLocalLift_eq_sub_carry]
    ring
  calc
    _ = (g * par a) * (par b)⁻¹ :=
      congrArg₂ (fun z w : (D.markedQuotientMultidegree t).realification.Group => z * w⁻¹)
        (D.localPhaseMarkedOrbit_eval t x y u c h₀ m h n)
        (D.scaledLocalAffineCorrectingElement_eq_parameter t u c h₀ m h)
    _ = (g * par a) * par (-b) := congrArg (fun z => (g * par a) * z) hi
    _ = g * (par a * par (-b)) := mul_assoc _ _ _
    _ = _ := congrArg (g * ·) hab

theorem localPhaseMarkedOrbit_quotient
    (Γ : Subgroup (D.markedQuotientMultidegree t).realification.Group)
    (h : ZMod N) (hΓ : D.scaledLocalAffineCorrectingElement t u c h₀ m h ∈ Γ) (n : ℤ) :
    (QuotientGroup.mk ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m)) :
        (D.markedQuotientMultidegree t).realification.Group ⧸ Γ) =
      QuotientGroup.mk ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
        (correlationInput (h.val : ℤ) n)
        (D.commonAffineMarkedOrbit t x (fun j i => (m : ℝ)⁻¹ • y j i) 0) *
          D.localPhaseMarkedSmallElement t u c h₀ m h) := by
  calc
    _ = QuotientGroup.mk ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
        (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m) *
          (D.scaledLocalAffineCorrectingElement t u c h₀ m h)⁻¹) :=
      (quotient_mk_mul_mem Γ _ ⟨_, Γ.inv_mem hΓ⟩).symm
    _ = _ := congrArg QuotientGroup.mk (D.localPhaseMarkedOrbit_right_normalization t x y u c h₀ m h n)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped BigOperators TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (t : ℕ) (e : Basis (Fin d) ℚ (MarkedShiftQuotient F v w marked t))

theorem realMarkedParameterDirection_coordinate (a : Fin t → ℝ) (j : Fin d) :
    (e.baseChange ℝ).repr (realMarkedParameterDirection F v w marked t a) j =
      ∑ i, a i * (e.repr (markedQuotientDirection F v w marked t (Pi.single i 1)) j : ℝ) := by
  apply (congrArg (fun z => (e.baseChange ℝ).repr z j)
    (realMarkedParameterDirection_apply F v w marked t a)).trans
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    realMarkedDirection, rationalLieInclusion_coordinates]

theorem realMarkedParameterDirection_coordinate_le (a : Fin t → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A)
    (he : ∀ i j, |(e.repr (markedQuotientDirection F v w marked t (Pi.single i 1)) j : ℝ)| ≤ B)
    (j : Fin d) :
    |(e.baseChange ℝ).repr (realMarkedParameterDirection F v w marked t a) j| ≤ (t : ℝ) * A * B := by
  rw [realMarkedParameterDirection_coordinate]
  calc
    _ ≤ ∑ i, |a i * (e.repr (markedQuotientDirection F v w marked t (Pi.single i 1)) j : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin t, A * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (he i j) (abs_nonneg _) hA
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem realMarkedParameterDirection_coordinateL2Norm_le (a : Fin t → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ A)
    (he : ∀ i j, |(e.repr (markedQuotientDirection F v w marked t (Pi.single i 1)) j : ℝ)| ≤ B) :
    coordinateL2Norm ((e.baseChange ℝ).equivFun (realMarkedParameterDirection F v w marked t a)) ≤
      ((d : ℝ) + 1) * ((t : ℝ) * A * B) := by
  apply (coordinateL2Norm_le_card_bound _ (by positivity)
    (fun j => realMarkedParameterDirection_coordinate_le F v w marked t e a hA ha he j)).trans_eq
  simp only [Fintype.card_fin]

namespace NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N d : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ)
  (e : Basis (Fin d) ℚ (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t))

theorem localPhaseMarkedSmallElement_coordinateL2Norm_le {Q : ℝ}
    (hd : (d : ℝ) ≤ Q) (ht : (t : ℝ) ≤ Q) (hm : (m : ℝ) ≤ Real.exp Q)
    (he : ∀ i j, rationalLogHeight
      (e.repr (markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (RationalTorus.basis t i)) j) ≤ Q)
    (h : ZMod N) (hL : ∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1) :
    coordinateL2Norm ((e.baseChange ℝ).equivFun
      (D.localPhaseMarkedSmallElement t u c h₀ m h).coord) ≤ Real.exp (4 * Q) := by
  have ha (i : Fin t) : |-(m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i| ≤ (m : ℝ) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul_of_nonneg_left (hL i) (Nat.cast_nonneg m)).trans_eq (mul_one _)
  have he' (i : Fin t) (j : Fin d) :
      |(e.repr (markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (Pi.single i 1)) j : ℝ)| ≤ Real.exp Q := by
    have hi : (RationalTorus.basis t i : Fin t → ℚ) = Pi.single i 1 := Pi.basisFun_apply ℚ (Fin t) i
    have hh := he i j
    rw [hi] at hh
    exact (rational_abs_real_le_numerator _).trans ((rationalLogHeight_le_iff _ _).mp hh).1
  have hnorm := realMarkedParameterDirection_coordinateL2Norm_le
    D.coefficientFreeFiltration D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    t e (fun i => -(m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i)
    (Nat.cast_nonneg m) (Real.exp_nonneg Q) ha he'
  have hd' : (d : ℝ) + 1 ≤ Real.exp Q :=
    (add_le_add hd (le_refl (1 : ℝ))).trans (Real.add_one_le_exp Q)
  have ht' : (t : ℝ) ≤ Real.exp Q :=
    ht.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp Q))
  apply hnorm.trans
  calc
    ((d : ℝ) + 1) * ((t : ℝ) * (m : ℝ) * Real.exp Q) ≤
        Real.exp Q * (Real.exp Q * Real.exp Q * Real.exp Q) := by gcongr
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

variable [TopologicalSpace (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)]
  [T2Space (ℝ ⊗[ℚ] MarkedShiftQuotient D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t)]

theorem localPhaseMarkedSmallElement_dist_le {Q : ℝ}
    (hd : (d : ℝ) ≤ Q) (ht : (t : ℝ) ≤ Q) (hm : (m : ℝ) ≤ Real.exp Q)
    (he : ∀ i j, rationalLogHeight
      (e.repr (markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (RationalTorus.basis t i)) j) ≤ Q)
    (h : ZMod N) (hL : ∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1) :
    letI := rightMetricSpace
      (hnil := (D.markedQuotientMultidegree t).realification.ordinary.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
    dist 1 (D.localPhaseMarkedSmallElement t u c h₀ m h) ≤ Real.exp (4 * Q) := by
  let := rightMetricSpace
    (hnil := (D.markedQuotientMultidegree t).realification.ordinary.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
  exact (dist_one_le_coordinateL2Norm (e.baseChange ℝ) _).trans
    (D.localPhaseMarkedSmallElement_coordinateL2Norm_le t u c h₀ m e hd ht hm he h hL)

end NativeRankRelation.CommonData

end Erdos3

end

section

namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial NilpotentLieBCHGroup
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
  (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)

theorem realAffineMarkedSlope_zero (j : Fin s) : D.realAffineMarkedSlope t y 0 j = 0 := by
  apply Subtype.ext
  change (monomialLinearMap (0 : Fin t →₀ ℕ)).baseChange ℝ
    (∑ i, (0 : ℝ) • (y j i).val) = 0
  simp

theorem realAffineMarkedBase_shift_eval (a : Fin t → ℝ) (j : Fin s) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t 0).baseChange ℝ
        (realMarkedAffineShift D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
          D.coefficientFreeGenerator_mem_layer t a
          (realMarkedPolynomialLift D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
            D.coefficientFreeGenerator_mem_layer t (j.val + 1) 0 1 (D.realAffineMarkedBase t x y j))) =
      (x j).val + ∑ i, a i • (y j i).val := by
  apply realMarkedAffineShift_eval_affine
  intro b
  simpa only [← Rat.cast_smul_eq_qsmul ℝ] using D.realAffineMarkedBase_eval t x y j b

theorem commonAffineMarkedLift_shift_eval (a : Fin t → ℝ) (h n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t 0).baseChange ℝ
        (realMarkedAffineShift D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
          D.coefficientFreeGenerator_mem_layer t a (D.commonAffineMarkedLift t x y 0 h n)) =
      ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) • ((x j).val + ∑ i, a i • (y j i).val) := by
  have hz (j : Fin s) :
      realMarkedPolynomialLift D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
        D.coefficientFreeGenerator_mem_layer t (j.val + 1) 1 1 (D.realAffineMarkedSlope t y 0 j) = 0 := by
    rw [D.realAffineMarkedSlope_zero t y j]
    exact (realMarkedPolynomialLift D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
      D.coefficientFreeGenerator_mem_layer t (j.val + 1) 1 1).map_zero
  simp only [commonAffineMarkedLift, hz, smul_zero, add_zero,
    map_sum, LinearMap.map_smul_of_tower]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra => (n : ℚ) ^ (j.val + 1) • z)
    (D.realAffineMarkedBase_shift_eval t x y a j)

variable (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ)

noncomputable def localPhaseMarkedLift (h : ZMod N) (n : ℤ) :
    ℝ ⊗[ℚ] markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t :=
  realMarkedAffineShift D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t
      (fun i => (m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i)
      (D.commonAffineMarkedLift t x (fun j i => (m : ℝ)⁻¹ • y j i) 0 h.val n)

theorem localPhaseMarkedLift_eval (hm : 0 < m) (h : ZMod N) (n : ℤ) :
    (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t 0).baseChange ℝ
        (D.localPhaseMarkedLift t x y u c h₀ m h n) =
      ∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
        ((x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  apply (D.commonAffineMarkedLift_shift_eval t x (fun j i => (m : ℝ)⁻¹ • y j i)
    (fun i => (m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i) h.val n).trans
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun z : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra => (n : ℚ) ^ (j.val + 1) • z)
  apply congrArg ((x j).val + ·)
  apply Finset.sum_congr rfl
  intro i _
  change ((m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i) •
    ((m : ℝ)⁻¹ • (y j i).val) = _
  rw [smul_smul]
  apply congrArg (fun z : ℝ => z • (y j i).val)
  field_simp [hm0]

theorem localPhaseMarkedSmallElement_inv (h : ZMod N) :
    (D.localPhaseMarkedSmallElement t u c h₀ m h)⁻¹ =
      realMarkedParameterElement D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
        D.coefficientFreeGenerator_mem_layer t
          (fun i => (m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i) := by
  apply (realMarkedParameterElement_inv D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t
      (fun i => -(m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i)).trans
  apply congrArg (realMarkedParameterElement D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer t)
  funext i
  simp only [Pi.neg_apply, neg_mul, neg_neg]

theorem localPhaseMarkedLift_conjugation (hs : 1 ≤ s) (h : ZMod N) (n : ℤ) :
    conjugationCoord (D.localPhaseMarkedSmallElement t u c h₀ m h)⁻¹
      (((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
        (correlationInput (h.val : ℤ) n)
        (D.commonAffineMarkedOrbit t x (fun j i => (m : ℝ)⁻¹ • y j i) 0)).coord) =
      (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
          (D.localPhaseMarkedLift t x y u c h₀ m h n) := by
  apply (congrArg (fun z => conjugationCoord z _)
    (D.localPhaseMarkedSmallElement_inv t u c h₀ m h)).trans
  apply (congrArg (conjugationCoord _)
    (D.commonAffineMarkedOrbit_eval t x (fun j i => (m : ℝ)⁻¹ • y j i) 0 h.val n)).trans
  exact realMarkedAffineShift_conjugation D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t hs
      (fun i => (m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i)
      (D.commonAffineMarkedLift t x (fun j i => (m : ℝ)⁻¹ • y j i) 0 h.val n)

theorem localPhaseMarkedOrbit_lift_factorization (hs : 1 ≤ s) (h : ZMod N) (n : ℤ) :
    (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m) *
        (D.scaledLocalAffineCorrectingElement t u c h₀ m h)⁻¹ =
      D.localPhaseMarkedSmallElement t u c h₀ m h *
        ⟨(lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
            (D.localPhaseMarkedLift t x y u c h₀ m h n)⟩ := by
  let ε := D.localPhaseMarkedSmallElement t u c h₀ m h
  let g := (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
    (correlationInput (h.val : ℤ) n)
    (D.commonAffineMarkedOrbit t x (fun j i => (m : ℝ)⁻¹ • y j i) 0)
  have hg : ε⁻¹ * g * ε =
      ⟨(lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
          (D.localPhaseMarkedLift t x y u c h₀ m h n)⟩ := by
    apply NilpotentLieBCHGroup.ext
    simpa only [conjugationCoord, inv_inv] using D.localPhaseMarkedLift_conjugation t x y u c h₀ m hs h n
  apply (D.localPhaseMarkedOrbit_right_normalization t x y u c h₀ m h n).trans
  calc
    g * ε = ε * (ε⁻¹ * g * ε) := by simp only [mul_assoc, mul_inv_cancel_left]
    _ = _ := congrArg (ε * ·) hg

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ)

theorem markedQuotientPhase_real_map (z : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    (markedQuotientPhase F v w marked t).toLinearMap.baseChange ℝ
        ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ z) =
      (markedShiftPhase F v w marked t).toLinearMap.baseChange ℝ z := by
  induction z using TensorProduct.inductionOn with
  | tmul c z => simp only [LinearMap.baseChange_tmul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realMarkedShiftTranslate_phase (a : Fin t → ℚ)
    (z : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    (markedShiftPhase F v w marked t).toLinearMap.baseChange ℝ
        ((markedShiftTranslate F v w marked hw hv t a).baseChange ℝ z) =
      (markedShiftPhase F v w marked t).toLinearMap.baseChange ℝ z := by
  induction z using TensorProduct.inductionOn with
  | tmul c z => simp only [LinearMap.baseChange_tmul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realMarkedAffineShift_phase (a : Fin t → ℝ)
    (z : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    (markedShiftPhase F v w marked t).toLinearMap.baseChange ℝ
        (realMarkedAffineShift F v w marked hw hv t a z) =
      (markedShiftPhase F v w marked t).toLinearMap.baseChange ℝ z := by
  rw [realMarkedAffineShift_apply F v w marked hw hv t a z]
  simp only [map_add, map_sum, map_smul, map_sub, realMarkedShiftTranslate_phase,
    sub_self, smul_zero, Finset.sum_const_zero, add_zero]

theorem realMarkedPolynomialLift_phase (d k l : ℕ) (hd : d ≠ 0)
    (z : (markedPolynomialLayer (σ := Fin t) v w marked d k l).baseChange ℝ) :
    (markedShiftPhase F v w marked t).toLinearMap.baseChange ℝ
      (realMarkedPolynomialLift F v w marked hw hv t d k l z) = 0 := by
  have hker : markedShiftBiLayer F v w marked t k d ≤
      LinearMap.ker (markedShiftPhase F v w marked t).toLinearMap := by
    intro p hp
    exact hp.2 (Or.inl hd)
  have hz := Submodule.baseChange_mono ℝ hker (realMarkedPolynomialLift_mem F v w marked hw hv t d k l z)
  rwa [realification_ker, LinearMap.mem_ker] at hz

end Erdos3

namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial
open scoped BigOperators TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P) (t : ℕ)

noncomputable def markedDependentEvaluation (a : Fin t → ℚ) :
    MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t →ₗ[ℚ] D.DependentQuotient :=
  markedBaseEvaluation D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t (D.dependentWordIdeal 0 2 0) le_rfl a

noncomputable def markedDependentEvaluationLie (a : Fin t → ℚ) :
    markedQuotientPolynomialAlgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t →ₗ⁅ℚ⁆ D.DependentQuotient :=
  markedBaseEvaluationLie D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t (D.dependentWordIdeal 0 2 0) le_rfl a

theorem markedDependentEvaluation_map (a : Fin t → ℚ)
    (z : markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t) :
    D.markedDependentEvaluation t a
        (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t) z) =
      D.dependentQuotientMap (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t a z) := rfl

theorem markedDependentEvaluation_real_map (a : Fin t → ℚ)
    (z : ℝ ⊗[ℚ] markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t) :
    (D.markedDependentEvaluation t a).baseChange ℝ
        ((lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ z) =
      D.dependentQuotientMap.toLinearMap.baseChange ℝ
        ((markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t a).baseChange ℝ z) :=
  markedBaseEvaluation_real_map D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t (D.dependentWordIdeal 0 2 0) le_rfl a z

theorem localPhaseMarkedLift_base_projection
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ) (hm : 0 < m) (h : ZMod N) (n : ℤ) :
    (D.markedDependentEvaluation t 0).baseChange ℝ
        ((lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
            (D.localPhaseMarkedLift t x y u c h₀ m h n)) =
      D.dependentQuotientMap.toLinearMap.baseChange ℝ
        (∑ j : Fin s, (n : ℚ) ^ (j.val + 1) •
          ((x j).val + ∑ i, affineCyclicTorusLocalLift u c h₀ h i • (y j i).val)) :=
  (D.markedDependentEvaluation_real_map t 0 _).trans
    (congrArg (D.dependentQuotientMap.toLinearMap.baseChange ℝ)
      (D.localPhaseMarkedLift_eval t x y u c h₀ m hm h n))

theorem markedDependentEvaluation_top_mem (a : Fin t → ℚ)
    (z : markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t)
    (hz : z ∈ markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t s 0 r) :
    D.markedDependentEvaluation t a
        (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t) z) ∈ D.dependentQuotientFiltration.layer s r :=
  D.dependentQuotientMap_mem_layer
    (D.dependentWordLayer_le_degreeRank s 0 r
      (markedPolynomialLayer_eval_mem D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent hz.2 a))

theorem markedDependentEvaluation_top_frequency (a : Fin t → ℚ)
    (ξ : D.DependentQuotient →ₗ[ℚ] ℚ) (η : D.CoefficientFreeLieAlgebra →ₗ[ℚ] ℚ)
    (hξ : ∀ z ∈ D.coefficientFreeFiltration.layer s r, ξ (D.dependentQuotientMap z) = η z)
    (z : markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t)
    (hz : z ∈ markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t s 0 r) :
    ξ (D.markedDependentEvaluation t a
      (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t) z)) =
      η (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t a z) :=
  hξ _ (D.dependentWordLayer_le_degreeRank s 0 r
    (markedPolynomialLayer_eval_mem D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent hz.2 a))

theorem markedDependentEvaluation_real_top_frequency (a : Fin t → ℚ)
    (ξ : D.DependentQuotient →ₗ[ℚ] ℚ) (η : D.CoefficientFreeLieAlgebra →ₗ[ℚ] ℚ)
    (hξ : ∀ z ∈ D.coefficientFreeFiltration.layer s r, ξ (D.dependentQuotientMap z) = η z)
    (z : ℝ ⊗[ℚ] markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t)
    (hz : z ∈ (markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t s 0 r).baseChange ℝ) :
    realifyFunctional ξ ((D.markedDependentEvaluation t a).baseChange ℝ
      ((lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ z)) =
      realifyFunctional η ((markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t a).baseChange ℝ z) := by
  have he := marked_frequency_realification D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t a s 0 r
    (ξ.comp (D.markedDependentEvaluation t a)) η
    (D.markedDependentEvaluation_top_frequency t a ξ η hξ) z hz
  simpa only [realifyFunctional_comp] using he

theorem commonAffineMarkedLift_phase
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u : Fin t → ℝ) (h n : ℤ) :
    (markedShiftPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t).toLinearMap.baseChange ℝ
        (D.commonAffineMarkedLift t x y u h n) = 0 := by
  simp only [commonAffineMarkedLift, map_sum, LinearMap.map_smul_of_tower, map_add]
  apply Finset.sum_eq_zero
  intro j _
  have hb := realMarkedPolynomialLift_phase D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t (j.val + 1) 0 1 (by omega) (D.realAffineMarkedBase t x y j)
  have hs := realMarkedPolynomialLift_phase D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t (j.val + 1) 1 1 (by omega) (D.realAffineMarkedSlope t y u j)
  apply (congrArg₂ (fun a b : ℝ ⊗[ℚ] RationalTorus.Algebra t =>
    (n : ℚ) ^ (j.val + 1) • (a + (h : ℚ) • b)) hb hs).trans
  simp only [smul_zero, add_zero]

theorem localPhaseMarkedLift_pure
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ) (h : ZMod N) (n : ℤ) :
    (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
        (D.localPhaseMarkedLift t x y u c h₀ m h n) ∈
      (markedQuotientPolynomialAlgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t).toSubmodule.baseChange ℝ := by
  change _ ∈ (LinearMap.ker (markedQuotientPhase D.coefficientFreeFiltration
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent t).toLinearMap).baseChange ℝ
  rw [realification_ker, LinearMap.mem_ker]
  apply (markedQuotientPhase_real_map D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t _).trans
  apply (realMarkedAffineShift_phase D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientWeight_pos
    D.coefficientFreeGenerator_mem_layer t _ _).trans
  exact D.commonAffineMarkedLift_phase t x (fun j i => (m : ℝ)⁻¹ • y j i) 0 h.val n

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped BigOperators TensorProduct NNReal

namespace RationalFilteredNilmanifold

theorem exists_bounded_left_translated_unit (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (E : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → E.GeometryComplexityLE p → ∀ {κ : Type*} [Fintype κ]
      (V : E.UnitVerticalObservable (E.filtration.realification.subgroup s) κ p)
      (ε : E.RealGroup),
      (∀ i, |(E.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp (4 * p)) →
      ∃ U : E.UnitVerticalObservable (E.filtration.realification.subgroup s) κ ((p + C) ^ C),
        U.frequency = V.frequency ∧ ∀ i x, U.observable i x = V.observable i (ε • x) := by
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz s 2
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (X + (X + 2 + 2 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ E p hp hE κ _ V ε hε
  let := E.metricSpace
  let l := normalizedSquareLeftBudget 2 b p
  have hl : 0 ≤ l := normalizedSquareLeftBudget_nonneg 2 b hp
  have hb : p + l ≤ (p + C) ^ C := by
    simpa [X, l, normalizedSquareLeftBudget, Polynomial.eval₂_pow] using hbudget p hp
  have hpC : p ≤ (p + C) ^ C := (le_add_of_nonneg_right hl).trans hb
  obtain ⟨A, _, hA, hLip⟩ := hleft E p hp hE
  have hε' : ∀ i, |(E.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 1 + 2) ^ 2) := by
    intro i
    exact (hε i).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p]))
  have hK : ((V.lipBound * A : ℝ≥0) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ ≤ Real.exp p * Real.exp l :=
        mul_le_mul V.lip_bound hA A.coe_nonneg (Real.exp_nonneg p)
      _ = Real.exp (p + l) := (Real.exp_add p l).symm
      _ ≤ _ := Real.exp_le_exp.mpr hb
  let U : E.UnitVerticalObservable (E.filtration.realification.subgroup s) κ ((p + C) ^ C) :=
    { observable := fun i x => V.observable i (ε • x)
      unit := fun x => V.unit (ε • x)
      norm := fun i x => V.norm i (ε • x)
      lipBound := V.lipBound * A
      lip_bound := hK
      lipschitz := fun i => (V.lipschitz i).comp (hLip ε hε')
      frequency := V.frequency
      height := fun i => (V.height i).trans hpC
      vertical := fun i z hz x => E.vertical_left_translate (V.observable i) V.frequency
        (V.vertical i) ε z hz x
      integral := V.integral }
  exact ⟨U, rfl, fun _ _ => rfl⟩

end RationalFilteredNilmanifold

namespace NativeRankRelation.CommonData

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N d : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (t : ℕ) (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ)
  (e : Basis (Fin d) ℚ (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t))

theorem localPhaseMarkedSmallElement_coordinate_le {Q : ℝ}
    (hd : (d : ℝ) ≤ Q) (ht : (t : ℝ) ≤ Q) (hm : (m : ℝ) ≤ Real.exp Q)
    (he : ∀ i j, rationalLogHeight
      (e.repr (markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (RationalTorus.basis t i)) j) ≤ Q)
    (h : ZMod N) (hL : ∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1) (j : Fin d) :
    |(e.baseChange ℝ).repr (D.localPhaseMarkedSmallElement t u c h₀ m h).coord j| ≤ Real.exp (4 * Q) :=
  (abs_coordinate_le_coordinateL2Norm _ j).trans
    (D.localPhaseMarkedSmallElement_coordinateL2Norm_le t u c h₀ m e hd ht hm he h hL)

theorem localPhaseMarkedObservable_factorization
    (Γ : Subgroup (D.markedQuotientMultidegree t).realification.Group)
    (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (hs : 1 ≤ s) (h : ZMod N)
    (hΓ : D.scaledLocalAffineCorrectingElement t u c h₀ m h ∈ Γ)
    (F : (D.markedQuotientMultidegree t).realification.Group ⧸ Γ → ℂ) (n : ℤ) :
    F (QuotientGroup.mk ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
      (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m))) =
      F (D.localPhaseMarkedSmallElement t u c h₀ m h • QuotientGroup.mk
        (⟨(lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
          D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
            (D.localPhaseMarkedLift t x y u c h₀ m h n)⟩ :
              (D.markedQuotientMultidegree t).realification.Group)) := by
  let g := (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
    (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m)
  have hq : (QuotientGroup.mk g : (D.markedQuotientMultidegree t).realification.Group ⧸ Γ) =
      QuotientGroup.mk (g * (D.scaledLocalAffineCorrectingElement t u c h₀ m h)⁻¹) :=
    (quotient_mk_mul_mem Γ g ⟨_, Γ.inv_mem hΓ⟩).symm
  apply (congrArg F hq).trans
  exact congrArg (fun z : (D.markedQuotientMultidegree t).realification.Group => F (QuotientGroup.mk z))
    (D.localPhaseMarkedOrbit_lift_factorization t x y u c h₀ m hs h n)

end NativeRankRelation.CommonData

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LocalMarkedLatticeCorrection
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open Module

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem scaledLocalAffineCorrectingElement_mem_realLattice
    {s r N : ℕ} [NeZero N] {b p q P : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
    (D : R.CommonData P) (t : ℕ) (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ) {d : ℕ}
    (E : RationalFilteredNilmanifold
      (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t) (s + 1) d)
    (hm : ∀ a : Fin t → ℤ,
      (⟨(m : ℚ) • markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (fun i => (a i : ℚ))⟩ :
          E.filtration.Group) ∈ E.lattice) (h : ZMod N) :
    D.scaledLocalAffineCorrectingElement t u c h₀ m h ∈ E.realLattice := by
  exact markedDirection_mem_realLattice_of_smul D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t E (m : ℚ)
    (fun i => ((-affineCyclicTorusCarry u c h₀ h i : ℤ) : ℚ))
    (hm (fun i => -affineCyclicTorusCarry u c h₀ h i))

theorem exists_native_marked_local_correction_model (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P M : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases M) (t : ℕ) (x : Fin t → ℚ) (l : ℕ),
      0 ≤ M → b ≤ M → (t : ℝ) ≤ M → (∀ i, rationalLogHeight (x i) ≤ M) →
      0 < l → (l : ℝ) ≤ Real.exp M →
      ∃ d : ℕ,
        ∃ E : RationalFilteredNilmanifold
          (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
            D.coefficientWeight D.coefficientIsDependent t) (s + 1) d,
          ∃ T : E.MultidegreeStructure (mixedCorrelationDegree s),
            ∃ ξ : MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
              D.coefficientWeight D.coefficientIsDependent t →ₗ[ℚ] ℚ,
              T.filtration = D.markedQuotientMultidegree t ∧
              T.ComplexityLE ((M + C) ^ C) ∧ l ∣ E.grid ∧
              bchSubgroupCoordinates E.basis E.lattice = scaledIntegerGrid E.grid ∧
              (∀ i j, rationalLogHeight
                (E.basis.repr (markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
                  D.coefficientWeight D.coefficientIsDependent t (RationalTorus.basis t i)) j) ≤
                    (M + C) ^ C) ∧
              (∀ i, rationalLogHeight (ξ (E.basis i)) ≤ (M + C) ^ C) ∧
              (∀ z ∈ markedShiftPolynomialSubmodule D.coefficientFreeFiltration D.coefficientFreeGenerator
                  D.coefficientWeight D.coefficientIsDependent t s 1 r,
                ξ (lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t) z) =
                  B.freeFrequency D (markedShiftEval D.coefficientFreeFiltration D.coefficientFreeGenerator
                    D.coefficientWeight D.coefficientIsDependent t x z)) ∧
              (∀ z : E.filtration.Group, z ∈ E.lattice → ∃ n : ℤ, ξ z.coord = n) ∧
              ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (((M + C) ^ C + 3) ^ 3) ∧
                ∀ (u c : Fin t → ℝ) (h₀ h : ZMod N),
                  D.scaledLocalAffineCorrectingElement t u c h₀ m h ∈ E.realLattice := by
  obtain ⟨C, hC, hmodel⟩ := exists_native_marked_common_direction_model s hs
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P M W out H R D B t x l hM hbM ht hx hl hlM
  obtain ⟨d, E, T, ξ, hTF, hT, hdiv, hcoords, hdirection, hξ, hpreserve, hintegral,
      m, hm, hmb, hmem⟩ := hmodel D B t x l hM hbM ht hx hl hlM
  refine ⟨d, E, T, ξ, hTF, hT, hdiv, hcoords, hdirection, hξ,
    hpreserve, hintegral, m, hm, hmb, ?_⟩
  intro u c h₀ h
  exact D.scaledLocalAffineCorrectingElement_mem_realLattice t u c h₀ m E hmem h

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealAnnihilatorCorrections
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

variable {V I J : Type*} [AddCommGroup V] [Module ℚ V] [Fintype I] [Fintype J]

theorem mem_realified_coordinate_kernel_iff_eq_zero
    (ℓ : V →ₗ[ℚ] (J → ℚ)) (x : ℝ ⊗[ℚ] V) :
    x ∈ (LinearMap.ker ℓ).baseChange ℝ ↔ realifyCoordinateMap ℓ x = 0 := by
  rw [mem_realified_coordinate_kernel_iff]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

theorem exists_real_annihilator_correction
    (b : Basis I ℚ V) (ℓ : V →ₗ[ℚ] (J → ℚ)) {H l : ℕ} {p : ℝ}
    (hℓ : ∀ j i, RationalHeightLE (ℓ (b i) j) H) (hp : 0 ≤ p)
    (hI : (Fintype.card I : ℝ) ≤ p) (hJ : (Fintype.card J : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) (hl : 0 < l) (hlp : (l : ℝ) ≤ Real.exp p) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 4) ∧ l ∣ m ∧
      ∀ (x E Q : ℝ ⊗[ℚ] V) (ε : ℝ),
        x - E - Q ∈ (LinearMap.ker ℓ).baseChange ℝ →
        ‖(b.baseChange ℝ).equivFun E‖ ≤ ε →
        (b.baseChange ℝ).equivFun Q ∈ realDenominatorGrid l →
        ∃ q ∈ realDenominatorGrid m,
          ‖realifyCoordinateMap ℓ x - q‖ ≤ Real.exp ((p + 2) ^ 3) * ε := by
  let A := coordinateFunctionalMatrix b ℓ
  have hm := matrixDenominator_allowance_le_exp A l H hℓ hp hJ hI hH hlp
  rw [Nat.mul_comm l] at hm
  refine ⟨matrixDenominator A * l, Nat.mul_pos (matrixDenominator_pos A) hl, hm,
    ⟨matrixDenominator A, Nat.mul_comm _ _⟩, ?_⟩
  intro x E Q ε hker hE hQ
  refine ⟨realifyCoordinateMap ℓ Q, realifyCoordinateMap_grid b ℓ l Q hQ, ?_⟩
  have hz := (mem_realified_coordinate_kernel_iff_eq_zero ℓ _).mp hker
  rw [map_sub, map_sub] at hz
  have heq : realifyCoordinateMap ℓ x - realifyCoordinateMap ℓ Q =
      realifyCoordinateMap ℓ E := by
    calc
      _ = (realifyCoordinateMap ℓ x - realifyCoordinateMap ℓ E -
          realifyCoordinateMap ℓ Q) + realifyCoordinateMap ℓ E := by abel
      _ = _ := by rw [hz, zero_add]
  rw [heq]
  have hfac : ((Fintype.card I : ℝ) + 1) * (H + 1) ≤ Real.exp ((p + 2) ^ 3) := by
    calc
      _ ≤ ((Fintype.card I : ℝ) + 1) * (Real.exp ((p + 2) ^ 1) + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hHp : (H : ℝ) ≤ Real.exp ((p + 2) ^ 1) :=
          hH.trans (Real.exp_le_exp.mpr (by rw [pow_one]; linarith))
        linarith
      _ ≤ _ := matrix_weighted_factor_le_exp_power (Fintype.card I) hp hI 1 (by decide)
  exact (realifyCoordinateMap_norm_bound b ℓ hℓ E).trans
    ((mul_le_mul_of_nonneg_right hfac (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hE (Real.exp_nonneg _)))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedMarkedChart
noncomputable section
namespace OAI

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool) (t m : ℕ)

theorem normalizedMarkedPhase_real_parameter (a : Fin t → ℝ) :
    torusPhaseLinear (normalizedMarkedPhase F v w marked t m)
      (realMarkedParameterDirection F v w marked t a) = fun i => (m : ℝ)⁻¹ * a i := by
  classical
  have hsingle (j i : Fin t) :
      torusPhaseLinear (normalizedMarkedPhase F v w marked t m)
        (realMarkedDirection F v w marked t (Pi.single j 1)) i =
          (m : ℝ)⁻¹ * (if j = i then 1 else 0) := by
    change torusPhaseLinear (normalizedMarkedPhase F v w marked t m)
      ((1 : ℝ) ⊗ₜ[ℚ] markedQuotientDirection F v w marked t (Pi.single j 1)) i = _
    rw [torusPhaseLinear_tmul, _root_.one_mul, normalizedMarkedPhase_apply,
      markedQuotientPhase_direction]
    change (((m : ℚ)⁻¹ * (Pi.single j (1 : ℚ) : Fin t → ℚ) i : ℚ) : ℝ) = _
    by_cases hji : j = i
    · subst j
      simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hji, hij]
  rw [realMarkedParameterDirection_apply, map_sum]
  funext i
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hsingle]
  simp [mul_comm]

theorem normalizedMarkedPhase_real_scaled_parameter (hm : 0 < m) (a : Fin t → ℝ) :
    torusPhaseLinear (normalizedMarkedPhase F v w marked t m)
      (realMarkedParameterDirection F v w marked t ((m : ℝ) • a)) = a := by
  rw [normalizedMarkedPhase_real_parameter]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne' : (m : ℝ) ≠ 0), _root_.one_mul]

theorem normalizedMarkedPhase_real_pure
    (z : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)
    (hz : z ∈ (markedQuotientPolynomialAlgebra F v w marked t).toSubmodule.baseChange ℝ) :
    torusPhaseLinear (normalizedMarkedPhase F v w marked t m) z = 0 := by
  have hker : (markedQuotientPolynomialAlgebra F v w marked t).toSubmodule ≤
      LinearMap.ker (normalizedMarkedPhase F v w marked t m).toLinearMap := by
    intro x hx
    change markedQuotientPhase F v w marked t x = 0 at hx
    change normalizedMarkedPhase F v w marked t m x = 0
    rw [normalizedMarkedPhase_apply, hx, smul_zero]
  have h := Submodule.baseChange_mono ℝ hker hz
  rw [realification_ker, LinearMap.mem_ker] at h
  change ((RationalTorus.basis t).baseChange ℝ).equivFun
    ((normalizedMarkedPhase F v w marked t m).toLinearMap.baseChange ℝ z) = 0
  rw [h, map_zero]

end Erdos3

namespace Erdos3.NativeRankRelation.CommonData

open NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem localPhaseMarkedOrbit_centered_phase
    {s r N d : ℕ} [NeZero N] {b p q P : ℝ}
    {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
    {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
    (t : ℕ) (x : ∀ j : Fin s, (D.coefficientFreeSpan j).baseChange ℝ)
    (y : ∀ j : Fin s, Fin t → (D.dependentFreeSpan j).baseChange ℝ)
    (u c : Fin t → ℝ) (h₀ : ZMod N) (m : ℕ) (hm : 0 < m) (hs : 1 ≤ s)
    (E : RationalFilteredNilmanifold
      (MarkedShiftQuotient D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t) (s + 1) d)
    (hphase : ∀ z : E.filtration.Group, z ∈ E.lattice →
      IntegralVector (normalizedMarkedPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t m z.coord))
    (hdir : ∀ a : Fin t → ℤ,
      (⟨(m : ℚ) • markedQuotientDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t (fun i => (a i : ℚ))⟩ :
          E.filtration.Group) ∈ E.lattice)
    (h : ZMod N) (hsmall : ∀ i, |affineCyclicTorusLocalLift u c h₀ h i| ≤ 1 / 4) (n : ℤ) :
    nativeTorusLocalLift E
      (normalizedMarkedPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t m) hphase
      (QuotientGroup.mk ((D.markedQuotientMultidegree t).realification.polynomialOrbitEval
        (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m))) =
      fun i => -affineCyclicTorusLocalLift u c h₀ h i := by
  let φ := normalizedMarkedPhase D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t m
  let g : E.RealGroup := (D.markedQuotientMultidegree t).realification.polynomialOrbitEval
    (correlationInput (h.val : ℤ) n) (D.localPhaseMarkedOrbit t x y u c h₀ m)
  let γ : E.RealGroup := D.scaledLocalAffineCorrectingElement t u c h₀ m h
  let ε : E.RealGroup := D.localPhaseMarkedSmallElement t u c h₀ m h
  let z : E.RealGroup :=
    ⟨(lieQuotientMap (markedShiftSecondIdeal D.coefficientFreeFiltration D.coefficientFreeGenerator
      D.coefficientWeight D.coefficientIsDependent t)).toLinearMap.baseChange ℝ
        (D.localPhaseMarkedLift t x y u c h₀ m h n)⟩
  have hγ : γ ∈ E.realLattice := D.scaledLocalAffineCorrectingElement_mem_realLattice
    t u c h₀ m E hdir h
  have hcoset : (QuotientGroup.mk g : E.Space) = QuotientGroup.mk (ε * z) := by
    calc
      _ = QuotientGroup.mk (g * γ⁻¹) :=
        (quotient_mk_mul_mem E.realLattice g ⟨γ⁻¹, E.realLattice.inv_mem hγ⟩).symm
      _ = _ := congrArg QuotientGroup.mk (D.localPhaseMarkedOrbit_lift_factorization t x y u c h₀ m hs h n)
  have hz : torusPhaseLinear φ z.coord = 0 := normalizedMarkedPhase_real_pure
    D.coefficientFreeFiltration D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    t m z.coord (D.localPhaseMarkedLift_pure t x y u c h₀ m h n)
  have hε : torusPhaseLinear φ ε.coord = fun i => -affineCyclicTorusLocalLift u c h₀ h i := by
    change torusPhaseLinear φ
      (realMarkedParameterDirection D.coefficientFreeFiltration D.coefficientFreeGenerator
        D.coefficientWeight D.coefficientIsDependent t
          (fun i => -(m : ℝ) * affineCyclicTorusLocalLift u c h₀ h i)) = _
    rw [normalizedMarkedPhase_real_parameter]
    funext i
    field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']
  have htotal : torusPhaseLinear φ (ε * z).coord =
      fun i => -affineCyclicTorusLocalLift u c h₀ h i := by
    rw [torusPhaseLinear_mul E φ, hz, add_zero, hε]
  change nativeTorusLocalLift E φ hphase (QuotientGroup.mk g) = _
  rw [hcoset]
  apply (nativeTorusLocalLift_mk E φ hphase (ε * z) ?_).trans htotal
  intro i
  rw [htotal]
  simpa only [abs_neg] using hsmall i

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SharedRefinementBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def sharedRefinementInputBudget (s : ℕ) (p : ℝ) : ℝ :=
  let B := (p + 2) ^ 3 + 2 * p
  p + coefficientFourHeightBudget B + ((B + 3) ^ 2 + (s : ℝ) * p) + ((p + 2) ^ 3 + p)

theorem sharedRefinementInputBudget_bounds (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let B := (p + 2) ^ 3 + 2 * p
    let A := sharedRefinementInputBudget s p
    0 ≤ B ∧ p ≤ B ∧ 0 ≤ A ∧ p ≤ A ∧ coefficientFourHeightBudget B ≤ A ∧
      (B + 3) ^ 2 + (s : ℝ) * p ≤ A ∧ (p + 2) ^ 3 + p ≤ A := by
  intro B A
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpB : p ≤ B := by dsimp only [B]; nlinarith [sq_nonneg (p + 2)]
  have hH := coefficientFourHeightBudget_nonneg hB
  have hE : 0 ≤ (B + 3) ^ 2 + (s : ℝ) * p := by positivity
  have hL : 0 ≤ (p + 2) ^ 3 + p := by positivity
  have hA : A = p + coefficientFourHeightBudget B + ((B + 3) ^ 2 + (s : ℝ) * p) +
      ((p + 2) ^ 3 + p) := rfl
  refine ⟨hB, hpB, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealFourBalancedDual
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {V J : Type*} [AddCommGroup V] [Module ℚ V]

noncomputable def realFourCoordinateMap (ℓ : (Fin 4 → V) →ₗ[ℚ] (J → ℚ)) :
    (Fin 4 → ℝ ⊗[ℚ] V) →ₗ[ℝ] (J → ℝ) :=
  (realifyCoordinateMap ℓ).comp
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).symm.toLinearMap

theorem real_four_diagonal (x : ℝ ⊗[ℚ] V) :
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V))
        ((fourDiagonalMap (R := ℚ)).baseChange ℝ x) =
      fourDiagonalMap (R := ℝ) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realFourCoordinateMap_diagonal
    (ℓ : (Fin 4 → V) →ₗ[ℚ] (J → ℚ)) (x : ℝ ⊗[ℚ] V) :
    realFourCoordinateMap ℓ (fourDiagonalMap (R := ℝ) x) =
      realifyCoordinateMap (ℓ.comp (fourDiagonalMap (R := ℚ))) x := by
  change realifyCoordinateMap ℓ
    ((TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).symm _) = _
  rw [← real_four_diagonal, LinearEquiv.symm_apply_apply, realifyCoordinateMap_comp]

theorem realFourCoordinateMap_single
    (ℓ : (Fin 4 → V) →ₗ[ℚ] (J → ℚ)) (k : Fin 4) (x : ℝ ⊗[ℚ] V) :
    realFourCoordinateMap ℓ (LinearMap.single ℝ (fun _ : Fin 4 => ℝ ⊗[ℚ] V) k x) =
      realifyCoordinateMap (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) k)) x := by
  change realifyCoordinateMap ℓ
    ((TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => V)).symm _) = _
  rw [← real_four_single, LinearEquiv.symm_apply_apply, realifyCoordinateMap_comp]

variable [Fintype J]

theorem realFourCoordinateMap_decomposition (C D : Submodule ℚ V)
    (ℓ : (Fin 4 → V) →ₗ[ℚ] (J → ℚ))
    (hℓ : fourBalancedDependent D ≤ LinearMap.ker ℓ)
    (v : Fin 4 → ℝ ⊗[ℚ] V) (hv : v ∈ fourCommonModulo (C.baseChange ℝ) (D.baseChange ℝ)) :
    realFourCoordinateMap ℓ v =
      realifyCoordinateMap (ℓ.comp (fourDiagonalMap (R := ℚ))) (v 0) +
        realifyCoordinateMap (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0))
          (v 0 + v 1 - v 2 - v 3) := by
  have hzero (z) (hz : z ∈ fourBalancedDependent (D.baseChange ℝ)) :
      realFourCoordinateMap ℓ z = 0 := by
    rw [← realification_fourBalancedDependent] at hz
    have hmem := (Submodule.mem_map_equiv _).mp hz
    exact (mem_realified_coordinate_kernel_iff_eq_zero ℓ _).mp
      (Submodule.baseChange_mono ℝ hℓ hmem)
  have h := four_annihilator_decomposition (C.baseChange ℝ) (D.baseChange ℝ)
    (realFourCoordinateMap ℓ) hzero v hv
  simpa only [realFourCoordinateMap_diagonal, realFourCoordinateMap_single,
    fourAlternatingMap_apply] using h

theorem realFourCoordinateMap_shared_decomposition (C D : Submodule ℚ V) (hDC : D ≤ C)
    (ℓ : (Fin 4 → V) →ₗ[ℚ] (J → ℚ))
    (hℓ : fourBalancedDependent D ≤ LinearMap.ker ℓ)
    (c : ℝ ⊗[ℚ] V) (hc : c ∈ C.baseChange ℝ)
    (v : Fin 4 → ℝ ⊗[ℚ] V) (hv : ∀ k, v k ∈ D.baseChange ℝ) :
    realFourCoordinateMap ℓ (fun k => c + v k) =
      realifyCoordinateMap (ℓ.comp (fourDiagonalMap (R := ℚ))) c +
        realifyCoordinateMap (ℓ.comp (LinearMap.single ℚ (fun _ : Fin 4 => V) 0))
          (v 0 + v 1 - v 2 - v 3) := by
  have hmem : (fun k => c + v k) ∈ fourCommonModulo (C.baseChange ℝ) (D.baseChange ℝ) := by
    apply (mem_fourCommonModulo _ _ _).mpr
    refine ⟨fun k => (C.baseChange ℝ).add_mem hc
      (Submodule.baseChange_mono ℝ hDC (hv k)), ?_⟩
    intro k
    rw [add_sub_add_left_eq_sub]
    exact (D.baseChange ℝ).sub_mem (hv k) (hv 0)
  have hdiag : D ≤ LinearMap.ker (ℓ.comp (fourDiagonalMap (R := ℚ))) := by
    intro x hx
    exact four_annihilator_common_zero D ℓ (fun z hz => hℓ hz) x hx
  have hz := (mem_realified_coordinate_kernel_iff_eq_zero
    (ℓ.comp (fourDiagonalMap (R := ℚ))) (v 0)).mp
      (Submodule.baseChange_mono ℝ hdiag (hv 0))
  have halt : (c + v 0) + (c + v 1) - (c + v 2) - (c + v 3) =
      v 0 + v 1 - v 2 - v 3 := by abel
  have h := realFourCoordinateMap_decomposition C D ℓ hℓ (fun k => c + v k) hmem
  rw [halt, map_add, hz, add_zero] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MarkedLocalCoefficientValue
noncomputable section
namespace OAI

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t m : ℕ)
  (E : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)

theorem normalizedMarkedPhase_real_eq_zero_iff (hm : 0 < m)
    (z : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    torusPhaseLinear (normalizedMarkedPhase F v w marked t m) z = 0 ↔
      z ∈ (markedQuotientPolynomialAlgebra F v w marked t).toSubmodule.baseChange ℝ := by
  have hker : LinearMap.ker (normalizedMarkedPhase F v w marked t m).toLinearMap =
      LinearMap.ker (markedQuotientPhase F v w marked t).toLinearMap := by
    ext x
    change normalizedMarkedPhase F v w marked t m x = 0 ↔ markedQuotientPhase F v w marked t x = 0
    rw [normalizedMarkedPhase_apply]
    simp [show (m : ℚ) ≠ 0 by exact_mod_cast hm.ne']
  let e := ((RationalTorus.basis t).baseChange ℝ).equivFun
  change e ((normalizedMarkedPhase F v w marked t m).toLinearMap.baseChange ℝ z) = 0 ↔
    z ∈ (LinearMap.ker (markedQuotientPhase F v w marked t).toLinearMap).baseChange ℝ
  rw [← hker, realification_ker, LinearMap.mem_ker]
  constructor
  · intro hz
    exact e.injective (hz.trans (e.map_zero).symm)
  · intro hz
    rw [hz, map_zero]

noncomputable def normalizedMarkedRetraction (g : E.RealGroup) : E.RealGroup :=
  realMarkedParameterElement F v w marked hw hv t
    ((m : ℝ) • -(torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord)) * g

theorem normalizedMarkedRetraction_phase (hm : 0 < m) (g : E.RealGroup) :
    torusPhaseLinear (normalizedMarkedPhase F v w marked t m)
      (normalizedMarkedRetraction F v w marked hw hv t m E g).coord = 0 := by
  unfold normalizedMarkedRetraction
  rw [torusPhaseLinear_mul E]
  change torusPhaseLinear (normalizedMarkedPhase F v w marked t m)
    (realMarkedParameterDirection F v w marked t
      ((m : ℝ) • -(torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord))) +
        torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord = 0
  rw [normalizedMarkedPhase_real_scaled_parameter F v w marked t m hm]
  exact neg_add_cancel _

theorem normalizedMarkedRetraction_pure (hm : 0 < m) (g : E.RealGroup) :
    (normalizedMarkedRetraction F v w marked hw hv t m E g).coord ∈
      (markedQuotientPolynomialAlgebra F v w marked t).toSubmodule.baseChange ℝ :=
  (normalizedMarkedPhase_real_eq_zero_iff F v w marked t m hm _).mp
    (normalizedMarkedRetraction_phase F v w marked hw hv t m E hm g)

theorem normalizedMarkedRetraction_right_mul (g h : E.RealGroup)
    (hh : torusPhaseLinear (normalizedMarkedPhase F v w marked t m) h.coord = 0) :
    normalizedMarkedRetraction F v w marked hw hv t m E (g * h) =
      normalizedMarkedRetraction F v w marked hw hv t m E g * h := by
  unfold normalizedMarkedRetraction
  rw [torusPhaseLinear_mul E, hh, add_zero]
  exact (mul_assoc _ _ _).symm

theorem normalizedMarkedRetraction_scaled_parameter (hm : 0 < m) (a : Fin t → ℝ) (g : E.RealGroup)
    (hg : torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord = 0) :
    normalizedMarkedRetraction F v w marked hw hv t m E
      (realMarkedParameterElement F v w marked hw hv t ((m : ℝ) • a) * g) = g := by
  have hphase : torusPhaseLinear (normalizedMarkedPhase F v w marked t m)
      (realMarkedParameterElement F v w marked hw hv t ((m : ℝ) • a) * g).coord = a := by
    rw [torusPhaseLinear_mul E, hg, add_zero]
    exact normalizedMarkedPhase_real_scaled_parameter F v w marked t m hm a
  unfold normalizedMarkedRetraction
  rw [hphase, smul_neg, ← realMarkedParameterElement_inv]
  exact inv_mul_cancel_left _ _

end Erdos3

end

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d e u : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t m : ℕ) (hm : 0 < m)
  (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)

noncomputable def normalizedMarkedPureRetraction (g : D.RealGroup) :
    realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t) :=
  ⟨normalizedMarkedRetraction F v w marked hw hv t m D g,
    normalizedMarkedRetraction_pure F v w marked hw hv t m D hm g⟩

variable (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
  (E : RationalFilteredNilmanifold (L ⧸ J) u e)
  (hmap : ∀ z : D.RealGroup, z ∈ D.realLattice →
    (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice)

noncomputable def markedLocalCoefficientValue (V : E.Space → ℂ) (g : D.RealGroup) : ℂ :=
  V (markedPureSpaceMap F v w marked t D J hJ E 0 hmap
    (QuotientGroup.mk (normalizedMarkedPureRetraction F v w marked hw hv t m hm D g)))

theorem markedLocalCoefficientValue_apply (V : E.Space → ℂ) (g : D.RealGroup) :
    markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V g =
      V (QuotientGroup.mk (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ
        (normalizedMarkedRetraction F v w marked hw hv t m D g).coord⟩ : E.RealGroup)) := rfl

theorem markedLocalCoefficientValue_scaled_parameter (V : E.Space → ℂ) (a : Fin t → ℝ) (g : D.RealGroup)
    (hg : torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord = 0) :
    markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V
      (realMarkedParameterElement F v w marked hw hv t ((m : ℝ) • a) * g) =
      V (QuotientGroup.mk (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ g.coord⟩ : E.RealGroup)) := by
  rw [markedLocalCoefficientValue_apply, normalizedMarkedRetraction_scaled_parameter F v w marked hw hv t m D hm a g hg]

theorem markedLocalCoefficientValue_eq_on_small_cosets
    (hphase : ∀ z : D.filtration.Group, z ∈ D.lattice →
      IntegralVector (normalizedMarkedPhase F v w marked t m z.coord))
    (V : E.Space → ℂ) (g h : D.RealGroup)
    (hg : ∀ i, |torusPhaseLinear (normalizedMarkedPhase F v w marked t m) g.coord i| ≤ 1 / 4)
    (hh : ∀ i, |torusPhaseLinear (normalizedMarkedPhase F v w marked t m) h.coord i| ≤ 1 / 4)
    (heq : (QuotientGroup.mk g : D.Space) = QuotientGroup.mk h) :
    markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V g =
      markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V h := by
  let φ := normalizedMarkedPhase F v w marked t m
  let R := normalizedMarkedPureRetraction F v w marked hw hv t m hm D
  have hph : torusPhaseLinear φ g.coord = torusPhaseLinear φ h.coord :=
    torusPhaseLinear_eq_of_small D φ hphase g h hg hh heq
  have hdiff : (R g)⁻¹ * R h ∈ D.realLattice.comap
      (realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (markedQuotientPolynomialAlgebra F v w marked t)).subtype := by
    change (normalizedMarkedRetraction F v w marked hw hv t m D g)⁻¹ *
      normalizedMarkedRetraction F v w marked hw hv t m D h ∈ D.realLattice
    have hcalc : (normalizedMarkedRetraction F v w marked hw hv t m D g)⁻¹ *
        normalizedMarkedRetraction F v w marked hw hv t m D h = g⁻¹ * h := by
      dsimp only [φ] at hph
      unfold normalizedMarkedRetraction
      rw [hph]
      group
    rw [hcalc]
    exact QuotientGroup.eq.mp heq
  have hq : (QuotientGroup.mk (R g) : _ ⧸ D.realLattice.comap
      (realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (markedQuotientPolynomialAlgebra F v w marked t)).subtype) = QuotientGroup.mk (R h) :=
    QuotientGroup.eq.mpr hdiff
  exact congrArg (fun x => V (markedPureSpaceMap F v w marked t D J hJ E 0 hmap x)) hq

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MarkedLocalObservableMetric
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (t m : ℕ) (e : Basis (Fin d) ℚ (MarkedShiftQuotient F v w marked t))

theorem realMarkedParameterDirection_coordinate_norm_le {p : ℝ}
    (ht : (t : ℝ) ≤ p)
    (hdir : ∀ i j, rationalLogHeight
      (e.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p)
    (a : Fin t → ℝ) :
    ‖(e.baseChange ℝ).equivFun (realMarkedParameterDirection F v w marked t a)‖ ≤
      Real.exp (2 * p) * ‖a‖ := by
  have hentries (i : Fin t) (j : Fin d) :
      |(e.repr (markedQuotientDirection F v w marked t (Pi.single i 1)) j : ℝ)| ≤ Real.exp p := by
    have hi : (RationalTorus.basis t i : Fin t → ℚ) = Pi.single i 1 := Pi.basisFun_apply ℚ (Fin t) i
    have h := hdir i j
    rw [hi] at h
    exact (rational_abs_real_le_numerator _).trans ((rationalLogHeight_le_iff _ _).mp h).1
  have hnorm : ‖(e.baseChange ℝ).equivFun (realMarkedParameterDirection F v w marked t a)‖ ≤
      (t : ℝ) * ‖a‖ * Real.exp p := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    exact realMarkedParameterDirection_coordinate_le F v w marked t e a (norm_nonneg _)
      (fun i => by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i) hentries j
  apply hnorm.trans
  have ht' : (t : ℝ) ≤ Real.exp p := ht.trans (by linarith [Real.add_one_le_exp p])
  calc
    (t : ℝ) * ‖a‖ * Real.exp p ≤ Real.exp p * ‖a‖ * Real.exp p := by gcongr
    _ = Real.exp (2 * p) * ‖a‖ := by rw [show 2 * p = p + p by ring, Real.exp_add]; ring

theorem normalizedMarkedPhase_coordinate_norm_le {p : ℝ}
    (hd : (d : ℝ) ≤ p)
    (hphase : ∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (e j) i) ≤ p)
    (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    ‖torusPhaseLinear (normalizedMarkedPhase F v w marked t m) x‖ ≤
      Real.exp (2 * p) * ‖(e.baseChange ℝ).equivFun x‖ := by
  exact scalarExtension_coordinate_norm_le e (RationalTorus.basis t)
    (normalizedMarkedPhase F v w marked t m).toLinearMap
    (by simpa only [Fintype.card_fin] using hd)
    (fun i j => by
      change rationalLogHeight (normalizedMarkedPhase F v w marked t m (e j) i) ≤ p
      exact hphase i j) x

noncomputable def markedPhaseRemovalLinear :
    (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) →ₗ[ℝ]
      (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :=
  (realMarkedParameterDirection F v w marked t).comp
    ((m : ℝ) • (-torusPhaseLinear (normalizedMarkedPhase F v w marked t m)))

theorem markedPhaseRemovalLinear_apply (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    markedPhaseRemovalLinear F v w marked t m x =
      realMarkedParameterDirection F v w marked t
        ((m : ℝ) • -(torusPhaseLinear (normalizedMarkedPhase F v w marked t m) x)) := rfl

theorem markedPhaseRemovalLinear_coordinate_norm_le {p : ℝ}
    (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p) (hm : (m : ℝ) ≤ Real.exp p)
    (hdir : ∀ i j, rationalLogHeight
      (e.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p)
    (hphase : ∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (e j) i) ≤ p)
    (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    ‖(e.baseChange ℝ).equivFun (markedPhaseRemovalLinear F v w marked t m x)‖ ≤
      Real.exp (5 * p) * ‖(e.baseChange ℝ).equivFun x‖ := by
  rw [markedPhaseRemovalLinear_apply]
  apply (realMarkedParameterDirection_coordinate_norm_le F v w marked t e ht hdir _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg m), norm_neg]
  calc
    Real.exp (2 * p) * ((m : ℝ) * ‖torusPhaseLinear (normalizedMarkedPhase F v w marked t m) x‖) ≤
        Real.exp (2 * p) * (Real.exp p * (Real.exp (2 * p) * ‖(e.baseChange ℝ).equivFun x‖)) := by
      gcongr
      exact normalizedMarkedPhase_coordinate_norm_le F v w marked t m e hd hphase x
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

theorem markedPhaseRemovalLinear_coordinate_dist_le {p : ℝ}
    (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p) (hm : (m : ℝ) ≤ Real.exp p)
    (hdir : ∀ i j, rationalLogHeight
      (e.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p)
    (hphase : ∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (e j) i) ≤ p)
    (x y : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) :
    dist ((e.baseChange ℝ).equivFun (markedPhaseRemovalLinear F v w marked t m x))
      ((e.baseChange ℝ).equivFun (markedPhaseRemovalLinear F v w marked t m y)) ≤
      Real.exp (5 * p) * dist ((e.baseChange ℝ).equivFun x) ((e.baseChange ℝ).equivFun y) := by
  simpa only [map_sub, ← dist_eq_norm] using
    markedPhaseRemovalLinear_coordinate_norm_le F v w marked t m e hd ht hm hdir hphase (x - y)

variable (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)

theorem normalizedMarkedRetraction_coord (g : D.RealGroup) :
    (normalizedMarkedRetraction F v w marked hw hv t m D g).coord =
      lieBCH (s + 1) (markedPhaseRemovalLinear F v w marked t m g.coord) g.coord := rfl

theorem normalizedMarkedRetraction_coordinate_dist_le {p B : ℝ} {H : ℕ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p) (hm : (m : ℝ) ≤ Real.exp p)
    (hdir : ∀ i j, rationalLogHeight
      (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p)
    (hphase : ∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (D.basis j) i) ≤ p)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    (hB : 1 ≤ B) (g h : D.RealGroup)
    (hg : ‖(D.basis.baseChange ℝ).equivFun g.coord‖ ≤ B)
    (hh : ‖(D.basis.baseChange ℝ).equivFun h.coord‖ ≤ B) :
    dist ((D.basis.baseChange ℝ).equivFun (normalizedMarkedRetraction F v w marked hw hv t m D g).coord)
      ((D.basis.baseChange ℝ).equivFun (normalizedMarkedRetraction F v w marked hw hv t m D h).coord) ≤
      (bchBoxCoordinateBound (s + 1) d H (Real.exp (5 * p) * B) * Real.exp (5 * p)) *
        dist ((D.basis.baseChange ℝ).equivFun g.coord) ((D.basis.baseChange ℝ).equivFun h.coord) := by
  let A := Real.exp (5 * p)
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  have hBA : B ≤ A * B := by nlinarith
  have hbox (x : D.RealGroup) (hx : ‖(D.basis.baseChange ℝ).equivFun x.coord‖ ≤ B) :
      ‖(D.basis.baseChange ℝ).equivFun (markedPhaseRemovalLinear F v w marked t m x.coord)‖ ≤ A * B :=
    (markedPhaseRemovalLinear_coordinate_norm_le F v w marked t m D.basis hd ht hm hdir hphase x.coord).trans
      (mul_le_mul_of_nonneg_left hx (Real.exp_nonneg _))
  rw [normalizedMarkedRetraction_coord, normalizedMarkedRetraction_coord, mul_assoc]
  have hbch := lieBCH_pair_coordinate_dist_le (s := s + 1)
    (D.basis.baseChange ℝ) (lieStructureConstants D.basis)
    (fun i j k => (realLieBasis_structure D.basis i j k).symm) hc
    _ _ _ _ (hB.trans hBA) (by positivity)
    (hbox g hg) (hg.trans hBA) (hbox h hh) (hh.trans hBA)
    (markedPhaseRemovalLinear_coordinate_dist_le F v w marked t m D.basis hd ht hm hdir hphase _ _)
    (le_mul_of_one_le_left dist_nonneg hA)
  simpa only [Fintype.card_fin] using hbch

theorem normalizedMarkedRetraction_coordinate_norm_le {p B : ℝ} {H : ℕ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p) (hm : (m : ℝ) ≤ Real.exp p)
    (hdir : ∀ i j, rationalLogHeight
      (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p)
    (hphase : ∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (D.basis j) i) ≤ p)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    (hB : 1 ≤ B) (g : D.RealGroup)
    (hg : ‖(D.basis.baseChange ℝ).equivFun g.coord‖ ≤ B) :
    ‖(D.basis.baseChange ℝ).equivFun (normalizedMarkedRetraction F v w marked hw hv t m D g).coord‖ ≤
      (bchBoxCoordinateBound (s + 1) d H (Real.exp (5 * p) * B) * Real.exp (5 * p)) * B := by
  have hzero : normalizedMarkedRetraction F v w marked hw hv t m D 1 = 1 := by
    apply NilpotentLieBCHGroup.ext
    rw [normalizedMarkedRetraction_coord, coord_one, map_zero,
      lieBCH_zero_left D.filtration.realification.lowerCentralSeries_eq_bot]
  have h := normalizedMarkedRetraction_coordinate_dist_le F v w marked t m hw hv D
    hp hd ht hm hdir hphase hc hB g 1 hg (by simpa using (show (0 : ℝ) ≤ B by linarith))
  rw [hzero, coord_one, map_zero, dist_zero_right, dist_zero_right] at h
  exact h.trans (mul_le_mul_of_nonneg_left hg (mul_nonneg
    (bchBoxCoordinateBound_nonneg _ _ _ (mul_nonneg (Real.exp_nonneg _) (by linarith))) (Real.exp_nonneg _)))

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

noncomputable def markedRetractionBoxConstant (s d H : ℕ) (p : ℝ) (B : ℝ≥0) : ℝ≥0 :=
  ⟨bchBoxCoordinateBound (s + 1) d H (Real.exp (5 * p) * B) * Real.exp (5 * p),
    mul_nonneg (bchBoxCoordinateBound_nonneg _ _ _ (mul_nonneg (Real.exp_nonneg _) B.coe_nonneg))
      (Real.exp_nonneg _)⟩

noncomputable def markedEvaluationBoxRadius (s d H : ℕ) (p : ℝ) (B : ℝ≥0) : ℝ≥0 :=
  ⟨Real.exp (2 * p), Real.exp_nonneg _⟩ * markedRetractionBoxConstant s d H p B * B + 1

noncomputable def markedLocalBoxConstant (s d H u e Ht : ℕ) (p : ℝ) (B ℓ : ℝ≥0) : ℝ≥0 :=
  ℓ * bchBoxMetricConstant u e Ht (markedEvaluationBoxRadius s d H p B) *
    ⟨Real.exp (2 * p), Real.exp_nonneg _⟩ * markedRetractionBoxConstant s d H p B

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d e u : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t m : ℕ) (hm : 0 < m)
  (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)
  (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
  (E : RationalFilteredNilmanifold (L ⧸ J) u e)
  (hmap : ∀ z : D.RealGroup, z ∈ D.realLattice →
    (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice)

theorem markedLocalCoefficientValue_norm_le (V : E.Space → ℂ) (hV : ∀ x, ‖V x‖ ≤ 1) (g : D.RealGroup) :
    ‖markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V g‖ ≤ 1 := hV _

variable [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ J))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ J))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ J))] [T2Space (ℝ ⊗[ℚ] (L ⧸ J))]

theorem markedLocalCoefficientValue_coordinate_dist_le {p : ℝ} {H Ht : ℕ}
    (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (ht : (t : ℝ) ≤ p) (hmp : (m : ℝ) ≤ Real.exp p)
    (hdir : ∀ i j, rationalLogHeight
      (D.basis.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j) ≤ p)
    (hphase : ∀ i j, rationalLogHeight (normalizedMarkedPhase F v w marked t m (D.basis j) i) ≤ p)
    (heval : ∀ i j, rationalLogHeight (E.basis.repr
      (markedBaseEvaluation F v w marked t J hJ 0 (D.basis j)) i) ≤ p)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants D.basis i j k) H)
    (hct : ∀ i j k, RationalHeightLE (lieStructureConstants E.basis i j k) Ht)
    (B ℓ : ℝ≥0) (hB : 1 ≤ B) (V : E.Space → ℂ)
    (hV : letI := E.metricSpace; LipschitzWith ℓ V)
    (g h : D.RealGroup)
    (hg : ‖(D.basis.baseChange ℝ).equivFun g.coord‖ ≤ B)
    (hh : ‖(D.basis.baseChange ℝ).equivFun h.coord‖ ≤ B) :
    dist (markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V g)
      (markedLocalCoefficientValue F v w marked hw hv t m hm D J hJ E hmap V h) ≤
        markedLocalBoxConstant s d H u e Ht p B ℓ *
          dist ((D.basis.baseChange ℝ).equivFun g.coord) ((D.basis.baseChange ℝ).equivFun h.coord) := by
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  let := E.metricSpace
  let q := markedBaseEvaluation F v w marked t J hJ 0
  let a (x : D.RealGroup) : E.RealGroup :=
    ⟨q.baseChange ℝ (normalizedMarkedRetraction F v w marked hw hv t m D x).coord⟩
  let R := markedRetractionBoxConstant s d H p B
  let T := markedEvaluationBoxRadius s d H p B
  let Δ := dist ((D.basis.baseChange ℝ).equivFun g.coord) ((D.basis.baseChange ℝ).equivFun h.coord)
  have hT : 1 ≤ T := by
    dsimp only [T, markedEvaluationBoxRadius]
    exact le_add_of_nonneg_left (by positivity)
  have hB' : (1 : ℝ) ≤ B := hB
  have hnorm (x : D.RealGroup) (hx : ‖(D.basis.baseChange ℝ).equivFun x.coord‖ ≤ B) :
      ‖(E.basis.baseChange ℝ).equivFun (a x).coord‖ ≤ T := by
    have hr := normalizedMarkedRetraction_coordinate_norm_le F v w marked t m hw hv D
      hp hd ht hmp hdir hphase hc hB' x hx
    have he := scalarExtension_coordinate_norm_le D.basis E.basis q
      (by simpa only [Fintype.card_fin] using hd) heval
      (normalizedMarkedRetraction F v w marked hw hv t m D x).coord
    change ‖(E.basis.baseChange ℝ).equivFun (a x).coord‖ ≤
      Real.exp (2 * p) * (R : ℝ) * B + 1
    calc
      _ ≤ Real.exp (2 * p) * ‖(D.basis.baseChange ℝ).equivFun
          (normalizedMarkedRetraction F v w marked hw hv t m D x).coord‖ := he
      _ ≤ Real.exp (2 * p) * ((R : ℝ) * B) := mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)
      _ ≤ _ := by ring_nf; linarith
  have hevaldist : dist ((E.basis.baseChange ℝ).equivFun (a g).coord)
      ((E.basis.baseChange ℝ).equivFun (a h).coord) ≤ Real.exp (2 * p) * (R : ℝ) * Δ := by
    have hr := normalizedMarkedRetraction_coordinate_dist_le F v w marked t m hw hv D
      hp hd ht hmp hdir hphase hc hB' g h hg hh
    have he := scalarExtension_coordinate_dist_le D.basis E.basis q
      (by simpa only [Fintype.card_fin] using hd) heval
      (normalizedMarkedRetraction F v w marked hw hv t m D g).coord
      (normalizedMarkedRetraction F v w marked hw hv t m D h).coord
    exact he.trans ((mul_le_mul_of_nonneg_left hr (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hgroup : dist (a g) (a h) ≤ bchBoxMetricConstant u e Ht T * (Real.exp (2 * p) * (R : ℝ) * Δ) := by
    have hb := dist_le_bchBoxMetricConstant (E.basis.baseChange ℝ) (lieStructureConstants E.basis)
      (fun i j k => (realLieBasis_structure E.basis i j k).symm) hct T hT
      (show 0 ≤ Real.exp (2 * p) * (R : ℝ) * Δ by dsimp [Δ]; positivity) (a g) (a h)
      (fun i => by
        calc
          _ ≤ ‖(E.basis.baseChange ℝ).equivFun (a g).coord‖ := by
            simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using
              norm_le_pi_norm ((E.basis.baseChange ℝ).equivFun (a g).coord) i
          _ ≤ T := hnorm g hg)
      (fun i => by
        calc
          _ ≤ ‖(E.basis.baseChange ℝ).equivFun (a h).coord‖ := by
            simpa only [Real.norm_eq_abs, Basis.equivFun_apply] using
              norm_le_pi_norm ((E.basis.baseChange ℝ).equivFun (a h).coord) i
          _ ≤ T := hnorm h hh)
      (fun i => by
        calc
          _ ≤ dist ((E.basis.baseChange ℝ).equivFun (a g).coord)
              ((E.basis.baseChange ℝ).equivFun (a h).coord) := by
            simpa only [Real.dist_eq, Basis.equivFun_apply] using
              dist_le_pi_dist ((E.basis.baseChange ℝ).equivFun (a g).coord)
                ((E.basis.baseChange ℝ).equivFun (a h).coord) i
          _ ≤ _ := hevaldist)
    simpa only [Fintype.card_fin] using hb
  have hproj := quotientMetricSpace_lipschitz_mk (E.basis.baseChange ℝ) E.realLattice E.realLattice_closed_discrete.1
  have hvalue := (hV.comp hproj).dist_le_mul (a g) (a h)
  simp only [Function.comp_apply, mul_one] at hvalue
  change dist (V (QuotientGroup.mk (a g))) (V (QuotientGroup.mk (a h))) ≤ _
  apply hvalue.trans
  apply (mul_le_mul_of_nonneg_left hgroup ℓ.coe_nonneg).trans_eq
  change (ℓ : ℝ) * ((bchBoxMetricConstant u e Ht T : ℝ) * (Real.exp (2 * p) * (R : ℝ) * Δ)) =
    (((ℓ : ℝ) * (bchBoxMetricConstant u e Ht T : ℝ) * Real.exp (2 * p)) * (R : ℝ)) * Δ
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MarkedShiftLattice
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
  {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hF hω hH hc hgen in
theorem exists_markedShiftQuotient_integral_model (t l : ℕ) (hl : 0 < l) :
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∃ m : ℕ, m ≤ finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ∧
      ∃ q : ℕ, q ≤ d ∧ ∃ B : ℕ, 0 < B ∧ l ∣ B ∧
        B ≤ bchIntegralDenominatorBound (s + 1) *
          markedQuotientHeight s (Fintype.card ι) a d m q H ^ (q ^ 3) * l ∧
        ∃ D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) q,
          ∃ M : D.MultidegreeStructure (mixedCorrelationDegree s),
            M.filtration = markedShiftMultidegree F v w marked hw hv t ∧ D.grid = B ∧
            bchSubgroupCoordinates D.basis D.lattice = scaledIntegerGrid B ∧
            ∀ p : ℝ, (q : ℝ) ≤ p → (B : ℝ) ≤ Real.exp p →
              (markedQuotientHeight s (Fintype.card ι) a d m q H : ℝ) ≤ Real.exp p →
              M.ComplexityLE p := by
  classical
  obtain ⟨m, hm, q, hq, f, hstructure, hlayers⟩ :=
    exists_markedShiftQuotient_bounded_data F b ω hF hω v w marked hw hv hH hc hgen t
  choose c hcoords using hlayers
  let M₀ := markedShiftMultidegree F v w marked hw hv t
  obtain ⟨B, hB, hdiv, hbound, D, M, hMF, _, hgrid, hcoord, hcomplex⟩ :=
    M₀.exists_bounded_integral_model f c hcoords hstructure l hl
  exact ⟨m, hm, q, hq, B, hB, hdiv, hbound, D, M, hMF, hgrid, hcoord, hcomplex⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreeCoefficientCorrectionControl
noncomputable section
namespace OAI

section

namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N n : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
  (T : E.DegreeRankStructure r) (hT : T.filtration = D.coefficientFreeFiltration)

include T hT

theorem exists_native_freeCoefficientPolynomialOrbit
    (v : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ d, v d ∈ (D.coefficientFreeSpan d).baseChange ℝ) :
    ∃ u : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      u.log = positiveUnivariate v ∧
      E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 := by
  have hfil := D.coefficientFreeRealFiltration_eq_native E T hT
  have hlayer (d : Fin s) : v d ∈ E.filtration.realification.layer (d.val + 1) := by
    rw [← hfil]
    change v d ∈ (D.coefficientFreeFiltration.layer (d.val + 1) 0).baseChange ℝ
    rw [D.coefficientFreeFiltration.rank_zero_eq_one]
    exact Submodule.baseChange_mono ℝ (D.coefficientFreeSpan_le_layer d) (hv d)
  have hadapt : E.filtration.realification.Adapted (fun _ : Unit => 1)
      (positiveUnivariate v) := by
    apply (E.filtration.realification.adapted_iff_coefficients _ _).mpr
    apply positiveUnivariate_coefficients_mem
    intro d
    simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using hlayer d
  let u := NilpotentLieFiltration.polynomialOrbitOfLog (positiveUnivariate v) hadapt
  refine ⟨u, rfl, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change eval (fun _ : Unit => (0 : ℚ)) (positiveUnivariate v) = 0
  rw [eval_zero_eq_coefficient, positiveUnivariate_zero]

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N n : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
  (T : E.DegreeRankStructure r) (hT : T.filtration = D.coefficientFreeFiltration)

include T hT

theorem exists_native_freeCoefficient_corrections
    (γ e q : Fin s → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hγ : ∀ d, γ d ∈ (D.coefficientFreeSpan d).baseChange ℝ)
    (he : ∀ d, e d ∈ (D.coefficientFreeSpan d).baseChange ℝ)
    (hq : ∀ d, q d ∈ (D.coefficientFreeSpan d).baseChange ℝ)
    (l : Fin s → ℕ) (hl : ∀ d, 0 < l d) {L : ℝ}
    (hlb : ∀ d, (l d : ℝ) ≤ Real.exp L)
    (herr : ∀ d, ‖(E.basis.baseChange ℝ).equivFun (e d)‖ ≤
      Real.exp L / (N : ℝ) ^ (d.val + 1))
    (hgrid : ∀ d, (E.basis.baseChange ℝ).equivFun (q d) ∈ realDenominatorGrid (l d)) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((s : ℝ) * L) ∧ (∀ d, l d ∣ m) ∧
      ∃ Γ ε ρ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
        Γ.log = positiveUnivariate γ ∧ ε.log = positiveUnivariate e ∧
        ρ.log = positiveUnivariate q ∧
        E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 Γ = 1 ∧
        E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
        E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ρ = 1 ∧
        CoefficientBound (E.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
          (Real.exp L) ε.log ∧
        CoefficientGrid (E.basis.baseChange ℝ) m ρ.log := by
  classical
  obtain ⟨Γ, hΓ, hΓ0⟩ := D.exists_native_freeCoefficientPolynomialOrbit E T hT γ hγ
  obtain ⟨ε, hε, hε0⟩ := D.exists_native_freeCoefficientPolynomialOrbit E T hT e he
  obtain ⟨ρ, hρ, hρ0⟩ := D.exists_native_freeCoefficientPolynomialOrbit E T hT q hq
  let m := ∏ d, l d
  have hm : 0 < m := Finset.prod_pos (fun d _ => hl d)
  have hdiv (d : Fin s) : l d ∣ m := Finset.dvd_prod_of_mem l (Finset.mem_univ d)
  have hmb : (m : ℝ) ≤ Real.exp ((s : ℝ) * L) := by
    change ((∏ d, l d : ℕ) : ℝ) ≤ _
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _d : Fin s, Real.exp L :=
        Finset.prod_le_prod₀ (fun d _ => Nat.cast_nonneg (l d)) (fun d _ => hlb d)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
  refine ⟨m, hm, hmb, hdiv, Γ, ε, ρ, hΓ, hε, hρ, hΓ0, hε0, hρ0, ?_, ?_⟩
  · rw [hε]
    apply positiveUnivariate_coefficientBound (E.basis.baseChange ℝ) e
      (fun _ : Unit => (N : ℝ)) (fun _ => by exact_mod_cast NeZero.pos N) (Real.exp_pos L).le
    intro d
    simpa only [monomialScale, Finsupp.prod_single_index, pow_zero] using herr d
  · rw [hρ]
    apply positiveUnivariate_coefficientGrid
    intro d
    exact realDenominatorGrid_subset_of_dvd (hl d) (hdiv d) (hgrid d)

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialOrbitLogSum
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s} {w : σ → ℕ}

noncomputable def PolynomialOrbit.logSum (g h : F.PolynomialOrbit w) : F.PolynomialOrbit w :=
  ⟨⟨g.log + h.log⟩, (F.adaptedLieSubalgebra w).add_mem g.property h.property⟩

@[simp] theorem PolynomialOrbit.logSum_log (g h : F.PolynomialOrbit w) :
    (g.logSum h).log = g.log + h.log := rfl

theorem PolynomialOrbit.logSum_normalized (g h : F.PolynomialOrbit w)
    (hg : F.polynomialOrbitEval w 0 g = 1) (hh : F.polynomialOrbitEval w 0 h = 1) :
    F.polynomialOrbitEval w 0 (g.logSum h) = 1 := by
  rw [F.polynomialOrbitEval_zero_iff_coefficient_zero] at hg hh ⊢
  simp only [logSum_log, map_add, Finsupp.add_apply, hg, hh, add_zero]

end Erdos3.NilpotentLieFiltration

end

end OAI
end

