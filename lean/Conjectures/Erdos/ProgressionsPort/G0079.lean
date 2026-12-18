import Conjectures.Erdos.ProgressionsPort.G0074
import Conjectures.Erdos.ProgressionsPort.G0076
import Conjectures.Erdos.ProgressionsPort.G0077

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Nilpotent.PreparedDilationNiltest
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

variable {σ L I : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
  [Fintype I] {s d r n : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d} {bound : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (M : D.MultidegreeStructure bound) (q : ℤ) (hs : ∑ j, bound j = s + 1)
  (E : RationalFilteredNilmanifold (M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) (s + 1) r)
  (hEF : E.filtration = M.filtration.ordinary.dilationPairFiltration (q : ℚ))
  (hEL : E.lattice = M.dilationPairLattice (q : ℚ))
  [TopologicalSpace (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra (q : ℚ))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra (q : ℚ))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra (q : ℚ))]
  [T2Space (ℝ ⊗[ℚ] M.filtration.ordinary.dilationPairSubalgebra (q : ℚ))]
  (Q : RationalFilteredNilmanifold
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  (hQF : Q.filtration = E.filtration.quotientTop)
  (hQL : Q.lattice = E.lattice.map
    (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) (t := s) le_rfl))
  [TopologicalSpace (ℝ ⊗[ℚ]
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ]
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ]
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ]
    ((M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)) ⧸ E.filtration.layerIdeal (s + 1)))]

include hs hEF hEL hQF hQL

theorem exists_prepared_dilation_niltest {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hheight : ∀ j a k, rationalLogHeight
      (D.basis.repr (M.filtration.ordinary.dilationPairProjection (q : ℚ) j (E.basis a)) k) ≤ p)
    (hQ : Q.GeometryComplexityLE p)
    (hq : ∀ j k, rationalLogHeight
      (Q.basis.repr (lieQuotientMap (E.filtration.layerIdeal (s + 1)) (E.basis k)) j) ≤ p)
    (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
    (g : M.filtration.realification.PolynomialOrbit) (ε γ : D.RealGroup)
    (hγ : γ ∈ D.realLattice) (hfactor : M.filtration.realification.polynomialOrbitEval 0 g = ε * γ)
    (A : ℝ≥0) (hA : (A : ℝ) ≤ Real.exp p)
    (hε : letI := D.metricSpace; LipschitzWith A (fun x : D.Space => ε • x))
    (a₀ : I) (a : Fin (q ^ (s + 1)).natAbs → I) :
    ∃ T : Q.Niltest (fun _ : σ => 1), T.normBound = 1 ∧
      T.ComplexityLE (DilationBudget.total (s + 1) q (MultilinearityBudget.reconstructionExponent s) p) ∧
      Q.filtration.realification.polynomialOrbitEval _ 0 T.orbit = 1 ∧
      ∀ x, T.eval x =
        V.observable a₀ (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval
          (fun i => q * x i) g)) *
        star (signedTensorProduct (q ^ (s + 1)) (fun j => V.observable (a j)
          (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval x g)))) := by
  let H := ⌈Real.exp p⌉₊
  let B : ℝ≥0 := ((q ^ (s + 1)).natAbs + 1 : ℝ≥0) *
    (V.lipBound * (A * ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩))
  have hLip : letI := E.metricSpace
      LipschitzWith B (M.dilationObservable (q : ℚ) E hEL (q ^ (s + 1)) ε
        (V.observable a₀) (fun j => V.observable (a j))) :=
    M.dilationObservable_lipschitz (q : ℚ) E hEL hp hD hE hheight
      (q ^ (s + 1)) ε (V.observable a₀) (fun j => V.observable (a j)) V.lipBound A
      (V.norm a₀) (fun j => V.norm (a j)) (V.lipschitz a₀) (fun j => V.lipschitz (a j)) hε
  obtain ⟨T, hTn, hTl, hTzero, hTe⟩ := M.exists_dilation_niltest_of_data q hs E hEF hEL Q hQF hQL
    (one_le_ceil_exp p) (fun j k => rationalHeightLE_ceil_exp (hq j k))
    (fun j k l => rationalHeightLE_ceil_exp (hQ.2.2.1 j k l)) V g ε γ hγ hfactor a₀ a B hLip
  have hB : (B : ℝ) ≤ Real.exp (DilationBudget.reconstruction (s + 1) q p) := by
    change (((q ^ (s + 1)).natAbs : ℝ) + 1) *
      (V.lipBound * (A * Real.exp ((p + 3) ^ 2))) ≤ _
    exact DilationBudget.observable_bound (s + 1) q hp V.lipBound A V.lip_bound hA
  exact ⟨T, hTn, DilationBudget.niltest_complexity Q T (s + 1) q r H B hp hQ hE.1
    (ceil_exp_le_exp_add_one hp) hB hTn hTl, hTzero, hTe⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MultidegreeIntegerTranslation
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct BigOperators

theorem exists_integer_translation_equivalence_budget (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {I σ : Type*}
      [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d) {p : ℝ}
      (V : D.UnitVerticalObservable (D.filtration.realification.subgroup (s + 1)) I p)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : σ => 1)),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card I : ℝ) ≤ Real.exp p →
      ∀ a b : σ → ℤ,
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun i x => V.observable i (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitEval (fun _ : σ => 1) (x + a) g)))
        (fun i x => V.observable i (QuotientGroup.mk
          (D.filtration.realification.polynomialOrbitEval (fun _ : σ => 1) (x + b) g))) := by
  obtain ⟨A, _, hexpand⟩ := exists_shifted_product_expansion s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + X + 4)
  refine ⟨C, hC, ?_⟩
  intro L I σ _ _ _ _ _ _ _ d D p V g hp hD hI a b
  let r := (p + A) ^ A
  let q := r + p + 4
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hrq : r ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := hp.trans hpq
  have hbound : q ≤ (p + C) ^ C := by
    simpa [q, r, X, Polynomial.eval₂_pow] using hbudget p hp
  have hd := hI.trans (Real.exp_le_exp.mpr (hpq.trans hbound))
  let : FiniteDimensional ℚ L := D.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] D.filtration.squareLieSubalgebra) :=
    realification_moduleTopology_t2 (Module.finBasis ℚ D.filtration.squareLieSubalgebra)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1))) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1))) :=
    realification_moduleTopology_t2 (Module.finBasis ℚ (D.filtration.squareLieSubalgebra ⧸
      D.filtration.squareFiltration.layerIdeal (s + 1)))
  refine ⟨hd, hd, ?_⟩
  intro i j
  obtain ⟨n, Q, S, _, hSc, hSe⟩ := hexpand D V g hp hD (fun _ => Nat.zero_lt_one) i j a b
  have hcard : (Fintype.card (Fin 4) : ℝ) ≤ Real.exp q := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have h4 : 4 ≤ q := by dsimp [q]; linarith
    linarith [Real.add_one_le_exp q]
  have hcost : (∑ k, ‖polarizationWeight k‖) ≤ Real.exp q := by
    rw [polarizationWeight_cost]
    exact Real.one_le_exp hq
  exact ⟨(NativeIntegerExpansion.ofFamily Q S polarizationWeight hcard
    (fun k => (hSc k).mono hrq) hcost hSe).mono hbound⟩

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_multidegree_integer_translation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] (bound : σ → ℕ),
      (∑ i, bound i) = s + 1 → ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
      (a b : σ → ℤ), NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun i x => W.eval i (x + a)) (fun i x => W.eval i (x + b)) := by
  obtain ⟨C, hC, htranslate⟩ := UnitVerticalObservable.exists_integer_translation_equivalence_budget s
  refine ⟨C, hC, ?_⟩
  intro σ _ bound hdegree p W a b
  rw [← hdegree] at htranslate
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let U : W.model.UnitVerticalObservable
      (W.model.filtration.realification.subgroup (∑ i, bound i)) (Fin W.outputDim) p :=
    { W.vertical with
      vertical := fun i z hz x => W.vertical.vertical i z (W.multi.realSubgroup_top.symm ▸ hz) x
      integral := fun z hz hL => W.vertical.integral z (W.multi.realSubgroup_top.symm ▸ hz) hL }
  have hI : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have E := htranslate W.model U (W.multi.orbitToOrdinary W.orbit) hp W.complexity.1 hI a b
  have heval (i : Fin W.outputDim) (x : σ → ℤ) :
      U.observable i (QuotientGroup.mk
        (W.model.filtration.realification.polynomialOrbitEval (fun _ => 1) x
          (W.multi.orbitToOrdinary W.orbit))) = W.eval i x := by
    rw [W.multi.orbitToOrdinary_eval]
    rfl
  simpa only [heval] using E

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RefilteredReconstructionDiagram
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {ι : Type*} [Fintype ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

noncomputable def refilteredReconstructionMap (a : ι)
    (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) :
    let H := (pi D).filtration.gradedRefiltrationSubalgebra W
    H →ₗ⁅ℚ⁆ (H ⧸ ((pi D).filtration.gradedRefiltration W).layerIdeal s) ×
      (∀ i : {i : ι // i ≠ a}, L i.val) :=
  (lieQuotientMap (((pi D).filtration.gradedRefiltration W).layerIdeal s)).prod
    (liePiMap (fun i : {i : ι // i ≠ a} =>
      (liePiEval i.val).comp ((pi D).filtration.gradedRefiltrationSubalgebra W).incl))

theorem refilteredReconstructionMap_real_kernel (a : ι)
    (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
    (x : ℝ ⊗[ℚ] (pi D).filtration.gradedRefiltrationSubalgebra W) :
    realificationLieHom (refilteredReconstructionMap D a W) x = 0 ↔
      realificationLieHom ((pi D).filtration.gradedRefiltrationSubalgebra W).incl x ∈
        (pi D).filtration.realGradedRefiltrationLayer W s ∧
      ∀ i, i ≠ a → realificationLieHom (liePiEval i)
        (realificationLieHom ((pi D).filtration.gradedRefiltrationSubalgebra W).incl x) = 0 := by
  classical
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I := ((pi D).filtration.gradedRefiltration W).layerIdeal s
  let other := liePiMap (fun i : {i : ι // i ≠ a} => (liePiEval i.val).comp H.incl)
  have hquot : realificationLieHom (lieQuotientMap I) x = 0 ↔
      realificationLieHom H.incl x ∈ (pi D).filtration.realGradedRefiltrationLayer W s := by
    change I.toSubmodule.mkQ.baseChange ℝ x = 0 ↔ _
    rw [realification_mkQ_eq_zero_iff]
    exact (pi D).filtration.mem_native_refiltration_layer W s x
  have hcomp (i : ι) : realificationLieHom ((liePiEval i).comp H.incl) x =
      realificationLieHom (liePiEval i) (realificationLieHom H.incl x) := by
    change (((liePiEval i).toLinearMap.comp H.incl.toLinearMap).baseChange ℝ) x = _
    rw [LinearMap.baseChange_comp]
    rfl
  have hother : realificationLieHom other x = 0 ↔
      ∀ i, i ≠ a → realificationLieHom (liePiEval i) (realificationLieHom H.incl x) = 0 := by
    rw [realification_liePiMap_eq_zero_iff (fun i : {i : ι // i ≠ a} => (D i.val).basis)]
    constructor
    · intro h i hi
      exact (hcomp i) ▸ h ⟨i, hi⟩
    · intro h i
      exact (hcomp i.val).symm ▸ h i.val i.property
  have hpair := realification_prod_eq_zero_iff (lieQuotientMap I).toLinearMap other.toLinearMap x
  exact hpair.trans (and_congr hquot hother)

end Erdos3.RationalFilteredNilmanifold

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial
open scoped TensorProduct

theorem exists_native_refiltered_quotient_orbits {L σ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L (s + 1))
    (W : LieSubalgebra ℚ F.AssociatedGraded) (w : σ → ℕ) (hw : ∀ i, 0 < w i)
    (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer W (Finsupp.weight w α))
    (hzero : coefficients p 0 = 0) :
    ∃ (q : (F.gradedRefiltration W).realification.PolynomialOrbit w)
      (qbar : (F.gradedRefiltration W).quotientTop.realification.PolynomialOrbit w),
      VectorPolynomial.map
        (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
        q.log = p ∧ coefficients q.log 0 = 0 ∧ DegreeLE w s qbar.log ∧
      ∀ x, (F.gradedRefiltration W).quotientTop.realification.polynomialOrbitEval w x qbar =
        (F.gradedRefiltration W).realQuotientStepHom
          ((F.gradedRefiltration W).layerIdeal (s + 1)) le_rfl
          ((F.gradedRefiltration W).realification.polynomialOrbitEval w x q) := by
  obtain ⟨q, hq, hz⟩ := F.exists_native_refiltered_orbit W w hw p hp hzero
  let qbar := (F.gradedRefiltration W).realQuotientPolynomialOrbit
    ((F.gradedRefiltration W).layerIdeal (s + 1)) (t := s) le_rfl q
  exact ⟨q, qbar, hq, hz, qbar.degreeLE, fun x =>
    (F.gradedRefiltration W).realQuotientPolynomialOrbit_eval
      ((F.gradedRefiltration W).layerIdeal (s + 1)) le_rfl q x⟩

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem anchored_reconstruction_frozen_invariant {J : Type*} [Fintype J]
    {L : (Bool ⊕ (J × Bool)) → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
    {s : ℕ} {d : (Bool ⊕ (J × Bool)) → ℕ}
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
    (eta : J → L (.inl true) →ₗ[ℚ] ℚ) (theta : J → L (.inl false) →ₗ[ℚ] ℚ)
    (alpha : ∀ j, L (.inr (j, true)) →ₗ[ℚ] ℚ) (beta : ∀ j, L (.inr (j, false)) →ₗ[ℚ] ℚ)
    (hfrequency : ∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W s →
      realifyFunctional (piFrequency
        (selectedOrbitFrequencies (anchoredFrequencyData eta theta alpha beta j) (anchoredInputs j))) x = 0)
    (S : (D (.inl true)).Space → ℂ)
    (hinvariant : ∀ z, z ∈ (D (.inl true)).filtration.realification.subgroup s →
      (∀ j, realifyFunctional (eta j) z.coord = 0) → ∀ x, S (z • x) = S x)
    (E R b : (pi D).RealGroup) (z : ((pi D).filtration.gradedRefiltration W).realification.Group)
    (hz : realificationLieHom (refilteredReconstructionMap D (.inl true) W) z.coord = 0) :
    let z' := NilpotentLieBCHGroup.realificationMap
      (hnil := ((pi D).filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
      (hM := (pi D).filtration.lowerCentralSeries_eq_bot)
      ((pi D).filtration.gradedRefiltrationSubalgebra W).incl z
    S (QuotientGroup.mk (productProjectionHom D (.inl true) (E * (z' * b) * R))) =
      S (QuotientGroup.mk (productProjectionHom D (.inl true) (E * b * R))) := by
  obtain ⟨htop, hother⟩ := (refilteredReconstructionMap_real_kernel D (.inl true) W z.coord).mp hz
  apply anchored_frozen_observable_invariant D W eta theta alpha beta hfrequency S hinvariant
    E R b _ htop
  intro i hi
  apply NilpotentLieBCHGroup.ext
  exact hother i hi

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedCoordinateTransfer
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def boxComponent (out : Fin W.outputDim) (a b : Fin 4) :
    W.model.Niltest (fun _ : Fin 4 => 1) :=
  (W.component out).linearPullbackHom
    ![{ toFun := fun n => n a, map_zero' := rfl, map_add' := fun _ _ => rfl },
      { toFun := fun n => n b, map_zero' := rfl, map_add' := fun _ _ => rfl }]

theorem boxComponent_eval (out : Fin W.outputDim) (a b : Fin 4) (n : Fin 4 → ℤ) :
    (W.boxComponent out a b).eval n = W.eval out (correlationInput (n a) (n b)) := by
  rw [boxComponent, Niltest.eval_linearPullbackHom, component_eval]
  apply congrArg (W.eval out)
  funext k
  fin_cases k <;> rfl

theorem boxComponent_vertical (out : Fin W.outputDim) (a b : Fin 4)
    (z : W.model.RealGroup)
    (hz : z ∈ W.model.filtration.realification.subgroup (∑ k, mixedCorrelationDegree 1 k))
    (x : W.model.Space) :
    (W.boxComponent out a b).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional W.vertical.frequency z.coord : ℝ) : CircleFourier.Circle) *
          (W.boxComponent out a b).observable x := by
  exact W.vertical.vertical out z (by rwa [W.multi.realSubgroup_top]) x

noncomputable def antisymmetricBoxValue (i j : Fin W.outputDim) (n : Fin 4 → ℤ) : ℂ :=
  let K := fun x y => star (W.eval i (correlationInput x y)) * W.eval j (correlationInput y x)
  K (n 0) (n 2) * star (K (n 1) (n 2)) * star (K (n 0) (n 3)) * K (n 1) (n 3)

noncomputable def antisymmetricBoxFactors (i j : Fin W.outputDim) :
    Fin 8 → W.model.Niltest (fun _ : Fin 4 => 1) :=
  ![(W.boxComponent i 0 2).conjugate, W.boxComponent j 2 0,
    W.boxComponent i 1 2, (W.boxComponent j 2 1).conjugate,
    W.boxComponent i 0 3, (W.boxComponent j 3 0).conjugate,
    (W.boxComponent i 1 3).conjugate, W.boxComponent j 3 1]

noncomputable def antisymmetricBoxFrequencies : Fin 8 → (W.L →ₗ[ℚ] ℚ) :=
  ![-W.vertical.frequency, W.vertical.frequency, W.vertical.frequency, -W.vertical.frequency,
    W.vertical.frequency, -W.vertical.frequency, -W.vertical.frequency, W.vertical.frequency]

theorem antisymmetricBoxFactors_complexity (i j : Fin W.outputDim) (k : Fin 8) :
    (W.antisymmetricBoxFactors i j k).ComplexityLE (p + 8) := by
  have hi := (W.component_complexity i).mono (by linarith : p + 4 ≤ p + 8)
  have hj := (W.component_complexity j).mono (by linarith : p + 4 ≤ p + 8)
  fin_cases k
  · exact hi
  · exact hj
  · exact hi
  · exact hj
  · exact hi
  · exact hj
  · exact hi
  · exact hj

theorem antisymmetricBoxFactors_eval (i j : Fin W.outputDim) (n : Fin 4 → ℤ) :
    (∏ k, (W.antisymmetricBoxFactors i j k).eval n) = W.antisymmetricBoxValue i j n := by
  simp [antisymmetricBoxFactors, antisymmetricBoxValue, Fin.prod_univ_succ,
    boxComponent_eval, star_mul, mul_comm, mul_left_comm]

theorem antisymmetricBoxFactors_vertical (i j : Fin W.outputDim) (k : Fin 8)
    (z : W.model.RealGroup)
    (hz : z ∈ W.model.filtration.realification.subgroup (∑ k, mixedCorrelationDegree 1 k))
    (x : W.model.Space) :
    (W.antisymmetricBoxFactors i j k).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (W.antisymmetricBoxFrequencies k) z.coord : ℝ) : CircleFourier.Circle) *
          (W.antisymmetricBoxFactors i j k).observable x := by
  fin_cases k
  · exact Niltest.conjugate_vertical _ _ (W.boxComponent_vertical i 0 2) z hz x
  · exact W.boxComponent_vertical j 2 0 z hz x
  · exact W.boxComponent_vertical i 1 2 z hz x
  · exact Niltest.conjugate_vertical _ _ (W.boxComponent_vertical j 2 1) z hz x
  · exact W.boxComponent_vertical i 0 3 z hz x
  · exact Niltest.conjugate_vertical _ _ (W.boxComponent_vertical j 3 0) z hz x
  · exact Niltest.conjugate_vertical _ _ (W.boxComponent_vertical i 1 3) z hz x
  · exact W.boxComponent_vertical j 3 1 z hz x

variable [TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))]

noncomputable def antisymmetricBoxNiltest (hp : 0 ≤ p) (i j : Fin W.outputDim) :
    (pi (fun _ : Fin 8 => W.model)).Niltest (fun _ : Fin 4 => 1) :=
  piNiltest (fun _ : Fin 8 => W.model) (W.antisymmetricBoxFactors i j)
    (by linarith) (by simpa using hp) (W.antisymmetricBoxFactors_complexity i j)

theorem antisymmetricBoxNiltest_complexity (hp : 0 ≤ p) (i j : Fin W.outputDim) :
    (W.antisymmetricBoxNiltest hp i j).ComplexityLE (productNiltestBudget (p + 8)) :=
  piNiltest_complexity (fun _ : Fin 8 => W.model) (W.antisymmetricBoxFactors i j)
    (by linarith) (by simpa using hp) (W.antisymmetricBoxFactors_complexity i j)

theorem antisymmetricBoxNiltest_eval (hp : 0 ≤ p) (i j : Fin W.outputDim) (n : Fin 4 → ℤ) :
    (W.antisymmetricBoxNiltest hp i j).eval n = W.antisymmetricBoxValue i j n := by
  rw [antisymmetricBoxNiltest, piNiltest_eval]
  exact W.antisymmetricBoxFactors_eval i j n

theorem antisymmetricBoxNiltest_vertical (hp : 0 ≤ p) (i j : Fin W.outputDim)
    (z : (pi (fun _ : Fin 8 => W.model)).RealGroup)
    (hz : z ∈ (pi (fun _ : Fin 8 => W.model)).filtration.realification.subgroup
      (∑ k, mixedCorrelationDegree 1 k))
    (x : (pi (fun _ : Fin 8 => W.model)).Space) :
    (W.antisymmetricBoxNiltest hp i j).observable (z • x) =
      CircleFourier.character
        ((realifyFunctional (piFrequency W.antisymmetricBoxFrequencies) z.coord : ℝ) :
          CircleFourier.Circle) * (W.antisymmetricBoxNiltest hp i j).observable x :=
  piNiltest_vertical (fun _ : Fin 8 => W.model) (W.antisymmetricBoxFactors i j)
    W.antisymmetricBoxFrequencies (by linarith) (by simpa using hp)
    (W.antisymmetricBoxFactors_complexity i j) (W.antisymmetricBoxFactors_vertical i j) z hz x

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

theorem antisymmetricBoxValue_mean (N : ℕ) [NeZero N] (i j : Fin W.outputDim) :
    (𝔼 n ∈ integerBox (fun _ : Fin 4 => N), W.antisymmetricBoxValue i j n) =
      finiteBoxCorrelation (fun x y : ZMod N =>
        star (W.evalCyclic N i (correlationInput x y)) * W.evalCyclic N j (correlationInput y x)) := by
  have heval (k : Fin W.outputDim) (x y : ZMod N) :
      W.eval k (correlationInput (x.val : ℤ) (y.val : ℤ)) =
        W.evalCyclic N k (correlationInput x y) := by
    apply congrArg (W.eval k)
    funext l
    exact Fin.cases rfl (fun _ => rfl) l
  rw [integerBox_expect_eq_zmod]
  simp_rw [expect_fin_cons]
  unfold finiteBoxCorrelation
  apply Finset.expect_congr rfl
  intro x _
  apply Finset.expect_congr rfl
  intro x' _
  apply Finset.expect_congr rfl
  intro y _
  apply Finset.expect_congr rfl
  intro y' _
  change (𝔼 _ : Fin 0 → ZMod N,
    W.antisymmetricBoxValue i j ![(x.val : ℤ), (x'.val : ℤ), (y.val : ℤ), (y'.val : ℤ)]) = _
  rw [Fintype.expect_const]
  change
    (star (W.eval i (correlationInput (x.val : ℤ) (y.val : ℤ))) *
      W.eval j (correlationInput (y.val : ℤ) (x.val : ℤ))) *
    star (star (W.eval i (correlationInput (x'.val : ℤ) (y.val : ℤ))) *
      W.eval j (correlationInput (y.val : ℤ) (x'.val : ℤ))) *
    star (star (W.eval i (correlationInput (x.val : ℤ) (y'.val : ℤ))) *
      W.eval j (correlationInput (y'.val : ℤ) (x.val : ℤ))) *
    (star (W.eval i (correlationInput (x'.val : ℤ) (y'.val : ℤ))) *
      W.eval j (correlationInput (y'.val : ℤ) (x'.val : ℤ))) = _
  simp only [heval]

variable [TopologicalSpace (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 8 → W.L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 8 → W.L))] [T2Space (ℝ ⊗[ℚ] (Fin 8 → W.L))]

theorem antisymmetricBoxNiltest_mean (hp : 0 ≤ p) (N : ℕ) [NeZero N]
    (i j : Fin W.outputDim) :
    (𝔼 n ∈ integerBox (fun _ : Fin 4 => N), (W.antisymmetricBoxNiltest hp i j).eval n) =
      finiteBoxCorrelation (fun x y : ZMod N =>
        star (W.evalCyclic N i (correlationInput x y)) * W.evalCyclic N j (correlationInput y x)) := by
  simp_rw [W.antisymmetricBoxNiltest_eval hp]
  exact W.antisymmetricBoxValue_mean N i j

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

noncomputable def antisymmetricKernel {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (i j : Fin W.outputDim) (x y : ℤ) : ℂ :=
  star (W.eval i (correlationInput x y)) * W.eval j (correlationInput y x)

theorem antisymmetricKernel_norm {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (i j : Fin W.outputDim) (x y : ℤ) : ‖W.antisymmetricKernel i j x y‖ ≤ 1 := by
  rw [antisymmetricKernel, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval i _)).trans
    (W.norm_eval j _)

theorem antisymmetricKernel_cyclic {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (N : ℕ) [NeZero N] (i j : Fin W.outputDim) (x y : ZMod N) :
    W.antisymmetricKernel i j (x.val : ℤ) (y.val : ℤ) =
      star (W.evalCyclic N i (correlationInput x y)) * W.evalCyclic N j (correlationInput y x) := by
  have he (k : Fin W.outputDim) (x y : ZMod N) :
      W.eval k (correlationInput (x.val : ℤ) (y.val : ℤ)) =
        W.evalCyclic N k (correlationInput x y) := by
    apply congrArg (W.eval k)
    funext l
    fin_cases l <;> rfl
  simp only [antisymmetricKernel, he]

theorem antisymmetricKernel_box {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (i j : Fin W.outputDim) (x : Fin 4 → ℤ) :
    boxKernel (W.antisymmetricKernel i j) x = W.antisymmetricBoxValue i j x := rfl

theorem exists_mixed_coordinate_slice :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      (d : Fin 2) (c : ℤ) (k : Fin W.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) 1 ((p + C) ^ C)
        (fun x => W.eval k (Function.update (fun _ => c) d (x ())))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_frozen_affine_expansion (mixedCorrelationDegree 1)
  refine ⟨C, hC, ?_⟩
  intro p W d c k
  classical
  let A : Fin 2 → ℤ := fun j => if j = d then 1 else 0
  let b : Fin 2 → ℤ := fun j => if j = d then 0 else c
  obtain ⟨E, _⟩ := hfreeze W {d} A b k (by
    intro j hj
    simp only [Finset.mem_singleton] at hj
    simp [A, hj])
  have hdegree : (∑ j ∈ ({d} : Finset (Fin 2)), mixedCorrelationDegree 1 j) = 1 := by
    simp only [Finset.sum_singleton]
    fin_cases d <;> rfl
  have heq : (fun x : Unit → ℤ => W.eval k (fun j => b j + A j * x ())) =
      (fun x => W.eval k (Function.update (fun _ => c) d (x ()))) := by
    funext x
    apply congrArg (W.eval k)
    funext j
    by_cases hj : j = d
    · subst j
      simp [A, b]
    · simp [A, b, hj]
  exact ⟨by simpa only [hdegree, heq] using E⟩

theorem exists_antisymmetric_coordinate_slice :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      (i j : Fin W.outputDim) (d : Fin 2) (c : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) 1 ((p + C) ^ C)
        (fun x => let z := Function.update (fun _ => c) d (x ())
          W.antisymmetricKernel i j (z 0) (z 1))) := by
  obtain ⟨A, _, hslice⟩ := exists_mixed_coordinate_slice
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W i j d c
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨E⟩ := hslice W d c i
  obtain ⟨F⟩ := hslice W d.rev c j
  obtain ⟨G⟩ := hmul (by positivity : 0 ≤ (p + A) ^ A) E.conjugate F
  have hcost : ((p + A) ^ A + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have heq : (fun x : Unit → ℤ => star (W.eval i (Function.update (fun _ => c) d (x ()))) *
      W.eval j (Function.update (fun _ => c) d.rev (x ()))) =
      (fun x => let z := Function.update (fun _ => c) d (x ())
        W.antisymmetricKernel i j (z 0) (z 1)) := by
    funext x
    unfold antisymmetricKernel
    congr 1
    · congr 1
      apply congrArg (W.eval i)
      funext l
      fin_cases l <;> rfl
    · apply congrArg (W.eval j)
      funext l
      fin_cases d <;> fin_cases l <;> rfl
  exact ⟨by simpa only [heq] using G.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_self_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p),
      NativeIntegerVectorEquivalence 1 ((p + C) ^ C) W.eval W.eval := by
  have hbound : mixedCorrelationDegree 1 = (fun _ : Fin 2 => 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hbound]
  simpa using (exists_integer_self_equivalence (σ := Fin 2))

noncomputable def coordinateTransfer {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (i j k l : Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  exchangeTransfer (fun r => W.eval r x) (fun r => W.eval r (fun h => x h.rev)) i j k l

theorem antisymmetricKernel_tuple {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (i j : Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.antisymmetricKernel i j (x 0) (x 1) =
      star (W.eval i x) * W.eval j (fun h => x h.rev) := by
  have hxy : correlationInput (x 0) (x 1) = x := by
    funext h
    fin_cases h <;> rfl
  have hyx : correlationInput (x 1) (x 0) = (fun h : Fin 2 => x h.rev) := by
    funext h
    fin_cases h <;> rfl
  simp only [antisymmetricKernel, hxy, hyx]

theorem coordinateTransfer_diagonal {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (i j : Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.coordinateTransfer i j i j x = (‖W.antisymmetricKernel i j (x 0) (x 1)‖ ^ 2 : ℝ) := by
  rw [coordinateTransfer, exchange_transfer_diagonal, W.antisymmetricKernel_tuple]

theorem coordinateTransfer_matrix_error {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (i j : Fin W.outputDim) (x : Fin 2 → ℤ) (w : ℝ) (g : ℂ) :
    Real.sqrt (∑ k, ∑ l,
      ‖W.antisymmetricKernel k l (x 0) (x 1) *
          (w * ‖W.antisymmetricKernel i j (x 0) (x 1)‖ ^ 2 : ℝ) -
        g * W.coordinateTransfer i j k l x‖ ^ 2) ≤
      ‖W.antisymmetricKernel i j (x 0) (x 1) * (w : ℂ) - g‖ := by
  simpa only [W.antisymmetricKernel_tuple, coordinateTransfer] using
    exchange_matrix_error_le (fun r => W.eval r x) (fun r => W.eval r (fun h => x h.rev))
      (W.unit_eval x) (W.unit_eval (fun h => x h.rev)) i j
      (W.norm_eval i x) (W.norm_eval j (fun h => x h.rev)) w g

theorem exists_coordinate_transfer_expansions :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      (i j k l : Fin W.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + C) ^ C)
        (W.coordinateTransfer i j k l)) := by
  obtain ⟨A, _, hself⟩ := exists_mixed_self_equivalence
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p W i j k l
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨E⟩ := (hself W).expansion i k
  obtain ⟨F⟩ := (hself W).expansion l j
  let F' := F.linearPullbackHom (fun h : Fin 2 =>
    { toFun := fun x : Fin 2 → ℤ => x h.rev, map_zero' := rfl, map_add' := fun _ _ => rfl })
  obtain ⟨G⟩ := hmul (by positivity : 0 ≤ (p + A) ^ A) E F'
  have hcost : ((p + A) ^ A + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨G.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeBinaryAssignments
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ I : Type*} [DecidableEq σ]

noncomputable def firstTranslationCoordinate : (l : List σ) → BinaryTensorIndex I l.length → I
  | [], a => a
  | _ :: l, a => firstTranslationCoordinate l a.1

noncomputable def translationExpansionRemainder (f : I → (σ → ℤ) → ℂ) :
    (l : List σ) → BinaryTensorIndex I l.length → (Option σ → ℤ) → ℂ
  | [], _, _ => 1
  | i :: l, a, x => translationExpansionRemainder f l a.1 x *
      coordinateTranslationExpansion f l a.2 (coordinateReplaceInput i x)

theorem coordinateTranslationExpansion_factor (f : I → (σ → ℤ) → ℂ)
    (l : List σ) (a : BinaryTensorIndex I l.length) (x : Option σ → ℤ) :
    coordinateTranslationExpansion f l a x =
      f (firstTranslationCoordinate l a) (fun j => x (some j)) *
        translationExpansionRemainder f l a x := by
  induction l generalizing x with
  | nil => exact (mul_one _).symm
  | cons i l ih =>
    change coordinateTranslationExpansion f l a.1 x *
      coordinateTranslationExpansion f l a.2 (coordinateReplaceInput i x) = _
    rw [ih]
    exact mul_assoc _ _ _

theorem coordinateTranslationExpansion_norm_le_one (f : I → (σ → ℤ) → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (l : List σ)
    (a : BinaryTensorIndex I l.length) (x : Option σ → ℤ) :
    ‖coordinateTranslationExpansion f l a x‖ ≤ 1 := by
  induction l generalizing x with
  | nil => exact hf _ _
  | cons i l ih =>
    rw [coordinateTranslationExpansion, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ih _ _)).trans (ih _ _)

theorem translationExpansionRemainder_norm_le_one (f : I → (σ → ℤ) → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (l : List σ)
    (a : BinaryTensorIndex I l.length) (x : Option σ → ℤ) :
    ‖translationExpansionRemainder f l a x‖ ≤ 1 := by
  induction l generalizing x with
  | nil => exact (norm_one : ‖(1 : ℂ)‖ = 1).le
  | cons i l ih =>
    rw [translationExpansionRemainder, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ih _ _)).trans
      (coordinateTranslationExpansion_norm_le_one f hf l _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def ternaryIndexOfFunction {I : Type*} : (n : ℕ) → ((Fin n → Fin 3) → I) → TernaryTensorIndex I n
  | 0, a => a Fin.elim0
  | n + 1, a => (ternaryIndexOfFunction n (fun v => a (Fin.cons 0 v)),
      ternaryIndexOfFunction n (fun v => a (Fin.cons 1 v)),
      ternaryIndexOfFunction n (fun v => a (Fin.cons 2 v)))

def ternaryLeafInput {σ : Type*} [DecidableEq σ] :
    (l : List σ) → (Fin l.length → Fin 3) → ((Fin 3 × σ) → ℤ) → (σ → ℤ)
  | [], _, x => fun j => x (0, j)
  | i :: l, v, x => ternaryLeafInput l (Fin.tail v) (ternaryReplaceInput i (v 0) x)

theorem ternaryReplaceInput_zero {σ : Type*} [DecidableEq σ] (i : σ) (x : (Fin 3 × σ) → ℤ) :
    ternaryReplaceInput i 0 x = x := by
  funext j
  simp only [ternaryReplaceInput, ternaryReplaceIndex]
  split_ifs with hj
  · rw [hj]
  · rfl

theorem prod_fin_succ_function {n m : ℕ} (f : (Fin (n + 1) → Fin m) → ℂ) :
    (∏ v, f v) = ∏ a : Fin m, ∏ v : Fin n → Fin m, f (Fin.cons a v) := by
  calc
    _ = ∏ a : Fin m × (Fin n → Fin m), f (Fin.cons a.1 a.2) :=
      ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin m)).prod_comp f).symm
    _ = _ := Fintype.prod_prod_type _

theorem ternaryCoordinateExpansion_leaves {σ I : Type*} [DecidableEq σ]
    (f : I → (σ → ℤ) → ℂ) (l : List σ)
    (a : (Fin l.length → Fin 3) → I) (x : (Fin 3 × σ) → ℤ) :
    ternaryCoordinateExpansion f l (ternaryIndexOfFunction l.length a) x =
      ∏ v : Fin l.length → Fin 3, f (a v) (ternaryLeafInput l v x) := by
  induction l generalizing x with
  | nil =>
    change f (a Fin.elim0) (fun j => x (0, j)) =
      ∏ v : Fin 0 → Fin 3, f (a v) (fun j => x (0, j))
    rw [Fintype.prod_unique]
    exact congrArg (fun v => f (a v) (fun j => x (0, j))) (by funext j; exact Fin.elim0 j)
  | cons i l ih =>
    simp only [List.length_cons, ternaryCoordinateExpansion, ternaryIndexOfFunction, ih,
      prod_fin_succ_function, Fin.prod_univ_three, ternaryLeafInput,
      Fin.cons_zero, Fin.tail_cons, ternaryReplaceInput_zero, mul_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def binaryIndexOfFunction {I : Type*} : (n : ℕ) → ((Fin n → Fin 2) → I) → BinaryTensorIndex I n
  | 0, a => a Fin.elim0
  | n + 1, a => (binaryIndexOfFunction n (fun v => a (Fin.cons 0 v)),
      binaryIndexOfFunction n (fun v => a (Fin.cons 1 v)))

def binaryLeafInput {σ : Type*} [DecidableEq σ] :
    (l : List σ) → (Fin l.length → Fin 2) → (Option σ → ℤ) → (σ → ℤ)
  | [], _, x => fun j => x (some j)
  | i :: l, v, x => binaryLeafInput l (Fin.tail v)
      (if v 0 = 0 then x else coordinateReplaceInput i x)

theorem coordinateTranslationExpansion_leaves {σ I : Type*} [DecidableEq σ]
    (f : I → (σ → ℤ) → ℂ) (l : List σ)
    (a : (Fin l.length → Fin 2) → I) (x : Option σ → ℤ) :
    coordinateTranslationExpansion f l (binaryIndexOfFunction l.length a) x =
      ∏ v : Fin l.length → Fin 2, f (a v) (binaryLeafInput l v x) := by
  induction l generalizing x with
  | nil =>
    change f (a Fin.elim0) (fun j => x (some j)) =
      ∏ v : Fin 0 → Fin 2, f (a v) (fun j => x (some j))
    rw [Fintype.prod_unique]
    exact congrArg (fun v => f (a v) (fun j => x (some j))) (by funext j; exact Fin.elim0 j)
  | cons i l ih =>
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [List.length_cons, coordinateTranslationExpansion, binaryIndexOfFunction, ih,
      prod_fin_succ_function, Fin.prod_univ_two, binaryLeafInput,
      Fin.cons_zero, Fin.tail_cons, ↓reduceIte, h10]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {σ I : Type*} [DecidableEq σ] {n : ℕ}

def finiteChoiceCoordinateInput (l : List σ) (x : (Fin (n + 1) × σ) → ℤ) (j : σ) : ℤ :=
  if j ∈ l then ∑ a : Fin (n + 1), x (a, j) else x (0, j)

def finiteChoiceCoordinateHom (l : List σ) (j : σ) : (((Fin (n + 1) × σ) → ℤ) →+ ℤ) where
  toFun x := finiteChoiceCoordinateInput l x j
  map_zero' := by simp [finiteChoiceCoordinateInput]
  map_add' x y := by
    simp only [finiteChoiceCoordinateInput, Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> rfl

def finiteChoiceReplaceIndex (i : σ) (a : Fin (n + 1)) (j : Fin (n + 1) × σ) : Fin (n + 1) × σ :=
  if j = (0, i) then (a, i) else j

def finiteChoiceReplaceInput (i : σ) (a : Fin (n + 1))
    (x : (Fin (n + 1) × σ) → ℤ) : (Fin (n + 1) × σ) → ℤ :=
  fun j => x (finiteChoiceReplaceIndex i a j)

theorem finiteChoiceCoordinateInput_replace (l : List σ) (i : σ) (hi : i ∉ l)
    (a : Fin (n + 1)) (x : (Fin (n + 1) × σ) → ℤ) :
    finiteChoiceCoordinateInput l (finiteChoiceReplaceInput i a x) =
      Function.update (finiteChoiceCoordinateInput l x) i (x (a, i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [finiteChoiceCoordinateInput, finiteChoiceReplaceInput, finiteChoiceReplaceIndex, hi]
  · simp [finiteChoiceCoordinateInput, finiteChoiceReplaceInput, finiteChoiceReplaceIndex, hj]

theorem finiteChoiceCoordinateInput_cons (l : List σ) (i : σ)
    (x : (Fin (n + 1) × σ) → ℤ) :
    finiteChoiceCoordinateInput (i :: l) x = Function.update (finiteChoiceCoordinateInput l x) i
      (∑ a : Fin (n + 1), x (a, i)) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [finiteChoiceCoordinateInput]
  · simp [finiteChoiceCoordinateInput, hj]

def finiteChoiceLeafInput : (l : List σ) → (Fin l.length → Fin (n + 1)) →
    ((Fin (n + 1) × σ) → ℤ) → σ → ℤ
  | [], _, x => fun j => x (0, j)
  | i :: l, v, x => finiteChoiceLeafInput l (Fin.tail v) (finiteChoiceReplaceInput i (v 0) x)

noncomputable def finiteChoiceExpansion (f : I → (σ → ℤ) → ℂ) (l : List σ)
    (a : (Fin l.length → Fin (n + 1)) → I) (x : (Fin (n + 1) × σ) → ℤ) : ℂ :=
  ∏ v : Fin l.length → Fin (n + 1), f (a v) (finiteChoiceLeafInput l v x)

theorem finiteChoiceExpansion_cons (f : I → (σ → ℤ) → ℂ) (l : List σ) (i : σ)
    (a : (Fin (i :: l).length → Fin (n + 1)) → I) (x : (Fin (n + 1) × σ) → ℤ) :
    finiteChoiceExpansion f (i :: l) a x = ∏ j : Fin (n + 1),
      finiteChoiceExpansion f l (fun v => a (Fin.cons j v)) (finiteChoiceReplaceInput i j x) := by
  simp only [finiteChoiceExpansion, List.length_cons, prod_fin_succ_function, finiteChoiceLeafInput,
    Fin.cons_zero, Fin.tail_cons]

theorem finiteChoiceExpansion_unit [Fintype I] (f : I → (σ → ℤ) → ℂ)
    (hf : ∀ x, ∑ a, ‖f a x‖ ^ 2 = 1) (l : List σ) (x : (Fin (n + 1) × σ) → ℤ) :
    ∑ a : (Fin l.length → Fin (n + 1)) → I, ‖finiteChoiceExpansion f l a x‖ ^ 2 = 1 := by
  simp only [finiteChoiceExpansion, norm_prod, ← Finset.prod_pow]
  calc
    _ = ∏ v : Fin l.length → Fin (n + 1), ∑ i : I, ‖f i (finiteChoiceLeafInput l v x)‖ ^ 2 :=
      (Fintype.prod_sum _).symm
    _ = 1 := by simp only [hf, Finset.prod_const_one]

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_translation_expansion_equivalence {σ : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] (l : List σ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p),
      l.Nodup → NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (fun k x => W.eval k (coordinateTranslatedInput l x))
        (coordinateTranslationExpansion W.eval l) := by
  induction l with
  | nil =>
    obtain ⟨C, hC, hself⟩ := exists_integer_self_equivalence (σ := σ)
    refine ⟨C, hC, ?_⟩
    intro p W _
    have E := (hself W).coordinatePullback (some : σ → Option σ)
    have hinput (x : Option σ → ℤ) :
        coordinateTranslatedInput [] x = fun j => x (some j) := by
      funext j
      simp [coordinateTranslatedInput]
    simp only [hinput, coordinateTranslationExpansion]
    convert E using 1 <;> rfl
  | cons i l ih =>
    obtain ⟨a, _, hprevious⟩ := ih
    obtain ⟨b, _, hstep⟩ := exists_coordinate_translation_equivalence (σ := σ)
    obtain ⟨c, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
    obtain ⟨d, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
    let X : Polynomial ℕ := Polynomial.X
    let A := (X + Polynomial.C a) ^ a
    let B := (X + Polynomial.C b) ^ b
    let T := (A + Polynomial.C c) ^ c
    let Q := B + T + 2
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C d) ^ d)
    refine ⟨C, hC, ?_⟩
    intro p W hl
    have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
    let q := (p + a) ^ a
    let r := (q + c) ^ c
    let t := (p + b) ^ b + r + 2
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hb : 0 ≤ (p + b) ^ b := by positivity
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hbt : (p + b) ^ b ≤ t := by dsimp [t]; linarith only [hr]
    have hrt : r ≤ t := by dsimp [t]; linarith only [hb]
    have E := hprevious W hl.tail
    have F := htensor hq E (E.coordinatePullback (coordinateReplaceIndex i))
    have F' : NativeIntegerVectorEquivalence (Fintype.card σ - 1) r
        (fun k : Fin W.outputDim × Fin W.outputDim => fun x =>
          W.eval k.1 (coordinateTranslatedInput l x) *
            W.eval k.2 (coordinateTranslatedInput l (coordinateReplaceInput i x)))
        (coordinateTranslationExpansion W.eval (i :: l)) := F
    have hunit (x : Option σ → ℤ) :
        ∑ k : Fin W.outputDim × Fin W.outputDim,
          ‖W.eval k.1 (coordinateTranslatedInput l x) *
            W.eval k.2 (coordinateTranslatedInput l (coordinateReplaceInput i x))‖ ^ 2 = 1 := by
      simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]
    have R := htrans ht ((hstep W l i (List.nodup_cons.mp hl).1).mono hbt) (F'.mono hrt) hunit
    have hcost : (t + d) ^ d ≤ (p + C) ^ C := by
      simpa [X, A, B, T, Q, q, r, t, Polynomial.eval₂_pow] using hbudget p hp
    exact R.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_finite_assignment_equivalence {σ : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] (n : ℕ) (l : List σ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p),
      l.Nodup → NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (fun k (x : (Fin (n + 1) × σ) → ℤ) => W.eval k (finiteChoiceCoordinateInput l x))
        (finiteChoiceExpansion W.eval l) := by
  induction l with
  | nil =>
      obtain ⟨C, hC, hself⟩ := exists_integer_self_equivalence (σ := σ)
      refine ⟨C, hC, ?_⟩
      intro p W _
      have E := (hself W).coordinatePullback (fun j => ((0 : Fin (n + 1)), j))
      apply E.of_coordinate_maps _ _ id (fun a => a Fin.elim0)
        (fun _ _ => rfl) _ E.left_dimension _ le_rfl
      · intro a x
        change (∏ v : Fin 0 → Fin (n + 1), W.eval (a v) (fun j => x (0, j))) =
          W.eval (a Fin.elim0) (fun j => x (0, j))
        rw [Fintype.prod_unique]
        exact congrArg (fun v => W.eval (a v) (fun j => x (0, j))) (by
          funext j
          exact Fin.elim0 j)
      · simpa only [Fintype.card_fun, Fintype.card_fin, List.length_nil, pow_zero, pow_one]
          using E.right_dimension
  | cons i l ih =>
      obtain ⟨A, _, hprevious⟩ := ih
      obtain ⟨B, _, hstep⟩ := exists_finite_sum_coordinate_equivalence (σ := σ) n
      obtain ⟨D, _, hproduct⟩ := NativeIntegerVectorEquivalence.exists_fin_product_budget (n + 1)
      obtain ⟨F, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
      let X : Polynomial ℕ := Polynomial.X
      let Q := (X + Polynomial.C A) ^ A
      let T := (Q + Polynomial.C D) ^ D
      let R := (X + Polynomial.C B) ^ B + T
      obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
        ((R + Polynomial.C F) ^ F + Polynomial.C ((n + 1) ^ (l.length + 1)) * X + X)
      refine ⟨C, hC, ?_⟩
      intro p W hl
      have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
      let q := (p + A) ^ A
      let t := (q + D) ^ D
      let r := (p + B) ^ B + t
      have hq : 0 ≤ q := by dsimp [q]; positivity
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have hB : 0 ≤ (p + B) ^ B := by positivity
      have hr : 0 ≤ r := by dsimp [r]; linarith
      have hBr : (p + B) ^ B ≤ r := by dsimp [r]; linarith
      have htr : t ≤ r := by dsimp [r]; linarith
      have hsum : (r + F) ^ F + ((n + 1) ^ (l.length + 1) : ℕ) * p + p ≤ (p + C) ^ C := by
        simpa [X, Q, T, R, q, t, r, Polynomial.eval₂_pow] using hbudget p hp
      have hpow : 0 ≤ (r + F) ^ F := by positivity
      have hnp : 0 ≤ ((n + 1) ^ (l.length + 1) : ℕ) * p := mul_nonneg (Nat.cast_nonneg _) hp
      have hFC : (r + F) ^ F ≤ (p + C) ^ C := by linarith
      have hpC : p ≤ (p + C) ^ C := by linarith
      have hnC : ((n + 1) ^ (l.length + 1) : ℕ) * p ≤ (p + C) ^ C := by linarith
      let P : (σ ⊕ Fin (n + 1)) → (((Fin (n + 1) × σ) → ℤ) →+ ℤ) := fun j =>
        match j with
        | Sum.inl j => finiteChoiceCoordinateHom l j
        | Sum.inr a =>
          { toFun := fun x => x (a, i)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
      have hleft (x : (Fin (n + 1) × σ) → ℤ) :
          finiteSumCoordinateInput i (fun j => P j x) = finiteChoiceCoordinateInput (i :: l) x := by
        change Function.update (finiteChoiceCoordinateInput l x) i
          (∑ a : Fin (n + 1), x (a, i)) = _
        exact (finiteChoiceCoordinateInput_cons l i x).symm
      have hright (a : Fin (n + 1)) (x : (Fin (n + 1) × σ) → ℤ) :
          finiteTermCoordinateInput i a (fun j => P j x) =
            finiteChoiceCoordinateInput l (finiteChoiceReplaceInput i a x) := by
        change Function.update (finiteChoiceCoordinateInput l x) i (x (a, i)) = _
        exact (finiteChoiceCoordinateInput_replace l i (List.nodup_cons.mp hl).1 a x).symm
      have E₀ : NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + B) ^ B)
          (fun k x => W.eval k (finiteChoiceCoordinateInput (i :: l) x))
          (fun a : Fin (n + 1) → Fin W.outputDim => fun x => ∏ j,
            W.eval (a j) (finiteChoiceCoordinateInput l (finiteChoiceReplaceInput i j x))) := by
        have E := (hstep W i).linearPullbackHom P
        simpa only [hleft, hright] using E
      have E := hprevious W hl.tail
      have E₁ := hproduct
        (fun j k x => W.eval k (finiteChoiceCoordinateInput l (finiteChoiceReplaceInput i j x)))
        (fun j a x => finiteChoiceExpansion W.eval l a (finiteChoiceReplaceInput i j x))
        hq E.left_dimension E.right_dimension
        (fun j => E.coordinatePullback (finiteChoiceReplaceIndex i j))
      have hunit (x : (Fin (n + 1) × σ) → ℤ) :
          ∑ a : Fin (n + 1) → Fin W.outputDim,
            ‖∏ j, W.eval (a j) (finiteChoiceCoordinateInput l (finiteChoiceReplaceInput i j x))‖ ^ 2 = 1 := by
        simp only [norm_prod, ← Finset.prod_pow]
        calc
          _ = ∏ j : Fin (n + 1), ∑ k : Fin W.outputDim,
              ‖W.eval k (finiteChoiceCoordinateInput l (finiteChoiceReplaceInput i j x))‖ ^ 2 :=
            (Fintype.prod_sum _).symm
          _ = 1 := by simp only [W.unit_eval, Finset.prod_const_one]
      have H := htrans hr (E₀.mono hBr) (E₁.mono htr) hunit
      have hdim : (Fintype.card ((Fin (i :: l).length → Fin (n + 1)) → Fin W.outputDim) : ℝ) ≤
          Real.exp ((p + C) ^ C) := by
        simp only [Fintype.card_fun, Fintype.card_fin, List.length_cons, Nat.cast_pow]
        calc
          _ ≤ Real.exp p ^ ((n + 1) ^ (l.length + 1)) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound _
          _ = Real.exp (((n + 1) ^ (l.length + 1) : ℕ) * p) :=
            (Real.exp_nat_mul p ((n + 1) ^ (l.length + 1))).symm
          _ ≤ _ := Real.exp_le_exp.mpr hnC
      apply H.of_coordinate_maps _ _ id (fun a j v => a (Fin.cons j v))
        (fun _ _ => rfl) _ _ hdim hFC
      · intro a x
        exact finiteChoiceExpansion_cons W.eval l i a x
      · simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpC)

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def mixedTranslationCoordinates (s : ℕ) :
    List (ReplicatedIndex (mixedCorrelationDegree s)) :=
  (Finset.univ.filter (fun j : ReplicatedIndex (mixedCorrelationDegree s) => j.1 = 1)).toList

@[simp] theorem mem_mixedTranslationCoordinates (s : ℕ) (j : ReplicatedIndex (mixedCorrelationDegree s)) :
    j ∈ mixedTranslationCoordinates s ↔ j.1 = 1 := by
  simp [mixedTranslationCoordinates]

theorem mixedTranslationCoordinates_nodup (s : ℕ) : (mixedTranslationCoordinates s).Nodup :=
  Finset.nodup_toList _

def mixedTranslationSample (s : ℕ) (x : Fin 3 → ℤ) :
    Option (ReplicatedIndex (mixedCorrelationDegree s)) → ℤ
  | none => x 2
  | some j => correlationInput (x 0) (x 1) j.1

def mixedTranslationSampleHom (s : ℕ) (j : Option (ReplicatedIndex (mixedCorrelationDegree s))) :
    ((Fin 3 → ℤ) →+ ℤ) where
  toFun x := mixedTranslationSample s x j
  map_zero' := by
    rcases j with _ | ⟨j, k⟩
    · rfl
    · fin_cases j <;> rfl
  map_add' x y := by
    rcases j with _ | ⟨j, k⟩
    · rfl
    · fin_cases j <;> rfl

theorem mixedTranslationSample_translated (s : ℕ) (x : Fin 3 → ℤ) :
    coordinateTranslatedInput (mixedTranslationCoordinates s) (mixedTranslationSample s x) =
      fun j => correlationInput (x 0) (x 1 + x 2) j.1 := by
  funext ⟨j, k⟩
  fin_cases j <;> simp [coordinateTranslatedInput, mixedTranslationSample, correlationInput]
  rfl

theorem replicatedMixed_nonempty (s : ℕ) : Nonempty (ReplicatedIndex (mixedCorrelationDegree s)) :=
  ⟨⟨0, ⟨0, by change 0 < 1; omega⟩⟩⟩

theorem replicatedMixed_card (s : ℕ) :
    Fintype.card (ReplicatedIndex (mixedCorrelationDegree s)) = s + 1 := by
  rw [replicatedIndex_card, Fin.sum_univ_two]
  change 1 + s = s + 1
  omega

namespace NativeMultidegreeNilcharacter

theorem mixedTranslationExpansion_factor {s : ℕ} {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
    (a : BinaryTensorIndex (Fin V.outputDim) (mixedTranslationCoordinates s).length) (x : Fin 3 → ℤ) :
    coordinateTranslationExpansion V.eval (mixedTranslationCoordinates s) a (mixedTranslationSample s x) =
      V.eval (firstTranslationCoordinate (mixedTranslationCoordinates s) a)
        (fun j => correlationInput (x 0) (x 1) j.1) *
      translationExpansionRemainder V.eval (mixedTranslationCoordinates s) a (mixedTranslationSample s x) :=
  coordinateTranslationExpansion_factor V.eval (mixedTranslationCoordinates s) a (mixedTranslationSample s x)

theorem exists_mixed_translation_equivalence (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p),
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun k (x : Fin 3 → ℤ) => V.eval k (fun j => correlationInput (x 0) (x 1 + x 2) j.1))
        (fun a x => coordinateTranslationExpansion V.eval (mixedTranslationCoordinates s) a
          (mixedTranslationSample s x)) := by
  let := replicatedMixed_nonempty s
  obtain ⟨C, hC, hexpand⟩ := exists_translation_expansion_equivalence (mixedTranslationCoordinates s)
  refine ⟨C, hC, ?_⟩
  intro p V
  have E := (hexpand V (mixedTranslationCoordinates_nodup s)).linearPullbackHom
    (mixedTranslationSampleHom s)
  change NativeIntegerVectorEquivalence _ _
    (fun k x => V.eval k (coordinateTranslatedInput (mixedTranslationCoordinates s)
      (mixedTranslationSample s x)))
    (fun a x => coordinateTranslationExpansion V.eval (mixedTranslationCoordinates s) a
      (mixedTranslationSample s x)) at E
  simpa only [replicatedMixed_card, Nat.add_sub_cancel, mixedTranslationSample_translated] using E

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_binary_assignment_equivalence {σ : Type*}
    [Fintype σ] [DecidableEq σ] [Nonempty σ] (l : List σ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter (fun _ : σ => 1) p),
      l.Nodup → NativeIntegerVectorEquivalence (Fintype.card σ - 1) ((p + C) ^ C)
        (fun j x => W.eval j (coordinateTranslatedInput l x))
        (fun a : (Fin l.length → Fin 2) → Fin W.outputDim => fun x =>
          ∏ v : Fin l.length → Fin 2, W.eval (a v) (binaryLeafInput l v x)) := by
  obtain ⟨A, _, hexpand⟩ := exists_translation_expansion_equivalence l
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + Polynomial.C (2 ^ l.length) * X + X)
  refine ⟨C, hC, ?_⟩
  intro p W hl
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hsum : (p + A) ^ A + (2 ^ l.length : ℕ) * p + p ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hA : 0 ≤ (p + A) ^ A := by positivity
  have hnp : 0 ≤ (2 ^ l.length : ℕ) * p := by positivity
  have hAC : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hnC : (2 ^ l.length : ℕ) * p ≤ (p + C) ^ C := by linarith
  have hdim : (Fintype.card ((Fin l.length → Fin 2) → Fin W.outputDim) : ℝ) ≤
      Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ (2 ^ l.length) := pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound _
      _ = Real.exp ((2 ^ l.length : ℕ) * p) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hnC
  apply (hexpand W hl).of_coordinate_maps _ _ id (binaryIndexOfFunction l.length)
    (fun _ _ => rfl) _ _ hdim hAC
  · intro a x
    exact (coordinateTranslationExpansion_leaves W.eval l a x).symm
  · simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpC)

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeMultidegreeDilation
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open Module
open scoped TensorProduct BigOperators NNReal

theorem exists_controlled_dilation_family (s : ℕ) (q : ℤ) :
    ∃ Z : ℕ, 2 ≤ Z ∧ ∀ {σ I : Type*} {L : Type}
      [Fintype σ] [DecidableEq σ] [Fintype I] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {t d : ℕ} {bound : σ → ℕ} (D : RationalFilteredNilmanifold L t d)
      (M : D.MultidegreeStructure bound) (_hs : ∑ j, bound j = t) (_ht : t = s + 1)
      {p : ℝ}, M.ComplexityLE p →
      ∀ (V : D.UnitVerticalObservable (M.realSubgroup bound) I p)
        (g : M.filtration.realification.PolynomialOrbit),
      ∃ R : NativeIntegerModelFamily (fun _ : σ => 1) s ((p + Z) ^ Z)
        (dilationTensorCrossProduct
          (fun j y => V.observable j
            (QuotientGroup.mk (M.filtration.realification.polynomialOrbitEval y g))) q t),
        R.dim ≤ 2 * d := by
  obtain ⟨C, _, hnormal⟩ := exists_controlled_group_normalization (s + 1)
  obtain ⟨Z, hZ, hbudget⟩ := DilationBudget.exists_full_bound (s + 1) q C
    (MultilinearityBudget.reconstructionExponent s)
  refine ⟨Z, hZ, ?_⟩
  intro σ I L _ _ _ _ _ _ _ _ _ t d bound D M hs ht p hM V g
  subst ht
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hM.1.1
  have hshift := DilationBudget.shift_bounds q hp
  have hA := DilationBudget.ambient_bounds (s + 1) q hp
  have hQbound := DilationBudget.quotient_bounds (s + 1) q hp
  have hB := DilationBudget.common_bounds (s + 1) q C hp
  obtain ⟨E, hEF, hEL, hE, hdim, he⟩ := M.exists_dilationPair_model (q : ℚ)
    (hM.mono M hshift.2.1) hshift.2.2
  have hE' := hE.mono E hA.2.2.1
  obtain ⟨n, hn, Q, hQF, hQL, hQ, hq, _⟩ := E.exists_controlled_top_quotient hA.1 hE'
  obtain ⟨ε, γ, A, hγ, hfactor, _, hAnorm, hε⟩ := hnormal D p hp hM.1
    (M.filtration.realification.polynomialOrbitEval 0 g)
  let K := M.filtration.ordinary.dilationPairSubalgebra (q : ℚ)
  let J := K ⧸ E.filtration.layerIdeal (s + 1)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := realification_moduleTopology_t2 E.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] J)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] J) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] J) := realification_moduleTopology_t2 Q.basis
  have he' (j : Fin 2) (a) (k) : rationalLogHeight
      (D.basis.repr (M.filtration.ordinary.dilationPairProjection (q : ℚ) j (E.basis a)) k) ≤
        DilationBudget.common (s + 1) q C p := by
    fin_cases j
    · exact (he a k).1.trans (hA.2.2.2.trans hB.2.2.1)
    · exact (he a k).2.trans (hA.2.2.2.trans hB.2.2.1)
  have hall (a : I × (Fin (q ^ (s + 1)).natAbs → I)) := M.exists_prepared_dilation_niltest
    q hs E hEF hEL Q hQF hQL hB.1 (hM.1.mono D hB.2.1) (hE'.mono E hB.2.2.1) he'
    (hQ.mono Q hB.2.2.2.1)
    (fun j k => (hq k j).trans (hQbound.2.2.trans hB.2.2.2.1))
    (V.mono hB.2.1) g ε γ hγ hfactor A (hAnorm.trans (Real.exp_le_exp.mpr hB.2.2.2.2)) hε a.1 a.2
  choose T hnorm hcomplex hzero heval using hall
  refine ⟨{
    L := J
    dim := n
    model := Q
    test := T
    norm := fun a => (hnorm a).le
    complexity := fun a => (hcomplex a).mono (hbudget p hp).1
    normalized := hzero
    eval := heval }, hn.trans hdim⟩

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_dilation_family {σ : Type*} [Fintype σ] [DecidableEq σ]
    (bound : σ → ℕ) (hpos : 1 ≤ ∑ j, bound j) (q : ℤ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
      ∃ R : NativeIntegerModelFamily (fun _ : σ => 1) ((∑ j, bound j) - 1)
        ((p + C) ^ C) (dilationTensorCrossProduct W.eval q (∑ j, bound j)),
        R.dim ≤ 2 * W.dim := by
  obtain ⟨C, hC, hcontrol⟩ := exists_controlled_dilation_family ((∑ j, bound j) - 1) q
  exact ⟨C, hC, fun W => hcontrol W.model W.multi rfl (Nat.sub_add_cancel hpos).symm
    W.complexity W.vertical W.orbit⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SingleRefilteredKernel
noncomputable section
namespace OAI

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
  (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
  (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)

noncomputable def refilteredComponentMap (b : ι) :
    ((pi D).filtration.gradedRefiltrationSubalgebra W) →ₗ⁅ℚ⁆ L b :=
  (liePiEval b).comp ((pi D).filtration.gradedRefiltrationSubalgebra W).incl

noncomputable def nativeRefilteredTarget
    (Q : RationalFilteredNilmanifold
      (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n) :=
  optionProduct (Q.raiseStep (Nat.le_succ s)) (fun i : {i : ι // i ≠ a} => D i.val)

noncomputable def nativeRefilteredMap :=
  optionProductMap (lieQuotientMap (E.filtration.layerIdeal (s + 1)))
    (fun i : {i : ι // i ≠ a} => refilteredComponentMap D W i.val)

theorem nativeRefilteredMap_real_kernel
    (Q : RationalFilteredNilmanifold
      (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
    (hEF : E.filtration = (pi D).filtration.gradedRefiltration W)
    (x : ℝ ⊗[ℚ] ((pi D).filtration.gradedRefiltrationSubalgebra W)) :
    realificationLieHom (nativeRefilteredMap D a W E) x = 0 ↔
      realificationLieHom (refilteredReconstructionMap D a W) x = 0 := by
  rw [refilteredReconstructionMap_real_kernel]
  dsimp only [nativeRefilteredMap]
  rw [topQuotientOtherMap_real_kernel E Q (fun i : {i : ι // i ≠ a} => D i.val)]
  have htop : x ∈ E.filtration.realification.layer (s + 1) ↔
      realificationLieHom ((pi D).filtration.gradedRefiltrationSubalgebra W).incl x ∈
        (pi D).filtration.realGradedRefiltrationLayer W (s + 1) := by
    rw [hEF]
    exact (pi D).filtration.mem_native_refiltration_layer W (s + 1) x
  have hcomp (i : ι) : realificationLieHom (refilteredComponentMap D W i) x =
      realificationLieHom (liePiEval i)
        (realificationLieHom ((pi D).filtration.gradedRefiltrationSubalgebra W).incl x) := by
    change (((liePiEval i).toLinearMap.comp
      ((pi D).filtration.gradedRefiltrationSubalgebra W).incl.toLinearMap).baseChange ℝ) x = _
    rw [LinearMap.baseChange_comp]
    rfl
  apply and_congr htop
  constructor
  · intro h i hi
    exact (hcomp i) ▸ h ⟨i, hi⟩
  · intro h i
    exact (hcomp i.val).symm ▸ h i.val i.property

theorem native_refiltered_frozen_invariant {J : Type*}
    (Q : RationalFilteredNilmanifold
      (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
    (hEF : E.filtration = (pi D).filtration.gradedRefiltration W)
    (eta : J → ∀ i, L i →ₗ[ℚ] ℚ) (S : (D a).Space → ℂ)
    (hinvariant : ∀ z, z ∈ (D a).filtration.realification.subgroup (s + 1) →
      (∀ j, realifyFunctional (eta j a) z.coord = 0) → ∀ x, S (z • x) = S x)
    (hfrequency : ∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W (s + 1) →
      realifyFunctional (piFrequency (eta j)) x = 0)
    (l r : (D a).RealGroup) (z x : E.RealGroup)
    (hz : realificationLieHom (nativeRefilteredMap D a W E) z.coord = 0) :
    let φ := NilpotentLieBCHGroup.realificationMap
      (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := (D a).filtration.lowerCentralSeries_eq_bot) (refilteredComponentMap D W a)
    S (QuotientGroup.mk (l * φ (z * x) * r)) = S (QuotientGroup.mk (l * φ x * r)) := by
  let φ := NilpotentLieBCHGroup.realificationMap
    (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := (D a).filtration.lowerCentralSeries_eq_bot) (refilteredComponentMap D W a)
  let z' : (pi D).RealGroup := NilpotentLieBCHGroup.realificationMap
    (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := (pi D).filtration.lowerCentralSeries_eq_bot)
    ((pi D).filtration.gradedRefiltrationSubalgebra W).incl z
  obtain ⟨htop, hother⟩ := (refilteredReconstructionMap_real_kernel D a W z.coord).mp
    ((nativeRefilteredMap_real_kernel D a W E Q hEF z.coord).mp hz)
  have hproj : φ z = productProjectionHom D a z' := by
    apply NilpotentLieBCHGroup.ext
    change (((liePiEval a).toLinearMap.comp
      ((pi D).filtration.gradedRefiltrationSubalgebra W).incl.toLinearMap).baseChange ℝ) z.coord = _
    rw [LinearMap.baseChange_comp]
    rfl
  have hzlayer : φ z ∈ (D a).filtration.realification.subgroup (s + 1) := by
    rw [hproj]
    exact productProjectionHom_mem_layer D a (s + 1) z'
      ((pi D).filtration.realGradedRefiltrationLayer_le W (s + 1) htop)
  have hinv : ∀ y, S (φ z • y) = S y := by
    rw [hproj]
    apply refiltered_product_kernel_invariant D a W eta S hinvariant hfrequency z' htop
    intro i hi
    apply NilpotentLieBCHGroup.ext
    exact hother i hi
  have hcomm := (D a).filtration.realification.top_commutes (φ z) hzlayer l
  change S (QuotientGroup.mk (l * φ (z * x) * r)) = S (QuotientGroup.mk (l * φ x * r))
  rw [map_mul]
  have heq : l * (φ z * φ x) * r = φ z * (l * φ x * r) := by
    calc
      l * (φ z * φ x) * r = (l * φ z) * φ x * r := by simp only [mul_assoc]
      _ = (φ z * l) * φ x * r := by rw [hcomm.eq]
      _ = φ z * (l * φ x * r) := by simp only [mul_assoc]
  rw [heq]
  exact hinv (QuotientGroup.mk (l * φ x * r))

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
  (E : RationalFilteredNilmanifold (D.filtration.gradedRefiltrationSubalgebra W) (s + 1) e)

theorem singleRefilteredQuotient_real_kernel
    (hEF : E.filtration = D.filtration.gradedRefiltration W)
    (x : ℝ ⊗[ℚ] D.filtration.gradedRefiltrationSubalgebra W) :
    realificationLieHom (lieQuotientMap (E.filtration.layerIdeal (s + 1))) x = 0 ↔
      realificationLieHom (D.filtration.gradedRefiltrationSubalgebra W).incl x ∈
        D.filtration.realGradedRefiltrationLayer W (s + 1) := by
  change (E.filtration.layerIdeal (s + 1)).toSubmodule.mkQ.baseChange ℝ x = 0 ↔ _
  rw [realification_mkQ_eq_zero_iff]
  change x ∈ E.filtration.realification.layer (s + 1) ↔ _
  rw [hEF]
  exact D.filtration.mem_native_refiltration_layer W (s + 1) x

theorem single_refiltered_frozen_invariant
    (hEF : E.filtration = D.filtration.gradedRefiltration W)
    (S : D.Space → ℂ)
    (hinvariant : ∀ z : D.RealGroup,
      z.coord ∈ D.filtration.realGradedRefiltrationLayer W (s + 1) →
        ∀ x, S (z • x) = S x)
    (l r : D.RealGroup) (z x : E.RealGroup)
    (hz : realificationLieHom (lieQuotientMap (E.filtration.layerIdeal (s + 1))) z.coord = 0) :
    let φ := NilpotentLieBCHGroup.realificationMap
      (hnil := E.filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) (D.filtration.gradedRefiltrationSubalgebra W).incl
    S (QuotientGroup.mk (l * φ (z * x) * r)) = S (QuotientGroup.mk (l * φ x * r)) := by
  let φ := NilpotentLieBCHGroup.realificationMap
    (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) (D.filtration.gradedRefiltrationSubalgebra W).incl
  have htop : (φ z).coord ∈ D.filtration.realGradedRefiltrationLayer W (s + 1) :=
    (singleRefilteredQuotient_real_kernel D W E hEF z.coord).mp hz
  have hzlayer : φ z ∈ D.filtration.realification.subgroup (s + 1) :=
    D.filtration.realGradedRefiltrationLayer_le W (s + 1) htop
  have hcomm := D.filtration.realification.top_commutes (φ z) hzlayer l
  change S (QuotientGroup.mk (l * φ (z * x) * r)) = S (QuotientGroup.mk (l * φ x * r))
  rw [map_mul]
  have heq : l * (φ z * φ x) * r = φ z * (l * φ x * r) := by
    calc
      l * (φ z * φ x) * r = (l * φ z) * φ x * r := by simp only [mul_assoc]
      _ = (φ z * l) * φ x * r := by rw [hcomm.eq]
      _ = φ z * (l * φ x * r) := by simp only [mul_assoc]
  rw [heq]
  exact hinvariant (φ z) htop (QuotientGroup.mk (l * φ x * r))

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.MissingCoordinateNiltestApproximation
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

open scoped TensorProduct

theorem niltest_eval_eq_of_zero_coordinate {σ L : Type*} [Fintype σ]
    [LieRing L] [LieAlgebra ℚ L]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d : ℕ} {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}
    (M : D.MultidegreeStructure bound) (i : σ) (hi : bound i = 0)
    (T : D.Niltest (fun _ : σ => 1)) (g : M.filtration.realification.PolynomialOrbit)
    (hT : T.orbit = M.orbitToOrdinary g) (x y : σ → ℤ)
    (hxy : ∀ j, j ≠ i → x j = y j) : T.eval x = T.eval y := by
  unfold RationalFilteredNilmanifold.Niltest.eval
  rw [hT, M.orbitToOrdinary_eval, M.orbitToOrdinary_eval]
  apply congrArg T.observable
  apply congrArg QuotientGroup.mk
  exact M.filtration.realification.polynomialOrbitEval_eq_of_zero_coordinate i hi g x y hxy

end Erdos3.RationalFilteredNilmanifold.MultidegreeStructure

end

section

namespace Erdos3

open Module VectorPolynomial RationalFilteredNilmanifold
open RationalFilteredNilmanifold.MultidegreeStructure
open scoped TensorProduct BigOperators NNReal

theorem exists_missing_coordinate_niltest_approximation (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} {p : ℝ}
      (T : D.Niltest (fun _ : Fin (s + 1) => 1)), T.ComplexityLE p → T.normBound ≤ 1 →
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((p + 2) ^ a) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (c : Fin m → ℂ) (F : Fin (s + 1) → Fin m → (Fin (s + 1) → ℤ) → ℂ),
          (∀ j, ‖c j‖ ≤ 2) ∧ (∀ i j x, ‖F i j x‖ ≤ 1) ∧
          (∀ i j x y, (∀ k, k ≠ i → x k = y k) → F i j x = F i j y) ∧
          ∀ x, ‖T.eval x - ∑ j, c j * ∏ i, F i j x‖ ≤ epsilon := by
  obtain ⟨B, _, hsplit⟩ := exists_multidegree_downset_splitting s ((s + 1) * s) a
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C (s + 1) + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p T hT hnorm epsilon hepsilon hscale
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hT.1.1
  let q := p + (s + 1 : ℕ)
  have hpq : p ≤ q := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hq : 0 ≤ q := hp.trans hpq
  have hcost : (q + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  let M := D.totalDegreeMultidegree (Fin (s + 1)) hT.1
  let J := missingCoordinateDownset s
  have hJ : ∀ i, IsLowerSet (J i) := missingCoordinateDownset_lower s
  let K := fun i => M.filtration.positivePolynomialAlgebra ⧸
    restrictedOutsideDownsetIdeal M.filtration.positivePolynomialAlgebra (J i) (hJ i)
  let : ∀ i, TopologicalSpace (ℝ ⊗[ℚ] K i) := fun _ => moduleTopology ℝ _
  let : ∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] K i) :=
    fun _ => IsModuleTopology.isTopologicalAddGroup ℝ _
  let : ∀ i, T2Space (ℝ ⊗[ℚ] K i) :=
    fun i => realification_moduleTopology_t2 (M.positivePolynomialDownsetFinBasis (J i) (hJ i) q)
  have hM : M.ComplexityLE q := (D.totalDegreeMultidegree_complexity (Fin (s + 1)) hT.1).mono M hpq
  have hfamily : (Fintype.card (Fin (s + 1)) : ℝ) ≤ q + 2 := by
    simp only [Fintype.card_fin]
    dsimp [q]
    linarith only [hp]
  have hcover : ∀ b, b ≠ 0 → (∀ i, b ∉ J i) → M.filtration.layer (fun k => b k) = ⊥ :=
    fun b _ hb => missingCoordinateDownset_terminal D.filtration b hb
  have hscaleq : 1 / epsilon ≤ Real.exp ((q + 2) ^ a) :=
    hscale.trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) (by linarith only [hpq]) a))
  obtain ⟨r, _, _, b, hb, hstable, hE, _, h, _, n, hn, _, hcount, U,
    hUnorm, _, _, hUorbit, happrox⟩ :=
    hsplit (I := Unit) (α := Fin (s + 1)) M J hJ q (by simp) hM hfamily hcover
      (D.filtration.realTotalDegreeOrbit T.orbit) epsilon hepsilon hscaleq
      (by simpa using Real.one_le_exp hq)
  let V := fun i => M.positivePolynomialDownsetModelMultidegree (J i) (hJ i) r b hb hstable
  have hzero (i : Fin (s + 1)) (v : Fin (s + 1) → ℕ)
      (hv : ¬v ≤ missingCoordinateBound s i) : (V i).filtration.layer v = ⊥ := by
    let c : Fin (s + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm v
    exact M.filtration.positivePolynomialDownsetQuotient_terminal (J i) (hJ i) c hv
  let V' := fun i => (V i).restrictBound (missingCoordinateBound s i)
    (missingCoordinateBound_le s i) (hzero i)
  have hindependent (i : Fin (s + 1)) (j : Fin (n i)) (x y : Fin (s + 1) → ℤ)
      (hxy : ∀ k, k ≠ i → x k = y k) : (U i j).eval x = (U i j).eval y := by
    let g : (V i).filtration.realification.PolynomialOrbit :=
      M.filtration.positivePolynomialDownsetOrbit (J i) (hJ i) h
    let g' := (V i).filtration.restrictBoundRealOrbit (missingCoordinateBound s i) (hzero i) g
    exact (V' i).niltest_eval_eq_of_zero_coordinate i (by simp [missingCoordinateBound])
      (U i j) g' (hUorbit i j) x y hxy
  have hlip : (T.lipBound : ℝ) ≤ Real.exp q := by
    have hobs := T.observable_budget hT
    have hnonneg := T.normBound.coe_nonneg
    exact (by linarith only [hobs, hnonneg] : (T.lipBound : ℝ) ≤ Real.exp p).trans
      (Real.exp_le_exp.mpr hpq)
  have hub : ∀ x, ‖T.observable x‖ ≤ 1 := fun x =>
    (T.norm_le x).trans (show (T.normBound : ℝ) ≤ 1 from hnorm)
  obtain ⟨coeff, hcoeff, _, herr⟩ := happrox (fun _ : Unit => T.observable) T.lipBound hlip
    (fun _ => T.lipschitz) (fun _ => hub)
  have hscalar := scalar_error_le_of_vector_error (I := Unit) (J := ∀ i, Fin (n i))
    (S := (Fin (s + 1) → ℤ)) (epsilon := epsilon)
    (fun _ : Unit => fun x => T.observable (QuotientGroup.mk
      (M.filtration.realification.polynomialOrbitEval x (D.filtration.realTotalDegreeOrbit T.orbit))))
    (fun j x => ∏ i, (U i (j i)).eval x) coeff herr ()
  let W := ∀ i, Fin (n i)
  let : Nonempty W := ⟨fun i => ⟨0, hn i⟩⟩
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  refine ⟨Fintype.card W, Fintype.card_pos, hcount.trans (Real.exp_le_exp.mpr hcost),
    (fun j => coeff (e j) ()), (fun i j x => (U i (e j i)).eval x),
    (fun j => hcoeff (e j) ()), ?_, ?_, ?_⟩
  · intro i j x
    exact ((U i (e j i)).norm_eval_le x).trans (by rw [hUnorm]; rfl)
  · intro i j x y hxy
    exact hindependent i (e j i) x y hxy
  · intro x
    have hval : T.observable (QuotientGroup.mk
        (M.filtration.realification.polynomialOrbitEval x
          (D.filtration.realTotalDegreeOrbit T.orbit))) = T.eval x := by
      exact congrArg (fun z => T.observable (QuotientGroup.mk z))
        (D.filtration.realTotalDegreeOrbit_eval T.orbit x)
    have hs := hscalar x
    rw [hval] at hs
    have hsum := e.sum_comp (fun j => coeff j () * ∏ i, (U i (j i)).eval x)
    rw [hsum]
    simpa only [mul_comm] using hs

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TensorSquarePairComparison
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped TensorProduct

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {σ : Type*} [Fintype σ] {bound : σ → ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter bound p)

noncomputable def rationalDilation (r : ℚ) : NativeMultidegreeNilcharacter bound p :=
  { W with orbit := W.multi.filtration.realification.rationalDilationOrbit r W.orbit }

theorem rationalDilation_eval_rescaled (r : ℚ) (q : ℤ) (hr : r * (q : ℚ) = 1)
    (a : Fin W.outputDim) (x : σ → ℤ) :
    (W.rationalDilation r).eval a (fun i => q * x i) = W.eval a x := by
  unfold eval rationalDilation
  rw [W.multi.filtration.realification.rationalDilationOrbit_rescaled r q hr]

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_quadratic_integer_translation_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (a b : Fin 2 → ℤ),
      NativeIntegerVectorEquivalence 1 ((p + C) ^ C)
        (fun i x => W.eval i (x + a)) (fun i x => W.eval i (x + b)) := by
  obtain ⟨C, hC, htranslate⟩ :=
    UnitVerticalObservable.exists_integer_translation_equivalence_budget 1
  refine ⟨C, hC, ?_⟩
  intro p W a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have htop : W.multi.realSubgroup (mixedCorrelationDegree 1) =
      W.model.filtration.realification.subgroup 2 := by
    have hsum : (∑ i, mixedCorrelationDegree 1 i) = 2 := by decide
    simpa only [hsum] using W.multi.realSubgroup_top
  let V : W.model.UnitVerticalObservable (W.model.filtration.realification.subgroup 2)
      (Fin W.outputDim) p :=
    { W.vertical with
      vertical := fun i z hz x => W.vertical.vertical i z (htop.symm ▸ hz) x
      integral := fun z hz hL => W.vertical.integral z (htop.symm ▸ hz) hL }
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have E := htranslate W.model V (W.multi.orbitToOrdinary W.orbit) hp W.complexity.1 hdim a b
  refine ⟨E.left_dimension, E.right_dimension, ?_⟩
  intro i j
  obtain ⟨F⟩ := E.expansion i j
  have heq (k : Fin W.outputDim) (x : Fin 2 → ℤ) :
      V.observable k (QuotientGroup.mk (W.model.filtration.realification.polynomialOrbitEval
        (fun _ : Fin 2 => 1) x (W.multi.orbitToOrdinary W.orbit))) = W.eval k x := by
    rw [W.multi.orbitToOrdinary_eval]
    rfl
  have hf : (fun x => V.observable i (QuotientGroup.mk
      (W.model.filtration.realification.polynomialOrbitEval (fun _ : Fin 2 => 1)
        (x + a) (W.multi.orbitToOrdinary W.orbit))) *
      star (V.observable j (QuotientGroup.mk
        (W.model.filtration.realification.polynomialOrbitEval (fun _ : Fin 2 => 1)
          (x + b) (W.multi.orbitToOrdinary W.orbit))))) =
      (fun x => W.eval i (x + a) * star (W.eval j (x + b))) := by
    funext x
    rw [heq, heq]
  exact ⟨hf ▸ F⟩

theorem half_dilation_integer_representative {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
    (x : Fin 2 → ℤ) (j : Fin W.outputDim) :
    (W.rationalDilation (1 / 2)).eval j (fun i => x i - ((x i : ZMod 2).val : ℤ)) =
      W.eval j (fun i => x i / 2) := by
  have hx : (fun i => x i - ((x i : ZMod 2).val : ℤ)) = (fun i => 2 * (x i / 2)) := by
    funext i
    rw [ZMod.val_intCast]
    omega
  rw [hx]
  exact W.rationalDilation_eval_rescaled (1 / 2) 2 (by norm_num) j _

theorem exists_half_dilation_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p),
      NativeIntegerVectorEquivalence 1 ((p + C) ^ C)
        (W.rationalDilation (1 / 2)).eval (fun j x => W.eval j (fun i => x i / 2)) := by
  obtain ⟨A, _, hshift⟩ := exists_quadratic_integer_translation_equivalence
  obtain ⟨B, _, hparity⟩ := exists_pairParityIndicator_expansion
  obtain ⟨D, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + Polynomial.C B + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((T + Polynomial.C D) ^ D + T + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let V := W.rationalDilation (1 / 2)
  let t : ℝ := (p + A) ^ A + B + p + 2
  have ha : 0 ≤ (p + A) ^ A := by positivity
  have hb : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; linarith
  have hat : (p + A) ^ A ≤ t := by dsimp [t]; linarith
  have hbt : (B : ℝ) ≤ t := by dsimp [t]; linarith
  have hbound : (t + D) ^ D + t + 2 ≤ (p + C) ^ C := by
    simpa [T, t, X, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (t + D) ^ D := by positivity
  have hpc : p ≤ (p + C) ^ C := by linarith
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpc)
  refine ⟨hdim, hdim, ?_⟩
  intro i j
  let F (r : Fin 2 → ZMod 2) (x : Fin 2 → ℤ) :=
    V.eval i x * star (V.eval j (fun k => x k - ((r k).val : ℤ)))
  have hF (r : Fin 2 → ZMod 2) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 t (F r)) := by
    obtain ⟨E⟩ := (hshift V 0 (fun k => -((r k).val : ℤ))).expansion i j
    have heq : (fun x => V.eval i (x + 0) * star (V.eval j (x + fun k => -((r k).val : ℤ)))) = F r := by
      funext x
      simp only [F, add_zero, sub_eq_add_neg]
      rfl
    rw [heq] at E
    exact ⟨E.mono hat⟩
  have hterm (r : Fin 2 → ZMod 2) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
      ((t + D) ^ D) (fun x => pairParityIndicator r x * F r x)) :=
    hmul ht ((Classical.choice (hparity r)).mono hbt) (Classical.choice (hF r))
  have hc : (Fintype.card (Fin 2 → ZMod 2) : ℝ) ≤ Real.exp 2 := by
    norm_num only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hh := Real.add_one_le_exp (1 : ℝ)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hcost : (∑ _ : Fin 2 → ZMod 2, ‖(1 : ℂ)‖) ≤ Real.exp 2 := by simpa using hc
  let S := NativeIntegerExpansion.weightedSum (fun r => Classical.choice (hterm r)) (fun _ => 1)
    (by norm_num : (0 : ℝ) ≤ 2) hc hcost
  have heq : (fun x => ∑ r : Fin 2 → ZMod 2, (1 : ℂ) * (pairParityIndicator r x * F r x)) =
      (fun x => V.eval i x * star (W.eval j (fun k => x k / 2))) := by
    funext x
    let r : Fin 2 → ZMod 2 := fun k => (x k : ZMod 2)
    rw [Finset.sum_eq_single r]
    · simp only [pairParityIndicator, r, ite_true, one_mul, F]
      rw [show V.eval j (fun k => x k - ((x k : ZMod 2).val : ℤ)) =
        W.eval j (fun k => x k / 2) from W.half_dilation_integer_representative x j]
    · intro a _ ha
      have hne : (fun k => (x k : ZMod 2)) ≠ a := fun h => ha h.symm
      simp only [pairParityIndicator, hne, ite_false, zero_mul, mul_zero]
    · simp
  rw [heq] at S
  exact ⟨S.mono (by linarith)⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_unit_pair_replacement_error {I J : Type*} [Fintype I] [Fintype J]
    (u : I → ℂ) (v : J → ℂ) (hu : ∑ i, ‖u i‖ ^ 2 = 1) (hv : ∑ j, ‖v j‖ ^ 2 = 1)
    (huc : ∀ i, ‖u i‖ ≤ 1) (hvc : ∀ j, ‖v j‖ ≤ 1)
    (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (G : I → J → ℂ) :
    ‖star a * b - ∑ ij : I × J,
      (star (a * star (u ij.1)) * (b * star (v ij.2))) * G ij.1 ij.2‖ ≤
      ∑ ij : I × J, ‖star (u ij.1) * v ij.2 - G ij.1 ij.2‖ := by
  have hleft := congrArg star (complex_unit_vector_resolution u hu a)
  simp only [star_sum, star_mul] at hleft
  have hright := complex_unit_vector_resolution v hv b
  have hrepr : star a * b = ∑ ij : I × J,
      (star (a * star (u ij.1)) * (b * star (v ij.2))) * (star (u ij.1) * v ij.2) := by
    conv_lhs => rw [hleft, hright]
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [star_mul]
    ring
  rw [hrepr, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro ij _
  rw [← mul_sub, norm_mul]
  have hcap : ‖star (a * star (u ij.1)) * (b * star (v ij.2))‖ ≤ 1 := by
    rw [norm_mul, norm_star]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans (huc _)
    · rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (hvc _)
  exact mul_le_of_le_one_left (norm_nonneg _) hcap

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def halfDilationExchangeCorrection
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (a b : Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∑ ij : Fin W.outputDim × Fin W.outputDim,
    (star ((W.rationalDilation (1 / 2)).eval a x * star (W.eval ij.1 (fun k => x k / 2))) *
      ((W.rationalDilation (1 / 2)).eval b (fun k => x k.rev) *
        star (W.eval ij.2 (fun k => x k.rev / 2)))) * G ij.1 ij.2 (fun k => x k / 2)

theorem halfDilationExchangeCorrection_pointwise_error
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (a b : Fin W.outputDim) (x : Fin 2 → ℤ) :
    ‖(W.rationalDilation (1 / 2)).antisymmetricKernel a b (x 0) (x 1) -
        W.halfDilationExchangeCorrection G a b x‖ ≤
      ∑ ij : Fin W.outputDim × Fin W.outputDim,
        ‖W.antisymmetricKernel ij.1 ij.2 (x 0 / 2) (x 1 / 2) -
          G ij.1 ij.2 (fun k => x k / 2)‖ := by
  have hinput (z : Fin 2 → ℤ) : correlationInput (z 0) (z 1) = z := by
    funext k
    fin_cases k <;> rfl
  have hswap (z : Fin 2 → ℤ) : correlationInput (z 1) (z 0) = (fun k => z k.rev) := by
    funext k
    fin_cases k <;> rfl
  simp only [antisymmetricKernel, hinput x, hswap x,
    hinput (fun k => x k / 2), hswap (fun k => x k / 2), halfDilationExchangeCorrection]
  exact norm_unit_pair_replacement_error
    (fun i => W.eval i (fun k => x k / 2)) (fun j => W.eval j (fun k => x k.rev / 2))
    (W.unit_eval _) (W.unit_eval _) (fun i => W.norm_eval i _) (fun j => W.norm_eval j _)
    ((W.rationalDilation (1 / 2)).eval a x) ((W.rationalDilation (1 / 2)).eval b (fun k => x k.rev))
    ((W.rationalDilation (1 / 2)).norm_eval a _) ((W.rationalDilation (1 / 2)).norm_eval b _)
    (fun i j => G i j (fun k => x k / 2))

theorem halfDilationExchangeCorrection_mean_error {N : ℕ} [NeZero N]
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) {ε : ℝ}
    (herr : ∀ i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.antisymmetricKernel i j ((x 0).val : ℤ) ((x 1).val : ℤ) -
        G i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a b : Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖(W.rationalDilation (1 / 2)).antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
        W.halfDilationExchangeCorrection G a b (fun k => ((x k).val : ℤ))‖) ≤
      4 * (W.outputDim : ℝ) ^ 2 * ε := by
  have hmean := Finset.expect_le_expect (s := Finset.univ)
    (fun (x : Fin 2 → ZMod N) _ => W.halfDilationExchangeCorrection_pointwise_error G a b (fun k => ((x k).val : ℤ)))
  rw [Finset.expect_sum_comm] at hmean
  have he (ij : Fin W.outputDim × Fin W.outputDim) :
      (𝔼 x : Fin 2 → ZMod N,
        ‖W.antisymmetricKernel ij.1 ij.2 (((x 0).val : ℤ) / 2) (((x 1).val : ℤ) / 2) -
          G ij.1 ij.2 (fun k => ((x k).val : ℤ) / 2)‖) ≤ 4 * ε := by
    have h := expect_pair_cyclicHalf_le (fun x : Fin 2 → ZMod N =>
      ‖W.antisymmetricKernel ij.1 ij.2 ((x 0).val : ℤ) ((x 1).val : ℤ) -
        G ij.1 ij.2 (fun k => ((x k).val : ℤ))‖) (fun _ => norm_nonneg _)
    simp only [cyclicHalf_val, Int.natCast_ediv, Nat.cast_ofNat] at h
    exact h.trans (mul_le_mul_of_nonneg_left (herr ij.1 ij.2) (by norm_num))
  apply hmean.trans
  calc
    _ ≤ ∑ _ : Fin W.outputDim × Fin W.outputDim, 4 * ε :=
      Finset.sum_le_sum (fun ij _ => he ij)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      ring

theorem halfDilationExchangeCorrection_norm {N : ℕ} [NeZero N]
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) {B : ℝ}
    (hG : ∀ i j (x : Fin 2 → ZMod N), ‖G i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (a b : Fin W.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.halfDilationExchangeCorrection G a b (fun k => ((x k).val : ℤ))‖ ≤
      (W.outputDim : ℝ) ^ 2 * B := by
  unfold halfDilationExchangeCorrection
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin W.outputDim × Fin W.outputDim, B := by
      apply Finset.sum_le_sum
      intro ij _
      rw [norm_mul]
      have hc : ‖star ((W.rationalDilation (1 / 2)).eval a (fun k => ((x k).val : ℤ)) *
          star (W.eval ij.1 (fun k => ((x k).val : ℤ) / 2))) *
          ((W.rationalDilation (1 / 2)).eval b (fun k => ((x k.rev).val : ℤ)) *
          star (W.eval ij.2 (fun k => ((x k.rev).val : ℤ) / 2)))‖ ≤ 1 := by
        rw [norm_mul, norm_star]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
        · rw [norm_mul, norm_star]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            ((W.rationalDilation (1 / 2)).norm_eval a _)).trans (W.norm_eval _ _)
        · rw [norm_mul, norm_star]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            ((W.rationalDilation (1 / 2)).norm_eval b _)).trans (W.norm_eval _ _)
      apply (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      have h := hG ij.1 ij.2 (fun k => cyclicHalf (x k))
      simpa only [cyclicHalf_val, Int.natCast_ediv, Nat.cast_ofNat] using h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul, pow_two]

theorem exists_halfDilationExchangeCorrection_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p), 0 ≤ q →
      ∀ G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (G i j))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C)
        (W.halfDilationExchangeCorrection G a b)) := by
  obtain ⟨A, _, hcompare⟩ := exists_half_dilation_equivalence
  obtain ⟨B, _, hhalf⟩ := NativeIntegerExpansion.exists_halving_expansion
  obtain ⟨D, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + Polynomial.C A) ^ A + (X + Polynomial.C B) ^ B + X + 2
  let U := (T + Polynomial.C D) ^ D + T
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((U + Polynomial.C D) ^ D + 2 * T + 2)
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG a b
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q
  let t := (v + A) ^ A + (v + B) ^ B + v + 2
  let u := (t + D) ^ D + t
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpt : p ≤ t := by
    have hA : 0 ≤ (v + A) ^ A := by positivity
    have hB : 0 ≤ (v + B) ^ B := by positivity
    dsimp [t, v]
    dsimp [v] at hA hB
    linarith
  have hAt : (p + A) ^ A ≤ t := by
    apply (pow_le_pow_left₀ (by positivity) (show p + A ≤ v + A by dsimp [v]; linarith) A).trans
    dsimp [t]
    have hB : 0 ≤ (v + B) ^ B := by positivity
    linarith
  have hBt : (q + B) ^ B ≤ t := by
    apply (pow_le_pow_left₀ (by positivity) (show q + B ≤ v + B by dsimp [v]; linarith) B).trans
    dsimp [t]
    have hA : 0 ≤ (v + A) ^ A := by positivity
    linarith
  have htu : t ≤ u := by
    have hh : 0 ≤ (t + D) ^ D := by positivity
    dsimp [u]
    linarith
  have hprod : (t + D) ^ D ≤ u := by dsimp [u]; linarith
  have hbound : (u + D) ^ D + (2 * t + 2) ≤ (p + q + C) ^ C := by
    simpa [T, U, X, t, u, v, Polynomial.eval₂_pow, add_assoc] using hbudget v hv
  let V := W.rationalDilation (1 / 2)
  let Amap : Fin 2 → ((Fin 2 → ℤ) →+ ℤ) :=
    fun k => { toFun := fun x => x k.rev, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hterm (ij : Fin W.outputDim × Fin W.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((u + D) ^ D)
        (fun x => (star (V.eval a x * star (W.eval ij.1 (fun k => x k / 2))) *
          (V.eval b (fun k => x k.rev) * star (W.eval ij.2 (fun k => x k.rev / 2)))) *
          G ij.1 ij.2 (fun k => x k / 2))) := by
    obtain ⟨E⟩ := (hcompare W).expansion a ij.1
    obtain ⟨F⟩ := (hcompare W).expansion b ij.2
    obtain ⟨H⟩ := hhalf hq (Classical.choice (hG ij.1 ij.2))
    obtain ⟨K⟩ := hmul ht (E.conjugate.mono hAt) ((F.linearPullbackHom Amap).mono hAt)
    exact hmul hu (K.mono hprod) (H.mono (hBt.trans htu))
  have hc : (Fintype.card (Fin W.outputDim × Fin W.outputDim) : ℝ) ≤ Real.exp (2 * t + 2) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul W.output_bound W.output_bound (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add, two_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hcost : (∑ _ : Fin W.outputDim × Fin W.outputDim, ‖(1 : ℂ)‖) ≤ Real.exp (2 * t + 2) := by
    simpa using hc
  let S := NativeIntegerExpansion.weightedSum (fun ij => Classical.choice (hterm ij)) (fun _ => 1)
    (by linarith : 0 ≤ 2 * t + 2) hc hcost
  refine ⟨?_⟩
  change NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C)
    (fun x => W.halfDilationExchangeCorrection G a b x)
  simpa only [one_mul, halfDilationExchangeCorrection, V] using S.mono hbound

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def tensorSquareExchangeCorrection
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (a b : Fin (W.outputDim ^ 2)) (x : Fin 2 → ℤ) : ℂ :=
  G ((tensorIndexEquiv W.outputDim 2).symm a 0) ((tensorIndexEquiv W.outputDim 2).symm b 0) x *
    G ((tensorIndexEquiv W.outputDim 2).symm a 1) ((tensorIndexEquiv W.outputDim 2).symm b 1) x

theorem tensorSquare_antisymmetricKernel (a b : Fin (W.outputDim ^ 2)) (h n : ℤ) :
    (W.tensorPower 2).antisymmetricKernel a b h n =
      W.antisymmetricKernel ((tensorIndexEquiv W.outputDim 2).symm a 0)
        ((tensorIndexEquiv W.outputDim 2).symm b 0) h n *
      W.antisymmetricKernel ((tensorIndexEquiv W.outputDim 2).symm a 1)
        ((tensorIndexEquiv W.outputDim 2).symm b 1) h n := by
  simp only [antisymmetricKernel, tensorPower_eval, Fin.prod_univ_two, star_mul]
  ring

theorem tensorSquareExchangeCorrection_norm {N : ℕ} [NeZero N]
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) {B : ℝ}
    (hB : 0 ≤ B)
    (hcap : ∀ i j (x : Fin 2 → ZMod N), ‖G i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (a b : Fin (W.outputDim ^ 2)) (x : Fin 2 → ZMod N) :
    ‖W.tensorSquareExchangeCorrection G a b (fun k => ((x k).val : ℤ))‖ ≤ B ^ 2 := by
  rw [tensorSquareExchangeCorrection, norm_mul, pow_two B]
  exact mul_le_mul (hcap _ _ x) (hcap _ _ x) (norm_nonneg _) hB

theorem tensorSquareExchangeCorrection_mean_error {N : ℕ} [NeZero N]
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) {B ε : ℝ}
    (hB : 0 ≤ B)
    (hcap : ∀ i j (x : Fin 2 → ZMod N), ‖G i j (fun k => ((x k).val : ℤ))‖ ≤ B)
    (herr : ∀ i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.antisymmetricKernel i j ((x 0).val : ℤ) ((x 1).val : ℤ) -
        G i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a b : Fin (W.outputDim ^ 2)) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖(W.tensorPower 2).antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
        W.tensorSquareExchangeCorrection G a b (fun k => ((x k).val : ℤ))‖) ≤ (1 + B) * ε := by
  let i := (tensorIndexEquiv W.outputDim 2).symm a
  let j := (tensorIndexEquiv W.outputDim 2).symm b
  let K (r : Fin 2) (x : Fin 2 → ZMod N) :=
    W.antisymmetricKernel (i r) (j r) ((x 0).val : ℤ) ((x 1).val : ℤ)
  let F (r : Fin 2) (x : Fin 2 → ZMod N) := G (i r) (j r) (fun k => ((x k).val : ℤ))
  have hpoint (x : Fin 2 → ZMod N) :
      ‖K 0 x * K 1 x - F 0 x * F 1 x‖ ≤
        ‖K 1 x - F 1 x‖ + B * ‖K 0 x - F 0 x‖ := by
    have heq : K 0 x * K 1 x - F 0 x * F 1 x =
        K 0 x * (K 1 x - F 1 x) + (K 0 x - F 0 x) * F 1 x := by ring
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    apply add_le_add
    · exact mul_le_of_le_one_left (norm_nonneg _) (W.antisymmetricKernel_norm _ _ _ _)
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hcap _ _ x) (norm_nonneg (K 0 x - F 0 x))
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hpoint x)
  rw [Finset.expect_add_distrib, ← Finset.mul_expect] at hm
  have h0 : (𝔼 x, ‖K 0 x - F 0 x‖) ≤ ε := herr _ _
  have h1 : (𝔼 x, ‖K 1 x - F 1 x‖) ≤ ε := herr _ _
  have hbnd := hm.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h0 hB))
  have hfinal : (𝔼 x, ‖K 0 x * K 1 x - F 0 x * F 1 x‖) ≤ (1 + B) * ε :=
    hbnd.trans_eq (by ring)
  simpa only [K, F, i, j, tensorSquare_antisymmetricKernel, tensorSquareExchangeCorrection] using hfinal

theorem exists_tensorSquareExchangeCorrection_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p), 0 ≤ q →
      ∀ G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (G i j))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((q + C) ^ C)
        (W.tensorSquareExchangeCorrection G a b)) := by
  obtain ⟨C, hC, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG a b
  exact hmul hq (Classical.choice (hG _ _)) (Classical.choice (hG _ _))

theorem explicit_half_root_exchange_mean_error {N : ℕ} [NeZero N]
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) {ε : ℝ}
    (hcap : ∀ i j (x : Fin 2 → ZMod N), ‖G i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.antisymmetricKernel i j ((x 0).val : ℤ) ((x 1).val : ℤ) -
        G i j (fun k => ((x k).val : ℤ))‖) ≤ ε)
    (a b : Fin (W.outputDim ^ 2)) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖((W.rationalDilation (1 / 2)).tensorPower 2).antisymmetricKernel a b
          ((x 0).val : ℤ) ((x 1).val : ℤ) -
        (W.rationalDilation (1 / 2)).tensorSquareExchangeCorrection
          (W.halfDilationExchangeCorrection G) a b (fun k => ((x k).val : ℤ))‖) ≤
      (1 + (W.outputDim : ℝ) ^ 2) * (4 * (W.outputDim : ℝ) ^ 2 * ε) := by
  apply tensorSquareExchangeCorrection_mean_error (W.rationalDilation (1 / 2))
    (W.halfDilationExchangeCorrection G) (by positivity)
  · intro i j x
    simpa only [mul_one] using W.halfDilationExchangeCorrection_norm G hcap i j x
  · exact W.halfDilationExchangeCorrection_mean_error G herr

theorem exists_explicit_half_root_exchange_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p), 0 ≤ q →
      ∀ G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ i j, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (G i j))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C)
        ((W.rationalDilation (1 / 2)).tensorSquareExchangeCorrection
          (W.halfDilationExchangeCorrection G) a b)) := by
  obtain ⟨A, _, hhalf⟩ := exists_halfDilationExchangeCorrection_expansion
  obtain ⟨B, _, hsquare⟩ := exists_tensorSquareExchangeCorrection_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (((X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  obtain ⟨E⟩ := hsquare (W.rationalDilation (1 / 2)) (by positivity : 0 ≤ (p + q + A) ^ A)
    (W.halfDilationExchangeCorrection G) (hhalf W hq G hG) a b
  have hbound : ((p + q + A) ^ A + B) ^ B ≤ (p + q + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget (p + q) (add_nonneg hp hq)
  exact ⟨E.mono hbound⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedEvaluationCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

def mixedEvaluationEmbedding (s : ℕ) : Fin s ↪ ReplicatedIndex (mixedCorrelationDegree s) where
  toFun k := ⟨1, k⟩
  inj' := by
    intro i j hij
    exact Fin.ext (congrArg (fun z : ReplicatedIndex (mixedCorrelationDegree s) => z.2.val) hij)

def mixedEvaluationCoordinates (s : ℕ) : Finset (ReplicatedIndex (mixedCorrelationDegree s)) :=
  Finset.univ.map (mixedEvaluationEmbedding s)

@[simp] theorem mem_mixedEvaluationCoordinates (s : ℕ) (j : ReplicatedIndex (mixedCorrelationDegree s)) :
    j ∈ mixedEvaluationCoordinates s ↔ j.1 = 1 := by
  constructor
  · intro hj
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    rfl
  · intro hj
    rcases j with ⟨j, k⟩
    dsimp only at hj
    subst j
    exact Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩

@[simp] theorem mixedEvaluationCoordinates_card (s : ℕ) :
    (mixedEvaluationCoordinates s).card = s := by
  simp only [mixedEvaluationCoordinates, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem mixedEvaluationCoordinates_erase_card (s : ℕ)
    (i : ReplicatedIndex (mixedCorrelationDegree s)) (hi : i.1 = 1) :
    ((mixedEvaluationCoordinates s).erase i).card = s - 1 := by
  rw [Finset.card_erase_of_mem ((mem_mixedEvaluationCoordinates s i).mpr hi),
    mixedEvaluationCoordinates_card]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LowerRefilteredCyclicExpansion
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped NNReal TensorProduct

theorem exists_native_positive_reconstruction (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      (E.realLattice ⊓ (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ).range ≤
        D.realLattice.map (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ)) →
      ∀ (u : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
      (letI := D.metricSpace; LipschitzWith ℓ u) →
      (∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re ∧ (u x).re ≤ 1) →
      (∀ k ∈ (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ).ker, ∀ x,
        u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x)) →
      ∃ (v : E.Space → ℂ) (K : ℝ≥0),
        (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (letI := E.metricSpace; LipschitzWith K v) ∧
        (∀ y, (v y).im = 0 ∧ 0 ≤ (v y).re ∧ (v y).re ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧
        ∀ x, v (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ x)) = u (QuotientGroup.mk x) := by
  obtain ⟨c, _, hrec⟩ := exists_controlled_rational_image_reconstruction s
  let P : Polynomial ℕ := (Polynomial.X + 1 + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ hcover u ℓ hℓ hu hunit hker
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHt : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have ht : 0 ≤ p + 1 := add_nonneg hp zero_le_one
  have hpt : p ≤ p + 1 := le_add_of_nonneg_right zero_le_one
  have hexp : Real.exp p ≤ Real.exp (p + 1) := Real.exp_le_exp.mpr hpt
  have hub : ∀ x, ‖u x‖ ≤ (1 : ℝ≥0) := by
    intro x
    rw [← positiveClip_eq_self (u x) (hunit x)]
    exact norm_positiveClip_le_one _
  let := E.metricSpace
  obtain ⟨v, K, hK, hv, _, heval⟩ := hrec D.filtration.lowerCentralSeries_eq_bot
    E.filtration.lowerCentralSeries_eq_bot D.basis E.basis φ D.lattice E.lattice
    D.grid E.grid H D.grid_pos E.grid_pos hH D.outer_grid E.inner_grid E.outer_grid
    (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
    (fun i j => rationalHeightLE_ceil_exp (hφ i j)) hcover u hker ℓ 1 hu hub
    (p + 1) ht
    (by simpa only [Fintype.card_fin] using hD.1.trans hpt)
    (by simpa only [Fintype.card_fin] using hE.1.trans hpt)
    hHt (hE.2.1.trans hexp) (hℓ.trans hexp) (by simpa only [NNReal.coe_one] using Real.one_le_exp ht)
  obtain ⟨v', hv', hunit', hcap', heval'⟩ := exists_positive_lipschitz_reconstruction
    (fun x : D.RealGroup => u (QuotientGroup.mk x)) (fun x => hunit (QuotientGroup.mk x))
    (fun x => (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ x) : E.Space)) v hv heval
  have hcost : (p + 1 + c) ^ c ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨v', K, hK.trans (Real.exp_le_exp.mpr hcost), hv', hunit', hcap', heval'⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped NNReal TensorProduct

theorem exists_uniform_native_positive_reconstruction (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∃ Λ : Subgroup E.filtration.Group,
        Λ ≤ E.lattice ∧ (Λ.subgroupOf E.lattice).Characteristic ∧
        (Λ.subgroupOf E.lattice).Normal ∧ (Λ.subgroupOf E.lattice).FiniteIndex ∧
        (Λ.relIndex E.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates E.basis Λ)
          (hout : bchSubgroupCoordinates E.basis Λ ⊆ denominatorGrid N),
          let Q := E.withLattice Λ N hN hin hout
          Q.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ (u : D.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
            (letI := D.metricSpace; LipschitzWith ℓ u) →
            (∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re ∧ (u x).re ≤ 1) →
            (∀ k ∈ (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                (hM := E.filtration.lowerCentralSeries_eq_bot) φ).ker, ∀ x,
              u (QuotientGroup.mk (k * x)) = u (QuotientGroup.mk x)) →
            ∃ (v : Q.Space → ℂ) (K : ℝ≥0),
              (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (letI := Q.metricSpace; LipschitzWith K v) ∧
              (∀ y, (v y).im = 0 ∧ 0 ≤ (v y).re ∧ (v y).re ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧
              ∀ x, v (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                (hM := E.filtration.lowerCentralSeries_eq_bot) φ x)) = u (QuotientGroup.mk x) := by
  obtain ⟨a, _, hcover⟩ := exists_native_image_cover s
  obtain ⟨b, _, hrec⟩ := exists_native_positive_reconstruction s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C a) ^ a
  let P := Q + (Q + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hidx, N, hN, hin, hout, hQ, hLift⟩ :=
    hcover D E φ hp hD hE hφ
  let q := p + (p + a) ^ a
  have hpq : p ≤ q := le_add_of_nonneg_right (pow_nonneg (add_nonneg hp (Nat.cast_nonneg a)) _)
  have hq : 0 ≤ q := hp.trans hpq
  have hBq : (p + a) ^ a ≤ q := le_add_of_nonneg_left hp
  have hbound : q + (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Q, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg hq (Nat.cast_nonneg b)) _)).trans hbound
  have hcost : (q + b) ^ b ≤ (p + C) ^ C := (le_add_of_nonneg_left hq).trans hbound
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite,
    hidx.trans (Real.exp_le_exp.mpr (hBq.trans hqC)), N, hN, hin, hout,
    hQ.mono _ (hBq.trans hqC), ?_⟩
  intro u ℓ hℓ hu hunit hker
  obtain ⟨v, K, hK, hv, hunit', hcap, heval⟩ := hrec D (E.withLattice Λ N hN hin hout) φ hq
    (hD.mono D hpq) (hQ.mono _ hBq) (fun i j => (hφ i j).trans hpq) hLift
    u ℓ (hℓ.trans (Real.exp_le_exp.mpr hpq)) hu hunit hker
  exact ⟨v, K, hK.trans (Real.exp_le_exp.mpr hcost), hv, hunit', hcap, heval⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_native_immersion_local_inverse (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M), Function.Injective φ → ∀ {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∃ Λ : Subgroup E.filtration.Group,
        Λ ≤ E.lattice ∧ (Λ.subgroupOf E.lattice).Characteristic ∧
        (Λ.subgroupOf E.lattice).Normal ∧ (Λ.subgroupOf E.lattice).FiniteIndex ∧
        (Λ.relIndex E.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates E.basis Λ)
          (hout : bchSubgroupCoordinates E.basis Λ ⊆ denominatorGrid N),
          let Q := E.withLattice Λ N hN hin hout
          Q.GeometryComplexityLE ((p + C) ^ C) ∧
          letI := D.metricSpace
          letI := Q.metricSpace
          let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) φ
          ∀ x y : D.RealGroup,
            dist (QuotientGroup.mk (ψ x) : Q.Space) (QuotientGroup.mk (ψ y)) <
              Real.exp (-((p + C) ^ C)) →
            dist (QuotientGroup.mk x : D.Space) (QuotientGroup.mk y) ≤
              Real.exp ((p + C) ^ C) *
                dist (QuotientGroup.mk (ψ x) : Q.Space) (QuotientGroup.mk (ψ y)) := by
  obtain ⟨C, hC, hreconstruct⟩ := exists_uniform_native_positive_reconstruction s
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ hφ p hp hD hE hheight
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ, hrec⟩ :=
    hreconstruct D E φ hp hD hE hheight
  let Q := E.withLattice Λ N hN hin hout
  let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ
  have hψ : Function.Injective ψ := by
    let : Module.Free ℚ ℝ := Module.Free.of_divisionRing ℚ ℝ
    have hf := Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) φ.toLinearMap hφ
    intro x y hxy
    apply NilpotentLieBCHGroup.ext
    exact hf (congrArg NilpotentLieBCHGroup.coord hxy)
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ, ?_⟩
  let := D.metricSpace
  let := Q.metricSpace
  let K : ℝ≥0 := ⟨Real.exp ((p + C) ^ C), (Real.exp_pos _).le⟩
  have hcapped : ∀ a : D.Space, ∃ (v : Q.Space → ℂ) (B : ℝ≥0), B ≤ K ∧
      LipschitzWith B v ∧ ∀ x : D.RealGroup,
        v (QuotientGroup.mk (ψ x)) = cappedDistanceTest a (QuotientGroup.mk x) := by
    intro a
    obtain ⟨v, B, hB, hv, _, _, heval⟩ := hrec (cappedDistanceTest a) 1
      (by simpa only [NNReal.coe_one] using Real.one_le_exp hp)
      (cappedDistanceTest_lipschitz a) (cappedDistanceTest_unit_interval a) (by
        intro k hk x
        have hk1 : k = 1 := hψ ((MonoidHom.mem_ker.mp hk).trans (map_one ψ).symm)
        simp only [hk1, one_mul])
    exact ⟨v, B, hB, hv, heval⟩
  dsimp only
  intro x y hnear
  apply local_dist_le_of_positive_reconstruction
    (fun x : D.RealGroup => (QuotientGroup.mk x : D.Space))
    (fun x : D.RealGroup => (QuotientGroup.mk (ψ x) : Q.Space)) K hcapped x y
  change Real.exp ((p + C) ^ C) *
    dist (QuotientGroup.mk (ψ x) : Q.Space) (QuotientGroup.mk (ψ y)) < 1
  calc
    _ < Real.exp ((p + C) ^ C) * Real.exp (-((p + C) ^ C)) :=
      mul_lt_mul_of_pos_left hnear (Real.exp_pos ((p + C) ^ C))
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_positive_frozen_observable (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
        (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
        (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (N : ℕ) (hN : 0 < N)
          (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
          (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
          let Q := D.withLattice Λ N hN hin hout
          Q.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ a r : E.RealGroup,
            (∀ i, |(E.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∀ (u : E.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
              (letI := E.metricSpace; LipschitzWith ℓ u) →
              (∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re ∧ (u x).re ≤ 1) →
              ∃ (v : Q.Space → ℂ) (K : ℝ≥0),
                (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (letI := Q.metricSpace; LipschitzWith K v) ∧
                (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
                ∀ x : Q.RealGroup, v (QuotientGroup.mk x) = u (QuotientGroup.mk
                  (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                    (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r)) := by
  obtain ⟨c₀, _, hcover⟩ := exists_uniform_conjugated_source_cover s
  obtain ⟨c₁, _, hleft⟩ := exists_uniform_left_lipschitz_exp_bound s k
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C c₀) ^ c₀ + X +
    (X + 1 + Polynomial.C c₁) ^ c₁ + (X + 1 + 2) ^ 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ q hq hqp
  obtain ⟨Λ, htarget, hΛ, hchar, hnormal, hfinite, hindex, N, hN, hin, hout, hQ⟩ :=
    hcover D E φ p hp hD hE hφ q hq hqp
  let Q := D.withLattice Λ N hN hin hout
  let t := p + 1
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_right zero_le_one
  have hsum : (p + c₀) ^ c₀ + p + (t + c₁) ^ c₁ + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    simpa [P, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hcovC : (p + c₀) ^ c₀ ≤ (p + C) ^ C := by
    exact (((le_add_of_nonneg_right hp).trans
      (le_add_of_nonneg_right (pow_nonneg (add_nonneg ht (Nat.cast_nonneg c₁)) _))).trans
      (le_add_of_nonneg_right (sq_nonneg (t + 2)))).trans hsum
  have hcostC : p + (t + c₁) ^ c₁ + (t + 2) ^ 2 ≤ (p + C) ^ C := by
    have hc : 0 ≤ (p + c₀) ^ c₀ := pow_nonneg (add_nonneg hp (Nat.cast_nonneg c₀)) _
    linarith
  let H := ⌈Real.exp p⌉₊
  have hH : (H : ℝ) ≤ Real.exp t := ceil_exp_le_exp_add_one hp
  have hd : (Fintype.card (Fin d) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hD.1.trans hpt
  have he : (Fintype.card (Fin e) : ℝ) ≤ t := by simpa only [Fintype.card_fin] using hE.1.trans hpt
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot) (D.basis.baseChange ℝ)
  let := rightMetricSpace (hnil := E.filtration.realification.lowerCentralSeries_eq_bot) (E.basis.baseChange ℝ)
  obtain ⟨A, _, hA, hALip⟩ := hleft (E.basis.baseChange ℝ) (lieStructureConstants E.basis) H t
    E.filtration.realification.lowerCentralSeries_eq_bot
    (fun i j k => (realLieBasis_structure E.basis i j k).symm) ht he hH
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
  obtain ⟨B, _, hB, hBLip⟩ := exists_realificationMap_lipschitz_exp_bound
    (hnil := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot)
    D.basis E.basis φ H ht hd he hH (fun i j => rationalHeightLE_ceil_exp (hφ i j))
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hcovC),
    N, hN, hin, hout, hQ.mono Q hcovC, ?_⟩
  intro a r ha hr u ℓ hℓ hu hunit
  have hconj := D.real_conjugationPullback_property E φ q hq Λ htarget r hr
  have ha' : LipschitzWith A (fun x => a * x) := hALip a (fun i =>
    (ha i).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by dsimp [t]; linarith) _)))
  obtain ⟨v, hv, hunitv, hcap, heval⟩ :=
    Q.exists_positive_frozen_observable E φ a r hconj hBLip ha' u hu hunit
  refine ⟨v, ℓ * (A * B), ?_, hv, hunitv, hcap, heval⟩
  calc
    _ = (ℓ : ℝ) * ((A : ℝ) * B) := by simp only [NNReal.coe_mul]
    _ ≤ Real.exp p * (Real.exp ((t + c₁) ^ c₁) * Real.exp ((t + 2) ^ 2)) :=
      mul_le_mul hℓ (mul_le_mul hA hB B.coe_nonneg (Real.exp_pos _).le)
        (mul_nonneg A.coe_nonneg B.coe_nonneg) (Real.exp_pos p).le
    _ = Real.exp (p + (t + c₁) ^ c₁ + (t + 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hcostC

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_frozen_reconstruction (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M N : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] [LieRing N] [LieAlgebra ℚ N]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      [TopologicalSpace (ℝ ⊗[ℚ] N)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] N)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] N)] [T2Space (ℝ ⊗[ℚ] N)]
      {d e f : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (T : RationalFilteredNilmanifold N s f) (φ : L →ₗ⁅ℚ⁆ M) (ψ : L →ₗ⁅ℚ⁆ N) (p : ℝ),
      0 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p → T.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (T.basis.repr (ψ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup T.filtration.Group, Λ ≤ T.lattice ∧
        (Λ.subgroupOf T.lattice).Characteristic ∧ (Λ.subgroupOf T.lattice).Normal ∧
        (Λ.subgroupOf T.lattice).FiniteIndex ∧ (Λ.relIndex T.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (B : ℕ) (hB : 0 < B)
          (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates T.basis Λ)
          (hout : bchSubgroupCoordinates T.basis Λ ⊆ denominatorGrid B),
          let V := T.withLattice Λ B hB hin hout
          V.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ a r : E.RealGroup,
            (∀ i, |(E.basis.baseChange ℝ).repr a.coord i| ≤ Real.exp ((p + 2) ^ k)) →
            (E.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
            ∀ (u : E.Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
              (letI := E.metricSpace; LipschitzWith ℓ u) →
              (∀ x, (u x).im = 0 ∧ 0 ≤ (u x).re ∧ (u x).re ≤ 1) →
              (∀ z ∈ (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                  (hM := T.filtration.lowerCentralSeries_eq_bot) ψ).ker, ∀ x : D.RealGroup,
                u (QuotientGroup.mk (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                  (hM := E.filtration.lowerCentralSeries_eq_bot) φ (z * x) * r)) =
                u (QuotientGroup.mk (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                  (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r))) →
              ∃ (v : V.Space → ℂ) (K : ℝ≥0),
                (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (letI := V.metricSpace; LipschitzWith K v) ∧
                (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
                ∀ x : D.RealGroup,
                  v (QuotientGroup.mk (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                    (hM := T.filtration.lowerCentralSeries_eq_bot) ψ x)) =
                  u (QuotientGroup.mk (a * realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                    (hM := E.filtration.lowerCentralSeries_eq_bot) φ x * r)) := by
  obtain ⟨a₀, _, hfreeze⟩ := exists_uniform_positive_frozen_observable s k
  obtain ⟨b₀, _, hrec⟩ := exists_uniform_native_positive_reconstruction s
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + Polynomial.C a₀) ^ a₀
  let P := R + (R + Polynomial.C b₀) ^ b₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro L M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e f D E T φ ψ p hp hD hE hT hφ hψ q hq hqp
  obtain ⟨Γ, _, _, _, _, _, A, hA, hAin, hAout, hQ, hfrozen⟩ :=
    hfreeze D E φ p hp hD hE hφ q hq hqp
  let Q := D.withLattice Γ A hA hAin hAout
  let t := p + (p + a₀) ^ a₀
  have hpt : p ≤ t := le_add_of_nonneg_right (pow_nonneg (add_nonneg hp (Nat.cast_nonneg a₀)) _)
  have ht : 0 ≤ t := hp.trans hpt
  have hQt : (p + a₀) ^ a₀ ≤ t := le_add_of_nonneg_left hp
  have hsum : t + (t + b₀) ^ b₀ ≤ (p + C) ^ C := by
    simpa [P, R, X, t, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (t + b₀) ^ b₀ ≤ (p + C) ^ C := (le_add_of_nonneg_left ht).trans hsum
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hBin, hBout, hV, hreconstruct⟩ :=
    hrec Q T ψ ht (hQ.mono Q hQt) (hT.mono T hpt) (fun i j => (hψ i j).trans hpt)
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hcost),
    B, hB, hBin, hBout, hV.mono _ hcost, ?_⟩
  intro a r ha hr u ℓ hℓ hu hunit hkernel
  obtain ⟨w, K₀, hK₀, hw, hunitw, _, hevalw⟩ := hfrozen a r ha hr u ℓ hℓ hu hunit
  have hker : ∀ z ∈ (realificationMap (hnil := Q.filtration.lowerCentralSeries_eq_bot)
      (hM := T.filtration.lowerCentralSeries_eq_bot) ψ).ker, ∀ x,
      w (QuotientGroup.mk (z * x)) = w (QuotientGroup.mk x) := by
    intro z hz x
    rw [hevalw, hevalw]
    exact hkernel z hz x
  obtain ⟨v, K, hK, hv, hunitv, hcap, hevalv⟩ := hreconstruct w K₀
    (hK₀.trans (Real.exp_le_exp.mpr hQt)) hw hunitw hker
  exact ⟨v, K, hK.trans (Real.exp_le_exp.mpr hcost), hv, hunitv, hcap,
    fun x => (hevalv x).trans (hevalw x)⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

theorem exists_uniform_refiltered_reconstruction (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded),
      let H := (pi D).filtration.gradedRefiltrationSubalgebra W
      ∀ {e n : ℕ} (E : RationalFilteredNilmanifold H (s + 1) e)
        (Q : RationalFilteredNilmanifold (H ⧸ E.filtration.layerIdeal (s + 1)) s n),
      let N := ∀ j : Option {i : ι // i ≠ a},
        optionLieSpace (H ⧸ E.filtration.layerIdeal (s + 1)) (fun i : {i : ι // i ≠ a} => L i.val) j
      ∀ [TopologicalSpace (ℝ ⊗[ℚ] H)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] H)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] H)] [T2Space (ℝ ⊗[ℚ] H)]
        [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]
        [TopologicalSpace (ℝ ⊗[ℚ] N)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] N)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] N)] [T2Space (ℝ ⊗[ℚ] N)] (p : ℝ),
      let T := nativeRefilteredTarget D a W E Q
      E.filtration = (pi D).filtration.gradedRefiltration W →
      0 ≤ p → E.GeometryComplexityLE p → (D a).GeometryComplexityLE p → T.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight ((D a).basis.repr (refilteredComponentMap D W a (E.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (T.basis.repr (nativeRefilteredMap D a W E (E.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ Λ : Subgroup T.filtration.Group, Λ ≤ T.lattice ∧
        (Λ.subgroupOf T.lattice).Characteristic ∧ (Λ.subgroupOf T.lattice).Normal ∧
        (Λ.subgroupOf T.lattice).FiniteIndex ∧ (Λ.relIndex T.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ (B : ℕ) (hB : 0 < B)
          (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates T.basis Λ)
          (hout : bchSubgroupCoordinates T.basis Λ ⊆ denominatorGrid B),
          let V := T.withLattice Λ B hB hin hout
          V.GeometryComplexityLE ((p + C) ^ C) ∧
          ∀ {J : Type*} (eta : J → ∀ i, L i →ₗ[ℚ] ℚ),
            (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W (s + 1) →
              realifyFunctional (piFrequency (eta j)) x = 0) →
            ∀ l r : (D a).RealGroup,
              (∀ i, |((D a).basis.baseChange ℝ).repr l.coord i| ≤ Real.exp ((p + 2) ^ k)) →
              ((D a).basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
              ∀ (S : (D a).Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
                (letI := (D a).metricSpace; LipschitzWith ℓ S) →
                (∀ x, (S x).im = 0 ∧ 0 ≤ (S x).re ∧ (S x).re ≤ 1) →
                (∀ z, z ∈ (D a).filtration.realification.subgroup (s + 1) →
                  (∀ j, realifyFunctional (eta j a) z.coord = 0) → ∀ x, S (z • x) = S x) →
                ∃ (v : V.Space → ℂ) (K : ℝ≥0),
                  (K : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (letI := V.metricSpace; LipschitzWith K v) ∧
                  (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧ (∀ x, ‖v x‖ ≤ 1) ∧
                  ∀ x : E.RealGroup,
                    v (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                      (hM := T.filtration.lowerCentralSeries_eq_bot) (nativeRefilteredMap D a W E) x)) =
                    S (QuotientGroup.mk (l * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                      (hM := (D a).filtration.lowerCentralSeries_eq_bot) (refilteredComponentMap D W a) x * r)) := by
  obtain ⟨C, hC, hrec⟩ := exists_uniform_frozen_reconstruction (s + 1) k
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ d D a W H e n E Q N _ _ _ _ _ _ _ _ _ _ _ _ p T hEF hp hE hD hT hφ hψ q hq hqp
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hV, hfrozen⟩ :=
    hrec E (D a) (nativeRefilteredTarget D a W E Q)
      (refilteredComponentMap D W a) (nativeRefilteredMap D a W E)
      p hp hE hD hT hφ hψ q hq hqp
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hV, ?_⟩
  intro J eta hfrequency l r hl hr S ℓ hℓ hS hunit hinvariant
  apply hfrozen l r hl hr S ℓ hℓ hS hunit
  intro z hz x
  apply native_refiltered_frozen_invariant D a W E Q hEF eta S hinvariant hfrequency l r z x
  exact congrArg NilpotentLieBCHGroup.coord (MonoidHom.mem_ker.mp hz)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
  (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
  (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
  (Q : RationalFilteredNilmanifold
    (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]

noncomputable def RefilteredRecoveryFamily (p : ℝ) (q k : ℕ) (cost : ℝ) : Prop :=
  let T := nativeRefilteredTarget D a W E Q
  let N := ∀ j : Option {i : ι // i ≠ a}, optionLieSpace
    (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1))
    (fun i : {i : ι // i ≠ a} => L i.val) j
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] N)
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
  letI := realification_moduleTopology_t2 T.basis
  ∃ Λ : Subgroup T.filtration.Group, Λ ≤ T.lattice ∧
    (Λ.subgroupOf T.lattice).Characteristic ∧ (Λ.subgroupOf T.lattice).Normal ∧
    (Λ.subgroupOf T.lattice).FiniteIndex ∧
    (Λ.relIndex T.lattice : ℝ) ≤ Real.exp cost ∧
    ∃ (B : ℕ) (hB : 0 < B)
      (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates T.basis Λ)
      (hout : bchSubgroupCoordinates T.basis Λ ⊆ denominatorGrid B),
      let V := T.withLattice Λ B hB hin hout
      V.GeometryComplexityLE cost ∧
      ∀ {J : Type u} (eta : J → ∀ i, L i →ₗ[ℚ] ℚ),
        (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W (s + 1) →
          realifyFunctional (piFrequency (eta j)) x = 0) →
        ∀ l r : (D a).RealGroup,
          (∀ i, |((D a).basis.baseChange ℝ).repr l.coord i| ≤ Real.exp ((p + 2) ^ k)) →
          ((D a).basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
          ∀ (S : (D a).Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
            (letI := (D a).metricSpace; LipschitzWith ℓ S) →
            (∀ x, (S x).im = 0 ∧ 0 ≤ (S x).re ∧ (S x).re ≤ 1) →
            (∀ z, z ∈ (D a).filtration.realification.subgroup (s + 1) →
              (∀ j, realifyFunctional (eta j a) z.coord = 0) → ∀ x, S (z • x) = S x) →
            ∃ (v : V.Space → ℂ) (K : ℝ≥0),
              (K : ℝ) ≤ Real.exp cost ∧
              (letI := V.metricSpace; LipschitzWith K v) ∧
              (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧
              (∀ x, ‖v x‖ ≤ 1) ∧ ∀ x : E.RealGroup,
              v (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := T.filtration.lowerCentralSeries_eq_bot) (nativeRefilteredMap D a W E) x)) =
              S (QuotientGroup.mk (l * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                (hM := (D a).filtration.lowerCentralSeries_eq_bot)
                (refilteredComponentMap D W a) x * r))

theorem RefilteredRecoveryFamily.mono {p p' cost cost' : ℝ} {q k : ℕ}
    (h : RefilteredRecoveryFamily D a W E Q p q k cost)
    (hp' : 0 ≤ p') (hpp : p' ≤ p) (hc : cost ≤ cost') :
    RefilteredRecoveryFamily D a W E Q p' q k cost' := by
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, B, hB, hin, hout, hV, hfrozen⟩ := h
  refine ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hc),
    B, hB, hin, hout, hV.mono _ hc, ?_⟩
  intro J eta hfrequency l r hl hr S ℓ hℓ hS hunit hinvariant
  have hl' : ∀ i, |((D a).basis.baseChange ℝ).repr l.coord i| ≤ Real.exp ((p + 2) ^ k) := by
    intro i
    exact (hl i).trans (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith) (by linarith) k))
  obtain ⟨v, K, hK, hv, hunitv, hcap, heval⟩ := hfrozen eta hfrequency l r hl' hr S ℓ
    (hℓ.trans (Real.exp_le_exp.mpr hpp)) hS hunit hinvariant
  exact ⟨v, K, hK.trans (Real.exp_le_exp.mpr hc), hv, hunitv, hcap, heval⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
  (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
  (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
  (Q : RationalFilteredNilmanifold
    (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]

noncomputable def LowerRefilteredRecoveryFamily (p : ℝ) (q k : ℕ) (cost : ℝ) : Prop :=
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I := {i : ι // i ≠ a}
  let Z₀ := pi (fun i : I => D i.val)
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := realification_moduleTopology_t2 Q.basis
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I, L i.val))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I, L i.val))
  letI := realification_moduleTopology_t2 Z₀.basis
  ∃ Q' : RationalFilteredNilmanifold (H ⧸ E.filtration.layerIdeal (s + 1)) s n,
    Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
    Q'.GeometryComplexityLE cost ∧
    ∃ Z : RationalFilteredNilmanifold (∀ i : I, L i.val) (s + 1)
        (Fintype.card (Σ i : I, Fin (d i.val))),
      Z.filtration = Z₀.filtration ∧ Z.basis = Z₀.basis ∧ Z.lattice ≤ Z₀.lattice ∧
      Z.GeometryComplexityLE cost ∧
      ∀ {J : Type u} (eta : J → ∀ i, L i →ₗ[ℚ] ℚ),
        (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W (s + 1) →
          realifyFunctional (piFrequency (eta j)) x = 0) →
        ∀ l r : (D a).RealGroup,
          (∀ i, |((D a).basis.baseChange ℝ).repr l.coord i| ≤ Real.exp ((p + 2) ^ k)) →
          ((D a).basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q →
          ∀ (S : (D a).Space → ℂ) (ℓ : ℝ≥0), (ℓ : ℝ) ≤ Real.exp p →
            (letI := (D a).metricSpace; LipschitzWith ℓ S) →
            (∀ x, (S x).im = 0 ∧ 0 ≤ (S x).re ∧ (S x).re ≤ 1) →
            (∀ z, z ∈ (D a).filtration.realification.subgroup (s + 1) →
              (∀ j, realifyFunctional (eta j a) z.coord = 0) → ∀ x, S (z • x) = S x) →
            ∃ (v : Q'.Space × Z.Space → ℂ) (K : ℝ≥0),
              (K : ℝ) ≤ Real.exp cost ∧
              (letI := Q'.metricSpace; letI := Z.metricSpace; LipschitzWith K v) ∧
              (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re ∧ (v x).re ≤ 1) ∧
              ∀ x : E.RealGroup,
                v (QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                    (hM := Q'.filtration.lowerCentralSeries_eq_bot)
                    (lieQuotientMap (E.filtration.layerIdeal (s + 1))) x),
                  QuotientGroup.mk (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                    (hM := Z.filtration.lowerCentralSeries_eq_bot)
                    (liePiMap (fun i : I => refilteredComponentMap D W i.val)) x)) =
                  S (QuotientGroup.mk (l * realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
                    (hM := (D a).filtration.lowerCentralSeries_eq_bot)
                    (refilteredComponentMap D W a) x * r))

theorem LowerRefilteredRecoveryFamily.mono_cost {p cost cost' : ℝ} {q k : ℕ}
    (h : LowerRefilteredRecoveryFamily D a W E Q p q k cost) (hc : cost ≤ cost') :
    LowerRefilteredRecoveryFamily D a W E Q p q k cost' := by
  obtain ⟨Q', hQF, hQb, hQle, hQ, Z, hZF, hZb, hZle, hZ, hrec⟩ := h
  refine ⟨Q', hQF, hQb, hQle, hQ.mono Q' hc, Z, hZF, hZb, hZle, hZ.mono Z hc, ?_⟩
  intro J eta hfreq l r hl hr S ℓ hℓ hS hpositive hinvariant
  obtain ⟨v, K, hK, hv, hpos, heval⟩ := hrec eta hfreq l r hl hr S ℓ hℓ hS hpositive hinvariant
  exact ⟨v, K, hK.trans (Real.exp_le_exp.mpr hc), hv, hpos, heval⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module
open scoped TensorProduct

theorem exists_uniform_refilteredRecoveryFamily (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      {d : ι → ℕ} (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
      (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
      (Q : RationalFilteredNilmanifold
        (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
      (p : ℝ),
      E.filtration = (pi D).filtration.gradedRefiltration W →
      0 ≤ p → E.GeometryComplexityLE p → (D a).GeometryComplexityLE p →
      (nativeRefilteredTarget D a W E Q).GeometryComplexityLE p →
      (∀ i j, rationalLogHeight ((D a).basis.repr (refilteredComponentMap D W a (E.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight ((nativeRefilteredTarget D a W E Q).basis.repr
        (nativeRefilteredMap D a W E (E.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      RefilteredRecoveryFamily D a W E Q p q k ((p + C) ^ C) := by
  obtain ⟨C, hC, hrec⟩ := exists_uniform_refiltered_reconstruction s k
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ d D a _ _ _ _ W e n E Q p hEF hp hE hD hT hφ hψ q hq hqp
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let N := ∀ j : Option {i : ι // i ≠ a}, optionLieSpace
    (H ⧸ E.filtration.layerIdeal (s + 1)) (fun i : {i : ι // i ≠ a} => L i.val) j
  let T := nativeRefilteredTarget D a W E Q
  let := moduleTopology ℝ (ℝ ⊗[ℚ] H)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] H)
  let := realification_moduleTopology_t2 E.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] N)
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] N)
  let := realification_moduleTopology_t2 T.basis
  exact hrec D a W E Q p hEF hp hE hD hT hφ hψ q hq hqp

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
  (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
  (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
  (Q : RationalFilteredNilmanifold
    (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]

noncomputable def LowerRefilteredCyclicExpansionSpec
    (p : ℝ) (q k : ℕ) (cost : ℝ) (C : ℕ) : Prop :=
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I₀ := {i : ι // i ≠ a}
  let Z₀ := pi (fun i : I₀ => D i.val)
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := realification_moduleTopology_t2 Q.basis
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := realification_moduleTopology_t2 Z₀.basis
  ∃ Q' : RationalFilteredNilmanifold (H ⧸ E.filtration.layerIdeal (s + 1)) s n,
    Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
    Q'.GeometryComplexityLE cost ∧
    ∃ Z : RationalFilteredNilmanifold (∀ i : I₀, L i.val) (s + 1)
        (Fintype.card (Σ i : I₀, Fin (d i.val))),
      Z.filtration = Z₀.filtration ∧ Z.basis = Z₀.basis ∧ Z.lattice ≤ Z₀.lattice ∧
      Z.GeometryComplexityLE cost ∧
      letI := Z.metricSpace
      let w := fun _ : Unit => 1
      let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := (D a).filtration.lowerCentralSeries_eq_bot) (refilteredComponentMap D W a)
      let ψ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := Z.filtration.lowerCentralSeries_eq_bot)
        (liePiMap (fun i : I₀ => refilteredComponentMap D W i.val))
      ∀ {J₀ : Type u} (freq : J₀ → ∀ i, L i →ₗ[ℚ] ℚ),
        (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W (s + 1) →
          realifyFunctional (piFrequency (freq j)) x = 0) →
        ∀ (N : ℕ) [NeZero N] {I J : Type u} [Fintype I] [Fintype J]
          (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ) {ρ η : ℝ},
          0 < ρ → 0 ≤ η →
          (∀ i x, 0 ≤ A i x) → (∀ j x, 0 ≤ B j x) →
          (∀ x, ∑ i, A i x = 1) → (∀ x, ∑ j, B j x = 1) →
          ∀ (S : ZMod N → (D a).Niltest w),
            (∀ h, (S h).ComplexityLE p) → (∀ h, (S h).UnitIntervalValued) →
            (∀ h z, z ∈ (D a).filtration.realification.subgroup (s + 1) →
              (∀ j, realifyFunctional (freq j a) z.coord = 0) →
              ∀ x, (S h).observable (z • x) = (S h).observable x) →
            ∀ (slow middle rat : ZMod N → ((D a).filtration.realification.adaptedPolynomialFiltration w).Group)
              (κ : ZMod N → (D a).RealGroup)
              (g : ZMod N → E.filtration.realification.PolynomialOrbit w),
              (∀ h, κ h ∈ (D a).realLattice) →
              (∀ h, slow h * middle h * rat h * (D a).filtration.realification.adaptedConstantGroupHom w (κ h) =
                ⟨⟨(S h).orbit.log, (S h).orbit.property⟩⟩) →
              (∀ h, (D a).filtration.PolynomialSlowBound (D a).basis w
                (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ k)) (slow h)) →
              (∀ h x, (D a).filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (middle h) =
                φ (E.filtration.realification.polynomialOrbitEval w x (g h))) →
              ∀ (anchor : I → ZMod N → ℝ) (r₀ : I → ZMod N → (D a).RealGroup),
                (∀ i h, |anchor i h| ≤ N) →
                (∀ i h b, |((D a).basis.baseChange ℝ).repr
                  ((D a).filtration.adaptedPolynomialRealValueHom w (fun _ => anchor i h) (slow h)).coord b| ≤
                    Real.exp ((p + 2) ^ k)) →
                (∀ i h, ((D a).basis.baseChange ℝ).equivFun (r₀ i h).coord ∈ realDenominatorGrid q) →
                (∀ i h x, x ∉ cyclicWrapExceptional h ρ → 0 < A i x →
                  |(x.val : ℝ) - anchor i h| ≤ (N : ℝ) * ρ) →
                (∀ i h x, x ∉ cyclicWrapExceptional h ρ → 0 < A i x →
                  (QuotientGroup.mk ((D a).filtration.adaptedPolynomialRealValueHom w
                    (fun _ => (x.val : ℝ)) (rat h)) : (D a).Space) = QuotientGroup.mk (r₀ i h)) →
                (∀ i j h x y, x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
                  0 < A i x * B j (x + h) → 0 < A i y * B j (y + h) →
                  dist (QuotientGroup.mk (ψ (E.filtration.realification.polynomialOrbitEval w
                    (fun _ => (x.val : ℤ)) (g h))) : Z.Space)
                    (QuotientGroup.mk (ψ (E.filtration.realification.polynomialOrbitEval w
                      (fun _ => (y.val : ℤ)) (g h)))) ≤ η) →
                ∃ U : I → J → ZMod N → Q'.Niltest w,
                  (∀ i j h, (U i j h).UnitIntervalValued) ∧
                  (∀ i j h, (U i j h).ComplexityLE (cost + 2)) ∧
                  (∀ i j h, (¬∃ x, x ∉ cyclicWrapExceptional h ρ ∧ 0 < A i x * B j (x + h)) →
                    ∀ x, (U i j h).eval x = 0) ∧
                  ∃ err : ZMod N → ZMod N → ℝ,
                    (∀ h x, ((S h).evalCyclic N (fun _ => x)).re =
                      (∑ i, ∑ j, A i x * B j (x + h) * ((U i j h).evalCyclic N (fun _ => x)).re) + err h x) ∧
                    ∀ h, (𝔼 x, |err h x|) ≤
                      Real.exp ((p + C) ^ C) * ρ + Real.exp cost * η + 6 * ρ + 3 / N

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

theorem exists_lower_refiltered_cyclic_expansion (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
      [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
      (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
      (Q : RationalFilteredNilmanifold
        (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
      [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]
      {p cost : ℝ} {q : ℕ}, 1 ≤ p → 0 ≤ cost → Q.filtration = E.filtration.quotientTop →
      LowerRefilteredRecoveryFamily D a W E Q p q k cost →
      LowerRefilteredCyclicExpansionSpec D a W E Q p q k cost C := by
  obtain ⟨C, hC, hfreeze⟩ := Niltest.exists_slow_factor_freezing (s + 1) k
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ d D a W e n E Q _ _ _ _ p cost q hp hcost hquot hrec
  classical
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I₀ := {i : ι // i ≠ a}
  let Z₀ := pi (fun i : I₀ => D i.val)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  let := realification_moduleTopology_t2 Q.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  let := realification_moduleTopology_t2 Z₀.basis
  obtain ⟨Q', hQF, hQb, hQle, hQ, Z, hZF, hZb, hZle, hZ, hreconstruct⟩ := hrec
  refine ⟨Q', hQF, hQb, hQle, hQ, Z, hZF, hZb, hZle, hZ, ?_⟩
  let := Q'.metricSpace
  let := Z.metricSpace
  dsimp only
  intro J₀ freq hfreq N _ I J _ _ A B ρ η hρ hη hA hB hAsum hBsum
    S hS hpositive hinvariant slow middle rat κ g hκ hfactor hslow hmiddle
    anchor r₀ hanchor hleft hright hnear hrat hdiam
  let w := fun _ : Unit => 1
  let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := (D a).filtration.lowerCentralSeries_eq_bot) (refilteredComponentMap D W a)
  let ψ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := Z.filtration.lowerCentralSeries_eq_bot)
    (liePiMap (fun i : I₀ => refilteredComponentMap D W i.val))
  let qg := fun h => E.topQuotientOrbit Q' (hQF.trans hquot) (g h)
  let left := fun i h => (D a).filtration.adaptedPolynomialRealValueHom w
    (fun _ => anchor i h) (slow h)
  have hLip (h : ZMod N) : ((S h).lipBound : ℝ) ≤ Real.exp p := by
    have hb := Niltest.observable_budget (hS h)
    linarith [(S h).normBound.coe_nonneg]
  have hex (i : I) (h : ZMod N) := hreconstruct freq hfreq (left i h) (r₀ i h)
    (hleft i h) (hright i h) (S h).observable (S h).lipBound (hLip h)
    (S h).lipschitz (hpositive h) (hinvariant h)
  choose v K hK hv hpos heval using hex
  let bound : ℝ≥0 := ⟨Real.exp cost, (Real.exp_pos cost).le⟩
  let F := fun i h (z : Q'.Space) (a : Z.Space) => (v i h (z, a)).re
  have hF (i : I) (h : ZMod N) (z : Q'.Space) (a : Z.Space) :
      0 ≤ F i h z a ∧ F i h z a ≤ 1 := (hpos i h (z, a)).2
  have hvbound (i : I) (h : ZMod N) : LipschitzWith bound (v i h) :=
    (hv i h).weaken (hK i h)
  have hFirst (i : I) (h : ZMod N) (a : Z.Space) : LipschitzWith bound (fun z => F i h z a) := by
    simpa only [F, one_mul, mul_one, Function.comp_def, RCLike.re_eq_complex_re] using
      (RCLike.lipschitzWith_re (K := ℂ)).comp ((hvbound i h).comp (LipschitzWith.prodMk_right a))
  have hSecond (i : I) (h : ZMod N) (z : Q'.Space) : LipschitzWith bound (F i h z) := by
    simpa only [F, one_mul, mul_one, Function.comp_def, RCLike.re_eq_complex_re] using
      (RCLike.lipschitzWith_re (K := ℂ)).comp ((hvbound i h).comp (LipschitzWith.prodMk_left z))
  have hbudget : Real.log (3 + (bound : ℝ)) ≤ cost + 2 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have h1 : 1 ≤ Real.exp cost := Real.one_le_exp hcost
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    change 3 + Real.exp cost ≤ Real.exp (cost + 2)
    rw [Real.exp_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg cost)]
  let xi : ZMod N → ZMod N → Z.Space := fun h x =>
    QuotientGroup.mk (ψ (E.filtration.realification.polynomialOrbitEval w (fun _ => (x.val : ℤ)) (g h)))
  let target := fun h x => ((S h).evalCyclic N (fun _ => x)).re
  have htarget (h x : ZMod N) : 0 ≤ target h x ∧ target h x ≤ 1 :=
    (hpositive h _).2
  have happrox (i : I) (h x : ZMod N) (hx : x ∉ cyclicWrapExceptional h ρ) (hAx : 0 < A i x) :
      |target h x - F i h (Q'.cyclicOrbitPoint (qg h) N (fun _ => x)) (xi h x)| ≤
        Real.exp ((p + C) ^ C) * ρ := by
    have hxN : |((x.val : ℤ) : ℝ)| ≤ (N : ℝ) := by
      rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Nat.le_of_lt (ZMod.val_lt x))
    have hfrozen := hfreeze (D a) w (fun _ => by decide) p (by linarith)
      (by simpa only [Fintype.card_unit, Nat.cast_one] using hp) (S h) (hS h)
      (slow h) (middle h) (rat h) (κ h) (hκ h) (hfactor h) (fun _ => (N : ℝ))
      (fun _ => Nat.cast_pos.mpr (NeZero.pos N)) (hslow h)
      (fun _ => (x.val : ℤ)) (fun _ => anchor i h) (r₀ i h) ρ hρ.le
      (fun _ => hxN) (fun _ => hanchor i h)
      (fun _ => by simpa only [Int.cast_natCast] using hnear i h x hx hAx)
      (by simpa only [Int.cast_natCast] using hrat i h x hx hAx)
    have hsection := heval i h
      (E.filtration.realification.polynomialOrbitEval w (fun _ => (x.val : ℤ)) (g h))
    have hreal : F i h (Q'.cyclicOrbitPoint (qg h) N (fun _ => x)) (xi h x) =
        ((S h).observable (QuotientGroup.mk (left i h *
          (D a).filtration.adaptedPolynomialRealValueHom w (fun _ => ((x.val : ℤ) : ℝ)) (middle h) * r₀ i h))).re := by
      dsimp only [F, qg, xi]
      rw [E.topQuotientOrbit_cyclicOrbitPoint]
      rw [hmiddle h (fun _ => (x.val : ℤ))]
      exact congrArg Complex.re hsection
    rw [hreal]
    exact (Complex.abs_re_le_norm _).trans hfrozen
  obtain ⟨U, hU, hUcomplexity, hUempty, _, err, herr, hmean⟩ :=
    exists_cyclic_cellwise_niltest_approximation N (fun _ => Q') qg F A B xi target
      hρ (by positivity) hη hA hB hAsum hBsum hF hFirst hSecond
      (fun _ => hQ.mono Q' (by linarith)) hbudget htarget happrox hdiam
  exact ⟨U, hU, hUcomplexity, hUempty, err, herr, hmean⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MissingCoordinateErrorAbsorption
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators

theorem exists_absorb_missing_coordinate_error (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L s d} {p : ℝ}
      (T : D.Niltest (fun _ : Fin (s + 1) => 1)), T.ComplexityLE p →
      ∀ {G X : Type*} (H : Finset G), H.Nonempty →
      ∀ (S : G → Finset X), (∀ h ∈ H, (S h).Nonempty) →
      ∀ (sample : G → X → Fin (s + 1) → ℤ) (f : G → X → ℂ),
      (∀ h ∈ H, ∀ x ∈ S h, ‖f h x‖ ≤ 1) →
      (∀ h ∈ H, Real.exp (-p) ≤ ‖𝔼 x ∈ S h, f h x * star (T.eval (sample h x))‖) →
      ∃ A : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ,
        (∀ i x, ‖A i x‖ ≤ 1) ∧
        (∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) ∧
        ∃ H' : Finset G, H' ⊆ H ∧ H'.Nonempty ∧
          Real.exp (-((p + C) ^ C)) * (H.card : ℝ) ≤ (H'.card : ℝ) ∧
          ∀ h ∈ H', Real.exp (-((p + C) ^ C)) ≤
            ‖𝔼 x ∈ S h, f h x * ∏ i, A i (sample h x)‖ := by
  obtain ⟨a, _, hsplit⟩ := exists_missing_coordinate_niltest_approximation s 2
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (2 * X + (X + Polynomial.C a) ^ a + 2)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p T hT G Ω H hH S hS sample f hf hcorr
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hT.1.1
  let U := T.expNormalize p
  let epsilon := Real.exp (-(2 * p + 1))
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcost : 2 * p + q + 2 ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hqC : q ≤ (p + C) ^ C := by linarith only [hp, hcost]
  have hscale : 1 / epsilon ≤ Real.exp ((p + 2) ^ 2) := by
    dsimp [epsilon]
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith only [sq_nonneg p, hp]
  obtain ⟨m, _, hm, c, V, hc, hV, hindependent, happ⟩ :=
    hsplit U (T.expNormalize_complexity hT) (T.expNormalize_norm hT)
      epsilon (Real.exp_pos _) hscale
  have hepsilon : epsilon ≤ Real.exp (-(2 * p)) / 2 := by
    simpa only [epsilon, show -(2 * p + 1) = -(2 * p) - 1 by ring] using
      exp_sub_one_le_half_exp (-(2 * p))
  have hsmall : Real.exp (-(2 * p + q + 2)) ≤ Real.exp (-(2 * p)) / (2 * Real.exp q * 2) := by
    calc
      _ = Real.exp (-(2 * p + q) - 1 - 1) := by congr 1; ring
      _ ≤ Real.exp (-(2 * p + q) - 1) / 2 := exp_sub_one_le_half_exp _
      _ ≤ (Real.exp (-(2 * p + q)) / 2) / 2 :=
        div_le_div_of_nonneg_right (exp_sub_one_le_half_exp _) (by norm_num)
      _ = _ := by rw [show -(2 * p + q) = -(2 * p) - q by ring, Real.exp_sub]; ring
  let R (h : G) (_ : Unit) (j : Fin m) : Prop :=
    Real.exp (-(2 * p + q + 2)) ≤
      ‖𝔼 x ∈ S h, f h x * star (∏ i, V i j (sample h x))‖
  have hchoice : ∀ h ∈ H, ∀ u, ∃ j, R h u j := by
    intro h hh _
    have hmean : (𝔼 x ∈ S h, f h x * star (U.eval (sample h x))) =
        (Real.exp (-p) : ℂ) * (𝔼 x ∈ S h, f h x * star (T.eval (sample h x))) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      simp only [U, RationalFilteredNilmanifold.Niltest.expNormalize_eval,
        star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    have hnorm : Real.exp (-(2 * p)) ≤ ‖finiteCorrelation (S h) (f h)
        (fun x => U.eval (sample h x))‖ := by
      unfold finiteCorrelation
      rw [hmean, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      calc
        _ = Real.exp (-p) * Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hcorr h hh) (Real.exp_nonneg _)
    obtain ⟨j, hj⟩ := exists_correlating_weighted_summand (hS h hh) (f h)
      (fun x => U.eval (sample h x)) (fun j x => ∏ i, V i j (sample h x)) c
      (Real.exp_pos (-(2 * p))) (Real.exp_pos q) (by norm_num : (0 : ℝ) < 2)
      (by simpa only [Fintype.card_fin] using hm) hc (hf h hh)
      (fun x _ => by rw [norm_sub_rev]; exact (happ (sample h x)).trans hepsilon) hnorm
    exact ⟨j, hsmall.trans hj⟩
  obtain ⟨j, H', hsub, hH', hdense, hfixed⟩ := exists_large_fixed_choices H hH R hchoice
    (by simpa only [Fintype.card_fin] using hm)
  refine ⟨(fun i x => star (V i (j ()) x)), ?_, ?_, H', hsub, hH', ?_, ?_⟩
  · intro i x
    simpa only [norm_star] using hV i (j ()) x
  · intro i x y hxy
    exact congrArg star (hindependent i (j ()) x y hxy)
  · have hdense' : Real.exp (-q) * (H.card : ℝ) ≤ (H'.card : ℝ) := by
      simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using hdense
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hqC))
      (Nat.cast_nonneg _)).trans hdense'
  · intro h hh
    simpa only [star_prod] using
      (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans (hfixed h hh ())

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NativeCoordinatePairs
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_coordinate_sum_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ]
    (bound : σ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
      (i : σ), bound i = 1 → ∀ {τ : Type*} [Fintype τ] (a b n : (τ → ℤ) →+ ℤ),
      NativeIntegerVectorEquivalence ((∑ j, bound j) - 1) ((p + C) ^ C)
        (fun k x => W.eval k (coordinateConstantInput i (a x + b x) (n x)))
        (fun k : Fin W.outputDim × Fin W.outputDim => fun x =>
          W.eval k.1 (coordinateConstantInput i (a x) (n x)) *
            W.eval k.2 (coordinateConstantInput i (b x) (n x))) := by
  obtain ⟨C, hC, hadd⟩ := exists_addition_equivalence bound
  refine ⟨C, hC, ?_⟩
  intro p W i hi τ _ a b n
  let A : Option σ → ((τ → ℤ) →+ ℤ) := fun j => match j with
    | none => b
    | some j => if j = i then a else n
  have hinput (x : τ → ℤ) : (fun j => A j x) = coordinatePairInput i (a x) (b x) (n x) := by
    funext j
    cases j with
    | none => rfl
    | some j =>
      by_cases hji : j = i <;> simp [A, coordinatePairInput, coordinateConstantInput, hji]
  have E := (hadd W i hi).linearPullbackHom A
  simpa only [coordinateSumVector, coordinateTensorVector, hinput,
    coordinatePairInput_sum, coordinatePairInput_left, coordinatePairInput_right] using E

theorem exists_coordinate_parallelogram_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ]
    (bound : σ → ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
      (i : σ), bound i = 1 → ∀ {τ : Type*} [Fintype τ] (u v w n : (τ → ℤ) →+ ℤ),
      NativeIntegerVectorEquivalence ((∑ j, bound j) - 1) ((p + C) ^ C)
        (fun k : Fin W.outputDim × Fin W.outputDim => fun x =>
          W.eval k.1 (coordinateConstantInput i (v x) (n x)) *
            W.eval k.2 (coordinateConstantInput i (w x) (n x)))
        (fun k : Fin W.outputDim × Fin W.outputDim => fun x =>
          W.eval k.1 (coordinateConstantInput i (u x) (n x)) *
            W.eval k.2 (coordinateConstantInput i (v x + w x - u x) (n x))) := by
  obtain ⟨a, _, hadd⟩ := exists_coordinate_sum_equivalence bound
  obtain ⟨c, _, htrans⟩ := NativeIntegerVectorEquivalence.exists_trans_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro p W i hi τ _ u v w n
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  let u₄ := v + w - u
  have hu₄ (x : τ → ℤ) : u₄ x = v x + w x - u x := rfl
  have hsum (x : τ → ℤ) : u x + u₄ x = v x + w x := by rw [hu₄]; ring
  have E₁ := hadd W i hi u u₄ n
  have E₂ := hadd W i hi v w n
  have E₁' : NativeIntegerVectorEquivalence ((∑ j, bound j) - 1) q
      (fun k x => W.eval k (coordinateConstantInput i (v x + w x) (n x)))
      (fun k : Fin W.outputDim × Fin W.outputDim => fun x =>
        W.eval k.1 (coordinateConstantInput i (u x) (n x)) *
          W.eval k.2 (coordinateConstantInput i (u₄ x) (n x))) := by
    simpa only [hsum] using E₁
  have R := htrans hq E₂.symm E₁' (fun x => W.unit_eval _)
  have hcost : (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  simpa only [hu₄] using R.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedShiftCoordinate
noncomputable section
namespace OAI

section

namespace Erdos3

def mixedShiftCoordinate (s : ℕ) : ReplicatedIndex (mixedCorrelationDegree s) :=
  ⟨0, ⟨0, by change 0 < 1; omega⟩⟩

theorem mixedShiftCoordinate_unique (s : ℕ) (j : ReplicatedIndex (mixedCorrelationDegree s))
    (hj : j.1 = 0) : j = mixedShiftCoordinate s := by
  rcases j with ⟨j, k⟩
  dsimp only at hj
  subst j
  dsimp only [mixedShiftCoordinate]
  apply congrArg (fun t : Fin (mixedCorrelationDegree s 0) =>
    (⟨0, t⟩ : ReplicatedIndex (mixedCorrelationDegree s)))
  apply Fin.ext
  have hk := k.isLt
  change k.val < 1 at hk
  change k.val = 0
  omega

theorem mixed_input_eq_coordinateConstant (s : ℕ) (h n : ℤ) :
    (fun j : ReplicatedIndex (mixedCorrelationDegree s) => correlationInput h n j.1) =
      coordinateConstantInput (mixedShiftCoordinate s) h n := by
  funext j
  by_cases hj : j = mixedShiftCoordinate s
  · subst j
    simp [coordinateConstantInput, mixedShiftCoordinate, correlationInput]
  · have hj₀ : j.1 ≠ 0 := fun h => hj (mixedShiftCoordinate_unique s j h)
    have hj₁ : j.1 = 1 := by
      apply Fin.ext
      have hlt := j.1.isLt
      have hne : j.1.val ≠ 0 := fun h => hj₀ (Fin.ext h)
      change j.1.val = 1
      omega
    rw [hj₁, coordinateConstantInput, Function.update_of_ne hj]
    rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BoundedRootDegreeEquivalence
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_dilation_degree_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ]
    (bound : σ → ℕ) (hpos : 1 ≤ ∑ j, bound j) (q : ℤ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
      NativeIntegerVectorEquivalence ((∑ j, bound j) - 1) ((p + C) ^ C)
        (integerDilationVector W.eval q) (signedTensorVector W.eval (q ^ ∑ j, bound j)) := by
  obtain ⟨a, _, hfamily⟩ := exists_dilation_family bound hpos q
  let n := (q ^ ∑ j, bound j).natAbs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + Polynomial.C (n + 1) * X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hb : (p + a) ^ a + (n + 1 : ℝ) * p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow, Nat.cast_add] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by nlinarith [mul_nonneg hn hp]
  have hnpr : (n : ℝ) * p ≤ (p + C) ^ C := by nlinarith
  have har : (p + a) ^ a ≤ (p + C) ^ C := by nlinarith [mul_nonneg hn hp]
  obtain ⟨R, _⟩ := hfamily W
  exact NativeIntegerVectorEquivalence.of_dilation_family W.eval q (∑ j, bound j) R
    (by simpa only [Fintype.card_fin] using W.output_bound) hpr hnpr har

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_root_degree_equivalence {σ : Type*} [Fintype σ] [DecidableEq σ]
    (bound : σ → ℕ) (hpos : 1 ≤ ∑ j, bound j) (q : ℕ) (hq : 0 < q) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
      ∃ R : NativeMultidegreeNilcharacter bound ((p + C) ^ C),
        R.dim = W.dim ∧
        NativeIntegerVectorEquivalence ((∑ j, bound j) - 1) ((p + C) ^ C)
          W.eval (tensorVector R.eval q) := by
  obtain ⟨a, _, hdilation⟩ := exists_dilation_degree_equivalence bound hpos (q : ℤ)
  let n := q ^ ((∑ j, bound j) - 1)
  let X : Polynomial ℕ := Polynomial.X
  let B := Polynomial.C (n + 1) * (X + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + Polynomial.C (q + 1) * B + X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hA : 0 ≤ (p + a) ^ a := by positivity
  have hB : 0 ≤ tensorPowerBudget n p := by unfold tensorPowerBudget; positivity
  have hqB : 0 ≤ (q : ℝ) * tensorPowerBudget n p := mul_nonneg (Nat.cast_nonneg _) hB
  have hb : (p + a) ^ a + (q + 1 : ℝ) * tensorPowerBudget n p + p + 2 ≤ (p + C) ^ C := by
    simpa [X, B, tensorPowerBudget, Polynomial.eval₂_pow, Nat.cast_add] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by nlinarith
  have hBr : tensorPowerBudget n p ≤ (p + C) ^ C := by nlinarith
  have hqBr : (q : ℝ) * tensorPowerBudget n p ≤ (p + C) ^ C := by nlinarith
  have hAr : (p + a) ^ a ≤ (p + C) ^ C := by nlinarith
  let V := W.rationalDilation ((q : ℚ)⁻¹)
  let R₀ := V.tensorPower n
  let R := R₀.mono hBr
  have hscale : (q : ℚ)⁻¹ * ((q : ℤ) : ℚ) = 1 := by
    rw [Int.cast_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
  have hleft (i : Fin W.outputDim) (x : σ → ℤ) :
      W.eval i x = integerDilationVector V.eval (q : ℤ) i x :=
    (W.rationalDilation_eval_rescaled _ _ hscale i x).symm
  have hright (b : Fin q → Fin R.outputDim) (x : σ → ℤ) :
      tensorVector R.eval q b x =
        signedTensorVector V.eval ((q : ℤ) ^ ∑ j, bound j)
          (rootTensorIndex W.outputDim q (∑ j, bound j) hpos b) x := by
    change tensorVector (V.tensorPower n).eval q b x = _
    exact V.tensorPower_tensor_eval q (∑ j, bound j) hpos b x
  have hdim : (Fintype.card (Fin q → Fin R.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hroot : (R.outputDim : ℝ) ≤ Real.exp (tensorPowerBudget n p) := R₀.output_bound
    calc
      _ ≤ Real.exp (tensorPowerBudget n p) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hroot _
      _ = Real.exp ((q : ℝ) * tensorPowerBudget n p) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hqBr
  refine ⟨R, rfl, ?_⟩
  exact (hdilation V).of_coordinate_maps W.eval (tensorVector R.eval q) id
    (rootTensorIndex W.outputDim q (∑ j, bound j) hpos) hleft hright
    (by simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpr)) hdim hAr

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold.MultidegreeStructure
open scoped BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

theorem exists_uniform_dilation_degree_equivalence (s : ℕ) (q : ℤ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      (bound : σ → ℕ), (∑ j, bound j) = s + 1 →
      ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (integerDilationVector W.eval q) (signedTensorVector W.eval (q ^ (s + 1))) := by
  obtain ⟨a, _, hfamily⟩ := exists_controlled_dilation_family s q
  let n := (q ^ (s + 1)).natAbs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + Polynomial.C (n + 1) * X + 2)
  refine ⟨C, hC, ?_⟩
  intro σ _ _ bound hs p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hb : (p + a) ^ a + (n + 1 : ℝ) * p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow, Nat.cast_add] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by nlinarith [mul_nonneg hn hp]
  have hnpr : (n : ℝ) * p ≤ (p + C) ^ C := by nlinarith
  have har : (p + a) ^ a ≤ (p + C) ^ C := by nlinarith [mul_nonneg hn hp]
  obtain ⟨R, _⟩ := hfamily W.model W.multi rfl hs W.complexity W.vertical W.orbit
  have R' : NativeIntegerModelFamily (fun _ : σ => 1) s ((p + a) ^ a)
      (dilationTensorCrossProduct W.eval q (s + 1)) := by
    exact hs ▸ R
  exact NativeIntegerVectorEquivalence.of_dilation_family W.eval q (s + 1) R'
    (by simpa only [Fintype.card_fin] using W.output_bound) hpr hnpr har

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_uniform_root_degree_equivalence (s q : ℕ) (hq : 0 < q) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ : Type*} [Fintype σ] [DecidableEq σ]
      (bound : σ → ℕ), (∑ j, bound j) = s + 1 →
      ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
      ∃ R : NativeMultidegreeNilcharacter bound ((p + C) ^ C),
        R.dim = W.dim ∧ NativeIntegerVectorEquivalence s ((p + C) ^ C)
          W.eval (tensorVector R.eval q) := by
  obtain ⟨a, _, hdilation⟩ := exists_uniform_dilation_degree_equivalence s (q : ℤ)
  let n := q ^ s
  let X : Polynomial ℕ := Polynomial.X
  let B := Polynomial.C (n + 1) * (X + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + Polynomial.C (q + 1) * B + X + 2)
  refine ⟨C, hC, ?_⟩
  intro σ _ _ bound hs p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hA : 0 ≤ (p + a) ^ a := by positivity
  have hB : 0 ≤ tensorPowerBudget n p := by unfold tensorPowerBudget; positivity
  have hqB : 0 ≤ (q : ℝ) * tensorPowerBudget n p := mul_nonneg (Nat.cast_nonneg _) hB
  have hb : (p + a) ^ a + (q + 1 : ℝ) * tensorPowerBudget n p + p + 2 ≤ (p + C) ^ C := by
    simpa [X, B, tensorPowerBudget, Polynomial.eval₂_pow, Nat.cast_add] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by nlinarith
  have hBr : tensorPowerBudget n p ≤ (p + C) ^ C := by nlinarith
  have hqBr : (q : ℝ) * tensorPowerBudget n p ≤ (p + C) ^ C := by nlinarith
  have hAr : (p + a) ^ a ≤ (p + C) ^ C := by nlinarith
  let V := W.rationalDilation ((q : ℚ)⁻¹)
  let R₀ := V.tensorPower n
  let R := R₀.mono hBr
  have hscale : (q : ℚ)⁻¹ * ((q : ℤ) : ℚ) = 1 := by
    rw [Int.cast_natCast]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
  have hleft (i : Fin W.outputDim) (x : σ → ℤ) :
      W.eval i x = integerDilationVector V.eval (q : ℤ) i x :=
    (W.rationalDilation_eval_rescaled _ _ hscale i x).symm
  have hpos : 1 ≤ s + 1 := by omega
  have hright (b : Fin q → Fin R.outputDim) (x : σ → ℤ) :
      tensorVector R.eval q b x =
        signedTensorVector V.eval ((q : ℤ) ^ (s + 1))
          (rootTensorIndex W.outputDim q (s + 1) hpos b) x := by
    change tensorVector (V.tensorPower n).eval q b x = _
    exact V.tensorPower_tensor_eval q (s + 1) hpos b x
  have hdim : (Fintype.card (Fin q → Fin R.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    have hroot : (R.outputDim : ℝ) ≤ Real.exp (tensorPowerBudget n p) := R₀.output_bound
    calc
      _ ≤ Real.exp (tensorPowerBudget n p) ^ q := pow_le_pow_left₀ (Nat.cast_nonneg _) hroot _
      _ = Real.exp ((q : ℝ) * tensorPowerBudget n p) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hqBr
  refine ⟨R, rfl, ?_⟩
  exact (hdilation bound hs V).of_coordinate_maps W.eval (tensorVector R.eval q) id
    (rootTensorIndex W.outputDim q (s + 1) hpos) hleft hright
    (by simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpr)) hdim hAr

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_bounded_root_degree_equivalence (s Q : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {q : ℕ}, 0 < q → q ≤ Q →
      ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
        (bound : σ → ℕ), (∑ j, bound j) = s + 1 →
        ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p),
        ∃ R : NativeMultidegreeNilcharacter bound ((p + C) ^ C),
          R.dim = W.dim ∧ NativeIntegerVectorEquivalence s ((p + C) ^ C)
            W.eval (tensorVector R.eval q) := by
  classical
  let a : Fin Q → ℕ := fun i => Classical.choose
    (exists_uniform_root_degree_equivalence.{0} s (i.val + 1) (by omega))
  let C := 2 + ∑ i, a i
  refine ⟨C, by dsimp [C]; omega, ?_⟩
  intro q hq hqQ σ _ _ bound hs p W
  let i : Fin Q := ⟨q - 1, by omega⟩
  have hi : i.val + 1 = q := by dsimp [i]; omega
  have ha : 2 ≤ a i := (Classical.choose_spec
    (exists_uniform_root_degree_equivalence.{0} s (i.val + 1) (by omega))).1
  have hroot : ∀ {τ : Type} [Fintype τ] [DecidableEq τ]
      (b : τ → ℕ), (∑ j, b j) = s + 1 →
      ∀ {r : ℝ} (V : NativeMultidegreeNilcharacter b r),
      ∃ R : NativeMultidegreeNilcharacter b ((r + a i) ^ a i),
        R.dim = V.dim ∧ NativeIntegerVectorEquivalence s ((r + a i) ^ a i)
          V.eval (tensorVector R.eval (i.val + 1)) :=
    (Classical.choose_spec
      (exists_uniform_root_degree_equivalence.{0} s (i.val + 1) (by omega))).2
  rw [hi] at hroot
  obtain ⟨R, hdim, hE⟩ := hroot bound hs W
  have hsum : a i ≤ ∑ j, a j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  have haC : a i ≤ C := by dsimp [C]; omega
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hbudget := shifted_power_self_mono hp (by omega : 1 ≤ a i) haC
  exact ⟨R.mono hbudget, hdim, hE.mono hbudget⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MixedTranslationAffineInput
noncomputable section
namespace OAI

section

namespace Erdos3

def mixedTranslationSlope (s : ℕ) : Option (ReplicatedIndex (mixedCorrelationDegree s)) → ℤ
  | none => 0
  | some j => if j.1 = 1 then 1 else 0

def mixedTranslationIntercept (s : ℕ) (h δ : ℤ) :
    Option (ReplicatedIndex (mixedCorrelationDegree s)) → ℤ
  | none => δ
  | some j => if j.1 = 1 then 0 else h

theorem mixedTranslationSample_affine (s : ℕ) (h n δ : ℤ) :
    (fun j => mixedTranslationIntercept s h δ j + mixedTranslationSlope s j * n) =
      mixedTranslationSample s ![h, n, δ] := by
  funext j
  rcases j with _ | ⟨j, k⟩
  · simp [mixedTranslationIntercept, mixedTranslationSlope, mixedTranslationSample]
  · fin_cases j <;> simp [mixedTranslationIntercept, mixedTranslationSlope,
      mixedTranslationSample, correlationInput]
    rfl

theorem mixedTranslationSlope_replaced_none (s : ℕ) (i : ReplicatedIndex (mixedCorrelationDegree s)) :
    mixedTranslationSlope s (coordinateReplaceIndex i none) = 0 := by
  simp [coordinateReplaceIndex, mixedTranslationSlope]

theorem mixedTranslationSlope_replaced_vanishes (s : ℕ)
    (i j : ReplicatedIndex (mixedCorrelationDegree s))
    (hj : j ∉ (mixedEvaluationCoordinates s).erase i) :
    mixedTranslationSlope s (coordinateReplaceIndex i (some j)) = 0 := by
  by_cases hji : j = i
  · simp [coordinateReplaceIndex, hji, mixedTranslationSlope]
  · have hj₁ : j.1 ≠ 1 := by
      intro h
      exact hj (Finset.mem_erase.mpr ⟨hji, (mem_mixedEvaluationCoordinates s j).mpr h⟩)
    simp [coordinateReplaceIndex, hji, mixedTranslationSlope, hj₁]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SquareRecoveryCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))

omit [DecidableEq ι] in
theorem realProductFinBasis_repr (x : ℝ ⊗[ℚ] (∀ i, L i))
    (k : Fin (Fintype.card (Σ i, Fin (d i)))) :
    let z := (Fintype.equivFin (Σ i, Fin (d i))).symm k
    ((pi D).basis.baseChange ℝ).repr x k =
      ((D z.1).basis.baseChange ℝ).repr (realificationLieHom (liePiEval z.1) x) z.2 := by
  dsimp only
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    simp only [Basis.baseChange_repr_tmul, realificationLieHom_tmul,
      productFinBasis_repr D, liePiEval_apply]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

@[simp] theorem productProjectionHom_pi_symm (g : ∀ i, (D i).RealGroup) (i : ι) :
    productProjectionHom D i ((realBCHPiEquiv (fun j => (D j).filtration)).symm g) = g i :=
  congrFun ((realBCHPiEquiv (fun j => (D j).filtration)).apply_symm_apply g) i

theorem realProductFinBasis_pi_symm_bound (g : ∀ i, (D i).RealGroup) {R : ℝ}
    (hg : ∀ i j, |((D i).basis.baseChange ℝ).repr (g i).coord j| ≤ R)
    (k : Fin (Fintype.card (Σ i, Fin (d i)))) :
    |((pi D).basis.baseChange ℝ).repr
      ((realBCHPiEquiv (fun i => (D i).filtration)).symm g).coord k| ≤ R := by
  rw [realProductFinBasis_repr D]
  let z := (Fintype.equivFin (Σ i, Fin (d i))).symm k
  change |((D z.1).basis.baseChange ℝ).repr
    (productProjectionHom D z.1 ((realBCHPiEquiv (fun i => (D i).filtration)).symm g)).coord z.2| ≤ R
  rw [productProjectionHom_pi_symm]
  exact hg z.1 z.2

theorem pi_symm_mem_realLattice (g : ∀ i, (D i).RealGroup)
    (hg : ∀ i, g i ∈ (D i).realLattice) :
    (realBCHPiEquiv (fun i => (D i).filtration)).symm g ∈ (pi D).realLattice := by
  apply (realBCHPiEquiv_mem_lattice (fun i => (D i).filtration)
    (fun i => (D i).lattice) _).mpr
  intro i
  rw [MulEquiv.apply_symm_apply]
  change g i ∈ (D i).realLattice
  exact hg i

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem squarePairMap_matrix_logHeight (b : Basis κ ℚ L) (w : κ → ℕ)
    (h : D.filtration.layer 2 = Submodule.span ℚ (b '' {i | 2 ≤ w i}))
    {p : ℝ} (hp : 0 ≤ p) (hb : ∀ i j, rationalLogHeight (D.basis.repr (b j) i) ≤ p)
    (i : Fin (Fintype.card (Σ _ : Bool, Fin d)))
    (j : Fin (Fintype.card (κ ⊕ {i // 2 ≤ w i}))) :
    rationalLogHeight ((pi (fun _ : Bool => D)).basis.repr
      (D.filtration.squarePairMap (D.filtration.squareFinBasis b w h j)) i) ≤ p + 1 := by
  rw [productFinBasis_repr]
  let z := (Fintype.equivFin (Σ _ : Bool, Fin d)).symm i
  have H := D.filtration.squareFinBasis_projection_height D.basis b w h
    (one_le_ceil_exp p) (fun i j => rationalHeightLE_ceil_exp (hb i j)) j z.2
  apply rationalLogHeight_le_of_height _ (ceil_exp_le_exp_add_one hp)
  change RationalHeightLE (D.basis.repr
    (D.filtration.squarePairMap (D.filtration.squareFinBasis b w h j) z.1) z.2) _
  cases hz : z.1
  · exact H.2
  · exact H.1

omit [Fintype κ] in
theorem squareNormalizer_coordinate_bound (ε : D.RealGroup) {R : ℝ} (hR : 0 ≤ R)
    (hε : ∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ R)
    (j : Fin (Fintype.card (Σ _ : Bool, Fin d))) :
    |((pi (fun _ : Bool => D)).basis.baseChange ℝ).repr
      ((realBCHPiEquiv (fun _ : Bool => D.filtration)).symm
        (fun flag => cond flag ε⁻¹ 1)).coord j| ≤ R := by
  apply realProductFinBasis_pi_symm_bound
  intro flag i
  cases flag
  · simpa only [Bool.cond_false, coord_one, map_zero, Finsupp.zero_apply, abs_zero] using hR
  · simpa only [Bool.cond_true, coord_inv, map_neg, Finsupp.neg_apply, abs_neg] using hε i

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonNativeSquareFactors
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem norm_finiteCorrelation_one {A : Type*} (Q : Finset A) (u : A → ℂ) :
    ‖finiteCorrelation Q (fun _ => 1) u‖ = ‖𝔼 x ∈ Q, u x‖ := by
  have he : (𝔼 x ∈ Q, star (u x)) = star (𝔼 x ∈ Q, u x) := by
    simp [Finset.expect, star_sum]
  simp only [finiteCorrelation, one_mul, he, norm_star]

theorem finiteCorrelation_one_derivative {A : Type*} [AddCommGroup A]
    (Q : Finset A) (u : A → ℂ) (h : A) :
    finiteCorrelation Q (multiplicativeDerivative (fun _ : A => 1) h) (multiplicativeDerivative u h) =
      𝔼 x ∈ Q, u (x + h) * star (u x) := by
  simp only [finiteCorrelation, multiplicativeDerivative, star_one, one_mul, star_mul, star_star]

theorem exists_many_biased_box_shifts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℤ) (T : ι → ℕ) (hT : ∀ i, 0 < T i) (u : (ι → ℤ) → ℂ)
    {p : ℝ} (_hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hu : ∀ x ∈ translatedIntegerBox a T, ‖u x‖ ≤ Real.exp p)
    (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox a T, u x‖) :
    ∃ H : Finset (ι → ℤ), H.Nonempty ∧
      Real.exp (-(4 * p + 6)) * (∏ i, (T i : ℝ)) ≤ H.card ∧
      ∀ h ∈ H,
        (∀ i, |(h i : ℝ)| ≤ T i) ∧
        (∀ i, Real.exp (-(5 * p + 6)) * T i < (((T i : ℤ) - |h i|).toNat : ℝ)) ∧
        Real.exp (-(2 * p + 1)) ≤
          ‖𝔼 x ∈ derivativeSupport (translatedIntegerBox a T) h, u (x + h) * star (u x)‖ := by
  classical
  let : ∀ i, NeZero (T i) := fun i => ⟨(hT i).ne'⟩
  let Q := translatedIntegerBox a T
  let δ := Real.exp (-(5 * p + 6))
  let P := fun h : ι → ℤ =>
    Real.exp (-p) ^ 2 / 2 ≤ ‖finiteCorrelation (derivativeSupport Q h)
      (multiplicativeDerivative (fun _ : ι → ℤ => 1) h) (multiplicativeDerivative u h)‖ ∧
    δ * Q.card < ((derivativeSupport Q h).card : ℝ)
  let H := (cubeDifferenceSupport Q).filter P
  have hQ : Q.Nonempty := translatedIntegerBox_nonempty T a
  have hcorr : Real.exp (-p) ≤ ‖finiteCorrelation Q (fun _ => 1) u‖ := by
    rw [norm_finiteCorrelation_one]
    exact hbias
  have hw := weight_correlating_large_box_overlaps a T (fun _ => 1) u
    (Real.exp_nonneg (-p)) (Real.exp_pos (p + 1)) (Real.exp_nonneg (-(5 * p + 6)))
    (fun _ _ => by norm_num) (fun x hx => (hu x hx).trans (Real.exp_le_exp.mpr (by linarith))) hcorr
  have hret := retained_exponential_weight (Fintype.card ι) (r := p) hι
  have hμ : Real.exp (-(4 * p + 6)) ≤
      ∑ h ∈ cubeDifferenceSupport Q, (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) *
        (if P h then (1 : ℝ) else 0) := by
    have he₁ : 2 * p + 2 * p + 6 = 4 * p + 6 := by ring
    have he₂ : 4 * p + 6 + p = 5 * p + 6 := by ring
    have hret' : Real.exp (-(4 * p + 6)) ≤
        Real.exp (-p) ^ 2 / (2 * Real.exp (p + 1) ^ 2) -
          (2 : ℝ) ^ Fintype.card ι * Real.exp (-(5 * p + 6)) := by
      simpa only [he₁, he₂] using hret
    exact hret'.trans hw
  have hcount : Real.exp (-(4 * p + 6)) * (∏ i, (T i : ℝ)) ≤ H.card := by
    have hc := cardinality_ge_overlap_weight hQ (cubeDifferenceSupport Q) P hμ
    simpa only [H, Q, translatedIntegerBox, card_translateSupport, card_integerBox, Nat.cast_prod] using hc
  have hnonempty : H.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < H.card :=
      (mul_pos (Real.exp_pos _) (Finset.prod_pos (fun i _ => by exact_mod_cast hT i))).trans_le hcount
    exact_mod_cast hpos
  refine ⟨H, hnonempty, hcount, ?_⟩
  intro h hh
  obtain ⟨hsupport, hc, hlarge⟩ := Finset.mem_filter.mp hh
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hi := box_overlap_length_pos a T hsupport i
    have habs : |h i| ≤ (T i : ℤ) := by omega
    exact_mod_cast habs
  · exact box_overlap_side_gt_of_card_gt a T hT h hlarge
  · have he : Real.exp (-p) ^ 2 = Real.exp (-2 * p) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hsmall : Real.exp (-(2 * p + 1)) ≤ Real.exp (-p) ^ 2 / 2 := by
      have he' : -(2 * p + 1) = -2 * p - 1 := by ring
      rw [he, he']
      exact exp_sub_one_le_half_exp (-2 * p)
    rw [finiteCorrelation_one_derivative] at hc
    exact hsmall.trans hc

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_correlating_vertical_mode_preserving_characters (T : D.Niltest w)
    {p ρ : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hρ : 0 < ρ) (hρp : (ρ / 2)⁻¹ ≤ Real.exp p)
    {Q : Finset (σ → ℤ)} (hQ : Q.Nonempty) (f : (σ → ℤ) → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (hcorr : ρ ≤ ‖finiteCorrelation Q f T.eval‖) :
    ∃ (η : L →ₗ[ℚ] ℚ) (U : D.Niltest w),
      U.ComplexityLE p ∧ U.orbit = T.orbit ∧
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        U.observable (z • x) =
          character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
        ∃ n : ℤ, realifyFunctional η z.coord = n) ∧
      (∀ (z : D.RealGroup) (c : ℂ),
        (∀ x, T.observable (z • x) = c * T.observable x) →
          ∀ x, U.observable (z • x) = c * U.observable x) ∧
      ρ / (2 * Real.exp (verticalDecompositionBudget p)) ≤ ‖finiteCorrelation Q f U.eval‖ := by
  obtain ⟨J, inst, hdecomp⟩ := T.exists_controlled_vertical_decomposition hp hT
    (ρ / 2) (by linarith) hρp
  let := inst
  obtain ⟨η, U, hcard, hheight, hU, hchar, hint, hpres, _, herr⟩ := hdecomp
  obtain ⟨j, hj⟩ := exists_correlating_summand hQ f T.eval (fun j => (U j).eval)
    hρ (Real.exp_pos _) hcard hf (fun x _ => herr x) hcorr
  have hne : ∃ x, (U j).observable x ≠ 0 := by
    by_contra! hzero
    have heval : ∀ x, (U j).eval x = 0 := fun x => hzero _
    have hc0 : finiteCorrelation Q f (U j).eval = 0 := by simp [finiteCorrelation, heval]
    rw [hc0, norm_zero] at hj
    exact (not_le_of_gt (div_pos hρ (by positivity))) hj
  exact ⟨η j, U j, (hU j).1, (hU j).2, hheight j, hchar j, hint j hne,
    (fun z c hz x => hpres z c hz j x), hj⟩

theorem exists_correlating_vertical_mode (T : D.Niltest w)
    {p ρ : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hρ : 0 < ρ) (hρp : (ρ / 2)⁻¹ ≤ Real.exp p)
    {Q : Finset (σ → ℤ)} (hQ : Q.Nonempty) (f : (σ → ℤ) → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (hcorr : ρ ≤ ‖finiteCorrelation Q f T.eval‖) :
    ∃ (η : L →ₗ[ℚ] ℚ) (U : D.Niltest w),
      U.ComplexityLE p ∧ U.orbit = T.orbit ∧
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        U.observable (z • x) =
          character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
        ∃ n : ℤ, realifyFunctional η z.coord = n) ∧
      ρ / (2 * Real.exp (verticalDecompositionBudget p)) ≤ ‖finiteCorrelation Q f U.eval‖ := by
  obtain ⟨η, U, hU, hOrbit, hheight, hchar, hint, _, hCorr⟩ :=
    T.exists_correlating_vertical_mode_preserving_characters hp hT hρ hρp hQ f hf hcorr
  exact ⟨η, U, hU, hOrbit, hheight, hchar, hint, hCorr⟩

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}

theorem exists_detection_vertical_mode (a : ℕ)
    (ha : ∀ q : ℝ, 0 ≤ q → verticalDecompositionBudget q ≤ (q + a) ^ a)
    (T : D.Niltest w) {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    {Q : Finset (σ → ℤ)} (hQ : Q.Nonempty) (f : (σ → ℤ) → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (hcorr : Real.exp (-p) ≤ ‖finiteCorrelation Q f T.eval‖) :
    ∃ (η : L →ₗ[ℚ] ℚ) (U : D.Niltest w), U.ComplexityLE (p + 1) ∧
      Real.exp (-boxModeBudget a p) ≤ ‖finiteCorrelation Q f U.eval‖ ∧
      ∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
        U.observable (z • x) =
          character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x := by
  have hp1 : 0 ≤ p + 1 := by linarith
  have herror : (Real.exp (-p) / 2)⁻¹ ≤ Real.exp (p + 1) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * Real.exp p := by rw [inv_div]; simp [Real.exp_neg]
      _ ≤ Real.exp 1 * Real.exp p := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg p)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  obtain ⟨η, U, hU, _, _, hvert, _, hcorrU⟩ :=
    T.exists_correlating_vertical_mode hp1 (hT.mono (by linarith)) (Real.exp_pos (-p))
      herror hQ f hf hcorr
  refine ⟨η, U, hU, ?_, hvert⟩
  apply le_trans _ hcorrU
  have hv := ha (p + 1) hp1
  calc
    _ ≤ Real.exp ((-p - verticalDecompositionBudget (p + 1)) - 1) := by
      apply Real.exp_le_exp.mpr
      unfold boxModeBudget
      linarith
    _ ≤ Real.exp (-p - verticalDecompositionBudget (p + 1)) / 2 := exp_sub_one_le_half_exp _
    _ = _ := by rw [Real.exp_sub]; ring

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3

open Module VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

def TranslatedStepDropSpec (s C : ℕ) : Prop :=
  ∀ {σ : Type uσ} {L : Type uL} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    {d : ℕ} [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (ω : Fin d → ℕ)
    (_hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (p : ℝ) (_hp : 0 ≤ p) (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p)
    (η : L →ₗ[ℚ] ℚ) (_hη : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
    (_hvertical : ∀ z ∈ D.filtration.realification.subgroup s, ∀ x,
      T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
        T.observable x)
    (origin : σ → ℤ) (lengths : σ → ℕ) (_hlengths : ∀ i, 0 < lengths i)
    (_hlarge : ∀ i, Real.exp ((p + C) ^ C) ≤ (lengths i : ℝ))
    (_hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖),
    D.filtration.ControlledSymbolFactorization D.basis ω _hF η (fun i => (lengths i : ℝ))
      (T.symbol D.basis ω _hF) ((p + C) ^ C)

namespace RationalFilteredNilmanifold

variable {σ L : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L 1 d)

theorem stepOne_controlled_symbol_factorization (ω : Fin d → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T : D.Niltest (fun _ : σ => 1)) (η : L →ₗ[ℚ] ℚ)
    {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (hηheight : ∀ i, rationalLogHeight (η (D.basis i)) ≤ p)
    (hvertical : ∀ z ∈ D.filtration.realification.subgroup 1, ∀ x,
      T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
        T.observable x)
    (origin : σ → ℤ) (lengths : σ → ℕ) (hlengths : ∀ i, 0 < lengths i)
    (hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox origin lengths, T.eval x‖) :
    D.filtration.ControlledSymbolFactorization D.basis ω hF η (fun i => (lengths i : ℝ))
      (T.symbol D.basis ω hF) ((p + 2) ^ 4) := by
  let U := T.translate (fun _ => Nat.zero_lt_one) origin
  have hUbias : Real.exp (-p) ≤ ‖𝔼 x ∈ integerBox lengths, U.eval x‖ := by
    rw [T.mean_translate_box (fun _ => Nat.zero_lt_one) origin lengths]
    exact hbias
  obtain ⟨m, E, P, R, W, v, hm, hmp, hprod, hE, hR, hv, hW, hheight, hη, hfast⟩ :=
    D.exists_stepOne_graded_niltest_splitting ω hF U η hp hT hηheight hvertical
      lengths hlengths hUbias
  refine ⟨m, E, P, R, W, v, hm, hmp, ?_, hE, hR, hv, hW, hheight, ?_, ?_⟩
  · exact hprod.trans (T.symbol_translate D.basis ω hF (fun _ => Nat.zero_lt_one) origin)
  · intro x hx _
    change D.filtration.stepOneGradedFrequency D.basis ω hF η x = 0
    exact hη x hx
  · exact (D.filtration.mem_real_symbolPointwiseSubalgebra_iff_values D.basis ω hF
      (fun _ => 1) W P.coord).mpr hfast

end RationalFilteredNilmanifold

theorem translatedStepDropSpec_one : TranslatedStepDropSpec.{uσ, uL} 1 4 := by
  intro σ L _ _ _ _ d _ _ _ _ D ω hF p hp _ T hT η hη hvertical origin lengths hlengths _ hbias
  have h := D.stepOne_controlled_symbol_factorization ω hF T η hp hT hη hvertical
    origin lengths hlengths hbias
  exact NilpotentLieFiltration.ControlledSymbolFactorization.mono D.filtration D.basis ω hF h
    (pow_le_pow_left₀ (by linarith) (by norm_num) 4)
    (fun i => by exact_mod_cast hlengths i)

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (Γ : Subgroup F.Group)
  [TopologicalSpace (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)))]
  (bs : Basis (Fin m) ℚ F.squareLieSubalgebra) (ω : Fin m → ℕ)
  (hls : ∀ j, F.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ ω i}))
  (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (F.squareLattice Γ))
  (hout : bchSubgroupCoordinates bs (F.squareLattice Γ) ⊆ denominatorGrid N)

local notation "Dq" => F.squareFiltration.topQuotientModel bs ω hls (F.squareLattice Γ) N hN hin hout

theorem exists_correlating_square_vertical_mode (hs : 1 ≤ s) (w : σ → ℕ)
    (ε : F.realification.Group) (η : L →ₗ[ℚ] ℚ)
    (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (hu : ∀ z ∈ F.realification.subgroup (s + 1), ∀ x,
      u (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * u x)
    (r : F.squareFiltration.RealAdaptedPolynomialGroup w) (S : (Dq).Niltest w)
    (hOrbit : S.orbit = F.squareFiltration.nativeReducedPolynomialOrbit w r)
    (hObs : ∀ z : F.squareFiltration.realification.Group,
      S.observable (QuotientGroup.mk (F.squareFiltration.realQuotientStepHom
        (F.squareFiltration.layerIdeal (s + 1)) (t := s) le_rfl z)) =
        F.realSquareObservable Γ ε u (QuotientGroup.mk z))
    {p ρ : ℝ} (hp : 0 ≤ p) (hS : S.ComplexityLE p)
    (hρ : 0 < ρ) (hρp : (ρ / 2)⁻¹ ≤ Real.exp p)
    {A : Finset (σ → ℤ)} (hA : A.Nonempty) (f : (σ → ℤ) → ℂ)
    (hf : ∀ x ∈ A, ‖f x‖ ≤ 1) (hcorr : ρ ≤ ‖finiteCorrelation A f S.eval‖) :
    ∃ (ξ : (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ)
      (V : (Dq).Niltest w),
      V.ComplexityLE p ∧ V.orbit = F.squareFiltration.nativeReducedPolynomialOrbit w r ∧
      (∀ i, rationalLogHeight (ξ ((Dq).basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ z ∈ F.squareFiltration.quotientTop.realification.subgroup s, ∀ x,
        V.observable (z • x) =
          character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * V.observable x) ∧
      (∀ z : (Dq).RealGroup, z ∈ F.squareFiltration.quotientTop.realification.subgroup s →
        z ∈ (Dq).realLattice → ∃ n : ℤ, realifyFunctional ξ z.coord = n) ∧
      (∀ x : F.layer (s + 1), ξ (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))
        (F.squareRelativeLayer s hs x).val) = η x) ∧
      ρ / (2 * Real.exp (verticalDecompositionBudget p)) ≤ ‖finiteCorrelation A f V.eval‖ := by
  obtain ⟨ξ, V, hV, hVO, hheight, hchar, hint, hpres, hCorr⟩ :=
    S.exists_correlating_vertical_mode_preserving_characters hp hS hρ hρp hA f hf hcorr
  have hne : ∃ x, V.observable x ≠ 0 := by
    by_contra! hzero
    have heval : ∀ x, V.eval x = 0 := fun _ => hzero _
    have hc0 : finiteCorrelation A f V.eval = 0 := by simp [finiteCorrelation, heval]
    rw [hc0, norm_zero] at hCorr
    exact (not_le_of_gt (div_pos hρ (by positivity))) hCorr
  refine ⟨ξ, V, hV, hVO.trans hOrbit, hheight, hchar, hint, ?_, hCorr⟩
  exact F.descended_square_mode_frequency_restriction hs Γ ε η u hu
    S.observable V.observable hObs ξ hchar hne hpres

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uι uL

namespace RationalFilteredNilmanifold

variable {σ : Type uσ} {L : Type uL} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]

def HasNativeBiasedSquare (hs : 1 ≤ s)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (η : L →ₗ[ℚ] ℚ) (A : Finset (σ → ℤ)) (h : σ → ℤ) (q : ℝ) : Prop :=
  ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
    (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp q) ∧
    ∃ r : D.filtration.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1),
      D.filtration.realAdaptedPolynomialMap (fun _ => 1)
          (D.filtration.realSquareFstPolynomialHom (fun _ => 1) r).coord =
        normalizedShiftLog (s + 1) (fun i => (h i : ℚ)) (-ε.coord) (-γ.coord)
          (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) ∧
      D.filtration.realSquareSndPolynomialHom (fun _ => 1) r = g ∧
      D.filtration.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
          D.filtration.realFirstCoefficientConstant (fun _ => 1) ε.coord -
          D.filtration.realFirstCoefficientAdjoint (fun _ => 1) g
            (D.filtration.realFirstCoefficientConstant (fun _ => 1) γ.coord) =
        D.filtration.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one)
          (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) ∧
      ∃ (m : ℕ) (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
        (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
        (N : ℕ) (hN : 0 < N)
        (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
        (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
        let Q := D.filtration.squareFiltration.topQuotientModel bs v hls
          (D.filtration.squareLattice D.lattice) N hN hin hout
        ∃ (ξ : (D.filtration.squareLieSubalgebra ⧸
            D.filtration.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ)
          (V : Q.Niltest (fun _ : σ => 1)),
          V.orbit = D.filtration.squareFiltration.nativeReducedPolynomialOrbit (fun _ => 1) r ∧
          V.ComplexityLE q ∧
          (∀ i, rationalLogHeight (ξ (Q.basis i)) ≤ q) ∧
          (∀ z ∈ D.filtration.squareFiltration.quotientTop.realification.subgroup s, ∀ x,
            V.observable (z • x) =
              character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * V.observable x) ∧
          (∀ z : Q.RealGroup, z ∈ D.filtration.squareFiltration.quotientTop.realification.subgroup s →
            z ∈ Q.realLattice → ∃ n : ℤ, realifyFunctional ξ z.coord = n) ∧
          (∀ x : D.filtration.layer (s + 1),
            ξ (lieQuotientMap (D.filtration.squareFiltration.layerIdeal (s + 1))
              (D.filtration.squareRelativeLayer s hs x).val) = η x) ∧
          Real.exp (-q) ≤ ‖𝔼 x ∈ A, V.eval x‖

end RationalFilteredNilmanifold

def NativeBiasedSquareSpec (s C : ℕ) : Prop :=
  ∀ (hs : 1 ≤ s) {σ : Type uσ} {ι : Type uι} {L : Type uL}
    [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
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
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (_hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (_hg : D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit)
    (η : L →ₗ[ℚ] ℚ)
    (_hvert : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
        T.observable x)
    (h : σ → ℤ) (A : Finset (σ → ℤ)) (_hA : A.Nonempty)
    (_hbias : Real.exp (-(2 * p + 1)) ≤ ‖𝔼 x ∈ A, T.eval (x + h) * star (T.eval x)‖),
    D.HasNativeBiasedSquare hs g η A h ((p + C) ^ C)

theorem exists_native_biased_square (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeBiasedSquareSpec.{uσ, uι, uL} s C := by
  obtain ⟨a, _, hsquare⟩ := exists_native_square_niltest.{uσ, uι, uL} s
  obtain ⟨b, _, hvertical⟩ := exists_verticalDecompositionBudget_bound
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a + 2 * Polynomial.X + 2
  let P : Polynomial ℕ := Q + (Q + Polynomial.C b) ^ b + 2 * Polynomial.X + 2
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ ι L _ _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ e ω hF p hp T hT g hg η hvert h A hA hbias
  let q := (p + a) ^ a + 2 * p + 2
  have hqa : (p + a) ^ a ≤ q := by dsimp [q]; linarith
  have hbasepow : 0 ≤ (p + a) ^ a := by positivity
  have hqp : 2 * p + 2 ≤ q := by dsimp [q]; linarith
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hv := hvertical q hq
  have hfinal' : q + (q + b) ^ b + 2 * p + 2 ≤ (p + C) ^ C := by
    simpa [P, Q, q, Polynomial.eval₂_pow] using hfinal p hp
  have hpow : 0 ≤ (q + b) ^ b := by positivity
  have hqC : q ≤ (p + C) ^ C := by linarith
  have hvC : verticalDecompositionBudget q ≤ (p + C) ^ C := by linarith
  have hbC : 2 * p + 2 + verticalDecompositionBudget q ≤ (p + C) ^ C := by linarith
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, m, bs, v, hls, N, hN, hin, hout,
    S, hOrbit, hObs, _, hS, hSval⟩ :=
    hsquare D e ω hF p hp T hT g hg
      (fun z => ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle)) hvert h
  have herror : (Real.exp (-(2 * p + 1)) / 2)⁻¹ ≤ Real.exp q := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = 2 * Real.exp (2 * p + 1) := by rw [inv_div, Real.exp_neg, div_inv_eq_mul]
      _ ≤ Real.exp 1 * Real.exp (2 * p + 1) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = Real.exp (2 * p + 2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hqp
  have hc : Real.exp (-(2 * p + 1)) ≤ ‖finiteCorrelation A (fun _ => 1) S.eval‖ := by
    rw [norm_finiteCorrelation_one]
    have he : (𝔼 x ∈ A, S.eval x) = 𝔼 x ∈ A, T.eval (x + h) * star (T.eval x) := by
      apply Finset.expect_congr rfl
      intro x _
      exact hSval x
    rw [he]
    exact hbias
  obtain ⟨ξ, V, hV, hVO, hheight, hchar, hint, hrestriction, hCorr⟩ :=
    D.filtration.exists_correlating_square_vertical_mode D.lattice bs v hls N hN hin hout
      hs (fun _ : σ => 1) ε η T.observable hvert r S hOrbit hObs hq (hS.mono hqa)
      (Real.exp_pos _) herror hA (fun _ => 1) (fun _ _ => by norm_num) hc
  refine ⟨ε, γ, hγ, (fun i => (hε i).trans (Real.exp_le_exp.mpr (hqa.trans hqC))),
    r, hf, hsecond, hderivative, m, bs, v, hls, N, hN, hin, hout, ξ, V,
    hVO, hV.mono hqC, (fun i => (hheight i).trans hvC), hchar, hint, hrestriction, ?_⟩
  rw [norm_finiteCorrelation_one] at hCorr
  apply le_trans _ hCorr
  calc
    _ ≤ Real.exp ((-(2 * p + 1) - verticalDecompositionBudget q) - 1) := by
      apply Real.exp_le_exp.mpr
      linarith
    _ ≤ Real.exp (-(2 * p + 1) - verticalDecompositionBudget q) / 2 := exp_sub_one_le_half_exp _
    _ = _ := by rw [Real.exp_sub]; ring

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uι uL

namespace RationalFilteredNilmanifold

variable {σ : Type uσ} {L : Type uL} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem HasNativeBiasedSquare.mono {hs : 1 ≤ s}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)}
    {η : L →ₗ[ℚ] ℚ} {A : Finset (σ → ℤ)} {h : σ → ℤ} {p q : ℝ}
    (hdata : D.HasNativeBiasedSquare hs g η A h p) (hpq : p ≤ q) :
    D.HasNativeBiasedSquare hs g η A h q := by
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, m, bs, v, hls, N, hN, hin, hout,
    ξ, V, hOrbit, hV, hheight, hchar, hint, hrestriction, hbias⟩ := hdata
  exact ⟨ε, γ, hγ, (fun i => (hε i).trans (Real.exp_le_exp.mpr hpq)),
    r, hf, hsecond, hderivative, m, bs, v, hls, N, hN, hin, hout, ξ, V, hOrbit,
    hV.mono hpq, (fun i => (hheight i).trans hpq), hchar, hint, hrestriction,
    (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hbias⟩

end RationalFilteredNilmanifold

def NativeBiasedSquareFamilySpec (s C : ℕ) : Prop :=
  ∀ (hs : 1 ≤ s) {σ : Type uσ} {ι : Type uι} {L : Type uL}
    [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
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
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (_hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (p : ℝ) (_hp : 0 ≤ p) (T : D.Niltest (fun _ : σ => 1)) (_hT : T.ComplexityLE p)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (_hg : D.filtration.nativePolynomialOrbit (fun _ => 1) g = T.orbit)
    (η : L →ₗ[ℚ] ℚ)
    (_hvert : ∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
      T.observable (z • x) = character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
        T.observable x)
    (a : σ → ℤ) (N : σ → ℕ) (_hN : ∀ i, 0 < N i)
    (_hσ : (Fintype.card σ : ℝ) ≤ p)
    (_hbias : Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox a N, T.eval x‖),
    ∃ H : Finset (σ → ℤ), H.Nonempty ∧
      Real.exp (-((p + C) ^ C)) * (∏ i, (N i : ℝ)) ≤ H.card ∧
      ∀ h ∈ H,
        (∀ i, |(h i : ℝ)| ≤ N i) ∧
        (∀ i, Real.exp (-((p + C) ^ C)) * N i < (((N i : ℤ) - |h i|).toNat : ℝ)) ∧
        D.HasNativeBiasedSquare hs g η (derivativeSupport (translatedIntegerBox a N) h) h ((p + C) ^ C)

theorem exists_native_biased_square_family (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeBiasedSquareFamilySpec.{uσ, uι, uL} s C := by
  obtain ⟨a, _, hsingle⟩ := exists_native_biased_square.{uσ, uι, uL} s
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a + 5 * Polynomial.X + 6
  obtain ⟨C, hC, hfinal⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro hs σ ι L _ _ _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ b ω hF p hp T hT g hg η hvert origin N hN hσ hbias
  have hbound : (p + a) ^ a + 5 * p + 6 ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hfinal p hp
  have hpow : 0 ≤ (p + a) ^ a := by positivity
  have haC : (p + a) ^ a ≤ (p + C) ^ C := by linarith
  have h5 : 5 * p + 6 ≤ (p + C) ^ C := by linarith
  have h4 : 4 * p + 6 ≤ (p + C) ^ C := by linarith
  obtain ⟨H, hH, hcount, hgood⟩ := exists_many_biased_box_shifts origin N hN T.eval hp hσ
    (fun x _ => T.eval_budget hT x) hbias
  refine ⟨H, hH, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h4))
      (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg (N i)))).trans hcount
  · intro h hh
    obtain ⟨hbox, hsides, hmean⟩ := hgood h hh
    refine ⟨hbox, ?_, ?_⟩
    · intro i
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg h5))
        (Nat.cast_nonneg (N i))).trans_lt (hsides i)
    · have hA : (derivativeSupport (translatedIntegerBox origin N) h).Nonempty := by
        by_contra hn
        rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.expect_empty, norm_zero] at hmean
        exact (not_le_of_gt (Real.exp_pos _)) hmean
      exact RationalFilteredNilmanifold.HasNativeBiasedSquare.mono D
        (hsingle hs D b ω hF p hp T hT g hg η hvert h
          (derivativeSupport (translatedIntegerBox origin N) h) hA hmean) haC

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial CircleFourier
open scoped TensorProduct BigOperators

universe uσ uL

variable {σ : Type uσ} {L : Type uL} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]

def HasNativeBiasedSquareInModel {m : ℕ} (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
    (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
    (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)
    (hs : 1 ≤ s)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (η : L →ₗ[ℚ] ℚ) (A : Finset (σ → ℤ)) (h : σ → ℤ) (q : ℝ) : Prop :=
  ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
    (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp q) ∧
    ∃ r : D.filtration.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1),
      D.filtration.realAdaptedPolynomialMap (fun _ => 1)
          (D.filtration.realSquareFstPolynomialHom (fun _ => 1) r).coord =
        normalizedShiftLog (s + 1) (fun i => (h i : ℚ)) (-ε.coord) (-γ.coord)
          (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) ∧
      D.filtration.realSquareSndPolynomialHom (fun _ => 1) r = g ∧
      D.filtration.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
          D.filtration.realFirstCoefficientConstant (fun _ => 1) ε.coord -
          D.filtration.realFirstCoefficientAdjoint (fun _ => 1) g
            (D.filtration.realFirstCoefficientConstant (fun _ => 1) γ.coord) =
        D.filtration.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one)
          (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) ∧
        let Q := D.filtration.squareFiltration.topQuotientModel bs v hls
          (D.filtration.squareLattice D.lattice) N hN hin hout
        ∃ (ξ : (D.filtration.squareLieSubalgebra ⧸
            D.filtration.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ)
          (V : Q.Niltest (fun _ : σ => 1)),
          V.orbit = D.filtration.squareFiltration.nativeReducedPolynomialOrbit (fun _ => 1) r ∧
          V.ComplexityLE q ∧
          (∀ i, rationalLogHeight (ξ (Q.basis i)) ≤ q) ∧
          (∀ z ∈ D.filtration.squareFiltration.quotientTop.realification.subgroup s, ∀ x,
            V.observable (z • x) =
              character ((realifyFunctional ξ z.coord : ℝ) : CircleFourier.Circle) * V.observable x) ∧
          (∀ z : Q.RealGroup, z ∈ D.filtration.squareFiltration.quotientTop.realification.subgroup s →
            z ∈ Q.realLattice → ∃ n : ℤ, realifyFunctional ξ z.coord = n) ∧
          (∀ x : D.filtration.layer (s + 1),
            ξ (lieQuotientMap (D.filtration.squareFiltration.layerIdeal (s + 1))
              (D.filtration.squareRelativeLayer s hs x).val) = η x) ∧
          Real.exp (-q) ≤ ‖𝔼 x ∈ A, V.eval x‖

variable {m : ℕ} (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
    (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
    (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
    (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem HasNativeBiasedSquareInModel.mono {hs : 1 ≤ s}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)}
    {η : L →ₗ[ℚ] ℚ} {A : Finset (σ → ℤ)} {h : σ → ℤ} {p q : ℝ}
    (hdata : D.HasNativeBiasedSquareInModel bs v hls N hN hin hout hs g η A h p) (hpq : p ≤ q) :
    D.HasNativeBiasedSquareInModel bs v hls N hN hin hout hs g η A h q := by
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative,
    ξ, V, hOrbit, hV, hheight, hchar, hint, hrestriction, hbias⟩ := hdata
  exact ⟨ε, γ, hγ, (fun i => (hε i).trans (Real.exp_le_exp.mpr hpq)),
    r, hf, hsecond, hderivative, ξ, V, hOrbit,
    hV.mono hpq, (fun i => (hheight i).trans hpq), hchar, hint, hrestriction,
    (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hbias⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem HasNativeBiasedSquareInModel.forget {hs : 1 ≤ s}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)}
    {η : L →ₗ[ℚ] ℚ} {A : Finset (σ → ℤ)} {h : σ → ℤ} {p : ℝ}
    (hdata : D.HasNativeBiasedSquareInModel bs v hls N hN hin hout hs g η A h p) :
    D.HasNativeBiasedSquare hs g η A h p := by
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, hmode⟩ := hdata
  exact ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, m, bs, v, hls, N, hN, hin, hout, hmode⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct BigOperators

namespace NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis (Fin d) ℚ L) (w : Fin d → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

theorem topQuotientModel_basis_layers (Γ : Subgroup F.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)
    (hout : bchSubgroupCoordinates b Γ ⊆ denominatorGrid N) (j : ℕ) :
    (F.topQuotientModel b w hF Γ N hN hin hout).filtration.layer j =
      Submodule.span ℚ ((F.topQuotientModel b w hF Γ N hN hin hout).basis ''
        {i | j ≤ quotientFinWeight w {i | s + 1 ≤ w i} i}) :=
  F.quotientFinBasis_layers b w hF (F.layerIdeal (s + 1)) le_rfl
    {i | s + 1 ≤ w i} (hF (s + 1)) j

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold

universe uσ uL

variable {σ : Type uσ} {L : Type uL} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)

variable {m : ℕ} (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
  (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
  (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
  (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)

local notation "Q" => D.filtration.squareFiltration.topQuotientModel bs v hls
  (D.filtration.squareLattice D.lattice) N hN hin hout
local notation "hQ" => D.filtration.squareFiltration.topQuotientModel_basis_layers bs v hls
  (D.filtration.squareLattice D.lattice) N hN hin hout

def HasNativeFactoredSquareInModel (hs : 1 ≤ s)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (η : L →ₗ[ℚ] ℚ) (S : σ → ℝ) (h : σ → ℤ) (p q : ℝ) : Prop :=
  ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
    (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp p) ∧
    ∃ r : D.filtration.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1),
      D.filtration.realAdaptedPolynomialMap (fun _ => 1)
          (D.filtration.realSquareFstPolynomialHom (fun _ => 1) r).coord =
        normalizedShiftLog (s + 1) (fun i => (h i : ℚ)) (-ε.coord) (-γ.coord)
          (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) ∧
      D.filtration.realSquareSndPolynomialHom (fun _ => 1) r = g ∧
      D.filtration.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
          D.filtration.realFirstCoefficientConstant (fun _ => 1) ε.coord -
          D.filtration.realFirstCoefficientAdjoint (fun _ => 1) g
            (D.filtration.realFirstCoefficientConstant (fun _ => 1) γ.coord) =
        D.filtration.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one)
          (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) ∧
      ∃ ξ : (D.filtration.squareLieSubalgebra ⧸
          D.filtration.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ,
        (∀ i, rationalLogHeight (ξ ((Q).basis i)) ≤ p) ∧
        (∀ x : D.filtration.layer (s + 1),
          ξ (lieQuotientMap (D.filtration.squareFiltration.layerIdeal (s + 1))
            (D.filtration.squareRelativeLayer s hs x).val) = η x) ∧
        (Q).filtration.ControlledSymbolFactorization (Q).basis
          (quotientFinWeight v {i | s + 1 ≤ v i}) hQ ξ S
          (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) q

variable [DecidableEq σ]
  [TopologicalSpace (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]
  [T2Space (ℝ ⊗[ℚ] (D.filtration.squareLieSubalgebra ⧸
    D.filtration.squareFiltration.layerIdeal (s + 1)))]

theorem HasNativeBiasedSquareInModel.factorization {c : ℕ}
    (hI : TranslatedStepDropSpec.{uσ, uL} s c) {hs : 1 ≤ s}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)} {η : L →ₗ[ℚ] ℚ}
    {origin h : σ → ℤ} {lengths : σ → ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hσ : (Fintype.card σ : ℝ) ≤ p) (hlengths : ∀ i, 0 < lengths i)
    (hlarge : ∀ i, Real.exp ((p + c) ^ c) ≤ (lengths i : ℝ))
    (hdata : D.HasNativeBiasedSquareInModel bs v hls N hN hin hout hs g η
      (translatedIntegerBox origin lengths) h p) :
    D.HasNativeFactoredSquareInModel bs v hls N hN hin hout hs g η
      (fun i => (lengths i : ℝ)) h p ((p + c) ^ c) := by
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative,
    ξ, V, hOrbit, hV, hheight, hchar, _, hrestriction, hbias⟩ := hdata
  have hfactor := hI Q (quotientFinWeight v {i | s + 1 ≤ v i}) hQ p hp hσ V hV ξ hheight hchar
    origin lengths hlengths hlarge hbias
  have hsymbol : V.symbol (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ =
      D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r := by
    have he := congrArg (fun a : (Q).filtration.realification.PolynomialOrbit (fun _ : σ => 1) =>
      (Q).filtration.realPolynomialSymbolHom (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i})
        hQ (fun _ => 1) ⟨⟨a.log, a.property⟩⟩) hOrbit
    exact he.trans (D.filtration.squareFiltration.nativeReducedPolynomialOrbit_symbol
      (fun _ => 1) (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ r)
  rw [hsymbol] at hfactor
  exact ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, ξ, hheight, hrestriction, hfactor⟩

end RationalFilteredNilmanifold
end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct NNReal

theorem exists_adapted_uniform_two_shift_square (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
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
      (p : ℝ), 0 ≤ p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (T : D.Niltest w), T.ComplexityLE p →
      ∃ (n : ℕ) (Q : RationalFilteredNilmanifold (D.filtration.squareLieSubalgebra ⧸
          D.filtration.squareFiltration.layerIdeal (s + 1)) s n) (weight : Fin n → ℕ),
        (∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ weight i})) ∧
        Q.GeometryComplexityLE (squareGeometryBudget p) ∧
        ∀ (χ : D.RealGroup → CircleFourier.Circle),
          (∀ z ∈ D.filtration.realification.subgroup (s + 1), ∀ x,
            T.observable (z • x) = character (χ z) * T.observable x) →
        ∀ a b : σ → ℤ, ∃ S : Q.Niltest w,
          S.normBound = T.normBound ^ 2 ∧ S.ComplexityLE ((p + C) ^ C) ∧
          ∀ x : σ → ℤ, S.eval x = T.eval (x + a) * star (T.eval (x + b)) := by
  obtain ⟨a, _, hnorm⟩ := exists_bounded_realified_square_orbit (s + 1)
  obtain ⟨b, _, hleft⟩ := exists_bounded_normalization_left_lipschitz (s + 1) a
  obtain ⟨c, _, hrec⟩ := exists_rationalReconstructionLipschitzBound_exp s
  obtain ⟨C, hC, hbudget⟩ := exists_normalizedSquareComplexityBudget_bound a b c
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ _ D _ _ _ _ _ _ _ _ p hp w hw T hT
  obtain ⟨e, ω, hF, N, hN, hin, hout, _, hgeom, hconstruct⟩ :=
    D.exists_uniform_square_niltest_with_budget T hp hT a b c hrec
  refine ⟨_, _, NilpotentLieFiltration.quotientFinWeight (NilpotentLieFiltration.squareFinWeight ω)
    {i | s + 1 ≤ NilpotentLieFiltration.squareFinWeight ω i}, ?_, hgeom, ?_⟩
  · exact D.filtration.squareFiltration.topQuotientModel_basis_layers
      (D.filtration.squareFinBasis e ω (hF 2)) (NilpotentLieFiltration.squareFinWeight ω)
      (D.filtration.squareFinBasis_layers e ω hF)
      (D.filtration.squareLattice D.lattice) N hN hin hout
  · intro χ hvert h k
    obtain ⟨ε, γ, hγ, hε, q, hq⟩ := hnorm D p hp hT.1 w hw (h - k) T.orbit
    obtain ⟨A, _, hA, hALip⟩ := hleft D p hp hT.1
    obtain ⟨S, _, _, hSB, hS, hSval⟩ := hconstruct ε q χ hvert A hA (hALip ε hε)
    have hval (x : σ → ℤ) : S.eval x = T.eval (x + (h - k)) * star (T.eval x) := by
      exact (hSval x).trans (D.filtration.realSquareObservable_recovers_product D.lattice ε γ
        (D.filtration.realification.polynomialOrbitEval w (fun i => x i + (h - k) i) T.orbit)
        (D.filtration.realification.polynomialOrbitEval w x T.orbit) hγ T.observable
        (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q) (hq x).1 (hq x).2)
    refine ⟨S.translate hw k, hSB, hS.mono (hbudget p hp), ?_⟩
    intro x
    rw [RationalFilteredNilmanifold.Niltest.eval_translate, hval]
    congr 2
    abel

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration NilpotentLieBCHGroup VectorPolynomial
open scoped TensorProduct

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  {m : ℕ} (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
  (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
  (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
  (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)

local notation "Q" => D.filtration.squareFiltration.topQuotientModel bs v hls
  (D.filtration.squareLattice D.lattice) N hN hin hout
local notation "hQ" => D.filtration.squareFiltration.topQuotientModel_basis_layers bs v hls
  (D.filtration.squareLattice D.lattice) N hN hin hout

def HasFixedNativeSquareFactors (hs : 1 ≤ s)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (η : L →ₗ[ℚ] ℚ) (S : σ → ℝ) (h : σ → ℤ) (p : ℝ) (l : ℕ)
    (W : LieSubalgebra ℚ (Q).filtration.AssociatedGraded) : Prop :=
  ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
    (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp p) ∧
    ∃ r : D.filtration.squareFiltration.RealAdaptedPolynomialGroup (fun _ : σ => 1),
      D.filtration.realAdaptedPolynomialMap (fun _ => 1)
          (D.filtration.realSquareFstPolynomialHom (fun _ => 1) r).coord =
        normalizedShiftLog (s + 1) (fun i => (h i : ℚ)) (-ε.coord) (-γ.coord)
          (D.filtration.realAdaptedPolynomialMap (fun _ => 1) g.coord) ∧
      D.filtration.realSquareSndPolynomialHom (fun _ => 1) r = g ∧
      D.filtration.realFirstCoefficientDirectionMap g.coord (fun i => (h i : ℝ)) -
          D.filtration.realFirstCoefficientConstant (fun _ => 1) ε.coord -
          D.filtration.realFirstCoefficientAdjoint (fun _ => 1) g
            (D.filtration.realFirstCoefficientConstant (fun _ => 1) γ.coord) =
        D.filtration.realReducedRelativeCoefficient (fun _ => 1) (fun _ => Nat.zero_lt_one)
          (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) ∧
      ∃ ξ : (D.filtration.squareLieSubalgebra ⧸
          D.filtration.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ,
        (∀ i, rationalLogHeight (ξ ((Q).basis i)) ≤ p) ∧
        (∀ x : D.filtration.layer (s + 1),
          ξ (lieQuotientMap (D.filtration.squareFiltration.layerIdeal (s + 1))
            (D.filtration.squareRelativeLayer s hs x).val) = η x) ∧
        (∀ x ∈ W, basisGradeProjection
            ((Q).filtration.associatedGradedBasis (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ)
            (quotientFinWeight v {i | s + 1 ≤ v i}) s x = x →
          (Q).filtration.gradedFrequency (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ ξ x = 0) ∧
        (Q).filtration.SymbolFactorizationIn (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ S
          (D.filtration.squareFiltration.adaptedReducedRealSymbolHom (fun _ => 1) r) p l W

theorem HasNativeFactoredSquareInModel.exists_fixed {hs : 1 ≤ s}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)}
    {η : L →ₗ[ℚ] ℚ} {S : σ → ℝ} {h : σ → ℤ} {p : ℝ}
    (hdata : D.HasNativeFactoredSquareInModel bs v hls N hN hin hout hs g η S h p p) :
    ∃ (l : ℕ) (W : LieSubalgebra ℚ (Q).filtration.AssociatedGraded)
      (u : Fin (Fintype.card {i : Fin m // ¬ s + 1 ≤ v i}) → (Q).filtration.AssociatedGraded),
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧
      Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      BasisGradedSubmodule
        ((Q).filtration.associatedGradedBasis (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ)
        (quotientFinWeight v {i | s + 1 ≤ v i}) W.toSubmodule ∧
      (∀ i j, rationalLogHeight
        (((Q).filtration.associatedGradedBasis (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ).repr
          (u i) j) ≤ p) ∧
      D.HasFixedNativeSquareFactors bs v hls N hN hin hout hs g η S h p l W := by
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, ξ, hheight, hrestriction, hfactor⟩ := hdata
  obtain ⟨l, W, u, hl, hlp, hu, hW, hcoordinates, hη, hfixed⟩ :=
    ControlledSymbolFactorization.exists_in (Q).filtration (Q).basis
      (quotientFinWeight v {i | s + 1 ≤ v i}) hQ hfactor
  refine ⟨l, W, u, hl, hlp, hu, hW, hcoordinates, ?_⟩
  exact ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, ξ, hheight, hrestriction, hη, hfixed⟩

theorem HasFixedNativeSquareFactors.mono {hs : 1 ≤ s}
    {g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1)}
    {η : L →ₗ[ℚ] ℚ} {S : σ → ℝ} {h : σ → ℤ} {p q : ℝ} {l : ℕ}
    {W : LieSubalgebra ℚ (Q).filtration.AssociatedGraded}
    (hdata : D.HasFixedNativeSquareFactors bs v hls N hN hin hout hs g η S h p l W)
    (hpq : p ≤ q) (hS : ∀ i, 0 < S i) :
    D.HasFixedNativeSquareFactors bs v hls N hN hin hout hs g η S h q l W := by
  obtain ⟨ε, γ, hγ, hε, r, hf, hsecond, hderivative, ξ, hheight, hrestriction, hη, hfixed⟩ := hdata
  refine ⟨ε, γ, hγ, (fun i => (hε i).trans (Real.exp_le_exp.mpr hpq)), r,
    hf, hsecond, hderivative, ξ, (fun i => (hheight i).trans hpq), hrestriction, hη, ?_⟩
  exact SymbolFactorizationIn.mono (Q).filtration (Q).basis
    (quotientFinWeight v {i | s + 1 ≤ v i}) hQ hfixed hpq hS

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  {m : ℕ} (bs : Basis (Fin m) ℚ D.filtration.squareLieSubalgebra) (v : Fin m → ℕ)
  (hls : ∀ j, D.filtration.squareFiltration.layer j = Submodule.span ℚ (bs '' {i | j ≤ v i}))
  (N : ℕ) (hN : 0 < N)
  (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice))
  (hout : bchSubgroupCoordinates bs (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N)

local notation "Q" => D.filtration.squareFiltration.topQuotientModel bs v hls
  (D.filtration.squareLattice D.lattice) N hN hin hout
local notation "hQ" => D.filtration.squareFiltration.topQuotientModel_basis_layers bs v hls
  (D.filtration.squareLattice D.lattice) N hN hin hout

theorem exists_common_native_square_factors (hs : 1 ≤ s)
    (g : D.filtration.RealAdaptedPolynomialGroup (fun _ : σ => 1))
    (η : L →ₗ[ℚ] ℚ) (S : σ → ℝ) (H : Finset (σ → ℤ)) (hH : H.Nonempty)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card {i : Fin m // ¬ s + 1 ≤ v i} : ℝ) ≤ p)
    (hdata : ∀ h ∈ H, D.HasNativeFactoredSquareInModel bs v hls N hN hin hout hs g η S h p p) :
    ∃ (l : ℕ) (W : LieSubalgebra ℚ (Q).filtration.AssociatedGraded)
      (u : Fin (Fintype.card {i : Fin m // ¬ s + 1 ≤ v i}) → (Q).filtration.AssociatedGraded)
      (H' : Finset (σ → ℤ)),
      H' ⊆ H ∧ H'.Nonempty ∧
      Real.exp (-((p + 2) ^ 5 + p)) * H.card ≤ (H'.card : ℝ) ∧
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧
      Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      BasisGradedSubmodule
        ((Q).filtration.associatedGradedBasis (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ)
        (quotientFinWeight v {i | s + 1 ≤ v i}) W.toSubmodule ∧
      (∀ i j, rationalLogHeight
        (((Q).filtration.associatedGradedBasis (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ).repr
          (u i) j) ≤ p) ∧
      ∀ h ∈ H', D.HasFixedNativeSquareFactors bs v hls N hN hin hout hs g η S h p l W := by
  classical
  let J := Fin (Fintype.card {i : Fin m // ¬ s + 1 ≤ v i})
  let bG := (Q).filtration.associatedGradedBasis (Q).basis (quotientFinWeight v {i | s + 1 ≤ v i}) hQ
  obtain ⟨h₀, hh₀⟩ := hH
  have htags : ∀ h : σ → ℤ, ∃ (l : ℕ) (W : LieSubalgebra ℚ (Q).filtration.AssociatedGraded)
      (u : J → (Q).filtration.AssociatedGraded),
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧ Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      BasisGradedSubmodule bG (quotientFinWeight v {i | s + 1 ≤ v i}) W.toSubmodule ∧
      (∀ i j, rationalLogHeight (bG.repr (u i) j) ≤ p) ∧
      (h ∈ H → D.HasFixedNativeSquareFactors bs v hls N hN hin hout hs g η S h p l W) := by
    intro h
    by_cases hh : h ∈ H
    · obtain ⟨l, W, u, hl, hlp, hu, hW, hhgt, hfixed⟩ :=
        HasNativeFactoredSquareInModel.exists_fixed D bs v hls N hN hin hout (hdata h hh)
      exact ⟨l, W, u, hl, hlp, hu, hW, hhgt, fun _ => hfixed⟩
    · obtain ⟨l, W, u, hl, hlp, hu, hW, hhgt, _⟩ :=
        HasNativeFactoredSquareInModel.exists_fixed D bs v hls N hN hin hout (hdata h₀ hh₀)
      exact ⟨l, W, u, hl, hlp, hu, hW, hhgt, fun he => False.elim (hh he)⟩
  choose l W u hl hlp hu hW hhgt hfixed using htags
  have hdim : (Fintype.card J : ℝ) ≤ p := by simpa only [J, Fintype.card_fin] using hd
  obtain ⟨a₀, _, H', hsub, ha, hsame, hlarge⟩ :=
    exists_common_fast_subalgebra_and_denominator bG H ⟨h₀, hh₀⟩ W l
      (Fintype.card {i : Fin m // ¬ s + 1 ≤ v i}) hp hd hdim
      (fun h _ => ⟨u h, hu h, hhgt h⟩) (fun h _ => ⟨hl h, hlp h⟩)
  refine ⟨l a₀, W a₀, u a₀, H', hsub, ⟨a₀, ha⟩, hlarge,
    hl a₀, hlp a₀, hu a₀, hW a₀, hhgt a₀, ?_⟩
  intro h hh
  simpa only [(hsame h hh).1, (hsame h hh).2] using hfixed h (hsub hh)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RefilteredResidueExpansionSpec
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_residue_class_lattice_factors {σ G : Type*} [Group G]
    (Γ : Subgroup G) (f : (σ → ℤ) → G) (M : ℕ) (P : G → Prop)
    (hperiod : ∀ x y : σ → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
      ((QuotientGroup.mk (f x) : G ⧸ Γ) = QuotientGroup.mk (f y)) ∧
      ((QuotientGroup.mk (f x)⁻¹ : G ⧸ Γ) = QuotientGroup.mk (f y)⁻¹))
    (hrep : ∀ x : σ → ℤ,
      (∃ r : G, P r ∧ ∃ γ ∈ Γ, f x = r * γ) ∧
      (∃ r : G, P r ∧ ∃ γ ∈ Γ, f x = γ * r)) :
    ∃ rR rL : (σ → ZMod M) → G,
      (∀ c, P (rR c) ∧ P (rL c)) ∧
      ∀ x : σ → ℤ,
        (∃ γ ∈ Γ, f x = rR (fun j => (x j : ZMod M)) * γ) ∧
        (∃ γ ∈ Γ, f x = γ * rL (fun j => (x j : ZMod M))) := by
  classical
  let lift : (σ → ZMod M) → σ → ℤ := fun c j => Classical.choose (ZMod.intCast_surjective (c j))
  have hlift (c : σ → ZMod M) (j : σ) : (lift c j : ZMod M) = c j :=
    Classical.choose_spec (ZMod.intCast_surjective (c j))
  choose rR hrR γR hγR heqR using fun c => (hrep (lift c)).1
  choose rL hrL γL hγL heqL using fun c => (hrep (lift c)).2
  refine ⟨rR, rL, fun c => ⟨hrR c, hrL c⟩, ?_⟩
  intro x
  let c := fun j => (x j : ZMod M)
  have hxy (j : σ) : (M : ℤ) ∣ x j - lift c j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (lift c j) (x j) M).mp (hlift c j)
  have h := hperiod x (lift c) hxy
  have hR : (QuotientGroup.mk (f x) : G ⧸ Γ) = QuotientGroup.mk (rR c) := by
    apply h.1.trans
    rw [heqR c]
    exact QuotientGroup.mk_mul_of_mem _ (hγR c)
  have hL : (QuotientGroup.mk (f x)⁻¹ : G ⧸ Γ) = QuotientGroup.mk (rL c)⁻¹ := by
    apply h.2.trans
    rw [heqL c, mul_inv_rev]
    exact QuotientGroup.mk_mul_of_mem _ (Γ.inv_mem (hγL c))
  constructor
  · refine ⟨(rR c)⁻¹ * f x, QuotientGroup.eq.mp hR.symm, ?_⟩
    change f x = rR c * ((rR c)⁻¹ * f x)
    group
  · have hmem : rL c * (f x)⁻¹ ∈ Γ := by
      simpa only [inv_inv] using QuotientGroup.eq.mp hL.symm
    refine ⟨f x * (rL c)⁻¹, ?_, ?_⟩
    · simpa only [mul_inv_rev, inv_inv] using Γ.inv_mem hmem
    · change f x = (f x * (rL c)⁻¹) * rL c
      group

end Erdos3

end

section

namespace Erdos3

theorem exists_residue_class_right_lattice_factors {σ G : Type*} [Group G]
    (Γ : Subgroup G) (f : (σ → ℤ) → G) (M : ℕ) (P : G → Prop)
    (hperiod : ∀ x y : σ → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
      (QuotientGroup.mk (f x) : G ⧸ Γ) = QuotientGroup.mk (f y))
    (hrep : ∀ x : σ → ℤ, ∃ r : G, P r ∧ ∃ γ ∈ Γ, f x = r * γ) :
    ∃ r : (σ → ZMod M) → G,
      (∀ c, P (r c)) ∧
      ∀ x : σ → ℤ, ∃ γ ∈ Γ,
        f x = r (fun j => (x j : ZMod M)) * γ := by
  classical
  let lift : (σ → ZMod M) → σ → ℤ :=
    fun c j => Classical.choose (ZMod.intCast_surjective (c j))
  have hlift (c : σ → ZMod M) (j : σ) : (lift c j : ZMod M) = c j :=
    Classical.choose_spec (ZMod.intCast_surjective (c j))
  choose r hr γ hγ heq using fun c => hrep (lift c)
  refine ⟨r, hr, ?_⟩
  intro x
  let c := fun j => (x j : ZMod M)
  have hxy (j : σ) : (M : ℤ) ∣ x j - lift c j :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (lift c j) (x j) M).mp (hlift c j)
  have hR : (QuotientGroup.mk (f x) : G ⧸ Γ) = QuotientGroup.mk (r c) := by
    apply (hperiod x (lift c) hxy).trans
    rw [heq c]
    exact QuotientGroup.mk_mul_of_mem _ (hγ c)
  refine ⟨(r c)⁻¹ * f x, QuotientGroup.eq.mp hR.symm, ?_⟩
  change f x = r c * ((r c)⁻¹ * f x)
  group

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

theorem exists_native_residue_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L s d) (w : σ → ℕ),
      (∀ i, 0 < w i) → ∀ (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → ∀ (q : ℕ), 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ M m : ℕ, 0 < M ∧ 0 < m ∧
        (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : (D.filtration.realification.adaptedPolynomialFiltration w).Group,
          D.filtration.PolynomialRationalGrid D.basis w q g →
          ∃ rR rL : (σ → ZMod M) → D.RealGroup,
            (∀ c, (∀ i, |(D.basis.baseChange ℝ).repr (rR c).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
              (D.basis.baseChange ℝ).equivFun (rR c).coord ∈ realDenominatorGrid m ∧
              (∀ i, |(D.basis.baseChange ℝ).repr (rL c).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
              (D.basis.baseChange ℝ).equivFun (rL c).coord ∈ realDenominatorGrid m) ∧
            ∀ x : σ → ℤ,
              (∃ γ ∈ D.realLattice,
                D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) g =
                  rR (fun j => (x j : ZMod M)) * γ) ∧
              (∃ γ ∈ D.realLattice,
                D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) g =
                  γ * rL (fun j => (x j : ZMod M))) := by
  obtain ⟨a, _, hperiod⟩ := exists_native_rational_period s
  obtain ⟨b, _, hrep⟩ := exists_native_rational_representatives s
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a + (Polynomial.X + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ _ _ _ _ _ d D w hw p hp hD hσ q hq hqp
  obtain ⟨M, hM, hMb, hper⟩ := hperiod D w hw p hp hD hσ q hq hqp
  obtain ⟨m, hm, hmb, hreps⟩ := hrep D p hp hD q hq hqp
  have hsum : (p + a) ^ a + (p + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (p + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg hp (Nat.cast_nonneg b)) _)).trans hsum
  have hbC : (p + b) ^ b ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (pow_nonneg (add_nonneg hp (Nat.cast_nonneg a)) _)).trans hsum
  refine ⟨M, m, hM, hm, hMb.trans (Real.exp_le_exp.mpr haC), hmb.trans (Real.exp_le_exp.mpr hbC), ?_⟩
  intro g hg
  let f := fun x : σ → ℤ => D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) g
  let A := fun r : D.RealGroup =>
    (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
      (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m
  have hf (x : σ → ℤ) :
      (∃ r : D.RealGroup, A r ∧ ∃ γ ∈ D.realLattice, f x = r * γ) ∧
      (∃ r : D.RealGroup, A r ∧ ∃ γ ∈ D.realLattice, f x = γ * r) := by
    obtain ⟨⟨rR, hR, hRgrid, γR, hγR, heqR⟩, ⟨rL, hL, hLgrid, γL, hγL, heqL⟩⟩ :=
      hreps (f x) (D.filtration.polynomialRationalGrid_value D.basis w q g hg x)
    exact ⟨⟨rR, ⟨fun i => (hR i).trans (Real.exp_le_exp.mpr hbC), hRgrid⟩, γR, hγR, heqR⟩,
      ⟨rL, ⟨fun i => (hL i).trans (Real.exp_le_exp.mpr hbC), hLgrid⟩, γL, hγL, heqL⟩⟩
  obtain ⟨rR, rL, hA, heq⟩ := exists_residue_class_lattice_factors D.realLattice f M A (hper g hg) hf
  exact ⟨rR, rL, fun c => ⟨(hA c).1.1, (hA c).1.2, (hA c).2.1, (hA c).2.2⟩, heq⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_native_marked_kernel_residue_representatives (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ κ L T : Type*} [Fintype σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
      (w : σ → ℕ), (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ M m : ℕ, 0 < M ∧ 0 < m ∧
        (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∀ g : (D.filtration.realification.adaptedPolynomialFiltration w).Group,
          D.filtration.PolynomialRationalGrid D.basis w q g →
          (∀ x : σ → ℤ, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := F.lowerCentralSeries_eq_bot) φ
            (D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) g) = 1) →
          ∃ r : (σ → ZMod M) → D.RealGroup,
            (∀ a, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
                (hM := F.lowerCentralSeries_eq_bot) φ (r a) = 1 ∧
              (∀ i, |(D.basis.baseChange ℝ).repr (r a).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
              (D.basis.baseChange ℝ).equivFun (r a).coord ∈ realDenominatorGrid m) ∧
            ∀ x : σ → ℤ, ∃ γ ∈ D.realLattice,
              D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) g =
                r (fun j => (x j : ZMod M)) * γ := by
  obtain ⟨a, _, hperiod⟩ := exists_native_rational_period s
  obtain ⟨b, _, hrep⟩ := exists_native_marked_kernel_representatives s
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a +
    (Polynomial.X + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ κ L T _ _ _ _ _ _ _ _ _ _ d t D F c φ w hw p hp hD hσ hκ hφ q hq hqp
  obtain ⟨M, hM, hMb, hper⟩ := hperiod D w hw p hp hD hσ q hq hqp
  obtain ⟨m, hm, hmb, hreps⟩ := hrep D c φ p hp hD hκ hφ q hq hqp
  have hsum : (p + a) ^ a + (p + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (p + a) ^ a ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (pow_nonneg (add_nonneg hp (Nat.cast_nonneg b)) _)).trans hsum
  have hbC : (p + b) ^ b ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (pow_nonneg (add_nonneg hp (Nat.cast_nonneg a)) _)).trans hsum
  refine ⟨M, m, hM, hm, hMb.trans (Real.exp_le_exp.mpr haC),
    hmb.trans (Real.exp_le_exp.mpr hbC), ?_⟩
  intro g hg hmark
  let f := fun x : σ → ℤ => D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) g
  let A := fun r : D.RealGroup =>
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := F.lowerCentralSeries_eq_bot) φ r = 1 ∧
    (∀ i, |(D.basis.baseChange ℝ).repr r.coord i| ≤ Real.exp ((p + C) ^ C)) ∧
      (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid m
  have hf (x : σ → ℤ) : ∃ r : D.RealGroup, A r ∧ ∃ γ ∈ D.realLattice, f x = r * γ := by
    have hxK := (mem_realificationSubgroup_ker_iff
      (hM := F.lowerCentralSeries_eq_bot) φ (f x)).mpr (hmark x)
    obtain ⟨r, hrK, hr, hrgrid, γ, hγ, hfac⟩ := hreps (f x) hxK
      (D.filtration.polynomialRationalGrid_value D.basis w q g hg x)
    refine ⟨r, ⟨?_, fun i => (hr i).trans (Real.exp_le_exp.mpr hbC), hrgrid⟩, γ, hγ, hfac⟩
    exact (mem_realificationSubgroup_ker_iff (hM := F.lowerCentralSeries_eq_bot) φ r).mp hrK
  obtain ⟨r, hr, hfac⟩ := exists_residue_class_right_lattice_factors D.realLattice f M A
    (fun x y hxy => (hper g hg x y hxy).1) hf
  exact ⟨r, hr, hfac⟩

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
  (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
  (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
  (Q : RationalFilteredNilmanifold
    (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]

noncomputable def RefilteredResidueExpansionSpec
    (p : ℝ) (q r P : ℕ) (cost : ℝ) : Prop :=
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I₀ := {i : ι // i ≠ a}
  let Z₀ := pi (fun i : I₀ => D i.val)
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := realification_moduleTopology_t2 Q.basis
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := realification_moduleTopology_t2 Z₀.basis
  ∃ Q' : RationalFilteredNilmanifold (H ⧸ E.filtration.layerIdeal (s + 1)) s n,
    Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
    Q'.GeometryComplexityLE cost ∧
    ∃ Z : RationalFilteredNilmanifold (∀ i : I₀, L i.val) (s + 1)
        (Fintype.card (Σ i : I₀, Fin (d i.val))),
      Z.filtration = Z₀.filtration ∧ Z.basis = Z₀.basis ∧ Z.lattice ≤ Z₀.lattice ∧
      Z.GeometryComplexityLE cost ∧
      letI := Z.metricSpace
      let w := fun _ : Unit => 1
      let φ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := (D a).filtration.lowerCentralSeries_eq_bot) (refilteredComponentMap D W a)
      let ψ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := Z.filtration.lowerCentralSeries_eq_bot)
        (liePiMap (fun i : I₀ => refilteredComponentMap D W i.val))
      ∀ {J₀ : Type u} (freq : J₀ → ∀ i, L i →ₗ[ℚ] ℚ),
        (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W (s + 1) →
          realifyFunctional (piFrequency (freq j)) x = 0) →
        ∀ (N : ℕ) [NeZero N] {I J : Type u} [Fintype I] [Fintype J]
          (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ) (label : I → ZMod P) {ρ η : ℝ},
          0 < ρ → 0 ≤ η →
          (∀ i x, 0 ≤ A i x) → (∀ j x, 0 ≤ B j x) →
          (∀ x, ∑ i, A i x = 1) → (∀ x, ∑ j, B j x = 1) →
          (∀ i x, 0 < A i x → (x.val : ZMod P) = label i) →
          (∀ i x y, 0 < A i x → 0 < A i y →
            dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) →
          ∀ (S : ZMod N → (D a).Niltest w),
            (∀ h, (S h).ComplexityLE p) → (∀ h, (S h).UnitIntervalValued) →
            (∀ h z, z ∈ (D a).filtration.realification.subgroup (s + 1) →
              (∀ j, realifyFunctional (freq j a) z.coord = 0) →
              ∀ x, (S h).observable (z • x) = (S h).observable x) →
            ∀ (slow middle rat : ZMod N → ((D a).filtration.realification.adaptedPolynomialFiltration w).Group)
              (κ : ZMod N → (D a).RealGroup)
              (g : ZMod N → E.filtration.realification.PolynomialOrbit w),
              (∀ h, κ h ∈ (D a).realLattice) →
              (∀ h, slow h * middle h * rat h * (D a).filtration.realification.adaptedConstantGroupHom w (κ h) =
                ⟨⟨(S h).orbit.log, (S h).orbit.property⟩⟩) →
              (∀ h, (D a).filtration.PolynomialSlowBound (D a).basis w
                (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (slow h)) →
              (∀ h, (D a).filtration.PolynomialRationalGrid (D a).basis w q (rat h)) →
              (∀ h x, (D a).filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (middle h) =
                φ (E.filtration.realification.polynomialOrbitEval w x (g h))) →
              (∀ i j h x y, x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
                0 < A i x * B j (x + h) → 0 < A i y * B j (y + h) →
                dist (QuotientGroup.mk (ψ (E.filtration.realification.polynomialOrbitEval w
                  (fun _ => (x.val : ℤ)) (g h))) : Z.Space)
                  (QuotientGroup.mk (ψ (E.filtration.realification.polynomialOrbitEval w
                    (fun _ => (y.val : ℤ)) (g h)))) ≤ η) →
              ∃ U : I → J → ZMod N → Q'.Niltest w,
                (∀ i j h, (U i j h).UnitIntervalValued) ∧
                (∀ i j h, (U i j h).ComplexityLE (cost + 2)) ∧
                (∀ i j h, (¬∃ x, x ∉ cyclicWrapExceptional h ρ ∧ 0 < A i x * B j (x + h)) →
                  ∀ x, (U i j h).eval x = 0) ∧
                ∃ err : ZMod N → ZMod N → ℝ,
                  (∀ h x, ((S h).evalCyclic N (fun _ => x)).re =
                    (∑ i, ∑ j, A i x * B j (x + h) * ((U i j h).evalCyclic N (fun _ => x)).re) + err h x) ∧
                  ∀ h, (𝔼 x, |err h x|) ≤ Real.exp cost * (ρ + η) + 6 * ρ + 3 / N

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeWeightPairRemoval
noncomputable section
namespace OAI

section

namespace Erdos3.NativeIntegerExpansion

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem select_sample_product_correlation {σ X : Type*} {w : σ → ℕ} {s : ℕ} {p q : ℝ}
    {eta : (σ → ℤ) → ℂ} (E : NativeIntegerExpansion w s p eta)
    (S : Finset X) (sample : X → σ → ℤ) (f : X → ℂ)
    (hcorr : Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u * eta (sample u)‖) :
    ∃ i : Fin E.count, Real.exp (-(q + p)) ≤
      ‖𝔼 u ∈ S, f u * (E.test i).eval (sample u)‖ := by
  have hpoint (u : X) : f u * eta (sample u) =
      ∑ i, E.coefficient i * (f u * (E.test i).eval (sample u)) := by
    rw [E.eval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hmean : (𝔼 u ∈ S, f u * eta (sample u)) =
      ∑ i, E.coefficient i * (𝔼 u ∈ S, f u * (E.test i).eval (sample u)) := by
    calc
      _ = 𝔼 u ∈ S, ∑ i, E.coefficient i * (f u * (E.test i).eval (sample u)) :=
        Finset.expect_congr rfl (fun u _ => hpoint u)
      _ = _ := by simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
  obtain ⟨i, hi⟩ := exists_large_weighted_term E.coefficient
    (fun i => 𝔼 u ∈ S, f u * (E.test i).eval (sample u))
    (Real.exp_pos (-q)) (Real.exp_pos p) E.cost (by rwa [← hmean])
  refine ⟨i, ?_⟩
  have heq : Real.exp (-q) / Real.exp p = Real.exp (-(q + p)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rwa [heq] at hi

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_frozen_translation_expansion {σ : Type*} [Fintype σ] [DecidableEq σ]
    (bound : σ → ℕ) (l : List σ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} (W : NativeMultidegreeNilcharacter bound p)
      (S : Finset σ) (A b : Option σ → ℤ) (a : BinaryTensorIndex (Fin W.outputDim) l.length),
      A none = 0 → (∀ i, i ∉ S → A (some i) = 0) →
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (∑ i ∈ S, bound i) ((p + C) ^ C)
        (fun x => coordinateTranslationExpansion W.eval l a (fun j => b j + A j * x ()))) := by
  induction l with
  | nil =>
    obtain ⟨C, hC, hfreeze⟩ := exists_frozen_affine_expansion bound
    refine ⟨C, hC, ?_⟩
    intro p W S A b a _ hA
    obtain ⟨E, _⟩ := hfreeze W S (fun i => A (some i)) (fun i => b (some i)) a hA
    exact ⟨E⟩
  | cons i l ih =>
    obtain ⟨a, _, hprevious⟩ := ih
    obtain ⟨c, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
    let X : Polynomial ℕ := Polynomial.X
    obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
      (((X + Polynomial.C a) ^ a + Polynomial.C c) ^ c)
    refine ⟨C, hC, ?_⟩
    intro p W S A b k hnone hA
    have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
    let q := (p + a) ^ a
    have hq : 0 ≤ q := by dsimp [q]; positivity
    let A' (j : Option σ) := A (coordinateReplaceIndex i j)
    let b' (j : Option σ) := b (coordinateReplaceIndex i j)
    have hnone' : A' none = 0 := by simp [A', coordinateReplaceIndex, hnone]
    have hA' (j : σ) (hj : j ∉ S) : A' (some j) = 0 := by
      by_cases hji : j = i
      · simp [A', coordinateReplaceIndex, hji, hnone]
      · simp [A', coordinateReplaceIndex, hji, hA j hj]
    obtain ⟨E⟩ := hprevious W S A b k.1 hnone hA
    obtain ⟨F⟩ := hprevious W S A' b' k.2 hnone' hA'
    obtain ⟨R⟩ := hmul hq E F
    have hcost : (q + c) ^ c ≤ (p + C) ^ C := by
      simpa [q, X, Polynomial.eval₂_pow] using hbudget p hp
    exact ⟨R.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

noncomputable def untranslatedMixedProduct {s : ℕ} {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
    (k : Fin 4 → Fin V.outputDim) (h₁ h₂ h₃ h₄ n : ℤ) : ℂ :=
  star (V.eval (k 0) (fun j => correlationInput h₁ n j.1)) *
    V.eval (k 1) (fun j => correlationInput h₂ n j.1) *
    V.eval (k 2) (fun j => correlationInput h₃ n j.1) *
    star (V.eval (k 3) (fun j => correlationInput h₄ n j.1))

noncomputable def mixedParallelogramProduct {s : ℕ} {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
    (k : Fin 4 → Fin V.outputDim) (x : Fin 4 → ℤ) : ℂ :=
  untranslatedMixedProduct V k (x 0) (x 1) (x 2) (x 1 + x 2 - x 0) (x 3)

theorem untranslatedMixedProduct_eq {s : ℕ} {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
    (k : Fin 4 → Fin V.outputDim) (h₁ h₂ h₃ h₄ n : ℤ)
    (hrel : -h₁ + h₂ + h₃ - h₄ = 0) :
    untranslatedMixedProduct V k h₁ h₂ h₃ h₄ n = mixedParallelogramProduct V k ![h₁, h₂, h₃, n] := by
  have hh₄ : h₄ = h₂ + h₃ - h₁ := by omega
  subst h₄
  rfl

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_replaced_mixed_translation_expansion (s : ℕ)
    (l : List (ReplicatedIndex (mixedCorrelationDegree s))) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
      (i : ReplicatedIndex (mixedCorrelationDegree s)), i.1 = 1 →
      ∀ (h δ : ℤ) (a : BinaryTensorIndex (Fin V.outputDim) l.length),
        Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((p + C) ^ C)
          (fun x => coordinateTranslationExpansion V.eval l a
            (coordinateReplaceInput i (mixedTranslationSample s ![h, x (), δ])))) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_frozen_translation_expansion
    (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) l
  refine ⟨C, hC, ?_⟩
  intro p V i hi h δ a
  let S := (mixedEvaluationCoordinates s).erase i
  let A (j) := mixedTranslationSlope s (coordinateReplaceIndex i j)
  let b (j) := mixedTranslationIntercept s h δ (coordinateReplaceIndex i j)
  have hA : ∀ j, j ∉ S → A (some j) = 0 :=
    fun j hj => mixedTranslationSlope_replaced_vanishes s i j hj
  have hdegree : (∑ _j ∈ S, (1 : ℕ)) = s - 1 := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      mixedEvaluationCoordinates_erase_card s i hi
  have hinput (x : Unit → ℤ) : (fun j => b j + A j * x ()) =
      coordinateReplaceInput i (mixedTranslationSample s ![h, x (), δ]) := by
    change coordinateReplaceInput i
      (fun j => mixedTranslationIntercept s h δ j + mixedTranslationSlope s j * x ()) = _
    rw [mixedTranslationSample_affine]
  have R := hfreeze V S A b a (mixedTranslationSlope_replaced_none s i) hA
  simpa only [hdegree, hinput] using R

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_parallelogram_equivalence (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p),
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun k : Fin V.outputDim × Fin V.outputDim => fun x : Fin 4 → ℤ =>
          V.eval k.1 (fun j => correlationInput (x 1) (x 3) j.1) *
            V.eval k.2 (fun j => correlationInput (x 2) (x 3) j.1))
        (fun k : Fin V.outputDim × Fin V.outputDim => fun x : Fin 4 → ℤ =>
          V.eval k.1 (fun j => correlationInput (x 0) (x 3) j.1) *
            V.eval k.2 (fun j => correlationInput (x 1 + x 2 - x 0) (x 3) j.1)) := by
  obtain ⟨C, hC, hpair⟩ := exists_coordinate_parallelogram_equivalence
    (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1)
  refine ⟨C, hC, ?_⟩
  intro p V
  let v (i : Fin 4) : ((Fin 4 → ℤ) →+ ℤ) := ⟨⟨fun x => x i, rfl⟩, fun _ _ => rfl⟩
  have hv (i : Fin 4) (x : Fin 4 → ℤ) : v i x = x i := rfl
  have E := hpair V (mixedShiftCoordinate s) rfl (v 0) (v 1) (v 2) (v 3)
  have hdegree : (∑ _j : ReplicatedIndex (mixedCorrelationDegree s), (1 : ℕ)) - 1 = s := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, replicatedMixed_card,
      Nat.add_sub_cancel]
  simpa only [hdegree, hv, ← mixed_input_eq_coordinateConstant] using E

theorem exists_mixed_parallelogram_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
      (k : Fin 4 → Fin V.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 4 => 1) s ((p + C) ^ C)
        (mixedParallelogramProduct V k)) := by
  obtain ⟨C, hC, hpair⟩ := exists_mixed_parallelogram_equivalence s
  refine ⟨C, hC, ?_⟩
  intro p V k
  obtain ⟨R⟩ := (hpair V).expansion (k 1, k 2) (k 0, k 3)
  have heq : (fun x : Fin 4 → ℤ =>
      (V.eval (k 1) (fun j => correlationInput (x 1) (x 3) j.1) *
        V.eval (k 2) (fun j => correlationInput (x 2) (x 3) j.1)) *
      star (V.eval (k 0) (fun j => correlationInput (x 0) (x 3) j.1) *
        V.eval (k 3) (fun j => correlationInput (x 1 + x 2 - x 0) (x 3) j.1))) =
      mixedParallelogramProduct V k := by
    funext x
    simp only [mixedParallelogramProduct, untranslatedMixedProduct, star_mul]
    ring
  exact ⟨heq ▸ R⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

theorem exists_remainder_expansion_of_evaluation_coordinates (s : ℕ)
    (l : List (ReplicatedIndex (mixedCorrelationDegree s))) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p),
      (∀ i ∈ l, i.1 = 1) → ∀ (h δ : ℤ) (a : BinaryTensorIndex (Fin V.outputDim) l.length),
        Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((p + C) ^ C)
          (fun x => translationExpansionRemainder V.eval l a (mixedTranslationSample s ![h, x (), δ]))) := by
  induction l with
  | nil =>
    refine ⟨2, le_rfl, ?_⟩
    intro p V _ h δ a
    have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
    have hbudget : 2 ≤ (p + (2 : ℕ)) ^ (2 : ℕ) := by
      norm_num only [Nat.cast_ofNat]
      nlinarith only [hp, sq_nonneg p]
    exact ⟨NativeIntegerExpansion.constOne (fun _ : Unit => 1) (s - 1) hbudget⟩
  | cons i l ih =>
    obtain ⟨a, _, hprevious⟩ := ih
    obtain ⟨b, _, hright⟩ := exists_replaced_mixed_translation_expansion s l
    obtain ⟨c, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
    let X : Polynomial ℕ := Polynomial.X
    let Q := (X + Polynomial.C a) ^ a + (X + Polynomial.C b) ^ b + 2
    obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget ((Q + Polynomial.C c) ^ c)
    refine ⟨C, hC, ?_⟩
    intro p V hl h δ k
    have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
    let q := (p + a) ^ a + (p + b) ^ b + 2
    have ha : 0 ≤ (p + a) ^ a := by positivity
    have hb : 0 ≤ (p + b) ^ b := by positivity
    have hq : 0 ≤ q := by dsimp [q]; positivity
    have haq : (p + a) ^ a ≤ q := by dsimp [q]; linarith only [hb]
    have hbq : (p + b) ^ b ≤ q := by dsimp [q]; linarith only [ha]
    obtain ⟨E⟩ := hprevious V (fun j hj => hl j (List.mem_cons_of_mem i hj)) h δ k.1
    obtain ⟨F⟩ := hright V i (hl i (List.mem_cons_self)) h δ k.2
    obtain ⟨R⟩ := hmul hq (E.mono haq) (F.mono hbq)
    have hcost : (q + c) ^ c ≤ (p + C) ^ C := by
      simpa [q, Q, X, Polynomial.eval₂_pow] using hbound p hp
    exact ⟨R.mono hcost⟩

theorem exists_mixed_remainder_expansion (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
      (h δ : ℤ)
      (a : BinaryTensorIndex (Fin V.outputDim) (mixedTranslationCoordinates s).length),
      Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((p + C) ^ C)
        (fun x => translationExpansionRemainder V.eval (mixedTranslationCoordinates s) a
          (mixedTranslationSample s ![h, x (), δ]))) := by
  obtain ⟨C, hC, hrem⟩ := exists_remainder_expansion_of_evaluation_coordinates s (mixedTranslationCoordinates s)
  exact ⟨C, hC, fun V h δ a => hrem V
    (fun i hi => (mem_mixedTranslationCoordinates s i).mp hi) h δ a⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_untranslated_mixed_reduction (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p),
      ∃ E : ∀ k : Fin 4 → Fin V.outputDim,
        NativeIntegerExpansion (fun _ : Fin 4 => 1) s ((p + C) ^ C) (mixedParallelogramProduct V k),
        ∀ {X : Type*} (S : Finset X) (h₁ h₂ h₃ h₄ n : X → ℤ)
          (k : Fin 4 → Fin V.outputDim) (f : X → ℂ) (q : ℝ),
          (∀ u ∈ S, -h₁ u + h₂ u + h₃ u - h₄ u = 0) →
          Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u *
            untranslatedMixedProduct V k (h₁ u) (h₂ u) (h₃ u) (h₄ u) (n u)‖ →
          ∃ a : Fin (E k).count, Real.exp (-(q + (p + C) ^ C)) ≤
            ‖𝔼 u ∈ S, f u * ((E k).test a).eval ![h₁ u, h₂ u, h₃ u, n u]‖ := by
  obtain ⟨C, hC, hproduct⟩ := exists_mixed_parallelogram_expansion s
  refine ⟨C, hC, ?_⟩
  intro p V
  classical
  let E (k : Fin 4 → Fin V.outputDim) := Classical.choice (hproduct V k)
  refine ⟨E, ?_⟩
  intro X S h₁ h₂ h₃ h₄ n k f q hrel hcorr
  let sample (u : X) : Fin 4 → ℤ := ![h₁ u, h₂ u, h₃ u, n u]
  have hmean : (𝔼 u ∈ S, f u * untranslatedMixedProduct V k (h₁ u) (h₂ u) (h₃ u) (h₄ u) (n u)) =
      𝔼 u ∈ S, f u * mixedParallelogramProduct V k (sample u) := by
    apply Finset.expect_congr rfl
    intro u hu
    rw [untranslatedMixedProduct_eq V k (h₁ u) (h₂ u) (h₃ u) (h₄ u) (n u) (hrel u hu)]
  exact (E k).select_sample_product_correlation S sample f (by rwa [← hmean])

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

def MixedTranslationReductionStatement (s C : ℕ) : Prop :=
  ∀ {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p),
    ∃ E : NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun k (x : Fin 3 → ℤ) => V.eval k (fun j => correlationInput (x 0) (x 1 + x 2) j.1))
        (fun a x => coordinateTranslationExpansion V.eval (mixedTranslationCoordinates s) a
          (mixedTranslationSample s x)),
      ∀ h δ : ℤ, ∃ R : ∀ a : BinaryTensorIndex (Fin V.outputDim) (mixedTranslationCoordinates s).length,
        NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((p + C) ^ C)
          (fun x => translationExpansionRemainder V.eval (mixedTranslationCoordinates s) a
            (mixedTranslationSample s ![h, x (), δ])),
        ∀ {X : Type*} (S : Finset X) (n : X → ℤ) (k : Fin V.outputDim) (f : X → ℂ) (q : ℝ),
          Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u * star
            (V.eval k (fun j => correlationInput h (n u + δ) j.1))‖ →
          ∃ (a : BinaryTensorIndex (Fin V.outputDim) (mixedTranslationCoordinates s).length)
            (b : Fin (E.selectedExpansion k a).count) (c : Fin (R a).count),
            Real.exp (-(q + 3 * (p + C) ^ C)) ≤ ‖𝔼 u ∈ S, f u * star
              (V.eval (firstTranslationCoordinate (mixedTranslationCoordinates s) a)
                  (fun j => correlationInput h (n u) j.1) *
                ((E.selectedExpansion k a).test b).eval ![h, n u, δ] *
                ((R a).test c).eval (fun _ => n u))‖

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators TensorProduct

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem mixed_translation_reduction_transfer {s : ℕ} {p P : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
    (E : NativeIntegerVectorEquivalence s P
      (fun k (x : Fin 3 → ℤ) => V.eval k (fun j => correlationInput (x 0) (x 1 + x 2) j.1))
      (fun a x => coordinateTranslationExpansion V.eval (mixedTranslationCoordinates s) a
        (mixedTranslationSample s x)))
    (h δ : ℤ)
    (R : ∀ a : BinaryTensorIndex (Fin V.outputDim) (mixedTranslationCoordinates s).length,
      NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) P
        (fun x => translationExpansionRemainder V.eval (mixedTranslationCoordinates s) a
          (mixedTranslationSample s ![h, x (), δ])))
    {Y : Type*} (S : Finset Y) (n : Y → ℤ) (k : Fin V.outputDim) (f : Y → ℂ) (q : ℝ)
    (hcorr : Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u * star
      (V.eval k (fun j => correlationInput h (n u + δ) j.1))‖) :
    ∃ (a : BinaryTensorIndex (Fin V.outputDim) (mixedTranslationCoordinates s).length)
      (b : Fin (E.selectedExpansion k a).count) (c : Fin (R a).count),
      Real.exp (-(q + 3 * P)) ≤ ‖𝔼 u ∈ S, f u * star
        (V.eval (firstTranslationCoordinate (mixedTranslationCoordinates s) a)
            (fun j => correlationInput h (n u) j.1) *
          ((E.selectedExpansion k a).test b).eval ![h, n u, δ] *
          ((R a).test c).eval (fun _ => n u))‖ := by
  let sample (u : Y) : Fin 3 → ℤ := ![h, n u, δ]
  have hc : Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u * star
      (V.eval k (fun j => correlationInput (sample u 0) (sample u 1 + sample u 2) j.1))‖ := hcorr
  obtain ⟨j, v, hjv⟩ := E.transfer_sample_correlation S sample k f
    (fun u _ => coordinateTranslationExpansion_unit V.eval V.unit_eval
      (mixedTranslationCoordinates s) (mixedTranslationSample s (sample u))) hc
  let g (u : Y) := f u * star
    (V.eval (firstTranslationCoordinate (mixedTranslationCoordinates s) j)
        (fun z => correlationInput h (n u) z.1) *
      ((E.selectedExpansion k j).test v).eval (sample u))
  have hg : Real.exp (-(q + 2 * P)) ≤ ‖𝔼 u ∈ S, g u * star
      (translationExpansionRemainder V.eval (mixedTranslationCoordinates s) j
        (mixedTranslationSample s ![h, n u, δ]))‖ := by
    simpa only [V.mixedTranslationExpansion_factor, sample, Matrix.cons_val_zero,
      Matrix.cons_val_one, g, star_mul, mul_assoc, mul_left_comm, mul_comm] using hjv
  obtain ⟨w, hw⟩ := (R j).select_sample_correlation S (fun u (_ : Unit) => n u) g hg
  refine ⟨j, v, w, ?_⟩
  rw [show (q + 2 * P) + P = q + 3 * P by ring] at hw
  simpa only [g, sample, star_mul, mul_assoc, mul_left_comm, mul_comm] using hw

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

abbrev MixedExpansionIndex {s : ℕ} {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p) :=
  BinaryTensorIndex (Fin V.outputDim) (mixedTranslationCoordinates s).length

structure NativeMixedReductionData {s : ℕ} {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
    (P : ℝ) where
  budget_two : 2 ≤ P
  translation : NativeIntegerVectorEquivalence s P
    (fun k (x : Fin 3 → ℤ) => V.eval k (fun j => correlationInput (x 0) (x 1 + x 2) j.1))
    (fun a x => coordinateTranslationExpansion V.eval (mixedTranslationCoordinates s) a
      (mixedTranslationSample s x))
  lower : ∀ h δ : ℤ, ∀ a : MixedExpansionIndex V,
    NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) P
      (fun x => translationExpansionRemainder V.eval (mixedTranslationCoordinates s) a
        (mixedTranslationSample s ![h, x (), δ]))
  parallelogram : ∀ k : Fin 4 → Fin V.outputDim,
    NativeIntegerExpansion (fun _ : Fin 4 => 1) s P (mixedParallelogramProduct V k)

namespace NativeMixedReductionData

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

noncomputable def translationTerm (k : Fin V.outputDim) (a : MixedExpansionIndex V)
    (b : Fin (D.translation.selectedExpansion k a).count) (x : Fin 3 → ℤ) : ℂ :=
  ((D.translation.selectedExpansion k a).test b).eval x

noncomputable def lowerTerm (h δ : ℤ) (a : MixedExpansionIndex V)
    (c : Fin (D.lower h δ a).count) (n : ℤ) : ℂ :=
  ((D.lower h δ a).test c).eval (fun _ => n)

noncomputable def correction (h δ : ℤ) (k : Fin V.outputDim) (a : MixedExpansionIndex V)
    (b : Fin (D.translation.selectedExpansion k a).count) (c : Fin (D.lower h δ a).count) (n : ℤ) : ℂ :=
  V.eval (firstTranslationCoordinate (mixedTranslationCoordinates s) a) (fun j => correlationInput h n j.1) *
    D.translationTerm k a b ![h, n, δ] * D.lowerTerm h δ a c n

end NativeMixedReductionData

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

theorem exists_mixed_translation_reduction (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ MixedTranslationReductionStatement s C := by
  obtain ⟨a, _, hequiv⟩ := exists_mixed_translation_equivalence s
  obtain ⟨b, _, hrem⟩ := exists_mixed_remainder_expansion s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C a) ^ a + (X + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p V
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg V.dim).trans V.complexity.1.1
  have ha : 0 ≤ (p + a) ^ a := by positivity
  have hb : 0 ≤ (p + b) ^ b := by positivity
  have hsum : (p + a) ^ a + (p + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have haC : (p + a) ^ a ≤ (p + C) ^ C := by linarith only [hb, hsum]
  have hbC : (p + b) ^ b ≤ (p + C) ^ C := by linarith only [ha, hsum]
  let E := (hequiv V).mono haC
  refine ⟨E, ?_⟩
  intro h δ
  let R (j : BinaryTensorIndex (Fin V.outputDim) (mixedTranslationCoordinates s).length) :
      NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) ((p + C) ^ C)
        (fun x => translationExpansionRemainder V.eval (mixedTranslationCoordinates s) j
          (mixedTranslationSample s ![h, x (), δ])) :=
    (Classical.choice (hrem V h δ j)).mono hbC
  refine ⟨R, ?_⟩
  intro Y S n k f q hcorr
  exact V.mixed_translation_reduction_transfer E h δ R S n k f q hcorr

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

noncomputable def translatedMixedProduct {s : ℕ} {p : ℝ}
    (V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p)
    (k : Fin 4 → Fin V.outputDim) (h₁ h₂ h₃ h₄ δ n : ℤ) : ℂ :=
  fourPointProduct
    (fun n => V.eval (k 0) (fun j => correlationInput h₁ n j.1))
    (fun n => V.eval (k 1) (fun j => correlationInput h₂ n j.1))
    (fun n => V.eval (k 2) (fun j => correlationInput h₃ n j.1))
    (fun n => V.eval (k 3) (fun j => correlationInput h₄ n j.1)) δ n

namespace NativeMixedReductionData

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

structure TranslationCode (k : Fin 4 → Fin V.outputDim) where
  second : MixedExpansionIndex V
  fourth : MixedExpansionIndex V
  secondTerm : Fin (D.translation.selectedExpansion (k 1) second).count
  fourthTerm : Fin (D.translation.selectedExpansion (k 3) fourth).count

noncomputable def translationCoordinates (k : Fin 4 → Fin V.outputDim) (t : D.TranslationCode k) :
    Fin 4 → Fin V.outputDim :=
  ![k 0, firstTranslationCoordinate (mixedTranslationCoordinates s) t.second,
    k 2, firstTranslationCoordinate (mixedTranslationCoordinates s) t.fourth]

structure LowerCode {k : Fin 4 → Fin V.outputDim} (t : D.TranslationCode k) (h₂ h₄ δ : ℤ) where
  second : Fin (D.lower h₂ δ t.second).count
  fourth : Fin (D.lower h₄ δ t.fourth).count

noncomputable def translationGlobal (k : Fin 4 → Fin V.outputDim) (t : D.TranslationCode k)
    (x : Fin 5 → ℤ) : ℂ :=
  D.translationTerm (k 1) t.second t.secondTerm ![x 1, x 3, x 4] *
    star (D.translationTerm (k 3) t.fourth t.fourthTerm ![x 1 + x 2 - x 0, x 3, x 4])

noncomputable def translationLower {k : Fin 4 → Fin V.outputDim} (t : D.TranslationCode k)
    (h₂ h₄ δ : ℤ) (c : D.LowerCode t h₂ h₄ δ) (n : ℤ) : ℂ :=
  D.lowerTerm h₂ δ t.second c.second n * star (D.lowerTerm h₄ δ t.fourth c.fourth n)

theorem translationGlobal_sample (k : Fin 4 → Fin V.outputDim) (t : D.TranslationCode k)
    (h₁ h₂ h₃ h₄ n δ : ℤ) (hrel : -h₁ + h₂ + h₃ - h₄ = 0) :
    D.translationGlobal k t ![h₁, h₂, h₃, n, δ] =
      D.translationTerm (k 1) t.second t.secondTerm ![h₂, n, δ] *
        star (D.translationTerm (k 3) t.fourth t.fourthTerm ![h₄, n, δ]) := by
  have hh₄ : h₄ = h₂ + h₃ - h₁ := by omega
  subst h₄
  rfl

structure ReductionCode (k : Fin 4 → Fin V.outputDim) where
  translations : D.TranslationCode k
  term : Fin (D.parallelogram (D.translationCoordinates k translations)).count

noncomputable def globalError (k : Fin 4 → Fin V.outputDim) (a : D.ReductionCode k)
    (x : Fin 5 → ℤ) : ℂ :=
  D.translationGlobal k a.translations x *
    ((D.parallelogram (D.translationCoordinates k a.translations)).test a.term).eval
      ![x 0, x 1, x 2, x 3]

end NativeMixedReductionData

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem star_finite_expect {X : Type*} (S : Finset X) (f : X → ℂ) :
    star (𝔼 u ∈ S, f u) = 𝔼 u ∈ S, star (f u) := by
  simp [Finset.expect]

namespace NativeMixedReductionData

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

theorem translation_negative (h δ : ℤ) {X : Type*} (S : Finset X) (n : X → ℤ)
    (k : Fin V.outputDim) (f : X → ℂ) (q : ℝ)
    (hcorr : Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u * star
      (V.eval k (fun j => correlationInput h (n u + δ) j.1))‖) :
    ∃ (a : MixedExpansionIndex V) (b : Fin (D.translation.selectedExpansion k a).count)
      (c : Fin (D.lower h δ a).count), Real.exp (-(q + 3 * P)) ≤
        ‖𝔼 u ∈ S, f u * star (D.correction h δ k a b c (n u))‖ :=
  V.mixed_translation_reduction_transfer D.translation h δ (D.lower h δ) S n k f q hcorr

theorem translation_positive (h δ : ℤ) {X : Type*} (S : Finset X) (n : X → ℤ)
    (k : Fin V.outputDim) (f : X → ℂ) (q : ℝ)
    (hcorr : Real.exp (-q) ≤ ‖𝔼 u ∈ S, f u *
      V.eval k (fun j => correlationInput h (n u + δ) j.1)‖) :
    ∃ (a : MixedExpansionIndex V) (b : Fin (D.translation.selectedExpansion k a).count)
      (c : Fin (D.lower h δ a).count), Real.exp (-(q + 3 * P)) ≤
        ‖𝔼 u ∈ S, f u * D.correction h δ k a b c (n u)‖ := by
  have hc : Real.exp (-q) ≤ ‖𝔼 u ∈ S, star (f u) * star
      (V.eval k (fun j => correlationInput h (n u + δ) j.1))‖ := by
    simpa only [← star_mul, ← star_finite_expect, norm_star, mul_comm] using hcorr
  obtain ⟨a, b, c, habc⟩ := D.translation_negative h δ S n k (fun u => star (f u)) q hc
  exact ⟨a, b, c, by simpa only [← star_mul, ← star_finite_expect, norm_star, mul_comm] using habc⟩

end NativeMixedReductionData

end Erdos3

end

section

namespace Erdos3.NativeMixedReductionData

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

theorem correction_factorization (k : Fin 4 → Fin V.outputDim) (t : D.TranslationCode k)
    (h₁ h₂ h₃ h₄ δ n : ℤ) (c : D.LowerCode t h₂ h₄ δ) (z : ℂ)
    (hrel : -h₁ + h₂ + h₃ - h₄ = 0) :
    z * star (V.eval (k 0) (fun j => correlationInput h₁ n j.1)) *
        V.eval (k 2) (fun j => correlationInput h₃ n j.1) *
        star (D.correction h₄ δ (k 3) t.fourth t.fourthTerm c.fourth n) *
        D.correction h₂ δ (k 1) t.second t.secondTerm c.second n =
      z * D.translationGlobal k t ![h₁, h₂, h₃, n, δ] *
        D.translationLower t h₂ h₄ δ c n *
        untranslatedMixedProduct V (D.translationCoordinates k t) h₁ h₂ h₃ h₄ n := by
  rw [D.translationGlobal_sample k t h₁ h₂ h₃ h₄ n δ hrel]
  have hzero : D.translationCoordinates k t 0 = k 0 := rfl
  have hone : D.translationCoordinates k t 1 =
      firstTranslationCoordinate (mixedTranslationCoordinates s) t.second := rfl
  have htwo : D.translationCoordinates k t 2 = k 2 := rfl
  have hthree : D.translationCoordinates k t 3 =
      firstTranslationCoordinate (mixedTranslationCoordinates s) t.fourth := rfl
  simp only [correction, translationLower, untranslatedMixedProduct,
    hzero, hone, htwo, hthree, star_mul]
  ring

end Erdos3.NativeMixedReductionData

end

section

namespace Erdos3.NativeMixedReductionData

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

noncomputable def translationTermExpansion (k : Fin V.outputDim) (a : MixedExpansionIndex V)
    (b : Fin (D.translation.selectedExpansion k a).count) :
    NativeIntegerExpansion (fun _ : Fin 3 => 1) s P (D.translationTerm k a b) :=
  NativeIntegerExpansion.ofTest ((D.translation.selectedExpansion k a).test b)
    ((D.translation.selectedExpansion k a).complexity b) (fun _ => rfl)

def secondInput (i : Fin 3) : ((Fin 5 → ℤ) →+ ℤ) where
  toFun x := (![x 1, x 3, x 4] : Fin 3 → ℤ) i
  map_zero' := by fin_cases i <;> rfl
  map_add' x y := by fin_cases i <;> rfl

def fourthInput (i : Fin 3) : ((Fin 5 → ℤ) →+ ℤ) where
  toFun x := (![x 1 + x 2 - x 0, x 3, x 4] : Fin 3 → ℤ) i
  map_zero' := by fin_cases i <;> rfl
  map_add' x y := by
    fin_cases i
    · change (x 1 + y 1) + (x 2 + y 2) - (x 0 + y 0) =
        (x 1 + x 2 - x 0) + (y 1 + y 2 - y 0)
      ring
    · rfl
    · rfl

def parallelogramInput (i : Fin 4) : ((Fin 5 → ℤ) →+ ℤ) where
  toFun x := (![x 0, x 1, x 2, x 3] : Fin 4 → ℤ) i
  map_zero' := by fin_cases i <;> rfl
  map_add' x y := by fin_cases i <;> rfl

noncomputable def translationGlobalExpansion (k : Fin 4 → Fin V.outputDim)
    (t : D.TranslationCode k) :
    NativeIntegerExpansion (fun _ : Fin 5 => 1) s (productNiltestBudget P + 2 * P)
      (D.translationGlobal k t) :=
  ((D.translationTermExpansion (k 1) t.second t.secondTerm).linearPullbackHom secondInput).mul
    (((D.translationTermExpansion (k 3) t.fourth t.fourthTerm).linearPullbackHom fourthInput).conjugate)
    D.budget_two

noncomputable def lowerTermExpansion (h δ : ℤ) (a : MixedExpansionIndex V)
    (c : Fin (D.lower h δ a).count) :
    NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) P
      (fun x => D.lowerTerm h δ a c (x ())) :=
  NativeIntegerExpansion.ofTest ((D.lower h δ a).test c) ((D.lower h δ a).complexity c)
    (fun _ => rfl)

noncomputable def translationLowerExpansion {k : Fin 4 → Fin V.outputDim}
    (t : D.TranslationCode k) (h₂ h₄ δ : ℤ) (c : D.LowerCode t h₂ h₄ δ) :
    NativeIntegerExpansion (fun _ : Unit => 1) (s - 1) (productNiltestBudget P + 2 * P)
      (fun x => D.translationLower t h₂ h₄ δ c (x ())) :=
  (D.lowerTermExpansion h₂ δ t.second c.second).mul
    (D.lowerTermExpansion h₄ δ t.fourth c.fourth).conjugate D.budget_two

noncomputable def parallelogramTermExpansion (k : Fin 4 → Fin V.outputDim)
    (a : D.ReductionCode k) :
    NativeIntegerExpansion (fun _ : Fin 5 => 1) s P
      (fun x => ((D.parallelogram (D.translationCoordinates k a.translations)).test a.term).eval
        ![x 0, x 1, x 2, x 3]) :=
  (NativeIntegerExpansion.ofTest
    ((D.parallelogram (D.translationCoordinates k a.translations)).test a.term)
    ((D.parallelogram (D.translationCoordinates k a.translations)).complexity a.term)
    (fun _ => rfl)).linearPullbackHom parallelogramInput

end Erdos3.NativeMixedReductionData

end

section

namespace Erdos3

def mixedErrorPairBudget (p : ℝ) : ℝ := productNiltestBudget p + 2 * p

def mixedErrorBudget (p : ℝ) : ℝ :=
  productNiltestBudget (mixedErrorPairBudget p) + 2 * mixedErrorPairBudget p

theorem le_mixedErrorPairBudget {p : ℝ} (hp : 0 ≤ p) : p ≤ mixedErrorPairBudget p := by
  have h := productNiltestBudget_geometry hp
  unfold mixedErrorPairBudget
  nlinarith only [hp, h, sq_nonneg (p + 2)]

namespace NativeMixedReductionData

variable {s : ℕ} {p P : ℝ}
  {V : NativeMultidegreeNilcharacter (fun _ : ReplicatedIndex (mixedCorrelationDegree s) => 1) p}
  (D : NativeMixedReductionData V P)

noncomputable def globalErrorExpansion (k : Fin 4 → Fin V.outputDim)
    (a : D.ReductionCode k) :
    NativeIntegerExpansion (fun _ : Fin 5 => 1) s (mixedErrorBudget P) (D.globalError k a) := by
  have hp : 0 ≤ P := le_trans (by norm_num) D.budget_two
  have hP : P ≤ mixedErrorPairBudget P := le_mixedErrorPairBudget hp
  exact (D.translationGlobalExpansion k a.translations).mul
    ((D.parallelogramTermExpansion k a).mono hP) (D.budget_two.trans hP)

end NativeMixedReductionData

theorem exists_mixed_error_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      mixedErrorPairBudget p ≤ (p + C) ^ C ∧ mixedErrorBudget p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + 2) ^ 2 + X + (X + (X ^ 2 + X + 3) ^ 2) + X ^ 2 + 4 + 2 * X
  let T := (R + 2) ^ 2 + R + (R + (R ^ 2 + R + 3) ^ 2) + R ^ 2 + 4 + 2 * R
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (R + T)
  refine ⟨C, hC, fun p hp => ?_⟩
  have hpair : 0 ≤ mixedErrorPairBudget p := hp.trans (le_mixedErrorPairBudget hp)
  have hglobal : 0 ≤ mixedErrorBudget p := by
    change 0 ≤ mixedErrorPairBudget (mixedErrorPairBudget p)
    exact hpair.trans (le_mixedErrorPairBudget hpair)
  have hb : mixedErrorPairBudget p + mixedErrorBudget p ≤ (p + C) ^ C := by
    simpa [X, R, T, mixedErrorPairBudget, mixedErrorBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbudget p hp
  constructor <;> linarith only [hpair, hglobal, hb]

end Erdos3

end

section

namespace Erdos3.NativeIntegerExpansion

noncomputable def translate {s : ℕ} {p : ℝ} {f : ℤ → ℂ}
    (E : NativeIntegerExpansion (fun _ : Unit => 1) s p (fun x => f (x ()))) (δ : ℤ) :
    NativeIntegerExpansion (fun _ : Unit => 1) s p (fun x => f (x () + δ)) := by
  simpa [integerAffineMap, add_comm] using E.affinePullback (fun (_ : Unit) (_ : Unit) => (1 : ℤ)) (fun _ => δ)

noncomputable def fourPoint {s : ℕ} {p : ℝ} (f : Fin 4 → ℤ → ℂ)
    (E : ∀ i, NativeIntegerExpansion (fun _ : Unit => 1) s p (fun x => f i (x ())))
    (hp : 2 ≤ p) (δ : ℤ) :
    NativeIntegerExpansion (fun _ : Unit => 1) s (mixedErrorBudget p)
      (fun x => fourPointProduct (f 0) (f 1) (f 2) (f 3) δ (x ())) := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  have hpair : 2 ≤ mixedErrorPairBudget p := hp.trans (le_mixedErrorPairBudget hp0)
  let E₁₂ := (E 0).conjugate.mul ((E 1).translate δ) hp
  let E₃₄ := (E 2).mul ((E 3).translate δ).conjugate hp
  simpa only [mixedErrorBudget, mixedErrorPairBudget, fourPointProduct, mul_assoc] using E₁₂.mul E₃₄ hpair

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3

open scoped BigOperators

theorem native_weight_pair_removal {I : Type} [Fintype I] [Nonempty I]
    {d : ℕ} {p : ℝ} (hp : 2 ≤ p) (A : Finset ℤ) (hA : A.Nonempty)
    (S : I → Finset ℤ) (hSA : ∀ i, S i ⊆ A)
    (weight : ℤ → ℂ) (a v : I → ℤ → ℂ)
    (E : ∀ i, NativeIntegerExpansion (fun _ : Unit => 1) d p (fun x => v i (x ())))
    (hw : ∀ x ∈ A, ‖weight x‖ ≤ 1) (ha : ∀ i x, x ∈ S i → ‖a i x‖ ≤ 1)
    (hsize : ∀ i, Real.exp (-p) ≤ (S i).card / (A.card : ℝ))
    (hcorr : ∀ i, Real.exp (-p) ≤ ‖𝔼 x ∈ S i, weight x * (a i x * v i x)‖) :
    ∃ P : Finset (I × I), P.Nonempty ∧
      Real.exp (-(8 * p + 1)) * (Fintype.card I : ℝ) ^ 2 ≤ (P.card : ℝ) ∧
      ∀ t ∈ P, (S t.1 ∩ S t.2).Nonempty ∧
        Real.exp (-(8 * p + 1)) ≤ (S t.1 ∩ S t.2).card / (A.card : ℝ) ∧
        Nonempty (NativeIntegerExpansion (fun _ : Unit => 1) d (mixedErrorPairBudget p)
          (fun x => v t.1 (x ()) * star (v t.2 (x ())))) ∧
        Real.exp (-(8 * p + 1)) ≤ ‖𝔼 x ∈ S t.1 ∩ S t.2,
          (a t.1 x * star (a t.2 x)) * (v t.1 x * star (v t.2 x))‖ := by
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  let u (i : I) (x : ℤ) := (Real.exp (-(2 * p)) : ℂ) * (a i x * v i x)
  have hu (i : I) (x : ℤ) (hx : x ∈ S i) : ‖u i x‖ ≤ 1 := by
    apply exp_scaled_norm_le_one
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul (ha i x hx) ((E i).norm_eval_le (fun _ => x))
      (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  have huc (i : I) : Real.exp (-(3 * p)) ≤ ‖𝔼 x ∈ S i, weight x * u i x‖ := by
    have heq : (𝔼 x ∈ S i, weight x * u i x) =
        (Real.exp (-(2 * p)) : ℂ) * (𝔼 x ∈ S i, weight x * (a i x * v i x)) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro x _
      dsimp only [u]
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ = Real.exp (-(2 * p)) * Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hcorr i) (Real.exp_nonneg _)
  obtain ⟨P, hP, hPsize, hpair⟩ := exists_supported_correlation_pairs A hA S hSA
    weight u (Real.exp_pos (-p)) (Real.exp_pos (-(3 * p))) hw hu hsize huc
  have hthreshold : Real.exp (-(8 * p + 1)) ≤ (Real.exp (-p) * Real.exp (-(3 * p))) ^ 2 / 2 := by
    have heq : (Real.exp (-p) * Real.exp (-(3 * p))) ^ 2 = Real.exp (-(8 * p)) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [heq]
    simpa only [show -(8 * p + 1) = -(8 * p) - 1 by ring] using exp_sub_one_le_half_exp (-(8 * p))
  refine ⟨P, hP, (mul_le_mul_of_nonneg_right hthreshold (sq_nonneg _)).trans hPsize, ?_⟩
  intro t ht
  obtain ⟨hJ, hcor, hvol⟩ := hpair t ht
  refine ⟨hJ, hthreshold.trans hvol, ⟨(E t.1).mul (E t.2).conjugate hp⟩, ?_⟩
  have hcoef : (Real.exp (-(4 * p)) : ℂ) =
      (Real.exp (-(2 * p)) : ℂ) * (Real.exp (-(2 * p)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 1
    ring_nf
  have hmean : (𝔼 x ∈ S t.1 ∩ S t.2, u t.1 x * star (u t.2 x)) =
      𝔼 x ∈ S t.1 ∩ S t.2, ((Real.exp (-(4 * p)) : ℂ) * (a t.1 x * star (a t.2 x))) *
        (v t.1 x * star (v t.2 x)) := by
    apply Finset.expect_congr rfl
    intro x _
    simp only [u, star_mul, Complex.star_def, Complex.conj_ofReal, hcoef]
    ring
  have hc := hthreshold.trans hcor
  rw [hmean] at hc
  exact finite_remove_normalization (S t.1 ∩ S t.2)
    (fun x => a t.1 x * star (a t.2 x)) (fun x => v t.1 x * star (v t.2 x))
    (by linarith : 0 ≤ 4 * p) hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.SquareModeGradedFrequency
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i}))

local notation "ωW" => (fun a : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val a))
local notation "bW" => F.squareFiltration.quotientTop.associatedGradedBasis
  (F.reducedSquareBasis e ω hF) ωW (F.reducedSquareBasis_layers e ω hF)
local notation "δ" => F.reducedSquareGradedDifference e ω hF

theorem fullFastGradedRelative_top_frequency (hs : 1 ≤ s)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bW ωW W.toSubmodule)
    (ξ : F.squareFiltration.quotientTop.AssociatedGraded →ₗ[ℚ] ℚ)
    (η : F.AssociatedGraded →ₗ[ℚ] ℚ)
    (hrestriction : ∀ x : F.layer (s + 1),
      ξ (F.reducedSquareGradedRelativePiece s hs x) = η (F.associatedGradedPieceMap (s + 1) x))
    (hξ : ∀ y ∈ W, basisGradeProjection bW ωW s y = y → ξ y = 0) :
    ∀ x ∈ F.fullFastGradedRelative e ω hF W,
      basisGradeProjection (F.associatedGradedBasis e ω hF) ω (s + 1) x = x → η x = 0 := by
  rintro x ⟨y, hy, rfl⟩ hpure
  let ys := basisGradeProjection bW ωW s y
  have hys : ys ∈ F.fastGradedRelativeKernel W :=
    F.fastGradedRelativeKernel_graded e ω hF W hW s y hy
  have hysPure : basisGradeProjection bW ωW s ys = ys :=
    basisCoordinateProjection_idempotent bW {i | ωW i = s} y
  have hδ : δ ys = δ y := (F.reducedSquareGradedDifference_gradeProjection e ω hF s y).trans hpure
  obtain ⟨z, hz⟩ := F.exists_reducedSquareGradedRelativePiece_of_pure_kernel e ω hF
    s hs le_rfl ys hysPure hys.2
  calc
    η (δ y) = η (δ ys) := congrArg η hδ.symm
    _ = η (δ (F.reducedSquareGradedRelativePiece s hs z)) :=
      congrArg (fun u => η (δ u)) hz.symm
    _ = η (F.associatedGradedPieceMap (s + 1) z) :=
      congrArg η (F.reducedSquareGradedDifference_relativePiece e ω hF s hs z)
    _ = ξ (F.reducedSquareGradedRelativePiece s hs z) := (hrestriction z).symm
    _ = ξ ys := congrArg ξ hz
    _ = 0 := hξ ys hys.1 hysPure

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

local notation "bq" => F.reducedSquareBasis b ω hF
local notation "ωq" => (fun i : ReducedSquareBasisIndex s ω => squareBasisWeight ω (Subtype.val i))
local notation "hq" => F.reducedSquareBasis_layers b ω hF
local notation "bG" => F.squareFiltration.quotientTop.associatedGradedBasis bq ωq hq

theorem square_gradedFrequency_restriction (hs : 1 ≤ s)
    (η : L →ₗ[ℚ] ℚ)
    (ξ : (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ)
    (hrestriction : ∀ x : F.layer (s + 1),
      ξ (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))
        (F.squareRelativeLayer s hs x).val) = η x)
    (x : F.layer (s + 1)) :
    F.squareFiltration.quotientTop.gradedFrequency bq ωq hq ξ
        (F.reducedSquareGradedRelativePiece s hs x) =
      F.gradedFrequency b ω hF η (F.associatedGradedPieceMap (s + 1) x) := by
  change F.squareFiltration.quotientTop.gradedFrequency bq ωq hq ξ
    (F.squareFiltration.quotientTopGradedMap
      (F.squareFiltration.associatedGradedPieceMap s (F.squareRelativeLayer s hs x))) = _
  rw [F.squareFiltration.quotientTopGradedMap_piece,
    F.squareFiltration.quotientTop.gradedFrequency_top_piece,
    F.gradedFrequency_top_piece]
  exact hrestriction x

theorem square_mode_fullFast_top_frequency (hs : 1 ≤ s)
    (η : L →ₗ[ℚ] ℚ)
    (ξ : (F.squareLieSubalgebra ⧸ F.squareFiltration.layerIdeal (s + 1)) →ₗ[ℚ] ℚ)
    (hrestriction : ∀ x : F.layer (s + 1),
      ξ (lieQuotientMap (F.squareFiltration.layerIdeal (s + 1))
        (F.squareRelativeLayer s hs x).val) = η x)
    (W : LieSubalgebra ℚ F.squareFiltration.quotientTop.AssociatedGraded)
    (hW : BasisGradedSubmodule bG ωq W.toSubmodule)
    (hξ : ∀ y ∈ W, basisGradeProjection bG ωq s y = y →
      F.squareFiltration.quotientTop.gradedFrequency bq ωq hq ξ y = 0) :
    ∀ x ∈ F.fullFastGradedRelative b ω hF W,
      basisGradeProjection (F.associatedGradedBasis b ω hF) ω (s + 1) x = x →
        F.gradedFrequency b ω hF η x = 0 := by
  exact F.fullFastGradedRelative_top_frequency b ω hF hs W hW
    (F.squareFiltration.quotientTop.gradedFrequency bq ωq hq ξ)
    (F.gradedFrequency b ω hF η)
    (F.square_gradedFrequency_restriction b ω hF hs η ξ hrestriction) hξ

end Erdos3.NilpotentLieFiltration

end

end OAI
end

