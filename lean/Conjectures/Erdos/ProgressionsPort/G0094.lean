import Conjectures.Erdos.ProgressionsPort.G0090

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CoveredQuotientCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L M I : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Fintype I] {s t d e : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M t e}
  {T : Subgroup E.RealGroup} {p : ℝ} (V : E.UnitVerticalObservable T I p)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : D.lattice ≤ E.lattice.comap (mapOfSteps
    (hL := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
  (S : Subgroup D.RealGroup)
  (hS : S ≤ T.comap (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
  (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
  (hentries : ∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p)

noncomputable def controlledPullback :
    D.UnitVerticalObservable S I (p + (p + 3) ^ 2 + (p + 2) ^ 4) :=
  V.pullback φ hφ S hS ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩
    (D.nativeSpaceMap_lipschitz E φ hφ hp hD hE hentries)
    (by
      change (V.lipBound : ℝ) * Real.exp ((p + 3) ^ 2) ≤ _
      calc
        _ ≤ Real.exp p * Real.exp ((p + 3) ^ 2) :=
          mul_le_mul_of_nonneg_right V.lip_bound (Real.exp_pos _).le
        _ = Real.exp (p + (p + 3) ^ 2) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
    (by
      intro i
      exact (rational_functional_value_logHeight E.basis V.frequency hp
        (by simpa only [Fintype.card_fin] using hE.1) V.height (φ (D.basis i))
        (fun j => hentries j i)).trans
          (le_add_of_nonneg_left (add_nonneg hp (sq_nonneg (p + 3)))))

theorem controlledPullback_frequency :
    (V.controlledPullback φ hφ S hS hp hD hE hentries).frequency =
      V.frequency.comp φ.toLinearMap := rfl

theorem controlledPullback_observable_mk (i : I) (x : D.RealGroup) :
    (V.controlledPullback φ hφ S hS hp hD hE hentries).observable i (QuotientGroup.mk x) =
      V.observable i (QuotientGroup.mk
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := E.filtration.lowerCentralSeries_eq_bot) φ x)) := rfl

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup

theorem exists_native_free_evaluation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X L : Type*) [Fintype X] [LieRing L] [LieAlgebra ℚ L]
      (r d : ℕ) (hr : r ≤ s) (D : RationalFilteredNilmanifold L s d)
      (R : D.DegreeRankStructure r) (w : X → ℕ) (hw : ∀ x, 0 < w x)
      (f : X → L) (hf : ∀ x, f x ∈ R.filtration.layer (w x) 0)
      (p : ℝ), 0 ≤ p → (Fintype.card X : ℝ) ≤ p → R.ComplexityLE p →
      (∀ x i, rationalLogHeight (D.basis.repr (f x) i) ≤ p) →
      ∃ E : RationalFilteredNilmanifold (FreeDegreeRankLieAlgebra X s r w hw) s
          (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw)),
        ∃ Q : E.DegreeRankStructure r,
          Q.filtration = FreeDegreeRankLieAlgebra.filtration X s r w hw hr ∧
          Q.ComplexityLE ((p + C) ^ C) ∧ IsCentralLieBasis E.basis ∧
          Nonempty (FreeCoordinateFrame E.basis ((p + C) ^ C)) ∧
          (∀ i j, rationalLogHeight (D.basis.repr
            (FreeDegreeRankLieAlgebra.lift R.filtration w hw f hf (E.basis j)) i) ≤ (p + C) ^ C) ∧
          E.lattice ≤ D.lattice.comap (mapOfSteps
            (hL := E.filtration.lowerCentralSeries_eq_bot) (hM := D.filtration.lowerCentralSeries_eq_bot)
            (FreeDegreeRankLieAlgebra.lift R.filtration w hw f hf)) := by
  obtain ⟨a, _, hfree⟩ := exists_free_degree_rank_nilmanifold s
  obtain ⟨c, _, hcover⟩ := RationalFilteredNilmanifold.exists_native_source_cover
  let B₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let Q₀ := Polynomial.X + B₀
  let V₀ := ((Q₀ + 3) ^ (6 * s + 2) + Q₀ + 2) ^ 4
  let P₀ := Q₀ + V₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P₀ + (P₀ + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro X L _ _ _ r d hr D R w hw f hf p hp hX hR hfH
  let B := (p + a) ^ a
  let q := p + B
  let v := ((q + 3) ^ (6 * s + 2) + q + 2) ^ 4
  let P := q + v
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hpq : p ≤ q := le_add_of_nonneg_right hB
  have hBq : B ≤ q := le_add_of_nonneg_left hp
  have hq : 0 ≤ q := hp.trans hpq
  have hqP : q ≤ P := le_add_of_nonneg_right (by dsimp only [v]; positivity)
  have hvP : v ≤ P := le_add_of_nonneg_left hq
  have hP : 0 ≤ P := hq.trans hqP
  have hsum : P + (P + c) ^ c ≤ (p + C) ^ C := by
    simpa [B₀, Q₀, V₀, P₀, B, q, v, P, Polynomial.eval₂_pow] using hbudget p hp
  have hPC : P ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (P + c) ^ c)).trans hsum
  have hcoverC : (P + c) ^ c ≤ (p + C) ^ C := (le_add_of_nonneg_left hP).trans hsum
  have hBC : B ≤ (p + C) ^ C := hBq.trans (hqP.trans hPC)
  obtain ⟨E₀, Q, hQ, hQcomplex, hcentral, _, _, htree, e, he, hdim, S, hS, hSH⟩ :=
    hfree X r hr w hw 1 (by decide) p hp hX
      (by simpa only [Nat.cast_one, Real.exp_zero] using Real.exp_le_exp.mpr hp)
  let φ := FreeDegreeRankLieAlgebra.lift R.filtration w hw f hf
  have hφ (i j) : rationalLogHeight (D.basis.repr (φ (E₀.basis j)) i) ≤ v := by
    have h := FreeDegreeRankLieAlgebra.lift_basis_matrix_logHeight R.filtration w hw f hf e he
      E₀.basis D.basis S hS hq (hdim.trans hBq)
      (by simpa only [Fintype.card_fin] using hR.1.1.trans hpq)
      (fun i j => (hSH i j).trans hBq)
      (fun i j k => (hR.1.2.2.1 i j k).trans hpq)
      (fun x i => (hfH x i).trans hpq) i j
    rw [LinearMap.toMatrix_apply] at h
    exact h
  obtain ⟨Λ, _, _, _, _, _, N, hN, hin, hout, hgeom, hmap⟩ :=
    hcover E₀ D φ hP (hQcomplex.1.mono E₀ (hBq.trans hqP))
      (hR.1.mono D (hpq.trans hqP)) (fun i j => (hφ i j).trans hvP)
  refine ⟨E₀.withLattice Λ N hN hin hout, Q.withLattice Λ N hN hin hout, hQ, ?_,
    hcentral, ⟨{
      tree_height := fun x hx i => (htree x hx i).trans hBC
      sourceBasis := e
      sourceBasis_trees := he
      sourceDimension := hdim.trans hBC
      sectionMatrix := S
      section_right_inverse := hS
      section_height := fun i j => (hSH i j).trans hBC
    }⟩, fun i j => (hφ i j).trans (hvP.trans hPC), hmap⟩
  exact Q.withLattice_complexity Λ N hN hin hout hQcomplex hBC
    (hgeom.mono _ hcoverC)

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_native_free_unit_observable (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (X L I : Type*) [Fintype X] [Fintype I]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (r d : ℕ) (hr : r ≤ s) (D : RationalFilteredNilmanifold L s d)
      (R : D.DegreeRankStructure r) (w : X → ℕ) (hw : ∀ x, 0 < w x)
      (f : X → L) (hf : ∀ x, f x ∈ R.filtration.layer (w x) 0)
      (p : ℝ), 0 ≤ p → (Fintype.card X : ℝ) ≤ p → R.ComplexityLE p →
      (∀ x i, rationalLogHeight (D.basis.repr (f x) i) ≤ p) →
      ∀ U : D.UnitVerticalObservable (R.realSubgroup s r) I p,
      let φ := FreeDegreeRankLieAlgebra.lift R.filtration w hw f hf
      ∃ E : RationalFilteredNilmanifold (FreeDegreeRankLieAlgebra X s r w hw) s
          (finrank ℚ (FreeDegreeRankLieAlgebra X s r w hw)),
        ∃ Q : E.DegreeRankStructure r,
          Q.filtration = FreeDegreeRankLieAlgebra.filtration X s r w hw hr ∧
          Q.ComplexityLE ((p + C) ^ C) ∧ IsCentralLieBasis E.basis ∧
          Nonempty (FreeCoordinateFrame E.basis ((p + C) ^ C)) ∧
          (∀ i j, rationalLogHeight (D.basis.repr (φ (E.basis j)) i) ≤ (p + C) ^ C) ∧
          E.lattice ≤ D.lattice.comap (mapOfSteps
            (hL := E.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot) φ) ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] FreeDegreeRankLieAlgebra X s r w hw)
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] FreeDegreeRankLieAlgebra X s r w hw) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 E.basis
           ∃ V : E.UnitVerticalObservable (Q.realSubgroup s r) I ((p + C) ^ C),
             V.frequency = U.frequency.comp φ.toLinearMap ∧
             ∀ i x, V.observable i (QuotientGroup.mk x) =
               U.observable i (QuotientGroup.mk (realificationMap
                 (hnil := E.filtration.lowerCentralSeries_eq_bot)
                 (hM := D.filtration.lowerCentralSeries_eq_bot) φ x))) := by
  obtain ⟨a, _, hfree⟩ := exists_native_free_evaluation s
  let A₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let T₀ := Polynomial.X + A₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (A₀ + (T₀ + (T₀ + 3) ^ 2 + (T₀ + 2) ^ 4))
  refine ⟨C, hC, ?_⟩
  intro X L I _ _ _ _ _ _ _ _ r d hr D R w hw f hf p hp hX hR hfH U φ
  let A := (p + a) ^ a
  let t := p + A
  let q := t + (t + 3) ^ 2 + (t + 2) ^ 4
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hpt : p ≤ t := le_add_of_nonneg_right hA
  have hAt : A ≤ t := le_add_of_nonneg_left hp
  have ht : 0 ≤ t := hp.trans hpt
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hcost : A + q ≤ (p + C) ^ C := by
    simpa [A₀, T₀, A, t, q, Polynomial.eval₂_pow] using hbudget p hp
  have hAC : A ≤ (p + C) ^ C := (le_add_of_nonneg_right hq).trans hcost
  have hqC : q ≤ (p + C) ^ C := (le_add_of_nonneg_left hA).trans hcost
  obtain ⟨E, Q, hQ, hcomplex, hcentral, ⟨frame⟩, hmatrix, hlattice⟩ :=
    hfree X L r d hr D R w hw f hf p hp hX hR hfH
  let := moduleTopology ℝ (ℝ ⊗[ℚ] FreeDegreeRankLieAlgebra X s r w hw)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] FreeDegreeRankLieAlgebra X s r w hw) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  have hlayer (i j : ℕ) :
      (Q.filtration.layer i j).map φ.toLinearMap ≤ R.filtration.layer i j := by
    rintro y ⟨x, hx, rfl⟩
    rw [hQ] at hx
    exact FreeDegreeRankLieAlgebra.lift_mem_layer R.filtration w hw f hf hr hx
  have htop : Q.realSubgroup s r ≤ (R.realSubgroup s r).comap
      (realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) φ) := by
    intro z hz
    change realificationLieHom φ z.coord ∈ (R.filtration.layer s r).baseChange ℝ
    have hz' : z.coord ∈ (Q.filtration.layer s r).baseChange ℝ := hz
    have h := Submodule.baseChange_mono ℝ (hlayer s r)
    rw [realification_map] at h
    exact h ⟨z.coord, hz', rfl⟩
  let V := (U.mono hpt).controlledPullback φ hlattice (Q.realSubgroup s r) htop ht
    (hcomplex.1.mono E hAt) (hR.1.mono D hpt) (fun i j => (hmatrix i j).trans hAt)
  refine ⟨E, Q, hQ, hcomplex.mono Q hAC, hcentral,
    ⟨frame.mono hAC⟩, (fun i j => (hmatrix i j).trans hAC), hlattice, ?_⟩
  exact ⟨V.mono hqC, rfl, fun i x => rfl⟩

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

variable {L M I J : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Fintype I] [Fintype J] {s t d e : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M t e}
  {T : Subgroup D.RealGroup} {S : Subgroup E.RealGroup} {p : ℝ}
  (V : D.UnitVerticalObservable T I p) (U : E.UnitVerticalObservable S J p)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : D.lattice ≤ E.lattice.comap (mapOfSteps
    (hL := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot) φ))

noncomputable def mapDifferenceObservable (a : I × J) (x : D.Space) : ℂ :=
  V.observable a.1 x * star (U.observable a.2 (D.nativeSpaceMap E φ hφ x))

theorem mapDifferenceObservable_reconstruct (i : I) (x : D.Space) :
    ∑ j, mapDifferenceObservable V U φ hφ (i, j) x *
      U.observable j (D.nativeSpaceMap E φ hφ x) = V.observable i x := by
  exact (complex_unit_vector_resolution (fun j => U.observable j (D.nativeSpaceMap E φ hφ x))
    (U.unit _) (V.observable i x)).symm

theorem exists_uniform_lower_rank_map_difference (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M I J σ : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] [Fintype I] [Fintype J]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      {r d e : ℕ} (D : RationalFilteredNilmanifold L s d)
      (E : RationalFilteredNilmanifold M s e)
      (R : D.DegreeRankStructure (r + 1)) (S : E.DegreeRankStructure (r + 1))
      (φ : L →ₗ⁅ℚ⁆ M)
      (hφ : D.lattice ≤ E.lattice.comap (mapOfSteps
        (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ))
      {p : ℝ} (V : D.UnitVerticalObservable (R.realSubgroup s (r + 1)) I p)
      (U : E.UnitVerticalObservable (S.realSubgroup s (r + 1)) J p),
      0 ≤ p → R.ComplexityLE p → S.ComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      (∀ x ∈ R.filtration.layer s (r + 1), φ x ∈ S.filtration.layer s (r + 1)) →
      (∀ x ∈ R.filtration.layer s (r + 1), V.frequency x = U.frequency (φ x)) →
      ∀ w : σ → ℕ,
        HasUniformLowerRankUnitFamily D R (mapDifferenceObservable V U φ hφ) w ((p + C) ^ C) := by
  obtain ⟨a, _, hdescent⟩ := UnitVerticalObservable.exists_uniform_lower_rank_difference_family s
  let X : Polynomial ℕ := Polynomial.X
  let P := X + (X + 3) ^ 2 + (X + 2) ^ 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((P + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L M I J σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r d e D E R S φ hφ p V U hp hR hS hentries htop hfreq w
  let q := p + (p + 3) ^ 2 + (p + 2) ^ 4
  have hpq : p ≤ q := by
    dsimp only [q]
    linarith [sq_nonneg (p + 3), show 0 ≤ (p + 2) ^ 4 from by positivity]
  have hq : 0 ≤ q := hp.trans hpq
  have hb : (q + a) ^ a ≤ (p + C) ^ C := by
    simpa [P, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hreal : R.realSubgroup s (r + 1) ≤ (S.realSubgroup s (r + 1)).comap
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := E.filtration.lowerCentralSeries_eq_bot) φ) := by
    intro z hz
    change realificationLieHom φ z.coord ∈ (S.filtration.layer s (r + 1)).baseChange ℝ
    have hmap : (R.filtration.layer s (r + 1)).map φ.toLinearMap ≤
        S.filtration.layer s (r + 1) := by
      rintro y ⟨x, hx, rfl⟩
      exact htop x hx
    have h := Submodule.baseChange_mono ℝ hmap
    rw [realification_map] at h
    exact h ⟨z.coord, hz, rfl⟩
  let U' := U.controlledPullback φ hφ (R.realSubgroup s (r + 1)) hreal hp hR.1 hS.1 hentries
  have heq : ∀ x ∈ R.filtration.layer s (r + 1), (V.mono hpq).frequency x = U'.frequency x := hfreq
  have h := hdescent D R (V.mono hpq) U' hq (hR.mono R hpq) heq w
  exact h.mono hb

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

variable {L M I J X : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Fintype I] [Fintype J] {s t d e : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M t e}
  {T : Subgroup D.RealGroup} {S : Subgroup E.RealGroup} {p : ℝ}
  (V : D.UnitVerticalObservable T I p) (U : E.UnitVerticalObservable S J p)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : D.lattice ≤ E.lattice.comap (mapOfSteps
    (hL := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot) φ))

theorem exists_quotient_comparison_correlation (A : Finset X) (f : X → ℂ)
    (g : X → D.Space) (i : I) {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B)
    (hcard : (Fintype.card J : ℝ) ≤ B)
    (hcorr : ρ ≤ ‖𝔼 x ∈ A, f x * star (V.observable i (g x))‖) :
    ∃ j, ρ / B ≤ ‖𝔼 x ∈ A,
      f x * star (U.observable j (D.nativeSpaceMap E φ hφ (g x))) *
        star (mapDifferenceObservable V U φ hφ (i, j) (g x))‖ := by
  classical
  let P (j : J) (x : X) := star (U.observable j (D.nativeSpaceMap E φ hφ (g x)))
  let ψ (j : J) (_ : Unit) (x : X) := star (mapDifferenceObservable V U φ hφ (i, j) (g x))
  have hunit (x : X) (_hx : x ∈ A) : ∑ j, ‖P j x‖ ^ 2 = 1 := by
    simpa only [P, norm_star] using U.unit (D.nativeSpaceMap E φ hφ (g x))
  have hexp (j : J) (x : X) (_hx : x ∈ A) :
      star (V.observable i (g x)) * star (P j x) = ∑ a : Unit, (1 : ℂ) * ψ j a x := by
    simp only [P, ψ, mapDifferenceObservable, star_star, star_mul,
      one_mul, Fintype.sum_unique]
    ring
  obtain ⟨j, a, h⟩ := exists_unit_expansion_correlation A f
    (fun x => star (V.observable i (g x))) P (fun (_ : J) (_ : Unit) => (1 : ℂ)) ψ
    hunit hexp hρ hB (by norm_num : (0 : ℝ) < 1) hcard (fun _ => by simp) hcorr
  exact ⟨j, by simpa only [mul_one, P, ψ] using h⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {L M A I J : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Fintype I] [Fintype J] {s t d e N degree : ℕ} [NeZero N]
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
  {D : RationalFilteredNilmanifold L s d} {E : RationalFilteredNilmanifold M t e}
  {T : Subgroup D.RealGroup} {S : Subgroup E.RealGroup} {p q : ℝ}
  (V : D.UnitVerticalObservable T I q) (U : E.UnitVerticalObservable S J q)
  (φ : L →ₗ⁅ℚ⁆ M)
  (hφ : D.lattice ≤ E.lattice.comap (mapOfSteps
    (hL := D.filtration.lowerCentralSeries_eq_bot) (hM := E.filtration.lowerCentralSeries_eq_bot) φ))

theorem exists_native_quotient_comparison_correlation (f : A → ZMod N → ℂ)
    (g : ZMod N → D.Space) (hq : 0 ≤ q) (hcard : (Fintype.card J : ℝ) ≤ Real.exp q)
    (W : NativeVectorCorrelation degree N p
      (fun ai : A × I => fun x => f ai.1 x * star (V.observable ai.2 (g x)))) :
    Nonempty (NativeVectorCorrelation degree N (p + q)
      (fun aij : A × (I × J) => fun x =>
        f aij.1 x * star (U.observable aij.2.2 (D.nativeSpaceMap E φ hφ (g x))) *
          star (mapDifferenceObservable V U φ hφ aij.2 (g x)))) := by
  have hcorr : Real.exp (-p) ≤ ‖𝔼 x ∈ (Finset.univ : Finset (ZMod N)),
      (f W.coordinate.1 x * star (W.test.evalCyclic N (fun _ => x))) *
        star (V.observable W.coordinate.2 (g x))‖ := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using W.correlation
  obtain ⟨j, hj⟩ := exists_quotient_comparison_correlation V U φ hφ Finset.univ
    (fun x => f W.coordinate.1 x * star (W.test.evalCyclic N (fun _ => x)))
    g W.coordinate.2 (Real.exp_pos (-p)) (Real.exp_pos q) hcard hcorr
  have hfrac : Real.exp (-p) / Real.exp q = Real.exp (-(p + q)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hfrac] at hj
  exact ⟨{
    L := W.L
    dim := W.dim
    model := W.model
    test := W.test
    complexity := W.complexity.mono (le_add_of_nonneg_right hq)
    coordinate := (W.coordinate.1, W.coordinate.2, j)
    correlation := by simpa only [mul_assoc, mul_left_comm, mul_comm] using hj
  }⟩

omit [LieRing M] [LieAlgebra ℚ M] [Fintype J]
  [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] in
theorem UnitVerticalObservable.onSublattice_native_correlation {r : ℕ}
    (R : D.DegreeRankStructure r) (V : D.UnitVerticalObservable (R.realSubgroup s r) I q)
    (Λ : Subgroup D.filtration.Group) (hΛ : Λ ≤ D.lattice)
    (m : ℕ) (hm : 0 < m)
    (hin : scaledIntegerGrid m ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid m)
    (f : A → ZMod N → ℂ) (g : ZMod N → D.RealGroup)
    (W : NativeVectorCorrelation degree N p
      (fun ai : A × I => fun x => f ai.1 x * star (V.observable ai.2 (QuotientGroup.mk (g x))))) :
    Nonempty (NativeVectorCorrelation degree N p
      (fun ai : A × I => fun x => f ai.1 x *
        star ((V.onSublattice R Λ hΛ m hm hin hout).observable ai.2 (QuotientGroup.mk (g x))))) :=
  ⟨W⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSubspaceFreeModel
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct BigOperators NNReal

theorem realify_pairDifferenceFunctional {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (η : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] (Fin 2 → L)) :
    realifyFunctional (pairDifferenceFunctional η) x =
      realifyFunctional η (realificationLieHom (liePiEval (0 : Fin 2)) x) -
        realifyFunctional η (realificationLieHom (liePiEval (1 : Fin 2)) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [realifyFunctional_tmul, pairDifferenceFunctional_apply,
      realificationLieHom_tmul, liePiEval_apply, Rat.cast_sub, mul_sub]
  | add x y hx hy => simp only [map_add, hx, hy]; ring

theorem pairDifferenceFunctional_eq_piFrequency {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (η : L →ₗ[ℚ] ℚ) :
    pairDifferenceFunctional η = piFrequency (fun i : Fin 2 => if i = 0 then η else -η) := by
  ext x
  simp [piFrequency_apply, Fin.sum_univ_two, pairDifferenceFunctional_apply, sub_eq_add_neg]

namespace RationalFilteredNilmanifold.UnitVerticalObservable

variable {L I : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype I] {s r d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (Fin 2 → L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 2 → L))] [T2Space (ℝ ⊗[ℚ] (Fin 2 → L))]
  {D : RationalFilteredNilmanifold L s d} (T : D.DegreeRankStructure r) {p : ℝ}
  (V : D.UnitVerticalObservable (T.realSubgroup s r) I p)

noncomputable def pairedObservable (a : I × I) (x : (pi (fun _ : Fin 2 => D)).Space) : ℂ :=
  V.observable a.1 (productProjection (fun _ : Fin 2 => D) 0 x) *
    star (V.observable a.2 (productProjection (fun _ : Fin 2 => D) 1 x))

omit [TopologicalSpace (ℝ ⊗[ℚ] (Fin 2 → L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 2 → L))] [T2Space (ℝ ⊗[ℚ] (Fin 2 → L))] in
theorem pairedObservable_unit (x : (pi (fun _ : Fin 2 => D)).Space) :
    ∑ a, ‖V.pairedObservable T a x‖ ^ 2 = 1 := by
  simp only [pairedObservable, norm_mul, norm_star, mul_pow, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, V.unit, mul_one]

omit [TopologicalSpace (ℝ ⊗[ℚ] (Fin 2 → L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 2 → L))] [T2Space (ℝ ⊗[ℚ] (Fin 2 → L))] in
theorem pairedObservable_norm (a : I × I) (x : (pi (fun _ : Fin 2 => D)).Space) :
    ‖V.pairedObservable T a x‖ ≤ 1 := by
  simpa only [pairedObservable, norm_mul, norm_star, mul_one] using
    mul_le_mul (V.norm a.1 _) (V.norm a.2 _) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem pairedObservable_lipschitz (a : I × I) :
    letI := (pi (fun _ : Fin 2 => D)).metricSpace
    LipschitzWith
      (2 * (V.lipBound * coordinateLipschitzBound d (Fintype.card (Σ _ : Fin 2, Fin d)) 1))
      (V.pairedObservable T a) := by
  let := D.metricSpace
  let := (pi (fun _ : Fin 2 => D)).metricSpace
  have h₀ := (V.lipschitz a.1).comp (productProjection_lipschitz (fun _ : Fin 2 => D) 0)
  have h₁ := (V.lipschitz a.2).comp (productProjection_lipschitz (fun _ : Fin 2 => D) 1)
  change LipschitzWith _ (fun x : (pi (fun _ : Fin 2 => D)).Space =>
    V.observable a.1 (productProjection (fun _ : Fin 2 => D) 0 x) *
      star (V.observable a.2 (productProjection (fun _ : Fin 2 => D) 1 x)))
  exact (lipschitz_mul_star_of_bounds
    (fun x : (pi (fun _ : Fin 2 => D)).Space => V.observable a.1 (productProjection (fun _ : Fin 2 => D) 0 x))
    (fun x : (pi (fun _ : Fin 2 => D)).Space => V.observable a.2 (productProjection (fun _ : Fin 2 => D) 1 x))
    (Bf := 1) (Bg := 1) h₀ h₁ (fun x => V.norm a.1 _) (fun x => V.norm a.2 _)).weaken
      (by simp only [one_mul, two_mul, le_refl])

omit [TopologicalSpace (ℝ ⊗[ℚ] (Fin 2 → L))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (Fin 2 → L))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (Fin 2 → L))] [T2Space (ℝ ⊗[ℚ] (Fin 2 → L))] in
theorem pairedObservable_vertical (a : I × I) (z : (pi (fun _ : Fin 2 => D)).RealGroup)
    (hz : z ∈ (piRank (fun _ : Fin 2 => D) (fun _ => T)).realSubgroup s r)
    (x : (pi (fun _ : Fin 2 => D)).Space) :
    V.pairedObservable T a (z • x) =
      CircleFourier.character
        ((realifyFunctional (pairDifferenceFunctional V.frequency) z.coord : ℝ) : CircleFourier.Circle) *
        V.pairedObservable T a x := by
  simp only [pairedObservable, productProjection_smul]
  rw [V.vertical a.1 _ (productProjectionHom_mem_rank (fun _ : Fin 2 => D)
    (fun _ => T) 0 s r z hz), V.vertical a.2 _
    (productProjectionHom_mem_rank (fun _ : Fin 2 => D) (fun _ => T) 1 s r z hz)]
  rw [star_mul, realify_pairDifferenceFunctional, AddCircle.coe_sub,
    sub_eq_add_neg, CircleFourier.character_add, CircleFourier.character_neg]
  simp only [productProjectionHom, NilpotentLieBCHGroup.realificationMap_coord]
  ring

noncomputable def paired (hp : 2 ≤ p) (hD : D.GeometryComplexityLE p) :
    (pi (fun _ : Fin 2 => D)).UnitVerticalObservable
      ((piRank (fun _ : Fin 2 => D) (fun _ => T)).realSubgroup s r) (I × I)
      (p + (p ^ 2 + p + 3) ^ 2 + 2) where
  observable := V.pairedObservable T
  unit := V.pairedObservable_unit T
  norm := V.pairedObservable_norm T
  lipBound := 2 * (V.lipBound * coordinateLipschitzBound d (Fintype.card (Σ _ : Fin 2, Fin d)) 1)
  lip_bound := by
    have hp₀ : 0 ≤ p := by linarith
    have hproj := productProjection_lipschitz_bound (fun _ : Fin 2 => D) hp₀
      (by simpa using hp) (fun _ => hD) 0
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    calc
      _ ≤ Real.exp 2 * (Real.exp p * Real.exp ((p ^ 2 + p + 3) ^ 2)) :=
        mul_le_mul (by linarith [Real.add_one_le_exp (2 : ℝ)])
          (mul_le_mul V.lip_bound hproj (by positivity) (Real.exp_pos _).le)
          (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  lipschitz := V.pairedObservable_lipschitz T
  frequency := pairDifferenceFunctional V.frequency
  height i := by
    have hsmall : p ≤ p + (p ^ 2 + p + 3) ^ 2 + 2 := by nlinarith [sq_nonneg (p ^ 2 + p + 3)]
    apply le_trans _ hsmall
    rw [pairDifferenceFunctional_eq_piFrequency]
    apply piFrequency_logHeight
    intro j k
    split_ifs
    · exact V.height k
    · simpa [rationalLogHeight] using V.height k
  vertical := V.pairedObservable_vertical T
  integral z hz hL := by
    have hmem (i : Fin 2) : productProjectionHom (fun _ : Fin 2 => D) i z ∈ D.realLattice :=
      NilpotentLieBCHGroup.realificationMap_subgroup (liePiEval i) _ _
        (productProjection_lattice (fun _ : Fin 2 => D) i) hL
    obtain ⟨m, hm⟩ := V.integral _
      (productProjectionHom_mem_rank (fun _ : Fin 2 => D) (fun _ => T) 0 s r z hz) (hmem 0)
    obtain ⟨n, hn⟩ := V.integral _
      (productProjectionHom_mem_rank (fun _ : Fin 2 => D) (fun _ => T) 1 s r z hz) (hmem 1)
    refine ⟨m - n, ?_⟩
    rw [realify_pairDifferenceFunctional]
    change realifyFunctional V.frequency (productProjectionHom (fun _ : Fin 2 => D) 0 z).coord -
      realifyFunctional V.frequency (productProjectionHom (fun _ : Fin 2 => D) 1 z).coord = _
    rw [hm, hn, Int.cast_sub]

end RationalFilteredNilmanifold.UnitVerticalObservable
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

variable {V W : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] {s : ℕ}

theorem map_positiveUnivariate (f : V →ₗ[ℚ] W) (v : Fin s → V) :
    map f (positiveUnivariate v) = positiveUnivariate (fun d => f (v d)) := by
  simp only [positiveUnivariate, map_sum, map_monomial]

theorem positiveUnivariate_reconstruct (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ : Unit => 1) s p) (hzero : coefficients p 0 = 0) :
    positiveUnivariate (fun d : Fin s => coefficients p (Finsupp.single () (d.val + 1))) = p := by
  apply coefficients.injective
  ext α
  have hα : Finsupp.single () (α ()) = α := by
    apply Finsupp.ext
    intro u
    cases u
    simp
  have hweight : Finsupp.weight (fun _ : Unit => 1) α = α () := by
    rw [← hα]
    simp [Finsupp.weight_single]
  by_cases h0 : α () = 0
  · have hz : α = 0 := by simpa only [h0, Finsupp.single_zero] using hα.symm
    rw [hz, positiveUnivariate_zero, hzero]
  · by_cases hle : α () ≤ s
    · let d : Fin s := ⟨α () - 1, by omega⟩
      have hd : d.val + 1 = α () := by dsimp only [d]; omega
      have he : Finsupp.single () (d.val + 1) = α := by rw [hd]; exact hα
      rw [← he, positiveUnivariate_coefficient]
    · have hhigh : s < Finsupp.weight (fun _ : Unit => 1) α := by rw [hweight]; omega
      rw [hp α hhigh]
      apply positiveUnivariate_coefficient_eq_zero
      intro d he
      have hv := congrArg (fun β : Unit →₀ ℕ => β ()) he
      simp only [Finsupp.single_eq_same] at hv
      omega

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

theorem exists_positiveUnivariate_orbit_lift
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M s)
    (π : L →ₗ[ℚ] M) (g : G.PolynomialOrbit (fun _ : Unit => 1))
    (hg : G.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (v : Fin s → L) (hv : ∀ d, v d ∈ F.layer (d.val + 1))
    (hπ : ∀ d, π (v d) = coefficients g.log (Finsupp.single () (d.val + 1))) :
    ∃ q : F.PolynomialOrbit (fun _ : Unit => 1),
      q.log = positiveUnivariate v ∧ F.polynomialOrbitEval (fun _ : Unit => 1) 0 q = 1 ∧
      VectorPolynomial.map π q.log = g.log ∧
      ∀ x : Unit → ℤ, π (F.polynomialOrbitEval (fun _ : Unit => 1) x q).coord =
        (G.polynomialOrbitEval (fun _ : Unit => 1) x g).coord := by
  have hadapt : F.Adapted (fun _ : Unit => 1) (positiveUnivariate v) := by
    apply (F.adapted_iff_coefficients _ _).mpr
    apply positiveUnivariate_coefficients_mem
    intro d
    simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using hv d
  let q := polynomialOrbitOfLog (positiveUnivariate v) hadapt
  have hzero : coefficients g.log 0 = 0 := by
    have h := congrArg NilpotentLieBCHGroup.coord hg
    simpa only [G.polynomialOrbitEval_coord, Pi.zero_apply, Int.cast_zero,
      eval_zero_eq_coefficient, NilpotentLieBCHGroup.coord_one] using h
  have hmap : VectorPolynomial.map π q.log = g.log := by
    change VectorPolynomial.map π (positiveUnivariate v) = g.log
    rw [map_positiveUnivariate, show (fun d => π (v d)) =
      (fun d : Fin s => coefficients g.log (Finsupp.single () (d.val + 1))) from funext hπ]
    exact positiveUnivariate_reconstruct g.log g.degreeLE hzero
  refine ⟨q, rfl, ?_, hmap, ?_⟩
  · apply NilpotentLieBCHGroup.ext
    change eval (fun _ : Unit => (0 : ℚ)) (positiveUnivariate v) = 0
    rw [eval_zero_eq_coefficient, positiveUnivariate_zero]
  · intro x
    rw [F.polynomialOrbitEval_coord, G.polynomialOrbitEval_coord, ← eval_map, hmap]

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.SubspaceFreeLift

open Module VectorPolynomial
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (S : Fin s → Submodule ℚ L)

abbrev Alphabet := Σ d : Fin s, Fin (finrank ℚ (S d))

def weight (x : Alphabet S) : ℕ := x.1.val + 1

theorem weight_pos (x : Alphabet S) : 0 < weight S x := Nat.succ_pos _

abbrev Algebra (r : ℕ) := FreeDegreeRankLieAlgebra (Alphabet S) s r (weight S) (weight_pos S)

noncomputable def filtration (hr : r ≤ s) : DegreeRankLieFiltration (Algebra S r) s r :=
  FreeDegreeRankLieAlgebra.filtration (Alphabet S) s r (weight S) (weight_pos S) hr

noncomputable def generator (r : ℕ) (x : Alphabet S) : Algebra S r :=
  FreeDegreeRankLieAlgebra.of (Alphabet S) s r (weight S) (weight_pos S) x

noncomputable def generatorSpan (r : ℕ) (d : Fin s) : Submodule ℚ (Algebra S r) :=
  Submodule.span ℚ (Set.range (fun i => generator S r ⟨d, i⟩))

theorem generatorSpan_le_layer (hr : r ≤ s) (d : Fin s) :
    generatorSpan S r d ≤ (filtration S hr).layer (d.val + 1) 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact FreeDegreeRankLieAlgebra.of_mem_layer (Alphabet S) s r (weight S) (weight_pos S) hr ⟨d, i⟩

variable (B : ∀ d, Basis (Fin (finrank ℚ (S d))) ℚ (S d))

noncomputable def coefficientLift (r : ℕ) (d : Fin s) : S d →ₗ[ℚ] Algebra S r :=
  (B d).constr ℚ (fun i => generator S r ⟨d, i⟩)

theorem coefficientLift_range (r : ℕ) (d : Fin s) :
    LinearMap.range (coefficientLift S B r d) = generatorSpan S r d :=
  (B d).constr_range ℚ

variable (F : DegreeRankLieFiltration L s r)
  (hS : ∀ d, S d ≤ F.layer (d.val + 1) 0)

noncomputable def evaluation : Algebra S r →ₗ⁅ℚ⁆ L :=
  FreeDegreeRankLieAlgebra.lift F (weight S) (weight_pos S)
    (fun x => (B x.1 x.2).val) (fun x => hS x.1 (B x.1 x.2).property)

theorem evaluation_generator (x : Alphabet S) :
    evaluation S B F hS (generator S r x) = (B x.1 x.2).val :=
  FreeDegreeRankLieAlgebra.lift_of _ _ _ _ _ x

theorem evaluation_coefficientLift (d : Fin s) (x : S d) :
    evaluation S B F hS (coefficientLift S B r d x) = x.val := by
  have heq : (evaluation S B F hS).toLinearMap.comp (coefficientLift S B r d) =
      (S d).subtype := by
    apply (B d).ext
    intro i
    change evaluation S B F hS ((B d).constr ℚ _ (B d i)) = _
    rw [Basis.constr_basis]
    exact evaluation_generator S B F hS ⟨d, i⟩
  exact LinearMap.congr_fun heq x

noncomputable def realCoefficientLift (d : Fin s) :
    (S d).baseChange ℝ →ₗ[ℝ] ℝ ⊗[ℚ] Algebra S r :=
  ((coefficientLift S B r d).baseChange ℝ).comp
    (realificationSubmoduleEquiv (S d)).symm.toLinearMap

theorem realCoefficientLift_baseChange (d : Fin s) (x : ℝ ⊗[ℚ] S d) :
    realCoefficientLift S B (r := r) d (realificationSubmoduleEquiv _ x) =
      (coefficientLift S B r d).baseChange ℝ x :=
  congrArg ((coefficientLift S B r d).baseChange ℝ)
    ((realificationSubmoduleEquiv _).symm_apply_apply x)

theorem realCoefficientLift_mem (d : Fin s) (x : (S d).baseChange ℝ) :
    realCoefficientLift S B (r := r) d x ∈ (generatorSpan S r d).baseChange ℝ := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv _).surjective x
  rw [realCoefficientLift_baseChange]
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem a
      ((coefficientLift_range S B r d).le ⟨v, rfl⟩)
  | add v w hv hw => simpa only [map_add] using Submodule.add_mem _ hv hw

theorem realEvaluation_coefficientLift (d : Fin s) (x : (S d).baseChange ℝ) :
    realificationLieHom (evaluation S B F hS) (realCoefficientLift S B d x) = x.val := by
  obtain ⟨v, rfl⟩ := (realificationSubmoduleEquiv _).surjective x
  rw [realCoefficientLift_baseChange, realificationSubmoduleEquiv_coe]
  change (evaluation S B F hS).toLinearMap.baseChange ℝ
    ((coefficientLift S B r d).baseChange ℝ v) = _
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    change a ⊗ₜ[ℚ] evaluation S B F hS (coefficientLift S B r d v) = a ⊗ₜ[ℚ] v.val
    rw [evaluation_coefficientLift]
  | add v w hv hw => simp only [map_add, hv, hw]

theorem exists_polynomialOrbit
    (g : F.associatedDegree.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : F.associatedDegree.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (hcoeff : ∀ d : Fin s, coefficients g.log (Finsupp.single () (d.val + 1)) ∈
      (S d).baseChange ℝ) :
    let G := (filtration S F.rank_le_degree).associatedDegree.realification
    ∃ u : G.PolynomialOrbit (fun _ : Unit => 1),
      G.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
      (∀ d : Fin s, coefficients u.log (Finsupp.single () (d.val + 1)) ∈
        (generatorSpan S r d).baseChange ℝ) ∧
      VectorPolynomial.map ((realificationLieHom (evaluation S B F hS)).toLinearMap.restrictScalars ℚ)
        u.log = g.log ∧
      ∀ x : Unit → ℤ, NilpotentLieBCHGroup.realificationMap
        (hnil := (filtration S F.rank_le_degree).associatedDegree.lowerCentralSeries_eq_bot)
        (hM := F.associatedDegree.lowerCentralSeries_eq_bot) (evaluation S B F hS)
        (G.polynomialOrbitEval (fun _ : Unit => 1) x u) =
          F.associatedDegree.realification.polynomialOrbitEval (fun _ : Unit => 1) x g := by
  intro G
  let v (d : Fin s) := realCoefficientLift S B (r := r) d
    ⟨coefficients g.log (Finsupp.single () (d.val + 1)), hcoeff d⟩
  have hvspan (d : Fin s) : v d ∈ (generatorSpan S r d).baseChange ℝ :=
    realCoefficientLift_mem S B d _
  have hv (d : Fin s) : v d ∈ G.layer (d.val + 1) := by
    change v d ∈ ((filtration S F.rank_le_degree).layer (d.val + 1) 0).baseChange ℝ
    rw [(filtration S F.rank_le_degree).rank_zero_eq_one]
    exact Submodule.baseChange_mono ℝ (generatorSpan_le_layer S F.rank_le_degree d) (hvspan d)
  let π := (realificationLieHom (evaluation S B F hS)).toLinearMap.restrictScalars ℚ
  have hπ (d : Fin s) : π (v d) = coefficients g.log (Finsupp.single () (d.val + 1)) :=
    realEvaluation_coefficientLift S B F hS d _
  obtain ⟨u, hu, hu0, humap, hueval⟩ := G.exists_positiveUnivariate_orbit_lift
    F.associatedDegree.realification π g hg v hv hπ
  refine ⟨u, hu0, ?_, humap, ?_⟩
  · intro d
    rw [hu, positiveUnivariate_coefficient]
    exact hvspan d
  · intro x
    apply NilpotentLieBCHGroup.ext
    exact hueval x

end Erdos3.SubspaceFreeLift

end

section

namespace Erdos3.SubspaceFreeLift

open Module VectorPolynomial NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d e : ℕ}
  (D : RationalFilteredNilmanifold L s d) (T : D.DegreeRankStructure r)
  (S : Fin s → Submodule ℚ L)
  (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
  (hS : ∀ j, S j ≤ T.filtration.layer (j.val + 1) 0)
  (E : RationalFilteredNilmanifold (Algebra S r) s e) (Q : E.DegreeRankStructure r)
  (hQ : Q.filtration = filtration S T.filtration.rank_le_degree)

include Q hQ

theorem exists_native_polynomialOrbit
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (hcoeff : ∀ j : Fin s, coefficients g.log (Finsupp.single () (j.val + 1)) ∈
      (S j).baseChange ℝ) :
    ∃ u : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
      (∀ j : Fin s, coefficients u.log (Finsupp.single () (j.val + 1)) ∈
        (generatorSpan S r j).baseChange ℝ) ∧
      VectorPolynomial.map
        ((realificationLieHom (evaluation S B T.filtration hS)).toLinearMap.restrictScalars ℚ)
        u.log = g.log ∧
      ∀ x : Unit → ℤ, realificationMap
        (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (evaluation S B T.filtration hS)
        (E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u) =
          D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x g := by
  let hD := congrArg NilpotentLieFiltration.realification T.associated.symm
  let g' := D.filtration.realification.orbitEquivOfEq hD (fun _ : Unit => 1) g
  have hg' : T.filtration.associatedDegree.realification.polynomialOrbitEval
      (fun _ : Unit => 1) 0 g' = 1 :=
    (D.filtration.realification.orbitEquivOfEq_eval hD _ g 0).trans hg
  have hlog' : g'.log = g.log := D.filtration.realification.orbitEquivOfEq_log hD _ g
  obtain ⟨u, hu0, huc, humap, hueval⟩ := exists_polynomialOrbit S B T.filtration hS g' hg'
    (fun j => by rw [hlog']; exact hcoeff j)
  let G := (filtration S T.filtration.rank_le_degree).associatedDegree.realification
  have hE : G = E.filtration.realification :=
    congrArg NilpotentLieFiltration.realification
      ((congrArg DegreeRankLieFiltration.associatedDegree hQ).symm.trans Q.associated)
  let u' := G.orbitEquivOfEq hE (fun _ : Unit => 1) u
  have hulog : u'.log = u.log := G.orbitEquivOfEq_log hE _ u
  have hueq (x : Unit → ℤ) :
      E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u' =
        G.polynomialOrbitEval (fun _ : Unit => 1) x u := G.orbitEquivOfEq_eval hE _ u x
  refine ⟨u', (hueq 0).trans hu0, ?_, ?_, ?_⟩
  · simpa only [hulog] using huc
  · exact (congrArg _ hulog).trans (humap.trans hlog')
  · intro x
    rw [hueq]
    exact (hueval x).trans (D.filtration.realification.orbitEquivOfEq_eval hD _ g x)

end Erdos3.SubspaceFreeLift

end

section

namespace Erdos3.SubspaceFreeLift

open Module VectorPolynomial NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d e : ℕ}
  (D : RationalFilteredNilmanifold L s d) (T : D.DegreeRankStructure r)
  (S : Fin s → Submodule ℚ (Fin 2 → L))
  (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
  (hS : ∀ j, S j ≤ (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration.layer (j.val + 1) 0)
  (M : RationalFilteredNilmanifold (Algebra S r) s e) (Q : M.DegreeRankStructure r)
  (hQ : Q.filtration = filtration S T.filtration.rank_le_degree)

include Q hQ in
theorem exists_native_pair_orbit
    (a : Fin 2 → D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (ha : ∀ i, D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (a i) = 1)
    (hc : ∀ j : Fin s,
      (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 2 => L)).symm
        (fun i => coefficients (a i).log (Finsupp.single () (j.val + 1))) ∈ (S j).baseChange ℝ) :
    let φ := evaluation S B (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration hS
    ∃ u : M.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      M.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
      (∀ j : Fin s, coefficients u.log (Finsupp.single () (j.val + 1)) ∈
        (generatorSpan S r j).baseChange ℝ) ∧
      ∀ i x, productProjectionHom (fun _ : Fin 2 => D) i
        (realificationMap (hnil := M.filtration.lowerCentralSeries_eq_bot)
          (hM := (pi (fun _ : Fin 2 => D)).filtration.lowerCentralSeries_eq_bot) φ
          (M.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u)) =
        D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (a i) := by
  intro φ
  let g := NilpotentLieFiltration.piRealOrbit (fun _ : Fin 2 => D.filtration) a
  have hg : (pi (fun _ : Fin 2 => D)).filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) 0 g = 1 := by
    apply (realBCHPiEquiv (fun _ : Fin 2 => D.filtration)).injective
    funext i
    change realificationMap
      (hnil := (pi (fun _ : Fin 2 => D)).filtration.lowerCentralSeries_eq_bot)
      (hM := D.filtration.lowerCentralSeries_eq_bot) (liePiEval i) _ = (1 : D.RealGroup)
    exact (NilpotentLieFiltration.piRealOrbit_eval (fun _ : Fin 2 => D.filtration) a 0 i).trans (ha i)
  have hcoeff (j : Fin s) : coefficients g.log (Finsupp.single () (j.val + 1)) ∈
      (S j).baseChange ℝ := by
    have heq : coefficients g.log (Finsupp.single () (j.val + 1)) =
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 2 => L)).symm
          (fun i => coefficients (a i).log (Finsupp.single () (j.val + 1))) := by
      apply (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 2 => L)).injective
      rw [LinearEquiv.apply_symm_apply]
      funext i
      rw [realification_piRight_apply]
      exact NilpotentLieFiltration.piRealOrbit_coefficient (fun _ : Fin 2 => D.filtration) a _ i
    rw [heq]
    exact hc j
  obtain ⟨u, hu0, huc, _, hueval⟩ := exists_native_polynomialOrbit
    (pi (fun _ : Fin 2 => D)) (piRank (fun _ : Fin 2 => D) (fun _ => T))
    S B hS M Q hQ g hg hcoeff
  refine ⟨u, hu0, huc, ?_⟩
  intro i x
  rw [hueval]
  exact NilpotentLieFiltration.piRealOrbit_eval (fun _ : Fin 2 => D.filtration) a x i

variable {I : Type*} [Fintype I] {p q : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] Algebra S r)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra S r)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] Algebra S r)] [T2Space (ℝ ⊗[ℚ] Algebra S r)]
  (V : D.UnitVerticalObservable (T.realSubgroup s r) I p)
  (Z : M.UnitVerticalObservable (Q.realSubgroup s r) (I × I) q)

theorem native_pair_observable_eval
    (hobs : ∀ i z, Z.observable i (QuotientGroup.mk z) =
      V.pairedObservable T i (QuotientGroup.mk (realificationMap
        (hnil := M.filtration.lowerCentralSeries_eq_bot)
        (hM := (pi (fun _ : Fin 2 => D)).filtration.lowerCentralSeries_eq_bot)
        (evaluation S B (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration hS) z)))
    (a : Fin 2 → D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (u : M.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hlift : ∀ i x, productProjectionHom (fun _ : Fin 2 => D) i
      (realificationMap (hnil := M.filtration.lowerCentralSeries_eq_bot)
        (hM := (pi (fun _ : Fin 2 => D)).filtration.lowerCentralSeries_eq_bot)
        (evaluation S B (piRank (fun _ : Fin 2 => D) (fun _ => T)).filtration hS)
        (M.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u)) =
      D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (a i))
    (i : I × I) (x : Unit → ℤ) :
    Z.observable i (QuotientGroup.mk
      (M.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u)) =
      V.observable i.1 (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (a 0))) *
      star (V.observable i.2 (QuotientGroup.mk
        (D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x (a 1)))) := by
  rw [hobs]
  simp only [RationalFilteredNilmanifold.UnitVerticalObservable.pairedObservable,
    productProjection_mk, hlift]

end Erdos3.SubspaceFreeLift

end

section

namespace Erdos3.SubspaceFreeLift

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem alphabet_card_le {L : Type*} [LieRing L] [LieAlgebra ℚ L] [Module.Finite ℚ L]
    {s : ℕ} (S : Fin s → Submodule ℚ L) :
    Fintype.card (Alphabet S) ≤ s * finrank ℚ L := by
  change Fintype.card (Σ d : Fin s, Fin (finrank ℚ (S d))) ≤ _
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _d : Fin s, finrank ℚ L := Finset.sum_le_sum
      (fun d _ => by simpa only [Fintype.card_fin] using Submodule.finrank_le (S d))
    _ = _ := by simp

theorem exists_native_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (L I : Type*) [LieRing L] [LieAlgebra ℚ L] [Fintype I]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (r d : ℕ) (D : RationalFilteredNilmanifold L s d) (T : D.DegreeRankStructure r)
      (S : Fin s → Submodule ℚ L)
      (B : ∀ j, Basis (Fin (finrank ℚ (S j))) ℚ (S j))
      (hS : ∀ j, S j ≤ T.filtration.layer (j.val + 1) 0)
      (p : ℝ), 0 ≤ p → T.ComplexityLE p →
      (∀ j a i, rationalLogHeight (D.basis.repr (B j a : L) i) ≤ p) →
      ∀ U : D.UnitVerticalObservable (T.realSubgroup s r) I p,
      ∃ E : RationalFilteredNilmanifold (Algebra S r) s (finrank ℚ (Algebra S r)),
        ∃ Q : E.DegreeRankStructure r,
          Q.filtration = filtration S T.filtration.rank_le_degree ∧
          Q.ComplexityLE ((p + C) ^ C) ∧ IsCentralLieBasis E.basis ∧
          Nonempty (FreeCoordinateFrame E.basis ((p + C) ^ C)) ∧
          (∀ i j, rationalLogHeight (D.basis.repr
            (evaluation S B T.filtration hS (E.basis j)) i) ≤ (p + C) ^ C) ∧
          E.lattice ≤ D.lattice.comap (mapOfSteps
            (hL := E.filtration.lowerCentralSeries_eq_bot)
            (hM := D.filtration.lowerCentralSeries_eq_bot) (evaluation S B T.filtration hS)) ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra S r)
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra S r) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 E.basis
           ∃ V : E.UnitVerticalObservable (Q.realSubgroup s r) I ((p + C) ^ C),
             V.frequency = U.frequency.comp (evaluation S B T.filtration hS).toLinearMap ∧
             ∀ i x, V.observable i (QuotientGroup.mk x) =
               U.observable i (QuotientGroup.mk (realificationMap
                 (hnil := E.filtration.lowerCentralSeries_eq_bot)
                 (hM := D.filtration.lowerCentralSeries_eq_bot) (evaluation S B T.filtration hS) x))) := by
  obtain ⟨a, _, hfree⟩ := exists_native_free_unit_observable s
  let K₀ : Polynomial ℕ := Polynomial.C (s + 1) * Polynomial.X + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((K₀ + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ r d D T S B hS p hp hT hB U
  let : Module.Finite ℚ L := D.basis.finiteDimensional_of_finite
  let K := ((s + 1 : ℕ) : ℝ) * p + 1
  have hpK : p ≤ K := by dsimp only [K]; push_cast; nlinarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg s]
  have hK : 0 ≤ K := hp.trans hpK
  have hdim : (finrank ℚ L : ℝ) ≤ p := by
    simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using hT.1.1
  have hcard : (Fintype.card (Alphabet S) : ℝ) ≤ K := by
    calc
      _ ≤ (s : ℝ) * finrank ℚ L := by exact_mod_cast alphabet_card_le S
      _ ≤ (s : ℝ) * p := mul_le_mul_of_nonneg_left hdim (Nat.cast_nonneg _)
      _ ≤ K := by dsimp only [K]; push_cast; nlinarith
  have hbound : (K + a) ^ a ≤ (p + C) ^ C := by
    simpa [K₀, K, Polynomial.eval₂_pow] using hbudget p hp
  obtain ⟨E, Q, hQ, hQc, hcentral, ⟨frame⟩, hmatrix, hlattice, hV⟩ :=
    hfree (Alphabet S) L I r d T.filtration.rank_le_degree D T (weight S) (weight_pos S)
      (fun x => (B x.1 x.2).val) (fun x => hS x.1 (B x.1 x.2).property) K hK hcard
      (hT.mono T hpK) (fun x i => (hB x.1 x.2 i).trans hpK) (U.mono hpK)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] Algebra S r)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] Algebra S r) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  obtain ⟨V, hfreq, hobs⟩ := hV
  exact ⟨E, Q, hQ, hQc.mono Q hbound, hcentral, ⟨frame.mono hbound⟩,
    (fun i j => (hmatrix i j).trans hbound), hlattice, V.mono hbound, hfreq, hobs⟩

end Erdos3.SubspaceFreeLift

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeCoveredCommonFactorization
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

namespace NilpotentLieFiltration

theorem polynomialOrbitEval_zero_iff_coefficient_zero
    {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : σ → ℕ) (g : F.PolynomialOrbit w) :
    F.polynomialOrbitEval w 0 g = 1 ↔ coefficients g.log 0 = 0 := by
  constructor
  · intro h
    have hc := congrArg NilpotentLieBCHGroup.coord h
    simpa only [F.polynomialOrbitEval_coord, Pi.zero_apply, Int.cast_zero,
      eval_zero_eq_coefficient, NilpotentLieBCHGroup.coord_one] using hc
  · intro h
    apply NilpotentLieBCHGroup.ext
    simpa only [F.polynomialOrbitEval_coord, Pi.zero_apply, Int.cast_zero,
      eval_zero_eq_coefficient, NilpotentLieBCHGroup.coord_one] using h

end NilpotentLieFiltration

theorem toAdd_hom_corrected_factor {G V : Type*} [Group G] [AddCommGroup V]
    (f : G →* Multiplicative V) (g₀ ε g γ : G) :
    Multiplicative.toAdd (f (g₀⁻¹ * ε⁻¹ * g * γ⁻¹)) =
      Multiplicative.toAdd (f g) - Multiplicative.toAdd (f g₀) -
        Multiplicative.toAdd (f ε) - Multiplicative.toAdd (f γ) := by
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
  abel

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_dependent_orbit_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors) (h₀ : ZMod N),
            h₀ ∈ A.shifts ∧ A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∀ h ∈ A.shifts, ∃ ε γ v : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit
                  (fun _ : Unit => 1),
                W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
                  (fun _ : Unit => 1) 0 ε = 1 ∧
                W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
                  (fun _ : Unit => 1) 0 γ = 1 ∧
                W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
                  (fun _ : Unit => 1) 0 v = 1 ∧
                CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                  (Real.exp ((p + C) ^ C)) ε.log ∧
                CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ.log ∧
                ε * W.family.rank.orbitEquiv (fun _ : Unit => 1) (W.family.orbit h₀) * v * γ =
                  W.family.rank.orbitEquiv (fun _ : Unit => 1) (W.family.orbit h) ∧
                ∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    hs c τ hG (fun _ : Unit => 1) (α d) v) ∈
                    (fourDependentProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ := by
  obtain ⟨C, hC, hfamily⟩ := exists_native_dependent_polynomial_corrections s hs
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPC, R, D, A, h₀,
      hh₀, hAW, hdensity, n, hn, hnC, hproj, hcorrection⟩ := hfamily W hF c τ hG hN
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPC, R, D, A, h₀,
    hh₀, hAW, hdensity, n, hn, hnC, hproj, ?_⟩
  intro h hh
  obtain ⟨E, Q, hE₀, hQ₀, hE, hQ, hres⟩ := hcorrection h hh
  let ε : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1) :=
    ⟨⟨E.val⟩, E.property⟩
  let γ : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1) :=
    ⟨⟨Q.val⟩, Q.property⟩
  let g := W.family.rank.orbitEquiv (fun _ : Unit => 1) (W.family.orbit h)
  let g₀ := W.family.rank.orbitEquiv (fun _ : Unit => 1) (W.family.orbit h₀)
  let v := g₀⁻¹ * ε⁻¹ * g * γ⁻¹
  have hε₀ : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
      (fun _ : Unit => 1) 0 ε = 1 :=
    (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _ ε).mpr hE₀
  have hγ₀ : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
      (fun _ : Unit => 1) 0 γ = 1 :=
    (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _ γ).mpr hQ₀
  have hg : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
      (fun _ : Unit => 1) 0 g = 1 := W.family.orbit_rank_normalized h
  have hg₀ : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
      (fun _ : Unit => 1) 0 g₀ = 1 := W.family.orbit_rank_normalized h₀
  refine ⟨ε, γ, v, hε₀, hγ₀, ?_, hE, hQ, ?_, ?_⟩
  · simp only [v, map_mul, map_inv, hg₀, hε₀, hg, hγ₀, inv_one, one_mul]
  · change ε * g₀ * v * γ = g
    dsimp only [v]
    group
  · intro d hd
    obtain ⟨e, u, he, hu, hdep⟩ := hres d hd
    have hε := W.family.rank.filtration.nativeHorizontalCoefficientHom_eq_realHorizontalMap
      hs c τ hG (fun _ : Unit => 1) (α d) ε e he.symm
    have hγ := W.family.rank.filtration.nativeHorizontalCoefficientHom_eq_realHorizontalMap
      hs c τ hG (fun _ : Unit => 1) (α d) γ u hu.symm
    have hv : Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
        hs c τ hG (fun _ : Unit => 1) (α d) v) =
        W.family.horizontalCoefficient hs c τ hG (α d) h -
          W.family.horizontalCoefficient hs c τ hG (α d) h₀ -
          W.family.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) (α d)) e -
          W.family.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) (α d)) u := by
      have hv := toAdd_hom_corrected_factor
        (W.family.rank.filtration.nativeHorizontalCoefficientHom hs c τ hG
          (fun _ : Unit => 1) (α d)) g₀ ε g γ
      rw [hε, hγ] at hv
      exact hv
    rw [hv]
    exact hdep

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial

namespace VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]

theorem CoefficientBound.add (b : Basis ι ℝ L) (T : σ → ℝ) {M N : ℝ}
    {P Q : VectorPolynomial σ ℚ L} (hP : CoefficientBound b T M P) (hQ : CoefficientBound b T N Q) :
    CoefficientBound b T (M + N) (P + Q) := by
  intro α i
  simp only [map_add, Finsupp.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add (hP α i) (hQ α i)).trans_eq (add_div _ _ _).symm)

theorem CoefficientGrid.add (b : Basis ι ℝ L) (l : ℕ)
    {P Q : VectorPolynomial σ ℚ L} (hP : CoefficientGrid b l P) (hQ : CoefficientGrid b l Q) :
    CoefficientGrid b l (P + Q) := by
  intro α
  obtain ⟨a, ha⟩ := hP α
  obtain ⟨c, hc⟩ := hQ α
  refine ⟨a + c, ?_⟩
  funext i
  simp only [Pi.add_apply, Int.cast_add, map_add, Finsupp.add_apply]
  change (a i : ℝ) + (c i : ℝ) =
    (l : ℝ) * (b.repr (coefficients P α) i + b.repr (coefficients Q α) i)
  exact (congrArg₂ (· + ·) (congrFun ha i) (congrFun hc i)).trans (mul_add _ _ _).symm

end VectorPolynomial

theorem toAdd_hom_corrected_reference {G V : Type*} [Group G] [AddCommGroup V]
    (f : G →* Multiplicative V) (ε g γ : G) :
    Multiplicative.toAdd (f (ε⁻¹ * g * γ⁻¹)) =
      Multiplicative.toAdd (f g) - Multiplicative.toAdd (f ε) - Multiplicative.toAdd (f γ) := by
  simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
  abel

theorem sub_corrected_reference_add_errors {V : Type*} [AddCommGroup V]
    (x y a b a₀ b₀ : V) :
    x - (y - a₀ - b₀) - (a + a₀) - (b + b₀) = x - y - a - b := by
  abel

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

theorem exists_native_periodic_factorization_budget (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + a) ^ a ≤ (p + C) ^ C ∧
      ((p + a) ^ a + 1 + b) ^ b ≤ (p + C) ^ C := by
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (B + (B + 1 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hB : 0 ≤ (p + a) ^ a := by positivity
  have hM : 0 ≤ ((p + a) ^ a + 1 + b) ^ b := by positivity
  have hsum : (p + a) ^ a + ((p + a) ^ a + 1 + b) ^ b ≤ (p + C) ^ C := by
    simpa [B, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith only [hsum, hM], by linarith only [hsum, hB]⟩

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_periodic_dependent_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors) (h₀ : ZMod N),
            h₀ ∈ A.shifts ∧ A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n M : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∀ h ∈ A.shifts, ∃ ε γ v : W.family.model.filtration.realification.PolynomialOrbit
                  (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 γ = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 v = 1 ∧
                CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                  (Real.exp ((p + C) ^ C)) ε.log ∧
                CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ.log ∧
                ε * W.family.orbit h₀ * v * γ = W.family.orbit h ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    hs c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) v)) ∈
                    (fourDependentProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
                ∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ) : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)) ∧
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ)⁻¹ : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)⁻¹) := by
  obtain ⟨a, _, hfactor⟩ := exists_native_dependent_orbit_factorization s hs
  obtain ⟨b, _, hperiod⟩ := exists_native_orbit_rational_period s
  obtain ⟨C, hC, hbudget⟩ := exists_native_periodic_factorization_budget a b
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let B := (p + a) ^ a
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hBC, hperiodC⟩ := hbudget p hp
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB, R, D, A, h₀,
      hh₀, hAW, hdensity, n, hn, hnB, hproj, hsplit⟩ :=
    hfactor W hF c τ hG ((Real.exp_le_exp.mpr hBC).trans hN)
  have hpB : p ≤ B + 1 := (hpq.trans (hqP.trans hPB)).trans (by linarith)
  obtain ⟨M, hM, hMB, hMsolve⟩ := hperiod W.family.model (fun _ : Unit => 1)
    (fun _ => Nat.zero_lt_one) (B + 1) (by linarith)
    (RationalFilteredNilmanifold.GeometryComplexityLE.mono W.family.model W.family.complexity.1 hpB)
    (by simpa only [Fintype.card_unit, Nat.cast_one] using (show (1 : ℝ) ≤ B + 1 by linarith))
    n hn (hnB.trans (Real.exp_le_exp.mpr (by linarith)))
  have hlog (g : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1)) :
      ((W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm g).log = g.log := by
    simpa only [MulEquiv.apply_symm_apply] using
      (W.family.rank.orbitEquiv_log (fun _ : Unit => 1)
        ((W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm g)).symm
  have heval (g : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1))
      (x : Unit → ℤ) :
      W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x
          ((W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm g) =
        W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval (fun _ : Unit => 1) x g := by
    simpa only [MulEquiv.apply_symm_apply] using
      (W.family.rank.orbitEquiv_eval (fun _ : Unit => 1)
        ((W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm g) x).symm
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB.trans hBC, R, D, A, h₀,
    hh₀, hAW, ?_, n, M, hn, hnB.trans (Real.exp_le_exp.mpr hBC), hM,
    hMB.trans (Real.exp_le_exp.mpr hperiodC), hproj, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hBC))
      (Nat.cast_nonneg _)).trans hdensity
  · intro h hh
    obtain ⟨ε, γ, v, hε₀, hγ₀, hv₀, hε, hγ, heq, hdep⟩ := hsplit h hh
    let ε' := (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm ε
    let γ' := (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm γ
    let v' := (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm v
    have hgrid : CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ'.log := by
      simpa only [γ', hlog] using hγ
    refine ⟨ε', γ', v', (heval ε 0).trans hε₀, (heval γ 0).trans hγ₀,
      (heval v 0).trans hv₀, ?_, hgrid, ?_, ?_, hMsolve γ' hgrid⟩
    · apply CoefficientBound.mono (W.family.model.basis.baseChange ℝ)
        (fun _ : Unit => (N : ℝ)) (fun _ => by exact_mod_cast NeZero.pos N)
        (M := Real.exp B) _ (Real.exp_le_exp.mpr hBC)
      simpa only [ε', hlog] using hε
    · have hf := congrArg (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm heq
      simpa only [map_mul, MulEquiv.symm_apply_apply] using hf
    · intro d hd
      simpa only [v', MulEquiv.apply_symm_apply] using hdep d hd

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

theorem exists_common_reference_correction_budget (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let B := (p + a) ^ a
      B ≤ (p + C) ^ C ∧ B + ((B + 3) ^ 2 + s * B) + 2 ≤ (p + C) ^ C := by
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (B + ((B + 3) ^ 2 + Polynomial.C s * B) + 2)
  refine ⟨C, hC, ?_⟩
  intro p hp B'
  have hB : 0 ≤ B' := by dsimp only [B']; positivity
  have hrest : 0 ≤ (B' + 3) ^ 2 + s * B' := by positivity
  have hcost : B' + ((B' + 3) ^ 2 + s * B') + 2 ≤ (p + C) ^ C := by
    simpa [B, B', Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith only [hcost, hrest], hcost⟩

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_common_dependent_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors), A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∃ ξ : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit
                  (fun _ : Unit => 1),
                W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
                  (fun _ : Unit => 1) 0 ξ = 1 ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    hs c τ hG (fun _ : Unit => 1) (α d) ξ) ∈
                    (fourFirstProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
                ∀ h ∈ A.shifts, ∃ ε γ v : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit
                    (fun _ : Unit => 1),
                  W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
                    (fun _ : Unit => 1) 0 ε = 1 ∧
                  W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
                    (fun _ : Unit => 1) 0 γ = 1 ∧
                  W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
                    (fun _ : Unit => 1) 0 v = 1 ∧
                  CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                    (Real.exp ((p + C) ^ C)) ε.log ∧
                  CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ.log ∧
                  ε * ξ * v * γ = W.family.rank.orbitEquiv (fun _ : Unit => 1) (W.family.orbit h) ∧
                  ∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                    Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                      hs c τ hG (fun _ : Unit => 1) (α d) v) ∈
                      (fourDependentProjection (D.horizontal
                        ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ := by
  obtain ⟨a, _, hfamily⟩ := exists_native_dependent_polynomial_corrections s hs
  obtain ⟨C, hC, hbudget⟩ := exists_common_reference_correction_budget s a
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let B := (p + a) ^ a
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hBC, hcost⟩ := hbudget p hp
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB, R, D, A, h₀,
      hh₀, hAW, hdensity, n, hn, hnB, hproj, hcorrection⟩ :=
    hfamily W hF c τ hG ((Real.exp_le_exp.mpr hBC).trans hN)
  have hq : 0 ≤ q := hp.trans hpq
  have hP : 0 ≤ P := hq.trans hqP
  let S := (P + 3) ^ 2 + (s : ℝ) * q
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hSB : S ≤ (B + 3) ^ 2 + s * B :=
    add_le_add (pow_le_pow_left₀ (by linarith) (add_le_add hPB (le_refl 3)) 2)
      (mul_le_mul_of_nonneg_left (hqP.trans hPB) (Nat.cast_nonneg s))
  have hsum : Real.exp B + Real.exp S ≤ Real.exp ((p + C) ^ C) := by
    calc
      _ ≤ Real.exp B + Real.exp B + Real.exp S := by linarith [Real.exp_nonneg B]
      _ ≤ Real.exp (B + S + 2) := exp_repeated_add_le hB hS
      _ ≤ _ := Real.exp_le_exp.mpr ((add_le_add (add_le_add (le_refl B) hSB) (le_refl 2)).trans hcost)
  obtain ⟨E₀, Q₀, hE₀zero, hQ₀zero, hE₀, hQ₀, href⟩ :=
    A.exists_anchor_polynomial_corrections h₀ hh₀ hs hq hP c τ hG n hproj
  have hd (d : Fin s) : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s := by
    simpa only [α, Finsupp.weight_single, smul_eq_mul, mul_one] using Nat.succ_le_of_lt d.isLt
  choose e₀ u₀ he₀ hu₀ hfirst using (fun d => href d (hd d))
  let ε₀ : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1) :=
    ⟨⟨E₀.val⟩, E₀.property⟩
  let γ₀ : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1) :=
    ⟨⟨Q₀.val⟩, Q₀.property⟩
  let g₀ := W.family.rank.orbitEquiv (fun _ : Unit => 1) (W.family.orbit h₀)
  let ξ := ε₀⁻¹ * g₀ * γ₀⁻¹
  have hε₀zero : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
      (fun _ : Unit => 1) 0 ε₀ = 1 :=
    (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _ ε₀).mpr hE₀zero
  have hγ₀zero : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
      (fun _ : Unit => 1) 0 γ₀ = 1 :=
    (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _ γ₀).mpr hQ₀zero
  have hg₀ : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
      (fun _ : Unit => 1) 0 g₀ = 1 := W.family.orbit_rank_normalized h₀
  have hξzero : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
      (fun _ : Unit => 1) 0 ξ = 1 := by
    simp only [ξ, map_mul, map_inv, hε₀zero, hγ₀zero, hg₀, inv_one, one_mul]
  have hξvalue (d : Fin s) :
      Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
        hs c τ hG (fun _ : Unit => 1) (α d) ξ) =
      W.family.horizontalCoefficient hs c τ hG (α d) h₀ -
        W.family.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) (α d)) (e₀ d) -
        W.family.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) (α d)) (u₀ d) := by
    have he := W.family.rank.filtration.nativeHorizontalCoefficientHom_eq_realHorizontalMap
      hs c τ hG (fun _ : Unit => 1) (α d) ε₀ (e₀ d) (he₀ d).symm
    have hu := W.family.rank.filtration.nativeHorizontalCoefficientHom_eq_realHorizontalMap
      hs c τ hG (fun _ : Unit => 1) (α d) γ₀ (u₀ d) (hu₀ d).symm
    have h := toAdd_hom_corrected_reference
      (W.family.rank.filtration.nativeHorizontalCoefficientHom hs c τ hG (fun _ : Unit => 1) (α d)) ε₀ g₀ γ₀
    rw [he, hu] at h
    exact h
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB.trans hBC, R, D, A,
    hAW, ?_, n, hn, hnB.trans (Real.exp_le_exp.mpr hBC), hproj, ξ, hξzero, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hBC))
      (Nat.cast_nonneg _)).trans hdensity
  · intro d hd'
    rw [hξvalue]
    exact hfirst d
  · intro h hh
    obtain ⟨E, Q, hEzero, hQzero, hE, hQ, hres⟩ := hcorrection h hh
    let ε : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1) :=
      ⟨⟨(E + E₀).val⟩, (E + E₀).property⟩
    let γ : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1) :=
      ⟨⟨(Q + Q₀).val⟩, (Q + Q₀).property⟩
    let g := W.family.rank.orbitEquiv (fun _ : Unit => 1) (W.family.orbit h)
    let v := ξ⁻¹ * ε⁻¹ * g * γ⁻¹
    have hεzero : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
        (fun _ : Unit => 1) 0 ε = 1 := by
      apply (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _ ε).mpr
      change coefficients (E.val + E₀.val) 0 = 0
      simp only [map_add, Finsupp.add_apply, hEzero, hE₀zero, add_zero]
    have hγzero : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
        (fun _ : Unit => 1) 0 γ = 1 := by
      apply (NilpotentLieFiltration.polynomialOrbitEval_zero_iff_coefficient_zero _ _ γ).mpr
      change coefficients (Q.val + Q₀.val) 0 = 0
      simp only [map_add, Finsupp.add_apply, hQzero, hQ₀zero, add_zero]
    have hg : W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval
        (fun _ : Unit => 1) 0 g = 1 := W.family.orbit_rank_normalized h
    refine ⟨ε, γ, v, hεzero, hγzero, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [v, map_mul, map_inv, hξzero, hεzero, hg, hγzero, inv_one, one_mul]
    · exact CoefficientBound.mono _ _ (fun _ => by exact_mod_cast NeZero.pos N)
        (CoefficientBound.add _ _ hE hE₀) hsum
    · exact CoefficientGrid.add _ _ hQ hQ₀
    · change ε * ξ * v * γ = g
      dsimp only [v]
      group
    · intro d hd'
      obtain ⟨e, u, he, hu, hdep⟩ := hres d hd'
      let π := W.family.rank.filtration.realHorizontalMap (Finsupp.weight (fun _ : Unit => 1) (α d))
      have hεvalue : Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
          hs c τ hG (fun _ : Unit => 1) (α d) ε) = π e + π (e₀ d) := by
        apply (W.family.rank.filtration.nativeHorizontalCoefficientHom_eq_realHorizontalMap
          hs c τ hG (fun _ : Unit => 1) (α d) ε (e + e₀ d) ?_).trans (map_add π e (e₀ d))
        change e.val + (e₀ d).val = coefficients (E.val + E₀.val) (α d)
        rw [map_add, Finsupp.add_apply, he, he₀]
      have hγvalue : Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
          hs c τ hG (fun _ : Unit => 1) (α d) γ) = π u + π (u₀ d) := by
        apply (W.family.rank.filtration.nativeHorizontalCoefficientHom_eq_realHorizontalMap
          hs c τ hG (fun _ : Unit => 1) (α d) γ (u + u₀ d) ?_).trans (map_add π u (u₀ d))
        change u.val + (u₀ d).val = coefficients (Q.val + Q₀.val) (α d)
        rw [map_add, Finsupp.add_apply, hu, hu₀]
      have hv := toAdd_hom_corrected_factor
        (W.family.rank.filtration.nativeHorizontalCoefficientHom hs c τ hG (fun _ : Unit => 1) (α d)) ξ ε g γ
      rw [hξvalue d, hεvalue, hγvalue] at hv
      have hv' := hv.trans (sub_corrected_reference_add_errors
        (W.family.horizontalCoefficient hs c τ hG (α d) h)
        (W.family.horizontalCoefficient hs c τ hG (α d) h₀) (π e) (π u) (π (e₀ d)) (π (u₀ d)))
      exact (congrArg (fun z => z ∈ (fourDependentProjection (D.horizontal
        ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd'⟩)).baseChange ℝ) hv').mpr hdep

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_periodic_common_factorization (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors), A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n M : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∃ ξ : W.family.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1 ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    hs c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) ξ)) ∈
                    (fourFirstProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
              ∀ h ∈ A.shifts, ∃ ε γ v : W.family.model.filtration.realification.PolynomialOrbit
                  (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 γ = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 v = 1 ∧
                CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                  (Real.exp ((p + C) ^ C)) ε.log ∧
                CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ.log ∧
                ε * ξ * v * γ = W.family.orbit h ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    hs c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) v)) ∈
                    (fourDependentProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
                ∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ) : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)) ∧
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ)⁻¹ : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)⁻¹) := by
  obtain ⟨a, _, hfactor⟩ := exists_native_common_dependent_factorization s hs
  obtain ⟨b, _, hperiod⟩ := exists_native_orbit_rational_period s
  obtain ⟨C, hC, hbudget⟩ := exists_native_periodic_factorization_budget a b
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let B := (p + a) ^ a
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hBC, hperiodC⟩ := hbudget p hp
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB, R, D, A,
      hAW, hdensity, n, hn, hnB, hproj, ξ, hξ₀, hfirst, hsplit⟩ :=
    hfactor W hF c τ hG ((Real.exp_le_exp.mpr hBC).trans hN)
  have hpB : p ≤ B + 1 := (hpq.trans (hqP.trans hPB)).trans (by linarith)
  obtain ⟨M, hM, hMB, hMsolve⟩ := hperiod W.family.model (fun _ : Unit => 1)
    (fun _ => Nat.zero_lt_one) (B + 1) (by linarith)
    (RationalFilteredNilmanifold.GeometryComplexityLE.mono W.family.model W.family.complexity.1 hpB)
    (by simpa only [Fintype.card_unit, Nat.cast_one] using (show (1 : ℝ) ≤ B + 1 by linarith))
    n hn (hnB.trans (Real.exp_le_exp.mpr (by linarith)))
  have hlog (g : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1)) :
      ((W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm g).log = g.log := by
    simpa only [MulEquiv.apply_symm_apply] using
      (W.family.rank.orbitEquiv_log (fun _ : Unit => 1)
        ((W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm g)).symm
  have heval (g : W.family.rank.filtration.realification.associatedDegree.PolynomialOrbit (fun _ : Unit => 1))
      (x : Unit → ℤ) :
      W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x
          ((W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm g) =
        W.family.rank.filtration.realification.associatedDegree.polynomialOrbitEval (fun _ : Unit => 1) x g := by
    simpa only [MulEquiv.apply_symm_apply] using
      (W.family.rank.orbitEquiv_eval (fun _ : Unit => 1)
        ((W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm g) x).symm
  let ξ' := (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm ξ
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB.trans hBC, R, D, A,
    hAW, ?_, n, M, hn, hnB.trans (Real.exp_le_exp.mpr hBC), hM,
    hMB.trans (Real.exp_le_exp.mpr hperiodC), hproj, ξ', (heval ξ 0).trans hξ₀, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hBC))
      (Nat.cast_nonneg _)).trans hdensity
  · intro d hd
    simpa only [ξ', MulEquiv.apply_symm_apply] using hfirst d hd
  · intro h hh
    obtain ⟨ε, γ, v, hε₀, hγ₀, hv₀, hε, hγ, heq, hdep⟩ := hsplit h hh
    let ε' := (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm ε
    let γ' := (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm γ
    let v' := (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm v
    have hgrid : CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ'.log := by
      simpa only [γ', hlog] using hγ
    refine ⟨ε', γ', v', (heval ε 0).trans hε₀, (heval γ 0).trans hγ₀,
      (heval v 0).trans hv₀, ?_, hgrid, ?_, ?_, hMsolve γ' hgrid⟩
    · apply CoefficientBound.mono (W.family.model.basis.baseChange ℝ)
        (fun _ : Unit => (N : ℝ)) (fun _ => by exact_mod_cast NeZero.pos N)
        (M := Real.exp B) _ (Real.exp_le_exp.mpr hBC)
      simpa only [ε', hlog] using hε
    · have hf := congrArg (W.family.rank.orbitEquiv (fun _ : Unit => 1)).symm heq
      simpa only [map_mul, MulEquiv.symm_apply_apply] using hf
    · intro d hd
      simpa only [v', MulEquiv.apply_symm_apply] using hdep d hd

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

theorem exists_frozen_common_factorization_budget (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (p + a) ^ a ≤ (p + C) ^ C ∧
      ((p + a) ^ a + 2 + b) ^ b ≤ (p + C) ^ C := by
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (B + (B + 2 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hB : 0 ≤ (p + a) ^ a := by positivity
  have hF : 0 ≤ ((p + a) ^ a + 2 + b) ^ b := by positivity
  have hsum : (p + a) ^ a + ((p + a) ^ a + 2 + b) ^ b ≤ (p + C) ^ C := by
    simpa [B, Polynomial.eval₂_pow] using hbudget p hp
  exact ⟨by linarith only [hsum, hF], by linarith only [hsum, hB]⟩

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_frozen_common_factorization (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors), A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n M : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∃ ξ : W.family.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1 ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    (by omega) c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) ξ)) ∈
                    (fourFirstProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
              ∀ h ∈ A.shifts, ∃ ε γ v : W.family.model.filtration.realification.PolynomialOrbit
                  (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 γ = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 v = 1 ∧
                CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                  (Real.exp ((p + C) ^ C)) ε.log ∧
                CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ.log ∧
                ε * ξ * v * γ = W.family.orbit h ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    (by omega) c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) v)) ∈
                    (fourDependentProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
                (∃ y : ZMod N,
                  (∀ x, ∑ i, ‖W.family.model.frozenCyclicOrbitValue
                    (W.family.vertical.observable i) ε (ξ * v) γ y x‖ ^ 2 = 1) ∧
                  Nonempty (NativeVectorCorrelation (s - 1) N ((p + C) ^ C)
                    (W.replacedRankResidual h (fun i x => W.family.model.frozenCyclicOrbitValue
                      (W.family.vertical.observable i) ε (ξ * v) γ y x)))) ∧
                ∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ) : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)) ∧
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ)⁻¹ : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)⁻¹) := by
  obtain ⟨a, _, hfactor⟩ := exists_native_periodic_common_factorization s (by omega)
  obtain ⟨b, _, hfreeze⟩ := exists_native_frozen_rank_correlation s 1 hs
  obtain ⟨C, hC, hbudget⟩ := exists_frozen_common_factorization_budget a b
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let B := (p + a) ^ a
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hBC, hFC⟩ := hbudget p hp
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB, R, D, A,
      hAW, hdensity, n, M, hn, hnB, hM, hMB, hproj, ξ, hξ₀, hfirst, hsplit⟩ :=
    hfactor W hF c τ hG ((Real.exp_le_exp.mpr hBC).trans hN)
  have hpB : p ≤ B + 2 := (hpq.trans (hqP.trans hPB)).trans (by linarith)
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB.trans hBC, R, D, A,
    hAW, ?_, n, M, hn, hnB.trans (Real.exp_le_exp.mpr hBC), hM,
    hMB.trans (Real.exp_le_exp.mpr hBC), hproj, ξ, hξ₀, hfirst, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hBC))
      (Nat.cast_nonneg _)).trans hdensity
  · intro h hh
    obtain ⟨ε, γ, v, hε₀, hγ₀, hv₀, hε, hγ, heq, hdep, hperiod⟩ := hsplit h hh
    have hε' : CoefficientBound (W.family.model.basis.baseChange ℝ)
        (fun _ : Unit => (N : ℝ)) (Real.exp (((B + 2) + 2) ^ 1)) ε.log :=
      CoefficientBound.mono _ _ (fun _ => by exact_mod_cast NeZero.pos N) hε
        (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
    obtain ⟨y, hunit, V⟩ := hfreeze W hF ⟨h, hAW hh⟩ (B + 2) (by linarith) hpB M hM
      (hMB.trans (Real.exp_le_exp.mpr (by linarith))) ε ξ v γ heq hε'
      (fun x y hxy => (hperiod x y hxy).1) ((Real.exp_le_exp.mpr hFC).trans hN)
    refine ⟨ε, γ, v, hε₀, hγ₀, hv₀, ?_, hγ, heq, hdep,
      ⟨y, hunit, ⟨(Classical.choice V).mono hFC⟩⟩, hperiod⟩
    exact CoefficientBound.mono _ _ (fun _ => by exact_mod_cast NeZero.pos N) hε
      (Real.exp_le_exp.mpr hBC)

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_covered_common_factorization (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors), A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n M : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∃ ξ : W.family.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1 ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    (by omega) c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) ξ)) ∈
                    (fourFirstProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
              ∃ Λ : Subgroup W.family.model.filtration.Group, Λ ≤ W.family.model.lattice ∧
                (Λ.subgroupOf W.family.model.lattice).Characteristic ∧
                (Λ.subgroupOf W.family.model.lattice).Normal ∧
                (Λ.subgroupOf W.family.model.lattice).FiniteIndex ∧
                (Λ.relIndex W.family.model.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
                ∃ (K : ℕ) (hK : 0 < K)
                  (hin : scaledIntegerGrid K ⊆ bchSubgroupCoordinates W.family.model.basis Λ)
                  (hout : bchSubgroupCoordinates W.family.model.basis Λ ⊆ denominatorGrid K),
                  (W.family.rank.withLattice Λ K hK hin hout).ComplexityLE ((p + C) ^ C) ∧
              ∀ h ∈ A.shifts, ∃ ε γ v : W.family.model.filtration.realification.PolynomialOrbit
                  (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 γ = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 v = 1 ∧
                CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                  (Real.exp ((p + C) ^ C)) ε.log ∧
                CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ.log ∧
                ε * ξ * v * γ = W.family.orbit h ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    (by omega) c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) v)) ∈
                    (fourDependentProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
                (∃ y : ZMod N,
                  ∃ U : (W.family.model.withLattice Λ K hK hin hout).UnitVerticalObservable
                      ((W.family.rank.withLattice Λ K hK hin hout).realSubgroup s r)
                      (Fin W.family.outputDim) ((p + C) ^ C),
                    U.frequency = W.family.vertical.frequency ∧
                    (∀ (i : Fin W.family.outputDim) (x : ZMod N), U.observable i (QuotientGroup.mk
                      (W.family.model.filtration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v))) =
                      W.family.model.frozenCyclicOrbitValue
                        (W.family.vertical.observable i) ε (ξ * v) γ y x) ∧
                    Nonempty (NativeVectorCorrelation (s - 1) N ((p + C) ^ C)
                      (W.replacedRankResidual h (fun i x => U.observable i (QuotientGroup.mk
                        (W.family.model.filtration.realification.polynomialOrbitEval
                          (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v))))))) ∧
                ∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ) : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)) ∧
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ)⁻¹ : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)⁻¹) := by
  obtain ⟨a, _, hfactor⟩ := exists_native_frozen_common_factorization s hs
  obtain ⟨b, _, hcover⟩ := exists_native_frozen_orbit_cover s 1
  obtain ⟨C, hC, hbudget⟩ := exists_frozen_common_factorization_budget a b
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let B := (p + a) ^ a
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  obtain ⟨hBC, hCC⟩ := hbudget p hp
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB, R, D, A,
      hAW, hdensity, n, M, hn, hnB, hM, hMB, hproj, ξ, hξ₀, hfirst, hsplit⟩ :=
    hfactor W hF c τ hG ((Real.exp_le_exp.mpr hBC).trans hN)
  have hpB : p ≤ B + 2 := (hpq.trans (hqP.trans hPB)).trans (by linarith)
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, K, hK, hin, hout, hRank, hU⟩ :=
    hcover (I := Fin W.family.outputDim) (N := N) W.family.model W.family.rank
      (B + 2) (by linarith) (W.family.complexity.mono W.family.rank hpB)
      n hn (hnB.trans (Real.exp_le_exp.mpr (by linarith)))
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB.trans hBC, R, D, A,
    hAW, ?_, n, M, hn, hnB.trans (Real.exp_le_exp.mpr hBC), hM,
    hMB.trans (Real.exp_le_exp.mpr hBC), hproj, ξ, hξ₀, hfirst,
    Λ, hΛ, hchar, hnormal, hfinite, hindex.trans (Real.exp_le_exp.mpr hCC),
    K, hK, hin, hout, hRank.mono _ hCC, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hBC))
      (Nat.cast_nonneg _)).trans hdensity
  · intro h hh
    obtain ⟨ε, γ, v, hε₀, hγ₀, hv₀, hε, hγ, heq, hdep, ⟨y, _, V⟩, hperiod⟩ := hsplit h hh
    have hε' : CoefficientBound (W.family.model.basis.baseChange ℝ)
        (fun _ : Unit => (N : ℝ)) (Real.exp (((B + 2) + 2) ^ 1)) ε.log :=
      CoefficientBound.mono _ _ (fun _ => by exact_mod_cast NeZero.pos N) hε
        (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
    obtain ⟨U, hfreq, hval⟩ := hU (W.family.vertical.mono hpB) ε γ hε' hγ y
    let U' := U.mono hCC
    have heval (i : Fin W.family.outputDim) (x : ZMod N) :
        U'.observable i (QuotientGroup.mk
          (W.family.model.filtration.realification.polynomialOrbitEval
            (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v))) =
        W.family.model.frozenCyclicOrbitValue (W.family.vertical.observable i) ε (ξ * v) γ y x :=
      hval i _
    have hfun : W.replacedRankResidual h (fun i x => U'.observable i (QuotientGroup.mk
          (W.family.model.filtration.realification.polynomialOrbitEval
            (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v)))) =
        W.replacedRankResidual h (fun i x => W.family.model.frozenCyclicOrbitValue
          (W.family.vertical.observable i) ε (ξ * v) γ y x) := by
      apply congrArg (W.replacedRankResidual h)
      funext i x
      exact heval i x
    refine ⟨ε, γ, v, hε₀, hγ₀, hv₀, ?_, hγ, heq, hdep, ⟨y, U', hfreq, heval, ?_⟩, hperiod⟩
    · exact CoefficientBound.mono _ _ (fun _ => by exact_mod_cast NeZero.pos N) hε
        (Real.exp_le_exp.mpr hBC)
    · rw [hfun]
      exact ⟨(Classical.choice V).mono hBC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NativeFreePolynomialLifts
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

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)
  {Q : ℝ} (B : D.CoefficientBases Q)

noncomputable def coefficientFreeRealFiltration :
    NilpotentLieFiltration (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) s :=
  D.coefficientFreeFiltration.associatedDegree.realification

theorem CoefficientBases.exists_commonFreePolynomialOrbit
    (g : W.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : W.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (hcoeff : ∀ d : Fin s, coefficients g.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ) :
    ∃ u : D.coefficientFreeRealFiltration.PolynomialOrbit (fun _ : Unit => 1),
      D.coefficientFreeRealFiltration.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
      (∀ d : Fin s, coefficients u.log (Finsupp.single () (d.val + 1)) ∈
        (D.commonFreeSpan d).baseChange ℝ) ∧
      VectorPolynomial.map ((realificationLieHom (B.freeEvaluation D)).toLinearMap.restrictScalars ℚ)
        u.log = g.log ∧
      ∀ x : Unit → ℤ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.coefficientFreeFiltration.associatedDegree.lowerCentralSeries_eq_bot)
        (hM := W.model.filtration.lowerCentralSeries_eq_bot) (B.freeEvaluation D)
        (D.coefficientFreeRealFiltration.polynomialOrbitEval (fun _ : Unit => 1) x u) =
          W.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x g := by
  let v (d : Fin s) := B.realCommonFreeLift D d
    ⟨coefficients g.log (Finsupp.single () (d.val + 1)), hcoeff d⟩
  have hvspan (d : Fin s) : v d ∈ (D.commonFreeSpan d).baseChange ℝ :=
    B.realCommonFreeLift_mem D d _
  have hv (d : Fin s) : v d ∈ D.coefficientFreeRealFiltration.layer (d.val + 1) := by
    change v d ∈ (D.coefficientFreeFiltration.layer (d.val + 1) 0).baseChange ℝ
    rw [D.coefficientFreeFiltration.rank_zero_eq_one]
    exact Submodule.baseChange_mono ℝ (D.commonFreeSpan_le_layer d) (hvspan d)
  let π := (realificationLieHom (B.freeEvaluation D)).toLinearMap.restrictScalars ℚ
  have hπ (d : Fin s) : π (v d) = coefficients g.log (Finsupp.single () (d.val + 1)) :=
    B.realEvaluation_commonFreeLift D d _
  obtain ⟨u, hu, hu0, humap, hueval⟩ :=
    D.coefficientFreeRealFiltration.exists_positiveUnivariate_orbit_lift
      W.model.filtration.realification π g hg v hv hπ
  refine ⟨u, hu0, ?_, humap, ?_⟩
  · intro d
    rw [hu, positiveUnivariate_coefficient]
    exact hvspan d
  · intro x
    apply NilpotentLieBCHGroup.ext
    exact hueval x

theorem CoefficientBases.exists_dependentFreePolynomialOrbit
    (g : W.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : W.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (hcoeff : ∀ d : Fin s, coefficients g.log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ) :
    ∃ u : D.coefficientFreeRealFiltration.PolynomialOrbit (fun _ : Unit => 1),
      D.coefficientFreeRealFiltration.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
      (∀ d : Fin s, coefficients u.log (Finsupp.single () (d.val + 1)) ∈
        (D.dependentFreeSpan d).baseChange ℝ) ∧
      VectorPolynomial.map ((realificationLieHom (B.freeEvaluation D)).toLinearMap.restrictScalars ℚ)
        u.log = g.log ∧
      ∀ x : Unit → ℤ, NilpotentLieBCHGroup.realificationMap
        (hnil := D.coefficientFreeFiltration.associatedDegree.lowerCentralSeries_eq_bot)
        (hM := W.model.filtration.lowerCentralSeries_eq_bot) (B.freeEvaluation D)
        (D.coefficientFreeRealFiltration.polynomialOrbitEval (fun _ : Unit => 1) x u) =
          W.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x g := by
  let v (d : Fin s) := B.realDependentFreeLift D d
    ⟨coefficients g.log (Finsupp.single () (d.val + 1)), hcoeff d⟩
  have hvspan (d : Fin s) : v d ∈ (D.dependentFreeSpan d).baseChange ℝ :=
    B.realDependentFreeLift_mem D d _
  have hv (d : Fin s) : v d ∈ D.coefficientFreeRealFiltration.layer (d.val + 1) := by
    change v d ∈ (D.coefficientFreeFiltration.layer (d.val + 1) 0).baseChange ℝ
    rw [D.coefficientFreeFiltration.rank_zero_eq_one]
    exact Submodule.baseChange_mono ℝ (D.dependentFreeSpan_le_layer d) (hvspan d)
  let π := (realificationLieHom (B.freeEvaluation D)).toLinearMap.restrictScalars ℚ
  have hπ (d : Fin s) : π (v d) = coefficients g.log (Finsupp.single () (d.val + 1)) :=
    B.realEvaluation_dependentFreeLift D d _
  obtain ⟨u, hu, hu0, humap, hueval⟩ :=
    D.coefficientFreeRealFiltration.exists_positiveUnivariate_orbit_lift
      W.model.filtration.realification π g hg v hv hπ
  refine ⟨u, hu0, ?_, humap, ?_⟩
  · intro d
    rw [hu, positiveUnivariate_coefficient]
    exact hvspan d
  · intro x
    apply NilpotentLieBCHGroup.ext
    exact hueval x

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial NilpotentLieBCHGroup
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
  (F : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
  (T : F.DegreeRankStructure r) (hT : T.filtration = D.coefficientFreeFiltration)

include T hT

theorem coefficientFreeRealFiltration_eq_native :
    D.coefficientFreeRealFiltration = F.filtration.realification := by
  apply congrArg NilpotentLieFiltration.realification
  exact (congrArg DegreeRankLieFiltration.associatedDegree hT).symm.trans T.associated

variable {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.exists_native_commonFreePolynomialOrbit
    (g : W.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : W.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (hcoeff : ∀ d : Fin s, coefficients g.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ) :
    ∃ u : F.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      F.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
      (∀ d : Fin s, coefficients u.log (Finsupp.single () (d.val + 1)) ∈
        (D.commonFreeSpan d).baseChange ℝ) ∧
      VectorPolynomial.map ((realificationLieHom (B.freeEvaluation D)).toLinearMap.restrictScalars ℚ)
        u.log = g.log ∧
      ∀ x : Unit → ℤ, realificationMap
        (hnil := F.filtration.lowerCentralSeries_eq_bot)
        (hM := W.model.filtration.lowerCentralSeries_eq_bot) (B.freeEvaluation D)
        (F.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u) =
          W.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x g := by
  obtain ⟨u, hu0, huc, humap, hueval⟩ := B.exists_commonFreePolynomialOrbit D g hg hcoeff
  let hF := D.coefficientFreeRealFiltration_eq_native F T hT
  let u' := D.coefficientFreeRealFiltration.orbitEquivOfEq hF (fun _ : Unit => 1) u
  have hlog : u'.log = u.log :=
    D.coefficientFreeRealFiltration.orbitEquivOfEq_log hF _ u
  have heval (x : Unit → ℤ) :
      F.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u' =
        D.coefficientFreeRealFiltration.polynomialOrbitEval (fun _ : Unit => 1) x u :=
    D.coefficientFreeRealFiltration.orbitEquivOfEq_eval hF _ u x
  refine ⟨u', (heval 0).trans hu0, ?_, ?_, ?_⟩
  · simpa only [hlog] using huc
  · simpa only [hlog] using humap
  · intro x
    rw [heval]
    exact hueval x

theorem CoefficientBases.exists_native_dependentFreePolynomialOrbit
    (g : W.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : W.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (hcoeff : ∀ d : Fin s, coefficients g.log (Finsupp.single () (d.val + 1)) ∈
      (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ) :
    ∃ u : F.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      F.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 u = 1 ∧
      (∀ d : Fin s, coefficients u.log (Finsupp.single () (d.val + 1)) ∈
        (D.dependentFreeSpan d).baseChange ℝ) ∧
      VectorPolynomial.map ((realificationLieHom (B.freeEvaluation D)).toLinearMap.restrictScalars ℚ)
        u.log = g.log ∧
      ∀ x : Unit → ℤ, realificationMap
        (hnil := F.filtration.lowerCentralSeries_eq_bot)
        (hM := W.model.filtration.lowerCentralSeries_eq_bot) (B.freeEvaluation D)
        (F.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u) =
          W.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x g := by
  obtain ⟨u, hu0, huc, humap, hueval⟩ := B.exists_dependentFreePolynomialOrbit D g hg hcoeff
  let hF := D.coefficientFreeRealFiltration_eq_native F T hT
  let u' := D.coefficientFreeRealFiltration.orbitEquivOfEq hF (fun _ : Unit => 1) u
  have hlog : u'.log = u.log :=
    D.coefficientFreeRealFiltration.orbitEquivOfEq_log hF _ u
  have heval (x : Unit → ℤ) :
      F.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) x u' =
        D.coefficientFreeRealFiltration.polynomialOrbitEval (fun _ : Unit => 1) x u :=
    D.coefficientFreeRealFiltration.orbitEquivOfEq_eval hF _ u x
  refine ⟨u', (heval 0).trans hu0, ?_, ?_, ?_⟩
  · simpa only [hlog] using huc
  · simpa only [hlog] using humap
  · intro x
    rw [heval]
    exact hueval x

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeSharedFreeFamily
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

variable {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem exists_coefficient_bases (hP : 0 ≤ P) (hbP : b ≤ P) :
    Nonempty (D.CoefficientBases (coefficientSpaceBasisBudget P)) := by
  classical
  choose c hc e he using fun d : Fin s =>
    D.exists_coefficient_space_bases hP hbP
      ⟨d.val + 1, Nat.succ_lt_succ d.isLt⟩ (Nat.succ_pos d.val)
  exact ⟨⟨c, e, hc, he⟩⟩

theorem exists_controlled_coefficient_bases :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {s r N : ℕ} [NeZero N] {b p q P : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P), 0 ≤ P → b ≤ P → Nonempty (D.CoefficientBases ((P + C) ^ C)) := by
  obtain ⟨C, hC, hbound⟩ := coefficientSpaceBasisBudget_bound
  refine ⟨C, hC, ?_⟩
  intro s r N _ b p q P W out H R D hP hbP
  obtain ⟨B⟩ := D.exists_coefficient_bases hP hbP
  exact ⟨B.mono D (hbound P hP)⟩

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_common_free_model (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P M : ℝ}
      {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases M)
      (E : RationalFilteredNilmanifold W.L s W.dim) (S : E.DegreeRankStructure r),
      S.filtration = W.rank.filtration → E.basis = W.model.basis →
      0 ≤ M → S.ComplexityLE M → ∀ (I : Type*) [Fintype I]
      (U : E.UnitVerticalObservable (S.realSubgroup s r) I M),
      ∃ F : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
          (finrank ℚ D.CoefficientFreeLieAlgebra),
        ∃ T : F.DegreeRankStructure r,
          T.filtration = D.coefficientFreeFiltration ∧
          T.ComplexityLE ((M + C) ^ C) ∧ IsCentralLieBasis F.basis ∧
          Nonempty (FreeCoordinateFrame F.basis ((M + C) ^ C)) ∧
          (∀ i j, rationalLogHeight (E.basis.repr (B.freeEvaluation D (F.basis j)) i) ≤ (M + C) ^ C) ∧
          F.lattice ≤ E.lattice.comap (mapOfSteps
            (hL := F.filtration.lowerCentralSeries_eq_bot)
            (hM := E.filtration.lowerCentralSeries_eq_bot) (B.freeEvaluation D)) ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 F.basis
           ∃ V : F.UnitVerticalObservable (T.realSubgroup s r) I ((M + C) ^ C),
             V.frequency = U.frequency.comp (B.freeEvaluation D).toLinearMap ∧
             ∀ i x, V.observable i (QuotientGroup.mk x) =
               U.observable i (QuotientGroup.mk (realificationMap
                 (hnil := F.filtration.lowerCentralSeries_eq_bot)
                 (hM := E.filtration.lowerCentralSeries_eq_bot) (B.freeEvaluation D) x))) := by
  obtain ⟨a, _, hfree⟩ := exists_native_free_unit_observable s
  let K₀ : Polynomial ℕ := Polynomial.C (2 * s + 1) * Polynomial.X + 1
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((K₀ + Polynomial.C a) ^ a)
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P M W out H R D B E S hS hE hM hcomplex I _ U
  let K := ((2 * s + 1 : ℕ) : ℝ) * M + 1
  have hcoef : (1 : ℝ) ≤ (2 * s + 1 : ℕ) := by exact_mod_cast (show 1 ≤ 2 * s + 1 by omega)
  have hMK : M ≤ K := by dsimp only [K]; nlinarith
  have hK : 0 ≤ K := hM.trans hMK
  have hdim : (W.dim : ℝ) ≤ M := hcomplex.1.1
  have hcard : (Fintype.card D.CoefficientAlphabet : ℝ) ≤ K := by
    calc
      _ ≤ (2 : ℝ) * s * W.dim := by exact_mod_cast D.coefficientAlphabet_card
      _ ≤ (2 : ℝ) * s * M := mul_le_mul_of_nonneg_left hdim (by positivity)
      _ ≤ K := by dsimp only [K]; push_cast; nlinarith
  have hbound : (K + a) ^ a ≤ (M + C) ^ C := by
    simpa [K₀, K, Polynomial.eval₂_pow] using hbudget M hM
  have hgen (x : D.CoefficientAlphabet) :
      B.generator D x ∈ S.filtration.layer (D.coefficientWeight x) 0 := by
    rw [hS]
    exact B.generator_mem_layer D x
  have hheight (x : D.CoefficientAlphabet) (i : Fin W.dim) :
      rationalLogHeight (E.basis.repr (B.generator D x) i) ≤ K := by
    rw [hE]
    exact (B.generator_height D x i).trans hMK
  obtain ⟨F, T, hT, hTc, hcentral, ⟨frame⟩, hmatrix, hlattice, hV⟩ :=
    hfree D.CoefficientAlphabet W.L I r W.dim W.rank.filtration.rank_le_degree E S
      D.coefficientWeight D.coefficientWeight_pos (B.generator D) hgen K hK hcard
      (hcomplex.mono S hMK) hheight (U.mono hMK)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 F.basis
  obtain ⟨V, hfreq, hobs⟩ := hV
  have heval : FreeDegreeRankLieAlgebra.lift S.filtration D.coefficientWeight
      D.coefficientWeight_pos (B.generator D) hgen = B.freeEvaluation D := by
    apply FreeDegreeRankLieAlgebra.hom_ext
    intro x
    exact (FreeDegreeRankLieAlgebra.lift_of _ _ _ _ _ x).trans
      (B.freeEvaluation_generator D x).symm
  rw [heval] at hmatrix hlattice hfreq hobs
  refine ⟨F, T, hT, hTc.mono T hbound, hcentral,
    ⟨frame.mono hbound⟩, (fun i j => (hmatrix i j).trans hbound), hlattice, ?_⟩
  exact ⟨V.mono hbound, hfreq, hobs⟩

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_shared_common_factorization (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {κ : Type*} {r N : ℕ} [NeZero N] {p : ℝ} {F : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p F), (∀ x, ‖F x‖ ≤ 1) →
      ∀ (c : Basis κ ℚ W.family.L) (τ : κ → ℕ)
        (hG : ∀ j, W.family.rank.filtration.associatedDegree.layer j =
          Submodule.span ℚ (c '' {i | j ≤ τ i})),
        Real.exp ((p + C) ^ C) ≤ N →
        let α : Fin s → Unit →₀ ℕ := fun d => Finsupp.single () (d.val + 1)
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (A : D.SparseAnchors), A.shifts ⊆ W.shifts ∧
            Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (A.shifts.card : ℝ) ∧
            ∃ n M : ℕ, 0 < n ∧ (n : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              0 < M ∧ (M : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
              (∀ t (ht : t ∈ D.quadruples), (D.witness t ht).projectedDenominator ∣ n) ∧
              ∃ ξ : W.family.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1 ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    (by omega) c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) ξ)) ∈
                    (fourFirstProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
              ∃ H' : Finset (ZMod N), H' ⊆ A.shifts ∧ H'.Nonempty ∧
                Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H'.card : ℝ) ∧
              ∃ Λ : Subgroup W.family.model.filtration.Group, Λ ≤ W.family.model.lattice ∧
                (Λ.subgroupOf W.family.model.lattice).Characteristic ∧
                (Λ.subgroupOf W.family.model.lattice).Normal ∧
                (Λ.subgroupOf W.family.model.lattice).FiniteIndex ∧
                (Λ.relIndex W.family.model.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
                ∃ (K : ℕ) (hK : 0 < K)
                  (hin : scaledIntegerGrid K ⊆ bchSubgroupCoordinates W.family.model.basis Λ)
                  (hout : bchSubgroupCoordinates W.family.model.basis Λ ⊆ denominatorGrid K),
                  (W.family.rank.withLattice Λ K hK hin hout).ComplexityLE ((p + C) ^ C) ∧
              ∃ U : (W.family.model.withLattice Λ K hK hin hout).UnitVerticalObservable
                  ((W.family.rank.withLattice Λ K hK hin hout).realSubgroup s r)
                  (Fin W.family.outputDim) ((p + C) ^ C),
                U.frequency = W.family.vertical.frequency ∧
              ∀ h ∈ H', ∃ ε γ v : W.family.model.filtration.realification.PolynomialOrbit
                  (fun _ : Unit => 1),
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ε = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 γ = 1 ∧
                W.family.model.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 v = 1 ∧
                CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
                  (Real.exp ((p + C) ^ C)) ε.log ∧
                CoefficientGrid (W.family.model.basis.baseChange ℝ) n γ.log ∧
                ε * ξ * v * γ = W.family.orbit h ∧
                (∀ d (hd : Finsupp.weight (fun _ : Unit => 1) (α d) ≤ s),
                  Multiplicative.toAdd (W.family.rank.filtration.nativeHorizontalCoefficientHom
                    (by omega) c τ hG (fun _ : Unit => 1) (α d)
                    (W.family.rank.orbitEquiv (fun _ : Unit => 1) v)) ∈
                    (fourDependentProjection (D.horizontal
                      ⟨Finsupp.weight (fun _ : Unit => 1) (α d), Nat.lt_succ_of_le hd⟩)).baseChange ℝ) ∧
                Nonempty (NativeVectorCorrelation (s - 1) N ((p + C) ^ C)
                  (W.replacedRankResidual h (fun i x => U.observable i (QuotientGroup.mk
                    (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v)))))) ∧
                ∀ x y : Unit → ℤ, (∀ j, (M : ℤ) ∣ x j - y j) →
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ) : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)) ∧
                  ((QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                    (fun _ : Unit => 1) x γ)⁻¹ : W.family.model.Space) =
                    QuotientGroup.mk (W.family.model.filtration.realification.polynomialOrbitEval
                      (fun _ : Unit => 1) y γ)⁻¹) := by
  obtain ⟨a, _, hfactor⟩ := exists_native_frozen_common_factorization s hs
  obtain ⟨b, _, hshared⟩ := exists_native_shared_frozen_orbit_correlations s 1
  let B₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (B₀ + (B₀ + 2 + Polynomial.C b) ^ b + 2)
  refine ⟨C, hC, ?_⟩
  intro κ r N _ p F W hF c τ hG hN α
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let B := (p + a) ^ a
  let T := (B + 2 + b) ^ b
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hcost : B + T + 2 ≤ (p + C) ^ C := by
    simpa [B₀, B, T, Polynomial.eval₂_pow] using hbudget p hp
  have hBC : B ≤ (p + C) ^ C := by linarith
  have hTC : T ≤ (p + C) ^ C := by linarith
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB, R, D, A,
      hAW, hdensity, n, M, hn, hnB, hM, hMB, hproj, ξ, hξ₀, hfirst, hsplit⟩ :=
    hfactor W hF c τ hG ((Real.exp_le_exp.mpr hBC).trans hN)
  have hpB : p ≤ B + 2 := (hpq.trans (hqP.trans hPB)).trans (by linarith)
  have hA : A.shifts.Nonempty := by
    have hcard : (0 : ℝ) < Fintype.card (ZMod N) := by exact_mod_cast Fintype.card_pos
    have hpos := (mul_pos (Real.exp_pos (-B)) hcard).trans_le hdensity
    exact Finset.card_pos.mp (by exact_mod_cast hpos)
  have hdata (h : {h // h ∈ A.shifts}) := hsplit h h.property
  choose ε γ v hε₀ hγ₀ hv₀ hε hγ heq hdep hy hperiod using hdata
  choose y _hunit V using hy
  let ε' (h : ZMod N) := if hh : h ∈ A.shifts then ε ⟨h, hh⟩ else 1
  let γ' (h : ZMod N) := if hh : h ∈ A.shifts then γ ⟨h, hh⟩ else 1
  let v' (h : ZMod N) := if hh : h ∈ A.shifts then v ⟨h, hh⟩ else 1
  let y' (h : ZMod N) := if hh : h ∈ A.shifts then y ⟨h, hh⟩ else 0
  have hε' (h : ZMod N) (hh : h ∈ A.shifts) :
      CoefficientBound (W.family.model.basis.baseChange ℝ) (fun _ : Unit => (N : ℝ))
        (Real.exp (((B + 2) + 2) ^ 1)) (ε' h).log := by
    simp only [ε', dite_eq_left hh]
    exact CoefficientBound.mono _ _ (fun _ => by exact_mod_cast NeZero.pos N) (hε ⟨h, hh⟩)
      (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  have hγ' (h : ZMod N) (hh : h ∈ A.shifts) :
      CoefficientGrid (W.family.model.basis.baseChange ℝ) n (γ' h).log := by
    simpa only [γ', dite_eq_left hh] using hγ ⟨h, hh⟩
  have hcorr (h : ZMod N) (hh : h ∈ A.shifts) :
      Nonempty (NativeVectorCorrelation (s - 1) N (B + 2)
        (W.replacedRankResidual h (fun i x => W.family.model.frozenCyclicOrbitValue
          (W.family.vertical.observable i) (ε' h) (ξ * v' h) (γ' h) (y' h) x))) := by
    simpa only [ε', γ', v', y', dite_eq_left hh] using
      (show Nonempty _ from ⟨(Classical.choice (V ⟨h, hh⟩)).mono (show B ≤ B + 2 by linarith)⟩)
  obtain ⟨Λ, hΛ, hchar, hnormal, hfinite, hindex, K, hK, hin, hout,
      hRank, H', hsub, hnonempty, hdense, U, hfreq, hU⟩ :=
    hshared W hF (show 0 ≤ B + 2 by linarith) hpB n hn
      (hnB.trans (Real.exp_le_exp.mpr (by linarith)))
      A.shifts ε' γ' (fun h => ξ * v' h) y' hA hε' hγ' hcorr
  have hdense' : Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H'.card : ℝ) := by
    calc
      _ ≤ Real.exp (-(B + T)) * Fintype.card (ZMod N) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)
      _ = Real.exp (-T) * (Real.exp (-B) * Fintype.card (ZMod N)) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-T) * A.shifts.card := mul_le_mul_of_nonneg_left hdensity (Real.exp_pos _).le
      _ ≤ _ := hdense
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPB.trans hBC, R, D, A,
    hAW, ?_, n, M, hn, hnB.trans (Real.exp_le_exp.mpr hBC), hM,
    hMB.trans (Real.exp_le_exp.mpr hBC), hproj, ξ, hξ₀, hfirst,
    H', hsub, hnonempty, hdense', Λ, hΛ, hchar, hnormal, hfinite,
    hindex.trans (Real.exp_le_exp.mpr hTC), K, hK, hin, hout, hRank.mono _ hTC,
    U.mono hTC, hfreq, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hBC))
      (Nat.cast_nonneg _)).trans hdensity
  · intro h hh
    let h' : {h // h ∈ A.shifts} := ⟨h, hsub hh⟩
    refine ⟨ε h', γ h', v h', hε₀ h', hγ₀ h', hv₀ h', ?_, hγ h', heq h', hdep h', ?_, hperiod h'⟩
    · exact CoefficientBound.mono _ _ (fun _ => by exact_mod_cast NeZero.pos N) (hε h')
        (Real.exp_le_exp.mpr hBC)
    · simpa only [v', dite_eq_left (hsub hh), h', UnitVerticalObservable.mono] using
        (show Nonempty _ from ⟨(Classical.choice (hU h hh)).mono hTC⟩)

end Erdos3

end

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct BigOperators

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_shared_free_family (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
        Real.exp ((p + C) ^ C) ≤ N →
        ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
          H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
          p ≤ q ∧ q ≤ P ∧ P ≤ (p + C) ^ C ∧
          ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
            (B : D.CoefficientBases ((p + C) ^ C))
            (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
              (finrank ℚ D.CoefficientFreeLieAlgebra))
            (T : E.DegreeRankStructure r),
            T.filtration = D.coefficientFreeFiltration ∧
            T.ComplexityLE ((p + C) ^ C) ∧ IsCentralLieBasis E.basis ∧
            Nonempty (FreeCoordinateFrame E.basis ((p + C) ^ C)) ∧
            (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
             letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
               IsModuleTopology.isTopologicalAddGroup ℝ _
             letI := realification_moduleTopology_t2 E.basis
             ∃ V : E.UnitVerticalObservable (T.realSubgroup s r)
                 (Fin W.family.outputDim) ((p + C) ^ C),
               V.frequency = B.freeFrequency D ∧
               ∃ ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
                 E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1 ∧
                 (∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
                   (D.commonFreeSpan d).baseChange ℝ) ∧
                 ∃ H' : Finset (ZMod N), H' ⊆ H ∧ H' ⊆ W.shifts ∧ H'.Nonempty ∧
                   CyclicShortShiftSet H' ∧
                   Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H'.card : ℝ) ∧
                   ∀ h ∈ H', ∃ v : E.filtration.realification.PolynomialOrbit
                       (fun _ : Unit => 1),
                     E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 v = 1 ∧
                     (∀ d : Fin s, coefficients v.log (Finsupp.single () (d.val + 1)) ∈
                       (D.dependentFreeSpan d).baseChange ℝ) ∧
                     Nonempty (NativeVectorCorrelation (s - 1) N ((p + C) ^ C)
                       (W.replacedRankResidual h (fun i x => V.observable i (QuotientGroup.mk
                         (E.filtration.realification.polynomialOrbitEval
                           (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v))))))) := by
  obtain ⟨a, _, hshared⟩ := exists_native_shared_common_factorization s hs
  obtain ⟨b, _, hbases⟩ := NativeRankRelation.CommonData.exists_controlled_coefficient_bases
  obtain ⟨e, _, hfree⟩ := NativeRankRelation.CommonData.exists_native_common_free_model s
  let A₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let M₀ : Polynomial ℕ := A₀ + (A₀ + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (M₀ + (M₀ + Polynomial.C e) ^ e)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf hN
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  obtain ⟨c, τ, _, _, _, hLayers, _⟩ :=
    W.family.model.exists_controlled_adapted_basis hp W.family.complexity.1
  have hG (j : ℕ) : W.family.rank.filtration.associatedDegree.layer j =
      Submodule.span ℚ (c '' {i | j ≤ τ i}) := by
    rw [W.family.rank.associated]
    exact hLayers j
  let A := (p + a) ^ a
  let M := A + (A + b) ^ b
  let Q := (M + e) ^ e
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAB : 0 ≤ (A + b) ^ b := by positivity
  have hM : 0 ≤ M := add_nonneg hA hAB
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hAM : A ≤ M := le_add_of_nonneg_right hAB
  have hMC : M ≤ (p + C) ^ C := by
    have h : M + Q ≤ (p + C) ^ C := by
      simpa [A₀, M₀, A, M, Q, Polynomial.eval₂_pow] using hbudget p hp
    exact (le_add_of_nonneg_right hQ).trans h
  have hQC : Q ≤ (p + C) ^ C := by
    have h : M + Q ≤ (p + C) ^ C := by
      simpa [A₀, M₀, A, M, Q, Polynomial.eval₂_pow] using hbudget p hp
    exact (le_add_of_nonneg_left hM).trans h
  have hAC := hAM.trans hMC
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA, R, D, anchors,
      hanchors, _hdensity, n, m, _hn, _hnA, _hm, _hmA, _hproj, ξ, hξ0, hcommon,
      H', hsub, hnonempty, hdense, Λ, _hΛ, _hchar, _hnormal, _hfinite, _hindex,
      k, hk, hin, hout, hRank, U, hfreq, hfactor⟩ :=
    hshared W hf c τ hG ((Real.exp_le_exp.mpr hAC).trans hN)
  have hP : 0 ≤ P := hp.trans (hpq.trans hqP)
  obtain ⟨B₀⟩ := hbases D hP (hpq.trans hqP)
  have hBM : (P + b) ^ b ≤ M := by
    calc
      (P + b) ^ b ≤ (A + b) ^ b :=
        pow_le_pow_left₀ (by positivity) (by change P + (b : ℝ) ≤ A + b; linarith) b
      _ ≤ M := le_add_of_nonneg_left hA
  let B := B₀.mono D hBM
  obtain ⟨E, T, hT, hTc, hcentral, ⟨frame⟩, _hmatrix, _hlattice, hV⟩ :=
    hfree D B (W.family.model.withLattice Λ k hk hin hout)
      (W.family.rank.withLattice Λ k hk hin hout) rfl rfl hM
      (hRank.mono _ hAM) (Fin W.family.outputDim) (U.mono hAM)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  obtain ⟨V, hVfreq, hVobs⟩ := hV
  have hdegree (d : Fin s) :
      Finsupp.weight (fun _ : Unit => 1) (Finsupp.single () (d.val + 1)) ≤ s := by
    simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using Nat.succ_le_of_lt d.isLt
  have hξcoeff (d : Fin s) : coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
      (D.commonCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ := by
    have h := (D.native_coefficient_mem_common (by omega) c τ hG (fun _ : Unit => 1)
      (Finsupp.single () (d.val + 1)) (hdegree d) ξ).mpr (hcommon d (hdegree d))
    simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using h
  obtain ⟨ξ', hξ'0, hξ'coeff, _hξ'log, hξ'eval⟩ :=
    B.exists_native_commonFreePolynomialOrbit D E T hT ξ hξ0 hξcoeff
  have hH'H : H' ⊆ H := hsub.trans anchors.shifts_subset
  refine ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA.trans hAC, R, D,
    B.mono D hMC, E, T, hT, hTc.mono T hQC, hcentral, ⟨frame.mono hQC⟩, V.mono hQC, ?_, ξ', hξ'0,
    hξ'coeff, H', hH'H, hsub.trans hanchors, hnonempty,
    (fun x hx y hy => hshort x (hH'H hx) y (hH'H hy)), ?_, ?_⟩
  · change V.frequency = W.family.vertical.frequency.comp (B.freeEvaluation D).toLinearMap
    change V.frequency = U.frequency.comp (B.freeEvaluation D).toLinearMap at hVfreq
    rw [hfreq] at hVfreq
    exact hVfreq
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hAC))
      (Nat.cast_nonneg _)).trans hdense
  · intro h hh
    obtain ⟨ε, γ, v, _hε0, _hγ0, hv0, _hε, _hγ, _heq, hdep, hcorr, _hperiod⟩ := hfactor h hh
    have hvcoeff (d : Fin s) : coefficients v.log (Finsupp.single () (d.val + 1)) ∈
        (D.dependentCoefficientSpace ⟨d.val + 1, by omega⟩).baseChange ℝ := by
      have h := (D.native_coefficient_mem_dependent (by omega) c τ hG (fun _ : Unit => 1)
        (Finsupp.single () (d.val + 1)) (hdegree d) v).mpr (hdep d (hdegree d))
      simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using h
    obtain ⟨v', hv'0, hv'coeff, _hv'log, hv'eval⟩ :=
      B.exists_native_dependentFreePolynomialOrbit D E T hT v hv0 hvcoeff
    refine ⟨v', hv'0, hv'coeff, ?_⟩
    have hvalue (i : Fin W.family.outputDim) (x : ZMod N) :
        (V.mono hQC).observable i (QuotientGroup.mk
          (E.filtration.realification.polynomialOrbitEval
            (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ' * v'))) =
        U.observable i (QuotientGroup.mk
          (W.family.model.filtration.realification.polynomialOrbitEval
            (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v))) := by
      change V.observable i _ = _
      rw [hVobs]
      change U.observable i _ = U.observable i _
      congr 2
      rw [map_mul, map_mul, hξ'eval, hv'eval, map_mul]
    have heq : (fun (i : Fin W.family.outputDim) (x : ZMod N) =>
        (V.mono hQC).observable i (QuotientGroup.mk
        (E.filtration.realification.polynomialOrbitEval
          (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ' * v')))) =
        (fun (i : Fin W.family.outputDim) (x : ZMod N) => U.observable i (QuotientGroup.mk
          (W.family.model.filtration.realification.polynomialOrbitEval
            (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v)))) :=
      funext fun i => funext (hvalue i)
    rw [heq]
    exact ⟨(Classical.choice hcorr).mono hAC⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativeSharedFreeRankRelation
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RationalFilteredNilmanifold VectorPolynomial
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_native_shared_free_rank_relation (s : ℕ) (hs : 2 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
      (W : NativeCorrelationStructure s r N p f), (∀ x, ‖f x‖ ≤ 1) →
      Real.exp ((p + C) ^ C) ≤ N →
      ∃ (A : ℝ) (hpA : p ≤ A), A ≤ (p + C) ^ C ∧
      ∃ (out : Fin W.family.outputDim) (H : Finset (ZMod N)) (q P : ℝ),
        H ⊆ W.shifts ∧ H.Nonempty ∧ CyclicShortShiftSet H ∧
        p ≤ q ∧ q ≤ P ∧ P ≤ A ∧
        ∃ (R : NativeRankRelation W.family out H q q) (D : R.CommonData P)
          (B : D.CoefficientBases A)
          (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
            (finrank ℚ D.CoefficientFreeLieAlgebra))
          (T : E.DegreeRankStructure r) (hT : T.ComplexityLE A),
          T.filtration = D.coefficientFreeFiltration ∧ IsCentralLieBasis E.basis ∧
          Nonempty (FreeCoordinateFrame E.basis A) ∧
          (letI := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
           letI : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
             IsModuleTopology.isTopologicalAddGroup ℝ _
           letI := realification_moduleTopology_t2 E.basis
           ∃ V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) A,
             V.frequency = B.freeFrequency D ∧
             ∃ (ξ : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
               (hξ : E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 ξ = 1),
               (∀ d : Fin s, coefficients ξ.log (Finsupp.single () (d.val + 1)) ∈
                 (D.commonFreeSpan d).baseChange ℝ) ∧
               ∃ H' : Finset (ZMod N), H' ⊆ H ∧ H' ⊆ W.shifts ∧ H'.Nonempty ∧
                 CyclicShortShiftSet H' ∧
                 Real.exp (-A) * Fintype.card (ZMod N) ≤ (H'.card : ℝ) ∧
                 ∃ (v : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
                   (hv : ∀ h, E.filtration.realification.polynomialOrbitEval
                     (fun _ : Unit => 1) 0 (v h) = 1),
                   (∀ h (d : Fin s), coefficients (v h).log (Finsupp.single () (d.val + 1)) ∈
                     (D.dependentFreeSpan d).baseChange ℝ) ∧
                   (∀ h ∈ H', Nonempty (NativeVectorCorrelation (s - 1) N A
                     (W.replacedRankResidual h (fun i x => V.observable i (QuotientGroup.mk
                       (E.filtration.realification.polynomialOrbitEval
                         (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v h))))))) ∧
                   (let U := W.replacementFamily E T hpA hT V (fun h => ξ * v h)
                     (fun h => by rw [map_mul, hξ, hv h, one_mul])
                    ∃ (out' : Fin U.outputDim) (H'' : Finset (ZMod N)) (q' : ℝ),
                      H'' ⊆ H' ∧ H''.Nonempty ∧ CyclicShortShiftSet H'' ∧
                      Real.exp (-((p + C) ^ C)) * Fintype.card (ZMod N) ≤ (H''.card : ℝ) ∧
                      A ≤ q' ∧ q' ≤ (p + C) ^ C ∧
                      ∃ R' : NativeRankRelation U out' H'' q' q',
                        Nonempty (R'.CommonData ((p + C) ^ C)))) := by
  obtain ⟨a, _, hfree⟩ := exists_native_shared_free_family s hs
  obtain ⟨c, _, hrelation⟩ := exists_native_common_rank_relation s (by omega)
  let A₀ : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ :=
    exists_natPolynomial_eval_budget (A₀ + (A₀ + Polynomial.C c) ^ c)
  refine ⟨C, hC, ?_⟩
  intro r N _ p f W hf hN
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.family.dim).trans W.family.complexity.1.1
  let A := (p + a) ^ a
  let Z := (A + c) ^ c
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hAZ : A + Z ≤ (p + C) ^ C := by
    simpa [A₀, A, Z, Polynomial.eval₂_pow] using hbudget p hp
  have hAC : A ≤ (p + C) ^ C := (le_add_of_nonneg_right hZ).trans hAZ
  have hZC : Z ≤ (p + C) ^ C := (le_add_of_nonneg_left hA).trans hAZ
  obtain ⟨out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA, R, D, B, E, T,
    hfiltration, hT, hcentral, hframe, hdata⟩ :=
    hfree W hf ((Real.exp_le_exp.mpr hAC).trans hN)
  have hpA : p ≤ A := hpq.trans (hqP.trans hPA)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let := realification_moduleTopology_t2 E.basis
  obtain ⟨V, hfreq, ξ, hξ, hcommon, H', hH'H, hH'W, hH', hshort', hdense, hfactor⟩ := hdata
  have hall (h : ZMod N) :
      ∃ v : E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
        E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 v = 1 ∧
        (∀ d : Fin s, coefficients v.log (Finsupp.single () (d.val + 1)) ∈
          (D.dependentFreeSpan d).baseChange ℝ) ∧
        (h ∈ H' → Nonempty (NativeVectorCorrelation (s - 1) N A
          (W.replacedRankResidual h (fun i x => V.observable i (QuotientGroup.mk
            (E.filtration.realification.polynomialOrbitEval
              (fun _ : Unit => 1) (fun _ => (x.val : ℤ)) (ξ * v))))))) := by
    by_cases hh : h ∈ H'
    · obtain ⟨v, hv, hcoeff, hc⟩ := hfactor h hh
      exact ⟨v, hv, hcoeff, fun _ => hc⟩
    · refine ⟨1, map_one _, ?_, fun hh' => (hh hh').elim⟩
      intro d
      change (0 : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra) ∈ _
      exact Submodule.zero_mem _
  choose v hv hcoeff hcorr using hall
  let X := W.replaceRank E T hpA hT V (fun h => ξ * v h)
    (fun h => by rw [map_mul, hξ, hv h, one_mul]) H' hH' hdense hcorr
  obtain ⟨out', H'', q', hsub, hnonempty, hshort'', hdense'', hAq, hqZ, R', ⟨D'⟩⟩ :=
    hrelation X hf ((Real.exp_le_exp.mpr hZC).trans hN)
  refine ⟨A, hpA, hAC, out, H, q, P, hHW, hH, hshort, hpq, hqP, hPA,
    R, D, B, E, T, hT, hfiltration, hcentral, hframe, V, hfreq, ξ, hξ, hcommon,
    H', hH'H, hH'W, hH', hshort', hdense, v, hv, hcoeff, hcorr,
    out', H'', q', hsub, hnonempty, hshort'', ?_, hAq, hqZ.trans hZC, R', ⟨D'.mono hZC⟩⟩
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hZC))
    (Nat.cast_nonneg _)).trans hdense''

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonDependentWordLayers
noncomputable section
namespace OAI

section

namespace Erdos3.FreeDegreeRankLieAlgebra

variable (X : Type*) (s r : ℕ) (w : X → ℕ) (hw : ∀ x, 0 < w x) (marked : X → Bool)

noncomputable def markedLayer (d k l : ℕ) : Submodule ℚ (FreeDegreeRankLieAlgebra X s r w hw) :=
  markedLieSpan (of X s r w hw) w marked d k l

theorem markedLayer_antitone {d e k m l n : ℕ} (hde : d ≤ e) (hkm : k ≤ m) (hln : l ≤ n) :
    markedLayer X s r w hw marked e m n ≤ markedLayer X s r w hw marked d k l :=
  markedLieSpan_antitone _ _ _ hde hkm hln

theorem markedLayer_lie_mem {d e k m l n : ℕ} {x y : FreeDegreeRankLieAlgebra X s r w hw}
    (hx : x ∈ markedLayer X s r w hw marked d k l)
    (hy : y ∈ markedLayer X s r w hw marked e m n) :
    ⁅x, y⁆ ∈ markedLayer X s r w hw marked (d + e) (k + m) (l + n) :=
  markedLieSpan_lie_mem _ _ _ hx hy

theorem markedLayer_zero : markedLayer X s r w hw marked 0 0 0 = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := projection_surjective X s r w hw x
  obtain ⟨z, rfl⟩ := FreeNilpotentLieAlgebra.mk_surjective X s y
  let φ := (projection X s r w hw).comp (FreeNilpotentLieAlgebra.mk X s)
  change φ z ∈ markedLayer X s r w hw marked 0 0 0
  apply freeLie_linear_induction (fun z => φ z ∈ markedLayer X s r w hw marked 0 0 0)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro c a ha
    rw [map_smul]
    exact Submodule.smul_mem _ c ha
  · intro a
    rw [map_lieTreeEval]
    change lieTreeEval (of X s r w hw) a ∈ markedLayer X s r w hw marked 0 0 0
    exact Submodule.subset_span ⟨a, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl⟩

noncomputable def markedLayerIdeal (d k l : ℕ) : LieIdeal ℚ (FreeDegreeRankLieAlgebra X s r w hw) :=
  { markedLayer X s r w hw marked d k l with
    lie_mem := by
      intro x y hy
      have hx : x ∈ markedLayer X s r w hw marked 0 0 0 := by
        rw [markedLayer_zero]
        trivial
      change ⁅x, y⁆ ∈ markedLayer X s r w hw marked d k l
      simpa only [Nat.zero_add] using markedLayer_lie_mem X s r w hw marked hx hy }

theorem markedLayer_le_degreeRank (hr : r ≤ s) (d k l : ℕ) :
    markedLayer X s r w hw marked d k l ≤ (filtration X s r w hw hr).layer d l :=
  markedLieSpan_le_layer (filtration X s r w hw hr) _ _ _
    (of_mem_layer X s r w hw hr) d k l

theorem markedLayer_marked_terminal (hr : r ≤ s) (d l : ℕ) :
    markedLayer X s r w hw marked d (s + 1) l = ⊥ :=
  markedLieSpan_marked_terminal (filtration X s r w hw hr) _ _ _ hw
    (of_mem_layer X s r w hw hr) d l

theorem markedLayer_degree_terminal (hr : r ≤ s) (k l : ℕ) :
    markedLayer X s r w hw marked (s + 1) k l = ⊥ := by
  apply bot_unique
  exact (markedLayer_le_degreeRank X s r w hw marked hr (s + 1) k l).trans
    ((filtration X s r w hw hr).layer_eq_bot_of_past_top (Or.inl (by omega))).le

theorem of_mem_markedLayer (x : X) :
    of X s r w hw x ∈ markedLayer X s r w hw marked (w x) (if marked x then 1 else 0) 1 :=
  markedLieSpan_leaf _ _ _ x

end Erdos3.FreeDegreeRankLieAlgebra

end

section

namespace Erdos3.FreeDegreeRankLieAlgebra

open VectorPolynomial

variable (X : Type*) (s r : ℕ) (w : X → ℕ) (hw : ∀ x, 0 < w x)
  (hr : r ≤ s) {σ : Type*} (g : X → σ →₀ ℕ)

noncomputable def gradingHom :
    FreeDegreeRankLieAlgebra X s r w hw →ₗ⁅ℚ⁆
      VectorPolynomial σ ℚ (FreeDegreeRankLieAlgebra X s r w hw) :=
  lift ((filtration X s r w hw hr).polynomialFiltration (σ := σ)) w hw
    (fun x => monomial (g x) (of X s r w hw x)) (fun x => by
      apply (filtration X s r w hw hr).monomial_mem_polynomialFiltration
      rw [(filtration X s r w hw hr).rank_zero_eq_one]
      exact of_mem_layer X s r w hw hr x)

@[simp] theorem gradingHom_of (x : X) :
    gradingHom X s r w hw hr g (of X s r w hw x) = monomial (g x) (of X s r w hw x) := by
  simp only [gradingHom, lift_of]

theorem gradingHom_tree (a : FreeMagma X) :
    gradingHom X s r w hw hr g (lieTreeEval (of X s r w hw) a) =
      monomial (lieTreeMultidegree g a) (lieTreeEval (of X s r w hw) a) := by
  induction a using FreeMagma.rec with
  | of x => exact gradingHom_of X s r w hw hr g x
  | mul a b ha hb =>
    change gradingHom X s r w hw hr g
      ⁅lieTreeEval (of X s r w hw) a, lieTreeEval (of X s r w hw) b⁆ = _
    rw [LieHom.map_lie, ha, hb, lie_monomial]
    rfl

theorem gradingHom_eval_one (x : FreeDegreeRankLieAlgebra X s r w hw) :
    eval (fun _ : σ => (1 : ℚ)) (gradingHom X s r w hw hr g x) = x := by
  have h : (evalLie (fun _ : σ => (1 : ℚ))).comp (gradingHom X s r w hw hr g) =
      (LieHom.id : FreeDegreeRankLieAlgebra X s r w hw →ₗ⁅ℚ⁆ FreeDegreeRankLieAlgebra X s r w hw) := by
    apply hom_ext w hw
    intro y
    change eval (fun _ : σ => (1 : ℚ)) (gradingHom X s r w hw hr g (of X s r w hw y)) = _
    rw [gradingHom_of]
    simp
  exact LieHom.congr_fun h x

theorem gradingHom_injective : Function.Injective (gradingHom X s r w hw hr g) := by
  intro x y h
  have he := congrArg (eval (fun _ : σ => (1 : ℚ))) h
  simpa only [gradingHom_eval_one] using he

noncomputable def gradingExpansion : LieGradingExpansion (of X s r w hw) g where
  expand := (gradingHom X s r w hw hr g).toLinearMap
  expand_tree := gradingHom_tree X s r w hw hr g
  eval_one := gradingHom_eval_one X s r w hw hr g

include hr in
theorem homogeneousSpan_inter (S T : Set (σ →₀ ℕ)) :
    homogeneousLieSpan (of X s r w hw) g (S ∩ T) =
      homogeneousLieSpan (of X s r w hw) g S ⊓ homogeneousLieSpan (of X s r w hw) g T :=
  (gradingExpansion X s r w hw hr g).span_inter S T

end Erdos3.FreeDegreeRankLieAlgebra

end

section

namespace Erdos3

variable {X L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]

theorem NilpotentLieFiltration.top_rank_map_mem_degreeLengthSpan {s k : ℕ}
    (F : NilpotentLieFiltration L s) (φ : L →ₗ⁅ℚ⁆ M) (v : X → M) (w : X → ℕ)
    (hspan : ∀ d, 0 < d → ∀ x ∈ F.layer d, φ x ∈ weightedLieDegreeLengthSpan v w d 1)
    {x : L} (hx : x ∈ F.rankLayer s k) :
    φ x ∈ weightedLieDegreeLengthSpan v w s k := by
  rw [NilpotentLieFiltration.rankLayer, F.terminal, bot_sup_eq] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hkl, a, rfl⟩ := hx
    exact weightedLieDegreeLengthSpan_antitone v w le_rfl hkl
      (a.map_eval_mem_degreeLengthSpan φ v w hspan)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem FreeWeightedNilpotentLieAlgebra.lift_layer_mem_degreeLengthSpan {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : X → ℕ) (hw : ∀ i, 0 < w i)
    (f : X → L) (hf : ∀ i, f i ∈ F.layer (w i))
    {d : ℕ} {x : FreeWeightedNilpotentLieAlgebra X s w}
    (hx : x ∈ (filtration X s w hw).layer d) :
    lift F w f hf x ∈ weightedLieDegreeLengthSpan f w d 1 := by
  obtain ⟨a, ha, rfl⟩ := hx
  change FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot a ∈
    weightedLieDegreeLengthSpan f w d 1
  have h := weightedLieUpperSpan_map_le_degreeLengthSpan
    (FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot)
    (FreeNilpotentLieAlgebra.of X s) w d ⟨a, ha, rfl⟩
  change FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot a ∈
    weightedLieDegreeLengthSpan
      (fun i => FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot
        (FreeNilpotentLieAlgebra.of X s i)) w d 1 at h
  have heq : (fun i => FreeNilpotentLieAlgebra.lift f F.lowerCentralSeries_eq_bot
      (FreeNilpotentLieAlgebra.of X s i)) = f :=
    funext (fun i => FreeNilpotentLieAlgebra.lift_of f F.lowerCentralSeries_eq_bot i)
  rw [heq] at h
  exact h

theorem FreeDegreeRankLieAlgebra.lift_top_mem_degreeLengthSpan {s r : ℕ}
    (F : DegreeRankLieFiltration L s r) (w : X → ℕ) (hw : ∀ i, 0 < w i)
    (f : X → L) (hf : ∀ i, f i ∈ F.layer (w i) 0)
    {x : FreeDegreeRankLieAlgebra X s r w hw}
    (hx : x ∈ (filtration X s r w hw F.rank_le_degree).layer s r) :
    lift F w hw f hf x ∈ weightedLieDegreeLengthSpan f w s r := by
  obtain ⟨a, ha, rfl⟩ := hx
  change FreeWeightedNilpotentLieAlgebra.lift F.associatedDegree w f hf a ∈
    weightedLieDegreeLengthSpan f w s r
  exact (FreeWeightedNilpotentLieAlgebra.filtration X s w hw).top_rank_map_mem_degreeLengthSpan
    (FreeWeightedNilpotentLieAlgebra.lift F.associatedDegree w f hf) f w
    (fun _ _ _ h => FreeWeightedNilpotentLieAlgebra.lift_layer_mem_degreeLengthSpan
      F.associatedDegree w hw f hf h) ha

theorem FreeDegreeRankLieAlgebra.lift_top_frequency_zero
    {A : Type*} [AddCommGroup A] [Module ℚ A] {s r : ℕ}
    (F : DegreeRankLieFiltration L s r) (w : X → ℕ) (hw : ∀ i, 0 < w i)
    (f : X → L) (hf : ∀ i, f i ∈ F.layer (w i) 0) (η : L →ₗ[ℚ] A)
    (hzero : ∀ a : FreeMagma X, lieTreeWeight w a = s → a.length = r → η (lieTreeEval f a) = 0)
    {x : FreeDegreeRankLieAlgebra X s r w hw}
    (hx : x ∈ (filtration X s r w hw F.rank_le_degree).layer s r) :
    η (lift F w hw f hf x) = 0 := by
  exact weightedLieDegreeLengthSpan_top_le_ker F f w
    (fun i => by rw [← F.rank_zero_eq_one]; exact hf i) η hzero
    (lift_top_mem_degreeLengthSpan F w hw f hf hx)

end Erdos3

end

section

namespace Erdos3

def markedGradeRegion (d k l : ℕ) : Set (Fin 3 →₀ ℕ) :=
  {α | d ≤ α 0 ∧ k ≤ α 1 ∧ l ≤ α 2}

theorem markedGradeRegion_inter (d k l e m n : ℕ) :
    markedGradeRegion (max d e) (max k m) (max l n) =
      markedGradeRegion d k l ∩ markedGradeRegion e m n := by
  ext α
  simp only [markedGradeRegion, Set.mem_ofPred_eq, Set.mem_inter_iff, max_le_iff]
  tauto

namespace FreeDegreeRankLieAlgebra

variable (X : Type*) (s r : ℕ) (w : X → ℕ) (hw : ∀ x, 0 < w x)
  (marked : X → Bool)

theorem markedLayer_eq_homogeneousSpan (d k l : ℕ) :
    markedLayer X s r w hw marked d k l =
      homogeneousLieSpan (of X s r w hw) (markedGeneratorGrade w marked) (markedGradeRegion d k l) := by
  unfold markedLayer markedLieSpan homogeneousLieSpan
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, markedGradeRegion, markedTreeGrade_weight,
    markedTreeGrade_count, markedTreeGrade_length, and_assoc]

theorem markedLayer_inf (hr : r ≤ s) (d k l e m n : ℕ) :
    markedLayer X s r w hw marked d k l ⊓ markedLayer X s r w hw marked e m n =
      markedLayer X s r w hw marked (max d e) (max k m) (max l n) := by
  rw [markedLayer_eq_homogeneousSpan, markedLayer_eq_homogeneousSpan,
    markedLayer_eq_homogeneousSpan, markedGradeRegion_inter,
    homogeneousSpan_inter X s r w hw hr]

theorem markedLayer_separate_inter (hr : r ≤ s) (d k l : ℕ) :
    markedLayer X s r w hw marked d 0 l ⊓ markedLayer X s r w hw marked 0 k 0 =
      markedLayer X s r w hw marked d k l := by
  rw [markedLayer_inf X s r w hw marked hr]
  simp only [Nat.max_zero, Nat.zero_max]

theorem topLayer_eq_markedLayer (hr : r ≤ s) :
    (filtration X s r w hw hr).layer s r = markedLayer X s r w hw marked s 0 r := by
  apply le_antisymm
  · intro x hx
    change x ∈ markedLieSpan (of X s r w hw) w marked s 0 r
    rw [markedLieSpan_zero_marked]
    let F := filtration X s r w hw hr
    have hf (i : X) : of X s r w hw i ∈ F.layer (w i) 0 := by
      rw [F.rank_zero_eq_one]
      exact of_mem_layer X s r w hw hr i
    have hid : lift F w hw (of X s r w hw) hf =
        (LieHom.id : FreeDegreeRankLieAlgebra X s r w hw →ₗ⁅ℚ⁆ FreeDegreeRankLieAlgebra X s r w hw) := by
      apply hom_ext w hw
      intro i
      rw [lift_of]
      rfl
    have h := lift_top_mem_degreeLengthSpan F w hw (of X s r w hw) hf hx
    simpa only [hid, LieHom.id_apply] using h
  · exact markedLayer_le_degreeRank X s r w hw marked hr s 0 r

theorem topLayer_inter_markedIdeal (hr : r ≤ s) (k : ℕ) :
    (filtration X s r w hw hr).layer s r ⊓ (markedLayerIdeal X s r w hw marked 0 k 0).toSubmodule =
      markedLayer X s r w hw marked s k r := by
  change (filtration X s r w hw hr).layer s r ⊓ markedLayer X s r w hw marked 0 k 0 = _
  rw [topLayer_eq_markedLayer X s r w hw marked hr,
    markedLayer_separate_inter X s r w hw marked hr]

end FreeDegreeRankLieAlgebra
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

def coefficientLayerIndex : D.CoefficientAlphabet → Fin s := Sum.elim (fun x => x.1) (fun x => x.1)

def coefficientIsDependent : D.CoefficientAlphabet → Bool := Sum.elim (fun _ => false) (fun _ => true)

theorem coefficientWeight_eq_layerIndex (x : D.CoefficientAlphabet) :
    D.coefficientWeight x = (D.coefficientLayerIndex x).val + 1 := by
  cases x <;> rfl

theorem coefficientFreeGenerator_mem_combined (x : D.CoefficientAlphabet) :
    D.coefficientFreeGenerator x ∈ D.coefficientFreeSpan (D.coefficientLayerIndex x) := by
  cases x with
  | inl x => exact D.commonFreeSpan_le_coefficientFreeSpan x.1 (Submodule.subset_span ⟨x.2, rfl⟩)
  | inr x => exact D.dependentFreeSpan_le_coefficientFreeSpan x.1 (Submodule.subset_span ⟨x.2, rfl⟩)

theorem coefficientFreeGenerator_mem_dependent (x : D.CoefficientAlphabet)
    (hx : D.coefficientIsDependent x = true) :
    D.coefficientFreeGenerator x ∈ D.dependentFreeSpan (D.coefficientLayerIndex x) := by
  cases x with
  | inl x => cases hx
  | inr x => exact Submodule.subset_span ⟨x.2, rfl⟩

noncomputable def dependentWordLayer (d k l : ℕ) : Submodule ℚ D.CoefficientFreeLieAlgebra :=
  FreeDegreeRankLieAlgebra.markedLayer D.CoefficientAlphabet s r D.coefficientWeight
    D.coefficientWeight_pos D.coefficientIsDependent d k l

noncomputable def dependentWordIdeal (d k l : ℕ) : LieIdeal ℚ D.CoefficientFreeLieAlgebra :=
  FreeDegreeRankLieAlgebra.markedLayerIdeal D.CoefficientAlphabet s r D.coefficientWeight
    D.coefficientWeight_pos D.coefficientIsDependent d k l

theorem dependentWordLayer_zero : D.dependentWordLayer 0 0 0 = ⊤ :=
  FreeDegreeRankLieAlgebra.markedLayer_zero _ _ _ _ _ _

theorem dependentWordLayer_antitone {d e k m l n : ℕ} (hde : d ≤ e) (hkm : k ≤ m) (hln : l ≤ n) :
    D.dependentWordLayer e m n ≤ D.dependentWordLayer d k l :=
  markedLieSpan_antitone _ _ _ hde hkm hln

theorem dependentWordLayer_lie_mem {d e k m l n : ℕ} {x y : D.CoefficientFreeLieAlgebra}
    (hx : x ∈ D.dependentWordLayer d k l) (hy : y ∈ D.dependentWordLayer e m n) :
    ⁅x, y⁆ ∈ D.dependentWordLayer (d + e) (k + m) (l + n) :=
  markedLieSpan_lie_mem _ _ _ hx hy

theorem dependentWordLayer_le_degreeRank (d k l : ℕ) :
    D.dependentWordLayer d k l ≤ D.coefficientFreeFiltration.layer d l :=
  markedLieSpan_le_layer D.coefficientFreeFiltration _ _ _
    D.coefficientFreeGenerator_mem_layer d k l

theorem dependentWordLayer_marked_terminal (d l : ℕ) :
    D.dependentWordLayer d (s + 1) l = ⊥ :=
  markedLieSpan_marked_terminal D.coefficientFreeFiltration _ _ _
    D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer d l

theorem commonFreeSpan_le_dependentWordLayer (d : Fin s) :
    D.commonFreeSpan d ≤ D.dependentWordLayer (d.val + 1) 0 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact markedLieSpan_leaf D.coefficientFreeGenerator D.coefficientWeight
    D.coefficientIsDependent (Sum.inl ⟨d, i⟩)

theorem dependentFreeSpan_le_dependentWordLayer (d : Fin s) :
    D.dependentFreeSpan d ≤ D.dependentWordLayer (d.val + 1) 1 1 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact markedLieSpan_leaf D.coefficientFreeGenerator D.coefficientWeight
    D.coefficientIsDependent (Sum.inr ⟨d, i⟩)

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreeCorrelationRelationRefinement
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

noncomputable def realCoefficientFourSpace (d : Fin (s + 1)) :
    Submodule ℝ (Fin 4 → ℝ ⊗[ℚ] W.L) :=
  ((D.coefficientFourSpace d).baseChange ℝ).map
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)).toLinearMap

theorem real_coefficient_four_tensor_frequency (n : ℕ) (d : Fin n → Fin (s + 1))
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun j => (d j).val) a = s)
    (hr : a.length = r) (v : Fin n → ℝ ⊗[ℚ] (Fin 4 → W.L))
    (hv : ∀ j, v j ∈ (D.coefficientFourSpace (d j)).baseChange ℝ) :
    fourFunctionDifference (fun x => realifyFunctional W.vertical.frequency (lieTreeEval x a))
      (fun j k => (LinearMap.proj k).baseChange ℝ (v j)) = 0 := by
  classical
  let F := W.rank.filtration
  have hlift (j : Fin n) : ∃ w : ℝ ⊗[ℚ] F.fourHorizontalLayer (d j).val,
      (F.fourHorizontalMap (d j).val).baseChange ℝ w ∈ (D.horizontal (d j)).baseChange ℝ ∧
        (F.fourHorizontalLayer (d j).val).subtype.baseChange ℝ w = v j := by
    have h := hv j
    rw [coefficientFourSpace, realification_map, realification_comap] at h
    exact h
  choose w hw he using hlift
  have hφ : ∀ d x, x ∈ F.fourHorizontalLayer d → ∀ k,
      (LieHom.id : (Fin 4 → W.L) →ₗ⁅ℚ⁆ (Fin 4 → W.L)) x k ∈ F.layer d 1 := by
    intro d x hx
    exact (F.mem_fourHorizontalLayer d x).mp hx
  let u (k : Fin 4) (j : Fin n) : (F.layer (d j).val 1).baseChange ℝ :=
    F.realLayerProjection F.fourHorizontalLayer LieHom.id hφ (d j).val k
      (realificationSubmoduleEquiv (F.fourHorizontalLayer (d j).val) (w j))
  have hmap (k : Fin 4) (j : Fin n) :
      (LinearMap.proj k).baseChange ℝ ((F.fourHorizontalMap (d j).val).baseChange ℝ (w j)) =
        F.realHorizontalMap (d j).val (u k j) :=
    F.real_layerHorizontalMap_component F.fourHorizontalLayer LieHom.id hφ (d j).val k (w j)
  have hval (k : Fin 4) (j : Fin n) : (u k j).val = (LinearMap.proj k).baseChange ℝ (v j) := by
    change (LinearMap.proj k).baseChange ℝ
      ((F.fourHorizontalLayer (d j).val).subtype.baseChange ℝ (w j)) = _
    rw [he j]
  have hvalue (k : Fin 4) :
      F.realHorizontalTreeValue (fun j => (d j).val) a
          (fun j => (LinearMap.proj k).baseChange ℝ
            ((F.fourHorizontalMap (d j).val).baseChange ℝ (w j))) =
        lieTreeEval (fun j => (LinearMap.proj k).baseChange ℝ (v j)) a := by
    simp_rw [hmap k]
    rw [F.realHorizontalTreeValue_map _ a hd hr (u k)]
    simp only [hval]
  have h := D.real_horizontal_frequency n d a hd hr
    (fun j => (F.fourHorizontalMap (d j).val).baseChange ℝ (w j)) hw
  dsimp only [F] at h hvalue
  simpa only [fourFunctionDifference, hvalue] using h

theorem real_coefficient_four_frequency (n : ℕ) (d : Fin n → Fin (s + 1))
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun j => (d j).val) a = s)
    (hr : a.length = r) (v : Fin n → Fin 4 → ℝ ⊗[ℚ] W.L)
    (hv : ∀ j, v j ∈ D.realCoefficientFourSpace (d j)) :
    fourFunctionDifference (fun x => realifyFunctional W.vertical.frequency (lieTreeEval x a)) v = 0 := by
  classical
  have hlift (j : Fin n) : ∃ w ∈ (D.coefficientFourSpace (d j)).baseChange ℝ,
      (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) w = v j := hv j
  choose w hw he using hlift
  have h := D.real_coefficient_four_tensor_frequency n d a hd hr w hw
  have hproj (x : ℝ ⊗[ℚ] (Fin 4 → W.L)) (k : Fin 4) :
      (LinearMap.proj k).baseChange ℝ x =
        (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) x k := by
    induction x using TensorProduct.inductionOn with
    | tmul a x => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  have hcoord (j : Fin n) (k : Fin 4) : (LinearMap.proj k).baseChange ℝ (w j) = v j k :=
    (hproj (w j) k).trans (congrFun (he j) k)
  simpa only [hcoord] using h

end Erdos3.NativeRankRelation.CommonData

end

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

theorem mem_real_coefficientFourSpace (d : Fin (s + 1))
    (v : (W.rank.filtration.fourHorizontalLayer d.val).baseChange ℝ) :
    (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Fin 4 => W.L)) v.val ∈
        D.realCoefficientFourSpace d ↔
      W.rank.filtration.realFourHorizontalMap d.val v ∈ (D.horizontal d).baseChange ℝ := by
  obtain ⟨x, rfl⟩ :=
    (realificationSubmoduleEquiv (W.rank.filtration.fourHorizontalLayer d.val)).surjective v
  rw [W.rank.filtration.realFourHorizontalMap_baseChange]
  unfold realCoefficientFourSpace
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply,
    realificationSubmoduleEquiv_coe, coefficientFourSpace, realification_map, realification_comap]
  constructor
  · rintro ⟨y, hy, he⟩
    have h := realification_subtype_injective (W.rank.filtration.fourHorizontalLayer d.val) he
    exact h ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

end Erdos3.NativeRankRelation.CommonData

end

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
  {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.finite_combined_free_sunflower {J : Type*} [Fintype J]
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (v : J → D.CoefficientFreeLieAlgebra) (hv : ∀ i, v i ∈ D.coefficientFreeSpan (d i))
    (i j : J) (hij : i ≠ j) (hi : i ∈ lieTreeSupport a) (hj : j ∈ lieTreeSupport a)
    (hvi : v i ∈ D.dependentFreeSpan (d i)) (hvj : v j ∈ D.dependentFreeSpan (d j)) :
    B.freeFrequency D (lieTreeEval v a) = 0 := by
  classical
  let e := Fintype.equivFin J
  have hweight : lieTreeWeight (fun k => (d (e.symm k)).val + 1) (FreeMagma.map e a) = s := by
    rw [lieTreeWeight_relabel]
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using hd
  have hsupp (k : J) (hk : k ∈ lieTreeSupport a) : e k ∈ lieTreeSupport (FreeMagma.map e a) := by
    rw [lieTreeSupport_relabel]
    exact ⟨k, hk, rfl⟩
  have h := B.combined_free_sunflower D (Fintype.card J) (fun k => d (e.symm k))
    (FreeMagma.map e a) hweight ((lieTreeLength_relabel e a).trans hr)
    (fun k => v (e.symm k)) (fun k => hv (e.symm k)) (e i) (e j)
    (fun h => hij (e.injective h)) (hsupp i hi) (hsupp j hj)
    (by simpa only [Equiv.symm_apply_apply] using hvi)
    (by simpa only [Equiv.symm_apply_apply] using hvj)
  simpa only [lieTreeEval_relabel, Function.comp_def, Equiv.symm_apply_apply] using h

theorem CoefficientBases.real_finite_combined_free_sunflower {J : Type*} [Fintype J]
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (v : J → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ (D.coefficientFreeSpan (d i)).baseChange ℝ)
    (i j : J) (hij : i ≠ j) (hi : i ∈ lieTreeSupport a) (hj : j ∈ lieTreeSupport a)
    (hvi : v i ∈ (D.dependentFreeSpan (d i)).baseChange ℝ)
    (hvj : v j ∈ (D.dependentFreeSpan (d j)).baseChange ℝ) :
    realifyFunctional (B.freeFrequency D) (lieTreeEval v a) = 0 := by
  classical
  let e := Fintype.equivFin J
  have hweight : lieTreeWeight (fun k => (d (e.symm k)).val + 1) (FreeMagma.map e a) = s := by
    rw [lieTreeWeight_relabel]
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using hd
  have hsupp (k : J) (hk : k ∈ lieTreeSupport a) : e k ∈ lieTreeSupport (FreeMagma.map e a) := by
    rw [lieTreeSupport_relabel]
    exact ⟨k, hk, rfl⟩
  have h := B.real_combined_free_sunflower D (Fintype.card J) (fun k => d (e.symm k))
    (FreeMagma.map e a) hweight ((lieTreeLength_relabel e a).trans hr)
    (fun k => v (e.symm k)) (fun k => hv (e.symm k)) (e i) (e j)
    (fun h => hij (e.injective h)) (hsupp i hi) (hsupp j hj)
    (by simpa only [Equiv.symm_apply_apply] using hvi)
    (by simpa only [Equiv.symm_apply_apply] using hvj)
  simpa only [lieTreeEval_relabel, Function.comp_def, Equiv.symm_apply_apply] using h

theorem CoefficientBases.exists_free_tree_linearization {J : Type*}
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (x : J → D.CoefficientFreeLieAlgebra) (hx : ∀ i, x i ∈ D.coefficientFreeSpan (d i)) :
    ∃ A : (∀ i, D.dependentFreeSpan (d i)) →ₗ[ℚ] ℚ, ∀ y : ∀ i, D.dependentFreeSpan (d i),
      B.freeFrequency D (lieTreeEval (fun i => x i + (y i : D.CoefficientFreeLieAlgebra)) a) =
        B.freeFrequency D (lieTreeEval x a) + A y := by
  apply exists_linear_lieTree_expansion (B.freeFrequency D)
    (fun i => D.coefficientFreeSpan (d i)) (fun i => D.dependentFreeSpan (d i))
    (fun i => D.dependentFreeSpan_le_coefficientFreeSpan (d i)) a x hx
  intro v hv i j hij hi hj
  exact B.finite_combined_free_sunflower D (fun k => d (lieTreeOccurrenceLabel a k))
    (lieTreeOccurrenceTree a)
    ((lieTreeOccurrenceTree_weight (fun k => (d k).val + 1) a).trans hd)
    ((lieTreeOccurrenceTree_length a).trans hr) v hv i j hij
    (by rw [lieTreeOccurrenceTree_support]; trivial)
    (by rw [lieTreeOccurrenceTree_support]; trivial) hi hj

theorem CoefficientBases.exists_real_free_tree_linearization {J : Type*}
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (x : J → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hx : ∀ i, x i ∈ (D.coefficientFreeSpan (d i)).baseChange ℝ) :
    ∃ A : (∀ i, (D.dependentFreeSpan (d i)).baseChange ℝ) →ₗ[ℝ] ℝ,
      ∀ y : ∀ i, (D.dependentFreeSpan (d i)).baseChange ℝ,
        realifyFunctional (B.freeFrequency D)
            (lieTreeEval (fun i => x i + (y i : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)) a) =
          realifyFunctional (B.freeFrequency D) (lieTreeEval x a) + A y := by
  apply exists_linear_lieTree_expansion (realifyFunctional (B.freeFrequency D))
    (fun i => (D.coefficientFreeSpan (d i)).baseChange ℝ)
    (fun i => (D.dependentFreeSpan (d i)).baseChange ℝ)
    (fun i => Submodule.baseChange_mono ℝ (D.dependentFreeSpan_le_coefficientFreeSpan (d i))) a x hx
  intro v hv i j hij hi hj
  exact B.real_finite_combined_free_sunflower D (fun k => d (lieTreeOccurrenceLabel a k))
    (lieTreeOccurrenceTree a)
    ((lieTreeOccurrenceTree_weight (fun k => (d k).val + 1) a).trans hd)
    ((lieTreeOccurrenceTree_length a).trans hr) v hv i j hij
    (by rw [lieTreeOccurrenceTree_support]; trivial)
    (by rw [lieTreeOccurrenceTree_support]; trivial) hi hj

end Erdos3.NativeRankRelation.CommonData

end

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
  {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.free_refined_four_identity {J : Type*}
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (K : J → Submodule ℚ (Fin 4 → D.CoefficientFreeLieAlgebra))
    (hK : ∀ v, (∀ i, v i ∈ K i) →
      fourFunctionDifference (fun x => B.freeFrequency D (lieTreeEval x a)) v = 0)
    (v : J → Fin 4 → D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ fourRefinedRelation (D.coefficientFreeSpan (d i))
      (D.dependentFreeSpan (d i)) (K i)) :
    fourFunctionDifference (fun x => B.freeFrequency D (lieTreeEval x a)) v = 0 :=
  four_refined_affine_identity _ _ _
    (fun x hx => B.exists_free_tree_linearization D d a hd hr x hx) K hK v hv

theorem CoefficientBases.real_free_refined_four_identity {J : Type*}
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (K : J → Submodule ℝ (Fin 4 → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra))
    (hK : ∀ v, (∀ i, v i ∈ K i) →
      fourFunctionDifference (fun x => realifyFunctional (B.freeFrequency D) (lieTreeEval x a)) v = 0)
    (v : J → Fin 4 → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
      ((D.dependentFreeSpan (d i)).baseChange ℝ) (K i)) :
    fourFunctionDifference (fun x => realifyFunctional (B.freeFrequency D) (lieTreeEval x a)) v = 0 :=
  four_refined_affine_identity _ _ _
    (fun x hx => B.exists_real_free_tree_linearization D d a hd hr x hx) K hK v hv

theorem CoefficientBases.free_refined_petal_vanish {J : Type*}
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (K : J → Submodule ℚ (Fin 4 → D.CoefficientFreeLieAlgebra))
    (hK : ∀ v, (∀ i, v i ∈ K i) →
      fourFunctionDifference (fun x => B.freeFrequency D (lieTreeEval x a)) v = 0)
    (v : J → D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ (fourRefinedRelation (D.coefficientFreeSpan (d i))
      (D.dependentFreeSpan (d i)) (K i)).map (LinearMap.proj 0))
    (i : J) (hi : i ∈ lieTreeSupport a)
    (hvi : v i ∈ fourPetalSpace (D.dependentFreeSpan (d i))
      (fourRefinedRelation (D.coefficientFreeSpan (d i)) (D.dependentFreeSpan (d i)) (K i))) :
    B.freeFrequency D (lieTreeEval v a) = 0 := by
  apply four_single_input_vanish (fun x => B.freeFrequency D (lieTreeEval x a))
    (fun j => fourRefinedRelation (D.coefficientFreeSpan (d j)) (D.dependentFreeSpan (d j)) (K j))
    (fun w hw => B.free_refined_four_identity D d a hd hr K hK w hw) v hv i ?_ hvi.2
  intro x hx
  rw [lieTreeEval_eq_zero_of_leaf x a hi hx, map_zero]

theorem CoefficientBases.real_free_refined_petal_vanish {J : Type*}
    (d : J → Fin s) (a : FreeMagma J)
    (hd : lieTreeWeight (fun i => (d i).val + 1) a = s) (hr : a.length = r)
    (K : J → Submodule ℝ (Fin 4 → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra))
    (hK : ∀ v, (∀ i, v i ∈ K i) →
      fourFunctionDifference (fun x => realifyFunctional (B.freeFrequency D) (lieTreeEval x a)) v = 0)
    (v : J → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
      ((D.dependentFreeSpan (d i)).baseChange ℝ) (K i)).map (LinearMap.proj 0))
    (i : J) (hi : i ∈ lieTreeSupport a)
    (hvi : v i ∈ fourPetalSpace ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
        ((D.dependentFreeSpan (d i)).baseChange ℝ) (K i))) :
    realifyFunctional (B.freeFrequency D) (lieTreeEval v a) = 0 := by
  apply four_single_input_vanish (fun x => realifyFunctional (B.freeFrequency D) (lieTreeEval x a))
    (fun j => fourRefinedRelation ((D.coefficientFreeSpan (d j)).baseChange ℝ)
      ((D.dependentFreeSpan (d j)).baseChange ℝ) (K j))
    (fun w hw => B.real_free_refined_four_identity D d a hd hr K hK w hw) v hv i ?_ hvi.2
  intro x hx
  rw [lieTreeEval_eq_zero_of_leaf x a hi hx, map_zero]

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ} {f : ZMod N → ℂ}
  {W : NativeCorrelationStructure s r N b f} {out : Fin W.family.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W.family out H p q} (D : R.CommonData P)
  (B : D.CoefficientBases Q)
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s
    (finrank ℚ D.CoefficientFreeLieAlgebra))
  (T : E.DegreeRankStructure r) (hbQ : b ≤ Q) (hT : T.ComplexityLE Q)
  [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
  (V : E.UnitVerticalObservable (T.realSubgroup s r) (Fin W.family.outputDim) Q)
  (g : ZMod N → E.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
  (hg : ∀ h, E.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 (g h) = 1)

variable {out' : Fin W.family.outputDim} {H' : Finset (ZMod N)} {p' q' P' : ℝ}
  {R' : NativeRankRelation (W.replacementFamily E T hbQ hT V g hg) out' H' p' q'}
  (D' : R'.CommonData P')

theorem CoefficientBases.correlation_four_frequency
    (hfreq : V.frequency = B.freeFrequency D) (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (v : Fin n → Fin 4 → D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩) :
    fourFunctionDifference (fun x => B.freeFrequency D (lieTreeEval x a)) v = 0 := by
  have h := D'.coefficient_four_frequency n (fun i => ⟨(d i).val + 1, by omega⟩)
    a hd hr v hv
  change fourFunctionDifference (fun x => V.frequency (lieTreeEval x a)) v = 0 at h
  simpa only [hfreq] using h

theorem CoefficientBases.real_correlation_four_frequency
    (hfreq : V.frequency = B.freeFrequency D) (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (v : Fin n → Fin 4 → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩) :
    fourFunctionDifference (fun x => realifyFunctional (B.freeFrequency D) (lieTreeEval x a)) v = 0 := by
  have h := D'.real_coefficient_four_frequency n (fun i => ⟨(d i).val + 1, by omega⟩)
    a hd hr v hv
  change fourFunctionDifference (fun x => realifyFunctional V.frequency (lieTreeEval x a)) v = 0 at h
  simpa only [hfreq] using h

theorem CoefficientBases.correlation_refined_four_identity
    (hfreq : V.frequency = B.freeFrequency D) (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (v : Fin n → Fin 4 → D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ fourRefinedRelation (D.coefficientFreeSpan (d i))
      (D.dependentFreeSpan (d i)) (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩)) :
    fourFunctionDifference (fun x => B.freeFrequency D (lieTreeEval x a)) v = 0 :=
  B.free_refined_four_identity D d a hd hr _
    (B.correlation_four_frequency D E T hbQ hT V g hg D' hfreq n d a hd hr) v hv

theorem CoefficientBases.real_correlation_refined_four_identity
    (hfreq : V.frequency = B.freeFrequency D) (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (v : Fin n → Fin 4 → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
      ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩)) :
    fourFunctionDifference (fun x => realifyFunctional (B.freeFrequency D) (lieTreeEval x a)) v = 0 :=
  B.real_free_refined_four_identity D d a hd hr _
    (B.real_correlation_four_frequency D E T hbQ hT V g hg D' hfreq n d a hd hr) v hv

theorem CoefficientBases.correlation_refined_petal_vanish
    (hfreq : V.frequency = B.freeFrequency D) (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (v : Fin n → D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ (fourRefinedRelation (D.coefficientFreeSpan (d i))
      (D.dependentFreeSpan (d i)) (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩)).map
        (LinearMap.proj 0))
    (i : Fin n) (hi : i ∈ lieTreeSupport a)
    (hvi : v i ∈ fourPetalSpace (D.dependentFreeSpan (d i))
      (fourRefinedRelation (D.coefficientFreeSpan (d i)) (D.dependentFreeSpan (d i))
        (D'.coefficientFourSpace ⟨(d i).val + 1, by omega⟩))) :
    B.freeFrequency D (lieTreeEval v a) = 0 :=
  B.free_refined_petal_vanish D d a hd hr _
    (B.correlation_four_frequency D E T hbQ hT V g hg D' hfreq n d a hd hr) v hv i hi hvi

theorem CoefficientBases.real_correlation_refined_petal_vanish
    (hfreq : V.frequency = B.freeFrequency D) (n : ℕ) (d : Fin n → Fin s)
    (a : FreeMagma (Fin n)) (hd : lieTreeWeight (fun i => (d i).val + 1) a = s)
    (hr : a.length = r) (v : Fin n → ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hv : ∀ i, v i ∈ (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
      ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩)).map (LinearMap.proj 0))
    (i : Fin n) (hi : i ∈ lieTreeSupport a)
    (hvi : v i ∈ fourPetalSpace ((D.dependentFreeSpan (d i)).baseChange ℝ)
      (fourRefinedRelation ((D.coefficientFreeSpan (d i)).baseChange ℝ)
        ((D.dependentFreeSpan (d i)).baseChange ℝ)
        (D'.realCoefficientFourSpace ⟨(d i).val + 1, by omega⟩))) :
    realifyFunctional (B.freeFrequency D) (lieTreeEval v a) = 0 :=
  B.real_free_refined_petal_vanish D d a hd hr _
    (B.real_correlation_four_frequency D E T hbQ hT V g hg D' hfreq n d a hd hr) v hv i hi hvi

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CommonDependentWordFrequency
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
  {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.dependent_word_frequency_zero (a : FreeMagma D.CoefficientAlphabet)
    (hd : lieTreeWeight D.coefficientWeight a = s) (hr : a.length = r)
    (ha : 2 ≤ lieTreeMarkedCount D.coefficientIsDependent a) :
    B.freeFrequency D (lieTreeEval D.coefficientFreeGenerator a) = 0 := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_two_marked_occurrences D.coefficientIsDependent a ha
  have hweight :
      lieTreeWeight (fun k => (D.coefficientLayerIndex (lieTreeOccurrenceLabel a k)).val + 1)
        (lieTreeOccurrenceTree a) = s := by
    simp only [← D.coefficientWeight_eq_layerIndex]
    exact (lieTreeOccurrenceTree_weight D.coefficientWeight a).trans hd
  have h := B.finite_combined_free_sunflower D
    (fun k => D.coefficientLayerIndex (lieTreeOccurrenceLabel a k))
    (lieTreeOccurrenceTree a) hweight ((lieTreeOccurrenceTree_length a).trans hr)
    (D.coefficientFreeGenerator ∘ lieTreeOccurrenceLabel a)
    (fun k => D.coefficientFreeGenerator_mem_combined (lieTreeOccurrenceLabel a k))
    i j hij (by rw [lieTreeOccurrenceTree_support]; trivial)
    (by rw [lieTreeOccurrenceTree_support]; trivial)
    (D.coefficientFreeGenerator_mem_dependent _ hi)
    (D.coefficientFreeGenerator_mem_dependent _ hj)
  rwa [lieTreeOccurrenceTree_eval] at h

theorem CoefficientBases.dependentWordLayer_top_le_ker :
    D.dependentWordLayer s 2 r ≤ (B.freeFrequency D).ker :=
  markedLieSpan_top_le_ker D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent D.coefficientFreeGenerator_mem_layer
    2 (B.freeFrequency D) (B.dependent_word_frequency_zero D)

theorem CoefficientBases.real_dependentWordLayer_top_frequency_zero
    (x : ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)
    (hx : x ∈ (D.dependentWordLayer s 2 r).baseChange ℝ) :
    realifyFunctional (B.freeFrequency D) x = 0 :=
  (mem_realified_frequency_kernel_iff (B.freeFrequency D) x).mp
    (Submodule.baseChange_mono ℝ (B.dependentWordLayer_top_le_ker D) hx)

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CommonDependentIntegralModel
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {I L : Type*} [Fintype I] [LieRing L] [LieAlgebra ℚ L]

noncomputable def finiteMarkedLieValues (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (s d k l : ℕ) : Finset L := by
  classical
  exact ((finiteLieTrees I s).filter (fun a => d ≤ lieTreeWeight w a ∧
    k ≤ lieTreeMarkedCount marked a ∧ l ≤ a.length)).image (lieTreeEval v)

theorem finiteMarkedLieValues_mem (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (s d k l : ℕ) {x : L} (hx : x ∈ finiteMarkedLieValues v w marked s d k l) :
    x ∈ markedLieSpan v w marked d k l := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨_, hd, hk, hl⟩ := Finset.mem_filter.mp ha
  exact Submodule.subset_span ⟨a, hd, hk, hl, rfl⟩

theorem markedLieSpan_eq_finite_span {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (d k l : ℕ) :
    markedLieSpan v w marked d k l =
      Submodule.span ℚ (finiteMarkedLieValues v w marked s d k l : Set L) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨a, hd, hk, hl, rfl⟩
    by_cases ha : a.length ≤ s
    · exact Submodule.subset_span (Finset.mem_image.mpr ⟨a,
        Finset.mem_filter.mpr ⟨mem_finiteLieTrees_of_length_le I a ha, hd, hk, hl⟩, rfl⟩)
    · have hweight := lieTree_length_le_weight w hw a
      have hzero := F.lieTreeEval_mem_length v w hv a
      rw [F.layer_eq_bot_of_past_top (Or.inl (by omega)), Submodule.mem_bot] at hzero
      rw [hzero]
      exact Submodule.zero_mem _
  · exact Submodule.span_le.mpr (fun _ hx => finiteMarkedLieValues_mem v w marked s d k l hx)

omit [LieAlgebra ℚ L] in
theorem finiteMarkedLieValues_card_le (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (s d k l : ℕ) :
    (finiteMarkedLieValues v w marked s d k l).card ≤ (Fintype.card I + 2) ^ (3 ^ s) := by
  classical
  exact (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans (finiteLieTrees_card_le I s)

theorem finiteMarkedLieValues_coordinate_height {ι : Type*} [Fintype ι]
    (b : Basis ι ℚ L) (v : I → L) (w : I → ℕ) (marked : I → Bool) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hv : ∀ i j, RationalHeightLE (b.repr (v i) j) H) (s d k l : ℕ)
    {x : L} (hx : x ∈ finiteMarkedLieValues v w marked s d k l) (j : ι) :
    RationalHeightLE (b.repr x j) (lieTreeHeight (Fintype.card ι) H s) := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  exact finiteLieTrees_coordinate_height b v hc hv s a (Finset.mem_filter.mp ha).1 j

theorem exists_markedLieSpan_bounded_basis {ι : Type*} [Fintype ι] {s r : ℕ}
    (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L)
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) {H : ℕ}
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H) (d k l : ℕ) :
    ∃ e : Basis (Fin (finrank ℚ (markedLieSpan v w marked d k l))) ℚ
      (markedLieSpan v w marked d k l),
      ∀ i j, RationalHeightLE (b.repr (e i : L) j) (lieTreeHeight (Fintype.card ι) H s) := by
  let S := finiteMarkedLieValues v w marked s d k l
  have hspan : Submodule.span ℚ (Set.range (Subtype.val : S → L)) =
      markedLieSpan v w marked d k l := by
    rw [markedLieSpan_eq_finite_span F v w marked hw hv]
    congr 1
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  exact exists_bounded_submodule_basis_from_spanning b _ (Subtype.val : S → L) hspan
    (fun x j => finiteMarkedLieValues_coordinate_height b v w marked hc hgen s d k l x.property j)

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

theorem dependentWordLayer_inf (d k l e m n : ℕ) :
    D.dependentWordLayer d k l ⊓ D.dependentWordLayer e m n =
      D.dependentWordLayer (max d e) (max k m) (max l n) :=
  FreeDegreeRankLieAlgebra.markedLayer_inf D.CoefficientAlphabet s r D.coefficientWeight
    D.coefficientWeight_pos D.coefficientIsDependent W.rank.filtration.rank_le_degree d k l e m n

theorem top_inter_dependentWordIdeal (k : ℕ) :
    D.coefficientFreeFiltration.layer s r ⊓ (D.dependentWordIdeal 0 k 0).toSubmodule =
      D.dependentWordLayer s k r :=
  FreeDegreeRankLieAlgebra.topLayer_inter_markedIdeal D.CoefficientAlphabet s r D.coefficientWeight
    D.coefficientWeight_pos D.coefficientIsDependent W.rank.filtration.rank_le_degree k

variable {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.top_inter_dependentWordIdeal_le_ker :
    D.coefficientFreeFiltration.layer s r ⊓ (D.dependentWordIdeal 0 2 0).toSubmodule ≤
      (B.freeFrequency D).ker := by
  rw [D.top_inter_dependentWordIdeal]
  exact B.dependentWordLayer_top_le_ker D

theorem CoefficientBases.exists_dependent_word_quotient_frequency :
    ∃ ξ : (D.CoefficientFreeLieAlgebra ⧸ (D.dependentWordIdeal 0 2 0).toSubmodule) →ₗ[ℚ] ℚ,
      ∀ x ∈ D.coefficientFreeFiltration.layer s r,
        ξ ((D.dependentWordIdeal 0 2 0).toSubmodule.mkQ x) = B.freeFrequency D x :=
  exists_quotient_functional_preserving_subspace (D.coefficientFreeFiltration.layer s r)
    (D.dependentWordIdeal 0 2 0).toSubmodule (B.freeFrequency D)
    (B.top_inter_dependentWordIdeal_le_ker D)

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3

theorem lieQuotient_mapIdeal_abelian {L : Type*} [LieRing L] [LieAlgebra ℚ L]
    (J K : LieIdeal ℚ L) (hK : ∀ a ∈ K, ∀ b ∈ K, ⁅a, b⁆ ∈ J)
    {x y : L ⧸ J} (hx : x ∈ K.map (lieQuotientMap J)) (hy : y ∈ K.map (lieQuotientMap J)) :
    ⁅x, y⁆ = 0 := by
  obtain ⟨a, rfl⟩ := LieIdeal.mem_map_of_surjective
    (f := lieQuotientMap J) (I := K) (lieQuotientMap_surjective J) hx
  obtain ⟨b, rfl⟩ := LieIdeal.mem_map_of_surjective
    (f := lieQuotientMap J) (I := K) (lieQuotientMap_surjective J) hy
  exact ((lieQuotientMap J).map_lie a.val b.val).symm.trans
    ((lieQuotientMap_eq_zero J ⁅a.val, b.val⁆).mpr (hK a.val a.property b.val b.property))

end Erdos3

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

abbrev DependentQuotient := D.CoefficientFreeLieAlgebra ⧸ D.dependentWordIdeal 0 2 0

noncomputable def dependentQuotientMap : D.CoefficientFreeLieAlgebra →ₗ⁅ℚ⁆ D.DependentQuotient :=
  lieQuotientMap (D.dependentWordIdeal 0 2 0)

noncomputable def dependentQuotientFiltration : DegreeRankLieFiltration D.DependentQuotient s r :=
  D.coefficientFreeFiltration.quotientLie (D.dependentWordIdeal 0 2 0)
    D.coefficientFreeFiltration.rank_le_degree (by
      rw [D.coefficientFreeFiltration.terminal]
      exact bot_le)

theorem dependentQuotientMap_mem_layer {d i : ℕ} {x : D.CoefficientFreeLieAlgebra}
    (hx : x ∈ D.coefficientFreeFiltration.layer d i) :
    D.dependentQuotientMap x ∈ D.dependentQuotientFiltration.layer d i := ⟨x, hx, rfl⟩

noncomputable def dependentQuotientLinearIdeal : LieIdeal ℚ D.DependentQuotient :=
  (D.dependentWordIdeal 0 1 0).map D.dependentQuotientMap

theorem dependentQuotientLinearIdeal_abelian {x y : D.DependentQuotient}
    (hx : x ∈ D.dependentQuotientLinearIdeal) (hy : y ∈ D.dependentQuotientLinearIdeal) :
    ⁅x, y⁆ = 0 := by
  exact lieQuotient_mapIdeal_abelian (D.dependentWordIdeal 0 2 0) (D.dependentWordIdeal 0 1 0)
    (fun _ ha _ hb => D.dependentWordLayer_lie_mem
      (d := 0) (e := 0) (k := 1) (m := 1) (l := 0) (n := 0) ha hb) hx hy

theorem CoefficientBases.exists_dependentQuotient_top_frequency {Q : ℝ} (B : D.CoefficientBases Q) :
    ∃ ξ : D.DependentQuotient →ₗ[ℚ] ℚ,
      ∀ x ∈ D.coefficientFreeFiltration.layer s r, ξ (D.dependentQuotientMap x) = B.freeFrequency D x :=
  B.exists_dependent_word_quotient_frequency D

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open Module NilpotentLieBCHGroup RationalFilteredNilmanifold
open scoped TensorProduct

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem exists_uniform_dependentQuotient_comparison (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {r N : ℕ} [NeZero N] {b p q P M Q : ℝ}
      {W : NativeDegreeRankFamily s (r + 1) (ZMod N) b} {out : Fin W.outputDim}
      {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q}
      (D : R.CommonData P) (B : D.CoefficientBases M)
      {d e : ℕ} (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s d)
      (F : RationalFilteredNilmanifold D.DependentQuotient s e)
      (T : E.DegreeRankStructure (r + 1)) (S : F.DegreeRankStructure (r + 1))
      [TopologicalSpace (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [T2Space (ℝ ⊗[ℚ] D.CoefficientFreeLieAlgebra)]
      [TopologicalSpace (ℝ ⊗[ℚ] D.DependentQuotient)]
      [IsTopologicalAddGroup (ℝ ⊗[ℚ] D.DependentQuotient)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] D.DependentQuotient)]
      [T2Space (ℝ ⊗[ℚ] D.DependentQuotient)]
      (I J σ : Type) [Fintype I] [Fintype J]
      (V : E.UnitVerticalObservable (T.realSubgroup s (r + 1)) I Q)
      (U : F.UnitVerticalObservable (S.realSubgroup s (r + 1)) J Q)
      (hmap : E.lattice ≤ F.lattice.comap (mapOfSteps
        (hL := E.filtration.lowerCentralSeries_eq_bot)
        (hM := F.filtration.lowerCentralSeries_eq_bot) D.dependentQuotientMap)),
      T.filtration = D.coefficientFreeFiltration →
      S.filtration = D.dependentQuotientFiltration →
      0 ≤ Q → T.ComplexityLE Q → S.ComplexityLE Q →
      (∀ i j, rationalLogHeight (F.basis.repr (D.dependentQuotientMap (E.basis j)) i) ≤ Q) →
      V.frequency = B.freeFrequency D →
      (∀ x ∈ D.coefficientFreeFiltration.layer s (r + 1),
        U.frequency (D.dependentQuotientMap x) = B.freeFrequency D x) →
      ∀ w : σ → ℕ,
        E.HasUniformLowerRankUnitFamily T
          (mapDifferenceObservable V U D.dependentQuotientMap hmap) w ((Q + C) ^ C) := by
  obtain ⟨C, hC, hcomparison⟩ := exists_uniform_lower_rank_map_difference s
  refine ⟨C, hC, ?_⟩
  intro r N _ b p q P M Q W out H R D B d e E F T S _ _ _ _ _ _ _ _
    I J σ _ _ V U hmap hT hS hQ hTc hSc hentries hV hU w
  apply hcomparison E F T S D.dependentQuotientMap hmap V U hQ hTc hSc hentries
  · intro x hx
    rw [hS]
    apply D.dependentQuotientMap_mem_layer
    rwa [hT] at hx
  · intro x hx
    rw [hT] at hx
    rw [hV]
    exact (hU x hx).symm

end Erdos3.NativeRankRelation.CommonData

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

variable {s r N : ℕ} [NeZero N] {b p q P Q : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H₀ : Finset (ZMod N)} {R : NativeRankRelation W out H₀ p q} (D : R.CommonData P)
  (B : D.CoefficientBases Q) {n : ℕ}
  (E : RationalFilteredNilmanifold D.CoefficientFreeLieAlgebra s n)
  (T : E.DegreeRankStructure r) (hT : T.filtration = D.coefficientFreeFiltration)
  {H : ℕ} (hH : 1 ≤ H)
  (hbracket : ∀ i j k, RationalHeightLE (lieStructureConstants E.basis i j k) H)
  (hdegree : ∀ i a j, RationalHeightLE (E.basis.repr (E.layerBasis i a).val j) H)
  (hrank : ∀ i j a k, RationalHeightLE (E.basis.repr (T.basis i j a).val k) H)
  (hgen : ∀ i j, RationalHeightLE (E.basis.repr (D.coefficientFreeGenerator i) j) H)
  (hfreq : ∀ i, RationalHeightLE (B.freeFrequency D (E.basis i)) H)

include T hT hH hbracket hdegree hrank hgen hfreq in
theorem CoefficientBases.exists_dependentQuotient_integral_model (l : ℕ) (hl : 0 < l) :
    ∃ m : ℕ, m ≤ n ∧ ∃ d : ℕ, d ≤ n ∧ ∃ u : ℕ, u ≤ d ∧
      let K := rankQuotientHeight n m d u (lieTreeHeight n H s)
      ∃ G : RationalFilteredNilmanifold D.DependentQuotient s d,
        ∃ S : G.DegreeRankStructure r,
          S.filtration = D.dependentQuotientFiltration ∧
          l ∣ G.grid ∧
          G.grid ≤ bchIntegralDenominatorBound s * K ^ (d ^ 3) * (l * K ^ d) ∧
          bchSubgroupCoordinates G.basis G.lattice = scaledIntegerGrid G.grid ∧
          (∀ i j, RationalHeightLE (G.basis.repr (D.dependentQuotientMap (E.basis j)) i) K) ∧
          ∃ ξ : D.DependentQuotient →ₗ[ℚ] ℚ,
            (∀ x ∈ D.coefficientFreeFiltration.layer s r,
              ξ (D.dependentQuotientMap x) = B.freeFrequency D x) ∧
            (∀ i, RationalHeightLE (ξ (G.basis i)) K) ∧
            (∀ z : G.filtration.Group, z ∈ G.lattice → ∃ a : ℤ, ξ z.coord = a) ∧
            ∀ v : ℝ, (d : ℝ) ≤ v → (G.grid : ℝ) ≤ Real.exp v →
              (K : ℝ) ≤ Real.exp v → S.ComplexityLE v := by
  classical
  let I := D.dependentWordIdeal 0 2 0
  let H' := lieTreeHeight n H s
  have hHH' : H ≤ H' := lieTreeHeight_ge_input n H s
  have hb : ∃ b' : ∀ i : Fin (s + 1),
      Basis (Fin (finrank ℚ (T.filtration.associatedDegree.layer (i.val + 1)))) ℚ
        (T.filtration.associatedDegree.layer (i.val + 1)),
      ∀ i a j, RationalHeightLE (E.basis.repr (b' i a).val j) H' := by
    rw [T.associated]
    exact ⟨E.layerBasis, fun i a j => (hdegree i a j).mono hHH'⟩
  obtain ⟨b', hb'⟩ := hb
  obtain ⟨a, ha⟩ := exists_markedLieSpan_bounded_basis D.coefficientFreeFiltration E.basis
    D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    D.coefficientWeight_pos D.coefficientFreeGenerator_mem_layer hbracket hgen 0 2 0
  change Basis (Fin (finrank ℚ I.toSubmodule)) ℚ I at a
  have ha' : ∀ i j, RationalHeightLE (E.basis.repr (a i).val j) H' := by
    intro i j
    have h := ha i j
    change RationalHeightLE (E.basis.repr (a i).val j)
      (lieTreeHeight (Fintype.card (Fin n)) H s) at h
    simpa only [Fintype.card_fin, H'] using h
  have hann : T.filtration.layer s r ⊓ I.toSubmodule ≤ (B.freeFrequency D).ker := by
    rw [hT]
    exact B.top_inter_dependentWordIdeal_le_ker D
  obtain ⟨m, hm, d, hd, u, hu, f, hproj, hc, hbq, hrq, ξ, hξ, hξH⟩ :=
    exists_bounded_rank_quotient_data T.filtration E.basis b' T.basis I a
      (B.freeFrequency D) hann (hH.trans hHH') hb'
      (fun i j a k => (hrank i j a k).mono hHH') ha'
      (fun i j k => (hbracket i j k).mono hHH') (fun i => (hfreq i).mono hHH')
  let K := rankQuotientHeight n m d u H'
  have hm' : m ≤ n := by
    let _ : FiniteDimensional ℚ D.CoefficientFreeLieAlgebra := E.basis.finiteDimensional_of_finite
    have hn : finrank ℚ D.CoefficientFreeLieAlgebra = n := by
      simpa only [Fintype.card_fin] using finrank_eq_card_basis E.basis
    exact hm.trans ((Submodule.finrank_le I.toSubmodule).trans_eq hn)
  have hbq' : ∀ i : Fin (s + 1), ∃ bq : Basis
      (Fin (finrank ℚ (D.dependentQuotientFiltration.associatedDegree.layer (i.val + 1)))) ℚ
        (D.dependentQuotientFiltration.associatedDegree.layer (i.val + 1)),
      ∀ a j, RationalHeightLE (f.repr (bq a).val j) K := by
    intro i
    have h := hbq i
    rw [hT] at h
    exact h
  have hrq' : ∀ i j : Fin (s + 1), ∃ cq : Basis
      (Fin (finrank ℚ (D.dependentQuotientFiltration.layer i.val j.val))) ℚ
        (D.dependentQuotientFiltration.layer i.val j.val),
      ∀ a k, RationalHeightLE (f.repr (cq a).val k) K := by
    intro i j
    have h := hrq i j
    rw [hT] at h
    exact h
  choose bq hbqH using hbq'
  choose cq hcqH using hrq'
  obtain ⟨grid, hgrid, hdiv, hbound, G, S, hSF, hGf, hGgrid, hcoords, hint, hcomplex⟩ :=
    D.dependentQuotientFiltration.exists_bounded_rank_integral_model_with_frequency
      f bq cq hbqH hcqH hc ξ hξH l hl
  refine ⟨m, hm', d, hd, u, hu, G, S, hSF, hGgrid.symm ▸ hdiv,
    hGgrid.symm ▸ hbound, ?_, ?_, ξ, ?_, ?_, hint, ?_⟩
  · rwa [hGgrid]
  · intro i j
    rw [hGf]
    exact hproj i j
  · intro x hx
    apply hξ x
    rwa [hT]
  · intro i
    rw [hGf]
    exact hξH i
  · intro v hdv hgv hKv
    apply hcomplex v hdv
    · rwa [← hGgrid]
    · exact hKv

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MarkedPolynomialGenerators
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial

variable {I σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem markedLieSpan_le_markedDegree {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (d k l : ℕ) :
    markedLieSpan v w marked d k l ≤ F.layer k l := by
  apply Submodule.span_le.mpr
  rintro x ⟨a, _, hk, hl, rfl⟩
  have hweight := hk.trans
    ((lieTreeMarkedCount_le_length marked a).trans (lieTree_length_le_weight w hw a))
  exact F.degree_antitone l hweight
    (F.rank_antitone (lieTreeWeight w a) hl (F.lieTreeEval_mem_length v w hv a))

noncomputable def markedPolynomialLayer (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (d k l : ℕ) : Submodule ℚ (VectorPolynomial σ ℚ L) where
  carrier := {p | ∀ α, coefficients p α ∈
    markedLieSpan v w marked d (k + Finsupp.weight (fun _ : σ => 1) α) l}
  zero_mem' := by intro α; simp only [map_zero, Finsupp.zero_apply, Submodule.zero_mem]
  add_mem' hp hq := by
    intro α
    simpa only [map_add, Finsupp.add_apply] using (markedLieSpan v w marked _ _ _).add_mem (hp α) (hq α)
  smul_mem' c p hp := by
    intro α
    simpa only [map_smul, Finsupp.smul_apply] using (markedLieSpan v w marked _ _ _).smul_mem c (hp α)

theorem markedPolynomialLayer_antitone (v : I → L) (w : I → ℕ) (marked : I → Bool)
    {d e k m l n : ℕ} (hde : d ≤ e) (hkm : k ≤ m) (hln : l ≤ n) :
    markedPolynomialLayer (σ := σ) v w marked e m n ≤ markedPolynomialLayer v w marked d k l := by
  intro p hp α
  exact markedLieSpan_antitone v w marked hde (Nat.add_le_add_right hkm _) hln (hp α)

theorem monomial_mem_markedPolynomialLayer (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (d k l : ℕ) (α : σ →₀ ℕ) {x : L}
    (hx : x ∈ markedLieSpan v w marked d (k + Finsupp.weight (fun _ : σ => 1) α) l) :
    monomial (R := ℚ) α x ∈ markedPolynomialLayer v w marked d k l := by
  classical
  intro β
  by_cases h : α = β
  · subst β
    simpa only [coefficients_monomial, Finsupp.single_eq_same] using hx
  · simp only [coefficients_monomial, Finsupp.single_eq_of_ne (Ne.symm h), Submodule.zero_mem]

theorem markedPolynomialLayer_lie_mem (v : I → L) (w : I → ℕ) (marked : I → Bool)
    {d e k m l n : ℕ} {p q : VectorPolynomial σ ℚ L}
    (hp : p ∈ markedPolynomialLayer v w marked d k l)
    (hq : q ∈ markedPolynomialLayer v w marked e m n) :
    ⁅p, q⁆ ∈ markedPolynomialLayer v w marked (d + e) (k + m) (l + n) := by
  classical
  rw [← sum_monomial_coefficients p, ← sum_monomial_coefficients q]
  simp only [Finsupp.sum, sum_lie_sum]
  apply Submodule.sum_mem
  intro α _
  apply Submodule.sum_mem
  intro β _
  rw [lie_monomial]
  apply monomial_mem_markedPolynomialLayer
  simpa only [map_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    markedLieSpan_lie_mem v w marked (hp α) (hq β)

theorem markedPolynomialLayer_directionalDerivative [Fintype σ]
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (h : σ → ℚ)
    {d k l : ℕ} {p : VectorPolynomial σ ℚ L} (hp : p ∈ markedPolynomialLayer v w marked d k l) :
    directionalDerivative h p ∈ markedPolynomialLayer v w marked d (k + 1) l := by
  intro α
  change coefficients (directionalDerivative h p) α ∈
    markedLieSpan v w marked d (k + 1 + Finsupp.weight (fun _ : σ => 1) α) l
  rw [coefficients_directionalDerivative]
  apply (markedLieSpan v w marked d (k + 1 + Finsupp.weight (fun _ : σ => 1) α) l).sum_mem
  intro i _
  have he : k + Finsupp.weight (fun _ : σ => 1) (α + Finsupp.single i 1) =
      k + 1 + Finsupp.weight (fun _ : σ => 1) α := by
    rw [map_add, Finsupp.weight_single, one_smul]
    omega
  have hi := hp (α + Finsupp.single i 1)
  rw [he] at hi
  exact (markedLieSpan v w marked _ _ _).smul_mem _
    ((markedLieSpan v w marked _ _ _).smul_mem _ hi)

noncomputable def markedPolynomialAlgebra (v : I → L) (w : I → ℕ) (marked : I → Bool) :
    LieSubalgebra ℚ (VectorPolynomial σ ℚ L) :=
  { markedPolynomialLayer (σ := σ) v w marked 0 0 0 with
    lie_mem' := by
      intro p q hp hq
      change ⁅p, q⁆ ∈ markedPolynomialLayer v w marked 0 0 0
      exact markedPolynomialLayer_lie_mem v w marked
        (d := 0) (e := 0) (k := 0) (m := 0) (l := 0) (n := 0) hp hq }

theorem markedPolynomialAlgebra_le_adapted {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) :
    markedPolynomialAlgebra (σ := σ) v w marked ≤ F.associatedDegree.adaptedLieSubalgebra (fun _ => 1) := by
  intro p hp α
  have ha := hp α
  rw [Nat.zero_add] at ha
  exact markedLieSpan_le_markedDegree F v w marked hw hv 0 _ 0 ha

theorem markedPolynomialLayer_terminal {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (d l : ℕ) :
    markedPolynomialLayer (σ := σ) v w marked d (s + 1) l = ⊥ := by
  apply bot_unique
  intro p hp
  change p = 0
  apply coefficients.injective
  ext α
  have h := markedLieSpan_antitone v w marked le_rfl
    (Nat.le_add_right (s + 1) _) le_rfl (hp α)
  simpa only [markedLieSpan_marked_terminal F v w marked hw hv, Submodule.mem_bot,
    map_zero, Finsupp.zero_apply] using h

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial

variable {I σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem markedLieSpan_degree_zero_eq_one (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (hw : ∀ i, 0 < w i) (k l : ℕ) :
    markedLieSpan v w marked 0 k l = markedLieSpan v w marked 1 k l := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro x ⟨a, _, hk, hl, rfl⟩
    exact ⟨a, a.length_pos.trans_le (lieTree_length_le_weight w hw a), hk, hl, rfl⟩
  · exact markedLieSpan_antitone v w marked (Nat.zero_le 1) le_rfl le_rfl

theorem markedPolynomialLayer_degree_zero_eq_one (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (hw : ∀ i, 0 < w i) (k l : ℕ) :
    markedPolynomialLayer (σ := σ) v w marked 0 k l = markedPolynomialLayer v w marked 1 k l := by
  ext p
  change (∀ α, coefficients p α ∈ markedLieSpan v w marked 0
    (k + Finsupp.weight (fun _ : σ => 1) α) l) ↔ _
  simp only [markedLieSpan_degree_zero_eq_one v w marked hw]
  rfl

theorem markedPolynomialLayer_degree_terminal {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (k l : ℕ) :
    markedPolynomialLayer (σ := σ) v w marked (s + 1) k l = ⊥ := by
  apply bot_unique
  intro p hp
  change p = 0
  apply coefficients.injective
  ext α
  have h := markedLieSpan_le_layer F v w marked hv (s + 1) _ l (hp α)
  rw [F.layer_eq_bot_of_past_top (Or.inl (Nat.lt_succ_self s)), Submodule.mem_bot] at h
  simpa only [map_zero, Finsupp.zero_apply] using h

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial

variable {I σ L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem markedPolynomialLayer_eval_mem (v : I → L) (w : I → ℕ) (marked : I → Bool)
    {d k l : ℕ} {p : VectorPolynomial σ ℚ L} (hp : p ∈ markedPolynomialLayer v w marked d k l)
    (t : σ → ℚ) : eval t p ∈ markedLieSpan v w marked d k l := by
  apply (eval_mem_iff_coefficients (markedLieSpan v w marked d k l) p).mpr _ t
  intro α
  exact markedLieSpan_antitone v w marked le_rfl (Nat.le_add_right k _) le_rfl (hp α)

theorem markedPolynomialLayer_eval_frequency_zero {A : Type*} [AddCommGroup A] [Module ℚ A]
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (η : L →ₗ[ℚ] A)
    {d k l : ℕ} (hη : markedLieSpan v w marked d k l ≤ η.ker)
    {p : VectorPolynomial σ ℚ L} (hp : p ∈ markedPolynomialLayer v w marked d k l)
    (t : σ → ℚ) : η (eval t p) = 0 :=
  hη (markedPolynomialLayer_eval_mem v w marked hp t)

theorem markedPolynomialLayer_constant (v : I → L) (w : I → ℕ) (marked : I → Bool)
    {d k l : ℕ} {x : L} (hx : x ∈ markedLieSpan v w marked d k l) :
    monomial (R := ℚ) (0 : σ →₀ ℕ) x ∈ markedPolynomialLayer v w marked d k l := by
  apply monomial_mem_markedPolynomialLayer
  simpa only [map_zero, Nat.add_zero] using hx

theorem markedPolynomialLayer_linear (v : I → L) (w : I → ℕ) (marked : I → Bool)
    {d k l : ℕ} {x : L} (hx : x ∈ markedLieSpan v w marked d (k + 1) l) (i : σ) :
    monomial (R := ℚ) (Finsupp.single i 1) x ∈ markedPolynomialLayer v w marked d k l := by
  apply monomial_mem_markedPolynomialLayer
  simpa only [Finsupp.weight_single, one_smul] using hx

noncomputable def markedAffinePolynomial [Fintype σ] (x : L) (y : σ → L) : VectorPolynomial σ ℚ L :=
  monomial 0 x + ∑ i, monomial (Finsupp.single i 1) (y i)

theorem markedAffinePolynomial_mem [Fintype σ]
    (v : I → L) (w : I → ℕ) (marked : I → Bool) {d k l : ℕ}
    {x : L} {y : σ → L} (hx : x ∈ markedLieSpan v w marked d k l)
    (hy : ∀ i, y i ∈ markedLieSpan v w marked d (k + 1) l) :
    markedAffinePolynomial x y ∈ markedPolynomialLayer v w marked d k l :=
  (markedPolynomialLayer v w marked d k l).add_mem
    (markedPolynomialLayer_constant v w marked hx)
    ((markedPolynomialLayer v w marked d k l).sum_mem
      (fun i _ => markedPolynomialLayer_linear v w marked (hy i) i))

theorem markedAffinePolynomial_eval [Fintype σ] (x : L) (y : σ → L) (t : σ → ℚ) :
    eval t (markedAffinePolynomial x y) = x + ∑ i, t i • y i := by
  classical
  simp [markedAffinePolynomial, eval_monomial]

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial

variable {I σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
  (v : I → L) (w : I → ℕ) (marked : I → Bool)

theorem markedPolynomialLayer_translate (h : σ → ℚ) {d k l : ℕ}
    {p : VectorPolynomial σ ℚ L} (hp : p ∈ markedPolynomialLayer v w marked d k l) :
    translate h p ∈ markedPolynomialLayer v w marked d k l := by
  intro α
  rw [coefficients_translate]
  apply Submodule.sum_mem
  intro β _
  by_cases hc : (polynomialTranslate h (MvPolynomial.monomial β 1)).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    have hd := polynomialDegreeGap_translate_monomial h β (MvPolynomial.mem_support_iff.mpr hc)
    change Finsupp.weight (fun _ : σ => 1) α + 0 ≤ Finsupp.weight (fun _ : σ => 1) β at hd
    exact markedLieSpan_antitone v w marked le_rfl (by omega) le_rfl (hp β)

theorem markedPolynomialLayer_translate_sub (h : σ → ℚ) {d k l : ℕ}
    {p : VectorPolynomial σ ℚ L} (hp : p ∈ markedPolynomialLayer v w marked d k l) :
    translate h p - p ∈ markedPolynomialLayer v w marked d (k + 1) l := by
  intro α
  rw [coefficients_translate_sub]
  apply Submodule.sum_mem
  intro β _
  by_cases hc :
      (polynomialTranslate h (MvPolynomial.monomial β 1) - MvPolynomial.monomial β 1).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    have hd := polynomialDegreeGap_translate_sub_monomial h β (MvPolynomial.mem_support_iff.mpr hc)
    change Finsupp.weight (fun _ : σ => 1) α + 1 ≤ Finsupp.weight (fun _ : σ => 1) β at hd
    exact markedLieSpan_antitone v w marked le_rfl (by omega) le_rfl (hp β)

theorem markedPolynomialLayer_taylorRemainder [Fintype σ] (h : σ → ℚ) {d k l : ℕ}
    {p : VectorPolynomial σ ℚ L} (hp : p ∈ markedPolynomialLayer v w marked d k l) :
    translate h p - p - directionalDerivative h p ∈
      markedPolynomialLayer v w marked d (k + 2) l := by
  rw [← taylorRemainder_apply]
  intro α
  rw [coefficients_taylorRemainder]
  apply Submodule.sum_mem
  intro β _
  by_cases hc : (scalarTaylorRemainder h (MvPolynomial.monomial β 1)).coeff α = 0
  · rw [hc, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    have hd := scalarTaylorRemainder_monomial h β (MvPolynomial.mem_support_iff.mpr hc)
    change Finsupp.weight (fun _ : σ => 1) α + 2 ≤ Finsupp.weight (fun _ : σ => 1) β at hd
    exact markedLieSpan_antitone v w marked le_rfl (by omega) le_rfl (hp β)

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped BigOperators

noncomputable def markedParameterExponents (σ : Type*) [Fintype σ] (s : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_nat_weight_le (fun _ : σ => 1) (by simp) s).toFinset

@[simp] theorem mem_markedParameterExponents {σ : Type*} [Fintype σ] (s : ℕ) (α : σ →₀ ℕ) :
    α ∈ markedParameterExponents σ s ↔ Finsupp.weight (fun _ : σ => 1) α ≤ s := by
  classical
  simp only [markedParameterExponents, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem markedParameterExponents_card_le (σ : Type*) [Fintype σ] (s : ℕ) :
    (markedParameterExponents σ s).card ≤ (Fintype.card σ + 1) ^ s := by
  apply boundedExponentSet_card_le
  intro α hα
  have h := (mem_markedParameterExponents s α).mp hα
  simpa only [Finsupp.weight_apply, smul_eq_mul, mul_one] using h

variable {I σ L : Type*} [Fintype I] [Fintype σ] [LieRing L] [LieAlgebra ℚ L]

noncomputable def finiteMarkedPolynomialValues (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (s d k l : ℕ) : Finset (VectorPolynomial σ ℚ L) := by
  classical
  exact (markedParameterExponents σ s).biUnion (fun α =>
    (finiteMarkedLieValues v w marked s d (k + Finsupp.weight (fun _ : σ => 1) α) l).image
      (monomial (R := ℚ) α))

theorem finiteMarkedPolynomialValues_mem (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (s d k l : ℕ) {p : VectorPolynomial σ ℚ L}
    (hp : p ∈ finiteMarkedPolynomialValues v w marked s d k l) :
    p ∈ markedPolynomialLayer v w marked d k l := by
  classical
  obtain ⟨α, _, hα⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hα
  exact monomial_mem_markedPolynomialLayer v w marked d k l α
    (finiteMarkedLieValues_mem v w marked s d _ l hx)

omit [Fintype I] [Fintype σ] in
theorem markedPolynomialLayer_degreeLE {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) {d k l : ℕ} {p : VectorPolynomial σ ℚ L}
    (hp : p ∈ markedPolynomialLayer v w marked d k l) : DegreeLE (fun _ : σ => 1) s p := by
  intro α hα
  have hm := markedLieSpan_antitone v w marked le_rfl
    (by omega : s + 1 ≤ k + Finsupp.weight (fun _ : σ => 1) α) le_rfl (hp α)
  simpa only [markedLieSpan_marked_terminal F v w marked hw hv, Submodule.mem_bot] using hm

theorem monomial_mem_span_finiteMarkedPolynomialValues {s r : ℕ}
    (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)
    (d k l : ℕ) (α : σ →₀ ℕ) (hα : Finsupp.weight (fun _ : σ => 1) α ≤ s)
    {x : L} (hx : x ∈ markedLieSpan v w marked d (k + Finsupp.weight (fun _ : σ => 1) α) l) :
    monomial (R := ℚ) α x ∈
      Submodule.span ℚ (finiteMarkedPolynomialValues (σ := σ) v w marked s d k l : Set (VectorPolynomial σ ℚ L)) := by
  classical
  rw [markedLieSpan_eq_finite_span F v w marked hw hv] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Submodule.subset_span (Finset.mem_biUnion.mpr
      ⟨α, (mem_markedParameterExponents s α).mpr hα, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩)
  | zero => simp only [monomial, TensorProduct.tmul_zero, Submodule.zero_mem]
  | add y z _ _ hy hz =>
    simpa only [monomial, TensorProduct.tmul_add] using Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    simpa only [monomial, TensorProduct.tmul_smul] using Submodule.smul_mem _ c hy

theorem markedPolynomialLayer_eq_finite_span {s r : ℕ} (F : DegreeRankLieFiltration L s r)
    (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (d k l : ℕ) :
    markedPolynomialLayer (σ := σ) v w marked d k l =
      Submodule.span ℚ (finiteMarkedPolynomialValues (σ := σ) v w marked s d k l : Set (VectorPolynomial σ ℚ L)) := by
  classical
  apply le_antisymm
  · intro p hp
    have hdeg := (degreeLE_iff (fun _ : σ => 1) s p).mp
      (markedPolynomialLayer_degreeLE F v w marked hw hv hp)
    rw [← sum_monomial_coefficients p]
    simp only [Finsupp.sum]
    apply Submodule.sum_mem
    intro α hα
    exact monomial_mem_span_finiteMarkedPolynomialValues F v w marked hw hv d k l α
      (hdeg α hα) (hp α)
  · exact Submodule.span_le.mpr
      (fun _ hp => finiteMarkedPolynomialValues_mem v w marked s d k l hp)

theorem finiteMarkedPolynomialValues_card_le (v : I → L) (w : I → ℕ) (marked : I → Bool)
    (s d k l : ℕ) :
    (finiteMarkedPolynomialValues (σ := σ) v w marked s d k l).card ≤
      (Fintype.card σ + 1) ^ s * (Fintype.card I + 2) ^ (3 ^ s) := by
  classical
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _α ∈ markedParameterExponents σ s, (Fintype.card I + 2) ^ (3 ^ s) := by
      apply Finset.sum_le_sum
      intro α _
      exact Finset.card_image_le.trans (finiteMarkedLieValues_card_le v w marked s d _ l)
    _ = (markedParameterExponents σ s).card * (Fintype.card I + 2) ^ (3 ^ s) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (markedParameterExponents_card_le σ s)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MarkedShiftGeneratorBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)

noncomputable def markedShiftSubalgebra (t : ℕ) :
    LieSubalgebra ℚ (F.associatedDegree.PolynomialShiftAlgebra t) where
  carrier := {x | x.left.val ∈ markedPolynomialLayer v w marked 0 0 0}
  zero_mem' := (markedPolynomialLayer v w marked 0 0 0).zero_mem
  add_mem' hx hy := (markedPolynomialLayer v w marked 0 0 0).add_mem hx hy
  smul_mem' c _ hx := (markedPolynomialLayer v w marked 0 0 0).smul_mem c hx
  lie_mem' := by
    intro x y hx hy
    change ⁅x.left.val, y.left.val⁆ + directionalDerivative x.right y.left.val -
      directionalDerivative y.right x.left.val ∈ markedPolynomialLayer v w marked 0 0 0
    have hder (h : Fin t → ℚ) (p : VectorPolynomial (Fin t) ℚ L)
        (hp : p ∈ markedPolynomialLayer v w marked 0 0 0) :
        directionalDerivative h p ∈ markedPolynomialLayer v w marked 0 0 0 :=
      markedPolynomialLayer_antitone v w marked le_rfl (Nat.zero_le 1) le_rfl
        (markedPolynomialLayer_directionalDerivative v w marked h (d := 0) (k := 0) (l := 0) hp)
    exact (markedPolynomialLayer v w marked 0 0 0).sub_mem
      ((markedPolynomialLayer v w marked 0 0 0).add_mem
        (markedPolynomialLayer_lie_mem v w marked
          (d := 0) (e := 0) (k := 0) (m := 0) (l := 0) (n := 0) hx hy)
        (hder x.right y.left.val hy)) (hder y.right x.left.val hx)

theorem markedShiftSubalgebra_contains_direction (t : ℕ) (h : RationalTorus.Algebra t) :
    (⟨0, h⟩ : F.associatedDegree.PolynomialShiftAlgebra t) ∈ markedShiftSubalgebra F v w marked t :=
  (markedPolynomialLayer v w marked 0 0 0).zero_mem

theorem markedShiftSubalgebra_contains_polynomial (hw : ∀ i, 0 < w i)
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ)
    (p : markedPolynomialAlgebra (σ := Fin t) v w marked) :
    (⟨⟨p.val, markedPolynomialAlgebra_le_adapted F v w marked hw hv p.property⟩, 0⟩ :
      F.associatedDegree.PolynomialShiftAlgebra t) ∈ markedShiftSubalgebra F v w marked t := p.property

noncomputable def markedShiftFiltration (t : ℕ) :
    NilpotentLieFiltration (markedShiftSubalgebra F v w marked t) (max 1 (2 * s)) :=
  (F.associatedDegree.polynomialShiftFiltration t).restrictLieSubalgebra
    (markedShiftSubalgebra F v w marked t)

theorem markedShift_lowerCentralSeries_eq_bot (t : ℕ) :
    LieModule.lowerCentralSeries ℚ (markedShiftSubalgebra F v w marked t)
      (markedShiftSubalgebra F v w marked t) (max 1 (2 * s)) = ⊥ :=
  (markedShiftFiltration F v w marked t).lowerCentralSeries_eq_bot

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)

noncomputable def markedShiftPolynomialSubmodule (t d k l : ℕ) :
    Submodule ℚ (markedShiftSubalgebra F v w marked t) where
  carrier := {x | x.val.right = 0 ∧ x.val.left.val ∈ markedPolynomialLayer v w marked d k l}
  zero_mem' := ⟨rfl, (markedPolynomialLayer v w marked d k l).zero_mem⟩
  add_mem' := by
    intro x y hx hy
    constructor
    · change x.val.right + y.val.right = (0 : RationalTorus.Algebra t)
      rw [hx.1, hy.1, add_zero]
    · exact (markedPolynomialLayer v w marked d k l).add_mem hx.2 hy.2
  smul_mem' c x hx := by
    constructor
    · change c • x.val.right = 0
      rw [hx.1, smul_zero]
    · exact (markedPolynomialLayer v w marked d k l).smul_mem c hx.2

noncomputable def markedShiftSecondIdeal (t : ℕ) :
    LieIdeal ℚ (markedShiftSubalgebra F v w marked t) :=
  { markedShiftPolynomialSubmodule F v w marked t 0 2 0 with
    lie_mem := by
      intro x y hy
      constructor
      · rfl
      · change ⁅x.val.left.val, y.val.left.val⁆ + directionalDerivative x.val.right y.val.left.val -
          directionalDerivative y.val.right x.val.left.val ∈ markedPolynomialLayer v w marked 0 2 0
        rw [hy.1]
        have hz : directionalDerivative (0 : Fin t → ℚ) x.val.left.val = 0 := by
          simp only [directionalDerivative, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
            LinearMap.zero_apply]
        change ⁅x.val.left.val, y.val.left.val⁆ + directionalDerivative x.val.right y.val.left.val -
          directionalDerivative (0 : Fin t → ℚ) x.val.left.val ∈ markedPolynomialLayer v w marked 0 2 0
        rw [hz, sub_zero]
        apply (markedPolynomialLayer v w marked 0 2 0).add_mem
        · exact markedPolynomialLayer_lie_mem v w marked
            (d := 0) (e := 0) (k := 0) (m := 2) (l := 0) (n := 0) x.property hy.2
        · exact markedPolynomialLayer_antitone v w marked le_rfl (by omega : 2 ≤ 2 + 1) le_rfl
            (markedPolynomialLayer_directionalDerivative v w marked x.val.right
              (d := 0) (k := 2) (l := 0) hy.2) }

abbrev MarkedShiftQuotient (t : ℕ) :=
  markedShiftSubalgebra F v w marked t ⧸ markedShiftSecondIdeal F v w marked t

theorem markedShiftQuotient_lowerCentralSeries_eq_bot (t : ℕ) :
    LieModule.lowerCentralSeries ℚ (MarkedShiftQuotient F v w marked t)
      (MarkedShiftQuotient F v w marked t) (max 1 (2 * s)) = ⊥ :=
  lie_quotient_lowerCentralSeries_eq_bot (markedShift_lowerCentralSeries_eq_bot F v w marked t)
    (markedShiftSecondIdeal F v w marked t)

abbrev MarkedShiftQuotientGroup (t : ℕ) :=
  NilpotentLieBCHGroup (MarkedShiftQuotient F v w marked t) (max 1 (2 * s))
    (markedShiftQuotient_lowerCentralSeries_eq_bot F v w marked t)

noncomputable def markedShiftEval (t : ℕ) (a : Fin t → ℚ) :
    markedShiftSubalgebra F v w marked t →ₗ[ℚ] L where
  toFun x := eval a x.val.left.val
  map_add' x y := (eval a).map_add x.val.left.val y.val.left.val
  map_smul' c x := (eval a).map_smul c x.val.left.val

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)

noncomputable def markedShiftBiLayer (t h n : ℕ) :
    Submodule ℚ (markedShiftSubalgebra F v w marked t) where
  carrier := {x | x.val.left.val ∈ markedPolynomialLayer v w marked n h 0 ∧
    (n ≠ 0 ∨ 1 < h → x.val.right = 0)}
  zero_mem' := ⟨(markedPolynomialLayer v w marked n h 0).zero_mem, fun _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨(markedPolynomialLayer v w marked n h 0).add_mem hx.1 hy.1, ?_⟩
    intro hc
    change x.val.right + y.val.right = 0
    rw [hx.2 hc, hy.2 hc, add_zero]
  smul_mem' c x hx := by
    refine ⟨(markedPolynomialLayer v w marked n h 0).smul_mem c hx.1, ?_⟩
    intro hc
    change c • x.val.right = 0
    rw [hx.2 hc, smul_zero]

theorem markedShiftBiLayer_antitone (t : ℕ) {h k n m : ℕ} (hh : h ≤ k) (hn : n ≤ m) :
    markedShiftBiLayer F v w marked t k m ≤ markedShiftBiLayer F v w marked t h n := by
  intro x hx
  refine ⟨markedPolynomialLayer_antitone v w marked hn hh le_rfl hx.1, ?_⟩
  intro hc
  exact hx.2 (by omega)

theorem markedShiftBiLayer_zero (t : ℕ) : markedShiftBiLayer F v w marked t 0 0 = ⊤ := by
  apply top_unique
  intro x _
  refine ⟨x.property, ?_⟩
  intro hc
  omega

theorem markedPolynomialLayer_shiftDerivative {t h n k m : ℕ} (u : Fin t → ℚ)
    (hu : n ≠ 0 ∨ 1 < h → u = 0) {p : VectorPolynomial (Fin t) ℚ L}
    (hp : p ∈ markedPolynomialLayer v w marked m k 0) :
    directionalDerivative u p ∈ markedPolynomialLayer v w marked (n + m) (h + k) 0 := by
  by_cases ha : n = 0 ∧ h ≤ 1
  · obtain ⟨rfl, hh⟩ := ha
    have hd := markedPolynomialLayer_directionalDerivative v w marked u hp
    simpa only [Nat.zero_add] using
      markedPolynomialLayer_antitone v w marked le_rfl (by omega : h + k ≤ k + 1) le_rfl hd
  · have hz := hu (by omega)
    rw [hz]
    simp only [directionalDerivative, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
      LinearMap.zero_apply, Submodule.zero_mem]

theorem markedShiftBiLayer_lie_mem (t : ℕ) {h k n m : ℕ}
    {x y : markedShiftSubalgebra F v w marked t}
    (hx : x ∈ markedShiftBiLayer F v w marked t h n)
    (hy : y ∈ markedShiftBiLayer F v w marked t k m) :
    ⁅x, y⁆ ∈ markedShiftBiLayer F v w marked t (h + k) (n + m) := by
  constructor
  · change ⁅x.val.left.val, y.val.left.val⁆ + directionalDerivative x.val.right y.val.left.val -
      directionalDerivative y.val.right x.val.left.val ∈ markedPolynomialLayer v w marked (n + m) (h + k) 0
    apply (markedPolynomialLayer v w marked (n + m) (h + k) 0).sub_mem
    · exact (markedPolynomialLayer v w marked (n + m) (h + k) 0).add_mem
        (markedPolynomialLayer_lie_mem v w marked (l := 0) (n := 0) hx.1 hy.1)
        (markedPolynomialLayer_shiftDerivative v w marked x.val.right hx.2 hy.1)
    · simpa only [Nat.add_comm] using
        markedPolynomialLayer_shiftDerivative v w marked y.val.right hy.2 hx.1
  · intro _
    rfl

theorem markedShiftBiLayer_eq_polynomialSubmodule (t h n : ℕ) (hc : n ≠ 0 ∨ 1 < h) :
    markedShiftBiLayer F v w marked t h n = markedShiftPolynomialSubmodule F v w marked t n h 0 := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.2 hc, hx.1⟩
  · intro hx
    exact ⟨hx.2, fun _ => hx.1⟩

theorem markedShiftBiLayer_second (t : ℕ) :
    markedShiftBiLayer F v w marked t 2 0 = (markedShiftSecondIdeal F v w marked t).toSubmodule :=
  markedShiftBiLayer_eq_polynomialSubmodule F v w marked t 2 0 (Or.inr (by decide))

theorem markedShiftBiLayer_positive (hw : ∀ i, 0 < w i) (t : ℕ) :
    markedShiftBiLayer F v w marked t 0 1 ⊔ markedShiftBiLayer F v w marked t 1 0 = ⊤ := by
  apply top_unique
  intro x _
  let p : markedShiftSubalgebra F v w marked t := ⟨⟨x.val.left, 0⟩, x.property⟩
  let q : markedShiftSubalgebra F v w marked t :=
    ⟨⟨0, x.val.right⟩, (markedPolynomialLayer v w marked 0 0 0).zero_mem⟩
  have hp : p ∈ markedShiftBiLayer F v w marked t 0 1 := by
    exact ⟨(markedPolynomialLayer_degree_zero_eq_one v w marked hw 0 0).le x.property,
      fun _ => rfl⟩
  have hq : q ∈ markedShiftBiLayer F v w marked t 1 0 := by
    refine ⟨(markedPolynomialLayer v w marked 0 1 0).zero_mem, ?_⟩
    intro hc
    omega
  have he : p + q = x := by
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · change x.val.left + 0 = x.val.left
      exact add_zero _
    · change 0 + x.val.right = x.val.right
      exact zero_add _
  have hx := Submodule.add_mem _ (Submodule.mem_sup_left hp) (Submodule.mem_sup_right hq)
  rwa [he] at hx

theorem markedShiftBiLayer_degree_terminal
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (t h : ℕ) :
    markedShiftBiLayer F v w marked t h (s + 1) = ⊥ := by
  apply bot_unique
  intro x hx
  have hp : x.val.left.val = 0 := by
    simpa only [markedPolynomialLayer_degree_terminal F v w marked hv, Submodule.mem_bot] using hx.1
  have hq : x.val.right = 0 := hx.2 (Or.inl (by omega))
  change x = 0
  apply Subtype.ext
  apply LieAlgebra.SemiDirectSum.ext
  · apply Subtype.ext
    change x.val.left.val = 0
    exact hp
  · change x.val.right = 0
    exact hq

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial NilpotentLieBCHGroup

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (t : ℕ)

noncomputable def markedShiftDirection (h : Fin t → ℚ) : markedShiftSubalgebra F v w marked t :=
  ⟨⟨0, h⟩, markedShiftSubalgebra_contains_direction F v w marked t h⟩

theorem markedShiftDirection_lie_left (h : Fin t → ℚ) (x : markedShiftSubalgebra F v w marked t) :
    (⁅markedShiftDirection F v w marked t h, x⁆).val.left.val =
      directionalDerivative h x.val.left.val := by
  change ⁅(0 : VectorPolynomial (Fin t) ℚ L), x.val.left.val⁆ +
    directionalDerivative h x.val.left.val - directionalDerivative x.val.right 0 = _
  have hz : ⁅(0 : VectorPolynomial (Fin t) ℚ L), x.val.left.val⁆ = 0 :=
    zero_lie (L := VectorPolynomial (Fin t) ℚ L) x.val.left.val
  have hd : directionalDerivative x.val.right (0 : VectorPolynomial (Fin t) ℚ L) = 0 := map_zero _
  exact (congrArg₂ (fun a b : VectorPolynomial (Fin t) ℚ L =>
    a + directionalDerivative h x.val.left.val - b) hz hd).trans (by simp)

theorem markedShiftDirection_lie_right (h : Fin t → ℚ) (x : markedShiftSubalgebra F v w marked t) :
    (⁅markedShiftDirection F v w marked t h, x⁆).val.right = 0 := rfl

theorem markedShiftDirection_double_lie_mem (h : Fin t → ℚ)
    (x : markedShiftSubalgebra F v w marked t) :
    ⁅markedShiftDirection F v w marked t h, ⁅markedShiftDirection F v w marked t h, x⁆⁆ ∈
      markedShiftSecondIdeal F v w marked t := by
  refine ⟨rfl, ?_⟩
  rw [markedShiftDirection_lie_left, markedShiftDirection_lie_left]
  exact markedPolynomialLayer_directionalDerivative v w marked h
    (markedPolynomialLayer_directionalDerivative v w marked h x.property)

noncomputable def markedQuotientDirection (h : Fin t → ℚ) : MarkedShiftQuotient F v w marked t :=
  lieQuotientMap (markedShiftSecondIdeal F v w marked t) (markedShiftDirection F v w marked t h)

theorem markedQuotientDirection_double_lie (h : Fin t → ℚ) (x : MarkedShiftQuotient F v w marked t) :
    ⁅markedQuotientDirection F v w marked t h, ⁅markedQuotientDirection F v w marked t h, x⁆⁆ = 0 := by
  obtain ⟨z, rfl⟩ := lieQuotientMap_surjective (markedShiftSecondIdeal F v w marked t) x
  change ⁅lieQuotientMap _ _, ⁅lieQuotientMap _ _, lieQuotientMap _ z⁆⁆ = 0
  rw [← LieHom.map_lie, ← LieHom.map_lie]
  exact (lieQuotientMap_eq_zero _ _).mpr (markedShiftDirection_double_lie_mem F v w marked t h z)

theorem markedQuotientDirection_conjugation (hs : 1 ≤ s) (h : Fin t → ℚ)
    (x : MarkedShiftQuotient F v w marked t) :
    conjugationCoord (⟨markedQuotientDirection F v w marked t h⟩ : MarkedShiftQuotientGroup F v w marked t) x =
      x + ⁅markedQuotientDirection F v w marked t h, x⁆ :=
  conjugationCoord_eq_add_lie (by omega) _ x (markedQuotientDirection_double_lie F v w marked t h x)

end Erdos3

end

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (hω : ∀ i, ω i ≤ s)

include b hF hω in
theorem markedShiftQuotient_finiteDimensional (t : ℕ) :
    FiniteDimensional ℚ (MarkedShiftQuotient F v w marked t) := by
  let _ := F.associatedDegree.polynomialShift_finiteDimensional b ω hF hω t
  let _ : FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t) :=
    inferInstanceAs (FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t).toSubmodule)
  exact inferInstanceAs
    (FiniteDimensional ℚ ((markedShiftSubalgebra F v w marked t) ⧸
      (markedShiftSecondIdeal F v w marked t).toSubmodule))

include hF hω in
theorem markedShiftQuotient_finrank_le (t : ℕ) :
    finrank ℚ (MarkedShiftQuotient F v w marked t) ≤
      Fintype.card ι * (s + 1) * (t + 1) ^ s + t := by
  let _ := F.associatedDegree.polynomialShift_finiteDimensional b ω hF hω t
  let _ : FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t) :=
    inferInstanceAs (FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t).toSubmodule)
  exact ((markedShiftSecondIdeal F v w marked t).toSubmodule.finrank_quotient_le).trans
    ((markedShiftSubalgebra F v w marked t).toSubmodule.finrank_le.trans
      (F.associatedDegree.polynomialShift_finrank_le b ω hF hω t))

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped BigOperators

variable {I L : Type*} [Fintype I] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)

noncomputable def markedPolynomialGeneratorFamily (t d k l : ℕ)
    (p : finiteMarkedPolynomialValues (σ := Fin t) v w marked s d k l) :
    markedPolynomialLayer (σ := Fin t) v w marked d k l :=
  ⟨p.val, finiteMarkedPolynomialValues_mem v w marked s d k l p.property⟩

include hw hv in
theorem markedPolynomialGeneratorFamily_span (t d k l : ℕ) :
    Submodule.span ℚ (Set.range (markedPolynomialGeneratorFamily (s := s) v w marked t d k l)) = ⊤ := by
  apply (Submodule.span_range_subtype_eq_top_iff _ _).mpr
  have hrange : Set.range (fun p : finiteMarkedPolynomialValues (σ := Fin t) v w marked s d k l =>
      (p.val : VectorPolynomial (Fin t) ℚ L)) =
      (finiteMarkedPolynomialValues (σ := Fin t) v w marked s d k l : Set (VectorPolynomial (Fin t) ℚ L)) := by
    ext p
    exact ⟨fun ⟨q, hq⟩ => hq ▸ q.property, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  change Submodule.span ℚ (Set.range (fun p : finiteMarkedPolynomialValues (σ := Fin t) v w marked s d k l =>
    (p.val : VectorPolynomial (Fin t) ℚ L))) = _
  rw [hrange]
  exact (markedPolynomialLayer_eq_finite_span F v w marked hw hv d k l).symm

noncomputable def markedShiftLayerPolynomialMap (t d k l : ℕ) :
    markedPolynomialLayer (σ := Fin t) v w marked d k l →ₗ[ℚ] markedShiftSubalgebra F v w marked t where
  toFun p :=
    let hp := markedPolynomialLayer_antitone v w marked (Nat.zero_le d) (Nat.zero_le k) (Nat.zero_le l) p.property
    ⟨⟨⟨p.val, markedPolynomialAlgebra_le_adapted F v w marked hw hv hp⟩, 0⟩, hp⟩
  map_add' p q := by
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext
      rfl
    · exact (zero_add (0 : RationalTorus.Algebra t)).symm
  map_smul' c p := by
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext
      rfl
    · exact (smul_zero c : c • (0 : RationalTorus.Algebra t) = 0).symm

noncomputable def markedShiftDirectionMap (t : ℕ) :
    RationalTorus.Algebra t →ₗ[ℚ] markedShiftSubalgebra F v w marked t where
  toFun u := ⟨⟨0, u⟩, (markedPolynomialLayer v w marked 0 0 0).zero_mem⟩
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

abbrev MarkedShiftGeneratorIndex (t h n : ℕ) :=
  (finiteMarkedPolynomialValues (σ := Fin t) v w marked s n h 0) ⊕
    {_i : Fin t // n = 0 ∧ h ≤ 1}

noncomputable def markedShiftGenerator (t h n : ℕ) :
    MarkedShiftGeneratorIndex (s := s) v w marked t h n → markedShiftSubalgebra F v w marked t
  | .inl p => markedShiftLayerPolynomialMap F v w marked hw hv t n h 0
      (markedPolynomialGeneratorFamily v w marked t n h 0 p)
  | .inr i => markedShiftDirectionMap F v w marked t (RationalTorus.basis t i.val)

theorem markedShiftGenerator_mem (t h n : ℕ)
    (i : MarkedShiftGeneratorIndex (s := s) v w marked t h n) :
    markedShiftGenerator F v w marked hw hv t h n i ∈ markedShiftBiLayer F v w marked t h n := by
  rcases i with p | i
  · exact ⟨finiteMarkedPolynomialValues_mem v w marked s n h 0 p.property, fun _ => rfl⟩
  · refine ⟨(markedPolynomialLayer v w marked n h 0).zero_mem, ?_⟩
    intro hc
    have hi := i.property
    omega

theorem markedShiftGenerator_span (t h n : ℕ) :
    Submodule.span ℚ (Set.range (markedShiftGenerator F v w marked hw hv t h n)) =
      markedShiftBiLayer F v w marked t h n := by
  classical
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ ⟨i, hi⟩ => hi ▸ markedShiftGenerator_mem F v w marked hw hv t h n i)
  · intro x hx
    let S := Submodule.span ℚ (Set.range (markedShiftGenerator F v w marked hw hv t h n))
    have hpoly (p : markedPolynomialLayer (σ := Fin t) v w marked n h 0) :
        markedShiftLayerPolynomialMap F v w marked hw hv t n h 0 p ∈ S := by
      have hp : p ∈ Submodule.span ℚ
          (Set.range (markedPolynomialGeneratorFamily (s := s) v w marked t n h 0)) := by
        rw [markedPolynomialGeneratorFamily_span F v w marked hw hv]
        trivial
      induction hp using Submodule.span_induction with
      | mem q hq =>
        obtain ⟨i, rfl⟩ := hq
        exact Submodule.subset_span ⟨.inl i, rfl⟩
      | zero => rw [map_zero]; exact S.zero_mem
      | add p q _ _ hp hq => rw [map_add]; exact S.add_mem hp hq
      | smul c p _ hp => rw [map_smul]; exact S.smul_mem c hp
    have hdir : markedShiftDirectionMap F v w marked t x.val.right ∈ S := by
      by_cases ha : n = 0 ∧ h ≤ 1
      · rw [← (RationalTorus.basis t).sum_repr x.val.right, map_sum]
        apply S.sum_mem
        intro i _
        rw [map_smul]
        exact S.smul_mem _ (Submodule.subset_span ⟨.inr ⟨i, ha⟩, rfl⟩)
      · rw [hx.2 (by omega), map_zero]
        exact S.zero_mem
    have he : markedShiftLayerPolynomialMap F v w marked hw hv t n h 0 ⟨x.val.left.val, hx.1⟩ +
        markedShiftDirectionMap F v w marked t x.val.right = x := by
      apply Subtype.ext
      apply LieAlgebra.SemiDirectSum.ext
      · apply Subtype.ext
        change x.val.left.val + 0 = x.val.left.val
        exact add_zero _
      · change 0 + x.val.right = x.val.right
        exact zero_add _
    exact he ▸ S.add_mem (hpoly ⟨x.val.left.val, hx.1⟩) hdir

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial NilpotentLieBCHGroup

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ)

noncomputable def markedShiftTranslate (h : Fin t → ℚ) :
    markedShiftSubalgebra F v w marked t →ₗ[ℚ] markedShiftSubalgebra F v w marked t where
  toFun x :=
    ⟨⟨⟨translate h x.val.left.val,
        markedPolynomialAlgebra_le_adapted F v w marked hw hv
          (markedPolynomialLayer_translate v w marked h x.property)⟩, x.val.right⟩,
      markedPolynomialLayer_translate v w marked h x.property⟩
  map_add' x y := by
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext
      exact (VectorPolynomial.translate h).map_add x.val.left.val y.val.left.val
    · rfl
  map_smul' a x := by
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext
      exact (VectorPolynomial.translate h).map_smul a x.val.left.val
    · rfl

theorem markedShiftTranslate_left (h : Fin t → ℚ) (x : markedShiftSubalgebra F v w marked t) :
    (markedShiftTranslate F v w marked hw hv t h x).val.left.val = translate h x.val.left.val := rfl

theorem markedShiftTranslate_right (h : Fin t → ℚ) (x : markedShiftSubalgebra F v w marked t) :
    (markedShiftTranslate F v w marked hw hv t h x).val.right = x.val.right := rfl

theorem markedShiftEval_translate (h a : Fin t → ℚ) (x : markedShiftSubalgebra F v w marked t) :
    markedShiftEval F v w marked t a (markedShiftTranslate F v w marked hw hv t h x) =
      markedShiftEval F v w marked t (a + h) x :=
  eval_translate h a x.val.left.val

theorem markedShiftTranslate_second_mem (h : Fin t → ℚ) {x : markedShiftSubalgebra F v w marked t}
    (hx : x ∈ markedShiftSecondIdeal F v w marked t) :
    markedShiftTranslate F v w marked hw hv t h x ∈ markedShiftSecondIdeal F v w marked t :=
  ⟨hx.1, markedPolynomialLayer_translate v w marked h hx.2⟩

theorem markedShiftTranslate_first_order (h : Fin t → ℚ) (x : markedShiftSubalgebra F v w marked t) :
    markedShiftTranslate F v w marked hw hv t h x - x - ⁅markedShiftDirection F v w marked t h, x⁆ ∈
      markedShiftSecondIdeal F v w marked t := by
  constructor
  · change x.val.right - x.val.right - (⁅markedShiftDirection F v w marked t h, x⁆).val.right = 0
    rw [markedShiftDirection_lie_right, sub_self, sub_zero]
  · change translate h x.val.left.val - x.val.left.val -
      (⁅markedShiftDirection F v w marked t h, x⁆).val.left.val ∈ _
    rw [markedShiftDirection_lie_left]
    exact markedPolynomialLayer_taylorRemainder v w marked h x.property

theorem markedShiftTranslate_quotient (h : Fin t → ℚ) (x : markedShiftSubalgebra F v w marked t) :
    lieQuotientMap (markedShiftSecondIdeal F v w marked t) (markedShiftTranslate F v w marked hw hv t h x) =
      lieQuotientMap (markedShiftSecondIdeal F v w marked t) x +
        ⁅markedQuotientDirection F v w marked t h, lieQuotientMap (markedShiftSecondIdeal F v w marked t) x⁆ := by
  have he := (lieQuotientMap_eq_zero (markedShiftSecondIdeal F v w marked t)
    (markedShiftTranslate F v w marked hw hv t h x - x - ⁅markedShiftDirection F v w marked t h, x⁆)).mpr
      (markedShiftTranslate_first_order F v w marked hw hv t h x)
  rw [map_sub, map_sub, LieHom.map_lie] at he
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp he)).trans (add_comm _ _)

theorem markedShiftTranslate_conjugation (hs : 1 ≤ s) (h : Fin t → ℚ)
    (x : markedShiftSubalgebra F v w marked t) :
    conjugationCoord (⟨markedQuotientDirection F v w marked t h⟩ : MarkedShiftQuotientGroup F v w marked t)
      (lieQuotientMap (markedShiftSecondIdeal F v w marked t) x) =
        lieQuotientMap (markedShiftSecondIdeal F v w marked t) (markedShiftTranslate F v w marked hw hv t h x) := by
  rw [markedQuotientDirection_conjugation F v w marked t hs]
  exact (markedShiftTranslate_quotient F v w marked hw hv t h x).symm

noncomputable def markedQuotientTranslate (h : Fin t → ℚ) :
    MarkedShiftQuotient F v w marked t →ₗ[ℚ] MarkedShiftQuotient F v w marked t :=
  (markedShiftSecondIdeal F v w marked t).toSubmodule.liftQ
    ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.comp
      (markedShiftTranslate F v w marked hw hv t h)) (by
        intro x hx
        exact (lieQuotientMap_eq_zero _ _).mpr (markedShiftTranslate_second_mem F v w marked hw hv t h hx))

theorem markedQuotientTranslate_map (h : Fin t → ℚ) (x : markedShiftSubalgebra F v w marked t) :
    markedQuotientTranslate F v w marked hw hv t h (lieQuotientMap (markedShiftSecondIdeal F v w marked t) x) =
      lieQuotientMap (markedShiftSecondIdeal F v w marked t) (markedShiftTranslate F v w marked hw hv t h x) := rfl

theorem markedQuotientTranslate_first_order (h : Fin t → ℚ) (x : MarkedShiftQuotient F v w marked t) :
    markedQuotientTranslate F v w marked hw hv t h x = x + ⁅markedQuotientDirection F v w marked t h, x⁆ := by
  obtain ⟨z, rfl⟩ := lieQuotientMap_surjective (markedShiftSecondIdeal F v w marked t) x
  exact markedShiftTranslate_quotient F v w marked hw hv t h z

end Erdos3

end

section

namespace Erdos3

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)

noncomputable def markedShiftQuotientLayer (t : ℕ) (a : Fin 2 → ℕ) :
    Submodule ℚ (MarkedShiftQuotient F v w marked t) :=
  (markedShiftBiLayer F v w marked t (a 0) (a 1)).map
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap

theorem markedShiftQuotientLayer_antitone (t : ℕ) :
    Antitone (markedShiftQuotientLayer F v w marked t) := by
  intro a b hab
  exact Submodule.map_mono (markedShiftBiLayer_antitone F v w marked t (hab 0) (hab 1))

theorem markedShiftQuotientLayer_zero (t : ℕ) : markedShiftQuotientLayer F v w marked t 0 = ⊤ := by
  change (markedShiftBiLayer F v w marked t 0 0).map _ = ⊤
  rw [markedShiftBiLayer_zero, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (lieQuotientMap_surjective _)

theorem markedShiftQuotientLayer_lie_mem (t : ℕ) {a b : Fin 2 → ℕ}
    {x y : MarkedShiftQuotient F v w marked t}
    (hx : x ∈ markedShiftQuotientLayer F v w marked t a)
    (hy : y ∈ markedShiftQuotientLayer F v w marked t b) :
    ⁅x, y⁆ ∈ markedShiftQuotientLayer F v w marked t (a + b) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨⁅p, q⁆, markedShiftBiLayer_lie_mem F v w marked t hp hq,
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).map_lie p q⟩

theorem markedShiftQuotientLayer_eq_bot_of_le (t : ℕ) (a : Fin 2 → ℕ)
    (ha : markedShiftBiLayer F v w marked t (a 0) (a 1) ≤
      (markedShiftSecondIdeal F v w marked t).toSubmodule) :
    markedShiftQuotientLayer F v w marked t a = ⊥ := by
  apply bot_unique
  rintro x ⟨y, hy, rfl⟩
  exact (lieQuotientMap_eq_zero _ y).mpr (ha hy)

theorem markedShiftQuotientLayer_terminal
    (hv : ∀ i, v i ∈ F.layer (w i) 1) (t : ℕ) (a : Fin 2 → ℕ)
    (ha : ¬a ≤ mixedCorrelationDegree s) : markedShiftQuotientLayer F v w marked t a = ⊥ := by
  have hnot : ¬(a 0 ≤ 1 ∧ a 1 ≤ s) := by
    intro h
    apply ha
    intro i
    fin_cases i
    · exact h.1
    · exact h.2
  have hcases : 1 < a 0 ∨ s < a 1 := by omega
  rcases hcases with hh | hn
  · apply markedShiftQuotientLayer_eq_bot_of_le F v w marked t a
    exact (markedShiftBiLayer_antitone F v w marked t (by omega : 2 ≤ a 0) (Nat.zero_le _)).trans
      (markedShiftBiLayer_second F v w marked t).le
  · have hzero : markedShiftBiLayer F v w marked t (a 0) (a 1) = ⊥ := by
      apply bot_unique
      exact (markedShiftBiLayer_antitone F v w marked t le_rfl (by omega : s + 1 ≤ a 1)).trans
        (markedShiftBiLayer_degree_terminal F v w marked hv t (a 0)).le
    unfold markedShiftQuotientLayer
    rw [hzero, Submodule.map_bot]

theorem markedShiftQuotientLayer_positive (hw : ∀ i, 0 < w i) (t : ℕ) :
    markedShiftQuotientLayer F v w marked t (correlationInput 0 1) ⊔
      markedShiftQuotientLayer F v w marked t (correlationInput 1 0) = ⊤ := by
  change (markedShiftBiLayer F v w marked t 0 1).map _ ⊔
    (markedShiftBiLayer F v w marked t 1 0).map _ = ⊤
  rw [← Submodule.map_sup, markedShiftBiLayer_positive F v w marked hw t, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (lieQuotientMap_surjective _)

theorem markedShiftQuotientLayer_total_one (hw : ∀ i, 0 < w i) (t : ℕ) :
    multidegreeTotalLayer (markedShiftQuotientLayer F v w marked t) 1 = ⊤ := by
  apply top_unique
  rw [← markedShiftQuotientLayer_positive F v w marked hw t]
  apply sup_le
  · apply layer_le_multidegreeTotalLayer _ (correlationInput 0 1) 1
    decide
  · apply layer_le_multidegreeTotalLayer _ (correlationInput 1 0) 1
    decide

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial

variable {I σ ι L : Type*} [Fintype I] [Fintype σ] [Fintype ι]
  [LieRing L] [LieAlgebra ℚ L]

theorem finiteMarkedPolynomialValues_coefficient_height
    (b : Basis ι ℚ L) (v : I → L) (w : I → ℕ) (marked : I → Bool) {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hv : ∀ i j, RationalHeightLE (b.repr (v i) j) H) (s d k l : ℕ)
    {p : VectorPolynomial σ ℚ L} (hp : p ∈ finiteMarkedPolynomialValues v w marked s d k l)
    (α : σ →₀ ℕ) (j : ι) :
    RationalHeightLE (b.repr (coefficients p α) j) (lieTreeHeight (Fintype.card ι) H s) := by
  classical
  obtain ⟨β, _, hβ⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ
  rw [coefficients_monomial]
  by_cases h : β = α
  · subst β
    rw [Finsupp.single_eq_same]
    exact finiteMarkedLieValues_coordinate_height b v w marked hc hv s d _ l hx j
  · rw [Finsupp.single_eq_of_ne (Ne.symm h), map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero (hH.trans (lieTreeHeight_ge_input _ _ _))

variable {s r : ℕ} (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
  (hv : ∀ i, v i ∈ F.layer (w i) 1) {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

omit [Fintype σ] in
include hH hc hgen in
theorem markedShiftGenerator_coordinate_height (t h n : ℕ)
    (i : MarkedShiftGeneratorIndex (s := s) v w marked t h n)
    (j : NilpotentLieFiltration.AdaptedBasisIndex (fun _ : Fin t => 1) ω ⊕ Fin t) :
    RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (markedShiftGenerator F v w marked hw hv t h n i).val j)
      (lieTreeHeight (Fintype.card ι) H s) := by
  have hbound := hH.trans (lieTreeHeight_ge_input (Fintype.card ι) H s)
  rcases i with p | i
  · rcases j with z | j
    · rw [F.associatedDegree.polynomialShiftBasis_repr_inl]
      exact finiteMarkedPolynomialValues_coefficient_height b v w marked hH hc hgen s n h 0
        p.property z.val.1 z.val.2
    · rw [F.associatedDegree.polynomialShiftBasis_repr_inr]
      exact rationalHeightLE_zero hbound
  · rcases j with z | j
    · rw [F.associatedDegree.polynomialShiftBasis_repr_inl]
      change RationalHeightLE (b.repr (coefficients (0 : VectorPolynomial (Fin t) ℚ L) z.val.1) z.val.2) _
      simp only [map_zero, Finsupp.zero_apply]
      exact rationalHeightLE_zero hbound
    · rw [F.associatedDegree.polynomialShiftBasis_repr_inr]
      change RationalHeightLE ((RationalTorus.basis t).repr (RationalTorus.basis t i.val) j) _
      exact (basis_repr_height_one (RationalTorus.basis t) i.val j).mono hbound

omit [Fintype σ] in
include hw hv hH hc hgen in
theorem exists_markedShiftLayer_bounded_basis (hω : ∀ i, ω i ≤ s) (t h n : ℕ) :
    ∃ e : Basis (Fin (finrank ℚ (markedShiftBiLayer F v w marked t h n))) ℚ
        (markedShiftBiLayer F v w marked t h n),
      ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
        (e i).val.val j) (lieTreeHeight (Fintype.card ι) H s) := by
  let _ := F.associatedDegree.polynomialShift_finiteDimensional b ω hF hω t
  let _ : FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t) :=
    inferInstanceAs (FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t).toSubmodule)
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ
    (Set.range (markedShiftGenerator F v w marked hw hv t h n))
  rw [markedShiftGenerator_span] at hex
  obtain ⟨z, hz, hzspan, hzli⟩ := hex
  refine ⟨(Basis.span hzli).map (LinearEquiv.ofEq _ _ hzspan), ?_⟩
  intro i j
  simp only [Basis.map_apply, LinearEquiv.coe_ofEq_apply, Basis.coe_span_apply]
  obtain ⟨k, hk⟩ := hz i
  rw [← hk]
  exact markedShiftGenerator_coordinate_height F b ω hF v w marked hw hv hH hc hgen t h n k j

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NormalizedMarkedPhase
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool) (t : ℕ)

noncomputable def markedShiftPhase :
    markedShiftSubalgebra F v w marked t →ₗ⁅ℚ⁆ RationalTorus.Algebra t where
  toFun x := x.val.right
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

theorem markedShiftPhase_apply (x : markedShiftSubalgebra F v w marked t) :
    markedShiftPhase F v w marked t x = x.val.right := rfl

noncomputable def markedQuotientPhase :
    MarkedShiftQuotient F v w marked t →ₗ⁅ℚ⁆ RationalTorus.Algebra t :=
  lieQuotientDescend (markedShiftSecondIdeal F v w marked t)
    (markedShiftPhase F v w marked t) (fun _ hx => hx.1)

theorem markedQuotientPhase_map (x : markedShiftSubalgebra F v w marked t) :
    markedQuotientPhase F v w marked t (lieQuotientMap (markedShiftSecondIdeal F v w marked t) x) =
      x.val.right := rfl

theorem markedQuotientPhase_direction (a : Fin t → ℚ) :
    markedQuotientPhase F v w marked t (markedQuotientDirection F v w marked t a) = a := rfl

noncomputable def markedQuotientPolynomialAlgebra :
    LieSubalgebra ℚ (MarkedShiftQuotient F v w marked t) :=
  (markedQuotientPhase F v w marked t).ker.toLieSubalgebra

theorem mem_markedQuotientPolynomialAlgebra (x : MarkedShiftQuotient F v w marked t) :
    x ∈ markedQuotientPolynomialAlgebra F v w marked t ↔ markedQuotientPhase F v w marked t x = 0 :=
  Iff.rfl

theorem exists_zero_phase_lift (x : MarkedShiftQuotient F v w marked t)
    (hx : markedQuotientPhase F v w marked t x = 0) :
    ∃ p : markedShiftSubalgebra F v w marked t,
      p.val.right = 0 ∧ lieQuotientMap (markedShiftSecondIdeal F v w marked t) p = x := by
  obtain ⟨p, rfl⟩ := lieQuotientMap_surjective (markedShiftSecondIdeal F v w marked t) x
  exact ⟨p, hx, rfl⟩

end Erdos3

end

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool) (t : ℕ)
  (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)
  (hphase : ∀ z : D.filtration.Group, z ∈ D.lattice →
    IntegralVector (markedQuotientPhase F v w marked t z.coord))

include hphase in
theorem markedPhase_lattice_map :
    D.lattice ≤ (RationalTorus.nilmanifold t).lattice.comap
      (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
        (hM := (RationalTorus.nilmanifold t).filtration.lowerCentralSeries_eq_bot)
        (markedQuotientPhase F v w marked t)) := by
  intro z hz
  exact hphase z hz

noncomputable def markedPhaseProjection : D.Space → (Fin t → CircleFourier.Circle) :=
  (RationalTorus.phaseProjection t) ∘
    D.nativeSpaceMap (RationalTorus.nilmanifold t) (markedQuotientPhase F v w marked t)
      (markedPhase_lattice_map F v w marked t D hphase)

noncomputable def markedPhaseRealCoordinates
    (x : ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t) : Fin t → ℝ :=
  (((RationalTorus.basis t).baseChange ℝ).equivFun
    ((markedQuotientPhase F v w marked t).toLinearMap.baseChange ℝ x))

theorem markedPhaseProjection_mk (g : D.RealGroup) (i : Fin t) :
    markedPhaseProjection F v w marked t D hphase (QuotientGroup.mk g) i =
      (markedPhaseRealCoordinates F v w marked t g.coord i : CircleFourier.Circle) := rfl

noncomputable def markedPhaseLocalLift : D.Space → (Fin t → ℝ) :=
  centeredTorusLift ∘ markedPhaseProjection F v w marked t D hphase

theorem markedPhaseLocalLift_mk (g : D.RealGroup)
    (hg : ∀ i, |markedPhaseRealCoordinates F v w marked t g.coord i| ≤ 1 / 4) :
    markedPhaseLocalLift F v w marked t D hphase (QuotientGroup.mk g) =
      markedPhaseRealCoordinates F v w marked t g.coord := by
  funext i
  exact centeredCircleLift_coe (hg i)

include hphase in
theorem markedPhaseRealCoordinates_eq_of_small (g h : D.RealGroup)
    (hg : ∀ i, |markedPhaseRealCoordinates F v w marked t g.coord i| ≤ 1 / 4)
    (hh : ∀ i, |markedPhaseRealCoordinates F v w marked t h.coord i| ≤ 1 / 4)
    (heq : (QuotientGroup.mk g : D.Space) = QuotientGroup.mk h) :
    markedPhaseRealCoordinates F v w marked t g.coord =
      markedPhaseRealCoordinates F v w marked t h.coord := by
  rw [← markedPhaseLocalLift_mk F v w marked t D hphase g hg,
    ← markedPhaseLocalLift_mk F v w marked t D hphase h hh, heq]

variable [TopologicalSpace (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]
  [T2Space (ℝ ⊗[ℚ] MarkedShiftQuotient F v w marked t)]

theorem markedPhaseProjection_lipschitz {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (ht : (t : ℝ) ≤ p)
    (hcoords : ∀ i j, rationalLogHeight (markedQuotientPhase F v w marked t (D.basis j) i) ≤ p) :
    letI := D.metricSpace
    LipschitzWith ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩
      (markedPhaseProjection F v w marked t D hphase) := by
  let := D.metricSpace
  let := (RationalTorus.nilmanifold t).metricSpace
  have hmap := D.nativeSpaceMap_lipschitz (RationalTorus.nilmanifold t)
    (markedQuotientPhase F v w marked t) (markedPhase_lattice_map F v w marked t D hphase)
    hp hD (RationalTorus.nilmanifold_geometry t hp ht) (fun i j => by
      change rationalLogHeight ((RationalTorus.basis t).repr
        (markedQuotientPhase F v w marked t (D.basis j)) i) ≤ p
      rw [RationalTorus.basis_repr]
      exact hcoords i j)
  have h : LipschitzWith ((1 : ℝ≥0) * ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩)
      (markedPhaseProjection F v w marked t D hphase) :=
    (RationalTorus.phaseProjection_lipschitz t).comp hmap
  exact h.weaken (le_of_eq (_root_.one_mul
    (⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩ : ℝ≥0)))

theorem markedPhaseLocalLift_lipschitzOn {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (ht : (t : ℝ) ≤ p)
    (hcoords : ∀ i j, rationalLogHeight (markedQuotientPhase F v w marked t (D.basis j) i) ≤ p) :
    letI := D.metricSpace
    LipschitzOnWith ⟨Real.exp ((p + 3) ^ 2), (Real.exp_pos _).le⟩
      (markedPhaseLocalLift F v w marked t D hphase)
      {x | ∀ i, ‖markedPhaseProjection F v w marked t D hphase x i‖ ≤ 1 / 4} := by
  let := D.metricSpace
  have hmap := markedPhaseProjection_lipschitz F v w marked t D hphase hp hD ht hcoords
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := centeredTorusLift_lipschitzOn.dist_le_mul
    (markedPhaseProjection F v w marked t D hphase x) hx
    (markedPhaseProjection F v w marked t D hphase y) hy
  simp only [NNReal.coe_one, _root_.one_mul] at h
  exact h.trans (hmap.dist_le_mul x y)

end Erdos3

end

section

namespace Erdos3

theorem rationalLogHeight_nat_inv_mul_exp_bound (m : ℕ) (hm : 0 < m)
    {p : ℝ} (hp : 0 ≤ p) (hmp : (m : ℝ) ≤ Real.exp p) {x : ℚ}
    (hx : rationalLogHeight x ≤ p) :
    rationalLogHeight ((m : ℚ)⁻¹ * x) ≤ 2 * p + 1 := by
  have hmheight : RationalHeightLE (m : ℚ) m := by
    simp only [RationalHeightLE, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast]
    exact ⟨le_rfl, hm⟩
  have hinv := hmheight.inv (by exact_mod_cast hm.ne')
  apply rationalLogHeight_le_of_height (hinv.mul (rationalHeightLE_ceil_exp hx))
  rw [Nat.cast_mul]
  calc
    (m : ℝ) * ⌈Real.exp p⌉₊ ≤ Real.exp p * Real.exp (p + 1) :=
      mul_le_mul hmp (ceil_exp_le_exp_add_one hp) (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (2 * p + 1) := by rw [← Real.exp_add]; congr 1; ring

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool) (t m : ℕ)

noncomputable def normalizedMarkedPhase :
    MarkedShiftQuotient F v w marked t →ₗ⁅ℚ⁆ RationalTorus.Algebra t where
  toLinearMap := (m : ℚ)⁻¹ • (markedQuotientPhase F v w marked t).toLinearMap
  map_lie' {x y} := by
    change (m : ℚ)⁻¹ • markedQuotientPhase F v w marked t ⁅x, y⁆ = 0
    rw [(markedQuotientPhase F v w marked t).map_lie, RationalTorus.lie_eq_zero, smul_zero]

theorem normalizedMarkedPhase_apply (x : MarkedShiftQuotient F v w marked t) :
    normalizedMarkedPhase F v w marked t m x =
      (m : ℚ)⁻¹ • markedQuotientPhase F v w marked t x := rfl

theorem normalizedMarkedPhase_scaled_direction (hm : 0 < m) (a : Fin t → ℚ) :
    normalizedMarkedPhase F v w marked t m
      ((m : ℚ) • markedQuotientDirection F v w marked t a) = a := by
  rw [normalizedMarkedPhase_apply, map_smul, markedQuotientPhase_direction]
  change (m : ℚ)⁻¹ • ((m : ℚ) • a) = a
  rw [smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne' : (m : ℚ) ≠ 0), one_smul]

theorem normalizedMarkedPhase_height {p : ℝ} (hm : 0 < m) (hp : 0 ≤ p)
    (hmp : (m : ℝ) ≤ Real.exp p) (x : MarkedShiftQuotient F v w marked t) (i : Fin t)
    (hx : rationalLogHeight (markedQuotientPhase F v w marked t x i) ≤ p) :
    rationalLogHeight (normalizedMarkedPhase F v w marked t m x i) ≤ 2 * p + 1 :=
  rationalLogHeight_nat_inv_mul_exp_bound m hm hp hmp hx

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MarkedPureEvaluation
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators TensorProduct

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool) (t : ℕ)

theorem markedShiftEval_lie_of_zero_phase (a : Fin t → ℚ)
    (p q : markedShiftSubalgebra F v w marked t)
    (hp : p.val.right = 0) (hq : q.val.right = 0) :
    markedShiftEval F v w marked t a ⁅p, q⁆ =
      ⁅markedShiftEval F v w marked t a p, markedShiftEval F v w marked t a q⁆ := by
  have hz (p : VectorPolynomial (Fin t) ℚ L) : directionalDerivative (0 : Fin t → ℚ) p = 0 := by
    simp only [directionalDerivative, Pi.zero_apply, zero_smul, Finset.sum_const_zero, LinearMap.zero_apply]
  change eval a (⁅p.val.left.val, q.val.left.val⁆ + directionalDerivative p.val.right q.val.left.val -
    directionalDerivative q.val.right p.val.left.val) = ⁅eval a p.val.left.val, eval a q.val.left.val⁆
  rw [hp, hq]
  change eval a (⁅p.val.left.val, q.val.left.val⁆ +
    directionalDerivative (0 : Fin t → ℚ) q.val.left.val -
    directionalDerivative (0 : Fin t → ℚ) p.val.left.val) = _
  rw [hz, hz, add_zero, sub_zero]
  exact (evalLie a).map_lie _ _

variable (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)

noncomputable def markedBaseEvaluation (a : Fin t → ℚ) :
    MarkedShiftQuotient F v w marked t →ₗ[ℚ] (L ⧸ J) :=
  (markedShiftSecondIdeal F v w marked t).toSubmodule.liftQ
    ((lieQuotientMap J).toLinearMap.comp (markedShiftEval F v w marked t a)) (by
      intro p hp
      exact (lieQuotientMap_eq_zero J _).mpr (hJ (markedPolynomialLayer_eval_mem v w marked hp.2 a)))

theorem markedBaseEvaluation_map (a : Fin t → ℚ) (p : markedShiftSubalgebra F v w marked t) :
    markedBaseEvaluation F v w marked t J hJ a (lieQuotientMap (markedShiftSecondIdeal F v w marked t) p) =
      lieQuotientMap J (markedShiftEval F v w marked t a p) := rfl

theorem markedBaseEvaluation_lie (a : Fin t → ℚ) (x y : MarkedShiftQuotient F v w marked t)
    (hx : markedQuotientPhase F v w marked t x = 0) (hy : markedQuotientPhase F v w marked t y = 0) :
    markedBaseEvaluation F v w marked t J hJ a ⁅x, y⁆ =
      ⁅markedBaseEvaluation F v w marked t J hJ a x, markedBaseEvaluation F v w marked t J hJ a y⁆ := by
  obtain ⟨p, hp, rfl⟩ := exists_zero_phase_lift F v w marked t x hx
  obtain ⟨q, hq, rfl⟩ := exists_zero_phase_lift F v w marked t y hy
  rw [← (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).map_lie]
  change lieQuotientMap J (markedShiftEval F v w marked t a ⁅p, q⁆) =
    ⁅lieQuotientMap J (markedShiftEval F v w marked t a p),
      lieQuotientMap J (markedShiftEval F v w marked t a q)⁆
  rw [markedShiftEval_lie_of_zero_phase F v w marked t a p q hp hq]
  exact (lieQuotientMap J).map_lie _ _

noncomputable def markedBaseEvaluationLie (a : Fin t → ℚ) :
    markedQuotientPolynomialAlgebra F v w marked t →ₗ⁅ℚ⁆ (L ⧸ J) where
  toLinearMap := (markedBaseEvaluation F v w marked t J hJ a).comp
    (markedQuotientPolynomialAlgebra F v w marked t).toSubmodule.subtype
  map_lie' {x y} := markedBaseEvaluation_lie F v w marked t J hJ a x.val y.val x.property y.property

theorem markedBaseEvaluationLie_apply (a : Fin t → ℚ)
    (x : markedQuotientPolynomialAlgebra F v w marked t) :
    markedBaseEvaluationLie F v w marked t J hJ a x =
      markedBaseEvaluation F v w marked t J hJ a x.val := rfl

theorem markedBaseEvaluation_real_map (a : Fin t → ℚ)
    (p : ℝ ⊗[ℚ] markedShiftSubalgebra F v w marked t) :
    (markedBaseEvaluation F v w marked t J hJ a).baseChange ℝ
        ((lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.baseChange ℝ p) =
      (lieQuotientMap J).toLinearMap.baseChange ℝ ((markedShiftEval F v w marked t a).baseChange ℝ p) := by
  induction p using TensorProduct.inductionOn with
  | tmul c p =>
    simp only [LinearMap.baseChange_tmul]
    rfl
  | add p q hp hq => simp only [map_add, hp, hq]

end Erdos3

end

section

namespace Erdos3

open NilpotentLieBCHGroup
open scoped TensorProduct

def monoidHomOfSurjectiveComposition {A B C : Type*} [Monoid A] [Monoid B] [Monoid C]
    (f : A →* B) (hf : Function.Surjective f) (g : A →* C) (k : B → C)
    (hcomp : ∀ a, k (f a) = g a) : B →* C where
  toFun := k
  map_one' := by
    calc
      k 1 = k (f 1) := congrArg k f.map_one.symm
      _ = g 1 := hcomp 1
      _ = 1 := g.map_one
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    rw [← f.map_mul, hcomp, hcomp, hcomp, g.map_mul]

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d e u : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool) (t : ℕ)
  (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)
  (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
  (E : RationalFilteredNilmanifold (L ⧸ J) u e) (a : Fin t → ℚ)

theorem markedBaseEvaluation_real_incl
    (z : ℝ ⊗[ℚ] markedQuotientPolynomialAlgebra F v w marked t) :
    (markedBaseEvaluation F v w marked t J hJ a).baseChange ℝ
      ((markedQuotientPolynomialAlgebra F v w marked t).incl.toLinearMap.baseChange ℝ z) =
      (markedBaseEvaluationLie F v w marked t J hJ a).toLinearMap.baseChange ℝ z := by
  induction z using TensorProduct.inductionOn with
  | tmul c z => simp only [LinearMap.baseChange_tmul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

noncomputable def markedPureEvaluation
    (g : realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t)) : E.RealGroup :=
  ⟨(markedBaseEvaluation F v w marked t J hJ a).baseChange ℝ g.val.coord⟩

theorem markedPureEvaluation_inclusion
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] markedQuotientPolynomialAlgebra F v w marked t) (s + 1)
      (realification_lowerCentralSeries_eq_bot (lie_subalgebra_lowerCentralSeries_eq_bot
        D.filtration.lowerCentralSeries_eq_bot (markedQuotientPolynomialAlgebra F v w marked t)))) :
    markedPureEvaluation F v w marked t D J hJ E a
      (realificationSubgroupHom (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (markedQuotientPolynomialAlgebra F v w marked t) g) =
      realificationMap
        (hnil := lie_subalgebra_lowerCentralSeries_eq_bot D.filtration.lowerCentralSeries_eq_bot
          (markedQuotientPolynomialAlgebra F v w marked t))
        (hM := E.filtration.lowerCentralSeries_eq_bot)
        (markedBaseEvaluationLie F v w marked t J hJ a) g := by
  apply NilpotentLieBCHGroup.ext
  exact markedBaseEvaluation_real_incl F v w marked t J hJ a g.coord

noncomputable def markedPureEvaluationHom :
    realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t) →* E.RealGroup :=
  monoidHomOfSurjectiveComposition
    (realificationSubgroupHom (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t))
    (realificationSubgroupHom_surjective (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t))
    (realificationMap
      (hnil := lie_subalgebra_lowerCentralSeries_eq_bot D.filtration.lowerCentralSeries_eq_bot
        (markedQuotientPolynomialAlgebra F v w marked t))
      (hM := E.filtration.lowerCentralSeries_eq_bot) (markedBaseEvaluationLie F v w marked t J hJ a))
    (markedPureEvaluation F v w marked t D J hJ E a)
    (markedPureEvaluation_inclusion F v w marked t D J hJ E a)

theorem markedPureEvaluationHom_coord
    (g : realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t)) :
    (markedPureEvaluationHom F v w marked t D J hJ E a g).coord =
      (markedBaseEvaluation F v w marked t J hJ a).baseChange ℝ g.val.coord := rfl

variable (hmap : ∀ z : D.RealGroup, z ∈ D.realLattice →
  (⟨(markedBaseEvaluation F v w marked t J hJ a).baseChange ℝ z.coord⟩ : E.RealGroup) ∈ E.realLattice)

include hmap in
theorem markedPureEvaluationHom_lattice :
    D.realLattice.comap (realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t)).subtype ≤
        E.realLattice.comap (markedPureEvaluationHom F v w marked t D J hJ E a) := by
  intro g hg
  exact hmap g.val hg

noncomputable def markedPureSpaceMap :
    (realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t) ⧸
        D.realLattice.comap (realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (markedQuotientPolynomialAlgebra F v w marked t)).subtype) → E.Space :=
  cosetMap _ _ (markedPureEvaluationHom F v w marked t D J hJ E a)
    (markedPureEvaluationHom_lattice F v w marked t D J hJ E a hmap)

theorem markedPureSpaceMap_mk
    (g : realificationSubgroup (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (markedQuotientPolynomialAlgebra F v w marked t)) :
    markedPureSpaceMap F v w marked t D J hJ E a hmap (QuotientGroup.mk g) =
      QuotientGroup.mk (markedPureEvaluationHom F v w marked t D J hJ E a g) := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MarkedPolynomialFunctionalBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped BigOperators

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s r : ℕ} (F : DegreeRankLieFiltration L s r)
  (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (hw : ∀ i, 0 < w i) (hv : ∀ i, v i ∈ F.layer (w i) 1)

noncomputable def markedShiftPolynomialGenerator (t d k l : ℕ)
    (p : finiteMarkedPolynomialValues (σ := Fin t) v w marked s d k l) :
    markedShiftSubalgebra F v w marked t :=
  markedShiftLayerPolynomialMap F v w marked hw hv t d k l
    (markedPolynomialGeneratorFamily (s := s) v w marked t d k l p)

theorem markedShiftPolynomialGenerator_span (t d k l : ℕ) :
    Submodule.span ℚ (Set.range (markedShiftPolynomialGenerator F v w marked hw hv t d k l)) =
      markedShiftPolynomialSubmodule F v w marked t d k l := by
  change Submodule.span ℚ (Set.range
    (markedShiftLayerPolynomialMap F v w marked hw hv t d k l ∘
      markedPolynomialGeneratorFamily (s := s) v w marked t d k l)) = _
  rw [Set.range_comp, ← Submodule.map_span,
    markedPolynomialGeneratorFamily_span F v w marked hw hv,
    Submodule.map_top]
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨rfl, p.property⟩
  · intro hx
    refine ⟨⟨x.val.left.val, hx.2⟩, ?_⟩
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext
      rfl
    · exact hx.1.symm

theorem markedShiftPolynomialGenerator_coordinate_height (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {H : ℕ} (hH : 1 ≤ H)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)
    (t d k l : ℕ) (p : finiteMarkedPolynomialValues (σ := Fin t) v w marked s d k l)
    (j : NilpotentLieFiltration.AdaptedBasisIndex (fun _ : Fin t => 1) ω ⊕ Fin t) :
    RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (markedShiftPolynomialGenerator F v w marked hw hv t d k l p).val j)
      (lieTreeHeight (Fintype.card ι) H s) := by
  rcases j with j | j
  · rw [F.associatedDegree.polynomialShiftBasis_repr_inl]
    exact finiteMarkedPolynomialValues_coefficient_height b v w marked hH hc hgen
      s d k l p.property j.val.1 j.val.2
  · rw [F.associatedDegree.polynomialShiftBasis_repr_inr]
    exact rationalHeightLE_zero (hH.trans (lieTreeHeight_ge_input _ _ _))

omit hw hv in
theorem finiteMarkedPolynomialValues_functional_height (b : Basis ι ℚ L)
    (η : L →ₗ[ℚ] ℚ) {H K A : ℕ} (hA : 1 ≤ A)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
    (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)
    (hη : ∀ i, RationalHeightLE (η (b i)) K) (t d k l : ℕ)
    (a : Fin t → ℚ) (ha : ∀ i, RationalHeightLE (a i) A)
    {p : VectorPolynomial (Fin t) ℚ L}
    (hp : p ∈ finiteMarkedPolynomialValues v w marked s d k l) :
    RationalHeightLE (η (eval a p))
      (A ^ s * ((Fintype.card ι + 1) *
        (lieTreeHeight (Fintype.card ι) H s * K) ^ Fintype.card ι)) := by
  classical
  obtain ⟨α, hα, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
  have hxH := linearFunctional_coordinate_height b η hη x
    (fun j => finiteMarkedLieValues_coordinate_height b v w marked hc hgen s d _ l hx j)
  have hprod := rationalHeightLE_prod α.support (fun i => a i ^ α i)
    (fun i => A ^ α i) (fun i _ => (ha i).pow (α i))
  have hαs : ∑ i ∈ α.support, α i ≤ s := by
    simpa only [mem_markedParameterExponents, Finsupp.weight_apply, Finsupp.sum,
      smul_eq_mul, mul_one] using hα
  have hprod' : RationalHeightLE (α.prod (fun i n => a i ^ n)) (A ^ s) := by
    apply hprod.mono
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hA hαs
  rw [eval_monomial, map_smul, smul_eq_mul]
  exact hprod'.mul hxH

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MarkedProjectionBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
  (hv : ∀ i, v i ∈ F.layer (w i) 1) {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hw hv hH hc hgen in
theorem exists_markedShift_bounded_basis (hω : ∀ i, ω i ≤ s) (t : ℕ) :
    ∃ e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
        (markedShiftSubalgebra F v w marked t),
      ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
        (e i).val j) (lieTreeHeight (Fintype.card ι) H s) := by
  let _ := F.associatedDegree.polynomialShift_finiteDimensional b ω hF hω t
  let _ : FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t) :=
    inferInstanceAs (FiniteDimensional ℚ (markedShiftSubalgebra F v w marked t).toSubmodule)
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ
    (Set.range (markedShiftGenerator F v w marked hw hv t 0 0))
  rw [markedShiftGenerator_span, markedShiftBiLayer_zero, finrank_top] at hex
  obtain ⟨z, hz, hzspan, hzli⟩ := hex
  let e := Basis.mk hzli (le_of_eq hzspan.symm)
  refine ⟨e, ?_⟩
  intro i j
  simp only [e, Basis.mk_apply]
  obtain ⟨k, hk⟩ := hz i
  rw [← hk]
  exact markedShiftGenerator_coordinate_height F b ω hF v w marked hw hv hH hc hgen t 0 0 k j

include hw hv hH hc hgen in
theorem exists_markedShiftLayer_coordinate_basis (hω : ∀ i, ω i ≤ s) (t : ℕ)
    (e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
      (markedShiftSubalgebra F v w marked t))
    (he : ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (e i).val j) (lieTreeHeight (Fintype.card ι) H s)) (h n : ℕ) :
    let T := lieTreeHeight (Fintype.card ι) H s
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    ∃ c : Basis (Fin (finrank ℚ (markedShiftBiLayer F v w marked t h n))) ℚ
        (markedShiftBiLayer F v w marked t h n),
      ∀ i j, RationalHeightLE (e.repr (c i).val j)
        ((a + 1) * (rationalSolveHeight d T * T) ^ a) := by
  classical
  dsimp only
  let _ : Fintype (NilpotentLieFiltration.AdaptedBasisIndex (fun _ : Fin t => 1) ω) :=
    NilpotentLieFiltration.adaptedBasisIndexFintype (fun _ : Fin t => 1) ω s (by simp) hω
  obtain ⟨c, hc'⟩ := exists_markedShiftLayer_bounded_basis F b ω hF v w marked hw hv hH hc hgen hω t h n
  refine ⟨c, ?_⟩
  intro i j
  have hb := embedding_basis_coordinate_height e (F.associatedDegree.polynomialShiftBasis b ω hF t)
    (markedShiftSubalgebra F v w marked t).incl.toLinearMap
    (fun _ _ h => Subtype.ext h) (hH.trans (lieTreeHeight_ge_input _ _ _))
    (fun j i => he i j) (c i).val (hc' i) j
  simpa only [Fintype.card_fin,
    ← finrank_eq_card_basis (F.associatedDegree.polynomialShiftBasis b ω hF t)] using hb

end Erdos3

end

section

namespace Erdos3

open Module

variable {I ι L : Type*} [Fintype I] [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (v : I → L) (w : I → ℕ) (marked : I → Bool) (hw : ∀ i, 0 < w i)
  (hv : ∀ i, v i ∈ F.layer (w i) 1) {H : ℕ} (hH : 1 ≤ H)
  (hc : ∀ i j k, RationalHeightLE (lieStructureConstants b i j k) H)
  (hgen : ∀ i j, RationalHeightLE (b.repr (v i) j) H)

include hw hv hH hc hgen in
theorem exists_markedShiftQuotient_bounded_coordinates (hω : ∀ i, ω i ≤ s) (t : ℕ)
    (e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
      (markedShiftSubalgebra F v w marked t))
    (he : ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (e i).val j) (lieTreeHeight (Fintype.card ι) H s)) :
    let T := lieTreeHeight (Fintype.card ι) H s
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
    ∃ m : ℕ, m ≤ finrank ℚ (markedShiftSecondIdeal F v w marked t).toSubmodule ∧
      ∃ q : ℕ, q ≤ d ∧ ∃ f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t),
        ∀ i j, RationalHeightLE
          (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i)
          (rationalKernelHeight m B) := by
  let T := lieTreeHeight (Fintype.card ι) H s
  let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
  let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
  let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
  have hT : 1 ≤ T := hH.trans (lieTreeHeight_ge_input _ _ _)
  have hsolve : 0 < rationalSolveHeight d T := rationalSolveHeight_pos d hT
  have hB : 1 ≤ B := by
    have hTpos : 0 < T := Nat.zero_lt_of_lt hT
    exact Nat.one_le_iff_ne_zero.mpr (by dsimp [B]; positivity)
  have hex := exists_markedShiftLayer_coordinate_basis F b ω hF v w marked hw hv hH hc hgen hω t e he 2 0
  dsimp only at hex
  rw [markedShiftBiLayer_second] at hex
  obtain ⟨c, hc'⟩ := hex
  have hcoords : ∀ i j, RationalHeightLE (e.repr (c i).val j) B := hc'
  obtain ⟨m, hm, q, hq, f, hf⟩ := exists_bounded_submodule_quotient_basis e
    (markedShiftSecondIdeal F v w marked t).toSubmodule (fun i => (c i).val)
    (span_submodule_basis _ c) hB hcoords
  refine ⟨m, ?_, q, ?_, f, hf⟩
  · simpa only [Fintype.card_fin] using hm
  · simpa only [Fintype.card_fin] using hq

include hw hv hH hc hgen in
theorem exists_markedShiftQuotientLayer_bounded_basis (hω : ∀ i, ω i ≤ s) (t : ℕ)
    (e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
      (markedShiftSubalgebra F v w marked t))
    (he : ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (e i).val j) (lieTreeHeight (Fintype.card ι) H s))
    {q Q : ℕ} (f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t))
    (hf : ∀ i j, RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q)
    (α : Fin 2 → ℕ) :
    let T := lieTreeHeight (Fintype.card ι) H s
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    let B := (a + 1) * (rationalSolveHeight d T * T) ^ a
    ∃ c : Basis (Fin (finrank ℚ (markedShiftQuotientLayer F v w marked t α))) ℚ
        (markedShiftQuotientLayer F v w marked t α),
      ∀ i j, RationalHeightLE (f.repr (c i).val j) ((d + 1) * (B * Q) ^ d) := by
  dsimp only
  obtain ⟨c, hc'⟩ := exists_markedShiftLayer_coordinate_basis F b ω hF v w marked hw hv hH hc hgen
    hω t e he (α 0) (α 1)
  let π := (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap
  have hspan : Submodule.span ℚ (Set.range (fun i => π (c i).val)) =
      markedShiftQuotientLayer F v w marked t α := by
    change Submodule.span ℚ (Set.range (π ∘ (fun i => (c i).val))) = _
    rw [Set.range_comp, ← Submodule.map_span, span_submodule_basis]
    rfl
  apply exists_bounded_submodule_basis_from_spanning f _ (fun i => π (c i).val) hspan
  intro i j
  have h := linearMap_coordinate_height e f π (fun i j => hf j i) (c i).val (hc' i) j
  simpa only [Fintype.card_fin] using h

end Erdos3

end

section

namespace Erdos3

open Module VectorPolynomial

variable {I ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r d q : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (t : ℕ) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
  (e : Basis (Fin d) ℚ (markedShiftSubalgebra F v w marked t))
  {H : ℕ} (he : ∀ i j, RationalHeightLE
    ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr (e i).val j) H)

include he

omit [Fintype ι] in
theorem markedShiftPhase_coordinate_height (i : Fin t) (j : Fin d) :
    RationalHeightLE ((RationalTorus.basis t).repr (markedShiftPhase F v w marked t (e j)) i) H := by
  have h := he j (Sum.inr i)
  rw [F.associatedDegree.polynomialShiftBasis_repr_inr] at h
  exact h

omit [Fintype ι] in
theorem markedShiftEval_zero_coordinate_height (i : ι) (j : Fin d) :
    RationalHeightLE (b.repr (markedShiftEval F v w marked t 0 (e j)) i) H := by
  let z : NilpotentLieFiltration.AdaptedBasisIndex (fun _ : Fin t => 1) ω :=
    ⟨(0, i), by simp⟩
  have h := he j (Sum.inl z)
  rw [F.associatedDegree.polynomialShiftBasis_repr_inl] at h
  change RationalHeightLE (b.repr (eval (fun _ => 0) (e j).val.left.val) i) H
  rw [eval_zero_eq_coefficient]
  exact h

variable (f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t))
  {Q : ℕ} (hQ : 1 ≤ Q)
  (hf : ∀ i j, RationalHeightLE
    (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q)

include hQ hf

omit [Fintype ι] in
theorem markedQuotientPhase_coordinate_height (i : Fin t) (j : Fin q) :
    RationalHeightLE ((RationalTorus.basis t).repr (markedQuotientPhase F v w marked t (f j)) i)
      ((d + 1) * (rationalSolveHeight q Q * H) ^ d) := by
  have h := descended_linear_map_coordinate_height e f (RationalTorus.basis t)
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap
    (lieQuotientMap_surjective _) (markedQuotientPhase F v w marked t).toLinearMap hQ hf
    (fun i j => markedShiftPhase_coordinate_height F v w marked t b ω hF e he i j) i j
  change RationalHeightLE ((RationalTorus.basis t).repr
    (markedQuotientPhase F v w marked t (f j)) i)
    ((Fintype.card (Fin d) + 1) * (rationalSolveHeight (Fintype.card (Fin q)) Q * H) ^
      Fintype.card (Fin d)) at h
  simpa only [Fintype.card_fin] using h

variable {ν : Type*} (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
  (c : Basis ν ℚ (L ⧸ J)) {K : ℕ}
  (hc : ∀ i j, RationalHeightLE (c.repr (lieQuotientMap J (b j)) i) K)

include hc

theorem markedBaseEvaluation_zero_coordinate_height (i : ν) (j : Fin q) :
    RationalHeightLE (c.repr (markedBaseEvaluation F v w marked t J hJ 0 (f j)) i)
      ((d + 1) * (rationalSolveHeight q Q * ((Fintype.card ι + 1) * (H * K) ^ Fintype.card ι)) ^ d) := by
  have hcomp (i j) : RationalHeightLE
      (c.repr (markedBaseEvaluation F v w marked t J hJ 0
        (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j))) i)
      ((Fintype.card ι + 1) * (H * K) ^ Fintype.card ι) := by
    rw [markedBaseEvaluation_map]
    exact linearMap_coordinate_height b c (lieQuotientMap J).toLinearMap
      (fun j i => hc i j) (markedShiftEval F v w marked t 0 (e j))
      (fun i => markedShiftEval_zero_coordinate_height F v w marked t b ω hF e he i j) i
  have h := descended_linear_map_coordinate_height e f c
    (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap
    (lieQuotientMap_surjective _) (markedBaseEvaluation F v w marked t J hJ 0)
    hQ hf hcomp i j
  simpa only [Fintype.card_fin] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CommonDependentPolynomialIntersections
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

variable {σ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

noncomputable def dependentPolynomialLayer (d k l : ℕ) :
    Submodule ℚ (VectorPolynomial σ ℚ D.CoefficientFreeLieAlgebra) :=
  markedPolynomialLayer D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent d k l

theorem coefficientFreeSpan_le_dependentWordLayer (d : Fin s) :
    D.coefficientFreeSpan d ≤ D.dependentWordLayer (d.val + 1) 0 1 :=
  sup_le (D.commonFreeSpan_le_dependentWordLayer d)
    ((D.dependentFreeSpan_le_dependentWordLayer d).trans
      (D.dependentWordLayer_antitone le_rfl (Nat.zero_le 1) le_rfl))

theorem dependentAffinePolynomial_mem [Fintype σ] (d : Fin s)
    {x : D.CoefficientFreeLieAlgebra} {y : σ → D.CoefficientFreeLieAlgebra}
    (hx : x ∈ D.coefficientFreeSpan d) (hy : ∀ i, y i ∈ D.dependentFreeSpan d) :
    markedAffinePolynomial x y ∈ D.dependentPolynomialLayer (d.val + 1) 0 1 :=
  markedAffinePolynomial_mem D.coefficientFreeGenerator D.coefficientWeight D.coefficientIsDependent
    (D.coefficientFreeSpan_le_dependentWordLayer d hx)
    (fun i => D.dependentFreeSpan_le_dependentWordLayer d (hy i))

noncomputable def dependentShiftAlgebra (t : ℕ) :
    LieSubalgebra ℚ (D.coefficientFreeFiltration.associatedDegree.PolynomialShiftAlgebra t) :=
  markedShiftSubalgebra D.coefficientFreeFiltration D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent t

variable {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.dependentPolynomial_top_frequency_zero
    {p : VectorPolynomial σ ℚ D.CoefficientFreeLieAlgebra}
    (hp : p ∈ D.dependentPolynomialLayer s 2 r) (t : σ → ℚ) :
    B.freeFrequency D (eval t p) = 0 :=
  markedPolynomialLayer_eval_frequency_zero D.coefficientFreeGenerator D.coefficientWeight
    D.coefficientIsDependent (B.freeFrequency D) (B.dependentWordLayer_top_le_ker D) hp t

theorem CoefficientBases.real_dependentPolynomial_top_frequency_zero
    (t : σ → ℚ) (x : ℝ ⊗[ℚ] VectorPolynomial σ ℚ D.CoefficientFreeLieAlgebra)
    (hx : x ∈ (D.dependentPolynomialLayer s 2 r).baseChange ℝ) :
    realifyFunctional ((B.freeFrequency D).comp (eval t)) x = 0 := by
  apply (mem_realified_frequency_kernel_iff ((B.freeFrequency D).comp (eval t)) x).mp
  apply Submodule.baseChange_mono ℝ _ hx
  intro p hp
  exact B.dependentPolynomial_top_frequency_zero D hp t

theorem CoefficientBases.dependentPolynomial_bracket_frequency_zero
    {d e l n : ℕ} (hde : d + e = s) (hln : l + n = r)
    {p q : VectorPolynomial σ ℚ D.CoefficientFreeLieAlgebra}
    (hp : p ∈ D.dependentPolynomialLayer d 1 l)
    (hq : q ∈ D.dependentPolynomialLayer e 1 n) (t : σ → ℚ) :
    B.freeFrequency D (eval t ⁅p, q⁆) = 0 := by
  apply B.dependentPolynomial_top_frequency_zero D _ t
  change ⁅p, q⁆ ∈ markedPolynomialLayer D.coefficientFreeGenerator
    D.coefficientWeight D.coefficientIsDependent s 2 r
  have h := markedPolynomialLayer_lie_mem D.coefficientFreeGenerator D.coefficientWeight
    D.coefficientIsDependent hp hq
  simpa only [hde, hln] using h

end Erdos3.NativeRankRelation.CommonData

end

section

namespace Erdos3.NativeRankRelation.CommonData

open VectorPolynomial

attribute [local instance] NativeDegreeRankFamily.lie NativeDegreeRankFamily.algebra
  NativeDegreeRankFamily.topology NativeDegreeRankFamily.topologicalAdd
  NativeDegreeRankFamily.continuousSMul NativeDegreeRankFamily.hausdorff
  NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

variable {σ : Type*} {s r N : ℕ} [NeZero N] {b p q P : ℝ}
  {W : NativeDegreeRankFamily s r (ZMod N) b} {out : Fin W.outputDim}
  {H : Finset (ZMod N)} {R : NativeRankRelation W out H p q} (D : R.CommonData P)

theorem dependentPolynomialLayer_inf (d k l e m n : ℕ) :
    D.dependentPolynomialLayer (σ := σ) d k l ⊓ D.dependentPolynomialLayer e m n =
      D.dependentPolynomialLayer (max d e) (max k m) (max l n) := by
  ext p
  constructor
  · intro hp α
    let a := Finsupp.weight (fun _ : σ => 1) α
    have h : coefficients p α ∈ D.dependentWordLayer d (k + a) l ⊓
        D.dependentWordLayer e (m + a) n := ⟨hp.1 α, hp.2 α⟩
    rw [D.dependentWordLayer_inf] at h
    have he : max (k + a) (m + a) = max k m + a := by omega
    rw [he] at h
    exact h
  · intro hp
    constructor
    · intro α
      exact D.dependentWordLayer_antitone (Nat.le_max_left _ _)
        (Nat.add_le_add_right (Nat.le_max_left _ _) _) (Nat.le_max_left _ _) (hp α)
    · intro α
      exact D.dependentWordLayer_antitone (Nat.le_max_right _ _)
        (Nat.add_le_add_right (Nat.le_max_right _ _) _) (Nat.le_max_right _ _) (hp α)

theorem dependentPolynomialLayer_top_inter :
    D.dependentPolynomialLayer (σ := σ) s 1 r ⊓ D.dependentPolynomialLayer 0 2 0 =
      D.dependentPolynomialLayer s 2 r := by
  rw [D.dependentPolynomialLayer_inf]
  simp only [Nat.max_zero, show max 1 2 = 2 from rfl]

variable {Q : ℝ} (B : D.CoefficientBases Q)

theorem CoefficientBases.dependentPolynomial_top_inter_le_ker (t : σ → ℚ) :
    D.dependentPolynomialLayer s 1 r ⊓ D.dependentPolynomialLayer 0 2 0 ≤
      ((B.freeFrequency D).comp (eval t)).ker := by
  rw [D.dependentPolynomialLayer_top_inter]
  intro p hp
  exact B.dependentPolynomial_top_frequency_zero D hp t

theorem CoefficientBases.exists_dependent_polynomial_quotient_frequency (t : σ → ℚ) :
    ∃ ξ : (VectorPolynomial σ ℚ D.CoefficientFreeLieAlgebra ⧸
        D.dependentPolynomialLayer 0 2 0) →ₗ[ℚ] ℚ,
      ∀ p ∈ D.dependentPolynomialLayer s 1 r,
        ξ ((D.dependentPolynomialLayer 0 2 0).mkQ p) = B.freeFrequency D (eval t p) :=
  exists_quotient_functional_preserving_subspace (D.dependentPolynomialLayer s 1 r)
    (D.dependentPolynomialLayer 0 2 0) ((B.freeFrequency D).comp (eval t))
    (B.dependentPolynomial_top_inter_le_ker D t)

end Erdos3.NativeRankRelation.CommonData

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MarkedDirectionCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial

variable {I ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
  (t : ℕ)

noncomputable def markedShiftDirectionLinear :
    RationalTorus.Algebra t →ₗ[ℚ] markedShiftSubalgebra F v w marked t where
  toFun := markedShiftDirection F v w marked t
  map_add' h k := by
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext
      exact (zero_add (0 : VectorPolynomial (Fin t) ℚ L)).symm
    · rfl
  map_smul' a h := by
    apply Subtype.ext
    apply LieAlgebra.SemiDirectSum.ext
    · apply Subtype.ext
      exact (smul_zero a).symm
    · rfl

noncomputable def markedQuotientDirectionLinear :
    RationalTorus.Algebra t →ₗ[ℚ] MarkedShiftQuotient F v w marked t :=
  (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap.comp
    (markedShiftDirectionLinear F v w marked t)

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

omit [Fintype ι] in
theorem markedShiftDirection_ambient_height (i : Fin t)
    (j : NilpotentLieFiltration.AdaptedBasisIndex (fun _ : Fin t => 1) ω ⊕ Fin t) :
    RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (markedShiftDirection F v w marked t (RationalTorus.basis t i)).val j) 1 := by
  rcases j with z | j
  · rw [F.associatedDegree.polynomialShiftBasis_repr_inl]
    change RationalHeightLE (b.repr (coefficients (0 : VectorPolynomial (Fin t) ℚ L) z.val.1) z.val.2) 1
    simp only [map_zero, Finsupp.zero_apply]
    exact rationalHeightLE_zero le_rfl
  · rw [F.associatedDegree.polynomialShiftBasis_repr_inr]
    exact basis_repr_height_one (RationalTorus.basis t) i j

theorem markedShiftDirection_coordinate_height (hω : ∀ i, ω i ≤ s) {H : ℕ} (hH : 1 ≤ H)
    (e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
      (markedShiftSubalgebra F v w marked t))
    (he : ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (e i).val j) H) (i : Fin t) (j : Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) :
    RationalHeightLE (e.repr (markedShiftDirection F v w marked t (RationalTorus.basis t i)) j)
      ((finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t) + 1) *
        (rationalSolveHeight (finrank ℚ (markedShiftSubalgebra F v w marked t)) H * H) ^
          finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)) := by
  classical
  let _ : Fintype (NilpotentLieFiltration.AdaptedBasisIndex (fun _ : Fin t => 1) ω) :=
    NilpotentLieFiltration.adaptedBasisIndexFintype (fun _ : Fin t => 1) ω s (by simp) hω
  have hb := embedding_basis_coordinate_height e (F.associatedDegree.polynomialShiftBasis b ω hF t)
    (markedShiftSubalgebra F v w marked t).incl.toLinearMap
    (fun _ _ h => Subtype.ext h) hH (fun j i => he i j)
    (markedShiftDirection F v w marked t (RationalTorus.basis t i))
    (fun j => (markedShiftDirection_ambient_height F v w marked t b ω hF i j).mono hH) j
  simpa only [Fintype.card_fin,
    ← finrank_eq_card_basis (F.associatedDegree.polynomialShiftBasis b ω hF t)] using hb

theorem markedQuotientDirection_coordinate_height (hω : ∀ i, ω i ≤ s) {H Q q : ℕ} (hH : 1 ≤ H)
    (e : Basis (Fin (finrank ℚ (markedShiftSubalgebra F v w marked t))) ℚ
      (markedShiftSubalgebra F v w marked t))
    (he : ∀ i j, RationalHeightLE ((F.associatedDegree.polynomialShiftBasis b ω hF t).repr
      (e i).val j) H) (f : Basis (Fin q) ℚ (MarkedShiftQuotient F v w marked t))
    (hf : ∀ i j, RationalHeightLE
      (f.repr (lieQuotientMap (markedShiftSecondIdeal F v w marked t) (e j)) i) Q)
    (i : Fin t) (j : Fin q) :
    let a := finrank ℚ (F.associatedDegree.PolynomialShiftAlgebra t)
    let d := finrank ℚ (markedShiftSubalgebra F v w marked t)
    let B := (a + 1) * (rationalSolveHeight d H * H) ^ a
    RationalHeightLE (f.repr (markedQuotientDirection F v w marked t (RationalTorus.basis t i)) j)
      ((d + 1) * (B * Q) ^ d) := by
  have hb := linearMap_coordinate_height e f (lieQuotientMap (markedShiftSecondIdeal F v w marked t)).toLinearMap
    (fun j i => hf i j) (markedShiftDirection F v w marked t (RationalTorus.basis t i))
    (markedShiftDirection_coordinate_height F v w marked t b ω hF hω hH e he i) j
  simp only [Fintype.card_fin] at hb
  exact hb

end Erdos3

end

end OAI
end

