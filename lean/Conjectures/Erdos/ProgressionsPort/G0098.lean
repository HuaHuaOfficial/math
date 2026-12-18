import Conjectures.Erdos.ProgressionsPort.G0082
import Conjectures.Erdos.ProgressionsPort.G0089
import Conjectures.Erdos.ProgressionsPort.G0092
import Conjectures.Erdos.ProgressionsPort.G0094
import Conjectures.Erdos.ProgressionsPort.G0095

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.NormalizedMarkedLattice
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup

theorem exists_exact_source_lattice_cover {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {s t d e : ℕ}
    (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M t e)
    (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hentries : ∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) :
    let Λ := D.lattice ⊓ E.lattice.comap (mapOfSteps
      (hL := D.filtration.lowerCentralSeries_eq_bot)
      (hM := E.filtration.lowerCentralSeries_eq_bot) φ)
    ∃ (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
      (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N),
      (N : ℝ) ≤ Real.exp ((p + 2) ^ 5) ∧
      (D.withLattice Λ N hN hin hout).GeometryComplexityLE ((p + 2) ^ 5) := by
  classical
  let A := LinearMap.toMatrix D.basis E.basis φ.toLinearMap
  let N := D.grid * (E.grid * matrixDenominator A)
  let Λ := D.lattice ⊓ E.lattice.comap (mapOfSteps
    (hL := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ)
  have hN : 0 < N := Nat.mul_pos D.grid_pos (Nat.mul_pos E.grid_pos (matrixDenominator_pos A))
  have hDN : D.grid ∣ N := dvd_mul_right _ _
  have hEN : E.grid * matrixDenominator A ∣ N := dvd_mul_left _ _
  have hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ := by
    intro x hx
    change (⟨D.basis.equivFun.symm x⟩ : D.filtration.Group) ∈ D.lattice ∧
      (⟨φ (D.basis.equivFun.symm x)⟩ : E.filtration.Group) ∈ E.lattice
    refine ⟨D.inner_grid (scaledIntegerGrid_subset_of_dvd hDN hx), ?_⟩
    apply (bchSubgroupCoordinates_repr E.basis E.lattice _).mp
    apply E.inner_grid
    apply linearMap_mem_scaledGrid D.basis E.basis φ.toLinearMap hEN
    simpa only [LinearEquiv.apply_symm_apply] using hx
  have hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N := by
    intro x hx
    exact denominatorGrid_subset_of_dvd hDN (D.outer_grid hx.1)
  have hA : (matrixDenominator A : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    apply matrixDenominator_le_exp_power A hp 1
      (by simpa only [Fintype.card_fin] using hE.1)
      (by simpa only [Fintype.card_fin] using hD.1)
    intro i j
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    exact ((rationalLogHeight_le_iff _ p).mp (hentries i j)).2.trans
      (Real.exp_le_exp.mpr (by simp only [pow_one]; linarith))
  have hNbound : (N : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
    have h := mul_le_mul hD.2.1 (mul_le_mul hE.2.1 hA (Nat.cast_nonneg _) (Real.exp_nonneg _))
      (by positivity) (Real.exp_nonneg _)
    have h' : (N : ℝ) ≤ Real.exp (p + (p + (p + 2) ^ 3)) := by
      simpa only [N, Nat.cast_mul, ← Real.exp_add] using h
    apply h'.trans (Real.exp_le_exp.mpr ?_)
    have hp3 : p ≤ (p + 2) ^ 3 := le_power_budget hp (by decide)
    calc
      p + (p + (p + 2) ^ 3) ≤ 3 * (p + 2) ^ 3 := by linarith
      _ ≤ (p + 2) ^ 2 * (p + 2) ^ 3 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (p + 2) ^ 5 := by ring
  exact ⟨N, hN, hin, hout, hNbound,
    D.withLattice_geometry Λ N hN hin hout hD (le_power_budget hp (by decide)) hNbound⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup

namespace RationalFilteredNilmanifold.MultidegreeStructure

variable {σ L : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {bound : σ → ℕ}

noncomputable def withLattice (M : D.MultidegreeStructure bound)
    (Λ : Subgroup D.filtration.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N) :
    (D.withLattice Λ N hN hin hout).MultidegreeStructure bound where
  filtration := M.filtration
  ordinary := M.ordinary
  basis := M.basis

theorem withLattice_complexity (M : D.MultidegreeStructure bound)
    (Λ : Subgroup D.filtration.Group) (N : ℕ) (hN : 0 < N)
    (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis Λ)
    (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid N)
    {p P : ℝ} (hM : M.ComplexityLE p) (hpP : p ≤ P)
    (hD : (D.withLattice Λ N hN hin hout).GeometryComplexityLE P) :
    (M.withLattice Λ N hN hin hout).ComplexityLE P :=
  ⟨hD, fun a j k => (hM.2 a j k).trans hpP⟩

end RationalFilteredNilmanifold.MultidegreeStructure

theorem exists_marked_evaluation_lattice (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {r t d e u : ℕ}
      (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool)
      (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d)
      (M : D.MultidegreeStructure (mixedCorrelationDegree s))
      (J : LieIdeal ℚ L) (hJ : markedLieSpan v w marked 0 2 0 ≤ J.toSubmodule)
      (E : RationalFilteredNilmanifold (L ⧸ J) u e) {p : ℝ},
      0 ≤ p → M.ComplexityLE p → E.GeometryComplexityLE p → (t : ℝ) ≤ p →
      (∀ i j, rationalLogHeight
        (E.basis.repr (markedBaseEvaluation F v w marked t J hJ 0 (D.basis j)) i) ≤ p) →
      (∀ i j, rationalLogHeight (markedQuotientPhase F v w marked t (D.basis j) i) ≤ p) →
      ∃ (B : ℕ) (Λ : Subgroup D.filtration.Group) (hB : 0 < B)
        (hin : scaledIntegerGrid B ⊆ bchSubgroupCoordinates D.basis Λ)
        (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid B),
        (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ Λ ≤ D.lattice ∧
        bchSubgroupCoordinates D.basis Λ = scaledIntegerGrid B ∧
        (M.withLattice Λ B hB hin hout).ComplexityLE ((p + C) ^ C) ∧
        (∀ z : D.filtration.Group, z ∈ Λ →
          (⟨markedBaseEvaluation F v w marked t J hJ 0 z.coord⟩ : E.filtration.Group) ∈ E.lattice) ∧
        (∀ z : D.filtration.Group, z ∈ Λ →
          IntegralVector (markedQuotientPhase F v w marked t z.coord)) ∧
        ∀ z : D.RealGroup, z ∈ (D.withLattice Λ B hB hin hout).realLattice →
          (⟨(markedBaseEvaluation F v w marked t J hJ 0).baseChange ℝ z.coord⟩ : E.RealGroup) ∈
            E.realLattice := by
  obtain ⟨C, hC, hcover⟩ := RationalFilteredNilmanifold.exists_native_linear_target_cover (s + 1)
  refine ⟨C, hC, ?_⟩
  intro I L _ _ r t d e u F v w marked D M J hJ E p hp hM hE ht hφ hψ
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast (show 1 ≤ C by omega)
  have hpC : p ≤ (p + C) ^ C := by
    calc
      p ≤ p + C := le_add_of_nonneg_right (Nat.cast_nonneg _)
      _ = (p + C) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega : 1 ≤ C)
  obtain ⟨B, Λ, hB, hin, hout, hbound, hΛ, hcoords, hgeom, hmap, hphase⟩ :=
    hcover D E (markedBaseEvaluation F v w marked t J hJ 0)
      (markedQuotientPhase F v w marked t).toLinearMap hp hM.1 hE ht hφ hψ
  refine ⟨B, Λ, hB, hin, hout, hbound, hΛ, hcoords,
    M.withLattice_complexity Λ B hB hin hout hM hpC hgeom, hmap, hphase, ?_⟩
  exact (D.withLattice Λ B hB hin hout).linearMap_real_lattice E
    (markedBaseEvaluation F v w marked t J hJ 0) hmap

end Erdos3

end

section

namespace Erdos3

open NilpotentLieBCHGroup

variable {I L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r d : ℕ}
  (F : DegreeRankLieFiltration L s r) (v : I → L) (w : I → ℕ) (marked : I → Bool) (t : ℕ)
  (D : RationalFilteredNilmanifold (MarkedShiftQuotient F v w marked t) (s + 1) d) (m : ℕ)

noncomputable def normalizedMarkedLattice : Subgroup D.filtration.Group :=
  D.lattice ⊓ (RationalTorus.nilmanifold t).lattice.comap
    (mapOfSteps (hL := D.filtration.lowerCentralSeries_eq_bot)
      (hM := (RationalTorus.nilmanifold t).filtration.lowerCentralSeries_eq_bot)
      (normalizedMarkedPhase F v w marked t m))

theorem normalizedMarkedLattice_le : normalizedMarkedLattice F v w marked t D m ≤ D.lattice :=
  inf_le_left

theorem normalizedMarkedLattice_integral (z : D.filtration.Group)
    (hz : z ∈ normalizedMarkedLattice F v w marked t D m) :
    IntegralVector (normalizedMarkedPhase F v w marked t m z.coord) := hz.2

theorem normalizedMarkedLattice_direction (hm : 0 < m) (a : Fin t → ℤ)
    (ha : (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
      D.filtration.Group) ∈ D.lattice) :
    (⟨(m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))⟩ :
      D.filtration.Group) ∈ normalizedMarkedLattice F v w marked t D m := by
  refine ⟨ha, ?_⟩
  change IntegralVector (normalizedMarkedPhase F v w marked t m
    ((m : ℚ) • markedQuotientDirection F v w marked t (fun i => (a i : ℚ))))
  rw [normalizedMarkedPhase_scaled_direction F v w marked t m hm]
  exact ⟨a, fun _ => rfl⟩

theorem exists_normalizedMarkedLattice_model
    (M : D.MultidegreeStructure (mixedCorrelationDegree s)) {p : ℝ}
    (hp : 0 ≤ p) (hM : M.ComplexityLE p) (ht : (t : ℝ) ≤ p) (hm : 0 < m)
    (hmp : (m : ℝ) ≤ Real.exp p)
    (hcoords : ∀ i j, rationalLogHeight (markedQuotientPhase F v w marked t (D.basis j) i) ≤ p) :
    ∃ (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates D.basis (normalizedMarkedLattice F v w marked t D m))
      (hout : bchSubgroupCoordinates D.basis (normalizedMarkedLattice F v w marked t D m) ⊆ denominatorGrid N),
      (N : ℝ) ≤ Real.exp ((2 * p + 3) ^ 5) ∧
      (M.withLattice (normalizedMarkedLattice F v w marked t D m) N hN hin hout).ComplexityLE
        ((2 * p + 3) ^ 5) := by
  have hpP : p ≤ 2 * p + 1 := by linarith
  have hP : 0 ≤ 2 * p + 1 := hp.trans hpP
  have hentries (i j) : rationalLogHeight ((RationalTorus.nilmanifold t).basis.repr
      (normalizedMarkedPhase F v w marked t m (D.basis j)) i) ≤ 2 * p + 1 := by
    change rationalLogHeight ((RationalTorus.basis t).repr
      (normalizedMarkedPhase F v w marked t m (D.basis j)) i) ≤ _
    rw [RationalTorus.basis_repr]
    exact normalizedMarkedPhase_height F v w marked t m hm hp hmp (D.basis j) i (hcoords i j)
  obtain ⟨N, hN, hin, hout, hNbound, hgeom⟩ := D.exists_exact_source_lattice_cover
    (RationalTorus.nilmanifold t) (normalizedMarkedPhase F v w marked t m) hP
    (hM.1.mono D hpP) (RationalTorus.nilmanifold_geometry t hP (ht.trans hpP)) hentries
  have heq : 2 * p + 1 + 2 = 2 * p + 3 := by ring
  rw [heq] at hNbound hgeom
  have hpQ : p ≤ (2 * p + 3) ^ 5 := hpP.trans (by
    simpa only [heq] using le_power_budget hP (by decide : 1 ≤ 5))
  exact ⟨N, hN, hin, hout, hNbound,
    M.withLattice_complexity (normalizedMarkedLattice F v w marked t D m)
      N hN hin hout hM hpQ hgeom⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ControlledRefilteredRecoveredExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

theorem positive_cell_residue_recovery
    {I J X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {P N : ℕ} [NeZero N] (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ)
    (label : I → ZMod P) (f : ℤ → X) (b : ℤ → Y) {R K ρ : ℝ}
    (hR : 0 ≤ R) (hρ : 0 < ρ)
    (hA : ∀ i x, 0 ≤ A i x)
    (hres : ∀ i x, 0 < A i x → (x.val : ZMod P) = label i)
    (hcircle : ∀ i x y, 0 < A i x → 0 < A i y →
      dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ)
    (hrecover : ∀ n m : ℤ, (n : ZMod P) = (m : ZMod P) →
      ∀ δ : ℝ, 0 ≤ δ → |(n : ℝ)| ≤ N → |(m : ℝ)| ≤ N →
        |(n : ℝ) - m| ≤ (N : ℝ) * δ →
        dist (b n) (b m) ≤ R * (dist (f n) (f m) + δ))
    (h : ZMod N) (i : I) (j : J) (x y : ZMod N)
    (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
    (hxy : 0 < A i x * B j (x + h)) (hyy : 0 < A i y * B j (y + h))
    (hinput : dist (f x.val) (f y.val) ≤ K * ρ) :
    dist (b x.val) (b y.val) ≤ R * (K + 1) * ρ := by
  have hpositive (z : ZMod N) (hz : 0 < A i z * B j (z + h)) : 0 < A i z := by
    rcases mul_pos_iff.mp hz with hz | hz
    · exact hz.1
    · linarith [hA i z]
  have hAx := hpositive x hxy
  have hAy := hpositive y hyy
  have hmod : ((x.val : ℤ) : ZMod P) = ((y.val : ℤ) : ZMod P) := by
    simpa only [Int.cast_natCast] using (hres i x hAx).trans (hres i y hAy).symm
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hbound (z : ZMod N) : |((z.val : ℤ) : ℝ)| ≤ (N : ℝ) := by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Nat.le_of_lt (ZMod.val_lt z))
  have hdiff := good_circle_observations_control_representatives h x y hρ hx hy
    (hcircle i x y hAx hAy)
  rw [← sub_div, abs_div, abs_of_pos hN] at hdiff
  have hdiff' : |((x.val : ℤ) : ℝ) - ((y.val : ℤ) : ℝ)| ≤ (N : ℝ) * ρ := by
    simpa only [Int.cast_natCast, mul_comm ρ (N : ℝ)] using (div_le_iff₀ hN).mp hdiff
  calc
    _ ≤ R * (dist (f x.val) (f y.val) + ρ) :=
      hrecover x.val y.val hmod ρ hρ.le (hbound x) (hbound y) hdiff'
    _ ≤ R * (K * ρ + ρ) := mul_le_mul_of_nonneg_left
      (by linarith : dist (f x.val) (f y.val) + ρ ≤ K * ρ + ρ) hR
    _ = _ := by ring

end Erdos3

end

section

universe u v w

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct

def NativeCyclicRecoverySpec (s k C : ℕ) : Prop :=
    ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 1 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ P m : ℕ, 0 < P ∧ 0 < m ∧
        (P : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
          (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
          (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ (l : ℕ) (hl : 0 < l)
            (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates D.basis Λ)
            (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid l),
            let Q := D.withLattice Λ l hl hin hout
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            letI := Q.metricSpace
            letI := E.metricSpace
            let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
              (hM := E.filtration.lowerCentralSeries_eq_bot) φ
            ∀ R : (E.filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group,
              E.filtration.PolynomialRationalGrid E.basis (fun _ : Unit => 1) q R →
              ∃ z : (Unit → ZMod P) → E.RealGroup,
                (∀ c, (∀ i, |(E.basis.baseChange ℝ).repr (z c).coord i| ≤ Real.exp ((p + C) ^ C)) ∧
                  (E.basis.baseChange ℝ).equivFun (z c).coord ∈ realDenominatorGrid m) ∧
                ∀ κ : D.RealGroup, κ ∈ D.realLattice →
                  ∀ a b r f : (Unit → ℤ) → D.RealGroup,
                    (∀ x, a x * b x * r x * κ = f x) →
                    (∀ x, ψ (r x) = E.filtration.adaptedPolynomialRealValueHom (fun _ : Unit => 1)
                      (fun i => (x i : ℝ)) R) →
                    (∀ x, (QuotientGroup.mk (ψ (b x)) : E.Space) =
                      QuotientGroup.mk ((ψ (a x))⁻¹ * ψ (f x) * (ψ κ)⁻¹ *
                        (z (fun i => (x i : ZMod P)))⁻¹)) ∧
                    ∀ (N : ℕ) [NeZero N]
                      (S : (E.filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group),
                      E.filtration.PolynomialSlowBound E.basis (fun _ : Unit => 1)
                        (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ k)) S →
                      (∀ x, ψ (a x) = E.filtration.adaptedPolynomialRealValueHom (fun _ : Unit => 1)
                        (fun i => (x i : ℝ)) S) →
                      ∀ {I J : Type w} (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ)
                        (label : I → ZMod P) {ρ K : ℝ}, 0 < ρ →
                        (∀ i x, 0 ≤ A i x) →
                        (∀ i x, 0 < A i x → (x.val : ZMod P) = label i) →
                        (∀ i x y, 0 < A i x → 0 < A i y →
                          dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ρ) →
                        ∀ (h : ZMod N) i j x y,
                          x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
                          0 < A i x * B j (x + h) → 0 < A i y * B j (y + h) →
                          dist (QuotientGroup.mk (f (fun _ => (x.val : ℤ))) : Q.Space)
                            (QuotientGroup.mk (f (fun _ => (y.val : ℤ)))) ≤ K * ρ →
                          dist (QuotientGroup.mk (ψ (b (fun _ => (x.val : ℤ)))) : E.Space)
                            (QuotientGroup.mk (ψ (b (fun _ => (y.val : ℤ))))) ≤
                              Real.exp ((p + C) ^ C) * (K + 1) * ρ

theorem exists_native_cyclic_recovery (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeCyclicRecoverySpec.{u, v, w} s k C := by
  obtain ⟨C, hC, hrec⟩ := exists_slow_residue_recovery s k
  refine ⟨C, hC, ?_⟩
  dsimp only [NativeCyclicRecoverySpec]
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ q hq hqp
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨P, m, hP, hm, hPb, hmb, Λ, hΛ, hchar, hnormal, hfinite, hindex,
      l, hl, hin, hout, hQ, hrecover⟩ :=
    hrec D E φ (fun _ : Unit => 1) (fun _ => Nat.zero_lt_one) hp0
      (by simpa only [Fintype.card_unit, Nat.cast_one] using hp) hD hE hφ q hq hqp
  let Q := D.withLattice Λ l hl hin hout
  let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ
  refine ⟨P, m, hP, hm, hPb, hmb, Λ, hΛ, hchar, hnormal, hfinite, hindex,
    l, hl, hin, hout, hQ, ?_⟩
  let := Q.metricSpace
  let := E.metricSpace
  intro R hR
  obtain ⟨z, hz, heval⟩ := hrecover R hR
  refine ⟨z, hz, ?_⟩
  intro κ hκ a b r f hfactor hvalue
  obtain ⟨hexact, hmove⟩ := heval κ hκ a b r f hfactor hvalue
  refine ⟨hexact, ?_⟩
  intro N _ S hS hSvalue I J A B label ρ K hρ hA hres hcircle h i j x y hx hy hxy hyy hinput
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  apply positive_cell_residue_recovery A B label
    (fun n => (QuotientGroup.mk (f (fun _ => n)) : Q.Space))
    (fun n => (QuotientGroup.mk (ψ (b (fun _ => n))) : E.Space))
    (Real.exp_pos _).le hρ hA hres hcircle ?_ h i j x y hx hy hxy hyy hinput
  intro n m hmod δ hδ hn hm hdiff
  exact hmove (fun _ : Unit => (N : ℝ)) (fun _ => hN) S hS hSvalue
    (fun _ => n) (fun _ => m) (funext (fun _ => hmod)) δ hδ
    (fun _ => hn) (fun _ => hm) (fun _ => hdiff)

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v w z

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

def NativeRecoveredApproximationSpec (s k C : ℕ) : Prop :=
    ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)] {d e : ℕ}
      (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
      (φ : L →ₗ⁅ℚ⁆ M) {p : ℝ}, 1 ≤ p → D.GeometryComplexityLE p → E.GeometryComplexityLE p →
      (∀ i j, rationalLogHeight (E.basis.repr (φ (D.basis j)) i) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ Λ : Subgroup D.filtration.Group, Λ ≤ D.lattice ∧
          (Λ.subgroupOf D.lattice).Characteristic ∧ (Λ.subgroupOf D.lattice).Normal ∧
          (Λ.subgroupOf D.lattice).FiniteIndex ∧ (Λ.relIndex D.lattice : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ (l : ℕ) (hl : 0 < l)
            (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates D.basis Λ)
            (hout : bchSubgroupCoordinates D.basis Λ ⊆ denominatorGrid l),
            let Q := D.withLattice Λ l hl hin hout
            Q.GeometryComplexityLE ((p + C) ^ C) ∧
            letI := Q.metricSpace
            letI := E.metricSpace
            let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
              (hM := E.filtration.lowerCentralSeries_eq_bot) φ
            ∀ (N : ℕ) [NeZero N]
              (R : ZMod N → (E.filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group)
              (κ : ZMod N → D.RealGroup)
              (a b r f : ZMod N → (Unit → ℤ) → D.RealGroup)
              (S : ZMod N → (E.filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group),
              (∀ h, E.filtration.PolynomialRationalGrid E.basis (fun _ : Unit => 1) q (R h)) →
              (∀ h, κ h ∈ D.realLattice) →
              (∀ h x, a h x * b h x * r h x * κ h = f h x) →
              (∀ h x, ψ (r h x) = E.filtration.adaptedPolynomialRealValueHom (fun _ : Unit => 1)
                (fun i => (x i : ℝ)) (R h)) →
              (∀ h, E.filtration.PolynomialSlowBound E.basis (fun _ : Unit => 1)
                (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ k)) (S h)) →
              (∀ h x, ψ (a h x) = E.filtration.adaptedPolynomialRealValueHom (fun _ : Unit => 1)
                (fun i => (x i : ℝ)) (S h)) →
              ∀ {I J : Type z} [Fintype I] [Fintype J]
                (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ) (label : I → ZMod P)
                {ρ δ K : ℝ}, 0 < ρ → 0 ≤ δ → 0 ≤ K →
                (∀ i n, 0 ≤ A i n) → (∀ j n, 0 ≤ B j n) →
                (∀ n, ∑ i, A i n = 1) → (∀ n, ∑ j, B j n = 1) →
                (∀ i n, 0 < A i n → (n.val : ZMod P) = label i) →
                (∀ i n n', 0 < A i n → 0 < A i n' →
                  dist (ZMod.toAddCircle n) (ZMod.toAddCircle n') ≤ ρ) →
                (∀ h i j n n', n ∉ cyclicWrapExceptional h ρ → n' ∉ cyclicWrapExceptional h ρ →
                  0 < A i n * B j (n + h) → 0 < A i n' * B j (n' + h) →
                  dist (QuotientGroup.mk (f h (fun _ => (n.val : ℤ))) : Q.Space)
                    (QuotientGroup.mk (f h (fun _ => (n'.val : ℤ)))) ≤ K * ρ) →
                ∀ {L₀ : ZMod N → Type w} [∀ h, LieRing (L₀ h)] [∀ h, LieAlgebra ℚ (L₀ h)]
                  [∀ h, TopologicalSpace (ℝ ⊗[ℚ] L₀ h)] [∀ h, IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀ h)]
                  [∀ h, ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀ h)] [∀ h, T2Space (ℝ ⊗[ℚ] L₀ h)]
                  {s₀ : ℕ} {d₀ : ZMod N → ℕ} (D₀ : ∀ h, RationalFilteredNilmanifold (L₀ h) s₀ (d₀ h))
                  (g : ∀ h, (D₀ h).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
                  (F : I → ∀ h, (D₀ h).Space → E.Space → ℝ) (T : ZMod N → ZMod N → ℝ)
                  {Lx Lz : ℝ≥0} {p₀ : ℝ},
                  (∀ i h z a, 0 ≤ F i h z a ∧ F i h z a ≤ 1) →
                  (∀ i h, letI := (D₀ h).metricSpace; ∀ a, LipschitzWith Lz (fun z => F i h z a)) →
                  (∀ i h z, LipschitzWith Lx (F i h z)) →
                  (∀ h, (D₀ h).GeometryComplexityLE p₀) → Real.log (3 + (Lz : ℝ)) ≤ p₀ →
                  (∀ h n, 0 ≤ T h n ∧ T h n ≤ 1) →
                  (∀ i h n, n ∉ cyclicWrapExceptional h ρ → 0 < A i n →
                    |T h n - F i h ((D₀ h).cyclicOrbitPoint (g h) N (fun _ : Unit => n))
                      (QuotientGroup.mk (ψ (b h (fun _ => (n.val : ℤ)))))| ≤ δ) →
                  ∃ U : I → J → (h : ZMod N) → (D₀ h).Niltest (fun _ : Unit => 1),
                    (∀ i j h, (U i j h).UnitIntervalValued) ∧
                    (∀ i j h, (U i j h).ComplexityLE p₀) ∧
                    (∀ i j h, (¬∃ n, n ∉ cyclicWrapExceptional h ρ ∧ 0 < A i n * B j (n + h)) →
                      ∀ x, (U i j h).eval x = 0) ∧
                    ∃ err : ZMod N → ZMod N → ℝ,
                      (∀ h n, T h n = (∑ i, ∑ j, A i n * B j (n + h) *
                        ((U i j h).evalCyclic N (fun _ : Unit => n)).re) + err h n) ∧
                      ∀ h, (𝔼 n, |err h n|) ≤
                        δ + Lx * (Real.exp ((p + C) ^ C) * (K + 1) * ρ) + 6 * ρ + 3 / N

end Erdos3.RationalFilteredNilmanifold

end

section

universe u v w z

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup
open scoped TensorProduct BigOperators NNReal

theorem exists_native_recovered_approximation (s k : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ NativeRecoveredApproximationSpec.{u, v, w, z} s k C := by
  obtain ⟨C, hC, hrecovery⟩ := exists_native_cyclic_recovery.{u, v, z} s k
  refine ⟨C, hC, ?_⟩
  dsimp only [NativeRecoveredApproximationSpec]
  intro L M _ _ _ _ _ _ _ _ _ _ _ _ d e D E φ p hp hD hE hφ q hq hqp
  obtain ⟨P, _, hP, _, hPb, _, Λ, hΛ, hchar, hnormal, hfinite, hindex,
      l, hl, hin, hout, hQ, hrec⟩ := hrecovery D E φ hp hD hE hφ q hq hqp
  let Q := D.withLattice Λ l hl hin hout
  let ψ := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
    (hM := E.filtration.lowerCentralSeries_eq_bot) φ
  refine ⟨P, hP, hPb, Λ, hΛ, hchar, hnormal, hfinite, hindex, l, hl, hin, hout, hQ, ?_⟩
  let := Q.metricSpace
  let := E.metricSpace
  intro N _ R κ a b r f S hR hκ hfactor hvalue hS hSvalue
    I J _ _ A B label ρ δ K hρ hδ hK hA hB hAsum hBsum hres hcircle hinput
    L₀ _ _ _ _ _ _ s₀ d₀ D₀ g F T Lx Lz p₀ hF hFirstLip hSecondLip hGeometry hBudget hT happrox
  let xi : ZMod N → ZMod N → E.Space := fun h n =>
    QuotientGroup.mk (ψ (b h (fun _ => (n.val : ℤ))))
  have hdiam (i : I) (j : J) (h n n' : ZMod N)
      (hn : n ∉ cyclicWrapExceptional h ρ) (hn' : n' ∉ cyclicWrapExceptional h ρ)
      (hij : 0 < A i n * B j (n + h)) (hij' : 0 < A i n' * B j (n' + h)) :
      dist (xi h n) (xi h n') ≤ Real.exp ((p + C) ^ C) * (K + 1) * ρ := by
    obtain ⟨_, _, hmove⟩ := hrec (R h) (hR h)
    obtain ⟨_, hcell⟩ := hmove (κ h) (hκ h) (a h) (b h) (r h) (f h) (hfactor h) (hvalue h)
    exact hcell N (S h) (hS h) (hSvalue h) A B label hρ hA hres hcircle h i j n n'
      hn hn' hij hij' (hinput h i j n n' hn hn' hij hij')
  have hη : 0 ≤ Real.exp ((p + C) ^ C) * (K + 1) * ρ := by positivity
  obtain ⟨U, hU, hUcomplexity, hUempty, _, err, heval, hmean⟩ :=
    exists_cyclic_cellwise_niltest_approximation N D₀ g F A B xi T hρ hδ hη
      hA hB hAsum hBsum hF hFirstLip hSecondLip hGeometry hBudget hT happrox hdiam
  exact ⟨U, hU, hUcomplexity, hUempty, err, heval, hmean⟩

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

noncomputable def RefilteredRecoveredExpansionSpec (p : ℝ) (q r : ℕ) (cost : ℝ) : Prop :=
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I₀ := {i : ι // i ≠ a}
  let Z₀ := pi (fun i : I₀ => D i.val)
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := realification_moduleTopology_t2 Q.basis
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := realification_moduleTopology_t2 Z₀.basis
  ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp cost ∧
    ∃ Q' : RationalFilteredNilmanifold (H ⧸ E.filtration.layerIdeal (s + 1)) s n,
      Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
      Q'.GeometryComplexityLE cost ∧
      ∃ Z : RationalFilteredNilmanifold (∀ i : I₀, L i.val) (s + 1)
          (Fintype.card (Σ i : I₀, Fin (d i.val))),
        Z.filtration = Z₀.filtration ∧ Z.basis = Z₀.basis ∧ Z.lattice ≤ Z₀.lattice ∧
        Z.GeometryComplexityLE cost ∧
        ∃ Λ : Subgroup Z₀.filtration.Group, Λ ≤ Z₀.lattice ∧
          (Λ.subgroupOf Z₀.lattice).Characteristic ∧ (Λ.subgroupOf Z₀.lattice).Normal ∧
          (Λ.subgroupOf Z₀.lattice).FiniteIndex ∧ (Λ.relIndex Z₀.lattice : ℝ) ≤ Real.exp cost ∧
          ∃ (l : ℕ) (hl : 0 < l)
            (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates Z₀.basis Λ)
            (hout : bchSubgroupCoordinates Z₀.basis Λ ⊆ denominatorGrid l),
            let V := Z₀.withLattice Λ l hl hin hout
            V.GeometryComplexityLE cost ∧
            letI := V.metricSpace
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
                (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ) (label : I → ZMod P) {ρ K : ℝ},
                0 < ρ → 0 ≤ K →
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
                    ∀ (slowZ ratZ : ZMod N → (Z.filtration.realification.adaptedPolynomialFiltration w).Group)
                      (κZ : ZMod N → Z₀.RealGroup) (fZ : ZMod N → (Unit → ℤ) → Z₀.RealGroup),
                      (∀ h, κZ h ∈ Z₀.realLattice) →
                      (∀ h x, Z.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (slowZ h) *
                        ψ (E.filtration.realification.polynomialOrbitEval w x (g h)) *
                        Z.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (ratZ h) * κZ h = fZ h x) →
                      (∀ h, Z.filtration.PolynomialSlowBound Z.basis w (fun _ => (N : ℝ))
                        (Real.exp ((p + 2) ^ r)) (slowZ h)) →
                      (∀ h, Z.filtration.PolynomialRationalGrid Z.basis w q (ratZ h)) →
                      (∀ i j h x y, x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
                        0 < A i x * B j (x + h) → 0 < A i y * B j (y + h) →
                        dist (QuotientGroup.mk (fZ h (fun _ => (x.val : ℤ))) : V.Space)
                          (QuotientGroup.mk (fZ h (fun _ => (y.val : ℤ)))) ≤ K * ρ) →
                      ∃ U : I → J → ZMod N → Q'.Niltest w,
                        (∀ i j h, (U i j h).UnitIntervalValued) ∧
                        (∀ i j h, (U i j h).ComplexityLE (cost + 2)) ∧
                        (∀ i j h, (¬∃ x, x ∉ cyclicWrapExceptional h ρ ∧ 0 < A i x * B j (x + h)) →
                          ∀ x, (U i j h).eval x = 0) ∧
                        ∃ err : ZMod N → ZMod N → ℝ,
                          (∀ h x, ((S h).evalCyclic N (fun _ => x)).re =
                            (∑ i, ∑ j, A i x * B j (x + h) * ((U i j h).evalCyclic N (fun _ => x)).re) + err h x) ∧
                          ∀ h, (𝔼 x, |err h x|) ≤ Real.exp cost * (K + 2) * ρ + 6 * ρ + 3 / N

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

noncomputable def RefilteredProductExpansionSpec (p : ℝ) (q r : ℕ) (cost : ℝ) : Prop :=
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I₀ := {i : ι // i ≠ a}
  let Z₀ := pi (fun i : I₀ => D i.val)
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := realification_moduleTopology_t2 Q.basis
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := realification_moduleTopology_t2 Z₀.basis
  ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp cost ∧
    ∃ Q' : RationalFilteredNilmanifold (H ⧸ E.filtration.layerIdeal (s + 1)) s n,
      Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
      Q'.GeometryComplexityLE cost ∧
        ∃ Λ : Subgroup Z₀.filtration.Group, Λ ≤ Z₀.lattice ∧
          (Λ.subgroupOf Z₀.lattice).Characteristic ∧ (Λ.subgroupOf Z₀.lattice).Normal ∧
          (Λ.subgroupOf Z₀.lattice).FiniteIndex ∧ (Λ.relIndex Z₀.lattice : ℝ) ≤ Real.exp cost ∧
          ∃ (l : ℕ) (hl : 0 < l)
            (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates Z₀.basis Λ)
            (hout : bchSubgroupCoordinates Z₀.basis Λ ⊆ denominatorGrid l),
            let V := Z₀.withLattice Λ l hl hin hout
            V.GeometryComplexityLE cost ∧
            letI := V.metricSpace
            let w := fun _ : Unit => 1
            ∀ {J₀ : Type u} (freq : J₀ → ∀ i, L i →ₗ[ℚ] ℚ),
              (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W (s + 1) →
                realifyFunctional (piFrequency (freq j)) x = 0) →
              ∀ (N : ℕ) [NeZero N] {I J : Type u} [Fintype I] [Fintype J]
                (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ) (label : I → ZMod P) {ρ K : ℝ},
                0 < ρ → 0 ≤ K →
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
                  ∀ (g : ZMod N → ∀ i, (D i).filtration.realification.PolynomialOrbit w),
                    (∀ h, g h a = (S h).orbit) →
                    ∀ (slow middle rat : ZMod N → ((pi D).filtration.realification.adaptedPolynomialFiltration w).Group)
                      (κ : ZMod N → (pi D).RealGroup),
                      (∀ h, κ h ∈ (pi D).realLattice) →
                      (∀ h, slow h * middle h * rat h * (pi D).filtration.realification.adaptedConstantGroupHom w (κ h) =
                        ⟨⟨(NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (g h)).log,
                          (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (g h)).property⟩⟩) →
                      (∀ h, (pi D).filtration.PolynomialSlowBound (pi D).basis w
                        (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (slow h)) →
                      (∀ h, (pi D).filtration.PolynomialRationalGrid (pi D).basis w q (rat h)) →
                      (∀ h α, VectorPolynomial.coefficients
                        ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α ∈
                          (pi D).filtration.realGradedRefiltrationLayer W (Finsupp.weight w α)) →
                      (∀ h, VectorPolynomial.coefficients
                        ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0) →
                      (∀ i j h x y, x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
                        0 < A i x * B j (x + h) → 0 < A i y * B j (y + h) →
                        dist (V.cyclicOrbitPoint
                          (NilpotentLieFiltration.piRealOrbit (fun i : I₀ => (D i.val).filtration)
                            (fun i : I₀ => g h i.val)) N (fun _ : Unit => x))
                          (V.cyclicOrbitPoint
                            (NilpotentLieFiltration.piRealOrbit (fun i : I₀ => (D i.val).filtration)
                              (fun i : I₀ => g h i.val)) N (fun _ : Unit => y)) ≤ K * ρ) →
                      ∃ U : I → J → ZMod N → Q'.Niltest w,
                        (∀ i j h, (U i j h).UnitIntervalValued) ∧
                        (∀ i j h, (U i j h).ComplexityLE (cost + 2)) ∧
                        (∀ i j h, (¬∃ x, x ∉ cyclicWrapExceptional h ρ ∧ 0 < A i x * B j (x + h)) →
                          ∀ x, (U i j h).eval x = 0) ∧
                        ∃ err : ZMod N → ZMod N → ℝ,
                          (∀ h x, ((S h).evalCyclic N (fun _ => x)).re =
                            (∑ i, ∑ j, A i x * B j (x + h) * ((U i j h).evalCyclic N (fun _ => x)).re) + err h x) ∧
                          ∀ h, (𝔼 x, |err h x|) ≤ Real.exp cost * (K + 2) * ρ + 6 * ρ + 3 / N

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

theorem exists_refiltered_recovered_expansion (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
      [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
      (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
      (Q : RationalFilteredNilmanifold
        (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
      [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]
      {p b : ℝ} {q P₀ : ℕ}, 1 ≤ p → p ≤ b → (Fintype.card ι : ℝ) ≤ b →
      (∀ i, (D i).GeometryComplexityLE b) → 0 < q → (q : ℝ) ≤ Real.exp b →
      0 < P₀ → (P₀ : ℝ) ≤ Real.exp b →
      RefilteredResidueExpansionSpec D a W E Q p q r P₀ b →
      RefilteredRecoveredExpansionSpec D a W E Q p q r ((b + C) ^ C) := by
  obtain ⟨a₀, _, hrecover⟩ := exists_native_cyclic_recovery.{u, u, u} (s + 1) r
  let X : Polynomial ℕ := Polynomial.X
  let T := (X + 2) ^ 2 + X + 1
  let R := (T + Polynomial.C a₀) ^ a₀
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (T + X + R)
  refine ⟨C, hC, ?_⟩
  intro ι _ _ L _ _ d D a W e n E Q _ _ _ _ p b q P₀ hp hpb hι hD hq hqb hP₀ hP₀b hbase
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
  obtain ⟨Q', hQF, hQb, hQle, hQ, Z, hZF, hZb, hZle, hZ, hbase⟩ := hbase
  let t := (b + 2) ^ 2 + b + 1
  let cost := (b + C) ^ C
  have hb : 0 ≤ b := by linarith
  have hbt : b ≤ t := by dsimp [t]; nlinarith [sq_nonneg (b + 2)]
  have ht : 0 ≤ t := hb.trans hbt
  have hsum : t + b + (t + a₀) ^ a₀ ≤ cost := by
    simpa [T, R, X, t, cost, Polynomial.eval₂_pow] using hbudget b hb
  have hrecpos : 0 ≤ (t + a₀) ^ a₀ := pow_nonneg (by positivity) _
  have hbCost : b ≤ cost := by linarith
  have hrecCost : (t + a₀) ^ a₀ ≤ cost := by linarith
  have hbothCost : b + (t + a₀) ^ a₀ ≤ cost := by linarith
  have hI₀ : (Fintype.card I₀ : ℝ) ≤ b :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans hι
  have hZ₀ : Z₀.GeometryComplexityLE t :=
    (pi_geometry (fun i : I₀ => D i.val) hb hI₀ (fun i => hD i.val)).mono Z₀
      (by dsimp [t]; linarith)
  let idLie : (∀ i : I₀, L i.val) →ₗ⁅ℚ⁆ (∀ i : I₀, L i.val) := LieHom.id
  have hheight (i j : Fin (Fintype.card (Σ i : I₀, Fin (d i.val)))) :
      rationalLogHeight (Z.basis.repr (idLie (Z₀.basis j)) i) ≤ t := by
    rw [hZb]
    change rationalLogHeight (Z₀.basis.repr (Z₀.basis j) i) ≤ t
    rw [Basis.repr_self]
    by_cases h : j = i <;> simp [h, rationalLogHeight, ht]
  obtain ⟨P₁, _, hP₁, _, hP₁b, _, Λ, hΛ, hchar, hnormal, hfinite, hindex,
      l, hl, hin, hout, hV, hrec⟩ := hrecover Z₀ Z idLie (hp.trans (hpb.trans hbt))
        hZ₀ (hZ.mono Z hbt) hheight q hq (hqb.trans (Real.exp_le_exp.mpr hbt))
  have hP : ((P₀ * P₁ : ℕ) : ℝ) ≤ Real.exp cost := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp b * Real.exp ((t + a₀) ^ a₀) :=
        mul_le_mul hP₀b hP₁b (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (b + (t + a₀) ^ a₀) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hbothCost
  refine ⟨P₀ * P₁, Nat.mul_pos hP₀ hP₁, hP, Q', hQF, hQb, hQle, hQ.mono Q' hbCost,
    Z, hZF, hZb, hZle, hZ.mono Z hbCost, Λ, hΛ, hchar, hnormal, hfinite,
    hindex.trans (Real.exp_le_exp.mpr hrecCost), l, hl, hin, hout, hV.mono _ hrecCost, ?_⟩
  let V := Z₀.withLattice Λ l hl hin hout
  let := V.metricSpace
  let := Z.metricSpace
  let Ψ := realificationMap (hnil := Z₀.filtration.lowerCentralSeries_eq_bot)
    (hM := Z.filtration.lowerCentralSeries_eq_bot) idLie
  have hΨ (x : Z₀.RealGroup) : Ψ x = x := by
    apply NilpotentLieBCHGroup.ext
    exact realificationLieHom_id_apply x.coord
  dsimp only [Ψ] at hΨ
  dsimp only
  intro J₀ freq hfreq N _ I J _ _ A B label ρ K hρ hK hA hB hAsum hBsum hres hcircle
    S hS hpositive hinvariant slow middle rat κ g hκ hfactor hslow hrat hmiddle
    slowZ ratZ κZ fZ hκZ hfactorZ hslowZ hratZ hinput
  let w := fun _ : Unit => 1
  let ψ := realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
    (hM := Z.filtration.lowerCentralSeries_eq_bot)
    (liePiMap (fun i : I₀ => refilteredComponentMap D W i.val))
  let π₀ := ZMod.castHom (dvd_mul_right P₀ P₁) (ZMod P₀)
  let π₁ := ZMod.castHom (dvd_mul_left P₁ P₀) (ZMod P₁)
  let label₀ := fun i => π₀ (label i)
  let label₁ := fun i => π₁ (label i)
  have hres₀ (i : I) (x : ZMod N) (hx : 0 < A i x) : (x.val : ZMod P₀) = label₀ i := by
    simpa only [map_natCast] using congrArg π₀ (hres i x hx)
  have hres₁ (i : I) (x : ZMod N) (hx : 0 < A i x) : (x.val : ZMod P₁) = label₁ i := by
    simpa only [map_natCast] using congrArg π₁ (hres i x hx)
  have hslowZ' (h : ZMod N) : Z.filtration.PolynomialSlowBound Z.basis w
      (fun _ => (N : ℝ)) (Real.exp ((t + 2) ^ r)) (slowZ h) :=
    Z.filtration.polynomialSlowBound_mono Z.basis w (fun _ => (N : ℝ))
      (fun _ => Nat.cast_pos.mpr (NeZero.pos N))
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ p + 2)
        (by linarith : p + 2 ≤ t + 2) r)) (slowZ h) (hslowZ h)
  let η := Real.exp ((t + a₀) ^ a₀) * (K + 1) * ρ
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hdiam (i : I) (j : J) (h x y : ZMod N)
      (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
      (hxy : 0 < A i x * B j (x + h)) (hyy : 0 < A i y * B j (y + h)) :
      dist (QuotientGroup.mk (ψ (E.filtration.realification.polynomialOrbitEval w
        (fun _ => (x.val : ℤ)) (g h))) : Z.Space)
        (QuotientGroup.mk (ψ (E.filtration.realification.polynomialOrbitEval w
          (fun _ => (y.val : ℤ)) (g h)))) ≤ η := by
    obtain ⟨_, _, hmove⟩ := hrec (ratZ h) (hratZ h)
    obtain ⟨_, hcell⟩ := hmove (κZ h) (hκZ h)
      (fun x => Z.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (slowZ h))
      (fun x => ψ (E.filtration.realification.polynomialOrbitEval w x (g h)))
      (fun x => Z.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (ratZ h))
      (fZ h) (hfactorZ h) (fun _ => hΨ _)
    have hd := hcell N (slowZ h) (hslowZ' h) (fun _ => hΨ _)
      A B label₁ hρ hA hres₁ hcircle h i j x y hx hy hxy hyy (hinput i j h x y hx hy hxy hyy)
    simpa only [hΨ] using hd
  obtain ⟨U, hU, hUcomplexity, hUempty, err, herr, hmean⟩ :=
    hbase freq hfreq N A B label₀ hρ hη hA hB hAsum hBsum hres₀ hcircle
      S hS hpositive hinvariant slow middle rat κ g hκ hfactor hslow hrat hmiddle hdiam
  refine ⟨U, hU, fun i j h => (hUcomplexity i j h).mono (by linarith), hUempty, err, herr, ?_⟩
  intro h
  have hρR : ρ ≤ Real.exp ((t + a₀) ^ a₀) * ρ := by
    nlinarith [Real.one_le_exp hrecpos]
  have hprod := mul_le_mul_of_nonneg_left
    (show ρ + η ≤ Real.exp ((t + a₀) ^ a₀) * ρ + η by linarith) (Real.exp_pos b).le
  calc
    _ ≤ Real.exp b * (ρ + η) + 6 * ρ + 3 / N := hmean h
    _ ≤ Real.exp b * (Real.exp ((t + a₀) ^ a₀) * ρ + η) + 6 * ρ + 3 / N := by linarith
    _ = Real.exp (b + (t + a₀) ^ a₀) * (K + 2) * ρ + 6 * ρ + 3 / N := by
      rw [Real.exp_add]
      dsimp [η]
      ring
    _ ≤ Real.exp cost * (K + 2) * ρ + 6 * ρ + 3 / N := by
      have hh := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hbothCost)
        (show 0 ≤ (K + 2) * ρ by positivity)
      nlinarith

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_controlled_refiltered_recovered_expansion (s r : ℕ) :
    ∃ A B : ℕ, 2 ≤ A ∧ 2 ≤ B ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {κ : Type*} [Fintype κ] {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (w : ∀ i, Fin (d i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j =
        Submodule.span ℚ ((D i).basis '' {b | j ≤ w i b}))
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v₀ : κ → (pi D).filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v₀) = W.toSubmodule) {p : ℝ},
      1 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i b, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight w) (pi_layer_span D w hF)).repr (v₀ i) b) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W)
          (s + 1) (finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = (pi D).filtration.gradedRefiltration W ∧
        E.lattice = (pi D).lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := ((pi D).filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            ((pi D).filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + A) ^ A) ∧
        ∃ n : ℕ, n ≤ finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + A) ^ A) ∧
            (nativeRefilteredTarget D a W E Q).GeometryComplexityLE ((p + A) ^ A) ∧
            RefilteredRecoveredExpansionSpec D a W E Q p q r (((p + A) ^ A + B) ^ B) := by
  obtain ⟨A, hA, hmodels⟩ := exists_controlled_refiltered_residue_expansion s r
  obtain ⟨B, hB, hrecover⟩ := exists_refiltered_recovered_expansion s r
  refine ⟨A, B, hA, hB, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ κ _ d D a w hF W v₀ hspan p hp hι hD hκ hv q hq hqp
  obtain ⟨P, hP, hPb, E, hEF, hEL, hE, n, hn, Q, hQF, hQL, hQ, htarget, hbase⟩ :=
    hmodels D a w hF W v₀ hspan hp hι hD hκ hv q hq hqp
  have hAℝ : (2 : ℝ) ≤ A := by exact_mod_cast hA
  have hpA : p ≤ (p + A) ^ A :=
    (le_power_budget (by linarith) (by omega : 1 ≤ A)).trans
      (pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ p + 2) (by linarith) A)
  refine ⟨E, hEF, hEL, hE, n, hn, Q, hQF, hQL, hQ, htarget, ?_⟩
  exact hrecover D a W E Q hp hpA (hι.trans hpA) (fun i => (hD i).mono (D i) hpA)
    hq (hqp.trans (Real.exp_le_exp.mpr hpA)) hP hPb hbase

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedSupportedSlicedResidue
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B h H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "weights" => FiniteProbabilityWeights.condition (principalTupleWeights B h H hH)
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)) hcell
local notation "law" => containedSupportedProgressionLaw B h L H step c hL hH hsubset q r hcell

theorem containedSupportedProgressionLaw_residue_support
    (y : PrincipalIntegerTuples B h α L) (hy : (law).weight y ≠ 0) :
    ∀ j a, ((y j a : ℤ) : ZMod q) =
      (if a = none then (c j : ZMod q) else 0) + (step j : ZMod q) * r j a := by
  apply (weights).fiberLaw_support (containedProgressionTupleMap B h L H step c hL hsubset)
    (fun y => ∀ j a, ((y j a : ℤ) : ZMod q) =
      (if a = none then (c j : ZMod q) else 0) + (step j : ZMod q) * r j a) _ y hy
  intro z hz j a
  have hpos := lt_of_le_of_ne ((weights).nonneg z) hz.symm
  have hmem := ((FiniteProbabilityWeights.condition_weight_pos_iff _ _ _ z).mp hpos).1
  have hr : principalResidueLabel q z = r := (Finset.mem_filter.mp hmem).2
  have hza : ((z j a : ℤ) : ZMod q) = r j a := congrFun (congrFun hr j) a
  have hcube := principalSupportedResidue_cube_support B h H hH q r hcell z hz j
  change ((containedProgressionCubeMap α (L j) (H j) (step j) (c j) (hL j) (hsubset j) (z j) a : ℤ) : ZMod q) = _
  rw [containedProgressionCubeMap_value _ _ _ _ _ _ _ _ hcube]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, apply_ite, Int.cast_zero, hza]

theorem containedSupportedProgressionLaw_residue_eq
    (y z : PrincipalIntegerTuples B h α L) (hy : (law).weight y ≠ 0) (hz : (law).weight z ≠ 0) :
    principalResidueLabel q y = principalResidueLabel q z := by
  funext j a
  exact (containedSupportedProgressionLaw_residue_support B h L H step c hL hH hsubset q r hcell y hy j a).trans
    (containedSupportedProgressionLaw_residue_support B h L H step c hL hH hsubset q r hcell z hz j a).symm

theorem containedSupportedProgressionAxisLaw_fiberLaw (P : D → Prop) [DecidablePred P] :
    (law).fiberLaw (principalAxisRestrict P) =
      containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P := by
  apply FiniteProbabilityWeights.toPMF_injective
  exact (FiniteProbabilityWeights.toPMF_fiberLaw (law) (principalAxisRestrict P)).trans
    (containedSupportedProgressionLaw_axis_marginal B h L H step c hL hH hsubset q r hcell P)

theorem containedSupportedProgressionAxisLaw_residue_support (P : D → Prop) [DecidablePred P]
    (u : PrincipalAxisTuples (α := α) P L)
    (hu : (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).weight u ≠ 0) :
    ∀ j a, ((u j a : ℤ) : ZMod q) =
      (if a = none then (c ⟨j.1.val, j.2⟩ : ZMod q) else 0) +
        (step ⟨j.1.val, j.2⟩ : ZMod q) * r ⟨j.1.val, j.2⟩ a := by
  rw [← containedSupportedProgressionAxisLaw_fiberLaw B h L H step c hL hH hsubset q r hcell P] at hu
  apply (law).fiberLaw_support (principalAxisRestrict P) _ _ u hu
  intro y hy j a
  exact containedSupportedProgressionLaw_residue_support B h L H step c hL hH hsubset q r hcell y hy ⟨j.1.val, j.2⟩ a

theorem containedSupportedProgressionAxisLaw_residue_eq (P : D → Prop) [DecidablePred P]
    (u v : PrincipalAxisTuples (α := α) P L)
    (hu : (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).weight u ≠ 0)
    (hv : (containedSupportedProgressionAxisLaw B h L H step c hL hH hsubset q r hcell P).weight v ≠ 0) :
    principalResidueLabel q u = principalResidueLabel q v := by
  funext j a
  exact (containedSupportedProgressionAxisLaw_residue_support B h L H step c hL hH hsubset q r hcell P u hu j a).trans
    (containedSupportedProgressionAxisLaw_residue_support B h L H step c hL hH hsubset q r hcell P v hv j a).symm

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem integerProgressionSupport_subset_iff_fin (L H step : ℕ) (start : ℤ) :
    integerProgressionSupport start (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ) ↔
      ∀ t : Fin H, 0 ≤ start + (step : ℤ) * t.val ∧
        start + (step : ℤ) * t.val < L := by
  constructor
  · intro hs t
    apply Finset.mem_Ico.mp
    apply hs
    rw [integerProgressionSupport, mem_translateSupport]
    apply Finset.mem_image.mpr
    refine ⟨(t.val : ℤ), Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast t.isLt⟩, ?_⟩
    change (step : ℤ) * t.val = _
    ring
  · intro hi z hz
    rw [integerProgressionSupport, mem_translateSupport] at hz
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hz
    have hv' := Finset.mem_Ico.mp hv
    let t : Fin H := ⟨v.toNat, by omega⟩
    have ht : (t.val : ℤ) = v := Int.toNat_of_nonneg hv'.1
    have hi' := hi t
    rw [ht] at hi'
    change (step : ℤ) * v = _ at he
    apply Finset.mem_Ico.mpr
    constructor <;> omega

theorem integerProgressionSupport_subset_of_fin (L H step : ℕ) (start : ℤ)
    (hinside : ∀ t : Fin H, 0 ≤ start + (step : ℤ) * t.val ∧
      start + (step : ℤ) * t.val < L) :
    integerProgressionSupport start (step : ℤ) H ⊆ Finset.Ico (0 : ℤ) (L : ℤ) :=
  (integerProgressionSupport_subset_iff_fin L H step start).mpr hinside

private def finIntegerIntervalEquiv (L : ℕ) :
    Fin L ≃ ↥(Finset.Ico (0 : ℤ) (L : ℤ)) where
  toFun t := ⟨t.val, Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast t.isLt⟩⟩
  invFun z := ⟨z.val.toNat, by have hz := Finset.mem_Ico.mp z.property; omega⟩
  left_inv t := by apply Fin.ext; simp
  right_inv z := by
    apply Subtype.ext
    change (z.val.toNat : ℤ) = z.val
    exact Int.toNat_of_nonneg (Finset.mem_Ico.mp z.property).1

def zeroScalarFinPoint (L : ℕ) (t : Fin L) : IntegerScalarCubeBox Empty L :=
  fun _ => ⟨t.val, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast t.isLt⟩⟩

private theorem zeroScalar_fin_mean (L : ℕ) (hL : 0 < L)
    (f : IntegerScalarCubeBox Empty L → ℝ) :
    (integerScalarCubeWeights Empty L hL).mean f = 𝔼 t : Fin L, f (zeroScalarFinPoint L t) := by
  rw [integerScalarCubeWeights_mean]
  apply Fintype.expect_equiv
    ((zeroScalarCubeIntervalEquiv Empty L).trans (finIntegerIntervalEquiv L).symm)
  intro x
  congr 1
  funext a
  apply Subtype.ext
  cases a with
  | none =>
    have hx := ((mem_integerScalarCubeSet L x.val).mp x.property) ∅
    simp only [integerScalarCubeValue, Finset.sum_empty, add_zero] at hx
    exact (Int.toNat_of_nonneg hx.1).symm
  | some a => exact isEmptyElim a

theorem zeroScalar_fin_complexMean (L : ℕ) (hL : 0 < L)
    (f : IntegerScalarCubeBox Empty L → ℂ) :
    (integerScalarCubeWeights Empty L hL).complexMean f =
      𝔼 t : Fin L, f (zeroScalarFinPoint L t) := by
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  rw [← FiniteProbabilityWeights.uniform_complexMean]
  apply Complex.ext
  · simpa only [FiniteProbabilityWeights.complexMean_re, FiniteProbabilityWeights.uniform_mean]
      using zeroScalar_fin_mean L hL (fun z => (f z).re)
  · simpa only [FiniteProbabilityWeights.complexMean_im, FiniteProbabilityWeights.uniform_mean]
      using zeroScalar_fin_mean L hL (fun z => (f z).im)

theorem integerScalarCubeWeights_pi_fin_complexMean
    {X : Type*} [Fintype X] [DecidableEq X]
    (H : X → ℕ) (hH : ∀ i, 0 < H i)
    (f : (∀ i, IntegerScalarCubeBox Empty (H i)) → ℂ) :
    (FiniteProbabilityWeights.pi (fun i => integerScalarCubeWeights Empty (H i) (hH i))).complexMean f =
      𝔼 t : (∀ i, Fin (H i)), f (fun i => zeroScalarFinPoint (H i) (t i)) := by
  let : ∀ i, Nonempty (Fin (H i)) := fun i => ⟨⟨0, hH i⟩⟩
  have htransport := FiniteProbabilityWeights.complexMean_pi_transport_fintype
    (fun i => integerScalarCubeWeights Empty (H i) (hH i))
    (fun i => FiniteProbabilityWeights.uniform (Fin (H i)))
    (fun _ x => x) (fun i => zeroScalarFinPoint (H i))
    (fun i g => (zeroScalar_fin_complexMean (H i) (hH i) g).trans
      (FiniteProbabilityWeights.uniform_complexMean _).symm) f
  exact htransport.trans (FiniteProbabilityWeights.pi_uniform_complexMean _)

variable {D : Type*} [Fintype D] [DecidableEq D]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] (h : D → ℕ)
variable (H : PrincipalTupleIndex B h → ℕ) (hH : ∀ j, 0 < H j)

def principalFinTuplePoint (t : ∀ j, Fin (H j)) : PrincipalIntegerTuples B h Empty H :=
  fun j => zeroScalarFinPoint (H j) (t j)

theorem principalTupleWeights_fin_complexMean (f : PrincipalIntegerTuples B h Empty H → ℂ) :
    (principalTupleWeights (α := Empty) B h H hH).complexMean f =
      𝔼 t : (∀ j, Fin (H j)), f (principalFinTuplePoint B h H t) := by
  exact integerScalarCubeWeights_pi_fin_complexMean H hH f

theorem principalTupleWeights_fin_mean (f : PrincipalIntegerTuples B h Empty H → ℝ) :
    (principalTupleWeights (α := Empty) B h H hH).mean f =
      𝔼 t : (∀ j, Fin (H j)), f (principalFinTuplePoint B h H t) := by
  let : ∀ j, Nonempty (Fin (H j)) := fun j => ⟨⟨0, hH j⟩⟩
  have he := congrArg Complex.re (principalTupleWeights_fin_complexMean B h H hH (fun z => (f z : ℂ)))
  rw [← FiniteProbabilityWeights.uniform_complexMean] at he
  simpa only [FiniteProbabilityWeights.complexMean_re, Complex.ofReal_re,
    FiniteProbabilityWeights.uniform_mean] using he

def principalFinResidueLabel (q : ℕ) (t : ∀ j, Fin (H j)) :
    PrincipalTupleIndex B h → Option Empty → ZMod q := fun j _ => ((t j).val : ZMod q)

noncomputable def principalFinResidueCell (q : ℕ)
    (r : PrincipalTupleIndex B h → Option Empty → ZMod q) : Finset (∀ j, Fin (H j)) :=
  Finset.univ.filter (fun t => principalFinResidueLabel B h H q t = r)

omit [Fintype D] [DecidableEq D] [∀ index, Fintype (B index)]
  [∀ index, DecidableEq (B index)] in
theorem principalFinTuplePoint_residue [Fintype D] [DecidableEq D]
    [∀ index, Fintype (B index)] [∀ index, DecidableEq (B index)]
    (q : ℕ) (t : ∀ j, Fin (H j)) :
    principalResidueLabel q (principalFinTuplePoint B h H t) = principalFinResidueLabel B h H q t := by
  funext j a
  simp only [principalResidueLabel, principalFinTuplePoint, zeroScalarFinPoint,
    principalFinResidueLabel, Int.cast_natCast]

theorem principalFinResidueCell_mass (q : ℕ)
    (r : PrincipalTupleIndex B h → Option Empty → ZMod q) :
    letI : Nonempty (∀ j, Fin (H j)) := ⟨fun j => ⟨0, hH j⟩⟩
    (FiniteProbabilityWeights.uniform (∀ j, Fin (H j))).mass (principalFinResidueCell B h H q r) =
      (principalTupleWeights (α := Empty) B h H hH).mass
        (Finset.univ.filter (fun y => principalResidueLabel q y = r)) := by
  let : Nonempty (∀ j, Fin (H j)) := ⟨fun j => ⟨0, hH j⟩⟩
  rw [← FiniteProbabilityWeights.mean_indicator, ← FiniteProbabilityWeights.mean_indicator,
    FiniteProbabilityWeights.uniform_mean, principalTupleWeights_fin_mean]
  simp only [principalFinResidueCell, Finset.mem_filter, Finset.mem_univ, true_and,
    principalFinTuplePoint_residue]

variable (L step : PrincipalTupleIndex B h → ℕ) (start : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j)
variable (hinside : ∀ j (t : Fin (H j)),
  0 ≤ start j + (step j : ℤ) * t.val ∧ start j + (step j : ℤ) * t.val < L j)
variable (hsubset : ∀ j, integerProgressionSupport (start j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))

omit [Fintype D] [DecidableEq D] [∀ index, Fintype (B index)]
  [∀ index, DecidableEq (B index)] in
theorem containedProgressionTupleMap_finPoint [Fintype D] [DecidableEq D]
    [∀ index, Fintype (B index)] [∀ index, DecidableEq (B index)]
    (t : ∀ j, Fin (H j)) :
    containedProgressionTupleMap B h L H step start hL hsubset (principalFinTuplePoint B h H t) =
      principalAffineIntervalPoint B h L H step start hinside t := by
  funext j a
  apply Subtype.ext
  have hc : IntegerScalarCube (H j) (fun a => (principalFinTuplePoint B h H t j a : ℤ)) := by
    intro row
    have he : row = ∅ := Subsingleton.elim _ _
    simp only [he, integerScalarCubeValue, Finset.sum_empty, add_zero,
      principalFinTuplePoint, zeroScalarFinPoint]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast (t j).isLt⟩
  rw [containedProgressionTupleMap,
    containedProgressionCubeMap_value Empty _ _ _ _ _ _ _ hc]
  cases a with
  | none => rfl
  | some a => exact isEmptyElim a

theorem principalAffineIntervalLaw_eq_contained :
    principalAffineIntervalLaw B h L H step start hinside hH =
      (principalTupleWeights (α := Empty) B h H hH).fiberLaw
        (containedProgressionTupleMap B h L H step start hL hsubset) := by
  have he (f : PrincipalIntegerTuples B h Empty L → ℝ) :
      (principalAffineIntervalLaw B h L H step start hinside hH).mean f =
        ((principalTupleWeights (α := Empty) B h H hH).fiberLaw
          (containedProgressionTupleMap B h L H step start hL hsubset)).mean f := by
    rw [principalAffineIntervalLaw_mean, FiniteProbabilityWeights.fiberLaw_mean,
      principalTupleWeights_fin_mean]
    apply Finset.expect_congr rfl
    intro t _
    rw [containedProgressionTupleMap_finPoint B h H L step start hL hinside hsubset]
  apply FiniteProbabilityWeights.toPMF_injective
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [FiniteProbabilityWeights.toPMF_toReal, FiniteProbabilityWeights.toPMF_toReal]
  simpa [FiniteProbabilityWeights.mean] using he (fun y => if y = z then 1 else 0)

theorem containedSupportedProgressionLaw_fin_condition_mean
    (q : ℕ) (r : PrincipalTupleIndex B h → Option Empty → ZMod q)
    (hcell : 0 < (principalTupleWeights (α := Empty) B h H hH).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (f : PrincipalIntegerTuples B h Empty L → ℝ) :
    letI : Nonempty (∀ j, Fin (H j)) := ⟨fun j => ⟨0, hH j⟩⟩
    (containedSupportedProgressionLaw B h L H step start hL hH hsubset q r hcell).mean f =
      ((FiniteProbabilityWeights.uniform (∀ j, Fin (H j))).condition
        (principalFinResidueCell B h H q r)
        (by rw [principalFinResidueCell_mass B h H hH]; exact hcell)).mean
          (fun t => f (principalAffineIntervalPoint B h L H step start hinside t)) := by
  let : Nonempty (∀ j, Fin (H j)) := ⟨fun j => ⟨0, hH j⟩⟩
  rw [containedSupportedProgressionLaw, FiniteProbabilityWeights.fiberLaw_mean,
    FiniteProbabilityWeights.condition_mean, FiniteProbabilityWeights.condition_mean,
    principalFinResidueCell_mass B h H hH, principalTupleWeights_fin_mean,
    FiniteProbabilityWeights.uniform_mean]
  congr 1
  apply Finset.expect_congr rfl
  intro t _
  simp only [principalFinResidueCell, Finset.mem_filter, Finset.mem_univ, true_and,
    principalFinTuplePoint_residue,
    containedProgressionTupleMap_finPoint B h H L step start hL hinside hsubset]

theorem containedSupportedProgressionLaw_fin_condition_complexMean
    (q : ℕ) (r : PrincipalTupleIndex B h → Option Empty → ZMod q)
    (hcell : 0 < (principalTupleWeights (α := Empty) B h H hH).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
    (f : PrincipalIntegerTuples B h Empty L → ℂ) :
    letI : Nonempty (∀ j, Fin (H j)) := ⟨fun j => ⟨0, hH j⟩⟩
    (containedSupportedProgressionLaw B h L H step start hL hH hsubset q r hcell).complexMean f =
      ((FiniteProbabilityWeights.uniform (∀ j, Fin (H j))).condition
        (principalFinResidueCell B h H q r)
        (by rw [principalFinResidueCell_mass B h H hH]; exact hcell)).complexMean
          (fun t => f (principalAffineIntervalPoint B h L H step start hinside t)) := by
  let : Nonempty (∀ j, Fin (H j)) := ⟨fun j => ⟨0, hH j⟩⟩
  apply Complex.ext
  · simpa only [FiniteProbabilityWeights.complexMean_re] using
      containedSupportedProgressionLaw_fin_condition_mean B h H hH L step start hL hinside hsubset
        q r hcell (fun z => (f z).re)
  · simpa only [FiniteProbabilityWeights.complexMean_im] using
      containedSupportedProgressionLaw_fin_condition_mean B h H hH L step start hL hinside hsubset
        q r hcell (fun z => (f z).im)

theorem containedSupportedProgressionLaw_eq_fin_condition
    (q : ℕ) (r : PrincipalTupleIndex B h → Option Empty → ZMod q)
    (hcell : 0 < (principalTupleWeights (α := Empty) B h H hH).mass
      (Finset.univ.filter (fun y => principalResidueLabel q y = r))) :
    letI : Nonempty (∀ j, Fin (H j)) := ⟨fun j => ⟨0, hH j⟩⟩
    containedSupportedProgressionLaw B h L H step start hL hH hsubset q r hcell =
      ((FiniteProbabilityWeights.uniform (∀ j, Fin (H j))).condition
        (principalFinResidueCell B h H q r)
        (by rw [principalFinResidueCell_mass B h H hH]; exact hcell)).finitePushforward
          (principalAffineIntervalPoint B h L H step start hinside) := by
  let : Nonempty (∀ j, Fin (H j)) := ⟨fun j => ⟨0, hH j⟩⟩
  apply FiniteProbabilityWeights.toPMF_injective
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [FiniteProbabilityWeights.toPMF_toReal, FiniteProbabilityWeights.toPMF_toReal]
  have hm := containedSupportedProgressionLaw_fin_condition_mean
    B h H hH L step start hL hinside hsubset q r hcell (fun y => if y = z then 1 else 0)
  simp only [FiniteProbabilityWeights.mean, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hm
  rw [hm]
  unfold FiniteProbabilityWeights.finitePushforward
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : principalAffineIntervalPoint B h L H step start hinside t = z <;> simp [ht]

theorem principalAffineIntervalPoint_residue (q : ℕ) (t : ∀ j, Fin (H j))
    (r : PrincipalTupleIndex B h → Option Empty → ZMod q)
    (ht : t ∈ principalFinResidueCell B h H q r) :
    ∀ j a, ((principalAffineIntervalPoint B h L H step start hinside t j a : ℤ) : ZMod q) =
      (start j : ZMod q) + (step j : ZMod q) * r j a := by
  have hr := (Finset.mem_filter.mp ht).2
  intro j a
  have hj := congrFun (congrFun hr j) a
  simp only [principalFinResidueLabel] at hj
  simp only [principalAffineIntervalPoint_value, Int.cast_add, Int.cast_mul, Int.cast_natCast, hj]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] [DecidableEq D]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (start : PrincipalTupleIndex B h → ℤ)
variable (hinside : ∀ j (t : Fin (H j)),
  0 ≤ start j + (step j : ℤ) * t.val ∧ start j + (step j : ℤ) * t.val < L j)
variable (hH : ∀ j, 0 < H j) (P : D → Prop)

theorem principalAffineIntervalLaw_partition_complexMean
    (f : PrincipalIntegerTuples B h Empty L → ℂ) :
    (principalAffineIntervalLaw B h L H step start hinside hH).complexMean f =
      (principalAffineIntervalLaw (fun d : {d // P d} => B d.val) (fun d => h d.val)
        (principalAxisLength P L) (principalAxisLength P H) (principalAxisLength P step)
        (fun j => start ⟨j.1.val, j.2⟩) (fun j t => hinside ⟨j.1.val, j.2⟩ t)
        (fun j => hH ⟨j.1.val, j.2⟩)).complexMean (fun u =>
      (principalAffineIntervalLaw (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
        (principalAxisLength (fun d => ¬P d) L) (principalAxisLength (fun d => ¬P d) H)
        (principalAxisLength (fun d => ¬P d) step)
        (fun j => start ⟨j.1.val, j.2⟩) (fun j t => hinside ⟨j.1.val, j.2⟩ t)
        (fun j => hH ⟨j.1.val, j.2⟩)).complexMean (fun v => f (principalAxisJoin P u v))) := by
  have hL (j : PrincipalTupleIndex B h) : 0 < L j := by
    have hi := hinside j ⟨0, hH j⟩
    omega
  have hsubset (j : PrincipalTupleIndex B h) :
      integerProgressionSupport (start j) (step j : ℤ) (H j) ⊆
        Finset.Ico (0 : ℤ) (L j : ℤ) :=
    integerProgressionSupport_subset_of_fin _ _ _ _ (hinside j)
  rw [principalAffineIntervalLaw_eq_contained B h H hH L step start hL hinside hsubset,
    FiniteProbabilityWeights.fiberLaw_complexMean,
    principalTupleWeights_partition P H hH]
  rw [principalAffineIntervalLaw_eq_contained
    (fun d : {d // P d} => B d.val) (fun d => h d.val)
    (principalAxisLength P H) (fun j => hH ⟨j.1.val, j.2⟩)
    (principalAxisLength P L) (principalAxisLength P step) (fun j => start ⟨j.1.val, j.2⟩)
    (fun j => hL ⟨j.1.val, j.2⟩) (fun j t => hinside ⟨j.1.val, j.2⟩ t)
    (fun j => hsubset ⟨j.1.val, j.2⟩),
    FiniteProbabilityWeights.fiberLaw_complexMean]
  apply congrArg _
  funext u
  rw [principalAffineIntervalLaw_eq_contained
    (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
    (principalAxisLength (fun d => ¬P d) H) (fun j => hH ⟨j.1.val, j.2⟩)
    (principalAxisLength (fun d => ¬P d) L) (principalAxisLength (fun d => ¬P d) step)
    (fun j => start ⟨j.1.val, j.2⟩)
    (fun j => hL ⟨j.1.val, j.2⟩) (fun j t => hinside ⟨j.1.val, j.2⟩ t)
    (fun j => hsubset ⟨j.1.val, j.2⟩),
    FiniteProbabilityWeights.fiberLaw_complexMean]
  apply congrArg _
  funext v
  rw [containedProgressionTupleMap_axisJoin]

theorem principalAffineIntervalAxisLaw_complexMean_restricted
    (f : PrincipalAxisTuples (α := Empty) P L → ℂ) :
    (principalAffineIntervalAxisLaw B h L H step start hinside hH P).complexMean f =
      (principalAffineIntervalLaw (fun d : {d // P d} => B d.val) (fun d => h d.val)
        (principalAxisLength P L) (principalAxisLength P H) (principalAxisLength P step)
        (fun j => start ⟨j.1.val, j.2⟩) (fun j t => hinside ⟨j.1.val, j.2⟩ t)
        (fun j => hH ⟨j.1.val, j.2⟩)).complexMean f := by
  rw [principalAffineIntervalAxisLaw, FiniteProbabilityWeights.complexMean_finitePushforward,
    principalAffineIntervalLaw_partition_complexMean B h L H step start hinside hH P]
  simp only [principalAxisRestrict_join_left, FiniteProbabilityWeights.complexMean_const]

theorem principalAffineIntervalAxisLaw_eq_restricted :
    principalAffineIntervalAxisLaw B h L H step start hinside hH P =
      principalAffineIntervalLaw (fun d : {d // P d} => B d.val) (fun d => h d.val)
        (principalAxisLength P L) (principalAxisLength P H) (principalAxisLength P step)
        (fun j => start ⟨j.1.val, j.2⟩) (fun j t => hinside ⟨j.1.val, j.2⟩ t)
        (fun j => hH ⟨j.1.val, j.2⟩) := by
  apply FiniteProbabilityWeights.toPMF_injective
  ext z
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [FiniteProbabilityWeights.toPMF_toReal, FiniteProbabilityWeights.toPMF_toReal]
  have he := congrArg Complex.re
    (principalAffineIntervalAxisLaw_complexMean_restricted B h L H step start hinside hH P
      (fun y => if y = z then 1 else 0))
  simpa [FiniteProbabilityWeights.complexMean] using he

theorem principalAffineIntervalLaw_axis_complexMean
    (f : PrincipalIntegerTuples B h Empty L → ℂ) :
    (principalAffineIntervalLaw B h L H step start hinside hH).complexMean f =
      (principalAffineIntervalAxisLaw B h L H step start hinside hH P).complexMean (fun u =>
      (principalAffineIntervalLaw (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
        (principalAxisLength (fun d => ¬P d) L) (principalAxisLength (fun d => ¬P d) H)
        (principalAxisLength (fun d => ¬P d) step)
        (fun j => start ⟨j.1.val, j.2⟩) (fun j t => hinside ⟨j.1.val, j.2⟩ t)
        (fun j => hH ⟨j.1.val, j.2⟩)).complexMean (fun v => f (principalAxisJoin P u v))) := by
  rw [principalAffineIntervalAxisLaw_eq_restricted]
  exact principalAffineIntervalLaw_partition_complexMean B h L H step start hinside hH P f

theorem principalAffineIntervalLaw_axis_contained_complexMean
    (hL : ∀ j : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val),
      0 < principalAxisLength (fun d => ¬P d) L j)
    (hsubset : ∀ j : PrincipalTupleIndex (fun d : {d // ¬P d} => B d.val) (fun d => h d.val),
      integerProgressionSupport (start ⟨j.1.val, j.2⟩)
        (principalAxisLength (fun d => ¬P d) step j : ℤ)
        (principalAxisLength (fun d => ¬P d) H j) ⊆
      Finset.Ico (0 : ℤ) (principalAxisLength (fun d => ¬P d) L j : ℤ))
    (f : PrincipalIntegerTuples B h Empty L → ℂ) :
    (principalAffineIntervalLaw B h L H step start hinside hH).complexMean f =
      (principalAffineIntervalAxisLaw B h L H step start hinside hH P).complexMean (fun u =>
      (principalTupleWeights (α := Empty) (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
        (principalAxisLength (fun d => ¬P d) H) (fun j => hH ⟨j.1.val, j.2⟩)).complexMean
        (fun v => f (principalAxisJoin P u
          (containedProgressionTupleMap (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
            (principalAxisLength (fun d => ¬P d) L) (principalAxisLength (fun d => ¬P d) H)
            (principalAxisLength (fun d => ¬P d) step) (fun j => start ⟨j.1.val, j.2⟩)
            hL hsubset v)))) := by
  rw [principalAffineIntervalLaw_axis_complexMean B h L H step start hinside hH P]
  apply congrArg _
  funext u
  rw [principalAffineIntervalLaw_eq_contained
    (fun d : {d // ¬P d} => B d.val) (fun d => h d.val)
    (principalAxisLength (fun d => ¬P d) H) (fun j => hH ⟨j.1.val, j.2⟩)
    (principalAxisLength (fun d => ¬P d) L) (principalAxisLength (fun d => ¬P d) step)
    (fun j => start ⟨j.1.val, j.2⟩) hL (fun j t => hinside ⟨j.1.val, j.2⟩ t) hsubset,
    FiniteProbabilityWeights.fiberLaw_complexMean]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (M : ℕ) (hM : 0 < M)
variable (r : PrincipalTupleIndex
  (fun a : {a // ¬allocatedGridAxis (I := I) U b S.value a} => B a.val)
  (fun a => layerSamplerDegree I n a.val) → Option α → ZMod M)
variable (hsize : ∀ d, (Fintype.card α + 1) * M ≤
  principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
    (allocatedPrincipalSides B U b S) d)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedLongResidueWeights_support_label
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv : (allocatedLongResidueWeights B U b S M hM r hsize).weight v ≠ 0) :
    principalResidueLabel M v = r := by
  have h := principalResidueWeights_support (fun a : {a // ¬grid a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) lengths
    (fun j => allocatedPrincipalSides_pos B U b S ⟨j.1.val, j.2⟩) M hM r hsize v hv
  funext j i
  exact congrFun h ⟨j.1, j.2.1, j.2.2, i⟩

include hM hsize in
theorem exists_allocatedLongResidueReference :
    ∃ v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides, principalResidueLabel M v = r := by
  obtain ⟨v, hv, _⟩ := principalResidue_positive_witness (fun a : {a // ¬grid a} => B a.val)
    (fun a => layerSamplerDegree I n a.val) lengths
    (fun j => allocatedPrincipalSides_pos B U b S ⟨j.1.val, j.2⟩) M hM hsize r
  exact ⟨v, hv⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))

omit [Fintype α] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
  [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedNonkernelJetMatrix_residue_of_label
    (v w : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S)) (M : ℕ)
    (hlabel : principalResidueLabel M v = principalResidueLabel M w) (j : Fin m) :
    integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) M =
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j w) M :=
  integerMappedJetMatrix_residue (allocatedNonkernelExponent B j)
    (partitionedPrincipalInput (allocatedGridAxis (I := I) U b S.value) (fun g a => (g, a)))
    (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
    (rows j) (principalTupleIntegers v) (principalTupleIntegers w) M
    (congrArg principalTupleResidues hlabel)

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedLongResidueWeights_reference_matrix
    (M : ℕ) (hM : 0 < M)
    (label : PrincipalTupleIndex (fun a : {a // ¬(allocatedGridAxis (I := I) U b S.value) a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod M)
    (hsize : ∀ t, (Fintype.card α+1)*M ≤ (principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S)) t)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
    (hv₀ : principalResidueLabel M v₀ = label)
    (period : ℕ) (hdiv : period ∣ M)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod period))
    (hr : ∀ v, (allocatedLongResidueWeights B U b S M hM label hsize).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) period = residue j) :
    ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) period = residue j := by
  classical
  let p := allocatedLongResidueWeights B U b S M hM label hsize
  have hex : ∃ v, p.weight v ≠ 0 := by
    by_contra! h
    have ht := p.total
    simp only [h, Finset.sum_const_zero] at ht
    exact zero_ne_one ht
  obtain ⟨v, hv⟩ := hex
  have hl := (allocatedLongResidueWeights_support_label B U b S M hM label hsize v hv).trans hv₀.symm
  intro j
  have he := integerResidueMatrix_reduce _ _ hdiv
    (allocatedNonkernelJetMatrix_residue_of_label B U b S x rows u v v₀ M hl j)
  exact he.symm.trans (hr v hv j)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
variable (u u₀ : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (v v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} (rows : ∀ j, O j → Finset α) (q : ℕ)
variable (hu : principalResidueLabel q u = principalResidueLabel q u₀)
variable (hv : principalResidueLabel q v = principalResidueLabel q v₀)

include hu hv

theorem allocatedNonkernelJetMatrix_residue_both (j : Fin m) :
    integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) q =
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u₀ rows j v₀) q := by
  apply integerMappedJetMatrix_residue_both
  · funext z
    cases z with
    | inl z => rfl
    | inr z => exact congrFun (congrArg principalTupleResidues hu) z
  · exact congrArg principalTupleResidues hv

theorem allocatedPartitionedJetMatrix_residue_both (j : Fin m) :
    integerResidueMatrix (allocatedPartitionedJetMatrix B U b S x u v rows j) q =
      integerResidueMatrix (allocatedPartitionedJetMatrix B U b S x u₀ v₀ rows j) q := by
  apply integerMappedJetMatrix_residue_both
  · funext z
    cases z with
    | inl z => rfl
    | inr z => exact congrFun (congrArg principalTupleResidues hu) z
  · exact congrArg principalTupleResidues hv

variable [∀ j, Fintype (O j)]

theorem allocatedPartitionedJetMatrix_image_eq_of_residue_both
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range) (j : Fin m) :
    (allocatedPartitionedJetMatrix B U b S x u v rows j).mulVecLin.range =
      (allocatedPartitionedJetMatrix B U b S x u₀ v₀ rows j).mulVecLin.range := by
  apply integerMatrixImage_eq_of_residueMatrix _ _ q
  · exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u v rows j)
  · exact (hperiod j).trans (allocatedPartitionedJetMatrix_kernel_range_le B U b S x u₀ v₀ rows j)
  · exact allocatedPartitionedJetMatrix_residue_both B U b S x u u₀ v v₀ rows q hu hv j

theorem allocatedPhysicalDeckJet_law_eq_of_residue_both
    (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (d : ℕ) [NeZero d] :
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
      (coefficientDeckJetMap (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) rows d) =
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
      (coefficientDeckJetMap (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u₀ v₀))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u₀ v₀)) rows d) := by
  have hr (j : Fin m) :
      (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) (j.val + 1) (rows j)).mulVecLin.range =
      (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u₀ v₀))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u₀ v₀)) (j.val + 1) (rows j)).mulVecLin.range := by
    rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j,
      ← allocatedPartitionedJetMatrix_eq_physical B U b S x u₀ v₀ rows j]
    exact allocatedPartitionedJetMatrix_image_eq_of_residue_both B U b S x u u₀ v v₀ rows q hu hv hperiod j
  exact uniformPMF_map_hom_eq_of_range_eq _ _
    (coefficientDeckJetMap_range_eq_of_integer_range_eq
      (α := α) (K := LayerSamplerVariables G I n B) (O := O) (B := Q) _ _ rows _ _ hr d)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
local notation "grid" => allocatedGridAxis (I := I) U b S.value
local notation "sides" => allocatedPrincipalSides B U b S
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) ((allocatedPrincipalSides B U b S) j : ℤ))
variable (q : ℕ) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) sides H step c
  (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid
local notation "longLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) sides H step c
  (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell (fun a => ¬grid a)
variable (u u₀ : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value) (allocatedPrincipalSides B U b S))
variable (hu : ((containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell (allocatedGridAxis (I := I) U b S.value))).weight u ≠ 0) (hu₀ : ((containedSupportedProgressionAxisLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S) H step c (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell (allocatedGridAxis (I := I) U b S.value))).weight u₀ ≠ 0)
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬(allocatedGridAxis (I := I) U b S.value) a) (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} (rows : ∀ j, O j → Finset α)

include hu hu₀

theorem allocatedSupportedSlicedNonkernel_residue_constant (j : Fin m) :
    integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) q =
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u₀ rows j v₀) q := by
  have hlabel := containedSupportedProgressionAxisLaw_residue_eq B (layerSamplerDegree I n) sides H step c
    (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid u u₀ hu hu₀
  exact allocatedNonkernelJetMatrix_residue_both B U b S x u u₀ v₀ v₀ rows q hlabel rfl j

variable [∀ j, Fintype (O j)]

theorem allocatedSupportedSlicedDeck_law_constant
    (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
    (hperiod : ∀ j, integerScalarLattice (O j) (q : ℤ) ≤
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
    (d : ℕ) [NeZero d] :
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
      (coefficientDeckJetMap (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v₀))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v₀)) rows d) =
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)).map
      (coefficientDeckJetMap (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u₀ v₀))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u₀ v₀)) rows d) := by
  have hlabel := containedSupportedProgressionAxisLaw_residue_eq B (layerSamplerDegree I n) sides H step c
    (allocatedPrincipalSides_pos B U b S) hH hsubset q r hcell grid u u₀ hu hu₀
  exact allocatedPhysicalDeckJet_law_eq_of_residue_both B U b S x u u₀ v₀ v₀ rows q hlabel rfl Q hperiod d

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedRefinedKernelComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedGoodKernel_refined_principal_comparison {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P e ε : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (hε : 0 < ε)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value) :
    let C : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
    let W : ℝ := layerKernelIndexBound m M
    ∃ (modulus : ℕ) (_hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (refined : ℕ) (hRefined : 0 < refined), modulus ∣ refined →
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined)
        (hsize : ∀ d, (Fintype.card α+1)*refined ≤ lengths d),
      (∀ d, scalarCubeGridBoundaryConstant α * ((refined : ℝ)/lengths d) <
        volume.real (scalarCubeDomain α)) →
      ∃ residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus),
        (∀ v, (allocatedLongResidueWeights B U basis S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j) ∧
        ∀ z : AllocatedLongJetRows B U basis S O,
        |(allocatedLongResidueWeights B U basis S refined hRefined r hsize).mean
            (fun v => (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) *
              allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
          (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
            (∫ y, (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a))
              ∂jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))| ≤
          Fintype.card {a // ¬grid a} * ε * (1+W*C+ε)^Fintype.card {a // ¬grid a} +
            W^Fintype.card {a // ¬grid a} * jointTupleQuadratureError (α := α)
              (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
              (Fintype.card {a // ¬grid a}) C C lengths refined := by
  dsimp only
  obtain ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, herr⟩ :=
    allocatedGoodKernel_replacement B U basis hR hσ S x rows hM selection hx hq hinj hrows hσ1
      hP he hε hMP hRP hRi hσi hcount hεe hlarge
  refine ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, ?_⟩
  intro refined hRefined hdiv u r hsize hsmall
  let residue := fun j => integerResidueMatrix
    (integerMappedJetMatrix (allocatedNonkernelExponent B j)
      (partitionedPrincipalInput grid (fun g a => (g, a)))
      (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
      (rows j) (principalResidueLift refined r)) modulus
  have hr : ∀ v, (allocatedLongResidueWeights B U basis S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j := by
    intro v hv j
    apply integerResidueMatrix_reduce _ _ hdiv
    exact allocatedLongResidueWeights_matrix B U basis S refined hRefined r hsize x u rows
      (principalResidueLift refined r) (principalResidueLift_spec refined r) j v hv
  have herror := herr u (allocatedLongResidueWeights B U basis S refined hRefined r hsize) residue hr
  obtain ⟨hC, hcap, hLip⟩ := allocatedLongJetTarget_exp_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1
  have hW : (1 : ℝ) ≤ layerKernelIndexBound m M := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < layerKernelIndexBound m M from pow_pos hM _)
  refine ⟨residue, hr, ?_⟩
  intro z
  exact allocatedLongJet_refined_principal_comparison B U basis hR hσ S refined hRefined r hsize x u rows s hA hσ1
    modulus residue hsmall _ _ hC hW hε.le hcap hLip
    (fun j i hj => (herror j i hj).1) (fun v hv j i hj z => (herror j i hj).2 v hv z) z

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedRefinedLengthBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def maskedJointTupleLog (a N : ℕ) (w q : ℝ) : ℝ :=
  N*(w+q)+scalarCubeGridRatioLog a+N+q+1

theorem maskedJointTupleLog_nonneg (a N : ℕ) {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) :
    0 ≤ maskedJointTupleLog a N w q := by
  have hr := scalarCubeGridRatioLog_nonneg a
  unfold maskedJointTupleLog
  positivity

theorem maskedJointTupleBudget_le_exp (α : Type*) [Fintype α] [DecidableEq α]
    (N : ℕ) {W C w q : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hWw : W ≤ Real.exp w) (hCq : C ≤ Real.exp q) :
    maskedJointTupleBudget α N W C ≤ Real.exp (maskedJointTupleLog (Fintype.card α) N w q) := by
  have hNC : (N : ℝ)*C ≤ Real.exp ((N : ℝ)+q) := by
    rw [Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (N : ℝ)]) hCq hC (Real.exp_pos _).le
  have hsum : 2*scalarCubeGridBoundaryConstant α / MeasureTheory.volume.real (scalarCubeDomain α) + N*C ≤
      Real.exp (scalarCubeGridRatioLog (Fintype.card α)+((N : ℝ)+q)+1) := by
    calc
      _ ≤ 2*scalarCubeGridBoundaryConstant α / MeasureTheory.volume.real (scalarCubeDomain α) +
          Real.exp ((N : ℝ)+q) := by linarith
      _ ≤ _ := kernelTupleAllowance_le_exp α (show 0 ≤ (N : ℝ)+q by positivity)
  have hp : (W*C)^N ≤ Real.exp (N*(w+q)) := by
    rw [Real.exp_nat_mul, Real.exp_add]
    exact pow_le_pow_left₀ (mul_nonneg hW hC)
      (mul_le_mul hWw hCq hC (Real.exp_pos _).le) N
  have hB := (scalarCubeGridBoundaryConstant_pos α).le
  have hV := (scalarCubeDomain_volumeReal_pos α).le
  unfold maskedJointTupleBudget
  calc
    _ ≤ Real.exp (N*(w+q)) *
        Real.exp (scalarCubeGridRatioLog (Fintype.card α)+((N : ℝ)+q)+1) :=
      mul_le_mul hp hsum (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold maskedJointTupleLog; ring

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedJointLengthLog (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P E : ℝ) : ℝ :=
  max (allocatedKernelReplacementLog (G := G) B α O P (allocatedJointAccuracyLog (G := G) B α O P E))
    (scalarTupleToleranceLog (Fintype.card α) (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)))
      ((m+1 : ℕ)*P)
      (maskedJointTupleLog (Fintype.card α) (Fintype.card (LayerSamplerAxis I n))
        ((m*2^(m+1) : ℕ)*P) (allocatedDensityLog (G := G) B α O P)) (E+2))

theorem allocatedJointLengthLog_spec (α : Type*) [Fintype α] [DecidableEq α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P E η : ℝ} {M L : ℕ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hMP : (M : ℝ) ≤ Real.exp P)
    (hη : 0 < η) (hηE : η⁻¹ ≤ Real.exp E)
    (hL : Real.exp (allocatedJointLengthLog (G := G) B α O P E) ≤ L) :
    Real.exp (allocatedKernelReplacementLog (G := G) B α O P
      (allocatedJointAccuracyLog (G := G) B α O P E)) ≤ L ∧
      allocatedJointTupleCutoff (G := G) B α O P M η ≤ L := by
  refine ⟨(Real.exp_le_exp.mpr (le_max_left _ _)).trans hL, ?_⟩
  have hQ := (allocatedDensityLog_bounds (G := G) B α O hP).1
  have hK := maskedJointTupleBudget_le_exp α (Fintype.card (LayerSamplerAxis I n))
    (Nat.cast_nonneg (layerKernelIndexBound m M))
    (Real.exp_pos (allocatedDensityLog (G := G) B α O P)).le
    hQ
    (layerKernelIndexBound_le_exp m hMP) le_rfl
  have hmod : (M^(m+1) : ℝ) ≤ Real.exp ((m+1 : ℕ)*P) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg M) hMP _
  have ht := scalarTupleToleranceCutoff_le_exp α (PrincipalTupleIndex B (layerSamplerDegree I n))
    (m := M^(m+1))
    (show 0 ≤ (m+1 : ℕ)*(P : ℝ) by positivity)
    (maskedJointTupleLog_nonneg _ _ (by positivity) hQ)
    (show 0 ≤ E+2 by positivity)
    (maskedJointTupleBudget_nonneg α _ (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (half_pos hη) (by simpa only [Nat.cast_pow] using hmod) hK (halfAccuracy_inverse_le_exp hη hηE)
  have hbound := ht.trans ((Real.exp_le_exp.mpr (le_max_right _ _)).trans hL)
  exact_mod_cast hbound

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedRefinedJointLengthLog (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P E T : ℝ) : ℝ :=
  max (allocatedKernelReplacementLog (G := G) B α O P (allocatedJointAccuracyLog (G := G) B α O P E))
    (scalarTupleToleranceLog (Fintype.card α) (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)))
      T
      (maskedJointTupleLog (Fintype.card α) (Fintype.card (LayerSamplerAxis I n))
        ((m*2^(m+1) : ℕ)*P) (allocatedDensityLog (G := G) B α O P)) (E+2))

theorem allocatedRefinedJointLengthLog_spec (α : Type*) [Fintype α] [DecidableEq α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P E T η : ℝ} {M L Q : ℕ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hQT : (Q : ℝ) ≤ Real.exp T)
    (hMP : (M : ℝ) ≤ Real.exp P)
    (hη : 0 < η) (hηE : η⁻¹ ≤ Real.exp E)
    (hL : Real.exp (allocatedRefinedJointLengthLog (G := G) B α O P E T) ≤ L) :
    Real.exp (allocatedKernelReplacementLog (G := G) B α O P
      (allocatedJointAccuracyLog (G := G) B α O P E)) ≤ L ∧
      allocatedRefinedJointTupleCutoff (G := G) B α O P M Q η ≤ L := by
  refine ⟨(Real.exp_le_exp.mpr (le_max_left _ _)).trans hL, ?_⟩
  have hQ := (allocatedDensityLog_bounds (G := G) B α O hP).1
  have hK := maskedJointTupleBudget_le_exp α (Fintype.card (LayerSamplerAxis I n))
    (Nat.cast_nonneg (layerKernelIndexBound m M))
    (Real.exp_pos (allocatedDensityLog (G := G) B α O P)).le
    hQ
    (layerKernelIndexBound_le_exp m hMP) le_rfl
  have ht := scalarTupleToleranceCutoff_le_exp α (PrincipalTupleIndex B (layerSamplerDegree I n))
    (m := Q)
    hT
    (maskedJointTupleLog_nonneg _ _ (by positivity) hQ)
    (show 0 ≤ E+2 by positivity)
    (maskedJointTupleBudget_nonneg α _ (Nat.cast_nonneg _) (Real.exp_pos _).le)
    (half_pos hη) hQT hK (halfAccuracy_inverse_le_exp hη hηE)
  have hbound := ht.trans ((Real.exp_le_exp.mpr (le_max_right _ _)).trans hL)
  exact_mod_cast hbound

theorem allocatedRefinedJointLengthLog_eq_original (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P E : ℝ) :
    allocatedRefinedJointLengthLog (G := G) B α O P E ((m+1 : ℕ)*P) =
      allocatedJointLengthLog (G := G) B α O P E := rfl

theorem allocatedRefinedJointLengthLog_add_bound (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P E T : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    allocatedRefinedJointLengthLog (G := G) B α O P E (T+D) ≤
      allocatedRefinedJointLengthLog (G := G) B α O P E T + D := by
  unfold allocatedRefinedJointLengthLog
  apply max_le
  · exact (le_max_left _ _).trans (le_add_of_nonneg_right hD)
  · have h := add_le_add_right (le_max_right
      (allocatedKernelReplacementLog (G := G) B α O P
        (allocatedJointAccuracyLog (G := G) B α O P E))
      (scalarTupleToleranceLog (Fintype.card α)
        (Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n))) T
        (maskedJointTupleLog (Fintype.card α) (Fintype.card (LayerSamplerAxis I n))
          ((m*2^(m+1) : ℕ)*P) (allocatedDensityLog (G := G) B α O P)) (E+2))) D
    convert h using 1 <;> unfold scalarTupleToleranceLog <;> ring

theorem allocatedRefinedJointLengthLog_stride_cost (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P E : ℝ) (N : ℕ)
    {T : ℝ} (hT : 0 ≤ T) :
    allocatedRefinedJointLengthLog (G := G) B α O P E ((m+1 : ℕ)*P + N*T) ≤
      allocatedJointLengthLog (G := G) B α O P E + N*T :=
  allocatedRefinedJointLengthLog_add_bound (G := G) B α O P E _
    (mul_nonneg (Nat.cast_nonneg N) hT)

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedAmbientLongBox
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

section Box

variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

noncomputable def allocatedLongJetRowBox (T : ℝ) :
    ∀ a : {a // ¬grid a}, Set (CoefficientJetAxisRow O a.val)
  | ⟨⟨j, .inl _⟩, _⟩ => (Metric.closedBall (0 : O j → ℝ) T : Set (O j → ℝ))
  | ⟨⟨j, .inr i⟩, _⟩ =>
      (rectangularWeightIndices (fun _ => 0) (fun _ : O j => (basisAxisScale (basis j) i : ℝ)) T : Set (O j → ℤ))

noncomputable def allocatedLongJetBox (T : ℝ) : Set (AllocatedLongJetRows B U basis S O) :=
  Set.univ.pi (allocatedLongJetRowBox B U basis S O T)

theorem allocatedLongJetRowBox_measurable (T : ℝ) (a : {a // ¬grid a}) :
    MeasurableSet (allocatedLongJetRowBox B U basis S O T a) := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    change MeasurableSet (Metric.closedBall (0 : O j → ℝ) T)
    exact measurableSet_closedBall
  | inr i =>
    change MeasurableSet (rectangularWeightIndices (fun _ => 0)
      (fun _ : O j => (basisAxisScale (basis j) i : ℝ)) T : Set (O j → ℤ))
    exact Finset.measurableSet _

theorem allocatedLongJetBox_measurable (T : ℝ) :
    MeasurableSet (allocatedLongJetBox B U basis S O T) :=
  MeasurableSet.univ_pi (allocatedLongJetRowBox_measurable B U basis S O T)

end Box

variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq G]
variable (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m,
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable (hσ1 : ∀ j, σ j ≤ 1)

local notation "T" => Real.exp (allocatedJetSupportLog (G := G) B α O P)
local notation "box" => allocatedLongJetBox B U basis S O T

include hR hσ hM hi hP hMP hRP hRi hσi hcount

theorem allocatedLongJetFactor_zero_off_box
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (a : {a // ¬grid a}) (z : CoefficientJetAxisRow O a.val)
    (hz : z ∉ allocatedLongJetRowBox B U basis S O T a) :
    allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a z = 0 := by
  have hv : ‖principalTupleNormalized lengths v‖ ≤ 1 :=
    principalTupleNormalized_norm_le (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) lengths
      (fun d => allocatedPrincipalSides_pos B U basis S ⟨d.1.val, d.2⟩) v
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    change O j → ℝ at z
    apply allocatedContinuousKernelDensity_zero_off_box B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 j i _ hv z
    change ¬dist z (0 : O j → ℝ) ≤ T at hz
    rw [dist_zero_right] at hz
    exact lt_of_not_ge hz
  | inr i =>
    change (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j) (Nat.lt_of_not_ge ha) z).toReal = 0
    rw [allocatedIntegerKernelPMF_zero_off_box B U basis hR hσ S x u v rows j i (hσ1 j)
      (Nat.lt_of_not_ge ha) hP (hRP j) z hz, ENNReal.toReal_zero]

theorem allocatedLongJetDensity_zero_off_box
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (z : AllocatedLongJetRows B U basis S O) (hz : z ∉ box) :
    allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z = 0 := by
  have ha : ∃ a, z a ∉ allocatedLongJetRowBox B U basis S O T a := by
    simpa only [allocatedLongJetBox, Set.mem_univ_pi, not_forall] using hz
  obtain ⟨a, ha⟩ := ha
  exact Finset.prod_eq_zero (Finset.mem_univ a)
    (allocatedLongJetFactor_zero_off_box B U basis S hR hσ x rows s hA hM hi hP hMP hRP hRi hσi hcount u hσ1 v a (z a) ha)

include hσ1 in
theorem allocatedLongJetTarget_zero_off_box
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ)
    (hy : ‖y‖ ≤ 1) (a : {a // ¬grid a}) (z : CoefficientJetAxisRow O a.val)
    (hz : z ∉ allocatedLongJetRowBox B U basis S O T a) :
    allocatedLongJetTarget B U basis S x u rows s hA y a z = 0 := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    change O j → ℝ at z
    apply allocatedContinuousKernelDensity_zero_off_box B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 j i y hy z
    change ¬dist z (0 : O j → ℝ) ≤ T at hz
    rw [dist_zero_right] at hz
    exact lt_of_not_ge hz
  | inr i =>
    exact allocatedIntegerKernelDensity_zero_off_box B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 j i y hy z hz

include hσ1 in
theorem allocatedLongJetTarget_integral_zero_off_box
    (z : AllocatedLongJetRows B U basis S O) (hz : z ∉ box) :
    (∫ y, (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a))
      ∂jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)) = 0 := by
  have ha : ∃ a, z a ∉ allocatedLongJetRowBox B U basis S O T a := by
    simpa only [allocatedLongJetBox, Set.mem_univ_pi, not_forall] using hz
  obtain ⟨a, ha⟩ := ha
  apply integral_eq_zero_of_ae
  filter_upwards [jointBooleanSource_ae_closedBall (fun a : {a // ¬grid a} => B a.val)
    (fun a => layerSamplerDegree I n a.val)] with y hy
  exact Finset.prod_eq_zero (Finset.mem_univ a)
    (allocatedLongJetTarget_zero_off_box B U basis S hR hσ x rows s hA hM hi hP hMP hRP hRi hσi hcount u hσ1
      y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy) a (z a) ha)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical ENNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)

theorem allocatedLongJetRowBox_measure_lt_top (T : ℝ) (a : {a // ¬grid a}) :
    coefficientJetAxisReference O a.val (allocatedLongJetRowBox B U basis S O T a) < ∞ := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    change volume (Metric.closedBall (0 : O j → ℝ) T) < ∞
    exact (isCompact_closedBall (0 : O j → ℝ) T).measure_lt_top
  | inr i =>
    change Measure.count (↑(rectangularWeightIndices (fun _ => 0)
      (fun _ : O j => (basisAxisScale (basis j) i : ℝ)) T) : Set (O j → ℤ)) < ∞
    rw [Measure.count_apply_finset]
    simp

theorem allocatedLongJetBox_measure_lt_top (T : ℝ) :
    allocatedLongJetReference B U basis S O (allocatedLongJetBox B U basis S O T) < ∞ := by
  unfold allocatedLongJetReference allocatedLongJetBox
  rw [Measure.pi_pi]
  exact ENNReal.prod_lt_top (fun a _ => allocatedLongJetRowBox_measure_lt_top B U basis S O T a)

theorem allocatedLongJetRowBox_measure_bound {T : ℝ} (hT : 0 ≤ T) (a : {a // ¬grid a}) :
    (coefficientJetAxisReference O a.val).real (allocatedLongJetRowBox B U basis S O T a) ≤
      (2*T+1)^Fintype.card (O a.val.1) * allocatedLongJetOutputScale B U basis S (O := O) a := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    change volume.real (Metric.closedBall (0 : O j → ℝ) T) ≤ (2*T+1)^Fintype.card (O j)*1
    rw [mul_one, measureReal_def, Real.volume_pi_closedBall 0 hT, ENNReal.toReal_ofReal (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  | inr i =>
    change (Measure.count : Measure (O j → ℤ)).real
      (↑(rectangularWeightIndices (fun _ : O j => 0) (fun _ => (basisAxisScale (basis j) i : ℝ)) T) : Set (O j → ℤ)) ≤
        (2*T+1)^Fintype.card (O j) * (basisAxisScale (basis j) i : ℝ)^Fintype.card (O j)
    rw [measureReal_def, Measure.count_apply_finset, ENNReal.toReal_natCast]
    have hH : (1 : ℝ) ≤ basisAxisScale (basis j) i := by
      exact_mod_cast Nat.succ_le_of_lt (basisAxisScale_pos (basis j) i)
    simpa only [Finset.prod_const, Finset.card_univ] using
      rectangularWeightIndices_card_le (fun _ : O j => 0) (fun _ => (basisAxisScale (basis j) i : ℝ))
        (fun _ => hH) hT

theorem allocatedLongJetBox_measure_bound {T : ℝ} (hT : 0 ≤ T) :
    (allocatedLongJetReference B U basis S O).real (allocatedLongJetBox B U basis S O T) ≤
      (2*T+1)^Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) *
        ∏ a, allocatedLongJetOutputScale B U basis S (O := O) a := by
  have hc : Fintype.card (Σ a : {a // ¬grid a}, O a.val.1) ≤
      Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
    apply Fintype.card_le_of_injective
      (fun z : Σ a : {a // ¬grid a}, O a.val.1 => (⟨z.1.val, z.2⟩ : Σ a : LayerSamplerAxis I n, O a.1))
    intro a b hab
    rcases a with ⟨⟨a, ha⟩, x⟩
    rcases b with ⟨⟨b, hb⟩, y⟩
    cases hab
    rfl
  have hs : (∑ a : {a // ¬grid a}, Fintype.card (O a.val.1)) ≤
      Fintype.card (Σ a : LayerSamplerAxis I n, O a.1) := by
    simpa only [Fintype.card_sigma] using hc
  calc
    _ = ∏ a : {a // ¬grid a},
        (coefficientJetAxisReference O a.val).real (allocatedLongJetRowBox B U basis S O T a) := by
      simp only [measureReal_def, allocatedLongJetReference, allocatedLongJetBox, Measure.pi_pi, ENNReal.toReal_prod]
    _ ≤ ∏ a : {a // ¬grid a},
        ((2*T+1)^Fintype.card (O a.val.1) * allocatedLongJetOutputScale B U basis S (O := O) a) :=
      Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg)
        (fun a _ => allocatedLongJetRowBox_measure_bound B U basis S O hT a)
    _ = (2*T+1)^(∑ a : {a // ¬grid a}, Fintype.card (O a.val.1)) *
        ∏ a, allocatedLongJetOutputScale B U basis S (O := O) a := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by linarith) hs)
      (Finset.prod_nonneg (fun a _ => (allocatedLongJetOutputScale_pos B U basis S a).le))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O Q : Fin m → Type*) [∀ j, Fintype (O j)] (d : ℕ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem allocatedChart_long_rows_box {C : Fin m → ℝ} {T : ℝ}
    (hC : ∀ j, 0 ≤ C j) (hT : 0 ≤ T)
    (hchart : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hCT : ∀ j, C j * ((Fintype.card (J j) : ℝ) + 1) ≤ T)
    (z : MixedCoveredJetSource I O Q n d)
    (hz : z ∈ mixedCoveredJetRegion U o b d (fun j _ => standardLatticeClosedQuarterBox (J j))) :
    (coefficientJetAxisSplit O I n (allocatedGridAxis (I := I) U b S.value) z.1).2 ∈
      allocatedLongJetBox B U b S O T := by
  have hc (j : Fin m) (t : O j) :
      ‖(orthonormalChart (o j) (fun i => (z.1 j).1 i t),
        fun i => ((z.1 j).2 i t : ℝ) / (basisAxisScale (b j) i : ℝ))‖ ≤ T := by
    let p := normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (orthonormalChart (o j) (fun i => (z.1 j).1 i t), fun i => (z.1 j).2 i t)
    have hp : p ∈ standardLatticeClosedQuarterBox (J j) := (hz j (mem_univ _) t (mem_univ _)).1
    have hn : ‖p‖ ≤ (Fintype.card (J j) : ℝ) + 1 := by
      calc
        _ ≤ ∑ i, |p i| := euclidean_norm_le_sum_abs p
        _ ≤ ∑ _i : J j, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hp i).trans (by norm_num))
        _ ≤ _ := by simp
    have h := (hchart j p).trans ((mul_le_mul_of_nonneg_left hn (hC j)).trans (hCT j))
    change ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j))
      ((normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm _)‖ ≤ T at h
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  intro a _
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · change (z.1 j).1 i ∈ Metric.closedBall (0 : O j → ℝ) T
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hT).mpr
    intro t
    have h := (orthonormalChart_symm_norm_le (o j)
      (orthonormalChart (o j) (fun i => (z.1 j).1 i t))).trans ((norm_fst_le _).trans (hc j t))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact (norm_le_pi_norm (fun i => (z.1 j).1 i t) i).trans h
  · change (z.1 j).2 i ∈ rectangularWeightIndices (fun _ => 0)
      (fun _ : O j => (basisAxisScale (b j) i : ℝ)) T
    apply mem_rectangularWeightIndices_zero_of_norm_le _ (fun _ => basisAxisScale_cast_pos (b j) i)
    apply (pi_norm_le_iff_of_nonneg hT).mpr
    intro t
    exact (norm_le_pi_norm (fun i => ((z.1 j).2 i t : ℝ) / (basisAxisScale (b j) i : ℝ)) i).trans
      ((norm_snd_le _).trans (hc j t))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule _root_.Set
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

theorem allocatedAmbient_long_rows_box {C : Fin m → ℝ} {T : ℝ}
    (hC : ∀ j, 0 ≤ C j) (hT : 0 ≤ T)
    (hchart : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ C j * ‖w‖)
    (hCT : ∀ j, C j * ((Fintype.card (J j) : ℝ) + 1) ≤ T)
    (z : ∀ j, (I j → O j → ℝ) × (Fin (n j) → O j → ℤ))
    (hz : ∀ a, |mixedJetAmbientPoint U b o z a| ≤ 1) :
    (coefficientJetAxisSplit O I n (allocatedGridAxis (I := I) U b S.value) z).2 ∈
      allocatedLongJetBox B U b S O T := by
  have hc (j : Fin m) (t : O j) :
      ‖(orthonormalChart (o j) (fun i => (z j).1 i t),
        fun i => ((z j).2 i t : ℝ) / (basisAxisScale (b j) i : ℝ))‖ ≤ T := by
    let p := normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (orthonormalChart (o j) (fun i => (z j).1 i t), fun i => (z j).2 i t)
    have hn : ‖p‖ ≤ (Fintype.card (J j) : ℝ) + 1 := by
      calc
        _ ≤ ∑ i, |p i| := euclidean_norm_le_sum_abs p
        _ ≤ ∑ _i : J j, (1 : ℝ) := Finset.sum_le_sum (fun i _ => hz ⟨j, t, i⟩)
        _ ≤ _ := by simp
    have h := (hchart j p).trans ((mul_le_mul_of_nonneg_left hn (hC j)).trans (hCT j))
    change ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j))
      ((normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm _)‖ ≤ T at h
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h
  intro a _
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · change (z j).1 i ∈ Metric.closedBall (0 : O j → ℝ) T
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hT).mpr
    intro t
    have h := (orthonormalChart_symm_norm_le (o j)
      (orthonormalChart (o j) (fun i => (z j).1 i t))).trans ((norm_fst_le _).trans (hc j t))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    exact (norm_le_pi_norm (fun i => (z j).1 i t) i).trans h
  · change (z j).2 i ∈ rectangularWeightIndices (fun _ => 0)
      (fun _ : O j => (basisAxisScale (b j) i : ℝ)) T
    apply mem_rectangularWeightIndices_zero_of_norm_le _ (fun _ => basisAxisScale_cast_pos (b j) i)
    apply (pi_norm_le_iff_of_nonneg hT).mpr
    intro t
    exact (norm_le_pi_norm (fun i => ((z j).2 i t : ℝ) / (basisAxisScale (b j) i : ℝ)) i).trans
      ((norm_snd_le _).trans (hc j t))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveShiftRefilteredExpansionSpec
noncomputable section
namespace OAI

section

universe u

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

variable {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
  (B : PositiveShiftBasis.{u} s N q a J) {L M : Fin B.count → Type u}
  [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
  [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
  [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
  [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
  [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
  [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
  (D : ∀ j, RationalFilteredNilmanifold (L j) s (d j))
  (E : ∀ j, RationalFilteredNilmanifold (M j) s (e j))
  (A : ∀ j, (D j).Niltest (fun _ : Unit => 1))
  (R : ZMod N → ∀ j, (E j).Niltest (fun _ : Unit => 1))
  (anchor : ZMod N) (H : Finset (ZMod N)) (p : ℝ)

structure CommonFactorization where
  weight : ∀ i, Fin (B.anchoredDimension d e i) → ℕ
  adapted : ∀ i k, (B.anchoredFactors D E i).filtration.layer k =
    Submodule.span ℚ ((B.anchoredFactors D E i).basis '' {j | k ≤ weight i j})
  subalgebra : LieSubalgebra ℚ (pi (B.anchoredFactors D E)).filtration.AssociatedGraded
  spanning : Fin (Fintype.card (Σ i, Fin (B.anchoredDimension d e i))) →
    (pi (B.anchoredFactors D E)).filtration.AssociatedGraded
  span_eq : Submodule.span ℚ (Set.range spanning) = subalgebra.toSubmodule
  graded : BasisGradedSubmodule
    ((pi (B.anchoredFactors D E)).filtration.associatedGradedBasis (pi (B.anchoredFactors D E)).basis
      (productBasisWeight weight) (pi_layer_span (B.anchoredFactors D E) weight adapted))
    (productBasisWeight weight) subalgebra.toSubmodule
  height : ∀ i k, rationalLogHeight
    (((pi (B.anchoredFactors D E)).filtration.associatedGradedBasis (pi (B.anchoredFactors D E)).basis
      (productBasisWeight weight) (pi_layer_span (B.anchoredFactors D E) weight adapted)).repr (spanning i) k) ≤ p
  denominator : ℕ
  denominator_pos : 0 < denominator
  denominator_bound : (denominator : ℝ) ≤ Real.exp p
  shifts : Finset (ZMod N)
  shifts_sub : shifts ⊆ H
  shifts_nonempty : shifts.Nonempty
  shifts_large : Real.exp (-p) * N ≤ (shifts.card : ℝ)
  factors : ∀ h ∈ shifts, HasFixedProductOrbitFactors (B.anchoredFactors D E) none
    (fun i => (anchoredOptionReferenceData (B.test h) (B.test anchor) A (R h) i).orbit)
    (B.frequency h) (fun _ : Unit => (N : ℝ)) p denominator subalgebra
  frequency : ({h // h ∈ shifts} × Fin B.count) → ∀ i, B.anchoredLieSpace L M i →ₗ[ℚ] ℚ
  frequency_zero : ∀ j x,
    x ∈ (pi (B.anchoredFactors D E)).filtration.realGradedRefiltrationLayer subalgebra s →
      realifyFunctional (piFrequency (frequency j)) x = 0
  invariant : ∀ h ∈ shifts, ∀ z : B.model.RealGroup,
    z ∈ B.model.filtration.realification.subgroup s →
    (∀ j, realifyFunctional (frequency j none) z.coord = 0) → ∀ x,
      (B.test h).observable (z • x) = (B.test h).observable x

variable {B D E A R anchor H p}

def CommonFactorization.mono (F : B.CommonFactorization D E A R anchor H p) {p' : ℝ} (hpp' : p ≤ p') :
    B.CommonFactorization D E A R anchor H p' where
  weight := F.weight
  adapted := F.adapted
  subalgebra := F.subalgebra
  spanning := F.spanning
  span_eq := F.span_eq
  graded := F.graded
  height := fun i k => (F.height i k).trans hpp'
  denominator := F.denominator
  denominator_pos := F.denominator_pos
  denominator_bound := F.denominator_bound.trans (Real.exp_le_exp.mpr hpp')
  shifts := F.shifts
  shifts_sub := F.shifts_sub
  shifts_nonempty := F.shifts_nonempty
  shifts_large := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpp'))
    (Nat.cast_nonneg N)).trans F.shifts_large
  factors := fun h hh => (F.factors h hh).mono (B.anchoredFactors D E) none hpp'
    (fun _ => by exact_mod_cast NeZero.pos N)
  frequency := F.frequency
  frequency_zero := F.frequency_zero
  invariant := F.invariant

end Erdos3.PositiveShiftBasis

end

section

universe u

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

variable {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
  {B : PositiveShiftBasis.{u} s N q a J} {L M : Fin B.count → Type u}
  [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
  [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
  [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
  [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
  [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
  [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
  {D : ∀ j, RationalFilteredNilmanifold (L j) s (d j)}
  {E : ∀ j, RationalFilteredNilmanifold (M j) s (e j)}
  {A : ∀ j, (D j).Niltest (fun _ : Unit => 1)}
  {R : ZMod N → ∀ j, (E j).Niltest (fun _ : Unit => 1)}
  {anchor : ZMod N} {H : Finset (ZMod N)} {p : ℝ}

def CommonFactorization.FactorFamily
    (F : B.CommonFactorization D E A R anchor H p) : Prop :=
    let T := B.anchoredFactors D E
    let g (h : ZMod N) : ∀ i, (T i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1) :=
      fun i => (anchoredOptionReferenceData (D := T) (B.test h) (B.test anchor) A (R h) i).orbit
    ∃ (κ : ZMod N → (pi T).RealGroup)
      (slow middle rat : ZMod N → ((pi T).filtration.realification.adaptedPolynomialFiltration
        (fun _ : Unit => 1)).Group),
      (∀ h ∈ F.shifts, κ h ∈ (pi T).realLattice) ∧
      (∀ h ∈ F.shifts, slow h * middle h * rat h *
        (pi T).filtration.realification.adaptedConstantGroupHom (fun _ : Unit => 1) (κ h) =
          ⟨⟨(piRealOrbit (fun i => (T i).filtration)
            (g h)).log,
            (piRealOrbit (fun i => (T i).filtration)
            (g h)).property⟩⟩) ∧
      (∀ h ∈ F.shifts, (pi T).filtration.PolynomialSlowBound (pi T).basis (fun _ : Unit => 1)
        (fun _ => (N : ℝ)) (Real.exp p) (slow h)) ∧
      (∀ h ∈ F.shifts, (pi T).filtration.PolynomialRationalGrid (pi T).basis (fun _ : Unit => 1)
        F.denominator (rat h)) ∧
      (∀ h ∈ F.shifts, coefficients
        ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, B.anchoredLieSpace L M i))) 0 = 0) ∧
      (∀ h ∈ F.shifts, ∀ α, coefficients
        ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, B.anchoredLieSpace L M i))) α ∈
          (pi T).filtration.realGradedRefiltrationLayer F.subalgebra (Finsupp.weight (fun _ : Unit => 1) α))

end Erdos3.PositiveShiftBasis

end

section

universe u

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

variable {s N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
  {B : PositiveShiftBasis.{u} s N q a J} {L M : Fin B.count → Type u}
  [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
  [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
  [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
  [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
  [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
  [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
  {D : ∀ j, RationalFilteredNilmanifold (L j) s (d j)}
  {E : ∀ j, RationalFilteredNilmanifold (M j) s (e j)}
  {A : ∀ j, (D j).Niltest (fun _ : Unit => 1)}
  {R : ZMod N → ∀ j, (E j).Niltest (fun _ : Unit => 1)}
  {anchor : ZMod N} {H : Finset (ZMod N)} {p : ℝ}

theorem CommonFactorization.exists_test_extension
    (F : B.CommonFactorization D E A R anchor H p) (hH : H ⊆ B.shifts) (hqp : q ≤ p) :
    ∃ S : ZMod N → B.model.Niltest (fun _ : Unit => 1),
      (∀ h ∈ F.shifts, S h = B.test h) ∧
      (∀ h, (S h).ComplexityLE p) ∧ (∀ h, (S h).UnitIntervalValued) ∧
      (∀ h z, z ∈ B.model.filtration.realification.subgroup s →
        (∀ j, realifyFunctional (F.frequency j none) z.coord = 0) → ∀ x,
          (S h).observable (z • x) = (S h).observable x) := by
  classical
  obtain ⟨h₀, hh₀⟩ := F.shifts_nonempty
  let select (h : ZMod N) := if h ∈ F.shifts then h else h₀
  have hselect (h) : select h ∈ F.shifts := by
    by_cases hh : h ∈ F.shifts <;> simp [select, hh, hh₀]
  refine ⟨fun h => B.test (select h), ?_, ?_, ?_, ?_⟩
  · intro h hh
    simp only [select, ite_eq_left hh]
  · intro h
    exact (B.test_complexity (select h) (hH (F.shifts_sub (hselect h)))).mono hqp
  · intro h
    exact B.test_positive (select h) (hH (F.shifts_sub (hselect h)))
  · intro h z hz hfreq x
    exact F.invariant (select h) (hselect h) z hz hfreq x

theorem CommonFactorization.exists_factor_family
    (F : B.CommonFactorization D E A R anchor H p) : F.FactorFamily := by
  classical
  dsimp only [CommonFactorization.FactorFamily]
  let T := B.anchoredFactors D E
  have hdata (h : ZMod N) (hh : h ∈ F.shifts) := F.factors h hh
  choose freq _ _ κ slow middle rat hκ hfactor hslow hrat hzero _ hcoeff _ using hdata
  let κ' (h : ZMod N) := if hh : h ∈ F.shifts then κ h hh else 1
  let slow' (h : ZMod N) := if hh : h ∈ F.shifts then slow h hh else 1
  let middle' (h : ZMod N) := if hh : h ∈ F.shifts then middle h hh else 1
  let rat' (h : ZMod N) := if hh : h ∈ F.shifts then rat h hh else 1
  refine ⟨κ', slow', middle', rat', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hh
    simpa only [κ', dite_eq_left hh] using hκ h hh
  · intro h hh
    simpa only [κ', slow', middle', rat', dite_eq_left hh] using hfactor h hh
  · intro h hh
    simpa only [slow', dite_eq_left hh] using hslow h hh
  · intro h hh
    simpa only [rat', dite_eq_left hh] using hrat h hh
  · intro h hh
    simpa only [middle', dite_eq_left hh] using hzero h hh
  · intro h hh α
    simpa only [middle', dite_eq_left hh] using hcoeff h hh α

end Erdos3.PositiveShiftBasis

end

section

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

def productExpansionBudget (p : ℝ) : ℝ := (2 * p + 4) ^ 2 + p + 2

theorem productExpansionBudget_bounds {p : ℝ} (hp : 0 ≤ p) :
    2 ≤ productExpansionBudget p ∧ p ≤ productExpansionBudget p ∧
      (2 * p + 4) ^ 2 ≤ productExpansionBudget p := by
  dsimp [productExpansionBudget]
  constructor
  · nlinarith [sq_nonneg (2 * p + 4)]
  constructor
  · nlinarith [sq_nonneg (2 * p + 4)]
  · linarith

def CommonRefilteredExpansionSpec (s r C : ℕ) : Prop :=
    ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{0} (s + 1) N q a J)
      {L M : Fin B.count → Type}
      [∀ j, LieRing (L j)] [∀ j, LieAlgebra ℚ (L j)]
      [∀ j, LieRing (M j)] [∀ j, LieAlgebra ℚ (M j)] {d e : Fin B.count → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] L j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] L j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] L j)] [∀ j, T2Space (ℝ ⊗[ℚ] L j)]
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] M j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] M j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] M j)] [∀ j, T2Space (ℝ ⊗[ℚ] M j)]
      (D : ∀ j, RationalFilteredNilmanifold (L j) (s + 1) (d j))
      (E : ∀ j, RationalFilteredNilmanifold (M j) (s + 1) (e j))
      (A : ∀ j, (D j).Niltest (fun _ : Unit => 1))
      (R : ZMod N → ∀ j, (E j).Niltest (fun _ : Unit => 1))
      (anchor : ZMod N) (H : Finset (ZMod N)) {p : ℝ}
      (F : B.CommonFactorization D E A R anchor H p),
      2 ≤ p → q ≤ p →
      (∀ j, (D j).GeometryComplexityLE p) → (∀ j, (E j).GeometryComplexityLE p) →
      let T := B.anchoredFactors D E
      let t := productExpansionBudget p
      ∃ U : RationalFilteredNilmanifold ((pi T).filtration.gradedRefiltrationSubalgebra F.subalgebra)
          (s + 1) (finrank ℚ ((pi T).filtration.gradedRefiltrationSubalgebra F.subalgebra)),
        U.filtration = (pi T).filtration.gradedRefiltration F.subalgebra ∧
        U.lattice = (pi T).lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := ((pi T).filtration.gradedRefiltration F.subalgebra).lowerCentralSeries_eq_bot)
            ((pi T).filtration.gradedRefiltrationSubalgebra F.subalgebra).incl) ∧
        U.GeometryComplexityLE ((t + C) ^ C) ∧
        ∃ n : ℕ, n ≤ finrank ℚ ((pi T).filtration.gradedRefiltrationSubalgebra F.subalgebra) ∧
          ∃ Q : RationalFilteredNilmanifold
              (((pi T).filtration.gradedRefiltrationSubalgebra F.subalgebra) ⧸
                U.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = U.filtration.quotientTop ∧
            Q.lattice = U.lattice.map
              (U.filtration.quotientStepHom (U.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((t + C) ^ C) ∧
            (nativeRefilteredTarget T none F.subalgebra U Q).GeometryComplexityLE ((t + C) ^ C) ∧
            ∃ cost : ℝ, 0 ≤ cost ∧ cost ≤ (t + C) ^ C ∧
              RefilteredProductExpansionSpec T none F.subalgebra U Q t F.denominator r cost

end Erdos3.PositiveShiftBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PrescribedPartitionExpansionCore
noncomputable section
namespace OAI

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

noncomputable def SelectedRefilteredProductExpansionSpec (p : ℝ) (q r : ℕ) (cost : ℝ) : Prop :=
  let H := (pi D).filtration.gradedRefiltrationSubalgebra W
  let I₀ := {i : ι // i ≠ a}
  let Z₀ := pi (fun i : I₀ => D i.val)
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ E.filtration.layerIdeal (s + 1)))
  letI := realification_moduleTopology_t2 Q.basis
  letI := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I₀, L i.val))
  letI := realification_moduleTopology_t2 Z₀.basis
  ∃ P : ℕ, 0 < P ∧ (P : ℝ) ≤ Real.exp cost ∧
    ∃ Q' : RationalFilteredNilmanifold (H ⧸ E.filtration.layerIdeal (s + 1)) s n,
      Q'.filtration = Q.filtration ∧ Q'.basis = Q.basis ∧ Q'.lattice ≤ Q.lattice ∧
      Q'.GeometryComplexityLE cost ∧
        ∃ Λ : Subgroup Z₀.filtration.Group, Λ ≤ Z₀.lattice ∧
          (Λ.subgroupOf Z₀.lattice).Characteristic ∧ (Λ.subgroupOf Z₀.lattice).Normal ∧
          (Λ.subgroupOf Z₀.lattice).FiniteIndex ∧ (Λ.relIndex Z₀.lattice : ℝ) ≤ Real.exp cost ∧
          ∃ (l : ℕ) (hl : 0 < l)
            (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates Z₀.basis Λ)
            (hout : bchSubgroupCoordinates Z₀.basis Λ ⊆ denominatorGrid l),
            let V := Z₀.withLattice Λ l hl hin hout
            V.GeometryComplexityLE cost ∧
            letI := V.metricSpace
            let w := fun _ : Unit => 1
            ∀ {J₀ : Type u} (freq : J₀ → ∀ i, L i →ₗ[ℚ] ℚ),
              (∀ j x, x ∈ (pi D).filtration.realGradedRefiltrationLayer W (s + 1) →
                realifyFunctional (piFrequency (freq j)) x = 0) →
              ∀ (N : ℕ) [NeZero N] {I J : Type u} [Fintype I] [Fintype J]
                (A : I → ZMod N → ℝ) (B : J → ZMod N → ℝ) (label : I → ZMod P) {ρ K : ℝ},
                0 < ρ → 0 ≤ K →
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
                  ∀ (Hsh : Set (ZMod N)) (g : ZMod N → ∀ i, (D i).filtration.realification.PolynomialOrbit w),
                    (∀ h ∈ Hsh, g h a = (S h).orbit) →
                    ∀ (slow middle rat : ZMod N → ((pi D).filtration.realification.adaptedPolynomialFiltration w).Group)
                      (κ : ZMod N → (pi D).RealGroup),
                      (∀ h ∈ Hsh, κ h ∈ (pi D).realLattice) →
                      (∀ h ∈ Hsh, slow h * middle h * rat h * (pi D).filtration.realification.adaptedConstantGroupHom w (κ h) =
                        ⟨⟨(NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (g h)).log,
                          (NilpotentLieFiltration.piRealOrbit (fun i => (D i).filtration) (g h)).property⟩⟩) →
                      (∀ h ∈ Hsh, (pi D).filtration.PolynomialSlowBound (pi D).basis w
                        (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (slow h)) →
                      (∀ h ∈ Hsh, (pi D).filtration.PolynomialRationalGrid (pi D).basis w q (rat h)) →
                      (∀ h ∈ Hsh, ∀ α, VectorPolynomial.coefficients
                        ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α ∈
                          (pi D).filtration.realGradedRefiltrationLayer W (Finsupp.weight w α)) →
                      (∀ h ∈ Hsh, VectorPolynomial.coefficients
                        ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0) →
                      (∀ i j h, h ∈ Hsh → ∀ x y, x ∉ cyclicWrapExceptional h ρ → y ∉ cyclicWrapExceptional h ρ →
                        0 < A i x * B j (x + h) → 0 < A i y * B j (y + h) →
                        dist (V.cyclicOrbitPoint
                          (NilpotentLieFiltration.piRealOrbit (fun i : I₀ => (D i.val).filtration)
                            (fun i : I₀ => g h i.val)) N (fun _ : Unit => x))
                          (V.cyclicOrbitPoint
                            (NilpotentLieFiltration.piRealOrbit (fun i : I₀ => (D i.val).filtration)
                              (fun i : I₀ => g h i.val)) N (fun _ : Unit => y)) ≤ K * ρ) →
                      ∃ U : I → J → ZMod N → Q'.Niltest w,
                        (∀ i j h, (U i j h).UnitIntervalValued) ∧
                        (∀ i j h, (U i j h).ComplexityLE (cost + 2)) ∧
                        (∀ i j h, (¬∃ x, x ∉ cyclicWrapExceptional h ρ ∧ 0 < A i x * B j (x + h)) →
                          ∀ x, (U i j h).eval x = 0) ∧
                        ∃ err : ZMod N → ZMod N → ℝ,
                          (∀ h ∈ Hsh, ∀ x, ((S h).evalCyclic N (fun _ => x)).re =
                            (∑ i, ∑ j, A i x * B j (x + h) * ((U i j h).evalCyclic N (fun _ => x)).re) + err h x) ∧
                          ∀ h, (𝔼 x, |err h x|) ≤ Real.exp cost * (K + 2) * ρ + 6 * ρ + 3 / N

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
  (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
  (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
  (Q : RationalFilteredNilmanifold
    (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]

theorem selected_refiltered_product_expansion
    {p cost : ℝ} {q r : ℕ} (hbase : RefilteredProductExpansionSpec D a W E Q p q r cost) :
    SelectedRefilteredProductExpansionSpec D a W E Q p q r cost := by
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
  obtain ⟨P, hP, hPb, Q', hQF, hQb, hQle, hQ, Λ, hΛ, hchar, hnormal,
    hfinite, hindex, l, hl, hin, hout, hV, hbase⟩ := hbase
  refine ⟨P, hP, hPb, Q', hQF, hQb, hQle, hQ, Λ, hΛ, hchar, hnormal,
    hfinite, hindex, l, hl, hin, hout, hV, ?_⟩
  let V := Z₀.withLattice Λ l hl hin hout
  let := V.metricSpace
  dsimp only
  intro J₀ freq hfreq N _ I J _ _ A B label ρ K hρ hK hA hB hAsum hBsum hres hcircle
    S hS hpositive hinvariant Hsh g horbit slow middle rat κ hκ hfactor hslow hrat hcoeff hzero hinput
  let w := fun _ : Unit => 1
  let S' := fun h => if h ∈ Hsh then S h else Niltest.const (D a) w 0
  let g' := fun h i => if h ∈ Hsh then g h i else (1 : (D i).filtration.realification.PolynomialOrbit w)
  let slow' := fun h => if h ∈ Hsh then slow h else 1
  let middle' := fun h => if h ∈ Hsh then middle h else 1
  let rat' := fun h => if h ∈ Hsh then rat h else 1
  let κ' := fun h => if h ∈ Hsh then κ h else 1
  have hS' (h) : (S' h).ComplexityLE p := by
    by_cases hh : h ∈ Hsh
    · simpa only [S', hh, ite_true] using hS h
    · simpa only [S', hh, ite_false] using Niltest.const_zero_complexity_of (hS h)
  have hpositive' (h) : (S' h).UnitIntervalValued := by
    by_cases hh : h ∈ Hsh
    · simpa only [S', hh, ite_true] using hpositive h
    · simpa only [S', hh, ite_false] using Niltest.const_zero_unit_interval (D a) w
  have hinvariant' (h : ZMod N) (z : (D a).RealGroup)
      (hz : z ∈ (D a).filtration.realification.subgroup (s + 1))
      (hfreqz : ∀ j, realifyFunctional (freq j a) z.coord = 0) (x : (D a).Space) :
      (S' h).observable (z • x) = (S' h).observable x := by
    by_cases hh : h ∈ Hsh
    · simpa only [S', hh, ite_true] using hinvariant h z hz hfreqz x
    · simp only [S', hh, ite_false, Niltest.const]
  have horbit' (h) : g' h a = (S' h).orbit := by
    by_cases hh : h ∈ Hsh
    · simpa only [g', S', hh, ite_true] using horbit h hh
    · simp only [g', S', hh, ite_false, Niltest.const]
  have hκ' (h) : κ' h ∈ (pi D).realLattice := by
    by_cases hh : h ∈ Hsh
    · simpa only [κ', hh, ite_true] using hκ h hh
    · simp only [κ', hh, ite_false, Subgroup.one_mem]
  have hfactor' (h) : slow' h * middle' h * rat' h *
      (pi D).filtration.realification.adaptedConstantGroupHom w (κ' h) =
        ⟨⟨(piRealOrbit (fun i => (D i).filtration) (g' h)).log,
          (piRealOrbit (fun i => (D i).filtration) (g' h)).property⟩⟩ := by
    by_cases hh : h ∈ Hsh
    · simpa only [slow', middle', rat', κ', g', hh, ite_true] using hfactor h hh
    · simp only [slow', middle', rat', κ', g', hh, ite_false, map_one, one_mul, piRealOrbit_one]
      rfl
  have hslow' (h) : (pi D).filtration.PolynomialSlowBound (pi D).basis w
      (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (slow' h) := by
    by_cases hh : h ∈ Hsh
    · simpa only [slow', hh, ite_true] using hslow h hh
    · simpa only [slow', hh, ite_false] using
        (pi D).filtration.polynomialSlowBound_one (pi D).basis w (fun _ => (N : ℝ))
          (fun _ => Nat.cast_pos.mpr (NeZero.pos N)) (Real.exp_pos _).le
  have hrat' (h) : (pi D).filtration.PolynomialRationalGrid (pi D).basis w q (rat' h) := by
    by_cases hh : h ∈ Hsh
    · simpa only [rat', hh, ite_true] using hrat h hh
    · simpa only [rat', hh, ite_false] using
        (pi D).filtration.polynomialRationalGrid_one (pi D).basis w q
  have hcoeff' (h α) : coefficients
      ((middle' h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α ∈
        (pi D).filtration.realGradedRefiltrationLayer W (Finsupp.weight w α) := by
    by_cases hh : h ∈ Hsh
    · simpa only [middle', hh, ite_true] using hcoeff h hh α
    · simp only [middle', hh, ite_false]
      change coefficients (0 : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, L i))) α ∈ _
      simp only [map_zero, Finsupp.zero_apply, Submodule.zero_mem]
  have hzero' (h) : coefficients
      ((middle' h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0 := by
    by_cases hh : h ∈ Hsh
    · simpa only [middle', hh, ite_true] using hzero h hh
    · simp only [middle', hh, ite_false]
      change coefficients (0 : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i, L i))) 0 = 0
      simp only [map_zero, Finsupp.zero_apply]
  have hinput' (i : I) (j : J) (h x y : ZMod N)
      (hx : x ∉ cyclicWrapExceptional h ρ) (hy : y ∉ cyclicWrapExceptional h ρ)
      (hAx : 0 < A i x * B j (x + h)) (hAy : 0 < A i y * B j (y + h)) :
      dist (V.cyclicOrbitPoint (piRealOrbit (fun i : I₀ => (D i.val).filtration)
        (fun i : I₀ => g' h i.val)) N (fun _ : Unit => x))
        (V.cyclicOrbitPoint (piRealOrbit (fun i : I₀ => (D i.val).filtration)
          (fun i : I₀ => g' h i.val)) N (fun _ : Unit => y)) ≤ K * ρ := by
    by_cases hh : h ∈ Hsh
    · simpa only [g', hh, ite_true] using hinput i j h hh x y hx hy hAx hAy
    · simp only [g', hh, ite_false, piRealOrbit_one]
      change dist (QuotientGroup.mk (V.filtration.realification.polynomialOrbitEval w
        (fun _ : Unit => (x.val : ℤ)) 1) : V.Space)
        (QuotientGroup.mk (V.filtration.realification.polynomialOrbitEval w
          (fun _ : Unit => (y.val : ℤ)) 1)) ≤ K * ρ
      rw [map_one, map_one, dist_self]
      exact mul_nonneg hK hρ.le
  obtain ⟨U, hU, hUc, hUempty, err, heval, hmean⟩ :=
    hbase freq hfreq N A B label hρ hK hA hB hAsum hBsum hres hcircle S' hS' hpositive'
      hinvariant' g' horbit' slow' middle' rat' κ' hκ' hfactor' hslow' hrat' hcoeff' hzero' hinput'
  refine ⟨U, hU, hUc, hUempty, err, ?_, hmean⟩
  intro h hh x
  simpa only [S', hh, ite_true] using heval h x

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance_reducible] optionLieSpace

def PrescribedPartitionExpansionSpec (s r b₀ k₀ a B C : ℕ) : Prop :=
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d m : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {K : κ → Type} [∀ j, LieRing (K j)] [∀ j, LieAlgebra ℚ (K j)] {e : κ → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] K j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] K j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] K j)] [∀ j, T2Space (ℝ ⊗[ℚ] K j)]
      (D : ∀ i, RationalFilteredNilmanifold (L i) ((s + 1) + 1) (d i))
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal ((s + 1) + 1)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal ((s + 1) + 1)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal ((s + 1) + 1)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal ((s + 1) + 1)))]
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
      ∀ E : ∀ j, RationalFilteredNilmanifold (K j) (s + 1) (e j),
      let Z := sumFactors E Q
      ∀ {L₀ : Type} [LieRing L₀] [LieAlgebra ℚ L₀] {d₀ : ℕ}
        (D₀ : RationalFilteredNilmanifold L₀ (s + 1) d₀),
      let T := optionFactors D₀ Z
      ∀ (W : LieSubalgebra ℚ (pi T).filtration.AssociatedGraded) {dR dQ : ℕ}
        (R : RationalFilteredNilmanifold ((pi T).filtration.gradedRefiltrationSubalgebra W) (s + 1) dR)
        (Q₀ : RationalFilteredNilmanifold
          (((pi T).filtration.gradedRefiltrationSubalgebra W) ⧸ R.filtration.layerIdeal (s + 1)) s dQ)
        [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)] {p cost : ℝ} (q : ℕ),
      2 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (∀ i, (V i).GeometryComplexityLE p) →
      (∀ i j k, rationalLogHeight ((D i).basis.repr (b i j) k) ≤ p) →
      (∀ j, (E j).GeometryComplexityLE p) → 0 ≤ cost → cost ≤ (p + b₀) ^ b₀ →
      RefilteredProductExpansionSpec T none W R Q₀ p q r cost →
      let H := (pi T).filtration.gradedRefiltrationSubalgebra W
      letI := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ R.filtration.layerIdeal (s + 1)))
      letI := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ R.filtration.layerIdeal (s + 1)))
      letI := realification_moduleTopology_t2 Q₀.basis
      ∃ Q' : RationalFilteredNilmanifold (H ⧸ R.filtration.layerIdeal (s + 1)) s dQ,
        Q'.filtration = Q₀.filtration ∧ Q'.basis = Q₀.basis ∧ Q'.lattice ≤ Q₀.lattice ∧
        Q'.GeometryComplexityLE cost ∧
        ∀ (g : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
          (g₀ : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
          (c : ι → ℤ) (N : ℕ) [NeZero N] {ε : ℝ},
        0 < ε → ε ≤ 1 → 1 / ε ≤ Real.exp ((p + 2) ^ a) →
        ∃ (I : Type) (inst : Fintype I), letI := inst;
          (Fintype.card I : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
          ∃ A : I → ZMod N → ℝ,
            (∀ j, PositiveCyclicNiltest.{0} (s + 1 + 1) N ((p + C) ^ C) (A j)) ∧
            (∀ x, ∑ j, A j x = 1) ∧
            (∀ j x y, 0 < A j x → 0 < A j y →
              dist (ZMod.toAddCircle x) (ZMod.toAddCircle y) ≤ ε) ∧
            ∀ {J₀ : Type} (freq : J₀ → ∀ i, optionLieSpace L₀
              (sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
                (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1))) i →ₗ[ℚ] ℚ),
              (∀ j x, x ∈ (pi T).filtration.realGradedRefiltrationLayer W (s + 1) →
                realifyFunctional (piFrequency (freq j)) x = 0) →
              ∀ (S : ZMod N → (T none).Niltest (fun _ : Unit => 1)),
                (∀ h, (S h).ComplexityLE p) → (∀ h, (S h).UnitIntervalValued) →
                (∀ h z, z ∈ (T none).filtration.realification.subgroup (s + 1) →
                  (∀ j, realifyFunctional (freq j none) z.coord = 0) →
                  ∀ x, (S h).observable (z • x) = (S h).observable x) →
                ∀ (Hsh : Set (ZMod N))
                  (gT : ZMod N → ∀ i, (T i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
                  (branch : ZMod N → ι → Fin 2) (η γ : ZMod N → ∀ i, (D i).RealGroup)
                  (rSq : ZMod N → ∀ i, (D i).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1))
                  (qSq : ZMod N → ∀ i, (Q i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
                  (∀ h ∈ Hsh, gT h none = (S h).orbit) →
                  (∀ h ∈ Hsh, ∀ i, gT h (some i) = sumOrbits E Q g (qSq h) i) →
                  (∀ h ∈ Hsh, ∀ i, γ h i ∈ (D i).realLattice) →
                  (∀ h ∈ Hsh, ∀ i j, |((D i).basis.baseChange ℝ).repr (η h i).coord j| ≤
                    Real.exp ((p + 2) ^ k₀)) →
                  (∀ h ∈ Hsh, ∀ i (z : Unit → ℤ),
                    (D i).filtration.realSquareFstHom
                      ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) z (rSq h i)) =
                        (η h i)⁻¹ * (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                          (z + fun _ => (h.val : ℤ) - ((branch h i).val : ℤ) * N) (g₀ i) * (γ h i)⁻¹ ∧
                    (D i).filtration.realSquareSndHom
                      ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) z (rSq h i)) =
                        (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                          (z + fun _ => c i) (g₀ i)) →
                  (∀ h ∈ Hsh, ∀ i, qSq h i = (D i).filtration.squareFiltration.realQuotientPolynomialOrbit
                    ((D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)) (t := s + 1) le_rfl (rSq h i)) →
                  ∀ (slow middle rat : ZMod N →
                      ((pi T).filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group)
                    (δ : ZMod N → (pi T).RealGroup),
                    (∀ h ∈ Hsh, δ h ∈ (pi T).realLattice) →
                    (∀ h ∈ Hsh, slow h * middle h * rat h *
                      (pi T).filtration.realification.adaptedConstantGroupHom (fun _ : Unit => 1) (δ h) =
                        ⟨⟨(piRealOrbit (fun i => (T i).filtration) (gT h)).log,
                          (piRealOrbit (fun i => (T i).filtration) (gT h)).property⟩⟩) →
                    (∀ h ∈ Hsh, (pi T).filtration.PolynomialSlowBound (pi T).basis (fun _ : Unit => 1)
                      (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (slow h)) →
                    (∀ h ∈ Hsh, (pi T).filtration.PolynomialRationalGrid (pi T).basis (fun _ : Unit => 1) q (rat h)) →
                    (∀ h ∈ Hsh, ∀ α, VectorPolynomial.coefficients
                      ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i,
                        optionLieSpace L₀ (sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
                          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1))) i))) α ∈
                        (pi T).filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ : Unit => 1) α)) →
                    (∀ h ∈ Hsh, VectorPolynomial.coefficients
                      ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i,
                        optionLieSpace L₀ (sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
                          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1))) i))) 0 = 0) →
                    ∃ U : I → I → ZMod N → Q'.Niltest (fun _ : Unit => 1),
                      (∀ i j h, (U i j h).UnitIntervalValued) ∧
                      (∀ i j h, (U i j h).ComplexityLE ((p + C) ^ C)) ∧
                      (∀ i j h, (¬∃ x, x ∉ cyclicWrapExceptional h ε ∧ 0 < A i x * A j (x + h)) →
                        ∀ x, (U i j h).eval x = 0) ∧
                      ∃ err : ZMod N → ZMod N → ℝ,
                        (∀ h ∈ Hsh, ∀ x, ((S h).evalCyclic N (fun _ => x)).re =
                          (∑ i, ∑ j, A i x * A j (x + h) * ((U i j h).evalCyclic N (fun _ => x)).re) + err h x) ∧
                        ∀ h, (𝔼 x, |err h x|) ≤ Real.exp ((p + B) ^ B) * ε + 3 / N

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance_reducible] optionLieSpace

def PreparedHigherShiftContradictionSpec (s r b₀ k₀ k Dexp : ℕ) (epsilon : ℝ) : Prop :=
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      {L : ι → Type} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d m : ι → ℕ}
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {K : κ → Type} [∀ j, LieRing (K j)] [∀ j, LieAlgebra ℚ (K j)] {e : κ → ℕ}
      [∀ j, TopologicalSpace (ℝ ⊗[ℚ] K j)] [∀ j, IsTopologicalAddGroup (ℝ ⊗[ℚ] K j)]
      [∀ j, ContinuousSMul ℝ (ℝ ⊗[ℚ] K j)] [∀ j, T2Space (ℝ ⊗[ℚ] K j)]
      (D : ∀ i, RationalFilteredNilmanifold (L i) ((s + 1) + 1) (d i))
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, T2Space (ℝ ⊗[ℚ] (D i).filtration.squareLieSubalgebra)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal ((s + 1) + 1)))]
      [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal ((s + 1) + 1)))]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal ((s + 1) + 1)))]
      [∀ i, T2Space (ℝ ⊗[ℚ] ((D i).filtration.squareLieSubalgebra ⧸
        (D i).filtration.squareFiltration.layerIdeal ((s + 1) + 1)))]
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
      ∀ E : ∀ j, RationalFilteredNilmanifold (K j) (s + 1) (e j),
      let Z := sumFactors E Q
      ∀ {L₀ : Type} [LieRing L₀] [LieAlgebra ℚ L₀] {d₀ : ℕ}
        (D₀ : RationalFilteredNilmanifold L₀ (s + 1) d₀),
      let T := optionFactors D₀ Z
      ∀ (W : LieSubalgebra ℚ (pi T).filtration.AssociatedGraded) {dR dQ : ℕ}
        (R : RationalFilteredNilmanifold ((pi T).filtration.gradedRefiltrationSubalgebra W) (s + 1) dR)
        (Q₀ : RationalFilteredNilmanifold
          (((pi T).filtration.gradedRefiltrationSubalgebra W) ⧸ R.filtration.layerIdeal (s + 1)) s dQ)
        [TopologicalSpace (ℝ ⊗[ℚ] L₀)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L₀)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] L₀)] [T2Space (ℝ ⊗[ℚ] L₀)] {p cost : ℝ} (q : ℕ),
      2 ≤ p → (Fintype.card ι : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (∀ i, (D i).GeometryComplexityLE p) → (∀ i, (V i).GeometryComplexityLE p) →
      (∀ i j k, rationalLogHeight ((D i).basis.repr (b i j) k) ≤ p) →
      (∀ j, (E j).GeometryComplexityLE p) → 0 ≤ cost → cost ≤ (p + b₀) ^ b₀ →
      RefilteredProductExpansionSpec T none W R Q₀ p q r cost →
        ∀ (g : ∀ j, (E j).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
          (g₀ : ∀ i, (D i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
          (c : ι → ℤ) (N : ℕ) [NeZero N],
        Odd N → Real.exp ((p + 2) ^ Dexp) ≤ N →
        ∀ (f₁ f₂ weight : ZMod N → ℝ) (sigma delta : ℝ),
          Real.exp (-((p + 2) ^ k)) ≤ sigma → Real.exp (-((p + 2) ^ k)) ≤ delta →
          (∀ n, 0 ≤ f₁ n ∧ f₁ n ≤ Real.exp p) →
          (∀ n, 0 ≤ f₂ n ∧ f₂ n ≤ Real.exp p) →
          (∀ n, 0 ≤ weight n ∧ weight n ≤ Real.exp p) →
            ∀ {J₀ : Type} (freq : J₀ → ∀ i, optionLieSpace L₀
              (sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
                (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1))) i →ₗ[ℚ] ℚ),
              (∀ j x, x ∈ (pi T).filtration.realGradedRefiltrationLayer W (s + 1) →
                realifyFunctional (piFrequency (freq j)) x = 0) →
              ∀ (S : ZMod N → (T none).Niltest (fun _ : Unit => 1)),
                (∀ h, (S h).ComplexityLE p) → (∀ h, (S h).UnitIntervalValued) →
                (∀ h z, z ∈ (T none).filtration.realification.subgroup (s + 1) →
                  (∀ j, realifyFunctional (freq j none) z.coord = 0) →
                  ∀ x, (S h).observable (z • x) = (S h).observable x) →
                ∀ (Hsh : Finset (ZMod N))
                  (gT : ZMod N → ∀ i, (T i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
                  (branch : ZMod N → ι → Fin 2) (η γ : ZMod N → ∀ i, (D i).RealGroup)
                  (rSq : ZMod N → ∀ i, (D i).filtration.squareFiltration.realification.PolynomialOrbit (fun _ : Unit => 1))
                  (qSq : ZMod N → ∀ i, (Q i).filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
                  (∀ h ∈ Hsh, gT h none = (S h).orbit) →
                  (∀ h ∈ Hsh, ∀ i, gT h (some i) = sumOrbits E Q g (qSq h) i) →
                  (∀ h ∈ Hsh, ∀ i, γ h i ∈ (D i).realLattice) →
                  (∀ h ∈ Hsh, ∀ i j, |((D i).basis.baseChange ℝ).repr (η h i).coord j| ≤
                    Real.exp ((p + 2) ^ k₀)) →
                  (∀ h ∈ Hsh, ∀ i (z : Unit → ℤ),
                    (D i).filtration.realSquareFstHom
                      ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) z (rSq h i)) =
                        (η h i)⁻¹ * (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                          (z + fun _ => (h.val : ℤ) - ((branch h i).val : ℤ) * N) (g₀ i) * (γ h i)⁻¹ ∧
                    (D i).filtration.realSquareSndHom
                      ((D i).filtration.squareFiltration.realification.polynomialOrbitEval
                        (fun _ : Unit => 1) z (rSq h i)) =
                        (D i).filtration.realification.polynomialOrbitEval (fun _ : Unit => 1)
                          (z + fun _ => c i) (g₀ i)) →
                  (∀ h ∈ Hsh, ∀ i, qSq h i = (D i).filtration.squareFiltration.realQuotientPolynomialOrbit
                    ((D i).filtration.squareFiltration.layerIdeal (s + 1 + 1)) (t := s + 1) le_rfl (rSq h i)) →
                  ∀ (slow middle rat : ZMod N →
                      ((pi T).filtration.realification.adaptedPolynomialFiltration (fun _ : Unit => 1)).Group)
                    (δ : ZMod N → (pi T).RealGroup),
                    (∀ h ∈ Hsh, δ h ∈ (pi T).realLattice) →
                    (∀ h ∈ Hsh, slow h * middle h * rat h *
                      (pi T).filtration.realification.adaptedConstantGroupHom (fun _ : Unit => 1) (δ h) =
                        ⟨⟨(piRealOrbit (fun i => (T i).filtration) (gT h)).log,
                          (piRealOrbit (fun i => (T i).filtration) (gT h)).property⟩⟩) →
                    (∀ h ∈ Hsh, (pi T).filtration.PolynomialSlowBound (pi T).basis (fun _ : Unit => 1)
                      (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (slow h)) →
                    (∀ h ∈ Hsh, (pi T).filtration.PolynomialRationalGrid (pi T).basis (fun _ : Unit => 1) q (rat h)) →
                    (∀ h ∈ Hsh, ∀ α, VectorPolynomial.coefficients
                      ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i,
                        optionLieSpace L₀ (sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
                          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1))) i))) α ∈
                        (pi T).filtration.realGradedRefiltrationLayer W (Finsupp.weight (fun _ : Unit => 1) α)) →
                    (∀ h ∈ Hsh, VectorPolynomial.coefficients
                      ((middle h).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] (∀ i,
                        optionLieSpace L₀ (sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
                          (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1))) i))) 0 = 0) →
                    sigma * N ≤ (Hsh.card : ℝ) →
                    CyclicNiltestUpperComparison.{0} (s + 2) N ((p + 2) ^ Dexp)
                      (Real.exp (-((p + 2) ^ Dexp))) f₁ f₂ →
                    (∀ h ∈ Hsh, delta < 𝔼 n,
                      (f₁ n - (1 + epsilon) * f₂ n) * weight (n + h) *
                        ((S h).evalCyclic N (fun _ => n)).re) → False

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieFiltration
open scoped TensorProduct BigOperators

attribute [local instance_reducible] optionLieSpace

theorem prescribed_partition_expansion_from_partition (s r b₀ k₀ a B C B₀ J : ℕ)
    (hpartition : PrescribedComplementInputPartitionSpec (s + 1) k₀ a B₀ J)
    (hbudget : ∀ p : ℝ, 0 ≤ p →
      (p + (p + b₀) ^ b₀ + 2) + (p + (p + b₀) ^ b₀ + 2 + J) ^ J ≤ (p + C) ^ C)
    (hmetricBudget : ∀ p : ℝ, 0 ≤ p →
      (p + b₀) ^ b₀ + (p + (p + b₀) ^ b₀ + 2 + B₀) ^ B₀ + 10 ≤ (p + B) ^ B) :
    PrescribedPartitionExpansionSpec s r b₀ k₀ a B C := by
  dsimp only [PrescribedPartitionExpansionSpec]
  intro ι κ _ _ _ _ L _ _ d m _ _ _ _ K _ _ e _ _ _ _ D _ _ _ _ _ _ _ _
    b v hF M hM hin hout E L₀ _ _ d₀ D₀ W dR dQ R Q₀ _ _ _ _ p cost q
    hp hι hκ hD hV hb hE hcost hcostb hbase
  classical
  let Q := fun i => (D i).filtration.squareFiltration.topQuotientModel
    ((D i).filtration.squareFinBasis (b i) (v i) (hF i 2)) (squareFinWeight (v i))
    ((D i).filtration.squareFinBasis_layers (b i) (v i) (hF i))
    ((D i).filtration.squareLattice (D i).lattice) (M i) (hM i) (hin i) (hout i)
  let Z := sumFactors E Q
  let T := optionFactors D₀ Z
  let H := (pi T).filtration.gradedRefiltrationSubalgebra W
  let KL := sumLieSpace K (fun i => (D i).filtration.squareLieSubalgebra ⧸
    (D i).filtration.squareFiltration.layerIdeal (s + 1 + 1))
  let I₀ := {i : Option (κ ⊕ ι) // i ≠ none}
  let Z₀ := pi (optionComplementFactors D₀ Z)
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (H ⧸ R.filtration.layerIdeal (s + 1)))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (H ⧸ R.filtration.layerIdeal (s + 1)))
  let := realification_moduleTopology_t2 Q₀.basis
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i : I₀, optionLieSpace L₀ KL i.val))
  let := IsModuleTopology.isTopologicalAddGroup ℝ (ℝ ⊗[ℚ] (∀ i : I₀, optionLieSpace L₀ KL i.val))
  let := realification_moduleTopology_t2 Z₀.basis
  have hselected : SelectedRefilteredProductExpansionSpec T none W R Q₀ p q r cost :=
    selected_refiltered_product_expansion T none W R Q₀ hbase
  obtain ⟨P, hP, hPb, Q', hQF, hQb, hQle, hQ, Λ, hΛ, hchar, hnormal,
      hfinite, hindex, l, hl, hlin, hlout, hV₀, hbase⟩ :=
    hselected
  refine ⟨Q', hQF, hQb, hQle, hQ, ?_⟩
  intro g g₀ c N _ ε hε hε1 hεinv
  let V₀ := Z₀.withLattice Λ l hl hlin hlout
  let := V₀.metricSpace
  let : NeZero P := ⟨Nat.ne_of_gt hP⟩
  let t := p + (p + b₀) ^ b₀ + 2
  have hp0 : 0 ≤ p := by linarith
  have hpt : p ≤ t := by
    dsimp [t]
    have hh : 0 ≤ (p + b₀) ^ b₀ := by positivity
    linarith
  have ht : 0 ≤ t := hp0.trans hpt
  have hcostt : cost + 2 ≤ t := by dsimp [t]; linarith
  have hcostt' : cost ≤ t := by linarith
  have htotal : t + (t + J) ^ J ≤ (p + C) ^ C := by
    exact hbudget p hp0
  have hcomplex : (t + J) ^ J ≤ (p + C) ^ C := by linarith
  have htC : t ≤ (p + C) ^ C := by
    have hh : 0 ≤ (t + J) ^ J := by positivity
    linarith
  have hmetric : cost + (t + B₀) ^ B₀ + 10 ≤ (p + B) ^ B := by
    have hh : (p + b₀) ^ b₀ + (t + B₀) ^ B₀ + 10 ≤ (p + B) ^ B := by
      exact hmetricBudget p hp0
    linarith
  have hpart := hpartition D b v hF M hM hin hout E D₀ Λ l hl hlin hlout g g₀ c P N
      (hp.trans hpt) (hι.trans hpt) (hκ.trans hpt) (fun i => (hD i).mono _ hpt)
      (fun i => (hV i).mono _ hpt) (fun i j k => (hb i j k).trans hpt)
      (fun j => (hE j).mono _ hpt) (hV₀.mono V₀ hcostt')
      (hPb.trans (Real.exp_le_exp.mpr hcostt')) hε hε1
      (hεinv.trans (Real.exp_le_exp.mpr
        (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) a)))
  let I : Type := Classical.choose hpart
  have hpartI := Classical.choose_spec hpart
  let inst : Fintype I := Classical.choose hpartI
  have hpartInst := Classical.choose_spec hpartI
  obtain ⟨hcount, A, label, hA, hsum, hres, hcircle, hshifts⟩ := hpartInst
  let := inst
  refine ⟨I, inst, hcount.trans (Real.exp_le_exp.mpr hcomplex), A,
    fun i => (hA i).mono le_rfl hcomplex, hsum, hcircle, ?_⟩
  intro J₀ freq hfreq S hS hpositive hinvariant Hsh gT branch η γ rSq qSq
    horbit hother hγ hη hnorm hqSq slow middle rat δ hδ hfactor hslow hrat hcoeff hzero
  have hinput (i j : I) (h : ZMod N) (hh : h ∈ Hsh) (x y : ZMod N)
      (hx : x ∉ cyclicWrapExceptional h ε) (hy : y ∉ cyclicWrapExceptional h ε)
      (hAx : 0 < A i x * A j (x + h)) (hAy : 0 < A i y * A j (y + h)) :
      dist (V₀.cyclicOrbitPoint (piRealOrbit (fun i : I₀ => (T i.val).filtration)
        (fun i : I₀ => gT h i.val)) N (fun _ : Unit => x))
        (V₀.cyclicOrbitPoint (piRealOrbit (fun i : I₀ => (T i.val).filtration)
          (fun i : I₀ => gT h i.val)) N (fun _ : Unit => y)) ≤ Real.exp ((t + B₀) ^ B₀) * ε := by
    have hgo : (fun i : I₀ => gT h i.val) = optionComplementOrbits D₀ Z (sumOrbits E Q g (qSq h)) := by
      funext i
      rcases i with ⟨i, hi⟩
      cases i with
      | none => exact False.elim (hi rfl)
      | some i => exact hother h hh i
    rw [hgo]
    apply hshifts h (branch h) (η h) (γ h) (rSq h) (qSq h) (hγ h hh) _
      (hnorm h hh) (hqSq h hh) i j x y hx hy hAx hAy
    intro i k
    exact (hη h hh i k).trans (Real.exp_le_exp.mpr
      (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ p + 2) (by linarith) k₀))
  have hAnonneg (i x) : 0 ≤ A i x := ((hA i).unit_interval x).1
  have hexp := hbase (J₀ := J₀) freq hfreq N (I := I) (J := I) A A label
    (ρ := ε) (K := Real.exp ((t + B₀) ^ B₀)) hε (Real.exp_pos _).le hAnonneg hAnonneg hsum hsum hres hcircle
      S hS hpositive hinvariant Hsh gT horbit slow middle rat δ hδ hfactor hslow hrat hcoeff hzero hinput
  let U := Classical.choose hexp
  have hUdata := Classical.choose_spec hexp
  obtain ⟨hU, hUc, hUempty, err, heval, hmean⟩ := hUdata
  refine ⟨U, hU, fun i j h => (hUc i j h).mono (hcostt.trans htC), hUempty, err, heval, ?_⟩
  intro h
  have herr := refiltered_expansion_error_budget hcost
    (by positivity : 0 ≤ (t + B₀) ^ B₀) hε.le hmetric
  linarith [hmean h]

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedSlicedCoveredComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedFixedKernel_refined_principal_comparison {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P e ε : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (hε : 0 < ε)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hεe : ε⁻¹ ≤ Real.exp e)
    (hlarge : Real.exp (allocatedKernelReplacementLog (G := G) B α O P e) ≤ S.value)
    (modulus : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
    (refined : ℕ) (hRefined : 0 < refined)
    (u : PrincipalAxisTuples (α := α) grid sides)
    (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined)
    (hsize : ∀ d, (Fintype.card α+1)*refined ≤ lengths d)
    (hsmall : ∀ d, scalarCubeGridBoundaryConstant α * ((refined : ℝ)/lengths d) <
      volume.real (scalarCubeDomain α))
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (hr : ∀ v, (allocatedLongResidueWeights B U basis S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j) :
    let C : ℝ≥0 := ⟨Real.exp (allocatedDensityLog (G := G) B α O P), (Real.exp_pos _).le⟩
    let W : ℝ := layerKernelIndexBound m M
    ∀ z : AllocatedLongJetRows B U basis S O,
        |(allocatedLongResidueWeights B U basis S refined hRefined r hsize).mean
            (fun v => (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) *
              allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
          (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
            (∫ y, (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a))
              ∂jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))| ≤
          Fintype.card {a // ¬grid a} * ε * (1+W*C+ε)^Fintype.card {a // ¬grid a} +
            W^Fintype.card {a // ¬grid a} * jointTupleQuadratureError (α := α)
              (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
              (Fintype.card {a // ¬grid a}) C C lengths refined := by
  dsimp only
  have herror := allocatedFixedKernel_replacement B U basis hR hσ S x rows
    hM selection hx hq hinj hrows hσ1 hP he hε hMP hRP hRi hσi hcount hεe hlarge
    modulus hperiod s hA hi u (allocatedLongResidueWeights B U basis S refined hRefined r hsize) residue hr
  obtain ⟨hC, hcap, hLip⟩ := allocatedLongJetTarget_exp_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1
  have hW : (1 : ℝ) ≤ layerKernelIndexBound m M := by
    exact_mod_cast Nat.succ_le_of_lt (show 0 < layerKernelIndexBound m M from pow_pos hM _)
  intro z
  exact allocatedLongJet_refined_principal_comparison B U basis hR hσ S refined hRefined r hsize x u rows s hA hσ1
    modulus residue hsmall _ _ hC hW hε.le hcap hLip
    (fun j i hj => (herror j i hj).1) (fun v hv j i hj z => (herror j i hj).2 v hv z) z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix

theorem measurable_dependent_row_product {A Y : Type*} [Fintype A] [MeasurableSpace Y]
    {Z : A → Type*} [∀ a, MeasurableSpace (Z a)] (F : Y → ∀ a, Z a → ℝ)
    (hF : ∀ a, Measurable (fun p : Y × Z a => F p.1 a p.2)) :
    Measurable (fun p : Y × (∀ a, Z a) => ∏ a, F p.1 a (p.2 a)) := by
  classical
  exact Finset.measurable_prod _ (fun a _ =>
    (hF a).comp (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)))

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
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

include hR hσ in
theorem allocatedLongJetTarget_row_measurable (hσ1 : ∀ j, σ j ≤ 1) (a : {a // ¬grid a}) :
    Measurable (fun p :
      (PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) ×
        CoefficientJetAxisRow O a.val =>
      allocatedLongJetTarget B U basis S x u rows s hA p.1 a p.2) := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    change Measurable (Function.uncurry
      (allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j)))
    exact allocatedContinuousKernelDensity_measurable B U basis hR hσ S j i x u (rows j) (s j) (hA j) (hσ1 j)
  | inr i =>
    change Measurable ((Function.uncurry
      (allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j))) ∘
        (fun p : (PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
          (α := α) (fun a => ¬grid a) → ℝ) × (O j → ℤ) =>
          (p.1, fun o => (p.2 o : ℝ)/(basisAxisScale (basis j) i : ℝ))))
    have hn : Measurable (fun z : O j → ℤ => fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ)) :=
      measurable_of_countable _
    apply (allocatedIntegerKernelDensity_measurable B U basis hR hσ S j i x u (rows j) (s j) (hA j) (hσ1 j)).comp
    exact measurable_fst.prodMk (hn.comp measurable_snd)

variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

noncomputable def allocatedLongJetProxy (z : AllocatedLongJetRows B U basis S O) : ℝ :=
  (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
    ∫ y, (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a))
      ∂jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)

include hR hσ in
theorem allocatedLongJetProxy_measurable (hσ1 : ∀ j, σ j ≤ 1) :
    Measurable (allocatedLongJetProxy B U basis S x u rows s hA modulus residue) := by
  have hm (a : {a // ¬grid a}) : Measurable (allocatedLongJetMask B U basis S x rows modulus residue a) := by
    rcases a with ⟨⟨j, a⟩, ha⟩
    cases a with
    | inl i => exact measurable_const
    | inr i =>
      change Measurable (allocatedIntegerKernelMask B U basis S x rows j modulus (residue j))
      exact measurable_of_countable _
  have hj : Measurable (fun p :
      (PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) ×
        AllocatedLongJetRows B U basis S O =>
      ∏ a, allocatedLongJetTarget B U basis S x u rows s hA p.1 a (p.2 a)) :=
    measurable_dependent_row_product (allocatedLongJetTarget B U basis S x u rows s hA)
      (allocatedLongJetTarget_row_measurable B U basis hR hσ S x u rows s hA hσ1)
  exact (Finset.measurable_prod _ (fun a _ => (hm a).comp (measurable_pi_apply a))).mul
    hj.stronglyMeasurable.integral_prod_left'.measurable

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a)
local notation "realOutput" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

noncomputable def allocatedLongJetRealCoordinates (z : AllocatedLongJetRows B U basis S O) :
    realOutput → ℝ
  | ⟨⟨⟨j, .inl i⟩, ha⟩, o⟩ => z ⟨⟨j, .inl i⟩, ha⟩ o
  | ⟨⟨⟨j, .inr i⟩, ha⟩, o⟩ => (z ⟨⟨j, .inr i⟩, ha⟩ o : ℝ) / (basisAxisScale (basis j) i : ℝ)

theorem allocatedLongJetTarget_normalized (y : activeInput → ℝ)
    (z : AllocatedLongJetRows B U basis S O) (a : {a // ¬grid a}) :
    allocatedLongJetTarget B U basis S x u rows s hA y a (z a) =
      allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a
        (fun o => allocatedLongJetRealCoordinates B U basis S z ⟨a, o⟩) := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a <;> rfl

theorem allocatedLongJetProxy_continuous (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (z : AllocatedLongJetRows B U basis S O) :
    allocatedLongJetProxy B U basis S x u rows s hA modulus residue z =
      (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
        allocatedContinuousLongJetProxy B U basis S x u rows s hA
          (allocatedLongJetRealCoordinates B U basis S z) := by
  unfold allocatedLongJetProxy allocatedContinuousLongJetProxy densityMixture
  congr 1
  apply integral_congr_ae
  filter_upwards [] with y
  change (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a)) =
    ∏ a, allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a
      (fun o => allocatedLongJetRealCoordinates B U basis S z ⟨a, o⟩)
  exact Finset.prod_congr rfl (fun a _ => allocatedLongJetTarget_normalized B U basis S x u rows s hA y z a)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m,
  (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
variable (hσ1 : ∀ j, σ j ≤ 1)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "T" => Real.exp (allocatedJetSupportLog (G := G) B α O P)
local notation "Q" => ∏ a, allocatedLongJetOutputScale B U basis S (O := O) a
local notation "V" => (2*T+1)^Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a))
local notation "reference" => allocatedLongJetReference B U basis S O

variable (w : FiniteProbabilityWeights (PrincipalAxisTuples (α := α)
  (fun a => ¬allocatedGridAxis (I := I) U basis S.value a) (allocatedPrincipalSides B U basis S)))
variable (modulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "density" => (fun v => allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1)
local notation "proxy" => allocatedLongJetProxy B U basis S x u rows s hA modulus residue

include hM hi hP hMP hRP hRi hσi hcount

theorem allocatedLongJet_l1_comparison {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ z, |w.mean (fun v => Q * density v z) - proxy z| ≤ ε) :
    Integrable (fun z => proxy z/Q) reference ∧
      (∫ z, |w.mean (fun v => density v z)-proxy z/Q| ∂reference) ≤ V*ε := by
  have hQ : 0 < Q := Finset.prod_pos (fun a _ => allocatedLongJetOutputScale_pos B U basis S a)
  have hf : Measurable (fun z => w.mean (fun v => density v z)) :=
    w.mean_measurable _ (fun v => allocatedLongJetDensity_measurable B U basis hR hσ S x u v rows s hA hσ1)
  have hfi : Integrable (fun z => w.mean (fun v => density v z)) reference :=
    integrable_finsetSum _ (fun v _ =>
      ((allocatedLongJetDensity_probability_data B U basis hR hσ S x u v rows s hA hσ1).2.1).const_mul (w.weight v))
  have hzero (z) (hz : z ∉ allocatedLongJetBox B U basis S O T) : w.mean (fun v => density v z) = 0 := by
    have hh : (fun v => density v z) = fun _ => 0 := by
      funext v
      exact allocatedLongJetDensity_zero_off_box B U basis S hR hσ x rows s hA hM hi hP hMP hRP hRi hσi hcount u hσ1 v z hz
    rw [hh, w.mean_const]
  have hgzero (z) (hz : z ∉ allocatedLongJetBox B U basis S O T) : proxy z = 0 := by
    unfold allocatedLongJetProxy
    rw [allocatedLongJetTarget_integral_zero_off_box B U basis S hR hσ x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 z hz, mul_zero]
  apply normalized_box_density_l1 reference (allocatedLongJetBox B U basis S O T)
    (allocatedLongJetBox_measurable B U basis S O T) (allocatedLongJetBox_measure_lt_top B U basis S O T)
    _ _ hf (allocatedLongJetProxy_measurable B U basis hR hσ S x u rows s hA modulus residue hσ1)
    hfi hzero hgzero hQ hε (allocatedLongJetBox_measure_bound B U basis S O (Real.exp_pos _).le)
  intro z
  have hscale : Q*w.mean (fun v => density v z) = w.mean (fun v => Q*density v z) := by
    unfold FiniteProbabilityWeights.mean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  rw [hscale]
  exact he z

theorem allocatedLongJet_test_comparison {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ z, |w.mean (fun v => Q * density v z) - proxy z| ≤ ε)
    (φ : AllocatedLongJetRows B U basis S O → ℂ) (hφ : Measurable φ) (hb : ∀ z, ‖φ z‖ ≤ 1) :
    ‖(∫ c, w.complexMean (fun v => φ (allocatedLongJetMap B U basis S x u v rows c))
        ∂allocatedLongCoefficientSource B U basis hR hσ S) -
      ∫ z, ((proxy z/Q : ℝ) : ℂ)*φ z ∂reference‖ ≤ V*ε := by
  obtain ⟨hgi, herr⟩ := allocatedLongJet_l1_comparison B U basis hR hσ S x u rows s hA
    hM hi hP hMP hRP hRi hσi hcount hσ1 w modulus residue hε he
  have hfi : Integrable (fun z => w.mean (fun v => density v z)) reference :=
    integrable_finsetSum _ (fun v _ =>
      ((allocatedLongJetDensity_probability_data B U basis hR hσ S x u v rows s hA hσ1).2.1).const_mul (w.weight v))
  rw [allocatedLongJet_test_mean B U basis hR hσ S x u rows s hA hσ1 w φ hφ hb]
  have ht := density_bounded_complex_test_error reference _ _ hfi hgi φ hφ hb
  simpa only [one_mul] using ht.trans (mul_le_mul_of_nonneg_left herr zero_le_one)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S

omit [Fintype α] [∀ j, DecidableEq (O j)] in
theorem allocatedLongJetMask_eq_of_periods
    (u : PrincipalAxisTuples (α := α) grid sides)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (M N : ℕ)
    (r : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod M))
    (s : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod N))
    (hM : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤ (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (hN : ∀ j, integerScalarLattice (O j) (N : ℤ) ≤ (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (hr : ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) M = r j)
    (hs : ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) N = s j)
    (a : {a // ¬grid a}) (z : CoefficientJetAxisRow O a.val) :
    allocatedLongJetMask B U b S x rows M r a z = allocatedLongJetMask B U b S x rows N s a z := by
  rcases a with ⟨⟨j,a⟩,ha⟩
  cases a with
  | inl i => rfl
  | inr i =>
    exact coefficientResidueMultiplier_eq_of_periods
      (scalarKernelIntegerJet x (j.val+1) (rows j))
      (allocatedNonkernelJetMatrix B U b S x u rows j v₀) M N (r j) (s j)
      (hM j) (hN j) (hr j) (hs j) z

theorem allocatedLongJetProxy_eq_of_periods
    (u : PrincipalAxisTuples (α := α) grid sides)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (pivot : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (pivot j)).det ≠ 0)
    (M N : ℕ)
    (r : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod M))
    (s : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod N))
    (hM : ∀ j, integerScalarLattice (O j) (M : ℤ) ≤ (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (hN : ∀ j, integerScalarLattice (O j) (N : ℤ) ≤ (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (hr : ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) M = r j)
    (hs : ∀ j, integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v₀) N = s j) :
    allocatedLongJetProxy B U b S x u rows pivot hA M r =
      allocatedLongJetProxy B U b S x u rows pivot hA N s := by
  classical
  funext z
  unfold allocatedLongJetProxy
  congr 1
  exact Finset.prod_congr rfl (fun a _ => allocatedLongJetMask_eq_of_periods B U b S x rows
    u v₀ M N r s hM hN hr hs a (z a))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedFixedKernel_refined_pointwise {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E T η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B α O P E T) ≤ S.value)
    (modulus : ℕ)
    (hperiod : ∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
      (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ)))
    (refined : ℕ) (hRefined : 0 < refined) (hbound : (refined : ℝ) ≤ Real.exp T)
    (u : PrincipalAxisTuples (α := α) grid sides)
    (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
      (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined)
    (hsize : ∀ d, (Fintype.card α+1)*refined ≤ lengths d)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (hr : ∀ v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
      integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue j) :
    ∀ z : AllocatedLongJetRows B U b S O,
      |(allocatedLongResidueWeights B U b S refined hRefined r hsize).mean
          (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a) *
            allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) -
        allocatedLongJetProxy B U b S x u rows s hA modulus residue z| ≤ η := by
  obtain ⟨hcoefficient, htuple⟩ := allocatedRefinedJointLengthLog_spec (G := G) B α O
    hP hE hT hbound hMP hη hηE hlarge
  obtain ⟨hε, _, hεe⟩ := allocatedJointAccuracy_spec (G := G) B α O hP hMP hη hη1 hηE
  have he := allocatedJointAccuracyLog_nonneg (G := G) B α O hP hE
  obtain ⟨_, hsmall, herror⟩ :=
    allocatedRefinedJointTupleCutoff_spec B U b S O hP hM hη hη1 (le_refl refined) htuple
  have hcompare := allocatedFixedKernel_refined_principal_comparison B U b hR hσ S x rows
    hM selection hx hq hinj hrows hσ1 hP he hε hMP hRP hRi hσi hcount hεe hcoefficient
    modulus hperiod s hA hi refined hRefined u r hsize hsmall residue hr
  intro z
  exact (hcompare z).trans herror

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable (weights : FiniteProbabilityWeights (PrincipalAxisTuples (α := α)
  (fun a => ¬allocatedGridAxis (I := I) U b S.value a) (allocatedPrincipalSides B U b S)))
variable (period : ℕ) (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
variable (hresidue : ∀ v, weights.weight v ≠ 0 → principalResidueLabel period v = principalResidueLabel period v₀)
variable (F : AllocatedFrozenCoefficients B U b S × EuclideanJetLayers U O → ℂ)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "source" => allocatedCoefficientSource B U b hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U b hR hσ S
local notation "reference" => allocatedLongJetReference B U b S O
local notation "density" => (fun v z => allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z)
local notation "root" v => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" v => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "test" => allocatedCoveredFixedTest B U b S x u v₀ rows Q hb o bW d F
local notation "actual" => (∫ p, weights.complexMean (fun v => F (Prod.fst ((allocatedCoefficientSplit B U b S) (Prod.fst p)),
  euclideanCoefficientJetMap U (root v) (dirs v) rows
    (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) (Prod.fst p) (Prod.snd p))))
    ∂(Measure.prod source (PMF.toMeasure deck)))

include hperiod hresidue

omit [DecidableEq G] in
theorem allocatedPhysicalCovered_test_comparison_of_l1
    (g : AllocatedLongJetRows B U b S O → ℝ) (hg : Integrable g reference)
    {ε : ℝ} (he : (∫ z, |weights.mean (fun v => density v z) - g z| ∂reference) ≤ ε)
    (hF : Measurable F) (hbound : ∀ p, ‖F p‖ ≤ 1) :
    ‖actual - ∫ a₀, ∫ z, (g z : ℂ) * test a₀ z ∂reference ∂frozenSource‖ ≤ ε := by
  let : IsProbabilityMeasure frozenSource := allocatedFrozenCoefficientSource_probability B U b hR hσ S
  have hf : Integrable (fun z => weights.mean (fun v => density v z)) reference :=
    integrable_finsetSum _ (fun v _ =>
      ((allocatedLongJetDensity_probability_data B U b hR hσ S x u v rows s hA hσ1).2.1).const_mul
        (weights.weight v))
  rw [allocatedPhysicalCovered_test_mean B U b hR hσ S x u v₀ rows Q hb o bW d F
    s hA hσ1 weights period hperiod hresidue hF hbound]
  have h := retained_density_nested_test_error frozenSource reference _ g hf hg
    (fun p => test p.1 p.2)
    (allocatedCoveredFixedTest_measurable B U b S x u v₀ rows Q hb o bW d F hF)
    (fun p => allocatedCoveredFixedTest_norm_le B U b S x u v₀ rows Q hb o bW d F hbound p.1 p.2)
  exact le_trans h (by simpa only [one_mul] using he)

variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod period))

local notation "scale" => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a)
local notation "proxy" => allocatedLongJetProxy B U b S x u rows s hA period residue

theorem allocatedPhysicalCovered_test_comparison
    {M : ℕ} (hM : 0 < M)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
    {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
    (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ)
      + 1 ≤ Real.exp P)
    {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ z, |weights.mean (fun v => scale * density v z) - proxy z| ≤ ε)
    (hF : Measurable F) (hbound : ∀ p, ‖F p‖ ≤ 1) :
    ‖actual - ∫ a₀, ∫ z, ((proxy z / scale : ℝ) : ℂ) * test a₀ z ∂reference ∂frozenSource‖ ≤
      (2 * Real.exp (allocatedJetSupportLog (G := G) B α O P) + 1) ^
        Fintype.card (Σ a : LayerSamplerAxis I n, O (Sigma.fst a)) * ε := by
  obtain ⟨hg, hl1⟩ := allocatedLongJet_l1_comparison B U b hR hσ S x u rows s hA
    hM hi hP hMP hRP hRi hσi hcount hσ1 weights period residue hε he
  exact allocatedPhysicalCovered_test_comparison_of_l1 B U b hR hσ S x u v₀ rows Q hb o bW d
    s hA hσ1 weights period hperiod hresidue F (fun z => proxy z / scale) hg hl1 hF hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)
variable [∀ a, DecidableEq (B a)]
variable (period : ℕ) (hperiod : ∀ j, integerScalarLattice (O j) (period : ℤ) ≤
  (scalarKernelIntegerJet x (j.val + 1) (rows j)).mulVecLin.range)
variable (F : AllocatedFrozenCoefficients B U b S × EuclideanJetLayers U O → ℂ)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => layerSamplerDegree I n (Subtype.val a))
local notation "lengths" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U b S)
local notation "tupleIndex" => PrincipalTupleIndex activeB activeDegree
local notation "positiveLengths" => (fun j : tupleIndex => allocatedPrincipalSides_pos B U b S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

local notation "source" => allocatedCoefficientSource B U b hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U b hR hσ S
local notation "reference" => allocatedLongJetReference B U b S O
local notation "density" => (fun v z => allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z)
local notation "root" v => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v)
local notation "dirs" v => allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "test" => allocatedCoveredFixedTest B U b S x u v₀ rows Q hb o bW d F
local notation "actual" weights:max => (∫ p, FiniteProbabilityWeights.complexMean weights (fun v => F (Prod.fst ((allocatedCoefficientSplit B U b S) (Prod.fst p)),
  euclideanCoefficientJetMap U (root v) (dirs v) rows
    (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) (Prod.fst p) (Prod.snd p))))
    ∂(Measure.prod source (PMF.toMeasure deck)))

include hperiod in
theorem allocatedSlicedPhysicalCovered_test_comparison_of_l1 [DecidableEq G]
    (H step : tupleIndex → ℕ) (c : tupleIndex → ℤ) (hH : ∀ j, 0 < H j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆ Finset.Ico (0 : ℤ) (lengths j : ℤ))
    (hp : 0 < period) (r : tupleIndex → Option α → ZMod period)
    (hsize : ∀ j, (Fintype.card α + 1) * period ≤ H j)
    (hv₀ : (containedProgressionResidueLaw activeB activeDegree lengths H step c positiveLengths hH
      hsubset period hp r hsize).weight v₀ ≠ 0)
    (g : AllocatedLongJetRows B U b S O → ℝ) (hg : Integrable g reference)
    {ε : ℝ} (he : (∫ z, |(containedProgressionResidueLaw activeB activeDegree lengths H step c positiveLengths hH
      hsubset period hp r hsize).mean (fun v => density v z) - g z| ∂reference) ≤ ε)
    (hF : Measurable F) (hbound : ∀ p, ‖F p‖ ≤ 1) :
    ‖actual (containedProgressionResidueLaw activeB activeDegree lengths H step c positiveLengths hH
      hsubset period hp r hsize) - ∫ a₀, ∫ z, (g z : ℂ) * test a₀ z ∂reference ∂frozenSource‖ ≤ ε := by
  let weights := containedProgressionResidueLaw activeB activeDegree lengths H step c positiveLengths hH
    hsubset period hp r hsize
  have hr (v) (hv : weights.weight v ≠ 0) :
      principalResidueLabel period v = principalResidueLabel period v₀ :=
    containedProgressionResidueLaw_label_eq activeB activeDegree lengths H step c positiveLengths hH
      hsubset period hp r hsize v v₀ hv hv₀
  exact allocatedPhysicalCovered_test_comparison_of_l1 B U b hR hσ S x u v₀ rows Q hb o bW d
    s hA hσ1 weights period hperiod hr F g hg he hF hbound

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveShiftRefilteredExpansion
noncomputable section
namespace OAI

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct BigOperators

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {L : ι → Type u}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
  (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded) {e n : ℕ}
  (E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W) (s + 1) e)
  (Q : RationalFilteredNilmanifold
    (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n)
  [TopologicalSpace (ℝ ⊗[ℚ] L a)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L a)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L a)] [T2Space (ℝ ⊗[ℚ] L a)]

theorem refiltered_product_expansion_of_recovered
    (hEF : E.filtration = (pi D).filtration.gradedRefiltration W)
    {p cost : ℝ} {q r : ℕ} (hbase : RefilteredRecoveredExpansionSpec D a W E Q p q r cost) :
    RefilteredProductExpansionSpec D a W E Q p q r cost := by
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
  obtain ⟨P, hP, hPb, Q', hQF, hQb, hQle, hQ, Z, hZF, hZb, _, _, Λ,
    hΛ, hchar, hnormal, hfinite, hindex, l, hl, hin, hout, hV, hbase⟩ := hbase
  refine ⟨P, hP, hPb, Q', hQF, hQb, hQle, hQ, Λ, hΛ, hchar, hnormal,
    hfinite, hindex, l, hl, hin, hout, hV, ?_⟩
  let V := Z₀.withLattice Λ l hl hin hout
  let := V.metricSpace
  dsimp only
  intro J₀ freq hfreq N _ I J _ _ A B label ρ K hρ hK hA hB hAsum hBsum hres hcircle
    S hS hpositive hinvariant g horbit slow middle rat κ hκ hfactor hslow hrat hcoeff hzero hinput
  let F := (pi D).filtration
  let w := fun _ : Unit => 1
  have hπa (j : ℕ) (x : ∀ i, L i) (hx : x ∈ F.layer j) :
      liePiEval (R := ℚ) a x ∈ (D a).filtration.layer j :=
    (mem_pi_layer (fun i => (D i).filtration) j x).mp hx a
  let πz := liePiMap (fun i : I₀ => (liePiEval i.val : (∀ j, L j) →ₗ⁅ℚ⁆ L i.val))
  have hπz (j : ℕ) (x : ∀ i, L i) (hx : x ∈ F.layer j) : πz x ∈ Z.filtration.layer j := by
    rw [hZF]
    exact productRestriction_layers D (fun i : I₀ => i.val) j x hx
  let pa := F.realPolynomialGroupMap (D a).filtration (liePiEval (R := ℚ) a) hπa w
  let pz := F.realPolynomialGroupMap Z.filtration πz hπz w
  let κa := fun h => productProjectionHom D a (κ h)
  let κz := fun h => realificationMap (hnil := F.lowerCentralSeries_eq_bot)
    (hM := Z₀.filtration.lowerCentralSeries_eq_bot) πz (κ h)
  choose b hb using fun h => F.exists_model_refiltered_polynomial W E hEF w
    (fun _ => Nat.zero_lt_one) (middle h) (hcoeff h) (hzero h)
  have hκa (h) : κa h ∈ (D a).realLattice :=
    realificationMap_subgroup _ _ _ (productProjection_lattice D a) (hκ h)
  have hκz (h) : κz h ∈ Z₀.realLattice :=
    productRestriction_realLattice D (fun i : I₀ => i.val) (κ h) (hκ h)
  have hpaOrbit (h) : pa ⟨⟨(piRealOrbit (fun i => (D i).filtration) (g h)).log,
        (piRealOrbit (fun i => (D i).filtration) (g h)).property⟩⟩ =
      ⟨⟨(S h).orbit.log, (S h).orbit.property⟩⟩ := by
    apply NilpotentLieBCHGroup.ext
    apply Subtype.ext
    change VectorPolynomial.map ((realificationLieHom (liePiEval (R := ℚ) a)).toLinearMap.restrictScalars ℚ)
      (piRealOrbit (fun i => (D i).filtration) (g h)).log = (S h).orbit.log
    rw [piRealOrbit_projection_log, horbit]
  have hfactorA (h) : pa (slow h) * pa (middle h) * pa (rat h) *
      (D a).filtration.realification.adaptedConstantGroupHom w (κa h) =
        ⟨⟨(S h).orbit.log, (S h).orbit.property⟩⟩ := by
    have hh := congrArg pa (hfactor h)
    rw [map_mul, map_mul, map_mul, hpaOrbit] at hh
    exact hh
  let ia := fun k => Fintype.equivFin (Σ i, Fin (d i)) ⟨a, k⟩
  have hca (x : ∀ i, L i) (k) : (D a).basis.repr (liePiEval (R := ℚ) a x) k =
      (pi D).basis.repr x (ia k) := productFinBasis_repr_component D x a k
  have hcz (x : ∀ i, L i) (k) : Z.basis.repr (πz x) k =
      (pi D).basis.repr x (productRestrictionIndex (d := d) (fun i : I₀ => i.val) k) := by
    rw [hZb]
    exact productRestriction_coordinates D (fun i : I₀ => i.val) x k
  have hslowA (h) : (D a).filtration.PolynomialSlowBound (D a).basis w
      (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (pa (slow h)) :=
    realPolynomialGroupMap_slow (pi D).basis (D a).basis (liePiEval (R := ℚ) a) ia hca
      F (D a).filtration hπa w _ _ (slow h) (hslow h)
  have hratA (h) : (D a).filtration.PolynomialRationalGrid (D a).basis w q (pa (rat h)) :=
    realPolynomialGroupMap_rational (pi D).basis (D a).basis (liePiEval (R := ℚ) a) ia hca
      F (D a).filtration hπa w q (rat h) (hrat h)
  have hslowZ (h) : Z.filtration.PolynomialSlowBound Z.basis w
      (fun _ => (N : ℝ)) (Real.exp ((p + 2) ^ r)) (pz (slow h)) :=
    realPolynomialGroupMap_slow (pi D).basis Z.basis πz
      (productRestrictionIndex (d := d) (fun i : I₀ => i.val)) hcz F Z.filtration hπz w _ _
      (slow h) (hslow h)
  have hratZ (h) : Z.filtration.PolynomialRationalGrid Z.basis w q (pz (rat h)) :=
    realPolynomialGroupMap_rational (pi D).basis Z.basis πz
      (productRestrictionIndex (d := d) (fun i : I₀ => i.val)) hcz F Z.filtration hπz w q
      (rat h) (hrat h)
  have hmiddleA (h x) : (D a).filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ))
      (pa (middle h)) = realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := (D a).filtration.lowerCentralSeries_eq_bot) (refilteredComponentMap D W a)
        (E.filtration.realification.polynomialOrbitEval w x (b h)) :=
    F.refiltered_polynomial_projection W E w (D a).filtration (liePiEval (R := ℚ) a) hπa
      (middle h) (b h) (hb h) x
  have hmapz : πz.comp H.incl = liePiMap (fun i : I₀ => refilteredComponentMap D W i.val) := by
    ext x i
    rfl
  have hmiddleZ (h x) : Z.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ))
      (pz (middle h)) = realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := Z.filtration.lowerCentralSeries_eq_bot)
        (liePiMap (fun i : I₀ => refilteredComponentMap D W i.val))
        (E.filtration.realification.polynomialOrbitEval w x (b h)) := by
    have hh := F.refiltered_polynomial_projection W E w Z.filtration πz hπz
      (middle h) (b h) (hb h) x
    rw [hmapz] at hh
    exact hh
  let gz := fun h => piRealOrbit (fun i : I₀ => (D i.val).filtration) (fun i : I₀ => g h i.val)
  let fz := fun h x => Z₀.filtration.realification.polynomialOrbitEval w x (gz h)
  have hfactorZ (h x) : Z.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (pz (slow h)) *
      realificationMap (hnil := E.filtration.lowerCentralSeries_eq_bot)
        (hM := Z.filtration.lowerCentralSeries_eq_bot)
        (liePiMap (fun i : I₀ => refilteredComponentMap D W i.val))
        (E.filtration.realification.polynomialOrbitEval w x (b h)) *
      Z.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) (pz (rat h)) * κz h = fz h x := by
    rw [← hmiddleZ h x]
    have hh := congrArg (fun v => Z.filtration.adaptedPolynomialRealValueHom w
      (fun i => (x i : ℝ)) (pz v)) (hfactor h)
    simp only [map_mul] at hh
    have hc : pz (F.realification.adaptedConstantGroupHom w (κ h)) =
        Z.filtration.realification.adaptedConstantGroupHom w (κz h) :=
      F.realPolynomialGroupMap_constant Z.filtration πz hπz w (κ h)
    rw [hc, adaptedPolynomialRealValueHom_constant] at hh
    refine hh.trans ?_
    apply NilpotentLieBCHGroup.ext
    change eval₂ (fun i => (x i : ℝ))
      (VectorPolynomial.map ((realificationLieHom πz).toLinearMap.restrictScalars ℚ)
        (piRealOrbit (fun i => (D i).filtration) (g h)).log) = _
    rw [productRestriction_piRealOrbit_log]
    exact congrArg NilpotentLieBCHGroup.coord
      (Z₀.filtration.realification.polynomialOrbitRealEval_integer w (gz h) x)
  exact hbase freq hfreq N A B label hρ hK hA hB hAsum hBsum hres hcircle S hS hpositive hinvariant
    (fun h => pa (slow h)) (fun h => pa (middle h)) (fun h => pa (rat h)) κa b
    hκa hfactorA hslowA hratA hmiddleA (fun h => pz (slow h)) (fun h => pz (rat h))
    κz fz hκz hfactorZ hslowZ hratZ hinput

end Erdos3.RationalFilteredNilmanifold

end

section

universe u

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem exists_controlled_refiltered_product_expansion (s r : ℕ) :
    ∃ A B : ℕ, 2 ≤ A ∧ 2 ≤ B ∧ ∀ {ι : Type u} [Fintype ι] [DecidableEq ι]
      {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
      [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
      [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
      {κ : Type*} [Fintype κ] {d : ι → ℕ}
      (D : ∀ i, RationalFilteredNilmanifold (L i) (s + 1) (d i)) (a : ι)
      (w : ∀ i, Fin (d i) → ℕ)
      (hF : ∀ i j, (D i).filtration.layer j =
        Submodule.span ℚ ((D i).basis '' {b | j ≤ w i b}))
      (W : LieSubalgebra ℚ (pi D).filtration.AssociatedGraded)
      (v₀ : κ → (pi D).filtration.AssociatedGraded)
      (_hspan : Submodule.span ℚ (Set.range v₀) = W.toSubmodule) {p : ℝ},
      1 ≤ p → (Fintype.card ι : ℝ) ≤ p → (∀ i, (D i).GeometryComplexityLE p) →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i b, rationalLogHeight (((pi D).filtration.associatedGradedBasis (pi D).basis
        (productBasisWeight w) (pi_layer_span D w hF)).repr (v₀ i) b) ≤ p) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp p →
      ∃ E : RationalFilteredNilmanifold ((pi D).filtration.gradedRefiltrationSubalgebra W)
          (s + 1) (finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W)),
        E.filtration = (pi D).filtration.gradedRefiltration W ∧
        E.lattice = (pi D).lattice.comap
          (NilpotentLieBCHGroup.map
            (hnil := ((pi D).filtration.gradedRefiltration W).lowerCentralSeries_eq_bot)
            ((pi D).filtration.gradedRefiltrationSubalgebra W).incl) ∧
        E.GeometryComplexityLE ((p + A) ^ A) ∧
        ∃ n : ℕ, n ≤ finrank ℚ ((pi D).filtration.gradedRefiltrationSubalgebra W) ∧
          ∃ Q : RationalFilteredNilmanifold
              (((pi D).filtration.gradedRefiltrationSubalgebra W) ⧸ E.filtration.layerIdeal (s + 1)) s n,
            Q.filtration = E.filtration.quotientTop ∧
            Q.lattice = E.lattice.map
              (E.filtration.quotientStepHom (E.filtration.layerIdeal (s + 1)) le_rfl) ∧
            Q.GeometryComplexityLE ((p + A) ^ A) ∧
            (nativeRefilteredTarget D a W E Q).GeometryComplexityLE ((p + A) ^ A) ∧
            RefilteredProductExpansionSpec D a W E Q p q r (((p + A) ^ A + B) ^ B) := by
  obtain ⟨A, B, hA, hB, hmodels⟩ := exists_controlled_refiltered_recovered_expansion s r
  refine ⟨A, B, hA, hB, ?_⟩
  intro ι _ _ L _ _ _ _ _ _ κ _ d D a w hF W v₀ hspan p hp hι hD hκ hv q hq hqp
  obtain ⟨E, hEF, hEL, hE, n, hn, Q, hQF, hQL, hQ, htarget, hbase⟩ :=
    hmodels D a w hF W v₀ hspan hp hι hD hκ hv q hq hqp
  exact ⟨E, hEF, hEL, hE, n, hn, Q, hQF, hQL, hQ, htarget,
    refiltered_product_expansion_of_recovered D a W E Q hEF hbase⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.PositiveShiftBasis

open Module RationalFilteredNilmanifold NilpotentLieFiltration
open scoped TensorProduct

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff
attribute [local instance_reducible] optionLieSpace

theorem exists_common_refiltered_expansion (s r : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CommonRefilteredExpansionSpec s r C := by
  classical
  obtain ⟨c, k, _, _, hmodels⟩ := exists_controlled_refiltered_product_expansion s r
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (P + (P + Polynomial.C k) ^ k)
  refine ⟨C, hC, ?_⟩
  dsimp only [CommonRefilteredExpansionSpec]
  intro N _ q a J B L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E A R anchor H p F hp hqp hD hE
  let T := B.anchoredFactors D E
  let t := productExpansionBudget p
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨ht, hpt, hsq⟩ := productExpansionBudget_bounds hp0
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hpi : p ≤ 2 * p + 2 := by linarith
  have hm : (B.count : ℝ) ≤ p :=
    (Nat.cast_le.mpr B.count_le_dim).trans (B.geometry.1.trans hqp)
  have hcard : (Fintype.card (Option (Option (Fin B.count) ⊕ Fin B.count)) : ℝ) ≤ 2 * p + 2 := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    linarith
  have hgeometry (i) : (T i).GeometryComplexityLE p := B.anchoredFactors_geometry D E hqp hD hE i
  have hprod : (pi T).GeometryComplexityLE ((2 * p + 4) ^ 2) := by
    convert pi_geometry T (by linarith : 0 ≤ 2 * p + 2) hcard
      (fun i => (hgeometry i).mono (T i) hpi) using 1
    ring
  have hcardt : (Fintype.card (Option (Option (Fin B.count) ⊕ Fin B.count)) : ℝ) ≤ t := by
    dsimp [t, productExpansionBudget]
    nlinarith [sq_nonneg (2 * p + 3)]
  have hspanning :
      (Fintype.card (Σ i, Fin (B.anchoredDimension d e i)) : ℝ) ≤ t := by
    simpa only [Fintype.card_fin] using hprod.1.trans hsq
  have hbud : (t + c) ^ c + ((t + c) ^ c + k) ^ k ≤ (t + C) ^ C := by
    simpa [P, X, Polynomial.eval₂_pow] using hbudget t ht0
  have hgeom : (t + c) ^ c ≤ (t + C) ^ C := by
    have : 0 ≤ ((t + c) ^ c + k) ^ k := by positivity
    linarith
  have hcost : ((t + c) ^ c + k) ^ k ≤ (t + C) ^ C := by
    have : 0 ≤ (t + c) ^ c := by positivity
    linarith
  obtain ⟨U, hUF, hUL, hU, n, hn, Q, hQF, hQL, hQ, htarget, hexp⟩ :=
    hmodels T none F.weight F.adapted F.subalgebra F.spanning F.span_eq
      (by dsimp [t]; linarith) hcardt (fun i => (hgeometry i).mono (T i) hpt) (by simpa only [Fintype.card_fin] using hspanning)
      (fun i j => (F.height i j).trans hpt) F.denominator F.denominator_pos
      (F.denominator_bound.trans (Real.exp_le_exp.mpr hpt))
  exact ⟨U, hUF, hUL, hU.mono U hgeom, n, hn, Q, hQF, hQL, hQ.mono Q hgeom,
    htarget.mono (nativeRefilteredTarget T none F.subalgebra U Q) hgeom,
    ((t + c) ^ c + k) ^ k, by positivity, hcost, hexp⟩

end Erdos3.PositiveShiftBasis

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedRefinedSpatialData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

theorem allocatedGoodKernel_refined_spatial_data {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E T η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B α O P E T) ≤ S.value) :
    ∃ (modulus : ℕ) (_hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (refined : ℕ) (hRefined : 0 < refined), modulus ∣ refined →
      (refined : ℝ) ≤ Real.exp T →
      ∃ hsize : ∀ d, (Fintype.card α+1)*refined ≤ lengths d,
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined),
      ∃ (reference : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
        principalResidueLabel refined reference = r ∧
        (∀ v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue j) ∧
        ∀ z : AllocatedLongJetRows B U b S O,
        |(allocatedLongResidueWeights B U b S refined hRefined r hsize).mean
            (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a) *
              allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) -
          allocatedLongJetProxy B U b S x u rows s hA modulus residue z| ≤ η := by
  have hcoefficient : Real.exp (allocatedKernelReplacementLog (G := G) B α O P
      (allocatedJointAccuracyLog (G := G) B α O P E)) ≤ S.value :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans hlarge
  obtain ⟨hε, _, hεe⟩ := allocatedJointAccuracy_spec (G := G) B α O hP hMP hη hη1 hηE
  have he := allocatedJointAccuracyLog_nonneg (G := G) B α O hP hE
  obtain ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, hcompare⟩ :=
    allocatedGoodKernel_refined_principal_comparison B U b hR hσ S x rows hM selection hx
      hq hinj hrows hσ1 hP he hε hMP hRP hRi hσi hcount hεe hcoefficient
  refine ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, ?_⟩
  intro refined hRefined hdiv hbound
  have htuple := (allocatedRefinedJointLengthLog_spec (G := G) B α O
    hP hE hT hbound hMP hη hηE hlarge).2
  obtain ⟨hsize, hsmall, herror⟩ :=
    allocatedRefinedJointTupleCutoff_spec B U b S O hP hM hη hη1 (le_refl refined) htuple
  refine ⟨hsize, ?_⟩
  intro u r
  obtain ⟨reference, href⟩ := exists_allocatedLongResidueReference B U b S refined hRefined r hsize
  obtain ⟨residue, hr, he⟩ := hcompare refined hRefined hdiv u r hsize hsmall
  exact ⟨reference, residue, href, hr, fun z => (he z).trans herror⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedStrideRefinedStatement
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

theorem allocatedGoodKernel_stride_refined_spatial_data {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E T η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B α O P E
      ((m+1 : ℕ)*P + Fintype.card X*T)) ≤ S.value) :
    ∃ (modulus : ℕ) (_hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (q : X → ℕ), (∀ d, 0 < q d) → (∀ d, (q d : ℝ) ≤ Real.exp T) →
      let refined := residueRefinedPeriod modulus q
      ∃ hRefined : 0 < refined,
      (∀ d, q d * modulus ∣ refined) ∧
      (refined : ℝ) ≤ Real.exp ((m+1 : ℕ)*P + Fintype.card X*T) ∧
      ∃ hsize : ∀ d, (Fintype.card α+1)*refined ≤ lengths d,
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined),
      ∃ (reference : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
        principalResidueLabel refined reference = r ∧
        (∀ v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue j) ∧
        ∀ z : AllocatedLongJetRows B U b S O,
        |(allocatedLongResidueWeights B U b S refined hRefined r hsize).mean
            (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a) *
              allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) -
          allocatedLongJetProxy B U b S x u rows s hA modulus residue z| ≤ η := by
  have hbudget : 0 ≤ (m+1 : ℕ)*(P : ℝ) + Fintype.card X*T := by positivity
  obtain ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, hdata⟩ :=
    allocatedGoodKernel_refined_spatial_data B U b hR hσ S x rows hM selection hx
      hq hinj hrows hσ1 hP hE hbudget hη hη1 hMP hRP hRi hσi hcount hηE hlarge
  refine ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, ?_⟩
  intro q hqpos hqbound
  dsimp only
  have hRefined := residueRefinedPeriod_pos hm q hqpos
  have hmod : (modulus : ℝ) ≤ Real.exp ((m+1 : ℕ)*P) := by
    calc
      _ ≤ (M : ℝ)^(m+1) := by exact_mod_cast hmB
      _ ≤ Real.exp P ^ (m+1) := pow_le_pow_left₀ (Nat.cast_nonneg M) hMP _
      _ = _ := (Real.exp_nat_mul P (m+1)).symm
  have hbound := residueRefinedPeriod_exp_bound modulus q hmod hqbound
  have hdiv : modulus ∣ residueRefinedPeriod modulus q :=
    ⟨∏ d, q d, rfl⟩
  exact ⟨hRefined, stride_mul_dvd_residueRefinedPeriod modulus q, hbound,
    hdata _ hRefined hdiv hbound⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (X : Type*) [Fintype X]

def allocatedStrideRefinedStatement (M : ℕ) (selection : α ↪ G)
    (hσ1 : ∀ j, σ j ≤ 1) (P T η : ℝ) : Prop :=
    ∃ (modulus : ℕ) (_hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (q : X → ℕ), (∀ d, 0 < q d) → (∀ d, (q d : ℝ) ≤ Real.exp T) →
      let refined := residueRefinedPeriod modulus q
      ∃ hRefined : 0 < refined,
      (∀ d, q d * modulus ∣ refined) ∧
      (refined : ℝ) ≤ Real.exp ((m+1 : ℕ)*P + Fintype.card X*T) ∧
      ∃ hsize : ∀ d, (Fintype.card α+1)*refined ≤ lengths d,
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (r : PrincipalTupleIndex (fun a : {a // ¬grid a} => B a.val)
          (fun a => layerSamplerDegree I n a.val) → Option α → ZMod refined),
      ∃ (reference : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
        principalResidueLabel refined reference = r ∧
        (∀ v, (allocatedLongResidueWeights B U b S refined hRefined r hsize).weight v ≠ 0 → ∀ j,
          integerResidueMatrix (allocatedNonkernelJetMatrix B U b S x u rows j v) modulus = residue j) ∧
        ∀ z : AllocatedLongJetRows B U b S O,
        |(allocatedLongResidueWeights B U b S refined hRefined r hsize).mean
            (fun v => (∏ a, allocatedLongJetOutputScale B U b S (O := O) a) *
              allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z) -
          allocatedLongJetProxy B U b S x u rows s hA modulus residue z| ≤ η

theorem allocatedStrideRefinedStatement_of_data {M : ℕ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection (1/(M : ℝ)) M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) (hσ1 : ∀ j, σ j ≤ 1)
    {P E T η : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hT : 0 ≤ T) (hη : 0 < η) (hη1 : η ≤ 1)
    (hMP : (M : ℝ) ≤ Real.exp P) (hRP : ∀ j, R j ≤ Real.exp P)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ)+1 ≤ Real.exp P)
    (hηE : η⁻¹ ≤ Real.exp E)
    (hlarge : Real.exp (allocatedRefinedJointLengthLog (G := G) B α O P E
      ((m+1 : ℕ)*P + Fintype.card X*T)) ≤ S.value) :
    allocatedStrideRefinedStatement B U b hR hσ S x rows X M selection hσ1 P T η := by
  exact allocatedGoodKernel_stride_refined_spatial_data B U b hR hσ S x rows X
    hM selection hx hq hinj hrows hσ1 hP hE hT hη hη1 hMP hRP hRi hσi hcount hηE hlarge

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedTailProfileIdentity
noncomputable section
namespace OAI

section

namespace Erdos3
open MeasureTheory
open scoped NNReal

variable {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
  {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
  (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)]
  (sets : ∀ d, O d → Finset α)

noncomputable def partitionedSlicedRegularizedIdeal
    (ρ : ℝ≥0)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ) : ((Σ d, O d) → ℝ) → ℝ :=
  regularizedImageDensity (jointBooleanSource (fun d : {d // ¬P d} => h d.val))
    (fun x => partitionedIdealMap h P sets z (fun i => center i + width i * x i)) ρ

theorem partitionedSlicedIdealMap_measurable {Ω : Type*} [MeasurableSpace Ω]
    (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j))
    (center width : Ω → PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (hb : ∀ i, Measurable (fun a => center a i)) (hw : ∀ i, Measurable (fun a => width a i)) :
    Measurable (fun p : Ω ×
      (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) =>
      partitionedIdealMap h P sets (z p.1) (fun i => center p.1 i + width p.1 i * p.2 i)) := by
  let _ : Fintype D := inferInstance
  let _ : Fintype G := inferInstance
  let _ : Fintype Z := inferInstance
  let _ : DecidablePred P := inferInstance
  let _ : ∀ index, Fintype (O index) := inferInstance
  have hi : Measurable (fun p : Ω ×
      (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) =>
      (p.1, fun i => center p.1 i + width p.1 i * p.2 i)) :=
    measurable_fst.prodMk (Measurable.of_eval (fun i =>
      ((hb i).comp measurable_fst).add (((hw i).comp measurable_fst).mul
        ((measurable_pi_apply i).comp measurable_snd))))
  exact (partitionedIdealMap_measurable h P sets z hz).comp
    (f := fun p : Ω ×
      (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) =>
      (p.1, fun i => center p.1 i + width p.1 i * p.2 i)) hi

theorem partitionedSlicedRegularizedIdeal_measurable {Ω : Type*} [MeasurableSpace Ω]
    (ρ : ℝ≥0) (z : Ω → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (hz : ∀ j, Measurable (fun a => z a j))
    (center width : Ω → PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (hb : ∀ i, Measurable (fun a => center a i)) (hw : ∀ i, Measurable (fun a => width a i)) :
    Measurable (fun p : Ω × ((Σ d, O d) → ℝ) =>
      partitionedSlicedRegularizedIdeal h P sets ρ (center p.1) (width p.1) (z p.1) p.2) :=
  conditionalRegularizedDensity_measurable _ _
    (partitionedSlicedIdealMap_measurable h P sets z hz center width hb hw) ρ

theorem partitionedSlicedIdealMap_measurable_fixed
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ) :
    Measurable (fun x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ => partitionedIdealMap h P sets z (fun i => center i + width i * x i)) := by
  have hm := partitionedSlicedIdealMap_measurable (Ω := Unit) h P sets (fun _ => z)
    (fun _ => measurable_const) (fun _ => center) (fun _ => width)
    (fun _ => measurable_const) (fun _ => measurable_const)
  exact hm.comp (f := fun x : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ => ((), x))
    (measurable_const.prodMk measurable_id)

theorem partitionedSlicedRegularizedIdeal_probability (ρ : ℝ≥0) (hρ : 0 < ρ)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ) :
    (∀ x, 0 ≤ partitionedSlicedRegularizedIdeal h P sets ρ center width z x) ∧
    Integrable (partitionedSlicedRegularizedIdeal h P sets ρ center width z) ∧
    (∫ x, partitionedSlicedRegularizedIdeal h P sets ρ center width z x) = 1 := by
  apply regularizedImageDensity_probability _ _ _ ρ hρ
  exact partitionedSlicedIdealMap_measurable_fixed h P sets center width z

theorem partitionedSlicedRegularizedIdeal_bounds (ρ : ℝ≥0) (hρ : 0 < ρ)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ) :
    (∀ x, partitionedSlicedRegularizedIdeal h P sets ρ center width z x ∈
      Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    LipschitzWith (affineProductProfileLip (Σ d, O d) ρ)
      (partitionedSlicedRegularizedIdeal h P sets ρ center width z) := by
  apply regularizedImageDensity_bounds _ _ _ ρ hρ
  exact partitionedSlicedIdealMap_measurable_fixed h P sets center width z

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

variable {D G : Type*} [Fintype D] [Fintype G]
  {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (P : D → Prop)

noncomputable def activeTailRescale (τ : D → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ)
    (j : ActiveProfileCoefficientIndex G B h P) : ℝ :=
  nonprincipalDilation Subtype.val (canonicalPrincipalExponent h j.1.val) (τ j.1.val) j.2 * r j

theorem activeTailRescale_principal (τ : D → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) (d : {d // ¬P d}) (b : B d.val) :
    activeTailRescale h P τ r ⟨d, principalCoefficientSlot h d.val b⟩ =
      r ⟨d, principalCoefficientSlot h d.val b⟩ := by
  unfold activeTailRescale
  rw [nonprincipalDilation_principal Subtype.val (canonicalPrincipalExponent h d.val)
    (τ d.val) _ b rfl, one_mul]

theorem activeTailRescale_constant (τ : D → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) (d : {d // ¬P d}) :
    activeTailRescale h P τ r ⟨d, constantCoefficientSlot _ _⟩ =
      r ⟨d, constantCoefficientSlot _ _⟩ := by
  unfold activeTailRescale
  rw [nonprincipalDilation_zero Subtype.val (canonicalPrincipalExponent h d.val)
    (τ d.val) _ rfl, one_mul]

theorem activeTailRescale_abs_le (τ : D → ℝ) (hτ : ∀ d, |τ d| ≤ 1)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) (hr : ∀ j, |r j| ≤ 1)
    (j : ActiveProfileCoefficientIndex G B h P) : |activeTailRescale h P τ r j| ≤ 1 := by
  have hd : |nonprincipalDilation Subtype.val (canonicalPrincipalExponent h j.1.val)
      (τ j.1.val) j.2| ≤ 1 := by
    unfold nonprincipalDilation
    split_ifs
    · exact hτ _
    · norm_num
  unfold activeTailRescale
  rw [abs_mul]
  exact (mul_le_mul hd (hr j) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem activeTailRescale_measurable_comp {Ω : Type*} [MeasurableSpace Ω]
    (τ : D → ℝ) (r : Ω → ActiveProfileCoefficientIndex G B h P → ℝ)
    (hr : ∀ j, Measurable (fun a => r a j)) (j : ActiveProfileCoefficientIndex G B h P) :
    Measurable (fun a => activeTailRescale h P τ (r a) j) :=
  measurable_const.mul (hr j)

theorem partitionedIdealMap_activeTailRescale {Z α : Type*}
    [Fintype α] [DecidableEq α] [DecidablePred P]
    {O : {d // ¬P d} → Type*} (sets : ∀ d, O d → Finset α)
    (τ : D → ℝ) (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) :
    partitionedIdealMap h P sets (profileNoiseWithActive h P z (activeTailRescale h P τ r)) =
      partitionedIdealMap h P sets (profileNoiseWithActive h P z r) := by
  have hc : partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B))
      (profileNoiseWithActive h P z (activeTailRescale h P τ r)) =
      partitionedProfilePrincipal h P (unitProfilePrincipalSize (B := B)) (profileNoiseWithActive h P z r) := by
    funext d b
    simp only [partitionedProfilePrincipal, profileNoiseWithActive_active, activeTailRescale_principal]
  have hb : partitionedProfileConstant h P (fun _ => 1 / 4)
      (profileNoiseWithActive h P z (activeTailRescale h P τ r)) =
      partitionedProfileConstant h P (fun _ => 1 / 4) (profileNoiseWithActive h P z r) := by
    funext d
    simp only [partitionedProfileConstant, profileNoiseWithActive_active, activeTailRescale_constant]
  unfold partitionedIdealMap
  rw [hc, hb]

theorem partitionedRegularizedIdeal_activeTailRescale {Z α : Type*}
    [Fintype α] [DecidableEq α] [DecidablePred P]
    {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
    (δ : ℝ≥0) (τ : D → ℝ) (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) :
    partitionedRegularizedIdeal h P sets δ (profileNoiseWithActive h P z (activeTailRescale h P τ r)) =
      activeProfileIdeal Z h P sets δ r := by
  unfold activeProfileIdeal partitionedRegularizedIdeal
  rw [partitionedIdealMap_activeTailRescale, partitionedIdealMap_withActive_eq]

theorem boundedProfileWidth_noise_rescale (d : D) (ρ γ ε σ t v : ℝ) (ht : t ≠ 0)
    (e : SamplerCoefficientSlot G B h d) :
    coefficientProfileWidth (principalCoefficientSlots h d) (constantCoefficientSlot _ _)
        ρ γ (t * ε) e * (nonprincipalDilation Subtype.val (canonicalPrincipalExponent h d) (σ / t) e * v) =
      coefficientProfileWidth (principalCoefficientSlots h d) (constantCoefficientSlot _ _)
        ρ γ (σ * ε) e * v := by
  classical
  by_cases hz : e = constantCoefficientSlot _ _
  · rw [nonprincipalDilation_zero Subtype.val (canonicalPrincipalExponent h d)
      (σ / t) e (congrArg Subtype.val hz)]
    simp only [coefficientProfileWidth, hz, ite_true, one_mul]
  · by_cases hp : e ∈ principalCoefficientSlots h d
    · obtain ⟨b, hb⟩ := (mem_principalCoefficientSlots h d e).mp hp
      rw [nonprincipalDilation_principal Subtype.val (canonicalPrincipalExponent h d)
        (σ / t) e b (congrArg Subtype.val hb.symm)]
      simp only [coefficientProfileWidth, hz, hp, ite_false, ite_true, one_mul]
    · rw [nonprincipalDilation_mem Subtype.val (canonicalPrincipalExponent h d) (σ / t) e
        ((bounded_mem_nonprincipalCoefficientSlots h d e).mpr ⟨hz, hp⟩)]
      simp only [coefficientProfileWidth, hz, hp, ite_false]
      field_simp [ht]

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped NNReal

variable {D G α : Type*} [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
  (Z : Type*) [Fintype Z] {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
  (P : D → Prop) [DecidablePred P]
  {O : {d // ¬P d} → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)

noncomputable def activeSlicedProfileIdeal (ρ : ℝ≥0)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) : ((Σ d, O d) → ℝ) → ℝ :=
  partitionedSlicedRegularizedIdeal h P sets ρ center width
    (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)

theorem activeSlicedProfileIdeal_measurable (ρ : ℝ≥0)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    Measurable (Function.uncurry (activeSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width)) := by
  apply partitionedSlicedRegularizedIdeal_measurable h P sets ρ _ _
    (fun _ => center) (fun _ => width) (fun _ => measurable_const) (fun _ => measurable_const)
  intro j
  exact profileNoiseWithActive_measurable h P (fun _ _ => 0) id
    (fun _ => measurable_const) (fun i => measurable_pi_apply i) j

noncomputable def activeAveragedSlicedProfileIdeal (ρ : ℝ≥0)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    ((Σ d, O d) → ℝ) → ℝ :=
  densityMixture (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))
    (activeSlicedProfileIdeal Z h P sets ρ center width)

theorem activeAveragedSlicedProfileIdeal_spec (ρ : ℝ≥0) (hρ : 0 < ρ)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ) :
    (∀ v, activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width v ∈
      Set.Icc (0 : ℝ) (ρ⁻¹ ^ Fintype.card (Σ d, O d) : ℝ≥0)) ∧
    LipschitzWith (affineProductProfileLip (Σ d, O d) ρ)
      (activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width) ∧
    Integrable (activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width) ∧
    (∫ v, activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets ρ center width v) = 1 := by
  have hm := activeSlicedProfileIdeal_measurable (G := G) (B := B) Z h P sets ρ center width
  have hb := densityMixture_uniform_bound (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))
    (activeSlicedProfileIdeal Z h P sets ρ center width) (ρ⁻¹ ^ Fintype.card (Σ d, O d))
    (affineProductProfileLip (Σ d, O d) ρ)
    (fun v => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun r => partitionedSlicedRegularizedIdeal_bounds h P sets ρ hρ center width
      (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)))
  have hp := densityMixture_probability_density
    (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)) volume
    (activeSlicedProfileIdeal Z h P sets ρ center width) hm
    (Filter.Eventually.of_forall (fun r => partitionedSlicedRegularizedIdeal_probability h P sets ρ hρ center width
      (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)))
  exact ⟨hb.1, hb.2, hp.2.1, hp.2.2⟩

theorem partitionedSlicedRegularizedIdeal_activeTailRescale (ρ : ℝ≥0)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
    (τ : D → ℝ) (z : PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (r : ActiveProfileCoefficientIndex G B h P → ℝ) :
    partitionedSlicedRegularizedIdeal h P sets ρ center width
        (profileNoiseWithActive h P z (activeTailRescale h P τ r)) =
      activeSlicedProfileIdeal Z h P sets ρ center width r := by
  let _ : Fintype Z := inferInstance
  unfold activeSlicedProfileIdeal partitionedSlicedRegularizedIdeal
  rw [partitionedIdealMap_activeTailRescale, partitionedIdealMap_withActive_eq]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal

noncomputable def activeTailProfileSample {W D G Z α : Type*}
    [Fintype D] [Fintype G] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ)
    (P : D → Prop) [DecidablePred P] (extra : G → Option α → Z)
    {O : {d // ¬P d} → Type*} (sets : ∀ d, O d → Finset α) (R : D → ℝ) (s : ℝ) (τ : D → ℝ)
    (z : W → PartitionedProfileNoiseIndex G Z α B h P → ℝ)
    (p : (W × (ActiveProfileCoefficientIndex G B h P → ℝ)) ×
      (PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)) :
    W × ((Σ d, O d) → ℝ) :=
  (p.1.1, partitionedAllocatedProfileJet h P extra sets R s
    (profileNoiseWithActive h P (z p.1.1) (activeTailRescale h P τ p.1.2)) p.2)

theorem exists_active_tail_profile_comparison
    {W D G Z α : Type*} [MeasurableSpace W]
    [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := O) (α := α) h
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T (ε / 2) ∧
      let t := booleanMassPerturbationScale (B := B) (O := O) (α := α)
        (Z ⊕ (Σ d, SamplerCoefficientSlot G B h d)) h
        (unitProfilePrincipalSize (B := B)) (fun d => 2 * unitProfilePrincipalSize (B := B) d)
        A T degree 1 (ε / 2)
      0 < t ∧ t ≤ 1 ∧
      ∀ (P : D → Prop) [DecidablePred P],
      ∀ (extra : G → Option α → Z) (sets : ∀ d : {d // ¬P d}, O d.val → Finset α),
      (∀ d, Function.Injective (sets d)) → (∀ d o, (sets d o).card ≤ h d.val) →
      ∀ block : ∀ d : {d // ¬P d}, O d.val → B d.val,
      (∀ d, Function.Injective (block d)) →
      ∀ τ : D → ℝ, (∀ d, |τ d| ≤ 1) →
      ∀ z : W → PartitionedProfileNoiseIndex G Z α B h P → ℝ,
      (∀ j, Measurable (fun a => z a j)) →
      ∀ s : ℝ, |s| ≤ t → ∀ μ : Measure W, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      ∀ R : D → ℝ, ∀ f : W × ((Σ d : {d // ¬P d}, O d.val) → ℝ) → ℝ,
      Measurable f → (∀ p, ‖f p‖ ≤ 1) →
      |(∫ p, activeAveragedProfileIdeal (G := G) (B := B) Z h P sets δ p.2 *
          f (p.1, fun o => R o.1.val * p.2 o) ∂μ.prod volume) -
        ∫ p, f (activeTailProfileSample h P extra sets R s τ z p)
          ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod
            (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε := by
  classical
  obtain ⟨δ, hδ, hδ1, hδeq, ht, ht1, _⟩ := exists_uniform_regularized_profile_comparison
    (Ω := W) (G := G) (Z := Z) (B := B) (O := O) (α := α)
    h hh ψ hψ hrange hzero hone A T hLip hTransition hdegree hε
  refine ⟨δ, hδ, hδ1, hδeq, ht, ht1, ?_⟩
  intro P instP extra sets hsets hcard block hblock τ hτ z hz s hs μ hμ hbox R f hf hfb
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨δ', _, _, hδ'eq, _, _, hcomp⟩ := exists_uniform_regularized_profile_comparison
    (Ω := W × (ActiveProfileCoefficientIndex G B h P → ℝ))
    (G := G) (Z := Z) (B := B) (O := O) (α := α)
    h hh ψ hψ hrange hzero hone A T hLip hTransition hdegree hε
  have hsame : δ' = δ := NNReal.coe_injective (hδ'eq.trans hδeq.symm)
  subst δ'
  let ζ := fun p : W × (ActiveProfileCoefficientIndex G B h P → ℝ) =>
    profileNoiseWithActive h P (z p.1) (activeTailRescale h P τ p.2)
  have hζ (j : PartitionedProfileNoiseIndex G Z α B h P) : Measurable (fun p => ζ p j) :=
    profileNoiseWithActive_measurable h P
      (fun p : W × (ActiveProfileCoefficientIndex G B h P → ℝ) => z p.1)
      (fun p => activeTailRescale h P τ p.2)
      (fun i => (hz i).comp measurable_fst)
      (activeTailRescale_measurable_comp h P τ Prod.snd
        (fun i => (measurable_pi_apply i).comp measurable_snd)) j
  have hζbox : ∀ᵐ p ∂μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)),
      ∀ j, |ζ p j| ≤ 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hbox,
      Measure.quasiMeasurePreserving_snd.ae
        (unitCoefficientSource_abs_le (ActiveProfileCoefficientIndex G B h P))] with p hp hr
    exact profileNoiseWithActive_abs_le h P (z p.1) (activeTailRescale h P τ p.2) hp
      (activeTailRescale_abs_le h P τ hτ p.2 hr)
  let f' := fun p : (W × (ActiveProfileCoefficientIndex G B h P → ℝ)) ×
      ((Σ d : {d // ¬P d}, O d.val) → ℝ) => f (p.1.1, p.2)
  have hf' : Measurable f' := hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have he := hcomp P extra sets hsets hcard block hblock ζ hζ s hs
    (μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))) inferInstance
    hζbox R f' hf' (fun p => hfb (p.1.1, p.2))
  simp only [ζ, partitionedRegularizedIdeal_activeTailRescale] at he
  let Φ := fun p : W × ((Σ d : {d // ¬P d}, O d.val) → ℝ) =>
    f (p.1, fun o => R o.1.val * p.2 o)
  have hΦ : Measurable Φ := by
    apply hf.comp
    apply measurable_fst.prodMk
    apply Measurable.of_eval
    intro o
    exact measurable_const.mul ((measurable_pi_apply o).comp measurable_snd)
  have havg := retained_coefficient_density_average μ
    (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P)) volume
    (activeProfileIdeal Z h P sets δ) (activeProfileIdeal_measurable Z h P sets δ)
    (fun r => partitionedRegularizedIdeal_probability h P sets δ hδ
      (profileNoiseWithActive (Z := Z) h P (fun _ => 0) r)) Φ hΦ
    (fun p => hfb (p.1, fun o => R o.1.val * p.2 o))
  change |(∫ p : (W × (ActiveProfileCoefficientIndex G B h P → ℝ)) ×
      ((Σ d : {d // ¬P d}, O d.val) → ℝ),
      activeProfileIdeal Z h P sets δ p.1.2 p.2 * Φ (p.1.1, p.2)
      ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod volume) -
      ∫ p, f (activeTailProfileSample h P extra sets R s τ z p)
        ∂(μ.prod (unitCoefficientSource (ActiveProfileCoefficientIndex G B h P))).prod
          (jointBooleanSource (fun d : {d // ¬P d} => h d.val))| ≤ ε at he
  rw [havg] at he
  exact he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

variable {D G Z α : Type*} [Fintype D] [Fintype G] [Fintype Z]
  [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  (h : D → ℕ) (P : D → Prop) [DecidablePred P]
  (sets : ∀ d : {d // ¬P d}, O d.val → Finset α)
  (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)

noncomputable def activeAveragedSlicedIdealSiteFunction (δ : ℝ≥0) (x : Finset α → D → ℝ) : ℂ :=
  activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets δ center width
    (booleanSiteJets sets (fun s d => x s d.val))

theorem activeAveragedSlicedIdealSiteFunction_bound (δ : ℝ≥0) (hδ : 0 < δ)
    (x : Finset α → D → ℝ) :
    ‖activeAveragedSlicedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets center width δ x‖ ≤
      (δ⁻¹ ^ Fintype.card (Σ d : {d // ¬P d}, O d.val) : ℝ≥0) := by
  have hx := (activeAveragedSlicedProfileIdeal_spec (G := G) (B := B) Z h P sets δ hδ center width).1
    (booleanSiteJets sets (fun s d => x s d.val))
  simpa only [activeAveragedSlicedIdealSiteFunction, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx.1] using hx.2

theorem activeAveragedSlicedIdealSiteFunction_lipschitz (δ : ℝ≥0) (hδ : 0 < δ) :
    LipschitzWith
      (affineProductProfileLip (Σ d : {d // ¬P d}, O d.val) δ * (2 : ℝ≥0)^Fintype.card α)
      (activeAveragedSlicedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets center width δ) := by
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
  have hi := (activeAveragedSlicedProfileIdeal_spec (G := G) (B := B) Z h P sets δ hδ center width).2.1
  change LipschitzWith _ (fun x : Finset α → D → ℝ =>
    (activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets δ center width
      (booleanSiteJets sets (fun s d => x s d.val)) : ℂ))
  simpa only [one_mul, mul_one, Function.comp_def] using
    Complex.isometry_ofReal.lipschitzWith.comp
      (hi.comp ((booleanSiteJets_lipschitz sets).comp hrestrict))

theorem exists_active_sliced_ideal_site_approximation (δ : ℝ≥0) (hδ : 0 < δ)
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
          ‖(activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets δ center width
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
    (activeAveragedSlicedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets center width δ)
    (δ⁻¹ ^ Fintype.card (Σ d : {d // ¬P d}, O d.val))
    (affineProductProfileLip (Σ d : {d // ¬P d}, O d.val) δ * (2 : ℝ≥0)^Fintype.card α)
    (activeAveragedSlicedIdealSiteFunction_bound h P sets center width δ hδ)
    (activeAveragedSlicedIdealSiteFunction_lipschitz h P sets center width δ hδ)
    hR hε hb.1 (hRp.trans (Real.exp_le_exp.mpr hb.2.1))
    (hprof.1.trans (Real.exp_le_exp.mpr hQle))
    (hprof.2.trans (Real.exp_le_exp.mpr hQle))
    (hεp.trans (Real.exp_le_exp.mpr hb.2.1))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "degree" => layerSamplerDegree I n
local notation "extra" => (fun g a => (g, a) : G → Option α → G × Option α)
local notation "fixedReal" => Sum.elim
  (fun ga : G × Option α => ((x (Prod.fst ga) (Prod.snd ga) : ℤ) : ℝ) / (S.value : ℝ))
  (principalTupleNormalized (principalAxisLength grid sides) u)
local notation "activeInput" => PrincipalAxisParameter (B := B) (h := degree) (α := α) (fun a => ¬grid a)
local notation "activeCoefficient" => ActiveProfileCoefficientIndex G B degree grid

noncomputable def allocatedProfileFrozenNoise :
    PartitionedProfileNoiseIndex G (G × Option α) α B degree grid → ℝ :=
  Sum.elim fixedReal (fun _ => 0)

theorem allocatedProfileFrozenNoise_abs_le
    (j : PartitionedProfileNoiseIndex G (G × Option α) α B degree grid) :
    |allocatedProfileFrozenNoise B U basis S x u j| ≤ 1 := by
  cases j with
  | inl j => exact allocatedPartitionedInput_frozen_bound B U basis S x u j
  | inr j => simp only [allocatedProfileFrozenNoise, Sum.elim_inr, abs_zero, zero_le_one]

omit [∀ j, Fintype (I j)] in
theorem allocatedTailRatio_abs_le {t : ℝ} (ht : 0 < t) (hσ : ∀ j, |σ j| ≤ t)
    (a : LayerSamplerAxis I n) : |σ a.1 / t| ≤ 1 := by
  rw [abs_div, abs_of_pos ht]
  exact (div_le_one ht).mpr (hσ a.1)

variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedTailProfileJet_eq {t : ℝ} (ht : t ≠ 0)
    (r : activeCoefficient → ℝ) (y : activeInput → ℝ) :
    partitionedAllocatedProfileJet degree grid extra (fun a : {a // ¬grid a} => rows a.val.1)
        (fun a => R a.1) t
        (profileNoiseWithActive degree grid (allocatedProfileFrozenNoise B U basis S x u)
          (activeTailRescale degree grid (fun a => σ a.1 / t) r)) y =
      allocatedNormalizedLongJetMap B U basis S x u rows y r := by
  let z := profileNoiseWithActive degree grid (allocatedProfileFrozenNoise B U basis S x u)
    (activeTailRescale degree grid (fun a => σ a.1 / t) r)
  have hcube (v : Finset α) :
      normalizedCubeTuple (partitionedProfileInput grid extra) z y v =
        normalizedCubeTuple (partitionedPrincipalInput grid extra) fixedReal y v := by
    funext k
    rw [partitionedProfileInput_source]
    rfl
  have htail (j : Fin m) (N : ℕ) : tailProfileSize (R j) (σ j) N =
      σ j * tailProfileSize (R j) 1 N := by
    unfold tailProfileSize
    ring
  have hpoly (a : {a // ¬grid a}) :
      monomialArrayPolynomial Subtype.val (fun e : SamplerCoefficientSlot G B degree a.val =>
        coefficientProfileCenter (principalCoefficientSlots degree a.val)
            (principalProfileSize (R a.val.1) (Fintype.card (B a.val))) e +
          coefficientProfileWidth (principalCoefficientSlots degree a.val) (constantCoefficientSlot _ _)
            (R a.val.1 / 4) (principalProfileSize (R a.val.1) (Fintype.card (B a.val)))
            (t * tailProfileSize (R a.val.1) 1 (Fintype.card (SamplerCoefficientSlot G B degree a.val))) e *
              z (.inr ⟨a.val, e⟩)) =
        allocatedAxisProfilePolynomial B R σ a.val (fun e => r ⟨a, e⟩) := by
    rw [allocatedAxisProfilePolynomial_eq]
    apply congrArg (monomialArrayPolynomial Subtype.val)
    funext e
    dsimp only [z]
    rw [profileNoiseWithActive_active, htail]
    unfold activeTailRescale
    congr 1
    exact boundedProfileWidth_noise_rescale degree a.val (R a.val.1 / 4)
      (principalProfileSize (R a.val.1) (Fintype.card (B a.val)))
      (tailProfileSize (R a.val.1) 1 (Fintype.card (SamplerCoefficientSlot G B degree a.val)))
      (σ a.val.1) t (r ⟨a, e⟩) ht e
  change partitionedAllocatedProfileJet degree grid extra (fun a : {a // ¬grid a} => rows a.val.1)
    (fun a => R a.1) t z y = _
  funext o
  unfold partitionedAllocatedProfileJet partitionedProfileJet
  simp_rw [hcube, hpoly]
  rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedKernelOutputRegularity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j : Fin m, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)

local notation "bound" => NNReal.mk (Real.exp (allocatedDensityLog (G := G) B α O P))
  (le_of_lt (Real.exp_pos _))
local notation "radius" j => NNReal.mk (R j) (le_of_lt (hR j))
local notation "delta" j => NNReal.mk
  (allocatedUnitProfileWidth (R j) (σ j)
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (Fin.val j + 1))))
  (le_of_lt (allocatedUnitProfileWidth_pos (hR j) (hσ j) _))

include hM hi hP hMP hRP hRi hσi hcount in
theorem allocatedKernelOutput_bounds (j : Fin m) {H : ℝ} (hH : 0 < H) :
    let E := normalizedPivotEquiv _ (hA j)
      (fun o => kernelJetCoefficientScale G (j.val + 1) S.value H (s j o)) (fun _ => H)
      (fun o => kernelJetCoefficientScale_pos G (j.val + 1) (Nat.cast_pos.mpr S.positive) hH (s j o))
      (fun _ => hH)
    pivotKernelCap (UnselectedColumn (s j)) E (radius j)
        ((delta j)⁻¹ ^ Fintype.card (BoundedIntegerExponent G (j.val + 1))) ≤ bound ∧
      pivotKernelLip (UnselectedColumn (s j)) E (radius j)
        (affineProductProfileLip (BoundedIntegerExponent G (j.val + 1)) (delta j)) ≤ bound := by
  dsimp only
  have hp' : 0 ≤ 4 * (P + 8) := by positivity
  have hPP : Real.exp P ≤ Real.exp (4 * (P + 8)) := Real.exp_le_exp.mpr (by linarith)
  have hb := allocatedDensityLog_bounds (G := G) B α O hP
  have hf := fixedKernel_family_output_bound (N := AllocatedNonkernelCoefficient (G := G) B)
    S.positive hM x (fun j : Fin m => j.val + 1) rows s hA hi
    (fun j => delta j) (fun j => radius j)
    (fun j => allocatedUnitProfileWidth_pos (hR j) (hσ j) _) hp' (hMP.trans hPP)
    (fun j => (hRP j).trans hPP)
    (fun j => allocatedUnitProfileWidth_inverse_exp _ hP (hR j) (hσ j) (hRi j) (hσi j) (hcount j))
    (fun _ => H) (fun _ => hH)
  constructor
  · exact (hf.2.1 j).trans (by exact_mod_cast Real.exp_le_exp.mpr hb.2.1)
  · exact (hf.2.2.1 j).trans (by exact_mod_cast Real.exp_le_exp.mpr hb.2.1)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [dG : DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "bound" => NNReal.mk (Real.exp (allocatedDensityLog (G := G) B α O P))
  (le_of_lt (Real.exp_pos _))
local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)

include hR hσ hM hi hP hMP hRP hRi hσi hcount

theorem allocatedContinuousKernelDensity_output_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (j : Fin m) (i : I j) (y : input → ℝ) :
    (∀ z, |allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y z| ≤ bound) ∧
      LipschitzWith bound (allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y) := by
  cases Subsingleton.elim dG (Classical.decEq G)
  refine ⟨fun z => (allocatedContinuousKernelDensity_exp_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1 j i z).1 y, ?_⟩
  have hb := allocatedKernelOutput_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount j (H := 1) zero_lt_one
  let reindex := allocatedKernelCoefficientEquiv (G := G) B j
  let δ : ℝ≥0 := ⟨allocatedUnitProfileWidth (R j) (σ j)
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))),
    (allocatedUnitProfileWidth_pos (hR j) (hσ j) _).le⟩
  have hδ : 0 < δ := allocatedUnitProfileWidth_pos (hR j) (hσ j) _
  unfold allocatedContinuousKernelDensity
  exact (affineSelectedJetDensity_output_lipschitz (s j) _ _ _ _ _ _ _ _
    (fun t => allocatedContinuousProfileWidths_pos B hR hσ j i (reindex t)) hδ
    (fun t => allocatedContinuousProfileWidths_floor B hR j i (reindex (.inl t)))
    ⟨R j, (hR j).le⟩
    (fun t => allocatedContinuousProfile_bound B hR hσ j i (hσ1 j) (reindex t)) y).weaken hb.2

theorem allocatedIntegerKernelDensity_output_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (j : Fin m) (i : Fin (n j)) (y : input → ℝ) :
    (∀ z, |allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y z| ≤ bound) ∧
      LipschitzWith bound (allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y) := by
  cases Subsingleton.elim dG (Classical.decEq G)
  refine ⟨fun z => (allocatedIntegerKernelDensity_exp_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1 j i z).1 y, ?_⟩
  have hb := allocatedKernelOutput_bounds B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount j
    (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
  let reindex := allocatedKernelCoefficientEquiv (G := G) B j
  let δ : ℝ≥0 := ⟨allocatedUnitProfileWidth (R j) (σ j)
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1))),
    (allocatedUnitProfileWidth_pos (hR j) (hσ j) _).le⟩
  have hδ : 0 < δ := allocatedUnitProfileWidth_pos (hR j) (hσ j) _
  unfold allocatedIntegerKernelDensity
  exact (affineSelectedJetDensity_output_lipschitz (s j) _ _ _ _ _ _ _ _
    (fun t => allocatedIntegerProfileWidths_pos B hR hσ j i (reindex t)) hδ
    (fun t => allocatedIntegerProfileWidths_floor B hR j i (reindex (.inl t)))
    ⟨R j, (hR j).le⟩
    (fun t => allocatedKernelProfile_bound B hR hσ j i (hσ1 j) (reindex t)) y).weaken hb.2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedProxyOutputBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "bound" => NNReal.mk (Real.exp (allocatedDensityLog (G := G) B α O P))
  (le_of_lt (Real.exp_pos _))
local notation "cap" => bound ^ Fintype.card (LayerSamplerAxis I n)
local notation "lip" => (Fintype.card (LayerSamplerAxis I n) : ℝ≥0) * bound * cap
local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)

include hR hσ hM hi hP hMP hRP hRi hσi hcount

theorem allocatedNormalizedLongJetDensity_output_bounds (hσ1 : ∀ j, σ j ≤ 1)
    (y : input → ℝ) :
    (∀ v, allocatedNormalizedLongJetDensity B U basis S x u rows s hA y v ∈
      Set.Icc (0 : ℝ) cap) ∧
    LipschitzWith lip (allocatedNormalizedLongJetDensity B U basis S x u rows s hA y) := by
  have hrow (a : {a // ¬grid a}) :
      (∀ z, |allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a z| ≤ bound) ∧
      LipschitzWith bound (allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a) := by
    rcases a with ⟨⟨j, a⟩, ha⟩
    cases a with
    | inl i =>
      exact allocatedContinuousKernelDensity_output_bounds B U basis hR hσ S x rows s hA
        hM hi hP hMP hRP hRi hσi hcount u hσ1 j i y
    | inr i =>
      exact allocatedIntegerKernelDensity_output_bounds B U basis hR hσ S x rows s hA
        hM hi hP hMP hRP hRi hσi hcount u hσ1 j i y
  have hbound : 1 ≤ bound := by
    exact_mod_cast Real.one_le_exp_iff.mpr (allocatedDensityLog_bounds (G := G) B α O hP).1
  have hs := sigmaAxisWeight_output_bounds
    (allocatedNormalizedLongJetFactor B U basis S x u rows s hA y)
    hbound (fun a => (hrow a).2) (fun a => (hrow a).1)
  have hc : Fintype.card {a // ¬grid a} ≤ Fintype.card (LayerSamplerAxis I n) :=
    Fintype.card_subtype_le _
  have hpow : bound ^ Fintype.card {a // ¬grid a} ≤ cap := pow_le_pow_right₀ hbound hc
  have hcn : (Fintype.card {a // ¬grid a} : ℝ≥0) ≤ Fintype.card (LayerSamplerAxis I n) := by
    exact_mod_cast hc
  have hlip : (Fintype.card {a // ¬grid a} : ℝ≥0) * bound * bound ^ Fintype.card {a // ¬grid a} ≤ lip :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcn zero_le) hpow zero_le zero_le
  refine ⟨fun v => ⟨(allocatedNormalizedLongJetDensity_probability
    B U basis hR hσ S x u rows s hA hσ1 y).1 v, ?_⟩, hs.2.weaken hlip⟩
  exact (le_abs_self _).trans ((hs.1 v).trans (NNReal.coe_le_coe.mpr hpow))

theorem allocatedContinuousLongJetProxy_output_bounds (hσ1 : ∀ j, σ j ≤ 1) :
    (∀ v, allocatedContinuousLongJetProxy B U basis S x u rows s hA v ∈ Set.Icc (0 : ℝ) cap) ∧
    LipschitzWith lip (allocatedContinuousLongJetProxy B U basis S x u rows s hA) := by
  have hm := allocatedNormalizedLongJetDensity_measurable B U basis hR hσ S x u rows s hA hσ1
  exact densityMixture_uniform_bound
    (jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))
    (allocatedNormalizedLongJetDensity B U basis S x u rows s hA) cap lip
    (fun v => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall (allocatedNormalizedLongJetDensity_output_bounds
      B U basis hR hσ S x rows s hA hM hi hP hMP hRP hRi hσi hcount u hσ1))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedLongGridCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

def allocatedLongIntegerCoordinate : output → Prop
  | ⟨⟨⟨_, .inl _⟩, _⟩, _⟩ => False
  | ⟨⟨⟨_, .inr _⟩, _⟩, _⟩ => True

local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U basis S q}

def allocatedLongIntegerSelect : integerOutput ↪ output :=
  ⟨Subtype.val, Subtype.val_injective⟩

omit [∀ j, Fintype (O j)] in
theorem allocatedLongIntegerSelect_range (q : output) :
    q ∈ Set.range (allocatedLongIntegerSelect B U basis S (O := O)) ↔
      allocatedLongIntegerCoordinate B U basis S q := by
  constructor
  · rintro ⟨z, hz⟩
    exact hz ▸ z.property
  · intro hq
    exact ⟨⟨q, hq⟩, rfl⟩

def allocatedLongRealIndex (j : Fin m) (i : I j)
    (ha : ¬grid ⟨j, .inl i⟩) (o : O j) :
    UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O)) :=
  ⟨⟨⟨⟨j, .inl i⟩, ha⟩, o⟩, by
    rw [allocatedLongIntegerSelect_range]
    exact fun h => h⟩

def allocatedLongIntegerIndex (j : Fin m) (i : Fin (n j))
    (ha : ¬grid ⟨j, .inr i⟩) (o : O j) : integerOutput :=
  ⟨⟨⟨⟨j, .inr i⟩, ha⟩, o⟩, True.intro⟩

noncomputable def allocatedLongCoordinateScale : output → ℝ
  | ⟨⟨⟨_, .inl _⟩, _⟩, _⟩ => 1
  | ⟨⟨⟨j, .inr i⟩, _⟩, _⟩ => (basisAxisScale (basis j) i : ℝ)

noncomputable def allocatedLongLatticeScale (q : integerOutput) : ℝ :=
  allocatedLongCoordinateScale B U basis S q.val

noncomputable def allocatedLongRowsFromGrid
    (v : UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O)) → ℝ)
    (k : integerOutput → ℤ) : AllocatedLongJetRows B U basis S O
  | ⟨⟨j, .inl i⟩, ha⟩ => fun o => v (allocatedLongRealIndex B U basis S j i ha o)
  | ⟨⟨j, .inr i⟩, ha⟩ => fun o => k (allocatedLongIntegerIndex B U basis S j i ha o)

theorem allocatedLongRowsFromGrid_realCoordinates
    (v : UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O)) → ℝ)
    (k : integerOutput → ℤ) :
    allocatedLongJetRealCoordinates B U basis S (allocatedLongRowsFromGrid B U basis S v k) =
      selectedCoefficientEquiv (allocatedLongIntegerSelect B U basis S (O := O)) ℝ
        (v, rectangularLatticePoint (fun _ => 0) (allocatedLongLatticeScale B U basis S) k) := by
  apply selectedCoefficientEquiv_eq_of_coordinates
  · intro q
    rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
    · rfl
    · exact False.elim (hq ⟨allocatedLongIntegerIndex B U basis S j i ha o, rfl⟩)
  · intro q
    rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
    · exact False.elim hq
    · change (k (allocatedLongIntegerIndex B U basis S j i ha o) : ℝ) /
        (basisAxisScale (basis j) i : ℝ) =
        ((k (allocatedLongIntegerIndex B U basis S j i ha o) : ℝ) - 0) /
          (basisAxisScale (basis j) i : ℝ)
      rw [sub_zero]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedProxyOutputSupport
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal Classical

variable {m : ℕ} {G : Type*} [Fintype G] [dG : DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable {M : ℕ} (hM : 0 < M)
variable (hi : ∀ j : Fin m,
  fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) (1 / (M : ℝ)))
variable {P : ℝ} (hP : 0 ≤ P) (hMP : (M : ℝ) ≤ Real.exp P)
variable (hRP : ∀ j, R j ≤ Real.exp P) (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
variable (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
variable (hcount : ∀ j : Fin m, (Fintype.card
  (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp P)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "radius" => Real.exp (allocatedJetSupportLog (G := G) B α O P)
local notation "input" => PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n)
  (α := α) (fun a => ¬grid a)
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

include hR hσ hM hi hP hMP hRP hRi hσi hcount

theorem allocatedNormalizedLongJetFactor_zero_off_ball (hσ1 : ∀ j, σ j ≤ 1)
    (y : input → ℝ) (hy : ‖y‖ ≤ 1) (a : {a // ¬grid a})
    (z : O a.val.1 → ℝ) (hz : radius < ‖z‖) :
    allocatedNormalizedLongJetFactor B U basis S x u rows s hA y a z = 0 := by
  cases Subsingleton.elim dG (Classical.decEq G)
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    exact allocatedContinuousKernelDensity_zero_off_box B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 j i y hy z hz
  | inr i =>
    have hr := allocatedKernelRadius_bound B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount j
      (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
    exact allocatedIntegerKernelDensity_support_data B U basis hR hσ S j x u
      (rows j) (s j) (hA j) i (hσ1 j) y hy z (hr.trans_lt hz)

theorem allocatedNormalizedLongJetDensity_zero_off_ball (hσ1 : ∀ j, σ j ≤ 1)
    (y : input → ℝ) (hy : ‖y‖ ≤ 1) (v : output → ℝ) (hv : radius < ‖v‖) :
    allocatedNormalizedLongJetDensity B U basis S x u rows s hA y v = 0 :=
  sigmaAxisWeight_zero_outside _ (Real.exp_pos _).le
    (allocatedNormalizedLongJetFactor_zero_off_ball B U basis hR hσ S x rows s hA
      hM hi hP hMP hRP hRi hσi hcount u hσ1 y hy) v hv

theorem allocatedContinuousLongJetProxy_zero_off_ball (hσ1 : ∀ j, σ j ≤ 1)
    (v : output → ℝ) (hv : radius < ‖v‖) :
    allocatedContinuousLongJetProxy B U basis S x u rows s hA v = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [jointBooleanSource_ae_closedBall (fun a : {a // ¬grid a} => B a.val)
    (fun a => layerSamplerDegree I n a.val)] with y hy
  exact allocatedNormalizedLongJetDensity_zero_off_ball B U basis hR hσ S x rows s hA
    hM hi hP hMP hRP hRi hσi hcount u hσ1 y
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy) v hv

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedLongLatticeScale
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped Classical BigOperators

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "output" => (Σ a : {a // ¬grid a}, O (Sigma.fst (Subtype.val a)))

local notation "integerOutput" => {q : output // allocatedLongIntegerCoordinate B U basis S q}

omit [∀ j, Fintype (O j)] in
theorem allocatedLongLatticeScale_pos (q : integerOutput) :
    0 < allocatedLongLatticeScale B U basis S q := by
  rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
  · exact False.elim hq
  · exact Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)

theorem allocatedLongLatticeScale_product :
    (∏ q : integerOutput, allocatedLongLatticeScale B U basis S q) =
      ∏ a : {a // ¬grid a}, allocatedLongJetOutputScale B U basis S (O := O) a := by
  have hs := Fintype.prod_subtype_mul_prod_subtype
    (allocatedLongIntegerCoordinate B U basis S (O := O))
    (allocatedLongCoordinateScale B U basis S (O := O))
  have hz : (∏ q : {q : output // ¬allocatedLongIntegerCoordinate B U basis S q},
      allocatedLongCoordinateScale B U basis S q.val) = 1 := by
    apply Finset.prod_eq_one
    intro q _
    rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
    · rfl
    · exact False.elim (hq True.intro)
  rw [hz, mul_one] at hs
  change (∏ q : integerOutput, allocatedLongCoordinateScale B U basis S q.val) = _
  rw [hs, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro a _
  rcases a with ⟨⟨j, i | i⟩, ha⟩ <;>
    simp [allocatedLongCoordinateScale, allocatedLongJetOutputScale]

omit [∀ j, Fintype (O j)] in
theorem allocatedLongLatticeScale_mesh (q : integerOutput) :
    1 / allocatedLongLatticeScale B U basis S q ≤
      1 / (S.value : ℝ) ^ (layerTailDegree m + 1) := by
  rcases q with ⟨⟨⟨⟨j, i | i⟩, ha⟩, o⟩, hq⟩
  · exact False.elim hq
  · change 1 / (basisAxisScale (basis j) i : ℝ) ≤ _
    apply one_div_le_one_div_of_le (pow_pos (Nat.cast_pos.mpr S.positive) _)
    exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge ha)

omit [∀ j, Fintype (O j)] in
theorem allocatedLongRowsFromGrid_measurable :
    Measurable (fun p :
      (UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O)) → ℝ) ×
        (integerOutput → ℤ) => allocatedLongRowsFromGrid B U basis S p.1 p.2) := by
  apply Measurable.of_eval
  intro a
  rcases a with ⟨⟨j, i | i⟩, ha⟩
  · change Measurable (fun p : (UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O)) → ℝ) × (integerOutput → ℤ) => fun o : O j => p.1 (allocatedLongRealIndex B U basis S j i ha o))
    exact Measurable.of_eval (fun o =>
      (measurable_pi_apply (allocatedLongRealIndex B U basis S j i ha o)).comp measurable_fst)
  · change Measurable (fun p : (UnselectedColumn (allocatedLongIntegerSelect B U basis S (O := O)) → ℝ) × (integerOutput → ℤ) => fun o : O j => p.2 (allocatedLongIntegerIndex B U basis S j i ha o))
    exact Measurable.of_eval (fun o =>
      (measurable_pi_apply (allocatedLongIntegerIndex B U basis S j i ha o)).comp measurable_snd)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BufferedActiveSlicedIdealSiteSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem exists_supported_buffered_active_sliced_ideal_site_approximation
    {D G Z α U : Type*} [Fintype D] [Fintype G] [Fintype Z] [Fintype α] [DecidableEq α]
    [PseudoMetricSpace U] {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (P : D → Prop) [DecidablePred P]
    (sets : ∀ d : {d // ¬P d}, O d.val → Finset α)
    (center width : PrincipalAxisParameter (B := B) (h := h) (α := α) (fun d => ¬P d) → ℝ)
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
        (∀ k s u, χ s u = 0 → f k s u = 0) ∧
        ∀ u : Finset α → U,
          ‖(∏ s, χ s (u s)) * (activeAveragedSlicedProfileIdeal (G := G) (B := B) Z h P sets δ center width
              (booleanSiteJets sets (fun s d => y s (u s) d.val)) : ℂ) -
            ∑ k, a k * ∏ s, f k s (u s)‖ ≤ ε := by
  obtain ⟨n, hn, a, f, ha, hf, hLip, herr⟩ :=
    exists_active_sliced_ideal_site_approximation (G := G) (Z := Z) (B := B) h P sets center width δ hδ hR hε hp hRp hεp hδp
  dsimp only
  refine ⟨n, hn, a, bufferedSiteFactor y χ f, ha, ?_, ?_, ?_, ?_⟩
  · exact bufferedSiteFactor_bound y χ f hχ1 hf
  · exact bufferedSiteFactor_lipschitz y χ f hy hχ hLip hχ1 hf
  · intro k s u hu
    simp only [bufferedSiteFactor, hu, zero_mul]
  · intro u
    exact bufferedSiteExpansion_error y χ
      (activeAveragedSlicedIdealSiteFunction (G := G) (Z := Z) (B := B) h P sets center width δ)
      a f hε.le hχ1 hsupport herr u

end Erdos3

end

end OAI
end

