import Conjectures.Erdos.ProgressionsPort.G0048
import Conjectures.Erdos.ProgressionsPort.G0049
import Conjectures.Erdos.ProgressionsPort.G0050

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Nilpotent.NiltestVerticalBounds
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem exists_controlled_adapted_basis {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ) (N : ℕ),
      Monotone w ∧ IsCentralLieBasis b ∧
      (∀ i, D.filtration.layer i = Submodule.span ℚ (b '' {j | i ≤ w j})) ∧
      (∀ j i, rationalLogHeight (D.basis.repr (b j) i) ≤ p + 1) ∧
      (∀ i j, rationalLogHeight (b.repr (D.basis i) j) ≤ (p + 3) ^ 5) ∧
      (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + 3) ^ 11) ∧
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 3) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b D.lattice ∧
      bchSubgroupCoordinates b D.lattice ⊆ denominatorGrid N := by
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hp1 : 0 ≤ p + 1 := by linarith
  have hdp : (Fintype.card (Fin d) : ℝ) ≤ p + 1 := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p + 1 by linarith)
  have hlp : (D.grid : ℝ) ≤ Real.exp (p + 1) :=
    hD.2.1.trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨b, w, N, hw, hc, hlayers, hb, hbinv, hbracket, hN, hNp, hin, hout⟩ :=
    D.filtration.exists_adapted_basis_and_grid D.basis (fun i => D.layerBasis i)
      (fun i => (D.layerBasis i).span_eq) D.lattice hH D.grid_pos
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.2 i j k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid hp1 hdp hHp hlp
  have hdr : (finrank ℚ L : ℝ) ≤ p + 1 := by
    simpa only [finrank_eq_card_basis D.basis] using hdp
  have hshift : p + 1 + 2 = p + 3 := by ring
  have hinvBudget : (rationalSolveHeight (finrank ℚ L) H : ℝ) ≤ Real.exp ((p + 3) ^ 5) := by
    simpa only [hshift] using rationalSolveHeight_le_budget (finrank ℚ L) H hp1 hdr hHp
  refine ⟨b, w, N, hw, hc, hlayers, ?_, ?_, ?_, hN, ?_, hin, hout⟩
  · exact fun j i => rationalLogHeight_le_of_height (hb j i) hHp
  · exact fun i j => rationalLogHeight_le_of_height (hbinv i j) hinvBudget
  · intro i j k
    apply (rationalLogHeight_le_iff _ _).mpr
    simpa only [hshift] using hbracket i j k
  · simpa only [hshift] using hNp

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_controlled_central_actions {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    letI := D.metricSpace
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ) (N : ℕ),
      (∀ i, D.filtration.layer i = Submodule.span ℚ (b '' {j | i ≤ w j})) ∧
      (∀ j i, rationalLogHeight (D.basis.repr (b j) i) ≤ p + 1) ∧
      (∀ i j, rationalLogHeight (b.repr (D.basis i) j) ≤ (p + 3) ^ 5) ∧
      0 < N ∧ (N : ℝ) ≤ Real.exp ((p + 3) ^ 9) ∧
      scaledIntegerGrid N ⊆ bchSubgroupCoordinates b D.lattice ∧
      bchSubgroupCoordinates b D.lattice ⊆ denominatorGrid N ∧
      ∃ A : {j // s ≤ w j} → CircleFourier.IsometricCircleAction D.Space,
        (∀ i j, (A i).Commutes (A j)) ∧
        (∀ j (t : CircleFourier.Circle) x,
          dist ((A j).act t x) x ≤ Real.exp ((p + 3) ^ 9 + 2 * p + 2) * ‖t‖) ∧
        ∀ j (r : ℝ) x, (A j).act (r : CircleFourier.Circle) x =
          realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
            ((N : ℝ) • (b.baseChange ℝ) j) r • x := by
  let := D.metricSpace
  obtain ⟨b, w, N, _, _, hlayers, hb, hbinv, _, hN, hNb, hin, hout⟩ :=
    D.exists_controlled_adapted_basis hp hD
  have hcentral (j : {j // s ≤ w j}) (z : L) : ⁅b j, z⁆ = 0 := by
    apply D.filtration.top_layer_central
    rw [hlayers s]
    exact Submodule.subset_span ⟨j, j.property, rfl⟩
  let A : {j // s ≤ w j} → CircleFourier.IsometricCircleAction D.Space := fun j =>
    realifiedCentralBasisAction D.basis b D.lattice D.grid D.grid_pos D.outer_grid N hin j (hcentral j)
  have hbabs (j : Fin (finrank ℚ L)) (i : Fin d) :
      |(D.basis.repr (b j) i : ℝ)| ≤ Real.exp (p + 2) := by
    have hh := (rationalHeightLE_ceil_exp (hb j i)).abs_real_le
    have hceil := ceil_exp_le_exp_add_one (show 0 ≤ p + 1 by linarith)
    exact hh.trans (by simpa only [show p + 1 + 1 = p + 2 by ring] using hceil)
  have hcost : ((d : ℝ) + 1) * ((N : ℝ) * Real.exp (p + 2)) ≤
      Real.exp ((p + 3) ^ 9 + 2 * p + 2) := by
    have hd : (d : ℝ) + 1 ≤ Real.exp p :=
      (by linarith [hD.1] : (d : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
    calc
      _ ≤ Real.exp p * (Real.exp ((p + 3) ^ 9) * Real.exp (p + 2)) := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  refine ⟨b, w, N, hlayers, hb, hbinv, hN, hNb, hin, hout, A, ?_, ?_, ?_⟩
  · intro i j
    exact realifiedCentralBasisAction_commutes D.basis b D.lattice D.grid D.grid_pos D.outer_grid
      N hin i j (hcentral i) (hcentral j)
  · intro j t x
    have hh := realifiedCentralBasisAction_displacement D.basis b D.lattice D.grid D.grid_pos D.outer_grid
      N hin j (hcentral j) (Real.exp_nonneg (p + 2)) (hbabs j) t x
    simp only [Fintype.card_fin] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hcost (norm_nonneg t))
  · intro j r x
    exact realifiedCentralBasisAction_act_coe D.basis b D.lattice D.grid D.grid_pos D.outer_grid
      N hin j (hcentral j) r x

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module

theorem exists_nilmanifold_integral_cover (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ)
        (B : ℕ) (Λ : Subgroup D.filtration.Group),
        Monotone w ∧ IsCentralLieBasis b ∧
        (∀ i, D.filtration.layer i = Submodule.span ℚ (b '' {j | i ≤ w j})) ∧
        (∀ j i, rationalLogHeight (D.basis.repr (b j) i) ≤ p + 1) ∧
        (∀ i j, rationalLogHeight (b.repr (D.basis i) j) ≤ (p + 3) ^ 5) ∧
        (∀ i j k, rationalLogHeight (lieStructureConstants b i j k) ≤ (p + 3) ^ 11) ∧
        0 < B ∧ (B : ℝ) ≤ Real.exp (((p + 3) ^ 11 + 1 + C) ^ C) ∧
        Λ ≤ D.lattice ∧ (Λ.subgroupOf D.lattice).FiniteIndex ∧
        bchSubgroupCoordinates b Λ = scaledIntegerGrid B ∧
        ∀ g ∈ Λ, ∃! z : Fin (finrank ℚ L) → ℤ,
          integralOrderedBasisProduct b D.filtration.lowerCentralSeries_eq_bot B z = g := by
  obtain ⟨C, hC, hcover⟩ := exists_controlled_integral_coordinates s
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D p hp hD
  obtain ⟨b, w, N, hw, hc, hlayer, hb, hbinv, hbracket, hN, hNp, hin, hout⟩ :=
    D.exists_controlled_adapted_basis hp hD
  let q : ℝ := (p + 3) ^ 11
  let H := ⌈Real.exp q⌉₊
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hbase : 1 ≤ p + 3 := by linarith
  have hpq : p ≤ q := by
    calc
      p ≤ p + 3 := by linarith
      _ ≤ (p + 3) ^ 11 := by
        simpa only [pow_one] using pow_le_pow_right₀ hbase (by decide : 1 ≤ 11)
  have hdq : (finrank ℚ L : ℝ) ≤ q + 1 := by
    have hd : (finrank ℚ L : ℝ) ≤ p := by
      simpa only [finrank_eq_card_basis D.basis, Fintype.card_fin] using hD.1
    exact (hd.trans hpq).trans (le_add_of_nonneg_right zero_le_one)
  have hH : (H : ℝ) ≤ Real.exp (q + 1) := ceil_exp_le_exp_add_one hq
  have hNq : (N : ℝ) ≤ Real.exp (q + 1) := by
    apply hNp.trans (Real.exp_le_exp.mpr ?_)
    exact (pow_le_pow_right₀ hbase (by decide : 9 ≤ 11)).trans
      (le_add_of_nonneg_right zero_le_one)
  obtain ⟨B, Λ, hB, _, hBp, hΛ, hfinite, hcoords, hnormal⟩ :=
    hcover b hc D.filtration.lowerCentralSeries_eq_bot D.lattice N H (q + 1) hN
      (fun i j k => rationalHeightLE_ceil_exp (hbracket i j k))
      hin hout (by linarith) hdq hH hNq
  exact ⟨b, w, B, Λ, hw, hc, hlayer, hb, hbinv, hbracket, hB, hBp, hΛ, hfinite, hcoords, hnormal⟩

end Erdos3

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup CircleFourier
open scoped TensorProduct BigOperators NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_controlled_vertical_decomposition {p : ℝ} (hp : 0 ≤ p)
    (hD : D.GeometryComplexityLE p) :
    letI := D.metricSpace
    ∀ (f : D.Space → ℂ) (K B : ℝ≥0), LipschitzWith K f → (∀ x, ‖f x‖ ≤ B) →
      (K : ℝ) ≤ Real.exp p → ∀ δ : ℝ, 0 < δ → δ⁻¹ ≤ Real.exp p →
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (η : J → L →ₗ[ℚ] ℚ) (v : J → D.Space → ℂ),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (η j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j, LipschitzWith K (v j) ∧ (∀ x, ‖v j x‖ ≤ B)) ∧
      (∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        v j (z • x) = character ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * v j x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, f (z • x) = c * f x) →
        ∀ j x, v j (z • x) = c * v j x) ∧
      ∀ x, ‖(∑ j, v j x) - f x‖ ≤ δ := by
  classical
  let := D.metricSpace
  intro f K B hf hb hK δ hδ hδp
  obtain ⟨b, w, N, hlayers, _, hbinv, hN, hNp, _, _, A, hcomm, horbit, hact⟩ :=
    D.exists_controlled_central_actions hp hD
  let S : Set (Fin (finrank ℚ L)) := {j | s ≤ w j}
  let q := centralActionBudget p
  have hq : 0 ≤ q := centralActionBudget_nonneg hp
  have hpq : p ≤ q := le_centralActionBudget hp
  have hd : (Fintype.card S : ℝ) ≤ p := by
    apply (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans
    simpa only [Fintype.card_fin, finrank_eq_card_basis D.basis] using hD.1
  let O : ℝ≥0 := ⟨Real.exp q, (Real.exp_pos q).le⟩
  obtain ⟨J, inst, ν, v, hcard, hν, hv, hchar, hpres, herr⟩ :=
    exists_controlled_commuting_circle_decomposition A hcomm f K B O hf hb horbit δ q hδ hq
      (hd.trans hpq) (hK.trans (Real.exp_le_exp.mpr hpq)) le_rfl
      (hδp.trans (Real.exp_le_exp.mpr hpq))
  let η : J → L →ₗ[ℚ] ℚ := fun j => basisFrequency b S N (ν j)
  let R : ℝ := (2 * q + 2) ^ 4 + q + (p + 3) ^ 5
  have hpow : 0 ≤ (p + 3) ^ 5 := by positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hqR : q ≤ R := by dsimp [R]; nlinarith [sq_nonneg ((2 * q + 2) ^ 2)]
  have hfreq : (2 * q + 2) ^ 4 ≤ R := by dsimp [R]; linarith
  have hbas : (p + 3) ^ 5 ≤ R := by dsimp [R]; nlinarith [sq_nonneg ((2 * q + 2) ^ 2)]
  have hNq : (p + 3) ^ 9 ≤ q := by dsimp [q, centralActionBudget]; linarith
  have hterm : 2 * q * (2 * q + 2) ^ 4 ≤ verticalDecompositionBudget p := by
    change _ ≤ _ + (R + 2) ^ 4
    exact le_add_of_nonneg_right (by positivity)
  have hheight : (R + 2) ^ 4 ≤ verticalDecompositionBudget p := by
    change _ ≤ 2 * q * (2 * q + 2) ^ 4 + _
    have h : 0 ≤ 2 * q * (2 * q + 2) ^ 4 := by positivity
    linarith
  have hcentral (i : S) (z : L) : ⁅b i, z⁆ = 0 := by
    apply D.filtration.top_layer_central
    rw [hlayers s]
    exact Submodule.subset_span ⟨i, i.property, rfl⟩
  have hucentral (i : S) (z : ℝ ⊗[ℚ] L) : ⁅(N : ℝ) • b.baseChange ℝ i, z⁆ = 0 :=
    scaled_real_basis_central b i (hcentral i) N z
  refine ⟨J, inst, η, v, hcard.trans (Real.exp_le_exp.mpr hterm), ?_, hv, ?_, ?_, herr⟩
  · intro j i
    exact (basisFrequency_logHeight_le D.basis b S N hN (ν j) hR (hd.trans (hpq.trans hqR))
      (hNp.trans (Real.exp_le_exp.mpr (hNq.trans hqR)))
      (fun a => (hν j a).trans (Real.exp_le_exp.mpr hfreq))
      (fun a c => (hbinv a c).trans hbas) i).trans hheight
  · intro j z hz x
    apply central_span_character (fun i : S => (N : ℝ) • b.baseChange ℝ i) hucentral
      (realifyFunctional (η j)) (v j) ?_ ?_ x
    · intro i r y
      have h := hchar j i (r : CircleFourier.Circle) y
      rw [hact] at h
      change _ = character ((r * realifyFunctional (basisFrequency b S N (ν j))
        ((N : ℝ) • b.baseChange ℝ i) : ℝ) : CircleFourier.Circle) * _
      rw [realify_basisFrequency_direction b S N hN (ν j) i]
      simpa only [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_comm] using h
    · exact D.filtration.realLayer_le_span_scaled_basis b s S (hlayers s) N hN hz
  · intro z c hc
    apply hpres (fun x => z • x) c ?_ hc
    intro i t x
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [hact, hact, ← mul_smul, ← mul_smul]
    rw [(realBCHLine_commute _ (hucentral i) r z).eq]

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3

open Module NilpotentLieFiltration

noncomputable def squareGeometryBudget (p : ℝ) : ℝ :=
  ((p + 3) ^ 11 + 2 * p + 5) ^ 11

theorem squareGeometryBudget_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ squareGeometryBudget p := by
  unfold squareGeometryBudget
  positivity

theorem squareGeometryBudget_polynomial :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → squareGeometryBudget p ≤ (p + C) ^ C := by
  refine ⟨132, by decide, ?_⟩
  intro p hp
  have ht : 1 ≤ p + 5 := by linarith
  have hsmall : 2 * p + 5 ≤ (p + 5) ^ 2 := by nlinarith [sq_nonneg p]
  have htwo : (p + 5) ^ 2 ≤ (p + 5) ^ 11 := pow_le_pow_right₀ ht (by decide)
  have hbig : (p + 3) ^ 11 ≤ (p + 5) ^ 11 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hinner : (p + 3) ^ 11 + 2 * p + 5 ≤ (p + 5) ^ 12 := by
    calc
      _ ≤ 2 * (p + 5) ^ 11 := by linarith
      _ ≤ (p + 5) * (p + 5) ^ 11 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  calc
    squareGeometryBudget p ≤ ((p + 5) ^ 12) ^ 11 :=
      pow_le_pow_left₀ (by positivity) hinner _
    _ = (p + 5) ^ 132 := by rw [← pow_mul]
    _ ≤ (p + (132 : ℕ)) ^ (132 : ℕ) :=
      pow_le_pow_left₀ (by linarith) (by norm_num) _

namespace RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem exists_controlled_square_geometry {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ)
      (hlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))
      (N : ℕ) (hN : 0 < N)
      (hin : scaledIntegerGrid N ⊆ bchSubgroupCoordinates
        (D.filtration.squareFinBasis b w (hlayers 2)) (D.filtration.squareLattice D.lattice))
      (hout : bchSubgroupCoordinates (D.filtration.squareFinBasis b w (hlayers 2))
        (D.filtration.squareLattice D.lattice) ⊆ denominatorGrid N),
      (∀ i j, rationalLogHeight (D.basis.repr (b i) j) ≤ p + 1) ∧
      (D.filtration.squareFiltration.ofAdaptedBasis
        (D.filtration.squareFinBasis b w (hlayers 2)) (squareFinWeight w)
        (D.filtration.squareFinBasis_layers b w hlayers)
        (D.filtration.squareLattice D.lattice) N hN hin hout).GeometryComplexityLE
          (squareGeometryBudget p) := by
  obtain ⟨b, w, l, _, _, hlayers, hb, _, hc, hl, hlp, hin, hout⟩ :=
    D.exists_controlled_adapted_basis hp hD
  let q : ℝ := (p + 3) ^ 11 + 2 * p + 3
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqbr : (p + 3) ^ 11 + 1 ≤ q := by dsimp [q]; linarith
  have hdim : (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ p := by
    simpa only [Fintype.card_fin, finrank_eq_card_basis D.basis] using hD.1
  have h2dim : 2 * (Fintype.card (Fin (finrank ℚ L)) : ℝ) ≤ q := by
    have hpow : 0 ≤ (p + 3) ^ 11 := by positivity
    dsimp [q]
    linarith
  have hH : (⌈Real.exp ((p + 3) ^ 11)⌉₊ : ℝ) ≤ Real.exp q :=
    (ceil_exp_le_exp_add_one (by positivity)).trans (Real.exp_le_exp.mpr hqbr)
  have hgrid : (l : ℝ) ≤ Real.exp q := by
    apply hlp.trans (Real.exp_le_exp.mpr _)
    have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ p + 3) (by decide : 9 ≤ 11)
    dsimp [q]
    linarith
  obtain ⟨N, hN, hinner, houter, hgeom⟩ := D.filtration.exists_square_rational_model
    b w hlayers D.lattice hl (one_le_ceil_exp _)
    (fun i j k => rationalHeightLE_ceil_exp (hc i j k)) hin hout hq h2dim hH hgrid
  refine ⟨b, w, hlayers, N, hN, hinner, houter, hb, ?_⟩
  have he : q + 2 = (p + 3) ^ 11 + 2 * p + 5 := by dsimp [q]; ring
  simpa only [he, squareGeometryBudget] using hgeom

end RationalFilteredNilmanifold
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

theorem exists_controlled_vertical_decomposition (T : D.Niltest w)
    {p : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p)
    (δ : ℝ) (hδ : 0 < δ) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (η : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest w),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (η j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j, (U j).ComplexityLE p ∧ (U j).orbit = T.orbit) ∧
      (∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j).observable (z • x) =
          character ((realifyFunctional (η j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x) ∧
      (∀ j, (∃ x, (U j).observable x ≠ 0) → ∀ z : D.RealGroup,
        z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
          ∃ n : ℤ, realifyFunctional (η j) z.coord = n) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c * T.observable x) →
        ∀ j x, (U j).observable (z • x) = c * (U j).observable x) ∧
      (∀ x, ‖(∑ j, (U j).observable x) - T.observable x‖ ≤ δ) ∧
      ∀ x : σ → ℤ, ‖(∑ j, (U j).eval x) - T.eval x‖ ≤ δ := by
  let := D.metricSpace
  have hK : (T.lipBound : ℝ) ≤ Real.exp p := by
    have h := observable_budget hT
    have hB := T.normBound.coe_nonneg
    linarith
  obtain ⟨J, inst, η, v, hcard, hheight, hv, hchar, hpres, herr⟩ :=
    D.exists_controlled_vertical_decomposition hp hT.1 T.observable T.lipBound T.normBound
      T.lipschitz T.norm_le hK δ hδ hδp
  let U : J → D.Niltest w := fun j =>
    { orbit := T.orbit
      observable := v j
      normBound := T.normBound
      lipBound := T.lipBound
      norm_le := (hv j).2
      lipschitz := (hv j).1 }
  refine ⟨J, inst, η, U, hcard, hheight, fun j => ⟨hT, rfl⟩, hchar, ?_, hpres, herr, ?_⟩
  · intro j hne z hz hΓ
    exact vertical_frequency_integral_on_lattice D.filtration D.realLattice (η j) (v j)
      (hchar j) hne z hz hΓ
  · intro x
    exact herr (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x T.orbit))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

section

namespace Erdos3.RationalFilteredNilmanifold.Niltest

open CircleFourier
open scoped TensorProduct BigOperators

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L s d} {w : σ → ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_vertical_decomposition_preserving_bounds (T : D.Niltest w)
    {p rho : ℝ} (hp : 0 ≤ p) (hT : T.ComplexityLE p) (hrho : 0 < rho)
    (hrhop : rho⁻¹ ≤ Real.exp p) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
    ∃ (eta : J → L →ₗ[ℚ] ℚ) (U : J → D.Niltest w),
      (Fintype.card J : ℝ) ≤ Real.exp (verticalDecompositionBudget p) ∧
      (∀ j i, rationalLogHeight (eta j (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ j, (U j).ComplexityLE p ∧ (U j).orbit = T.orbit ∧
        (U j).normBound = T.normBound ∧ (U j).lipBound = T.lipBound) ∧
      (∀ j (z : D.RealGroup), z ∈ D.filtration.realification.subgroup s → ∀ x,
        (U j).observable (z • x) =
          character ((realifyFunctional (eta j) z.coord : ℝ) : CircleFourier.Circle) * (U j).observable x) ∧
      (∀ j, (∃ x, (U j).observable x ≠ 0) → ∀ z : D.RealGroup,
        z ∈ D.filtration.realification.subgroup s → z ∈ D.realLattice →
          ∃ n : ℤ, realifyFunctional (eta j) z.coord = n) ∧
      (∀ x, ‖(∑ j, (U j).observable x) - T.observable x‖ ≤ rho) ∧
      ∀ x : σ → ℤ, ‖(∑ j, (U j).eval x) - T.eval x‖ ≤ rho := by
  let := D.metricSpace
  have hK : (T.lipBound : ℝ) ≤ Real.exp p := by
    have h := observable_budget hT
    have hB := T.normBound.coe_nonneg
    linarith
  obtain ⟨J, inst, eta, v, hcard, hheight, hv, hchar, _, herr⟩ :=
    D.exists_controlled_vertical_decomposition hp hT.1 T.observable T.lipBound T.normBound
      T.lipschitz T.norm_le hK rho hrho hrhop
  let U : J → D.Niltest w := fun j =>
    { orbit := T.orbit
      observable := v j
      normBound := T.normBound
      lipBound := T.lipBound
      norm_le := (hv j).2
      lipschitz := (hv j).1 }
  refine ⟨J, inst, eta, U, hcard, hheight, fun _ => ⟨hT, rfl, rfl, rfl⟩, hchar, ?_, herr, ?_⟩
  · intro j hne z hz hGamma
    exact vertical_frequency_integral_on_lattice D.filtration D.realLattice (eta j) (v j)
      (hchar j) hne z hz hGamma
  · intro x
    exact herr (QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval w x T.orbit))

end Erdos3.RationalFilteredNilmanifold.Niltest

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NativeFixedVerticalPower
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_vertical_pair_precision :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ q r rho eta : ℝ,
      p ≤ q ∧ p ≤ r ∧ q ≤ (p + C) ^ C ∧ r ≤ (p + C) ^ C ∧
      verticalDecompositionBudget q ≤ (p + C) ^ C ∧
      verticalDecompositionBudget r ≤ (p + C) ^ C ∧
      0 < rho ∧ 0 < eta ∧ rho⁻¹ ≤ Real.exp q ∧ eta⁻¹ ≤ Real.exp r ∧
      rho + Real.exp (verticalDecompositionBudget q) * eta ≤ Real.exp (-p) / 2 ∧
      Real.exp (-((p + C) ^ C)) ≤ (Real.exp (-p) / 2) /
        (Real.exp (verticalDecompositionBudget q) * Real.exp (verticalDecompositionBudget r)) := by
  obtain ⟨c, _, hV⟩ := exists_verticalDecompositionBudget_bound
  let Q : Polynomial ℕ := Polynomial.X + 4
  let R : Polynomial ℕ := Q + (Q + Polynomial.C c) ^ c
  let P : Polynomial ℕ := R + (R + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp
  let q := p + 4
  let r := q + (q + c) ^ c
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hf : 0 ≤ (q + c) ^ c := by positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hqr : q ≤ r := by dsimp [r]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hg : 0 ≤ (r + c) ^ c := by positivity
  have hb : r + (r + c) ^ c ≤ (p + C) ^ C := by
    simpa [P, R, Q, r, q, Polynomial.eval₂_pow] using hbudget p hp
  have hrC : r ≤ (p + C) ^ C := by linarith
  have hVq := hV q hq
  have hVr := hV r hr
  have hVqC : verticalDecompositionBudget q ≤ (p + C) ^ C := by
    have hfR : (q + c) ^ c ≤ r := by dsimp [r]; linarith
    exact hVq.trans (hfR.trans hrC)
  have hVrC : verticalDecompositionBudget r ≤ (p + C) ^ C := by linarith
  have hscaled : Real.exp (verticalDecompositionBudget q) * Real.exp (-r) ≤ Real.exp (-q) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp [r]
    linarith
  have he4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hsplit : Real.exp (-q) * Real.exp 4 = Real.exp (-p) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [q]
    ring
  have hfour : Real.exp (-q) * 4 ≤ Real.exp (-p) := by
    rw [← hsplit]
    exact mul_le_mul_of_nonneg_left he4 (Real.exp_nonneg _)
  have hsmall : Real.exp (-q) + Real.exp (verticalDecompositionBudget q) * Real.exp (-r) ≤
      Real.exp (-p) / 2 := by linarith
  refine ⟨q, r, Real.exp (-q), Real.exp (-r), hpq, hpq.trans hqr, hqr.trans hrC, hrC,
    hVqC, hVrC, Real.exp_pos _, Real.exp_pos _, ?_, ?_, hsmall, ?_⟩
  · simp only [Real.exp_neg, inv_inv, le_refl]
  · simp only [Real.exp_neg, inv_inv, le_refl]
  · apply (le_div_iff₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
    have hloss : q + verticalDecompositionBudget q + verticalDecompositionBudget r ≤ (p + C) ^ C := by
      have hstep : q + verticalDecompositionBudget q ≤ r := by dsimp [r]; linarith
      linarith
    calc
      _ ≤ Real.exp (-(q + verticalDecompositionBudget q + verticalDecompositionBudget r)) *
          (Real.exp (verticalDecompositionBudget q) * Real.exp (verticalDecompositionBudget r)) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = Real.exp (-q) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (-p) / 2 := by linarith [Real.exp_pos (-q)]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_expect_three_le {G : Type*} [Fintype G] [Nonempty G]
    (u v w : G → ℂ) {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ∀ x, ‖u x‖ ≤ A) (hv : ∀ x, ‖v x‖ ≤ B) (hw : ∀ x, ‖w x‖ ≤ C) :
    ‖𝔼 x, u x * v x * w x‖ ≤ A * B * C := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  simp only [norm_mul]
  exact mul_le_mul (mul_le_mul (hu x) (hv x) (norm_nonneg _) hA) (hw x)
    (norm_nonneg _) (mul_nonneg hA hB)

theorem exists_correlating_partner_components {G I J : Type*}
    [AddCommGroup G] [Fintype G] [Fintype I] [Fintype J]
    (U Q R : G → ℂ) (V : I → G → ℂ) (W : J → G → ℂ) (h : G)
    {delta C D rho eta : ℝ} (hdelta : 0 < delta) (hC : 0 < C) (hD : 0 < D)
    (heta : 0 ≤ eta) (hI : (Fintype.card I : ℝ) ≤ C) (hJ : (Fintype.card J : ℝ) ≤ D)
    (hU : ∀ x, ‖U x‖ ≤ 1) (hR : ∀ x, ‖R x‖ ≤ 1)
    (hV : ∀ i x, ‖V i x‖ ≤ 1)
    (hQapprox : ∀ x, ‖Q x - ∑ i, V i x‖ ≤ rho)
    (hRapprox : ∀ x, ‖R x - ∑ j, W j x‖ ≤ eta)
    (hsmall : rho + C * eta ≤ delta / 2)
    (hcorr : delta ≤ ‖𝔼 x, U x * Q x * R (x + h)‖) :
    ∃ i j, (delta / 2) / (C * D) ≤ ‖𝔼 x, U x * V i x * W j (x + h)‖ := by
  have hrho : 0 ≤ rho := (norm_nonneg _).trans (hQapprox 0)
  let ea : G → ℂ := fun x => Q x - ∑ i, V i x
  let eb : I → G → ℂ := fun _ x => R x - ∑ j, W j x
  have hfirst : ‖𝔼 x, U x * ea x * R (x + h)‖ ≤ rho := by
    have h := norm_expect_three_le U ea (fun x => R (x + h)) (by norm_num : (0 : ℝ) ≤ 1)
      hrho hU hQapprox (fun x => hR (x + h))
    simpa only [one_mul, mul_one] using h
  have hsecond (i : I) : ‖𝔼 x, U x * V i x * eb i (x + h)‖ ≤ eta := by
    have h := norm_expect_three_le U (V i) (fun x => eb i (x + h))
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
      hU (hV i) (fun x => hRapprox (x + h))
    simpa only [one_mul] using h
  apply exists_model_partner Q R ea U V (fun _ j => W j) eb (fun _ => 1) (fun _ _ => 1)
    (fun x => by dsimp only [ea]; simp only [one_mul]; ring)
    (fun _ x => by dsimp only [eb]; simp only [one_mul]; ring)
    h hdelta hC hD
  · simpa only [norm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hI
  · intro _
    simpa only [norm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hJ
  · exact hfirst
  · exact hsecond
  · simp only [norm_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right hI heta)).trans hsmall
  · exact hcorr

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_fixed_partner_components {G K : Type*} {I J : K → Type*}
    [AddCommGroup G] [Fintype G] [Fintype K]
    [∀ k, Fintype (I k)] [∀ k, Fintype (J k)]
    (H : Finset G) (hH : H.Nonempty) (U : G → K → G → ℂ) (Q R : K → G → ℂ)
    (V : ∀ k, I k → G → ℂ) (W : ∀ k, J k → G → ℂ)
    {delta C D rho eta budget : ℝ} (hdelta : 0 < delta) (hC : 0 < C) (hD : 0 < D)
    (heta : 0 ≤ eta) (hI : ∀ k, (Fintype.card (I k) : ℝ) ≤ C)
    (hJ : ∀ k, (Fintype.card (J k) : ℝ) ≤ D) (hCD : C * D ≤ Real.exp budget)
    (hU : ∀ h ∈ H, ∀ k x, ‖U h k x‖ ≤ 1) (hR : ∀ k x, ‖R k x‖ ≤ 1)
    (hV : ∀ k i x, ‖V k i x‖ ≤ 1)
    (hQapprox : ∀ k x, ‖Q k x - ∑ i, V k i x‖ ≤ rho)
    (hRapprox : ∀ k x, ‖R k x - ∑ j, W k j x‖ ≤ eta)
    (hsmall : rho + C * eta ≤ delta / 2)
    (hcorr : ∀ h ∈ H, ∀ k, delta ≤ ‖𝔼 x, U h k x * Q k x * R k (x + h)‖) :
    ∃ (q : ∀ k, I k × J k) (S : Finset G), S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-budget * Fintype.card K) * H.card ≤ (S.card : ℝ) ∧
      ∀ h ∈ S, ∀ k,
        (delta / 2) / (C * D) ≤ ‖𝔼 x, U h k x * V k (q k).1 x * W k (q k).2 (x + h)‖ := by
  let rel : ∀ (_ : G) (k : K), I k × J k → Prop := fun h k p =>
    (delta / 2) / (C * D) ≤ ‖𝔼 x, U h k x * V k p.1 x * W k p.2 (x + h)‖
  apply exists_large_fixed_dependent_choices H hH rel
  · intro h hh k
    obtain ⟨i, j, hij⟩ := exists_correlating_partner_components (U h k) (Q k) (R k) (V k) (W k) h
      hdelta hC hD heta (hI k) (hJ k) (hU h hh k) (hR k) (hV k)
      (hQapprox k) (hRapprox k) hsmall (hcorr h hh k)
    exact ⟨(i, j), hij⟩
  · intro k
    rw [Fintype.card_prod, Nat.cast_mul]
    exact (mul_le_mul (hI k) (hJ k) (Nat.cast_nonneg _) hC.le).trans hCD

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_native_vertical_pair_on_finset
    {X σ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
    (D : RationalFilteredNilmanifold L s d) (D' : RationalFilteredNilmanifold M s e)
    {w : σ → ℕ} (Q : D.Niltest w) (R : D'.Niltest w)
    {p q delta rho eta : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hdelta : 0 < delta)
    (hrho : 0 < rho) (heta : 0 < eta) (hrhop : rho⁻¹ ≤ Real.exp p) (hetaq : eta⁻¹ ≤ Real.exp q)
    (hQc : Q.ComplexityLE p) (hRc : R.ComplexityLE q)
    (hQcap : (Q.normBound : ℝ) ≤ 1) (hRcap : (R.normBound : ℝ) ≤ 1)
    (hsmall : rho + Real.exp (verticalDecompositionBudget p) * eta ≤ delta / 2)
    (B : Finset X) (hB : B.Nonempty) (sample : X → σ → ℤ) (U : X → ℂ)
    (hU : ∀ x ∈ B, ‖U x‖ ≤ 1)
    (hcorr : delta ≤ ‖𝔼 x ∈ B, U x * Q.eval (sample x) * R.eval (sample x)‖) :
    ∃ (freq : L →ₗ[ℚ] ℚ) (freq' : M →ₗ[ℚ] ℚ) (V : D.Niltest w) (W : D'.Niltest w),
      V.ComplexityLE p ∧ V.orbit = Q.orbit ∧ V.normBound = Q.normBound ∧
      W.ComplexityLE q ∧ W.orbit = R.orbit ∧ W.normBound = R.normBound ∧
      (∀ i, rationalLogHeight (freq (D.basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ i, rationalLogHeight (freq' (D'.basis i)) ≤ verticalDecompositionBudget q) ∧
      (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
        V.observable (z • x) = character ((realifyFunctional freq z.coord : ℝ) : CircleFourier.Circle) *
          V.observable x) ∧
      (∀ z, z ∈ D'.filtration.realification.subgroup s → ∀ x,
        W.observable (z • x) = character ((realifyFunctional freq' z.coord : ℝ) : CircleFourier.Circle) *
          W.observable x) ∧
      (delta / 2) / (Real.exp (verticalDecompositionBudget p) * Real.exp (verticalDecompositionBudget q)) ≤
        ‖𝔼 x ∈ B, U x * V.eval (sample x) * W.eval (sample x)‖ := by
  obtain ⟨I, instI, freqV, V, hI, hheightV, hcertV, hvertV, _, _, happroxV⟩ :=
    Q.exists_vertical_decomposition_preserving_bounds hp hQc hrho hrhop
  let := instI
  obtain ⟨J, instJ, freqW, W, hJ, hheightW, hcertW, hvertW, _, _, happroxW⟩ :=
    R.exists_vertical_decomposition_preserving_bounds hq hRc heta hetaq
  let := instJ
  obtain ⟨i, j, hbias⟩ := exists_correlating_components_on_finset B hB U
    (fun x => Q.eval (sample x)) (fun x => R.eval (sample x))
    (fun i x => (V i).eval (sample x)) (fun j x => (W j).eval (sample x))
    hdelta (Real.exp_pos _) (Real.exp_pos _) hrho.le heta.le hI hJ hU
    (fun x _ => (R.norm_eval_le (sample x)).trans hRcap)
    (fun i x _ => ((V i).norm_eval_le (sample x)).trans (by rw [(hcertV i).2.2.1]; exact hQcap))
    (fun x _ => by simpa only [norm_sub_rev] using happroxV (sample x))
    (fun x _ => by simpa only [norm_sub_rev] using happroxW (sample x)) hsmall hcorr
  exact ⟨freqV i, freqW j, V i, W j, (hcertV i).1, (hcertV i).2.1, (hcertV i).2.2.1,
    (hcertW j).1, (hcertW j).2.1, (hcertW j).2.2.1, hheightV i, hheightW j, hvertV i, hvertW j, hbias⟩

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_fixed_native_vertical_partners
    {K σ : Type*} [Fintype K] {L L' : K → Type*}
    [∀ k, LieRing (L k)] [∀ k, LieAlgebra ℚ (L k)]
    [∀ k, LieRing (L' k)] [∀ k, LieAlgebra ℚ (L' k)] {s : ℕ} {d d' : K → ℕ}
    [∀ k, TopologicalSpace (ℝ ⊗[ℚ] L k)] [∀ k, IsTopologicalAddGroup (ℝ ⊗[ℚ] L k)]
    [∀ k, ContinuousSMul ℝ (ℝ ⊗[ℚ] L k)] [∀ k, T2Space (ℝ ⊗[ℚ] L k)]
    [∀ k, TopologicalSpace (ℝ ⊗[ℚ] L' k)] [∀ k, IsTopologicalAddGroup (ℝ ⊗[ℚ] L' k)]
    [∀ k, ContinuousSMul ℝ (ℝ ⊗[ℚ] L' k)] [∀ k, T2Space (ℝ ⊗[ℚ] L' k)]
    (D : ∀ k, RationalFilteredNilmanifold (L k) s (d k))
    (D' : ∀ k, RationalFilteredNilmanifold (L' k) s (d' k)) {w : σ → ℕ}
    (Q : ∀ k, (D k).Niltest w) (R : ∀ k, (D' k).Niltest w)
    {p q delta rho eta : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hdelta : 0 < delta)
    (hrho : 0 < rho) (heta : 0 < eta) (hrhop : rho⁻¹ ≤ Real.exp p) (hetaq : eta⁻¹ ≤ Real.exp q)
    (hQc : ∀ k, (Q k).ComplexityLE p) (hRc : ∀ k, (R k).ComplexityLE q)
    (hQcap : ∀ k, ((Q k).normBound : ℝ) ≤ 1) (hRcap : ∀ k, ((R k).normBound : ℝ) ≤ 1)
    (hsmall : rho + Real.exp (verticalDecompositionBudget p) * eta ≤ delta / 2)
    (N : ℕ) [NeZero N] (H : Finset (ZMod N)) (hH : H.Nonempty)
    (U : ZMod N → K → ZMod N → ℂ) (hU : ∀ h ∈ H, ∀ k n, ‖U h k n‖ ≤ 1)
    (hcorr : ∀ h ∈ H, ∀ k, delta ≤ ‖𝔼 n,
      U h k n * (Q k).evalCyclic N (fun _ => n) * (R k).evalCyclic N (fun _ => n + h)‖) :
    ∃ (freq : ∀ k, L k →ₗ[ℚ] ℚ) (freq' : ∀ k, L' k →ₗ[ℚ] ℚ)
      (V : ∀ k, (D k).Niltest w) (W : ∀ k, (D' k).Niltest w) (S : Finset (ZMod N)),
      S ⊆ H ∧ S.Nonempty ∧
      Real.exp (-(verticalDecompositionBudget p + verticalDecompositionBudget q) * Fintype.card K) *
        H.card ≤ (S.card : ℝ) ∧
      (∀ k, (V k).ComplexityLE p ∧ (V k).orbit = (Q k).orbit ∧ ((V k).normBound : ℝ) ≤ 1) ∧
      (∀ k, (W k).ComplexityLE q ∧ (W k).orbit = (R k).orbit ∧ ((W k).normBound : ℝ) ≤ 1) ∧
      (∀ k i, rationalLogHeight (freq k ((D k).basis i)) ≤ verticalDecompositionBudget p) ∧
      (∀ k i, rationalLogHeight (freq' k ((D' k).basis i)) ≤ verticalDecompositionBudget q) ∧
      (∀ k (z : (D k).RealGroup), z ∈ (D k).filtration.realification.subgroup s → ∀ x,
        (V k).observable (z • x) =
          character ((realifyFunctional (freq k) z.coord : ℝ) : CircleFourier.Circle) * (V k).observable x) ∧
      (∀ k (z : (D' k).RealGroup), z ∈ (D' k).filtration.realification.subgroup s → ∀ x,
        (W k).observable (z • x) =
          character ((realifyFunctional (freq' k) z.coord : ℝ) : CircleFourier.Circle) * (W k).observable x) ∧
      ∀ h ∈ S, ∀ k, (delta / 2) /
        (Real.exp (verticalDecompositionBudget p) * Real.exp (verticalDecompositionBudget q)) ≤
        ‖𝔼 n, U h k n * (V k).evalCyclic N (fun _ => n) * (W k).evalCyclic N (fun _ => n + h)‖ := by
  classical
  choose I instI freqV V hI hheightV hcertV hvertV hintV hobsV happroxV using
    fun k => (Q k).exists_vertical_decomposition_preserving_bounds hp (hQc k) hrho hrhop
  let : ∀ k, Fintype (I k) := instI
  choose J instJ freqW W hJ hheightW hcertW hvertW hintW hobsW happroxW using
    fun k => (R k).exists_vertical_decomposition_preserving_bounds hq (hRc k) heta hetaq
  let : ∀ k, Fintype (J k) := instJ
  have hVcap (k : K) (i : I k) (n : ZMod N) : ‖(V k i).evalCyclic N (fun _ => n)‖ ≤ 1 := by
    apply ((V k i).norm_evalCyclic_le N _).trans
    rw [(hcertV k i).2.2.1]
    exact hQcap k
  have hRcap' (k : K) (n : ZMod N) : ‖(R k).evalCyclic N (fun _ => n)‖ ≤ 1 :=
    ((R k).norm_evalCyclic_le N _).trans (hRcap k)
  have hQa (k : K) (n : ZMod N) :
      ‖(Q k).evalCyclic N (fun _ => n) - ∑ i, (V k i).evalCyclic N (fun _ => n)‖ ≤ rho := by
    simpa only [RationalFilteredNilmanifold.Niltest.evalCyclic, norm_sub_rev] using
      happroxV k (fun _ => (n.val : ℤ))
  have hRa (k : K) (n : ZMod N) :
      ‖(R k).evalCyclic N (fun _ => n) - ∑ j, (W k j).evalCyclic N (fun _ => n)‖ ≤ eta := by
    simpa only [RationalFilteredNilmanifold.Niltest.evalCyclic, norm_sub_rev] using
      happroxW k (fun _ => (n.val : ℤ))
  have hcount : Real.exp (verticalDecompositionBudget p) * Real.exp (verticalDecompositionBudget q) ≤
      Real.exp (verticalDecompositionBudget p + verticalDecompositionBudget q) :=
    (Real.exp_add _ _).symm.le
  obtain ⟨choices, S, hsub, hSn, hsize, hbias⟩ := exists_fixed_partner_components H hH U
    (fun k n => (Q k).evalCyclic N (fun _ => n)) (fun k n => (R k).evalCyclic N (fun _ => n))
    (fun k i n => (V k i).evalCyclic N (fun _ => n)) (fun k j n => (W k j).evalCyclic N (fun _ => n))
    hdelta (Real.exp_pos _) (Real.exp_pos _) heta.le hI hJ hcount hU hRcap' hVcap hQa hRa hsmall hcorr
  refine ⟨(fun k => freqV k (choices k).1), (fun k => freqW k (choices k).2),
    (fun k => V k (choices k).1), (fun k => W k (choices k).2), S, hsub, hSn, hsize, ?_, ?_,
    (fun k => hheightV k (choices k).1), (fun k => hheightW k (choices k).2),
    (fun k => hvertV k (choices k).1), (fun k => hvertW k (choices k).2), hbias⟩
  · intro k
    refine ⟨(hcertV k (choices k).1).1, (hcertV k (choices k).1).2.1, ?_⟩
    rw [(hcertV k (choices k).1).2.2.1]
    exact hQcap k
  · intro k
    refine ⟨(hcertW k (choices k).2).1, (hcertW k (choices k).2).2.1, ?_⟩
    rw [(hcertW k (choices k).2).2.2.1]
    exact hRcap k

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_native_vertical_pair_power :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X σ L M : Type*}
      [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M] {s d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L s d) (D' : RationalFilteredNilmanifold M s e)
      {w : σ → ℕ} (Q : D.Niltest w) (R : D'.Niltest w) (p : ℝ), 0 ≤ p →
      Q.ComplexityLE p → R.ComplexityLE p →
      (Q.normBound : ℝ) ≤ 1 → (R.normBound : ℝ) ≤ 1 →
      ∀ (B : Finset X), B.Nonempty → ∀ (sample : X → σ → ℤ) (U : X → ℂ),
      (∀ x ∈ B, ‖U x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 x ∈ B, U x * Q.eval (sample x) * R.eval (sample x)‖ →
      ∃ (freq : L →ₗ[ℚ] ℚ) (freq' : M →ₗ[ℚ] ℚ) (V : D.Niltest w) (W : D'.Niltest w),
        V.ComplexityLE ((p + C) ^ C) ∧ V.orbit = Q.orbit ∧ V.normBound = Q.normBound ∧
        W.ComplexityLE ((p + C) ^ C) ∧ W.orbit = R.orbit ∧ W.normBound = R.normBound ∧
        (∀ i, rationalLogHeight (freq (D.basis i)) ≤ (p + C) ^ C) ∧
        (∀ i, rationalLogHeight (freq' (D'.basis i)) ≤ (p + C) ^ C) ∧
        (∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
          V.observable (z • x) = character ((realifyFunctional freq z.coord : ℝ) : CircleFourier.Circle) *
            V.observable x) ∧
        (∀ z, z ∈ D'.filtration.realification.subgroup s → ∀ x,
          W.observable (z • x) = character ((realifyFunctional freq' z.coord : ℝ) : CircleFourier.Circle) *
            W.observable x) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 x ∈ B, U x * V.eval (sample x) * W.eval (sample x)‖ := by
  obtain ⟨C, hC, hprecision⟩ := exists_vertical_pair_precision
  refine ⟨C, hC, ?_⟩
  intro X σ L M _ _ _ _ s d e _ _ _ _ _ _ _ _ D D' w Q R p hp hQ hR hQcap hRcap
    B hB sample U hU hcorr
  obtain ⟨q, r, rho, eta, hpq, hpr, hqC, hrC, hVq, hVr, hrho, heta, hrhoq, hetar, hsmall, hloss⟩ :=
    hprecision p hp
  obtain ⟨freq, freq', V, W, hVc, hVo, hVn, hWc, hWo, hWn, hVheight, hWheight, hvertV, hvertW, hbias⟩ :=
    exists_native_vertical_pair_on_finset D D' Q R (hp.trans hpq) (hp.trans hpr)
      (Real.exp_pos _) hrho heta hrhoq hetar (hQ.mono hpq) (hR.mono hpr)
      hQcap hRcap hsmall B hB sample U hU hcorr
  exact ⟨freq, freq', V, W, hVc.mono hqC, hVo, hVn, hWc.mono hrC, hWo, hWn,
    fun i => (hVheight i).trans hVq, fun i => (hWheight i).trans hVr, hvertV, hvertW, hloss.trans hbias⟩

end Erdos3

end

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem exists_fixed_native_vertical_power :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K σ : Type*} [Fintype K] {L L' : K → Type*}
      [∀ k, LieRing (L k)] [∀ k, LieAlgebra ℚ (L k)]
      [∀ k, LieRing (L' k)] [∀ k, LieAlgebra ℚ (L' k)] {s : ℕ} {d d' : K → ℕ}
      [∀ k, TopologicalSpace (ℝ ⊗[ℚ] L k)] [∀ k, IsTopologicalAddGroup (ℝ ⊗[ℚ] L k)]
      [∀ k, ContinuousSMul ℝ (ℝ ⊗[ℚ] L k)] [∀ k, T2Space (ℝ ⊗[ℚ] L k)]
      [∀ k, TopologicalSpace (ℝ ⊗[ℚ] L' k)] [∀ k, IsTopologicalAddGroup (ℝ ⊗[ℚ] L' k)]
      [∀ k, ContinuousSMul ℝ (ℝ ⊗[ℚ] L' k)] [∀ k, T2Space (ℝ ⊗[ℚ] L' k)]
      (D : ∀ k, RationalFilteredNilmanifold (L k) s (d k))
      (D' : ∀ k, RationalFilteredNilmanifold (L' k) s (d' k)) {w : σ → ℕ}
      (Q : ∀ k, (D k).Niltest w) (R : ∀ k, (D' k).Niltest w)
      {p : ℝ}, 0 ≤ p → (Fintype.card K : ℝ) ≤ p →
      (∀ k, (Q k).ComplexityLE p) → (∀ k, (R k).ComplexityLE p) →
      (∀ k, (Q k).normBound ≤ 1) → (∀ k, (R k).normBound ≤ 1) →
      ∀ (N : ℕ) [NeZero N] (H : Finset (ZMod N)), H.Nonempty →
      ∀ U : ZMod N → K → ZMod N → ℂ,
      (∀ h ∈ H, ∀ k n, ‖U h k n‖ ≤ 1) →
      (∀ h ∈ H, ∀ k, Real.exp (-p) ≤ ‖𝔼 n,
        U h k n * (Q k).evalCyclic N (fun _ => n) * (R k).evalCyclic N (fun _ => n + h)‖) →
      ∃ (freq : ∀ k, L k →ₗ[ℚ] ℚ) (freq' : ∀ k, L' k →ₗ[ℚ] ℚ)
        (V : ∀ k, (D k).Niltest w) (W : ∀ k, (D' k).Niltest w) (S : Finset (ZMod N)),
        S ⊆ H ∧ S.Nonempty ∧ Real.exp (-((p + C) ^ C)) * H.card ≤ (S.card : ℝ) ∧
        (∀ k, (V k).ComplexityLE ((p + C) ^ C) ∧ (V k).orbit = (Q k).orbit ∧ (V k).normBound ≤ 1) ∧
        (∀ k, (W k).ComplexityLE ((p + C) ^ C) ∧ (W k).orbit = (R k).orbit ∧ (W k).normBound ≤ 1) ∧
        (∀ k i, rationalLogHeight (freq k ((D k).basis i)) ≤ (p + C) ^ C) ∧
        (∀ k i, rationalLogHeight (freq' k ((D' k).basis i)) ≤ (p + C) ^ C) ∧
        (∀ k z, z ∈ (D k).filtration.realification.subgroup s → ∀ x,
          (V k).observable (z • x) = character
            ((realifyFunctional (freq k) z.coord : ℝ) : CircleFourier.Circle) * (V k).observable x) ∧
        (∀ k z, z ∈ (D' k).filtration.realification.subgroup s → ∀ x,
          (W k).observable (z • x) = character
            ((realifyFunctional (freq' k) z.coord : ℝ) : CircleFourier.Circle) * (W k).observable x) ∧
        ∀ h ∈ S, ∀ k, Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 n,
          U h k n * (V k).evalCyclic N (fun _ => n) * (W k).evalCyclic N (fun _ => n + h)‖ := by
  obtain ⟨c, _, hprecision⟩ := exists_vertical_pair_precision
  let X : Polynomial ℕ := Polynomial.X
  let B := (X + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget (2 * B * X + B)
  refine ⟨C, hC, ?_⟩
  intro K σ _ L L' _ _ _ _ s d d' _ _ _ _ _ _ _ _ D D' w Q R p hp hK hQc hRc hQcap hRcap
    N _ H hH U hU hcorr
  obtain ⟨q, r, rho, eta, hpq, hpr, hqC, hrC, hVq, hVr, hrho, heta, hrhoq, hetar, hsmall, hloss⟩ :=
    hprecision p hp
  have hB0 : 0 ≤ (p + c) ^ c := by positivity
  have hbud : 2 * (p + c) ^ c * p + (p + c) ^ c ≤ (p + C) ^ C := by
    simpa [X, B, Polynomial.eval₂_pow] using hbudget p hp
  have hBC : (p + c) ^ c ≤ (p + C) ^ C := by nlinarith
  have hsizeBudget : (verticalDecompositionBudget q + verticalDecompositionBudget r) *
      Fintype.card K ≤ (p + C) ^ C := by
    calc
      _ ≤ (2 * (p + c) ^ c) * Fintype.card K :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ ≤ (2 * (p + c) ^ c) * p := mul_le_mul_of_nonneg_left hK (by positivity)
      _ ≤ (p + C) ^ C := by linarith
  obtain ⟨freq, freq', V, W, S, hsub, hSn, hsize, hV, hW, hheightV, hheightW, hvertV, hvertW, hbias⟩ :=
    exists_fixed_native_vertical_partners D D' Q R (hp.trans hpq) (hp.trans hpr)
      (Real.exp_pos _) hrho heta hrhoq hetar
      (fun k => (hQc k).mono hpq) (fun k => (hRc k).mono hpr)
      hQcap hRcap hsmall N H hH U hU hcorr
  refine ⟨freq, freq', V, W, S, hsub, hSn, ?_, ?_, ?_, ?_, ?_, hvertV, hvertW, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hsizeBudget))
      (Nat.cast_nonneg _)).trans (by simpa only [neg_mul] using hsize)
  · exact fun k => ⟨(hV k).1.mono (hqC.trans hBC), (hV k).2⟩
  · exact fun k => ⟨(hW k).1.mono (hrC.trans hBC), (hW k).2⟩
  · exact fun k i => (hheightV k i).trans (hVq.trans hBC)
  · exact fun k i => (hheightW k i).trans (hVr.trans hBC)
  · exact fun h hh k => (Real.exp_le_exp.mpr (neg_le_neg hBC)).trans (hloss.trans (hbias h hh k))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProjectedNativeCoefficient
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def adaptedTranslateLinear (w : σ → ℕ) (hw : ∀ i, 0 < w i) (h : σ → ℚ) :
    F.adaptedLieSubalgebra w →ₗ[ℚ] F.adaptedLieSubalgebra w :=
  ((VectorPolynomial.translate h).comp (F.adaptedLieSubalgebra w).incl.toLinearMap).codRestrict
    (F.adaptedLieSubalgebra w).toSubmodule (by
      intro p
      exact (F.mem_adaptedSubmodule w _).mpr
        (F.adapted_translate w hw h ((F.mem_adaptedSubmodule w _).mp p.property)))

@[simp] theorem adaptedTranslateLinear_coe (w : σ → ℕ) (hw : ∀ i, 0 < w i) (h : σ → ℚ)
    (p : F.adaptedLieSubalgebra w) :
    (F.adaptedTranslateLinear w hw h p : VectorPolynomial σ ℚ L) = translate h p.val := rfl

theorem polynomialSymbolMap_adaptedTranslateLinear (w : σ → ℕ) (hw : ∀ i, 0 < w i) (h : σ → ℚ)
    (p : F.adaptedLieSubalgebra w) :
    F.polynomialSymbolMap w (F.adaptedTranslateLinear w hw h p) = F.polynomialSymbolMap w p := by
  exact F.polynomialSymbolMap_translate w hw h p

theorem realPolynomialSymbolMap_translate (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (h : σ → ℚ)
    (p : F.realification.adaptedLieSubalgebra w) :
    F.realPolynomialSymbolMap b ω hF w (F.realification.adaptedTranslateLinear w hw h p) =
      F.realPolynomialSymbolMap b ω hF w p := by
  apply sub_eq_zero.mp
  rw [← map_sub, F.realPolynomialSymbolMap_eq_zero_iff, map_sub, sub_eq_zero]
  exact F.realification.polynomialSymbolMap_adaptedTranslateLinear w hw h p

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)
  (φ : L →ₗ⁅ℚ⁆ M) (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ G.layer j)

theorem realFilteredPolynomialSymbolMap_extended (w : σ → ℕ)
    (x : ℝ ⊗[ℚ] F.adaptedLieSubalgebra w) :
    (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ (F.realExtendedSymbolMap w x) =
      G.realExtendedSymbolMap w ((F.filteredPolynomialMap G φ hφ w).toLinearMap.baseChange ℝ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a p => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem realFilteredPolynomialSymbolMap_polynomial
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ M) (τ : κ → ℕ)
    (hG : ∀ j, G.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (p : F.realification.adaptedLieSubalgebra w) :
    (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ
        (F.realPolynomialSymbolMap b ω hF w p) =
      G.realSymbolOfPolynomial c τ hG w
        (VectorPolynomial.map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) p.val) := by
  obtain ⟨x, rfl⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hF p
  change (F.filteredPolynomialSymbolMap G φ hφ w).toLinearMap.baseChange ℝ
    (F.realSymbolOfPolynomial b ω hF w (F.realAdaptedPolynomialMap w x)) = _
  rw [F.realSymbolOfPolynomial_realAdaptedPolynomialMap,
    F.realFilteredPolynomialSymbolMap_extended,
    ← G.realSymbolOfPolynomial_realAdaptedPolynomialMap c τ hG,
    F.realFilteredPolynomialMap_polynomial]
  rfl

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

variable {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s} {w : σ → ℕ}

noncomputable def PolynomialOrbit.translate (g : F.PolynomialOrbit w)
    (hw : ∀ i, 0 < w i) (h : σ → ℤ) : F.PolynomialOrbit w :=
  polynomialOrbitOfLog (VectorPolynomial.translate (fun i => (h i : ℚ)) g.log)
    (F.adapted_translate w hw _ g.adapted)

@[simp] theorem polynomialOrbitEval_translate (g : F.PolynomialOrbit w)
    (hw : ∀ i, 0 < w i) (h x : σ → ℤ) :
    F.polynomialOrbitEval w x (g.translate hw h) = F.polynomialOrbitEval w (x + h) g := by
  apply NilpotentLieBCHGroup.ext
  change VectorPolynomial.eval (fun i => (x i : ℚ))
      (VectorPolynomial.translate (fun i => (h i : ℚ)) g.log) =
    VectorPolynomial.eval (fun i => ((x + h) i : ℚ)) g.log
  rw [VectorPolynomial.eval_translate]
  simp only [Pi.add_apply, Int.cast_add]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.RationalFilteredNilmanifold

open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

noncomputable def integerOrbitPoint
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)) (n : ℤ) : D.Space :=
  QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
    (fun _ : Unit => 1) (fun _ => n) g)

@[simp] theorem cyclicOrbitPoint_translate
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (h : ℤ) (N : ℕ) [NeZero N] (x : ZMod N) :
    D.cyclicOrbitPoint (g.translate (fun _ => Nat.zero_lt_one) (fun _ => h)) N
      (fun _ : Unit => x) = D.integerOrbitPoint g ((x.val : ℤ) + h) := by
  unfold cyclicOrbitPoint integerOrbitPoint
  rw [NilpotentLieFiltration.polynomialOrbitEval_translate]
  rfl

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}
  (F : DegreeRankLieFiltration L s r)

noncomputable def nativeHorizontalCoefficientHom (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.associatedDegree.realification.PolynomialOrbit w →*
      Multiplicative (ℝ ⊗[ℚ] F.HigherHorizontal (Finsupp.weight w α)) :=
  (F.realHorizontalPolynomialHom hs b ω hF w α).comp
    (F.associatedDegree.realification.polynomialOrbitCoordinates w).toMonoidHom

@[simp] theorem nativeHorizontalCoefficientHom_apply (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ)
    (g : F.associatedDegree.realification.PolynomialOrbit w) :
    Multiplicative.toAdd (F.nativeHorizontalCoefficientHom hs b ω hF w α g) =
      (F.higherHorizontalSymbolCoefficient w α).baseChange ℝ
        (F.associatedDegree.realSymbolOfPolynomial b ω hF w g.log) := rfl

theorem nativeHorizontalCoefficientHom_tensor (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ)
    (g : F.associatedDegree.realification.PolynomialOrbit w)
    (x : ℝ ⊗[ℚ] F.associatedDegree.adaptedLieSubalgebra w)
    (hx : g.log = F.associatedDegree.realAdaptedPolynomialMap w x) :
    Multiplicative.toAdd (F.nativeHorizontalCoefficientHom hs b ω hF w α g) =
      (F.higherHorizontalCoefficient w α).baseChange ℝ x := by
  rw [F.nativeHorizontalCoefficientHom_apply, hx,
    F.associatedDegree.realSymbolOfPolynomial_realAdaptedPolynomialMap]
  exact F.realHorizontalSymbolCoefficient_extended w α x

theorem nativeHorizontalCoefficientHom_translate (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (α : σ →₀ ℕ)
    (g : F.associatedDegree.realification.PolynomialOrbit w) (h : σ → ℤ) :
    F.nativeHorizontalCoefficientHom hs b ω hF w α (g.translate hw h) =
      F.nativeHorizontalCoefficientHom hs b ω hF w α g := by
  change Multiplicative.ofAdd ((F.higherHorizontalSymbolCoefficient w α).baseChange ℝ
    (F.associatedDegree.realPolynomialSymbolMap b ω hF w
      (F.associatedDegree.realification.adaptedTranslateLinear w hw (fun i => (h i : ℚ))
        ⟨g.log, g.property⟩))) = _
  rw [F.associatedDegree.realPolynomialSymbolMap_translate]
  rfl

theorem nativeHorizontalCoefficientHom_basis_independent (hs : 1 ≤ s)
    (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ L) (τ : κ → ℕ)
    (hG : ∀ j, F.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) :
    F.nativeHorizontalCoefficientHom hs b ω hF w α =
      F.nativeHorizontalCoefficientHom hs c τ hG w α := by
  apply MonoidHom.ext
  intro g
  obtain ⟨x, hx⟩ := F.associatedDegree.realAdaptedPolynomialTensor_surjective w b ω hF
    (⟨g.log, g.property⟩ : F.associatedDegree.realification.adaptedLieSubalgebra w)
  have hlog : g.log = F.associatedDegree.realAdaptedPolynomialMap w x :=
    (congrArg Subtype.val hx).symm
  change Multiplicative.toAdd (F.nativeHorizontalCoefficientHom hs b ω hF w α g) =
    Multiplicative.toAdd (F.nativeHorizontalCoefficientHom hs c τ hG w α g)
  rw [F.nativeHorizontalCoefficientHom_tensor hs b ω hF w α g x hlog,
    F.nativeHorizontalCoefficientHom_tensor hs c τ hG w α g x hlog]

end Erdos3.DegreeRankLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s)

noncomputable def realSquarePairHom :
    F.squareFiltration.realification.Group →* (pi (fun _ : Bool => F)).realification.Group :=
  realificationMap (hnil := F.squareFiltration.lowerCentralSeries_eq_bot)
    (hM := (pi (fun _ : Bool => F)).lowerCentralSeries_eq_bot) F.squarePairMap

theorem realSquarePairHom_component (z : F.squareFiltration.realification.Group) (b : Bool) :
    realBCHPiEquiv (fun _ : Bool => F) (F.realSquarePairHom z) b =
      cond b (F.realSquareFstHom z) (F.realSquareSndHom z) := by
  cases b
  · apply NilpotentLieBCHGroup.ext
    change realificationLieHom (liePiEval false) (realificationLieHom F.squarePairMap z.coord) =
      realificationLieHom F.squareSnd z.coord
    induction z.coord using TensorProduct.inductionOn with
    | tmul r x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  · apply NilpotentLieBCHGroup.ext
    change realificationLieHom (liePiEval true) (realificationLieHom F.squarePairMap z.coord) =
      realificationLieHom F.squareFst z.coord
    induction z.coord using TensorProduct.inductionOn with
    | tmul r x => rfl
    | add x y hx hy => simp only [map_add, hx, hy]

theorem realSquarePairHom_normalization (ε γ a b : F.realification.Group)
    (z : F.squareFiltration.realification.Group)
    (hf : F.realSquareFstHom z = ε⁻¹ * a * γ⁻¹)
    (hs : F.realSquareSndHom z = b) :
    (realBCHPiEquiv (fun _ : Bool => F)).symm (fun flag => cond flag ε⁻¹ 1) *
      (realBCHPiEquiv (fun _ : Bool => F)).symm (fun flag => cond flag a b) *
      ((realBCHPiEquiv (fun _ : Bool => F)).symm (fun flag => cond flag γ 1))⁻¹ =
        F.realSquarePairHom z := by
  apply (realBCHPiEquiv (fun _ : Bool => F)).injective
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  funext flag
  rw [F.realSquarePairHom_component]
  cases flag <;> simp only [Pi.mul_apply, Pi.inv_apply, Bool.cond_false, Bool.cond_true,
    inv_one, one_mul, mul_one, hf, hs]

end Erdos3.NilpotentLieFiltration

namespace Erdos3

open scoped TensorProduct

theorem exists_native_two_shift_normalization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) {p : ℝ},
      0 ≤ p → D.GeometryComplexityLE p → ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (a b : σ → ℤ) (g : D.filtration.realification.PolynomialOrbit w),
      ∃ ε γ : D.RealGroup, γ ∈ D.realLattice ∧
        (∀ i, |(D.basis.baseChange ℝ).repr ε.coord i| ≤ Real.exp ((p + 1 + C) ^ C)) ∧
        ∃ q : D.filtration.squareFiltration.realification.PolynomialOrbit w,
          ∀ x : σ → ℤ,
            D.filtration.realSquareFstHom
              (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q) =
                ε⁻¹ * D.filtration.realification.polynomialOrbitEval w (x + a) g * γ⁻¹ ∧
            D.filtration.realSquareSndHom
              (D.filtration.squareFiltration.realification.polynomialOrbitEval w x q) =
                D.filtration.realification.polynomialOrbitEval w (x + b) g := by
  obtain ⟨C, hC, hnorm⟩ := exists_bounded_realified_square_orbit s
  refine ⟨C, hC, ?_⟩
  intro σ L _ _ d _ _ _ D p hp hD w hw a b g
  obtain ⟨ε, γ, hγ, hε, q, hq⟩ := hnorm D p hp hD w hw (a - b) g
  refine ⟨ε, γ, hγ, hε, q.translate hw b, ?_⟩
  intro x
  rw [NilpotentLieFiltration.polynomialOrbitEval_translate]
  have hx : (fun i => (x + b) i + (a - b) i) = x + a := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  simpa only [hx] using hq (x + b)

end Erdos3

end

section

namespace Erdos3.DegreeRankLieFiltration

open Module VectorPolynomial
open scoped TensorProduct

variable {σ ι κ L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t r : ℕ} (G : DegreeRankLieFiltration L s r) (F : NilpotentLieFiltration M t)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ F.layer d → ∀ k, φ x k ∈ G.layer d 1)

theorem projectedHorizontalSymbolCoefficient_native (hs : 1 ≤ s)
    (b : Basis ι ℚ M) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (c : Basis κ ℚ L) (τ : κ → ℕ)
    (hG : ∀ j, G.associatedDegree.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) (p : F.realification.adaptedLieSubalgebra w)
    (g : G.associatedDegree.realification.PolynomialOrbit w) (k : Fin 4)
    (hg : VectorPolynomial.map
      ((realificationLieHom ((liePiEval k).comp φ)).toLinearMap.restrictScalars ℚ) p.val = g.log) :
    (LinearMap.proj k).baseChange ℝ
        ((G.projectedHorizontalSymbolCoefficient F φ hφ w α).baseChange ℝ
          (F.realPolynomialSymbolMap b ω hF w p)) =
      Multiplicative.toAdd (G.nativeHorizontalCoefficientHom hs c τ hG w α g) := by
  rw [G.real_projectedHorizontalSymbolCoefficient_component,
    G.nativeHorizontalCoefficientHom_apply]
  change (G.higherHorizontalSymbolCoefficient w α).baseChange ℝ
    ((F.filteredPolynomialSymbolMap G.associatedDegree ((liePiEval k).comp φ)
      (G.projectedComponent_mem_layer F φ hφ k) w).toLinearMap.baseChange ℝ
        (F.realPolynomialSymbolMap b ω hF w p)) = _
  rw [F.realFilteredPolynomialSymbolMap_polynomial G.associatedDegree ((liePiEval k).comp φ)
    (G.projectedComponent_mem_layer F φ hφ k) b ω hF c τ hG w p, hg]

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EuclideanGraphResidual
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ κ : Type*} [Fintype σ] [Fintype κ]

noncomputable def euclideanDerivativeShiftMap (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) :
    EuclideanSpace ℝ (σ ⊕ κ) →ₗ[ℝ] (σ → ℝ) :=
  (coordinateScaleEquiv T hT).toLinearMap.comp
    ((LinearMap.fst ℝ (σ → ℝ) (κ → ℝ)).comp productEuclideanEquiv.symm.toLinearMap)

omit [Fintype σ] [Fintype κ] in
theorem euclideanDerivativeShiftMap_apply (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (v : EuclideanSpace ℝ (σ ⊕ κ)) (i : σ) :
    euclideanDerivativeShiftMap T hT v i = T i * v (Sum.inl i) := rfl

omit [Fintype σ] [Fintype κ] in
theorem euclideanDerivativeShiftMap_eq_zero_iff (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (v : EuclideanSpace ℝ (σ ⊕ κ)) :
    euclideanDerivativeShiftMap T hT v = 0 ↔ ∀ i : σ, v (Sum.inl i) = 0 := by
  simp only [funext_iff, euclideanDerivativeShiftMap_apply, Pi.zero_apply,
    mul_eq_zero, hT, false_or]

variable (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
  (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (l : ℕ) (hl : 0 < l)

theorem euclideanDerivativeShiftMap_integer (v : EuclideanSpace ℝ (σ ⊕ κ))
    (hv : v ∈ euclideanDerivativeLattice T hT scale hscale Y A l hl) :
    euclideanDerivativeShiftMap T hT v ∈ realIntegerGrid := by
  have hv' := (euclideanDerivativeLattice_mem_iff T hT scale hscale Y A l hl v).mp hv
  obtain ⟨h, z, hz⟩ := (derivativeLattice_mem_iff T hT scale hscale Y A l hl _).mp hv'
  refine ⟨h, ?_⟩
  funext i
  change (h i : ℝ) = T i * (productEuclideanEquiv.symm v).1 i
  rw [hz, derivativeLatticeEquiv_apply]
  exact (mul_div_cancel₀ (h i : ℝ) (hT i)).symm

theorem euclideanDerivative_vertical_lattice_full (R : ℝ) :
    let Λ := euclideanDerivativeLattice T hT scale hscale Y A l hl
    let Z := shortVectorSpan Λ R
    IsZLattice ℝ (latticeKernel (shortVectorLattice Λ R)
      ((euclideanDerivativeShiftMap T hT).comp Z.subtype)) := by
  apply latticeKernel_full
  intro x hx
  exact euclideanDerivativeShiftMap_integer T hT scale hscale Y A l hl x.val hx

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_integer_shift_lifts
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i)
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 1 ≤ R)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → κ → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hlarge : ∀ i, (3 * R) ^ (Fintype.card σ - 1) < δ * T i) :
    let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
    let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T hT0 scale hscale Y A l hl
    let Z := shortVectorSpan Λ ρ
    ∃ I : ℕ, 0 < I ∧ ∀ z : σ → ℤ, ∃ v : Z,
      v ∈ shortVectorLattice Λ ρ ∧
      euclideanDerivativeShiftMap T hT0 v.val = I • (fun i => (z i : ℝ)) := by
  let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
  let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
  let Λ := euclideanDerivativeLattice T hT0 scale hscale Y A l hl
  let Z := shortVectorSpan Λ ρ
  let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
  let π₀ := (LinearMap.fst ℝ (σ → ℝ) (κ → ℝ)).comp productEuclideanEquiv.symm.toLinearMap
  have hproj : Z.map π₀ = ⊤ := euclideanDerivativeLattice_shortSpan_projection
    T hT scale hscale Y A l hl R δ hR H r hr hnorm hdense hlarge
  have hmap : Z.map (euclideanDerivativeShiftMap T hT0) = ⊤ := by
    change Z.map ((coordinateScaleEquiv T hT0).toLinearMap.comp π₀) = ⊤
    rw [Submodule.map_comp, hproj, Submodule.map_top]
    exact (coordinateScaleEquiv T hT0).range
  have hsurj : Function.Surjective π := by
    intro x
    have hx : x ∈ Z.map (euclideanDerivativeShiftMap T hT0) := by rw [hmap]; trivial
    obtain ⟨v, hv, he⟩ := hx
    exact ⟨⟨v, hv⟩, he⟩
  have hinteger : ∀ x ∈ shortVectorLattice Λ ρ, π x ∈ realIntegerGrid := by
    intro x hx
    exact euclideanDerivativeShiftMap_integer T hT0 scale hscale Y A l hl x.val hx
  let I := (latticeImage (shortVectorLattice Λ ρ) π).toAddSubgroup.relIndex
    integerCoordinateLattice.toAddSubgroup
  refine ⟨I, latticeImage_index_pos (shortVectorLattice Λ ρ) π hinteger hsurj, ?_⟩
  intro z
  exact latticeImage_index_lift (shortVectorLattice Λ ρ) π (fun i => (z i : ℝ)) ⟨z, rfl⟩

end Erdos3

end

section

namespace Erdos3

theorem euclidean_graph_residual_mem_kernel
    {σ κ : Type*} [Fintype σ] [Fintype κ]
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ κ)))
    (G : (σ → ℝ) →ₗ[ℝ] Z) (hG : ∀ y i, (G y).val (Sum.inl i) = y i) (x : Z) :
    x - G (fun i => x.val (Sum.inl i)) ∈
      LinearMap.ker ((euclideanDerivativeShiftMap T hT).comp Z.subtype) := by
  change euclideanDerivativeShiftMap T hT
    ((x - G (fun i => x.val (Sum.inl i))).val) = 0
  apply (euclideanDerivativeShiftMap_eq_zero_iff T hT _).mpr
  intro i
  change x.val (Sum.inl i) - (G (fun j => x.val (Sum.inl j))).val (Sum.inl i) = 0
  rw [hG, sub_self]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.DerivativeVerticalCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def euclideanVerticalMap {σ κ : Type*}
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) :
    (κ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (σ ⊕ κ) :=
  productEuclideanEquiv.toLinearMap.comp ((LinearMap.inr ℝ (σ → ℝ) (κ → ℝ)).comp
    ((coordinateScaleEquiv scale hscale).toLinearMap.comp A.toLinearMap))

@[simp] theorem euclideanVerticalMap_apply_inl {σ κ : Type*}
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (x : κ → ℝ) (i : σ) :
    euclideanVerticalMap (σ := σ) scale hscale A x (Sum.inl i) = 0 := rfl

@[simp] theorem euclideanVerticalMap_apply_inr {σ κ : Type*}
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ)) (x : κ → ℝ) (j : κ) :
    euclideanVerticalMap (σ := σ) scale hscale A x (Sum.inr j) = scale j * A x j := rfl

theorem euclideanDerivative_vertical_grid_coordinates
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (v : EuclideanSpace ℝ (σ ⊕ κ))
    (hv : v ∈ euclideanDerivativeLattice T hT scale hscale Y A l hl)
    (hzero : euclideanDerivativeShiftMap T hT v = 0) :
    ∃ r : κ → ℝ, r ∈ realDenominatorGrid l ∧ v = euclideanVerticalMap scale hscale A r := by
  have hv' := (euclideanDerivativeLattice_mem_iff T hT scale hscale Y A l hl v).mp hv
  rw [← SetLike.mem_coe, derivativeLattice_carrier] at hv'
  obtain ⟨h, r, hr, he⟩ := hv'
  have hh : h = 0 := by
    funext i
    have hi := congrFun hzero i
    change T i * (productEuclideanEquiv.symm v).1 i = 0 at hi
    rw [he] at hi
    change T i * ((h i : ℝ) / T i) = 0 at hi
    rw [mul_div_cancel₀ _ (hT i)] at hi
    exact_mod_cast hi
  subst h
  refine ⟨-r, realDenominatorGrid_neg l hr, ?_⟩
  apply productEuclideanEquiv.symm.injective
  rw [he]
  change derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) 0 r =
    (0, fun j => scale j * A (-r) j)
  simp only [derivativeGridPoint, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe,
    Pi.zero_apply, Int.cast_zero]
  change ((fun i : σ => (0 : ℝ) / T i),
    fun j => scale j * (Y (0 : σ → ℝ) - A r) j) = (0, fun j => scale j * A (-r) j)
  simp only [map_zero, zero_sub, map_neg, Pi.neg_apply, zero_div]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinateMinorCovolume
noncomputable section
namespace OAI

section

namespace Erdos3

open RealInnerProductSpace

theorem exterior_norm_eq_sqrt_gram {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (v : Fin r → E) :
    ‖exteriorPower.ιMulti ℝ r v‖ = Real.sqrt (Matrix.gram ℝ v).det := by
  have hs : ‖exteriorPower.ιMulti ℝ r v‖ ^ 2 = (Matrix.gram ℝ v).det := by
    rw [← real_inner_self_eq_norm_sq]
    exact exteriorPower.inner_ιMulti_self v
  rw [← hs, Real.sqrt_sq (norm_nonneg _)]

theorem abs_coordinate_det_le_sqrt_gram {r : ℕ} {ι : Type*} [Fintype ι]
    (v : Fin r → EuclideanSpace ℝ ι) (p : Fin r → ι) (hp : Function.Injective p) :
    |(Matrix.of (fun i j => v i (p j))).det| ≤ Real.sqrt (Matrix.gram ℝ v).det := by
  classical
  let e : Fin r → EuclideanSpace ℝ ι := fun i => EuclideanSpace.single (p i) 1
  let u := exteriorPower.ιMulti ℝ r e
  let w := exteriorPower.ιMulti ℝ r v
  have he : Orthonormal ℝ e := EuclideanSpace.orthonormal_single.comp p hp
  have hgram : Matrix.gram ℝ e = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr he
  have hu : ‖u‖ = 1 := by
    have hs : ‖u‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ (exteriorPower.ιMulti ℝ r e) (exteriorPower.ιMulti ℝ r e) = 1
      rw [exteriorPower.inner_ιMulti_self, hgram, Matrix.det_one]
    nlinarith [norm_nonneg u]
  have hi : inner ℝ u w = (Matrix.of (fun i j => v i (p j))).det := by
    change inner ℝ (exteriorPower.ιMulti ℝ r e) (exteriorPower.ιMulti ℝ r v) = _
    rw [exteriorPower.inner_ιMulti_ιMulti]
    congr 1
    ext i j
    simp [e, EuclideanSpace.inner_single_left]
  have h := abs_real_inner_le_norm u w
  rw [hi, hu, one_mul] at h
  exact h.trans_eq (exterior_norm_eq_sqrt_gram v)

theorem abs_lattice_basis_coordinate_det_le_covolume {r : ℕ} {ι : Type*} [Fintype ι]
    (Z : Submodule ℝ (EuclideanSpace ℝ ι))
    (Λ : Submodule ℤ Z) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin r) ℤ Λ) (p : Fin r → ι) (hp : Function.Injective p) :
    |(Matrix.of (fun i j => (b i).val.val (p j))).det| ≤ ZLattice.covolume Λ := by
  have hs : ZLattice.covolume Λ ^ 2 =
      (Matrix.gram ℝ (fun i : Fin r => (b i).val.val)).det := by
    rw [lattice_covolume_sq_eq_gram Λ b]
    congr 1
    ext i j
    simp only [Matrix.gram_apply, Module.Basis.ofZLatticeBasis_apply]
    rfl
  have h := abs_coordinate_det_le_sqrt_gram (fun i : Fin r => (b i).val.val) p hp
  rw [← hs, Real.sqrt_sq (ZLattice.covolume_pos Λ MeasureTheory.volume).le] at h
  exact h

theorem abs_isometric_lattice_basis_det_le_covolume {r : ℕ} {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin r) ℤ Λ) (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (p : Fin r → ι) (hp : Function.Injective p) :
    |(Matrix.of (fun i j => f (b i).val (p j))).det| ≤ ZLattice.covolume Λ := by
  have hs : ZLattice.covolume Λ ^ 2 =
      (Matrix.gram ℝ (fun i : Fin r => f (b i).val)).det := by
    rw [lattice_covolume_sq_eq_gram Λ b]
    congr 1
    ext i j
    simp only [Matrix.gram_apply, Module.Basis.ofZLatticeBasis_apply, LinearIsometry.inner_map_map]
  have h := abs_coordinate_det_le_sqrt_gram (fun i : Fin r => f (b i).val) p hp
  rw [← hs, Real.sqrt_sq (ZLattice.covolume_pos Λ MeasureTheory.volume).le] at h
  exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.EuclideanLatticeGraph
noncomputable section
namespace OAI

section

namespace Erdos3

theorem euclidean_shift_subspace_surjective
    {σ κ : Type*} [Fintype σ] [Fintype κ]
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ κ)))
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (hproj : Z.map ((LinearMap.fst ℝ (σ → ℝ) (κ → ℝ)).comp
      productEuclideanEquiv.symm.toLinearMap) = ⊤) :
    Function.Surjective ((euclideanDerivativeShiftMap T hT).comp Z.subtype) := by
  have hmap : Z.map (euclideanDerivativeShiftMap T hT) = ⊤ := by
    change Z.map ((coordinateScaleEquiv T hT).toLinearMap.comp
      ((LinearMap.fst ℝ (σ → ℝ) (κ → ℝ)).comp productEuclideanEquiv.symm.toLinearMap)) = ⊤
    rw [Submodule.map_comp, hproj, Submodule.map_top]
    exact (coordinateScaleEquiv T hT).range
  intro x
  have hx : x ∈ Z.map (euclideanDerivativeShiftMap T hT) := by rw [hmap]; trivial
  obtain ⟨v, hv, he⟩ := hx
  exact ⟨⟨v, hv⟩, he⟩

theorem exists_euclidean_lattice_graph_identity
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ]
    (Z : Submodule ℝ (EuclideanSpace ℝ (σ ⊕ κ)))
    (Λ : Submodule ℤ Z) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    (hinteger : ∀ x ∈ Λ,
      euclideanDerivativeShiftMap T (fun i => (hT i).ne') x.val ∈ realIntegerGrid)
    (hsurj : Function.Surjective
      ((euclideanDerivativeShiftMap T (fun i => (hT i).ne')).comp Z.subtype)) :
    let π : Z →ₗ[ℝ] (σ → ℝ) :=
      (euclideanDerivativeShiftMap T (fun i => (hT i).ne')).comp Z.subtype
    ∃ G : (σ → ℝ) →ₗ[ℝ] Z,
      (∀ y i, (G y).val (Sum.inl i) = y i) ∧
      (∀ x : Z, G (fun i => x.val (Sum.inl i)) = x - (LinearMap.ker π).starProjection x) ∧
      ZLattice.covolume Λ = ZLattice.covolume (latticeKernel Λ π)
        (MeasureTheory.volume (α := LinearMap.ker π)) *
        (((latticeImage Λ π).toAddSubgroup.relIndex integerCoordinateLattice.toAddSubgroup : ℝ) /
          ∏ i, T i) *
        Real.sqrt (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i))).det := by
  let π := (euclideanDerivativeShiftMap T (fun i => (hT i).ne')).comp Z.subtype
  obtain ⟨G, hright, hsection, hcov⟩ :=
    exists_scaled_lattice_covolume_identity Λ π hinteger hsurj T hT
  refine ⟨G, ?_, ?_, hcov⟩
  · intro y i
    have he := congrFun (hright y) i
    change T i * (G y).val (Sum.inl i) = T i * y i at he
    exact mul_left_cancel₀ (hT i).ne' he
  · intro x
    have he : (fun i => π x i / T i) = fun i => x.val (Sum.inl i) := by
      funext i
      exact mul_div_cancel_left₀ _ (hT i).ne'
    simpa only [he] using hsection x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.DerivativeVerticalBasis
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_vertical_derivative_grid_matrix
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ] {k : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (v : Fin k → EuclideanSpace ℝ (σ ⊕ κ))
    (hli : LinearIndependent ℝ v)
    (hv : ∀ j, v j ∈ euclideanDerivativeLattice T hT scale hscale Y A l hl)
    (hzero : ∀ j, euclideanDerivativeShiftMap T hT (v j) = 0) :
    ∃ B : Matrix κ (Fin k) ℝ, LinearIndependent ℝ B.col ∧
      (∀ j, B.col j ∈ realDenominatorGrid l) ∧
      ∀ j, v j = euclideanVerticalMap scale hscale A (B.col j) := by
  choose r hr he using fun j =>
    euclideanDerivative_vertical_grid_coordinates T hT scale hscale Y A l hl (v j) (hv j) (hzero j)
  let B : Matrix κ (Fin k) ℝ := fun i j => r j i
  refine ⟨B, ?_, hr, he⟩
  apply LinearIndependent.of_comp (euclideanVerticalMap scale hscale A)
  have hf : euclideanVerticalMap scale hscale A ∘ B.col = v :=
    funext (fun j => (he j).symm)
  rw [hf]
  exact hli

end Erdos3

end

section

namespace Erdos3

theorem exists_derivative_vertical_basis_matrix
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (R : ℝ) :
    let Λ := euclideanDerivativeLattice T hT scale hscale Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let L := latticeKernel (shortVectorLattice Λ R) π
    ∃ b : Module.Basis (Fin (Module.finrank ℝ V)) ℤ L,
      ∃ B : Matrix κ (Fin (Module.finrank ℝ V)) ℝ,
        LinearIndependent ℝ B.col ∧ (∀ j, B.col j ∈ realDenominatorGrid l) ∧
        ∀ j, (b j).val.val.val = euclideanVerticalMap scale hscale A (B.col j) := by
  let Λ := euclideanDerivativeLattice T hT scale hscale Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let L := latticeKernel (shortVectorLattice Λ R) π
  let : IsZLattice ℝ L := euclideanDerivative_vertical_lattice_full T hT scale hscale Y A l hl R
  let b := finiteLatticeBasis L
  let f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (σ ⊕ κ) := Z.subtypeₗᵢ.comp V.subtypeₗᵢ
  let v := fun j => f (b j).val
  have hli : LinearIndependent ℝ v := by
    have h := (b.ofZLatticeBasis ℝ L).linearIndependent.map' f.toLinearMap
      (LinearMap.ker_eq_bot.mpr f.injective)
    simpa only [v, Function.comp_def, Module.Basis.ofZLatticeBasis_apply,
      LinearIsometry.coe_toLinearMap] using h
  have hv (j) : v j ∈ Λ := (b j).property
  have hz (j) : euclideanDerivativeShiftMap T hT (v j) = 0 := (b j).val.property
  obtain ⟨B, hB, hgrid, he⟩ := exists_vertical_derivative_grid_matrix
    T hT scale hscale Y A l hl v hli hv hz
  exact ⟨b, B, hB, hgrid, he⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeMinorNormBound
noncomputable section
namespace OAI

section

namespace Erdos3

theorem lattice_projection_all_minors_bound {ι κ E : Type*} [Fintype ι] {k : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin k) ℤ Λ) (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (e : κ → ι) (he : Function.Injective e)
    (H : Matrix κ (Fin k) ℝ) (hH : ∀ i j, H i j = f (b j).val (e i)) :
    ∀ q : Fin k → κ, |(H.submatrix q id).det| ≤ ZLattice.covolume Λ := by
  intro q
  by_cases hq : Function.Injective q
  · have h := abs_isometric_lattice_basis_det_le_covolume Λ b f (e ∘ q) (he.comp hq)
    have hm : Matrix.of (fun i j => f (b i).val ((e ∘ q) j)) =
        (H.submatrix q id).transpose := by
      ext i j
      exact (hH (q j) i).symm
    simpa only [hm, Matrix.det_transpose] using h
  · have hd : (H.submatrix q id).det = 0 := by
      by_contra hd
      exact hq (nonzero_row_minor_injective H q hd)
    rw [hd, abs_zero]
    exact (ZLattice.covolume_pos Λ MeasureTheory.volume).le

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem lattice_norm_le_selected_coordinates {ι E : Type*} [Fintype ι] {k : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin k) ℤ Λ) (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (p : Fin k → ι)
    (hp : (Matrix.of (fun i j => f (b j).val (p i))).det ≠ 0)
    (C D : ℝ) (hD : 0 < D) (hC : ZLattice.covolume Λ ≤ C)
    (hlower : 1 / D ≤ |(Matrix.of (fun i j => f (b j).val (p i))).det|)
    (x : E) :
    ‖x‖ ≤ (Fintype.card ι : ℝ) * k * (C * D) * ‖fun j => f x (p j)‖ := by
  let bR := b.ofZLatticeBasis ℝ Λ
  let g := (EuclideanSpace.equiv ι ℝ).toLinearMap.comp f.toLinearMap
  let F := Matrix.of (fun i j => g (bR j) i)
  have hF (i j) : F i j = f (b j).val i := by
    simp only [F, Matrix.of_apply, bR, Module.Basis.ofZLatticeBasis_apply]
    rfl
  have hminor : ∀ q : Fin k → ι, |(F.submatrix q id).det| ≤ C := by
    intro q
    exact (lattice_projection_all_minors_bound Λ b f id Function.injective_id F hF q).trans hC
  have hp' : (F.submatrix p id).det ≠ 0 := by
    have he : F.submatrix p id = Matrix.of (fun i j => f (b j).val (p i)) := by
      ext i j
      exact hF (p i) j
    rwa [he]
  have hlower' : 1 / D ≤ |(F.submatrix p id).det| := by
    have he : F.submatrix p id = Matrix.of (fun i j => f (b j).val (p i)) := by
      ext i j
      exact hF (p i) j
    rwa [he]
  have hC0 : 0 ≤ C := (ZLattice.covolume_pos Λ MeasureTheory.volume).le.trans hC
  have hbound := euclidean_matrix_mulVec_norm_le (F * (F.submatrix p id)⁻¹)
    (C * D) (mul_nonneg hC0 hD.le)
    (row_normalization_abs_le F p hp' C D hD hminor hlower') (fun j => f x (p j))
  have hreconstruct :
      (F * (F.submatrix p id)⁻¹) *ᵥ (fun j => f x (p j)) = g x :=
    basis_image_reconstruct_from_minor bR g p hp' x
  have he : (EuclideanSpace.equiv ι ℝ).symm
      ((F * (F.submatrix p id)⁻¹) *ᵥ (fun j => f x (p j))) = f x := by
    rw [hreconstruct]
    exact (EuclideanSpace.equiv ι ℝ).symm_apply_apply (f x)
  rw [he, f.norm_map] at hbound
  exact hbound

theorem lattice_norm_le_projection_of_grid_minor
    {ι κ E : Type*} [Fintype ι] [Fintype κ] {k : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin k) ℤ Λ) (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (e : κ → ι) (l : ℕ) (hl : 0 < l) (B : Matrix κ (Fin k) ℝ)
    (hB : ∀ i j, B i j = f (b j).val (e i))
    (hgrid : ∀ j, B.col j ∈ realDenominatorGrid l)
    (p : Fin k → κ) (hp : (B.submatrix p id).det ≠ 0)
    (C : ℝ) (hC : ZLattice.covolume Λ ≤ C) (x : E) :
    ‖x‖ ≤ (Fintype.card ι : ℝ) * k * (C * (l : ℝ) ^ k) *
      ‖fun i => f x (e i)‖ := by
  let M := B.submatrix p id
  have hm : Matrix.of (fun i j => f (b j).val ((e ∘ p) i)) = M := by
    ext i j
    exact (hB (p i) j).symm
  have hMgrid (j) : (fun i => M i j) ∈ realDenominatorGrid l := by
    obtain ⟨z, hz⟩ := hgrid j
    refine ⟨fun i => z (p i), ?_⟩
    funext i
    exact congrFun hz (p i)
  have hMlower : 1 / (l : ℝ) ^ k ≤ |M.det| := by
    simpa only [Fintype.card_fin] using one_div_pow_le_abs_grid_det M l hl hMgrid hp
  have hp' : (Matrix.of (fun i j => f (b j).val ((e ∘ p) i))).det ≠ 0 := by rwa [hm]
  have hlower : 1 / (l : ℝ) ^ k ≤
      |(Matrix.of (fun i j => f (b j).val ((e ∘ p) i))).det| := by rwa [hm]
  have hn := lattice_norm_le_selected_coordinates Λ b f (e ∘ p) hp' C ((l : ℝ) ^ k)
    (pow_pos (by exact_mod_cast hl) _) hC hlower x
  have hr : ‖fun j => f x ((e ∘ p) j)‖ ≤ ‖fun i => f x (e i)‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro j
    exact norm_le_pi_norm (fun i => f x (e i)) (p j)
  have hC0 : 0 ≤ C := (ZLattice.covolume_pos Λ MeasureTheory.volume).le.trans hC
  exact hn.trans (mul_le_mul_of_nonneg_left hr (by positivity))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DerivativeIndexBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem weighted_row_minor_det {m k : ℕ} (N : Matrix (Fin m) (Fin k) ℝ)
    (w : Fin m → ℝ) (p : Fin k → Fin m) :
    (Matrix.of (fun i j => w (p i) * N (p i) j)).det =
      (∏ i, w (p i)) * (N.submatrix p id).det := by
  have he : Matrix.of (fun i j => w (p i) * N (p i) j) =
      Matrix.diagonal (fun i => w (p i)) * N.submatrix p id := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [he, Matrix.det_mul, Matrix.det_diagonal]

theorem exists_weighted_minor_lower_bound {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (hA : LinearIndependent ℝ A.col)
    (l : ℕ) (hl : 0 < l) (hgrid : ∀ j, (fun i => A i j) ∈ realDenominatorGrid l)
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, i < j → M i j = 0) (hdiag : ∀ i, M i i = 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ p : Fin k → Fin m, Function.Injective p ∧
      1 / (l : ℝ) ^ k * (∏ i, w (p i)) ≤
        |(Matrix.of (fun i j => w (p i) * (M * A) (p i) j)).det| := by
  obtain ⟨p, hp, hdet, hpreserve⟩ := exists_preserved_nonzero_row_minor A hA
  have hsubgrid : ∀ j, (fun i => (A.submatrix p id) i j) ∈ realDenominatorGrid l := by
    intro j
    obtain ⟨z, hz⟩ := hgrid j
    exact ⟨fun i => z (p i), funext (fun i => congrFun hz (p i))⟩
  have hminor := one_div_pow_le_abs_grid_det (A.submatrix p id) l hl hsubgrid hdet
  simp only [Fintype.card_fin] at hminor
  refine ⟨p, hp, ?_⟩
  rw [weighted_row_minor_det, hpreserve M hM hdiag, abs_mul,
    abs_of_pos (Finset.prod_pos (fun i _ => hw (p i)))]
  simpa only [mul_comm] using
    mul_le_mul_of_nonneg_right hminor (Finset.prod_nonneg (fun i _ => (hw (p i)).le))

theorem weighted_lattice_covolume_lower {ι : Type*} [Fintype ι] {m k : ℕ}
    (Z : Submodule ℝ (EuclideanSpace ℝ ι))
    (Λ : Submodule ℤ Z) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin k) ℤ Λ) (e : Fin m → ι) (he : Function.Injective e)
    (A : Matrix (Fin m) (Fin k) ℝ) (hA : LinearIndependent ℝ A.col)
    (l : ℕ) (hl : 0 < l) (hgrid : ∀ j, (fun i => A i j) ∈ realDenominatorGrid l)
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, i < j → M i j = 0) (hdiag : ∀ i, M i i = 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hcoord : ∀ j i, (b j).val.val (e i) = w i * (M * A) i j) :
    ∃ p : Fin k → Fin m, Function.Injective p ∧
      1 / (l : ℝ) ^ k * (∏ i, w (p i)) ≤ ZLattice.covolume Λ := by
  obtain ⟨p, hp, hlower⟩ := exists_weighted_minor_lower_bound A hA l hl hgrid M hM hdiag w hw
  refine ⟨p, hp, hlower.trans ?_⟩
  have hupper := abs_lattice_basis_coordinate_det_le_covolume Z Λ b (e ∘ p) (he.comp hp)
  have hmatrix : Matrix.of (fun i j => (b i).val.val ((e ∘ p) j)) =
      (Matrix.of (fun i j => w (p i) * (M * A) (p i) j)).transpose := by
    ext i j
    exact hcoord i (p j)
  simpa only [hmatrix, Matrix.det_transpose] using hupper

theorem weighted_isometric_lattice_covolume_lower {ι E : Type*} [Fintype ι] {m k : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin k) ℤ Λ) (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (e : Fin m → ι) (he : Function.Injective e)
    (A : Matrix (Fin m) (Fin k) ℝ) (hA : LinearIndependent ℝ A.col)
    (l : ℕ) (hl : 0 < l) (hgrid : ∀ j, (fun i => A i j) ∈ realDenominatorGrid l)
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, i < j → M i j = 0) (hdiag : ∀ i, M i i = 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hcoord : ∀ j i, f (b j).val (e i) = w i * (M * A) i j) :
    ∃ p : Fin k → Fin m, Function.Injective p ∧
      1 / (l : ℝ) ^ k * (∏ i, w (p i)) ≤ ZLattice.covolume Λ := by
  obtain ⟨p, hp, hlower⟩ := exists_weighted_minor_lower_bound A hA l hl hgrid M hM hdiag w hw
  refine ⟨p, hp, hlower.trans ?_⟩
  have hupper := abs_isometric_lattice_basis_det_le_covolume Λ b f (e ∘ p) (he.comp hp)
  have hmatrix : Matrix.of (fun i j => f (b i).val ((e ∘ p) j)) =
      (Matrix.of (fun i j => w (p i) * (M * A) (p i) j)).transpose := by
    ext i j
    exact hcoord i (p j)
  simpa only [hmatrix, Matrix.det_transpose] using hupper

end Erdos3

end

section

namespace Erdos3

theorem weighted_isometric_lattice_minor_data {ι E : Type*} [Fintype ι] {m k : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (b : Module.Basis (Fin k) ℤ Λ) (f : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (e : Fin m → ι) (he : Function.Injective e)
    (A : Matrix (Fin m) (Fin k) ℝ) (hA : LinearIndependent ℝ A.col)
    (l : ℕ) (hl : 0 < l) (hgrid : ∀ j, (fun i => A i j) ∈ realDenominatorGrid l)
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, i < j → M i j = 0) (hdiag : ∀ i, M i i = 1)
    (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (hcoord : ∀ j i, f (b j).val (e i) = w i * (M * A) i j) :
    ∃ p : Fin k → Fin m, Function.Injective p ∧ (A.submatrix p id).det ≠ 0 ∧
      1 / (l : ℝ) ^ k * (∏ i, w (p i)) ≤ ZLattice.covolume Λ := by
  obtain ⟨p, hp, hdet, hpreserve⟩ := exists_preserved_nonzero_row_minor A hA
  have hsubgrid : ∀ j, (fun i => (A.submatrix p id) i j) ∈ realDenominatorGrid l := by
    intro j
    obtain ⟨z, hz⟩ := hgrid j
    exact ⟨fun i => z (p i), funext (fun i => congrFun hz (p i))⟩
  have hminor := one_div_pow_le_abs_grid_det (A.submatrix p id) l hl hsubgrid hdet
  simp only [Fintype.card_fin] at hminor
  have hlower : 1 / (l : ℝ) ^ k * (∏ i, w (p i)) ≤
      |(Matrix.of (fun i j => w (p i) * (M * A) (p i) j)).det| := by
    rw [weighted_row_minor_det, hpreserve M hM hdiag, abs_mul,
      abs_of_pos (Finset.prod_pos (fun i _ => hw (p i)))]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right hminor (Finset.prod_nonneg (fun i _ => (hw (p i)).le))
  refine ⟨p, hp, hdet, hlower.trans ?_⟩
  have hupper := abs_isometric_lattice_basis_det_le_covolume Λ b f (e ∘ p) (he.comp hp)
  have hmatrix : Matrix.of (fun i j => f (b i).val ((e ∘ p) j)) =
      (Matrix.of (fun i j => w (p i) * (M * A) (p i) j)).transpose := by
    ext i j
    exact hcoord i (p j)
  simpa only [hmatrix, Matrix.det_transpose] using hupper

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem lower_triangular_horizontal_row {m a : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, i < j → M i j = 0)
    (hblock : ∀ i j, i.val < a → j.val < a → M i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (i : Fin m) (hi : i.val < a) (j : Fin m) :
    M i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  by_cases hj : j.val < a
  · exact hblock i j hi hj
  · have hij : i < j := by omega
    rw [hM i j hij, Matrix.one_apply, ite_eq_right (ne_of_lt hij)]

theorem lower_triangular_horizontal_mulVec {m a : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ i j, i < j → M i j = 0)
    (hblock : ∀ i j, i.val < a → j.val < a → M i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (x : Fin m → ℝ) (i : Fin m) (hi : i.val < a) : (M *ᵥ x) i = x i := by
  calc
    _ = ((1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct, lower_triangular_horizontal_row M hM hblock i hi]
    _ = x i := congrFun (Matrix.one_mulVec x) i

theorem euclideanVerticalMap_horizontal {σ : Type*} {m a : ℕ}
    (scale : Fin m → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (x : Fin m → ℝ) (i : Fin m) (hi : i.val < a) :
    euclideanVerticalMap (σ := σ) scale hscale A x (Sum.inr i) = x i := by
  rw [euclideanVerticalMap_apply_inr, hscalehor i hi, one_mul]
  calc
    A x i = ((LinearMap.toMatrix' A.toLinearMap) *ᵥ x) i :=
      (congrFun (LinearMap.toMatrix'_mulVec A.toLinearMap x) i).symm
    _ = x i := lower_triangular_horizontal_mulVec _ hA hblock x i hi

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_vertical_covolume_lower
    {σ : Type*} [Fintype σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hscale : ∀ j, 0 < scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R : ℝ) :
    let Λ := euclideanDerivativeLattice T hT scale (fun j => (hscale j).ne') Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let k := Module.finrank ℝ V
    ∃ p : Fin k → Fin m, Function.Injective p ∧
      1 / (l : ℝ) ^ k * (∏ i, scale (p i)) ≤
        ZLattice.covolume (latticeKernel (shortVectorLattice Λ R) π)
          (MeasureTheory.volume (α := V)) := by
  let Λ := euclideanDerivativeLattice T hT scale (fun j => (hscale j).ne') Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let L := latticeKernel (shortVectorLattice Λ R) π
  let : IsZLattice ℝ L :=
    euclideanDerivative_vertical_lattice_full T hT scale (fun j => (hscale j).ne') Y A l hl R
  let b := finiteLatticeBasis L
  let f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (σ ⊕ Fin m) := Z.subtypeₗᵢ.comp V.subtypeₗᵢ
  let v := fun j => f (b j).val
  have hli : LinearIndependent ℝ v := by
    have h := (b.ofZLatticeBasis ℝ L).linearIndependent.map' f.toLinearMap
      (LinearMap.ker_eq_bot.mpr f.injective)
    simpa only [v, Function.comp_def, Module.Basis.ofZLatticeBasis_apply,
      LinearIsometry.coe_toLinearMap] using h
  have hv (j) : v j ∈ Λ := (b j).property
  have hz (j) : euclideanDerivativeShiftMap T hT (v j) = 0 := (b j).val.property
  obtain ⟨B, hB, hgrid, he⟩ := exists_vertical_derivative_grid_matrix
    T hT scale (fun j => (hscale j).ne') Y A l hl v hli hv hz
  apply weighted_isometric_lattice_covolume_lower L b f Sum.inr Sum.inr_injective
    B hB l hl hgrid (LinearMap.toMatrix' A.toLinearMap) hA hdiag scale hscale
  intro j i
  have hc := congrArg (fun x : EuclideanSpace ℝ (σ ⊕ Fin m) => x (Sum.inr i)) (he j)
  change f (b j).val (Sum.inr i) = scale i * _
  rw [hc, euclideanVerticalMap_apply_inr]
  apply congrArg (fun t : ℝ => scale i * t)
  have hm := congrFun (LinearMap.toMatrix'_mulVec A.toLinearMap (B.col j)) i
  exact hm.symm

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_vertical_minor_data
    {σ : Type*} [Fintype σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hscale : ∀ j, 0 < scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R : ℝ) :
    let Λ := euclideanDerivativeLattice T hT scale (fun j => (hscale j).ne') Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let L := latticeKernel (shortVectorLattice Λ R) π
    let k := Module.finrank ℝ V
    ∃ b : Module.Basis (Fin k) ℤ L, ∃ B : Matrix (Fin m) (Fin k) ℝ,
      LinearIndependent ℝ B.col ∧ (∀ j, B.col j ∈ realDenominatorGrid l) ∧
      (∀ j, (b j).val.val.val = euclideanVerticalMap scale (fun j => (hscale j).ne') A (B.col j)) ∧
      ∃ p : Fin k → Fin m, Function.Injective p ∧ (B.submatrix p id).det ≠ 0 ∧
        1 / (l : ℝ) ^ k * (∏ i, scale (p i)) ≤
          ZLattice.covolume L (MeasureTheory.volume (α := V)) := by
  let Λ := euclideanDerivativeLattice T hT scale (fun j => (hscale j).ne') Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let L := latticeKernel (shortVectorLattice Λ R) π
  let : IsZLattice ℝ L :=
    euclideanDerivative_vertical_lattice_full T hT scale (fun j => (hscale j).ne') Y A l hl R
  obtain ⟨b, B, hB, hgrid, he⟩ := exists_derivative_vertical_basis_matrix
    T hT scale (fun j => (hscale j).ne') Y A l hl R
  refine ⟨b, B, hB, hgrid, he, ?_⟩
  let f : V →ₗᵢ[ℝ] EuclideanSpace ℝ (σ ⊕ Fin m) := Z.subtypeₗᵢ.comp V.subtypeₗᵢ
  apply weighted_isometric_lattice_minor_data L b f Sum.inr Sum.inr_injective
    B hB l hl hgrid (LinearMap.toMatrix' A.toLinearMap) hA hdiag scale hscale
  intro j i
  have hc := congrArg (fun x : EuclideanSpace ℝ (σ ⊕ Fin m) => x (Sum.inr i)) (he j)
  change (b j).val.val.val (Sum.inr i) = scale i * _
  rw [hc, euclideanVerticalMap_apply_inr]
  apply congrArg (fun t : ℝ => scale i * t)
  exact (congrFun (LinearMap.toMatrix'_mulVec A.toLinearMap (B.col j)) i).symm

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_horizontal_basis_data
    {σ : Type*} [Fintype σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R : ℝ) (a : ℕ) (ha : a ≤ m) (Tmin C : ℝ)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i) (hlarge : C * (l : ℝ) ^ m < Tmin) :
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let L := latticeKernel (shortVectorLattice Λ R) π
    let k := Module.finrank ℝ V
    ZLattice.covolume L (MeasureTheory.volume (α := V)) ≤ C →
    ∃ b : Module.Basis (Fin k) ℤ L, ∃ B : Matrix (Fin m) (Fin k) ℝ,
      LinearIndependent ℝ B.col ∧ (∀ j, B.col j ∈ realDenominatorGrid l) ∧
      (∀ j, (b j).val.val.val = euclideanVerticalMap scale hs0 A (B.col j)) ∧
      ∃ p : Fin k → Fin a, Function.Injective p ∧
        (B.submatrix (Fin.castLE ha ∘ p) id).det ≠ 0 := by
  let hspos : ∀ j, 0 < scale j := fun j => lt_of_lt_of_le zero_lt_one (hscale j)
  let Λ := euclideanDerivativeLattice T hT scale (fun j => (hspos j).ne') Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  dsimp only
  intro hupper
  obtain ⟨b, B, hB, hgrid, hrep, p, hp, hdet, hlower⟩ :=
    euclideanDerivative_vertical_minor_data T hT scale hspos Y A hA hdiag l hl R
  have hhor := pivots_lt_of_weighted_bound p hp scale hscale l hl a Tmin C _ hfar hlower hupper hlarge
  let q : Fin (Module.finrank ℝ V) → Fin a := fun i => ⟨(p i).val, hhor i⟩
  have hq (i) : Fin.castLE ha (q i) = p i := Fin.ext rfl
  refine ⟨b, B, hB, hgrid, hrep, q, ?_, ?_⟩
  · intro i j hij
    apply hp
    rw [← hq i, ← hq j, hij]
  · have he : Fin.castLE ha ∘ q = p := funext hq
    simpa only [he] using hdet

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_horizontal_injective
    {σ : Type*} [Fintype σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R : ℝ) (a : ℕ) (ha : a ≤ m) (Tmin C : ℝ)
    (hscalehor : ∀ j, j.val < a → scale j = 1)
    (hblock : ∀ i j, i.val < a → j.val < a →
      (LinearMap.toMatrix' A.toLinearMap) i j = (1 : Matrix (Fin m) (Fin m) ℝ) i j)
    (hfar : ∀ i, a ≤ i.val → Tmin ≤ scale i) (hlarge : C * (l : ℝ) ^ m < Tmin) :
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
    let Z := shortVectorSpan Λ R
    let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
    let V := LinearMap.ker π
    let L := latticeKernel (shortVectorLattice Λ R) π
    ZLattice.covolume L (MeasureTheory.volume (α := V)) ≤ C →
      Function.Injective ((euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)) := by
  let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
  let Λ := euclideanDerivativeLattice T hT scale hs0 Y A l hl
  let Z := shortVectorSpan Λ R
  let π := (euclideanDerivativeShiftMap T hT).comp Z.subtype
  let V := LinearMap.ker π
  let L := latticeKernel (shortVectorLattice Λ R) π
  let P := (euclideanHorizontalProjection a ha).comp (Z.subtype.comp V.subtype)
  dsimp only
  intro hupper
  let : IsZLattice ℝ L := euclideanDerivative_vertical_lattice_full T hT scale hs0 Y A l hl R
  obtain ⟨b, B, _, _, hrep, p, _, hdet⟩ := euclideanDerivative_horizontal_basis_data
    T hT scale hscale Y A hA hdiag l hl R a ha Tmin C hfar hlarge hupper
  let bR := b.ofZLatticeBasis ℝ L
  have hcoord (j) (i : Fin a) : P (bR j) i = B (Fin.castLE ha i) j := by
    simp only [bR, Module.Basis.ofZLatticeBasis_apply]
    change (b j).val.val.val (Sum.inr (Fin.castLE ha i)) = B (Fin.castLE ha i) j
    rw [hrep]
    exact euclideanVerticalMap_horizontal scale hs0 hscalehor A hA hblock (B.col j)
      (Fin.castLE ha i) i.isLt
  apply basis_projection_injective_of_minor bR P p
  have he : Matrix.of (fun i j => P (bR j) (p i)) = B.submatrix (Fin.castLE ha ∘ p) id := by
    ext i j
    exact hcoord j (p i)
  rw [he]
  exact hdet

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_covolume_factorization
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i)
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 1 ≤ R)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → κ → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hlarge : ∀ i, (3 * R) ^ (Fintype.card σ - 1) < δ * T i) :
    let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
    let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T hT0 scale hscale Y A l hl
    let Z := shortVectorSpan Λ ρ
    let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
    let I := (latticeImage (shortVectorLattice Λ ρ) π).toAddSubgroup.relIndex
      integerCoordinateLattice.toAddSubgroup
    0 < I ∧ ∃ G : (σ → ℝ) →ₗ[ℝ] Z,
      (∀ y i, (G y).val (Sum.inl i) = y i) ∧
      (∀ x : Z, G (fun i => x.val (Sum.inl i)) = x - (LinearMap.ker π).starProjection x) ∧
      ZLattice.covolume (shortVectorLattice Λ ρ) =
        ZLattice.covolume (latticeKernel (shortVectorLattice Λ ρ) π)
          (MeasureTheory.volume (α := LinearMap.ker π)) *
          ((I : ℝ) / ∏ i, T i) *
          Real.sqrt (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i))).det := by
  let hTpos : ∀ i, 0 < T i := fun i => lt_of_lt_of_le zero_lt_one (hT i)
  let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
  let Λ := euclideanDerivativeLattice T (fun i => (hTpos i).ne') scale hscale Y A l hl
  let Z := shortVectorSpan Λ ρ
  let π := (euclideanDerivativeShiftMap T (fun i => (hTpos i).ne')).comp Z.subtype
  have hproj := euclideanDerivativeLattice_shortSpan_projection
    T hT scale hscale Y A l hl R δ hR H r hr hnorm hdense hlarge
  have hsurj : Function.Surjective π :=
    euclidean_shift_subspace_surjective Z T (fun i => (hTpos i).ne') hproj
  have hinteger : ∀ x ∈ shortVectorLattice Λ ρ, π x ∈ realIntegerGrid := by
    intro x hx
    exact euclideanDerivativeShiftMap_integer T (fun i => (hTpos i).ne')
      scale hscale Y A l hl x.val hx
  exact ⟨latticeImage_index_pos _ π hinteger hsurj,
    exists_euclidean_lattice_graph_identity Z (shortVectorLattice Λ ρ) T hTpos hinteger hsurj⟩

end Erdos3

end

section

namespace Erdos3

theorem scaled_covolume_product_le {z k I E t C δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hfactor : z = k * (I / t) * E) (hbound : z ≤ C / (δ * t)) :
    k * I * E ≤ C / δ := by
  calc
    k * I * E = z * t := by rw [hfactor]; field_simp [ht.ne']
    _ ≤ C / (δ * t) * t := mul_le_mul_of_nonneg_right hbound ht.le
    _ = C / δ := by field_simp

open Module

theorem euclideanDerivative_covolume_product_bound
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq σ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i)
    (scale : κ → ℝ) (hscale : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → κ → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hlarge : ∀ i, (3 * R) ^ (Fintype.card σ - 1) < δ * T i) :
    let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
    let ρ := ((Fintype.card σ + Fintype.card κ : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T hT0 scale hscale Y A l hl
    let Z := shortVectorSpan Λ ρ
    let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
    let I := (latticeImage (shortVectorLattice Λ ρ) π).toAddSubgroup.relIndex
      integerCoordinateLattice.toAddSubgroup
    0 < I ∧ ∃ G : (σ → ℝ) →ₗ[ℝ] Z,
      (∀ y i, (G y).val (Sum.inl i) = y i) ∧
      (∀ x : Z, G (fun i => x.val (Sum.inl i)) = x - (LinearMap.ker π).starProjection x) ∧
      ZLattice.covolume (latticeKernel (shortVectorLattice Λ ρ) π)
        (MeasureTheory.volume (α := LinearMap.ker π)) * (I : ℝ) *
        Real.sqrt (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i))).det ≤
        (((finrank ℝ Z : ℝ) + 2) * ρ) ^ finrank ℝ Z / δ := by
  obtain ⟨hI, G, hG, hsection, hfactor⟩ := euclideanDerivative_covolume_factorization
    T hT scale hscale Y A l hl R δ hR H r hr hnorm hdense hlarge
  refine ⟨hI, G, hG, hsection, ?_⟩
  have hTpos (i) : 0 < T i := lt_of_lt_of_le zero_lt_one (hT i)
  have hbound := euclideanDerivative_covolume_density_bound T hTpos scale hscale
    Y A l hl R δ (zero_le_one.trans hR) hδ H r hr hnorm hdense
  exact scaled_covolume_product_le (Finset.prod_pos (fun i _ => hTpos i)) hδ hfactor hbound

end Erdos3

end

section

namespace Erdos3

theorem euclideanDerivative_index_graph_bounds
    {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ}
    (T : σ → ℝ) (hT : ∀ i, 1 ≤ T i)
    (scale : Fin m → ℝ) (hscale : ∀ j, 1 ≤ scale j)
    (Y : (σ → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (A : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ))
    (hA : ∀ i j, i < j → (LinearMap.toMatrix' A.toLinearMap) i j = 0)
    (hdiag : ∀ i, (LinearMap.toMatrix' A.toLinearMap) i i = 1)
    (l : ℕ) (hl : 0 < l) (R δ : ℝ) (hR : 1 ≤ R) (hδ : 0 < δ)
    (H : Finset (σ → ℤ)) (r : (σ → ℤ) → Fin m → ℝ)
    (hr : ∀ h ∈ H, r h ∈ realDenominatorGrid l)
    (hnorm : ∀ h ∈ H,
      ‖derivativeGridPoint T scale Y (LinearMap.toMatrix' A.toLinearMap) h (r h)‖ ≤ R)
    (hdense : δ * ∏ i, T i ≤ (H.card : ℝ))
    (hlarge : ∀ i, (3 * R) ^ (Fintype.card σ - 1) < δ * T i) :
    let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
    let hs0 : ∀ j, scale j ≠ 0 := fun j => (lt_of_lt_of_le zero_lt_one (hscale j)).ne'
    let ρ := ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) * R
    let Λ := euclideanDerivativeLattice T hT0 scale hs0 Y A l hl
    let Z := shortVectorSpan Λ ρ
    let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
    let k := Module.finrank ℝ (LinearMap.ker π)
    let I := (latticeImage (shortVectorLattice Λ ρ) π).toAddSubgroup.relIndex
      integerCoordinateLattice.toAddSubgroup
    let C := (((Module.finrank ℝ Z : ℝ) + 2) * ρ) ^ Module.finrank ℝ Z / δ
    0 < I ∧ ∃ G : (σ → ℝ) →ₗ[ℝ] Z,
      (∀ y i, (G y).val (Sum.inl i) = y i) ∧
      (∀ x : Z, G (fun i => x.val (Sum.inl i)) = x - (LinearMap.ker π).starProjection x) ∧
      ZLattice.covolume (latticeKernel (shortVectorLattice Λ ρ) π)
        (MeasureTheory.volume (α := LinearMap.ker π)) ≤ C ∧
      (I : ℝ) ≤ C * (l : ℝ) ^ k ∧
      Real.sqrt (Matrix.gram ℝ (fun i => G (Pi.basisFun ℝ σ i))).det ≤ C * (l : ℝ) ^ k := by
  let hT0 : ∀ i, T i ≠ 0 := fun i => (lt_of_lt_of_le zero_lt_one (hT i)).ne'
  let hspos : ∀ j, 0 < scale j := fun j => lt_of_lt_of_le zero_lt_one (hscale j)
  let ρ := ((Fintype.card σ + Fintype.card (Fin m) : ℕ) : ℝ) * R
  let Λ := euclideanDerivativeLattice T hT0 scale (fun j => (hspos j).ne') Y A l hl
  let Z := shortVectorSpan Λ ρ
  let π := (euclideanDerivativeShiftMap T hT0).comp Z.subtype
  let k := Module.finrank ℝ (LinearMap.ker π)
  have hresult := euclideanDerivative_covolume_product_bound
    T hT scale (fun j => (hspos j).ne') Y A l hl R δ hR hδ H r hr hnorm hdense hlarge
  obtain ⟨hI, G, hG, hsection, hprod⟩ := hresult
  refine ⟨hI, G, hG, hsection, ?_⟩
  obtain ⟨p, _, hp⟩ := euclideanDerivative_vertical_covolume_lower
    T hT0 scale hspos Y A hA hdiag l hl ρ
  have hden : 0 < (l : ℝ) ^ k := pow_pos (by exact_mod_cast hl) _
  have hweights : 1 ≤ ∏ i, scale (p i) := Finset.one_le_prod₀ (fun i _ => hscale (p i))
  have hlower : 1 / (l : ℝ) ^ k ≤
      ZLattice.covolume (latticeKernel (shortVectorLattice Λ ρ) π)
        (MeasureTheory.volume (α := LinearMap.ker π)) := by
    calc
      1 / (l : ℝ) ^ k = 1 / (l : ℝ) ^ k * 1 := (mul_one _).symm
      _ ≤ 1 / (l : ℝ) ^ k * (∏ i, scale (p i)) :=
        mul_le_mul_of_nonneg_left hweights (one_div_pos.mpr hden).le
      _ ≤ _ := hp
  apply covolume_index_graph_bounds hden hlower
    (by exact_mod_cast Nat.succ_le_iff.mpr hI)
    (one_le_euclidean_section_gram_sqrt Z G hG)
  exact hprod

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.DerivativeLatticeDivision
noncomputable section
namespace OAI

section

namespace Erdos3

theorem realDenominatorGrid_div_nat {ι : Type*} (l I : ℕ) (hI : 0 < I)
    (x : ι → ℝ) (hx : x ∈ realDenominatorGrid l) :
    ((I : ℝ)⁻¹ • x) ∈ realDenominatorGrid (l * I) := by
  have hIr : (I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  obtain ⟨z, hz⟩ := hx
  refine ⟨z, ?_⟩
  funext i
  have hi := congrFun hz i
  change (z i : ℝ) = (l : ℝ) * x i at hi
  change (z i : ℝ) = ((l * I : ℕ) : ℝ) * ((I : ℝ)⁻¹ * x i)
  rw [hi, Nat.cast_mul]
  field_simp

theorem divided_derivative_lattice_coordinates
    {σ κ : Type*} [Fintype σ] [Fintype κ] [DecidableEq κ]
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (scale : κ → ℝ) (hs : ∀ j, scale j ≠ 0)
    (Y : (σ → ℝ) →ₗ[ℝ] (κ → ℝ)) (A : (κ → ℝ) ≃ₗ[ℝ] (κ → ℝ))
    (l : ℕ) (hl : 0 < l) (I : ℕ) (hI : 0 < I) (y : σ → ℝ)
    (v : EuclideanSpace ℝ (σ ⊕ κ))
    (hv : v ∈ euclideanDerivativeLattice T hT scale hs Y A l hl)
    (hshift : euclideanDerivativeShiftMap T hT v = (I : ℝ) • y) :
    ∃ r : κ → ℝ, r ∈ realDenominatorGrid (l * I) ∧
      ∀ j, ((I : ℝ)⁻¹ • v) (Sum.inr j) = scale j * (Y y j - A r j) := by
  have hIr : (I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  have hv' := (euclideanDerivativeLattice_mem_iff T hT scale hs Y A l hl v).mp hv
  rw [← SetLike.mem_coe, derivativeLattice_carrier] at hv'
  obtain ⟨h, r, hr, he⟩ := hv'
  have hleft (i) : v (Sum.inl i) = (h i : ℝ) / T i :=
    congrArg (fun x : (σ → ℝ) × (κ → ℝ) => x.1 i) he
  have hright (j) : v (Sum.inr j) =
      scale j * (Y (fun i => (h i : ℝ)) j - A r j) := by
    have hc := congrArg (fun x : (σ → ℝ) × (κ → ℝ) => x.2 j) he
    change (productEuclideanEquiv.symm v).2 j = _
    simpa only [derivativeGridPoint, LinearMap.toMatrix'_mulVec,
      LinearEquiv.coe_coe, Pi.sub_apply] using hc
  have hh : (fun i => (h i : ℝ)) = (I : ℝ) • y := by
    funext i
    have hi := congrFun hshift i
    change T i * v (Sum.inl i) = (I : ℝ) * y i at hi
    rw [hleft, mul_div_cancel₀ _ (hT i)] at hi
    exact hi
  refine ⟨(I : ℝ)⁻¹ • r, realDenominatorGrid_div_nat l I hI r hr, ?_⟩
  intro j
  change (I : ℝ)⁻¹ * v (Sum.inr j) = _
  rw [hright, hh, map_smul, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem divided_derivative_horizontal_coordinates
    {σ κ : Type*} [Fintype σ] [Fintype κ]
    (T : σ → ℝ) (hT : ∀ i, T i ≠ 0) (I : ℕ) (hI : 0 < I)
    (y : σ → ℝ) (v : EuclideanSpace ℝ (σ ⊕ κ))
    (hshift : euclideanDerivativeShiftMap T hT v = (I : ℝ) • y) :
    ∀ i, ((I : ℝ)⁻¹ • v) (Sum.inl i) = y i / T i := by
  have hIr : (I : ℝ) ≠ 0 := by exact_mod_cast hI.ne'
  intro i
  have hi := congrFun hshift i
  change T i * v (Sum.inl i) = (I : ℝ) * y i at hi
  have hv : v (Sum.inl i) = ((I : ℝ) * y i) / T i :=
    (eq_div_iff (hT i)).mpr (by simpa only [mul_comm] using hi)
  change (I : ℝ)⁻¹ * v (Sum.inl i) = _
  rw [hv]
  field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FastCoefficientSpanning
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem reducedSquareCoefficientMap_height [Fintype (ReducedSquareSymbolIndex s w ω)]
    {H : ℕ} (x : F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hx : ∀ i, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr x i) H)
    (j : FirstCoefficientIndex w ω) :
    RationalHeightLE ((F.firstCoefficientBasis e ω hF w).repr (F.reducedSquareCoefficientMap w x) j)
      ((Fintype.card (ReducedSquareSymbolIndex s w ω) + 1) *
        H ^ Fintype.card (ReducedSquareSymbolIndex s w ω)) := by
  simpa only [mul_one] using linearMap_coordinate_height
    (F.reducedSquareSymbolBasis e ω hF w) (F.firstCoefficientBasis e ω hF w)
    (F.reducedSquareCoefficientMap w) (F.reducedSquareCoefficientMap_basis_height e ω hF w) x hx j

theorem firstCoefficientFastSubmodule_spanning (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hv : Submodule.span ℚ (Set.range v) = U ⊓ (F.reducedSquareSndSymbolMap w).ker.toSubmodule) :
    Submodule.span ℚ (Set.range (fun i => F.reducedSquareCoefficientMap w (v i))) =
      F.firstCoefficientFastSubmodule w hw U := by
  rw [F.firstCoefficientFastSubmodule_eq_image, ← hv, Submodule.map_span, ← Set.range_comp]
  rfl

theorem firstCoefficientFastSubmodule_spanning_height [Fintype (ReducedSquareSymbolIndex s w ω)]
    (hw : ∀ i, 0 < w i) (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U ⊓ (F.reducedSquareSndSymbolMap w).ker.toSubmodule)
    {H : ℕ} (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H) :
    ∃ z : κ → F.FirstCoefficientModule w,
      Submodule.span ℚ (Set.range z) = F.firstCoefficientFastSubmodule w hw U ∧
      ∀ i j, RationalHeightLE ((F.firstCoefficientBasis e ω hF w).repr (z i) j)
        ((Fintype.card (ReducedSquareSymbolIndex s w ω) + 1) *
          H ^ Fintype.card (ReducedSquareSymbolIndex s w ω)) :=
  ⟨fun i => F.reducedSquareCoefficientMap w (v i),
    F.firstCoefficientFastSubmodule_spanning w hw U v hspan,
    fun i j => F.reducedSquareCoefficientMap_height e ω hF w (v i) (hv i) j⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedFastCoefficientGenerators
noncomputable section
namespace OAI

section

namespace Erdos3

def fastKernelGeneratorHeight (n m r H : ℕ) : ℕ :=
  (m + 1) * (rationalKernelHeight r ((n + 1) * H ^ n) * H) ^ m

def fastCoefficientGeneratorHeight (n m r H : ℕ) : ℕ :=
  (n + 1) * fastKernelGeneratorHeight n m r H ^ n

namespace NilpotentLieFiltration

open Module

variable {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
  (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
  [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]

theorem exists_bounded_reduced_fast_kernel_generators
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H) :
    ∃ r : ℕ, r ≤ Fintype.card (QuotientTopSymbolIndex s w ω) ∧
      ∃ z : κ → F.squareFiltration.quotientTop.PolynomialSymbol w,
        Submodule.span ℚ (Set.range z) = U ⊓ (F.reducedSquareSndSymbolMap w).ker.toSubmodule ∧
        ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (z i) j)
          (fastKernelGeneratorHeight (Fintype.card (ReducedSquareSymbolIndex s w ω))
            (Fintype.card κ) r H) := by
  have hPv (i : κ) (j : QuotientTopSymbolIndex s w ω) :
      RationalHeightLE ((F.quotientTopSymbolBasis e ω hF w).repr (F.reducedSquareSndSymbolMap w (v i)) j)
        ((Fintype.card (ReducedSquareSymbolIndex s w ω) + 1) *
          H ^ Fintype.card (ReducedSquareSymbolIndex s w ω)) := by
    simpa only [mul_one, LieHom.coe_toLinearMap] using linearMap_coordinate_height
      (F.reducedSquareSymbolBasis e ω hF w) (F.quotientTopSymbolBasis e ω hF w)
      (F.reducedSquareSndSymbolMap w).toLinearMap
      (F.reducedSquareSndSymbolMap_basis_height e ω hF w) (v i) (hv i) j
  have hB : 1 ≤ (Fintype.card (ReducedSquareSymbolIndex s w ω) + 1) *
      H ^ Fintype.card (ReducedSquareSymbolIndex s w ω) := by
    have hp : 0 < H := lt_of_lt_of_le Nat.zero_lt_one hH
    exact Nat.succ_le_of_lt (by positivity)
  have he := exists_bounded_span_kernel_generators
    (F.reducedSquareSymbolBasis e ω hF w) (F.quotientTopSymbolBasis e ω hF w)
    (F.reducedSquareSndSymbolMap w).toLinearMap v hB hv hPv
  simpa only [hspan, fastKernelGeneratorHeight, LieHom.ker_toSubmodule] using he

theorem exists_bounded_fast_coefficient_generators (hw : ∀ i, 0 < w i)
    (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H) :
    ∃ r : ℕ, r ≤ Fintype.card (QuotientTopSymbolIndex s w ω) ∧
      ∃ z : κ → F.FirstCoefficientModule w,
        Submodule.span ℚ (Set.range z) = F.firstCoefficientFastSubmodule w hw U ∧
        ∀ i j, RationalHeightLE ((F.firstCoefficientBasis e ω hF w).repr (z i) j)
          (fastCoefficientGeneratorHeight (Fintype.card (ReducedSquareSymbolIndex s w ω))
            (Fintype.card κ) r H) := by
  have he := F.exists_bounded_reduced_fast_kernel_generators e ω hF w U v hspan hH hv
  obtain ⟨r, hr, z, hz, hzh⟩ := he
  exact ⟨r, hr, F.firstCoefficientFastSubmodule_spanning_height e ω hF w hw U z hz hzh⟩

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.VerticalTranslations
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open NilpotentLieBCHGroup CircleFourier

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem vertical_left_translate (F : D.Space → ℂ) (eta : L →ₗ[ℚ] ℚ)
    (hF : ∀ z, z ∈ D.filtration.realification.subgroup s → ∀ x,
      F (z • x) = character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * F x)
    (a : D.RealGroup) (z : D.RealGroup) (hz : z ∈ D.filtration.realification.subgroup s)
    (x : D.Space) :
    F (a • (z • x)) =
      character ((realifyFunctional eta z.coord : ℝ) : CircleFourier.Circle) * F (a • x) := by
  have hc : Commute z a := commute_of_lie_eq_zero z a
    (D.filtration.realification.top_layer_central hz a.coord)
  rw [← mul_smul, hc.eq.symm, mul_smul]
  exact hF z hz (a • x)

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FastCoefficientGeneratorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem fastCoefficientGeneratorHeight_pos (n m r H : ℕ) (hH : 1 ≤ H) :
    0 < fastCoefficientGeneratorHeight n m r H := by
  have hHp : 0 < H := lt_of_lt_of_le Nat.zero_lt_one hH
  have hB : 1 ≤ (n + 1) * H ^ n := Nat.succ_le_of_lt (by positivity)
  have hK := rationalKernelHeight_pos r hB
  unfold fastCoefficientGeneratorHeight fastKernelGeneratorHeight
  positivity

theorem fastKernelGeneratorHeight_le_exp (n m r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) (hr : (r : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    (fastKernelGeneratorHeight n m r H : ℝ) ≤ Real.exp ((p + 2) ^ 38) := by
  have hp1 : p ≤ (p + 2) ^ 1 := le_power_budget hp (by decide)
  have hB : (((n + 1) * H ^ n : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 3) := by
    exact rational_sum_cost_le_exp n H hp 1 1
      (hH.trans (Real.exp_le_exp.mpr hp1)) (hn.trans hp1)
  have hK : (rationalKernelHeight r ((n + 1) * H ^ n) : ℝ) ≤
      Real.exp ((p + 2) ^ 35) := by
    have hk := rationalKernelHeight_le_budget r ((n + 1) * H ^ n)
      (by positivity : 0 ≤ (p + 2) ^ 3)
      (hr.trans (le_power_budget hp (by decide : 1 ≤ 3))) hB
    exact exponential_budget_comp hp (by positivity) 3 7 le_rfl hk
  have hH' : (H : ℝ) ≤ Real.exp ((p + 2) ^ 35) :=
    hH.trans (Real.exp_le_exp.mpr (le_power_budget hp (by decide : 1 ≤ 35)))
  have hprod : ((rationalKernelHeight r ((n + 1) * H ^ n) * H : ℕ) : ℝ) ≤
      Real.exp ((p + 2) ^ 36) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp ((p + 2) ^ 35) * Real.exp ((p + 2) ^ 35) :=
        mul_le_mul hK hH' (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp (2 * (p + 2) ^ 35) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        calc
          2 * (p + 2) ^ 35 ≤ (p + 2) * (p + 2) ^ 35 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (p + 2) ^ 36 := by rw [pow_succ (p + 2) 35]; ring
  exact rational_sum_cost_le_exp m _ hp 36 1 hprod (hm.trans hp1)

theorem fastCoefficientGeneratorHeight_le_exp (n m r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hn : (n : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) (hr : (r : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    (fastCoefficientGeneratorHeight n m r H : ℝ) ≤ Real.exp ((p + 2) ^ 40) :=
  rational_sum_cost_le_exp n _ hp 38 1
    (fastKernelGeneratorHeight_le_exp n m r H hp hn hm hr hH)
    (hn.trans (le_power_budget hp (by decide : 1 ≤ 1)))

namespace NilpotentLieFiltration

open Module

theorem exists_fast_coefficient_generators_exp
    {σ ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype κ] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (e : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (e '' {i | j ≤ ω i})) (w : σ → ℕ)
    [Fintype (ReducedSquareSymbolIndex s w ω)] [Fintype (QuotientTopSymbolIndex s w ω)]
    (hw : ∀ i, 0 < w i) (U : Submodule ℚ (F.squareFiltration.quotientTop.PolynomialSymbol w))
    (v : κ → F.squareFiltration.quotientTop.PolynomialSymbol w)
    (hspan : Submodule.span ℚ (Set.range v) = U) {H : ℕ} (hH : 1 ≤ H)
    (hv : ∀ i j, RationalHeightLE ((F.reducedSquareSymbolBasis e ω hF w).repr (v i) j) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hn : (Fintype.card (ReducedSquareSymbolIndex s w ω) : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hq : (Fintype.card (QuotientTopSymbolIndex s w ω) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) :
    ∃ H' : ℕ, 1 ≤ H' ∧ (H' : ℝ) ≤ Real.exp ((p + 2) ^ 40) ∧
      ∃ z : κ → F.FirstCoefficientModule w,
        Submodule.span ℚ (Set.range z) = F.firstCoefficientFastSubmodule w hw U ∧
        ∀ i j, RationalHeightLE ((F.firstCoefficientBasis e ω hF w).repr (z i) j) H' := by
  have he := F.exists_bounded_fast_coefficient_generators e ω hF w hw U v hspan hH hv
  obtain ⟨r, hr, z, hz, hzh⟩ := he
  refine ⟨_, fastCoefficientGeneratorHeight_pos _ _ _ _ hH, ?_, z, hz, hzh⟩
  exact fastCoefficientGeneratorHeight_le_exp _ _ _ _ hp hn hm
    ((Nat.cast_le.mpr hr).trans hq) hHp

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.NativePrescribedProjection
noncomputable section
namespace OAI

section

namespace Erdos3.CircleFourier.IsometricCircleAction

open MeasureTheory
open scoped NNReal

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def project (A : IsometricCircleAction X) (n : ℤ) (f : X → ℂ) : X → ℂ :=
  let := A.toAddAction
  circleFourierComponent n f

theorem project_character (A : IsometricCircleAction X) (n : ℤ) (f : X → ℂ)
    (t : Circle) (x : X) :
    A.project n f (A.act t x) = character (n • t) * A.project n f x := by
  let := A.toAddAction
  exact circleFourierComponent_vadd n f t x

theorem project_lipschitz (A : IsometricCircleAction X) (n : ℤ) {f : X → ℂ}
    {K : ℝ≥0} (hf : LipschitzWith K f) : LipschitzWith K (A.project n f) := by
  let := A.toAddAction
  let := A.toContinuousVAdd
  exact lipschitz_circleFourierComponent n hf A.isometry_act

theorem project_norm_le (A : IsometricCircleAction X) (n : ℤ) {f : X → ℂ}
    {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) (x : X) : ‖A.project n f x‖ ≤ B := by
  let := A.toAddAction
  exact norm_circleFourierComponent_le n f hf x

theorem project_equivariant (A : IsometricCircleAction X) (n : ℤ) {f : X → ℂ}
    (g : X → X) (z : ℂ) (hg : ∀ t x, A.act t (g x) = g (A.act t x))
    (hf : ∀ x, f (g x) = z * f x) (x : X) :
    A.project n f (g x) = z * A.project n f x := by
  unfold project circleFourierComponent
  change (∫ t : Circle, character ((-n) • t) * f (A.act t (g x)) ∂circleHaar) =
    z * (∫ t : Circle, character ((-n) • t) * f (A.act t x) ∂circleHaar)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  rw [hg, hf]
  ring

theorem project_eq_at (A : IsometricCircleAction X) (n : ℤ) (f : X → ℂ) (x : X)
    (hx : ∀ t, f (A.act t x) = character (n • t) * f x) : A.project n f x = f x := by
  unfold project circleFourierComponent
  change (∫ t : Circle, character ((-n) • t) * f (A.act t x) ∂circleHaar) = _
  have heq (t : Circle) : character ((-n) • t) * f (A.act t x) = f x := by
    rw [hx, ← mul_assoc, ← character_add, ← add_smul]
    simp only [neg_add_cancel, zero_smul, character_zero, one_mul]
  simp_rw [heq]
  simp

end Erdos3.CircleFourier.IsometricCircleAction

end

section

namespace Erdos3.CircleFourier

open scoped NNReal

variable {X α : Type*} [PseudoMetricSpace X]

noncomputable def iteratedExactProjection (A : α → IsometricCircleAction X) (n : α → ℤ) :
    List α → (X → ℂ) → X → ℂ
  | [], f => f
  | i :: is, f => (A i).project (n i) (iteratedExactProjection A n is f)

theorem iteratedExactProjection_lipschitz (A : α → IsometricCircleAction X) (n : α → ℤ)
    (is : List α) {f : X → ℂ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (iteratedExactProjection A n is f) := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).project_lipschitz (n i) ih

theorem iteratedExactProjection_norm_le (A : α → IsometricCircleAction X) (n : α → ℤ)
    (is : List α) {f : X → ℂ} {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    ∀ x, ‖iteratedExactProjection A n is f x‖ ≤ B := by
  induction is with
  | nil => exact hf
  | cons i is ih => exact (A i).project_norm_le (n i) ih

theorem iteratedExactProjection_character (A : α → IsometricCircleAction X) (n : α → ℤ)
    (is : List α) (hcomm : ∀ i ∈ is, ∀ j ∈ is, (A i).Commutes (A j)) (f : X → ℂ)
    (j : α) (hj : j ∈ is) (t : Circle) (x : X) :
    iteratedExactProjection A n is f ((A j).act t x) =
      character (n j • t) * iteratedExactProjection A n is f x := by
  induction is generalizing x with
  | nil => simp only [List.not_mem_nil] at hj
  | cons i is ih =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (A j).project_character (n j) _ t x
    · apply (A i).project_equivariant (n i) ((A j).act t) (character (n j • t))
      · exact fun u y => hcomm i List.mem_cons_self j (List.mem_cons_of_mem i hj) u t y
      · intro y
        exact ih (fun a ha b hb => hcomm a (List.mem_cons_of_mem i ha) b
          (List.mem_cons_of_mem i hb)) hj y

theorem iteratedExactProjection_eq_on (A : α → IsometricCircleAction X) (n : α → ℤ)
    (is : List α) (S : Set X) (f : X → ℂ)
    (hstable : ∀ i ∈ is, ∀ t x, x ∈ S → (A i).act t x ∈ S)
    (hchar : ∀ i ∈ is, ∀ t x, x ∈ S → f ((A i).act t x) = character (n i • t) * f x) :
    ∀ x ∈ S, iteratedExactProjection A n is f x = f x := by
  induction is with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    have htail := ih (fun j hj => hstable j (List.mem_cons_of_mem i hj))
      (fun j hj => hchar j (List.mem_cons_of_mem i hj))
    intro x hx
    change (A i).project (n i) (iteratedExactProjection A n is f) x = f x
    rw [(A i).project_eq_at (n i) _ x]
    · exact htail x hx
    · intro t
      rw [htail _ (hstable i List.mem_cons_self t x hx), htail x hx]
      exact hchar i List.mem_cons_self t x hx

end Erdos3.CircleFourier

end

section

namespace Erdos3.CircleFourier

open scoped NNReal

theorem exists_prescribed_circle_projection {X α : Type*} [PseudoMetricSpace X] [Fintype α]
    (A : α → IsometricCircleAction X) (n : α → ℤ)
    (hcomm : ∀ i j, (A i).Commutes (A j)) (S : Set X) (f : X → ℂ)
    (hstable : ∀ i t x, x ∈ S → (A i).act t x ∈ S)
    (hchar : ∀ i t x, x ∈ S → f ((A i).act t x) = character (n i • t) * f x)
    {K : ℝ≥0} {B : ℝ} (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ B) :
    ∃ g : X → ℂ, LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ B) ∧
      (∀ i t x, g ((A i).act t x) = character (n i • t) * g x) ∧
      ∀ x ∈ S, g x = f x := by
  classical
  let is := (Finset.univ : Finset α).toList
  refine ⟨iteratedExactProjection A n is f, iteratedExactProjection_lipschitz A n is hf,
    iteratedExactProjection_norm_le A n is hb, ?_, ?_⟩
  · intro j t x
    exact iteratedExactProjection_character A n is (fun i _ j _ => hcomm i j) f j
      (by simp [is]) t x
  · exact iteratedExactProjection_eq_on A n is S f (fun i _ => hstable i) (fun i _ => hchar i)

end Erdos3.CircleFourier

end

section

namespace Erdos3.NilpotentLieBCHGroup

open CircleFourier
open scoped NNReal

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

theorem exists_prescribed_central_projection
    (Γ T : Subgroup (NilpotentLieBCHGroup L s hnil))
    [PseudoMetricSpace (NilpotentLieBCHGroup L s hnil ⧸ Γ)]
    (hT : ∀ z ∈ T, ∀ v : L, ⁅z.coord, v⁆ = 0)
    (u : ι → L) (hline : ∀ i r, realBCHLine (hnil := hnil) (u i) r ∈ T)
    (hspan : ∀ z ∈ T, z.coord ∈ Submodule.span ℝ (Set.range u))
    (A : ι → IsometricCircleAction (NilpotentLieBCHGroup L s hnil ⧸ Γ))
    (hcomm : ∀ i j, (A i).Commutes (A j))
    (hact : ∀ i (r : ℝ) x, (A i).act (r : CircleFourier.Circle) x =
      realBCHLine (hnil := hnil) (u i) r • x)
    (η : L →ₗ[ℝ] ℝ) (f : NilpotentLieBCHGroup L s hnil ⧸ Γ → ℂ)
    (hseed : ∀ z ∈ T, f (QuotientGroup.mk z) = logCharacter η z)
    {K : ℝ≥0} {B : ℝ} (hf : LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ B) :
    ∃ g : NilpotentLieBCHGroup L s hnil ⧸ Γ → ℂ,
      LipschitzWith K g ∧ (∀ x, ‖g x‖ ≤ B) ∧
      (∀ z ∈ T, ∀ x, g (z • x) = logCharacter η z * g x) ∧
      ∀ z ∈ T, g (QuotientGroup.mk z) = logCharacter η z := by
  classical
  have hperiod (i) : (QuotientGroup.mk (realBCHLine (hnil := hnil) (u i) 1) : _ ⧸ Γ) =
      QuotientGroup.mk (1 : NilpotentLieBCHGroup L s hnil) := by
    have h := hact i 1 (QuotientGroup.mk (1 : NilpotentLieBCHGroup L s hnil))
    simpa only [AddCircle.coe_period, (A i).zero_act, MulAction.Quotient.smul_mk,
      smul_eq_mul, mul_one] using h.symm
  have hint (i) : ∃ n : ℤ, η (u i) = n := by
    have he : character (η (u i) : CircleFourier.Circle) = 1 := by
      calc
        _ = f (QuotientGroup.mk (realBCHLine (hnil := hnil) (u i) 1)) := by
          rw [hseed _ (hline i 1)]
          simp only [logCharacter, realBCHLine, one_smul]
        _ = f (QuotientGroup.mk (1 : NilpotentLieBCHGroup L s hnil)) := congrArg f (hperiod i)
        _ = 1 := by rw [hseed _ T.one_mem]; simp only [logCharacter, coord_one, map_zero,
          AddCircle.coe_zero, character_zero]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp ((character_eq_one_iff _).mp he)
    exact ⟨n, by simpa only [zsmul_eq_mul, mul_one] using hn.symm⟩
  choose n hn using hint
  have hlinechar (i r) : logCharacter η (realBCHLine (hnil := hnil) (u i) r) =
      character (n i • (r : CircleFourier.Circle)) := by
    simp only [logCharacter, realBCHLine, map_smul, smul_eq_mul, hn, ← AddCircle.coe_zsmul,
      zsmul_eq_mul, mul_comm]
  let S : Set (NilpotentLieBCHGroup L s hnil ⧸ Γ) := Set.range (fun z : T => QuotientGroup.mk z.val)
  have hstable : ∀ i t x, x ∈ S → (A i).act t x ∈ S := by
    intro i t x hx
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨z, rfl⟩ := hx
    rw [hact, MulAction.Quotient.smul_mk, smul_eq_mul]
    exact ⟨⟨realBCHLine (u i) r * z.val, T.mul_mem (hline i r) z.property⟩, rfl⟩
  have hchar : ∀ i t x, x ∈ S → f ((A i).act t x) = character (n i • t) * f x := by
    intro i t x hx
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    obtain ⟨z, rfl⟩ := hx
    rw [hact, MulAction.Quotient.smul_mk, smul_eq_mul,
      hseed _ (T.mul_mem (hline i r) z.property), hseed _ z.property,
      logCharacter_mul η _ _ (hT _ (hline i r) z.val.coord), hlinechar]
  obtain ⟨g, hg, hgb, hgchar, hgeq⟩ :=
    exists_prescribed_circle_projection A n hcomm S f hstable hchar hf hb
  refine ⟨g, hg, hgb, ?_, fun z hz => (hgeq _ ⟨⟨z, hz⟩, rfl⟩).trans (hseed z hz)⟩
  intro z hz x
  apply central_span_character u (fun i v => ?_) η g (fun i r y => ?_) (hspan z hz) x
  · simpa only [realBCHLine, one_smul] using hT _ (hline i 1) v
  · have h := hgchar i (r : CircleFourier.Circle) y
    rw [hact, ← hlinechar] at h
    simpa only [logCharacter, realBCHLine, map_smul, smul_eq_mul] using h

end Erdos3.NilpotentLieBCHGroup

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (D : RationalFilteredNilmanifold L s d)

theorem exists_native_prescribed_projection {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (η : L →ₗ[ℚ] ℚ) (f : D.Space → ℂ) {K : ℝ≥0} {B : ℝ}
    (hf : letI := D.metricSpace; LipschitzWith K f) (hb : ∀ x, ‖f x‖ ≤ B)
    (hseed : ∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s →
      f (QuotientGroup.mk z) = logCharacter (realifyFunctional η) z) :
    ∃ g : D.Space → ℂ, (letI := D.metricSpace; LipschitzWith K g) ∧
      (∀ x, ‖g x‖ ≤ B) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        g (z • x) = logCharacter (realifyFunctional η) z * g x) ∧
      g (QuotientGroup.mk (1 : D.RealGroup)) = 1 := by
  let := D.metricSpace
  obtain ⟨b, w, N, hlayers, _, _, hN, _, _, _, A, hcomm, _, hact⟩ :=
    D.exists_controlled_central_actions hp hD
  let S : Set (Fin (finrank ℚ L)) := {j | s ≤ w j}
  let u (j : S) := (N : ℝ) • b.baseChange ℝ j
  have hbReal (j : S) : b.baseChange ℝ j ∈ D.filtration.realLayer s := by
    rw [Basis.baseChange_apply]
    change rationalLieInclusion (b j) ∈ D.filtration.realLayer s
    apply D.filtration.rational_inclusion_mem_realLayer
    rw [hlayers s]
    exact Submodule.subset_span ⟨j, j.property, rfl⟩
  have hline (j : S) (r : ℝ) : realBCHLine (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
      (u j) r ∈ D.filtration.realification.subgroup s := by
    change r • ((N : ℝ) • b.baseChange ℝ j) ∈ D.filtration.realLayer s
    exact (D.filtration.realLayer s).smul_mem r ((D.filtration.realLayer s).smul_mem _ (hbReal j))
  obtain ⟨g, hg, hgb, hgvert, hgeq⟩ := exists_prescribed_central_projection
    D.realLattice (D.filtration.realification.subgroup s)
    (fun z hz v => D.filtration.realification.top_layer_central hz v) u hline
    (fun z hz => D.filtration.realLayer_le_span_scaled_basis b s S (hlayers s) N hN hz)
    A hcomm hact (realifyFunctional η) f hseed hf hb
  refine ⟨g, hg, hgb, hgvert, ?_⟩
  have h := hgeq 1 (D.filtration.realification.subgroup s).one_mem
  simpa only [logCharacter, coord_one, map_zero, AddCircle.coe_zero, CircleFourier.character_zero] using h

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealGradedDerivativeBounds
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial

variable {σ ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (w : σ → ℕ)

theorem realGradedSymbolPolynomial_slow_coefficients (T : σ → ℝ)
    (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hF w T M g)
    (α : σ →₀ ℕ) (i : ι) :
    |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) α) i| ≤
      M / monomialScale T α := by
  by_cases h : Finsupp.weight w α = ω i
  · have hc := F.realGradedSymbolPolynomial_coordinate b ω hF w g.coord ⟨(α, i), h⟩
    exact (congrArg abs hc).le.trans (hg ⟨(α, i), h⟩)
  · rw [F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w g.coord α i h, abs_zero]
    exact div_nonneg hM (monomialScale_pos T hT α).le

theorem realGradedSymbolPolynomial_rational_coefficients (l : ℕ)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hF w l g) :
    (fun z : (σ →₀ ℕ) × ι => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) z.1) z.2)
        ∈ realDenominatorGrid l := by
  classical
  obtain ⟨a, ha⟩ := hg
  refine ⟨fun z => if h : Finsupp.weight w z.1 = ω z.2 then a ⟨z, h⟩ else 0, ?_⟩
  funext z
  change ((if h : Finsupp.weight w z.1 = ω z.2 then a ⟨z, h⟩ else 0 : ℤ) : ℝ) =
    (l : ℝ) * ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) z.1) z.2
  by_cases h : Finsupp.weight w z.1 = ω z.2
  · rw [dite_eq_left h]
    have hc := F.realGradedSymbolPolynomial_coordinate b ω hF w g.coord ⟨z, h⟩
    change ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) z.1) z.2 = _ at hc
    rw [hc]
    exact congrFun ha ⟨z, h⟩
  · rw [dite_eq_right h, Int.cast_zero,
      F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w g.coord z.1 z.2 h, mul_zero]

theorem realGradedSymbolPolynomial_derivative_bound [Fintype σ] (hw : ∀ i, 0 < w i)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolSlowBound b ω hF w T M g)
    (h : σ → ℚ) (hh : ∀ i, |(h i : ℝ)| ≤ T i) (α : σ →₀ ℕ) (i : ι) :
    |((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (directionalDerivative h
        (F.realGradedSymbolPolynomial b ω hF w g.coord)) α) i| ≤
      (Fintype.card σ : ℝ) * s * M / monomialScale T α := by
  let f := (((F.associatedGradedBasis b ω hF).baseChange ℝ).coord i).restrictScalars ℚ
  have hdegree : ∀ (β : σ →₀ ℕ) (j : σ), s < β j →
      f (coefficients (F.realGradedSymbolPolynomial b ω hF w g.coord) β) = 0 := by
    intro β j hj
    apply F.realGradedSymbolPolynomial_coordinate_of_ne b ω hF w g.coord β i
    intro heq
    have hβ := Finsupp.le_weight w (Nat.ne_of_gt (hw j)) β
    have hi := F.adaptedBasis_weight_le_step b ω hF i
    omega
  exact directionalDerivative_scaled_coordinate_bound f
    (F.realGradedSymbolPolynomial b ω hF w g.coord) s hdegree T hT M hM
    (fun β => F.realGradedSymbolPolynomial_slow_coefficients b ω hF w T hT hM g hg β i) h hh α

theorem realGradedSymbolPolynomial_derivative_grid [Fintype σ] (l : ℕ)
    (g : F.RealPolynomialSymbolGroup w) (hg : F.SymbolRationalGrid b ω hF w l g)
    (h : σ → ℤ) :
    (fun z : (σ →₀ ℕ) × ι => ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
      (coefficients (directionalDerivative (fun j => (h j : ℚ))
        (F.realGradedSymbolPolynomial b ω hF w g.coord)) z.1) z.2)
        ∈ realDenominatorGrid l := by
  classical
  have hgrid := F.realGradedSymbolPolynomial_rational_coefficients b ω hF w l g hg
  obtain ⟨a, ha⟩ := hgrid
  have hcoord (z : (σ →₀ ℕ) × ι) : ∃ n : ℤ, (n : ℝ) = (l : ℝ) *
      ((F.associatedGradedBasis b ω hF).baseChange ℝ).repr
        (coefficients (directionalDerivative (fun j => (h j : ℚ))
          (F.realGradedSymbolPolynomial b ω hF w g.coord)) z.1) z.2 := by
    let f := (((F.associatedGradedBasis b ω hF).baseChange ℝ).coord z.2).restrictScalars ℚ
    exact directionalDerivative_integral_coordinate f
      (F.realGradedSymbolPolynomial b ω hF w g.coord) l
      (fun β => ⟨a (β, z.2), congrFun ha (β, z.2)⟩) h z.1
  choose a ha using hcoord
  exact ⟨a, funext ha⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ControlledSubspaceCorrectionPolynomials
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial
open scoped Matrix TensorProduct

variable {L μ ι ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype ι] [Fintype ν] {E V : Submodule ℚ L}

theorem exists_controlled_subspace_correction_polynomials
    (b : Basis μ ℚ L) (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V))
    {H J l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hA : ∀ i n, RationalHeightLE (subspaceQuotientMatrix e f i n) H)
    (he : ∀ i j, RationalHeightLE (b.repr (e j : L) i) J)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card ν : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (P small rational : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hPE : ∀ α, coefficients P α ∈ E.baseChange ℝ)
    (hsmall0 : coefficients small 0 = 0) (hrational0 : coefficients rational 0 = 0)
    (hsmall : ∀ α, ‖realQuotientCoordinateMap f (coefficients small α)‖ ≤
      Real.exp p / monomialScale T α)
    (hrational : ∀ α, realQuotientCoordinateMap f (coefficients rational α) ∈
      realDenominatorGrid l)
    (hsplit : ∀ α, coefficients (P - small - rational) α ∈ V.baseChange ℝ) :
    ∃ (m : ℕ) (A B : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      map ((realQuotientCoordinateMap f).restrictScalars ℚ) A =
        map ((realQuotientCoordinateMap f).restrictScalars ℚ) small ∧
      map ((realQuotientCoordinateMap f).restrictScalars ℚ) B =
        map ((realQuotientCoordinateMap f).restrictScalars ℚ) rational ∧
      (∀ α, coefficients A α ∈ E.baseChange ℝ ∧ coefficients B α ∈ E.baseChange ℝ) ∧
      (∀ α, coefficients small α = 0 → coefficients A α = 0) ∧
      (∀ α, coefficients rational α = 0 → coefficients B α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A α)‖ ≤
        (((Fintype.card ν : ℝ) + 1) * (J + 1)) *
          Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B α) ∈
        realDenominatorGrid (matrixDenominator (bracketLiftMatrix b e) * m)) ∧
      ∀ α, coefficients (P - A - B) α ∈ (E ⊓ V).baseChange ℝ := by
  have h := exists_controlled_linear_splitting (subspaceQuotientMatrix e f)
    hH hl hA hp hrows hcols hHp hlp T hT
  obtain ⟨Q, m, hm, hmp, hQ⟩ := h
  let q := realQuotientCoordinateMap f
  let C : (ι → ℝ) →ₗ[ℝ] (ν → ℝ) := Matrix.mulVecLin (fun i j => (Q i j : ℝ))
  let D := (bracketSystemLift e).comp (C.comp q)
  let A := map (D.restrictScalars ℚ) small
  let B := map (D.restrictScalars ℚ) rational
  have hAc (α : σ →₀ ℕ) : coefficients A α =
      bracketSystemLift e (C (q (coefficients small α))) := coefficients_map _ _ _
  have hBc (α : σ →₀ ℕ) : coefficients B α =
      bracketSystemLift e (C (q (coefficients rational α))) := coefficients_map _ _ _
  have hcoeff (α : σ →₀ ℕ) :
      q (bracketSystemLift e (C (q (coefficients small α)))) = q (coefficients small α) ∧
      q (bracketSystemLift e (C (q (coefficients rational α)))) = q (coefficients rational α) ∧
      ‖C (q (coefficients small α))‖ ≤
        Real.exp ((p + 2) ^ 18 + p) / monomialScale T α ∧
      C (q (coefficients rational α)) ∈ realDenominatorGrid m := by
    by_cases hα : α = 0
    · simp only [hα, hsmall0, hrational0, map_zero, norm_zero, monomialScale_zero, div_one]
      exact ⟨True.intro, True.intro, Real.exp_nonneg _, ⟨0, by ext i; simp⟩⟩
    · obtain ⟨v, hv⟩ := exists_subspace_basis_coordinates e _ (hPE α)
      have hz : q (coefficients P α) - q (coefficients small α) -
          q (coefficients rational α) = 0 := by
        have hz := (realQuotientCoordinateMap_eq_zero_iff f _).mpr (hsplit α)
        simpa only [map_sub, Finsupp.sub_apply] using hz
      have heq : (fun i n => (subspaceQuotientMatrix e f i n : ℝ)) *ᵥ v =
          q (coefficients small α) + q (coefficients rational α) := by
        rw [subspaceQuotientMatrix_real_apply, hv]
        exact sub_eq_zero.mp (by simpa only [sub_sub] using hz)
      have hd := hQ α hα (q (coefficients small α)) (q (coefficients rational α)) v
        (hsmall α) (hrational α) heq
      rcases hd with ⟨hleft, hright, hnorm, hgrid, _⟩
      rw [subspaceQuotientMatrix_real_apply] at hleft hright
      exact ⟨hleft, hright, hnorm, hgrid⟩
  refine ⟨m, A, B, hm, hmp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply coefficients.injective
    apply Finsupp.ext
    intro α
    simp only [coefficients_map, LinearMap.restrictScalars_apply, hAc]
    exact (hcoeff α).1
  · apply coefficients.injective
    apply Finsupp.ext
    intro α
    simp only [coefficients_map, LinearMap.restrictScalars_apply, hBc]
    exact (hcoeff α).2.1
  · intro α
    rw [hAc, hBc]
    exact ⟨bracketSystemLift_mem e _, bracketSystemLift_mem e _⟩
  · intro α hα
    rw [hAc, hα, map_zero, map_zero, map_zero]
  · intro α hα
    rw [hBc, hα, map_zero, map_zero, map_zero]
  · intro α
    rw [hAc]
    apply (bracketSystemLift_norm_bound b e he _).trans
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hcoeff α).2.2.1
      (by positivity : 0 ≤ ((Fintype.card ν : ℝ) + 1) * (J + 1))
  · intro α
    rw [hBc]
    exact bracketSystemLift_grid b e m _ (hcoeff α).2.2.2
  · intro α
    rw [realification_inf]
    refine ⟨?_, ?_⟩
    · simp only [map_sub, Finsupp.sub_apply, hAc, hBc]
      exact (E.baseChange ℝ).sub_mem
        ((E.baseChange ℝ).sub_mem (hPE α) (bracketSystemLift_mem e _))
        (bracketSystemLift_mem e _)
    · apply (realQuotientCoordinateMap_eq_zero_iff f _).mp
      simp only [map_sub, Finsupp.sub_apply, hAc, hBc]
      change q (coefficients P α) - q (bracketSystemLift e (C (q (coefficients small α)))) -
        q (bracketSystemLift e (C (q (coefficients rational α)))) = 0
      rw [(hcoeff α).1, (hcoeff α).2.1]
      have hz := (realQuotientCoordinateMap_eq_zero_iff f _).mpr (hsplit α)
      simpa only [map_sub, Finsupp.sub_apply] using hz

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HomogeneousSubspaceCorrections
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {σ V : Type*} [Fintype σ] [AddCommGroup V] [Module ℚ V]

theorem reconstructDerivatives_coordinate_bound {d : ℕ} (hd : 0 < d)
    (f : V →ₗ[ℚ] ℝ) (P : σ → VectorPolynomial σ ℚ V)
    (T : σ → ℝ) (hT : ∀ i, 0 < T i) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ i α, |f (coefficients (P i) α)| ≤ M / (T i * monomialScale T α))
    (β : σ →₀ ℕ) :
    |f (coefficients (reconstructDerivatives d P) β)| ≤
      ((Fintype.card σ : ℝ) / d * M) / monomialScale T β := by
  classical
  have hscale (i : σ) (hi : i ∈ β.support) :
      T i * monomialScale T (β - Finsupp.single i 1) = monomialScale T β := by
    calc
      _ = monomialScale T ((β - Finsupp.single i 1) + Finsupp.single i 1) := by
        rw [monomialScale_add]
        simp [monomialScale, mul_comm]
      _ = _ := by rw [Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)]
  have hc : f (coefficients (reconstructDerivatives d P) β) =
      (d : ℝ)⁻¹ * ∑ i, if i ∈ β.support then f (coefficients (P i) (β - Finsupp.single i 1)) else 0 := by
    rw [coefficients_reconstructDerivatives, map_smul, map_sum]
    simp only [apply_ite, map_zero, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]
  have hsum : |∑ i, if i ∈ β.support then f (coefficients (P i) (β - Finsupp.single i 1)) else 0| ≤
      (Fintype.card σ : ℝ) * (M / monomialScale T β) := by
    calc
      _ ≤ ∑ i, |if i ∈ β.support then f (coefficients (P i) (β - Finsupp.single i 1)) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : σ, M / monomialScale T β := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · exact (hP i (β - Finsupp.single i 1)).trans_eq
            (congrArg (fun q : ℝ => M / q) (hscale i hi))
        · rw [abs_zero]
          exact div_nonneg hM (monomialScale_pos T hT β).le
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hc, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_pos.mpr hd).le)]
  calc
    _ ≤ (d : ℝ)⁻¹ * ((Fintype.card σ : ℝ) * (M / monomialScale T β)) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_pos.mpr hd).le)
    _ = _ := by ring

theorem reconstructDerivatives_coordinate_grid {ι : Type*} {d : ℕ} (hd : 0 < d)
    (f : V →ₗ[ℚ] (ι → ℝ)) (P : σ → VectorPolynomial σ ℚ V) (l : ℕ)
    (hP : ∀ i α, f (coefficients (P i) α) ∈ realDenominatorGrid l) (β : σ →₀ ℕ) :
    f (coefficients (reconstructDerivatives d P) β) ∈ realDenominatorGrid (l * d) := by
  classical
  let v : σ → ι → ℝ := fun i =>
    if i ∈ β.support then f (coefficients (P i) (β - Finsupp.single i 1)) else 0
  have hv (i : σ) : v i ∈ realDenominatorGrid l := by
    dsimp [v]
    split_ifs
    · exact hP i _
    · exact ⟨0, by ext j; simp⟩
  have hsum : (∑ i, v i) ∈ realDenominatorGrid l := by
    have h := realDenominatorGrid_linear_combination 1 l (fun _ : σ => (1 : ℝ)) v
      (by exact ⟨fun _ => 1, by ext i; simp⟩) hv
    simpa only [one_smul, Nat.mul_one] using h
  have hc : f (coefficients (reconstructDerivatives d P) β) = (d : ℝ)⁻¹ • ∑ i, v i := by
    rw [coefficients_reconstructDerivatives, map_smul, map_sum]
    simp only [apply_ite, map_zero]
    change (d : ℚ)⁻¹ • (∑ i, v i) = (d : ℝ)⁻¹ • ∑ i, v i
    ext j
    simp [Pi.smul_apply, Rat.smul_def]
  rw [hc]
  exact realDenominatorGrid_div_nat l d hd _ hsum

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {σ V ι : Type*} [Fintype σ] [AddCommGroup V] [Module ℚ V]

theorem exists_homogeneous_split_from_derivatives (W : Submodule ℚ V)
    {d : ℕ} (hd : 0 < d) (P : VectorPolynomial σ ℚ V)
    (hP : ∀ β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d → coefficients P β = 0)
    (S R : σ → VectorPolynomial σ ℚ V)
    (hS : ∀ i β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d - 1 → coefficients (S i) β = 0)
    (hR : ∀ i β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d - 1 → coefficients (R i) β = 0)
    (hsplit : ∀ i β, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor V P - S i - R i) β ∈ W)
    (coord : V →ₗ[ℚ] (ι → ℝ)) (T : σ → ℝ) (hT : ∀ i, 0 < T i)
    {M : ℝ} (hM : 0 ≤ M) (l : ℕ)
    (hslow : ∀ i β n, |coord (coefficients (S i) β) n| ≤ M / (T i * monomialScale T β))
    (hrational : ∀ i β, coord (coefficients (R i) β) ∈ realDenominatorGrid l) :
    ∃ A B : VectorPolynomial σ ℚ V,
      (∀ β, coefficients (P - A - B) β ∈ W) ∧
      (∀ β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d → coefficients A β = 0) ∧
      (∀ β, Finsupp.weight (fun _ : σ => (1 : ℕ)) β ≠ d → coefficients B β = 0) ∧
      (∀ β n, |coord (coefficients A β) n| ≤
        ((Fintype.card σ : ℝ) / d * M) / monomialScale T β) ∧
      ∀ β, coord (coefficients B β) ∈ realDenominatorGrid (l * d) := by
  refine ⟨reconstructDerivatives d S, reconstructDerivatives d R,
    homogeneous_derivative_split_mod W hd P hP S R hsplit,
    reconstructDerivatives_homogeneous hd S hS,
    reconstructDerivatives_homogeneous hd R hR, ?_, ?_⟩
  · intro β n
    exact reconstructDerivatives_coordinate_bound hd ((LinearMap.proj n).comp coord)
      S T hT hM (fun i α => hslow i α n) β
  · intro β
    exact reconstructDerivatives_coordinate_grid hd coord R l hrational β

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open Module VectorPolynomial
open scoped Matrix TensorProduct

variable {L μ ι ν σ : Type*} [LieRing L] [LieAlgebra ℚ L]
  [Fintype μ] [Fintype ι] [Fintype ν] [Fintype σ] {E V : Submodule ℚ L}

theorem exists_homogeneous_subspace_corrections_from_derivatives
    (b : Basis μ ℚ L) (e : Basis ν ℚ E) (f : Basis ι ℚ (L ⧸ V))
    {H J l d : ℕ} (hH : 1 ≤ H) (hl : 0 < l) (hd : 0 < d)
    (hA : ∀ i n, RationalHeightLE (subspaceQuotientMatrix e f i n) H)
    (he : ∀ i j, RationalHeightLE (b.repr (e j : L) i) J)
    {p : ℝ} (hp : 0 ≤ p) (hrows : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card ν : ℝ) ≤ p) (hHp : (H : ℝ) ≤ Real.exp p)
    (hlp : ((l * d : ℕ) : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i)
    (P : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hPE : ∀ α, coefficients P α ∈ E.baseChange ℝ)
    (hP : ∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients P α = 0)
    (S R : σ → VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hS : ∀ i α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d - 1 → coefficients (S i) α = 0)
    (hR : ∀ i α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d - 1 → coefficients (R i) α = 0)
    (hsplit : ∀ i α, coefficients
      ((MvPolynomial.pderiv i).toLinearMap.rTensor (ℝ ⊗[ℚ] L) P - S i - R i) α ∈ V.baseChange ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hbudget : (Fintype.card σ : ℝ) / d * M ≤ Real.exp p)
    (hslow : ∀ i α n, |realQuotientCoordinateMap f (coefficients (S i) α) n| ≤
      M / (T i * monomialScale T α))
    (hrational : ∀ i α, realQuotientCoordinateMap f (coefficients (R i) α) ∈
      realDenominatorGrid l) :
    ∃ (m : ℕ) (A B : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)),
      0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 36) ∧
      map ((realQuotientCoordinateMap f).restrictScalars ℚ) A =
        map ((realQuotientCoordinateMap f).restrictScalars ℚ) (reconstructDerivatives d S) ∧
      map ((realQuotientCoordinateMap f).restrictScalars ℚ) B =
        map ((realQuotientCoordinateMap f).restrictScalars ℚ) (reconstructDerivatives d R) ∧
      (∀ α, coefficients A α ∈ E.baseChange ℝ ∧ coefficients B α ∈ E.baseChange ℝ) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients A α = 0) ∧
      (∀ α, Finsupp.weight (fun _ : σ => (1 : ℕ)) α ≠ d → coefficients B α = 0) ∧
      (∀ α, ‖(b.baseChange ℝ).equivFun (coefficients A α)‖ ≤
        (((Fintype.card ν : ℝ) + 1) * (J + 1)) *
          Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) ∧
      (∀ α, (b.baseChange ℝ).equivFun (coefficients B α) ∈
        realDenominatorGrid (matrixDenominator (bracketLiftMatrix b e) * m)) ∧
      ∀ α, coefficients (P - A - B) α ∈ (E ⊓ V).baseChange ℝ := by
  have hTpos (i : σ) : 0 < T i := (Real.exp_pos _).trans_le (hT i)
  let q := (realQuotientCoordinateMap f).restrictScalars ℚ
  have hShom := reconstructDerivatives_homogeneous hd S hS
  have hRhom := reconstructDerivatives_homogeneous hd R hR
  have hS0 : coefficients (reconstructDerivatives d S) 0 = 0 :=
    hShom 0 (by simpa using Nat.ne_of_lt hd)
  have hR0 : coefficients (reconstructDerivatives d R) 0 = 0 :=
    hRhom 0 (by simpa using Nat.ne_of_lt hd)
  have hSnorm (α : σ →₀ ℕ) :
      ‖realQuotientCoordinateMap f (coefficients (reconstructDerivatives d S) α)‖ ≤
        Real.exp p / monomialScale T α := by
    apply (pi_norm_le_iff_of_nonneg (div_nonneg (Real.exp_nonneg _)
      (monomialScale_pos T hTpos α).le)).mpr
    intro n
    rw [Real.norm_eq_abs]
    have hbound := reconstructDerivatives_coordinate_bound hd ((LinearMap.proj n).comp q)
      S T hTpos hM (fun i β => hslow i β n) α
    exact hbound.trans (div_le_div_of_nonneg_right hbudget (monomialScale_pos T hTpos α).le)
  have hRgrid (α : σ →₀ ℕ) :
      realQuotientCoordinateMap f (coefficients (reconstructDerivatives d R) α) ∈
        realDenominatorGrid (l * d) :=
    reconstructDerivatives_coordinate_grid hd q R l hrational α
  have hres := homogeneous_derivative_split_mod ((V.baseChange ℝ).restrictScalars ℚ)
    hd P hP S R hsplit
  have h := exists_controlled_subspace_correction_polynomials b e f hH (Nat.mul_pos hl hd)
    hA he hp hrows hcols hHp hlp T hT P (reconstructDerivatives d S)
    (reconstructDerivatives d R) hPE hS0 hR0 hSnorm hRgrid hres
  obtain ⟨m, A, B, hm, hmp, hAQ, hBQ, hE, hAz, hBz, hAnorm, hBgrid, hresidual⟩ := h
  exact ⟨m, A, B, hm, hmp, hAQ, hBQ, hE,
    fun α hα => hAz α (hShom α hα), fun α hα => hBz α (hRhom α hα),
    hAnorm, hBgrid, hresidual⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RealifiedSquareMetric
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] [Fintype κ] {s : ℕ}
  (F : NilpotentLieFiltration L s)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] F.squareLieSubalgebra)]
  [T2Space (ℝ ⊗[ℚ] F.squareLieSubalgebra)]

theorem realSquareObservable_lipschitz (e : Basis ι ℚ L) (b : Basis κ ℚ F.squareLieSubalgebra)
    (Γ : Subgroup F.Group) (l m H : ℕ) (hl : 0 < l) (hm : 0 < m)
    (hΓ : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
    (hSq : bchSubgroupCoordinates b (F.squareLattice Γ) ⊆ denominatorGrid m)
    (hfst : ∀ k i, RationalHeightLE (e.repr (F.squareFst (b i)) k) H)
    (hsnd : ∀ k i, RationalHeightLE (e.repr (F.squareSnd (b i)) k) H)
    (ε : F.realification.Group) (u : F.realification.Group ⧸ Γ.map realificationHom → ℂ)
    (A K B : ℝ≥0)
    (hε : letI := realificationQuotientMetricSpace e Γ l hl hΓ
      LipschitzWith A (fun x : F.realification.Group ⧸ Γ.map realificationHom => ε • x))
    (hu : letI := realificationQuotientMetricSpace e Γ l hl hΓ; LipschitzWith K u)
    (hb : ∀ x, ‖u x‖ ≤ B) :
    let P := coordinateLipschitzBound (Fintype.card ι) (Fintype.card κ) H
    letI := realificationQuotientMetricSpace b (F.squareLattice Γ) m hm hSq
    LipschitzWith (B * (K * P) + B * (K * (A * P))) (F.realSquareObservable Γ ε u) := by
  let := realificationQuotientMetricSpace e Γ l hl hΓ
  let := realificationQuotientMetricSpace b (F.squareLattice Γ) m hm hSq
  have hf := lipschitz_realificationMap_quotient b e F.squareFst (F.squareLattice Γ) Γ
    (F.squareLattice_le_fst Γ) m l hm hl hSq hΓ H hfst
  have hg := lipschitz_realificationMap_quotient b e F.squareSnd (F.squareLattice Γ) Γ
    (F.squareLattice_le_snd Γ) m l hm hl hSq hΓ H hsnd
  exact lipschitz_mul_star_of_bounds _ _ (hu.comp (hε.comp hf)) (hu.comp hg)
    (fun x => hb _) (fun x => hb _)

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.ReindexGradedBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem basisGradeProjection_reindex {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : Basis ι K V) (ω : ι → ℕ) (e : ι ≃ κ) (j : ℕ) :
    basisGradeProjection (b.reindex e) (fun k => ω (e.symm k)) j = basisGradeProjection b ω j := by
  apply LinearMap.ext
  intro x
  apply (b.reindex e).repr.injective
  ext k
  simp only [basisGradeProjection_repr, Basis.repr_reindex_apply]

theorem basisGradedSubmodule_reindex_iff {K V ι κ : Type*} [Field K]
    [AddCommGroup V] [Module K V] (b : Basis ι K V) (ω : ι → ℕ) (e : ι ≃ κ)
    (U : Submodule K V) :
    BasisGradedSubmodule (b.reindex e) (fun k => ω (e.symm k)) U ↔ BasisGradedSubmodule b ω U := by
  simp only [BasisGradedSubmodule, basisGradeProjection_reindex]

namespace NilpotentLieFiltration

variable {ι κ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
  (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) (e : ι ≃ κ)
  (hF' : ∀ j, F.layer j = Submodule.span ℚ ((b.reindex e) '' {k | j ≤ ω (e.symm k)}))

theorem associatedGradedBasis_reindex :
    F.associatedGradedBasis (b.reindex e) (fun k => ω (e.symm k)) hF' =
      (F.associatedGradedBasis b ω hF).reindex e := by
  apply DFunLike.ext
  intro k
  rw [Basis.reindex_apply]
  rw [← F.associatedGradedPieceMap_basis (b.reindex e) (fun k => ω (e.symm k)) hF'
      (ω (e.symm k)) k le_rfl rfl,
    ← F.associatedGradedPieceMap_basis b ω hF (ω (e.symm k)) (e.symm k) le_rfl rfl]
  congr 1
  apply Subtype.ext
  exact Basis.reindex_apply b e k

theorem gradedFrequency_reindex (η : L →ₗ[ℚ] ℚ) :
    F.gradedFrequency (b.reindex e) (fun k => ω (e.symm k)) hF' η =
      F.gradedFrequency b ω hF η := by
  apply LinearMap.ext
  intro x
  change η ((b.reindex e).repr.symm
      ((F.associatedGradedBasis (b.reindex e) (fun k => ω (e.symm k)) hF').repr x)) =
    η (b.repr.symm ((F.associatedGradedBasis b ω hF).repr x))
  rw [F.associatedGradedBasis_reindex b ω hF e hF']
  apply congrArg η
  apply (b.reindex e).repr.injective
  ext k
  simp only [LinearEquiv.apply_symm_apply, Basis.repr_reindex_apply]

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealGeneratorCombinations
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct Matrix

variable {ι κ V : Type*} [Fintype κ] [AddCommGroup V] [Module ℚ V]

noncomputable def realGeneratorCombination (v : κ → V) (a : κ → ℝ) : ℝ ⊗[ℚ] V :=
  ∑ j, a j ⊗ₜ[ℚ] v j

theorem realGeneratorCombination_mem (U : Submodule ℚ V) (v : κ → V)
    (hv : ∀ j, v j ∈ U) (a : κ → ℝ) : realGeneratorCombination v a ∈ U.baseChange ℝ := by
  classical
  exact Submodule.sum_mem _ (fun j _ => Submodule.tmul_mem_baseChange_of_mem (a j) (hv j))

theorem realGeneratorCombination_coordinates [Fintype ι] (b : Basis ι ℚ V)
    (v : κ → V) (a : κ → ℝ) :
    (b.baseChange ℝ).equivFun (realGeneratorCombination v a) =
      (fun i j => (b.repr (v j) i : ℝ)) *ᵥ a := by
  classical
  funext i
  simp only [realGeneratorCombination, map_sum, Basis.equivFun_apply, Finset.sum_apply,
    Basis.baseChange_repr_tmul, Matrix.mulVec, dotProduct, Rat.smul_def]

theorem realGeneratorCombination_map_coordinates [Fintype ι]
    (φ : V →ₗ[ℚ] (ι → ℚ)) (v : κ → V) (a : κ → ℝ) :
    realRationalCoordinateEquiv (φ.baseChange ℝ (realGeneratorCombination v a)) =
      (fun i j => (φ (v j) i : ℝ)) *ᵥ a := by
  classical
  funext i
  simp only [realGeneratorCombination, map_sum, Finset.sum_apply, LinearMap.baseChange_tmul,
    realRationalCoordinateEquiv_tmul, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ControlledCoordinateLifts
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct Matrix NNReal

theorem exists_controlled_coordinate_lifts
    {μ ι κ σ V : Type*} [Fintype μ] [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℚ V]
    (b : Basis μ ℚ V) (U : Submodule ℚ V) (v : κ → V)
    (hv : Submodule.span ℚ (Set.range v) = U) (φ : V →ₗ[ℚ] (ι → ℚ))
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hvH : ∀ j i, RationalHeightLE (b.repr (v j) i) H)
    (hφH : ∀ j i, RationalHeightLE (φ (v j) i) H)
    {p : ℝ} (hp : 0 ≤ p) (hμ : (Fintype.card μ : ℝ) ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p) (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) ∧ l ∣ m ∧
      ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (a q : ι → ℝ),
        a + q ∈ realRationalCoordinateSpan (U.map φ) →
        ‖a‖ ≤ Real.exp p / monomialScale T α → q ∈ realDenominatorGrid l →
        ∃ E Q : ℝ ⊗[ℚ] V, E ∈ U.baseChange ℝ ∧ Q ∈ U.baseChange ℝ ∧
          realRationalCoordinateEquiv (φ.baseChange ℝ E) = a ∧
          realRationalCoordinateEquiv (φ.baseChange ℝ Q) = q ∧
          ‖(b.baseChange ℝ).equivFun E‖ ≤
            Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p) / monomialScale T α ∧
          (b.baseChange ℝ).equivFun Q ∈ realDenominatorGrid m := by
  let A : Matrix ι κ ℚ := fun i j => φ (v j) i
  let B : Matrix μ κ ℚ := fun i j => b.repr (v j) i
  have hvφ : Submodule.span ℚ (Set.range (fun j => φ (v j))) = U.map φ := by
    rw [← hv, Submodule.map_span, ← Set.range_comp]
    rfl
  have hspan := realRationalCoordinateSpan_eq_image (U.map φ) (fun j => φ (v j)) hvφ
  have hvU (j : κ) : v j ∈ U := hv ▸ Submodule.subset_span (Set.mem_range_self j)
  obtain ⟨S, m, hm, hmp, hsolve⟩ := exists_controlled_linear_splitting A hH hl
    (fun i j => hφH j i) hp hι hκ hHp hlp T hT
  have hHp' : (H : ℝ) ≤ Real.exp ((p + 2) ^ 1) := hHp.trans (Real.exp_le_exp.mpr (by simp))
  have hden : (matrixDenominator B : ℝ) ≤ Real.exp ((p + 2) ^ 3) :=
    matrixDenominator_le_exp_power B hp 1 hμ hκ
      (fun i j => (Nat.cast_le.mpr (hvH j i).2).trans hHp')
  have hfac : ((Fintype.card κ : ℝ) + 1) * (H + 1) ≤ Real.exp ((p + 2) ^ 3) := by
    apply le_trans _ (matrix_weighted_factor_le_exp_power (Fintype.card κ) hp hκ 1 (by decide))
    exact mul_le_mul_of_nonneg_left (add_le_add hHp' le_rfl) (by positivity)
  have hnorm (x : κ → ℝ) :
      ‖(fun i j => (B i j : ℝ)) *ᵥ x‖ ≤ Real.exp ((p + 2) ^ 3) * ‖x‖ :=
    (norm_matrix_mulVec_le _ (H : ℝ≥0) (fun i j => (hvH j i).abs_real_le) x).trans
      (mul_le_mul_of_nonneg_right hfac (norm_nonneg x))
  have hBm : 0 < matrixDenominator B * m := Nat.mul_pos (matrixDenominator_pos B) hm
  have hBmp : ((matrixDenominator B * m : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 3 + (p + 2) ^ 36) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hden hmp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  refine ⟨l * (matrixDenominator B * m), Nat.mul_pos hl hBm, ?_, dvd_mul_right _ _, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hlp hBmp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  · intro α hα a q hsum ha hq
    rw [hspan] at hsum
    obtain ⟨x, hx⟩ := hsum
    obtain ⟨hSa, hSq, hslow, hgrid, _⟩ := hsolve α hα a q x ha hq hx
    let ca := (fun i j => (S i j : ℝ)) *ᵥ a
    let cq := (fun i j => (S i j : ℝ)) *ᵥ q
    refine ⟨realGeneratorCombination v ca, realGeneratorCombination v cq,
      realGeneratorCombination_mem U v hvU ca, realGeneratorCombination_mem U v hvU cq,
      ?_, ?_, ?_, ?_⟩
    · rw [realGeneratorCombination_map_coordinates]
      exact hSa
    · rw [realGeneratorCombination_map_coordinates]
      exact hSq
    · rw [realGeneratorCombination_coordinates]
      calc
        ‖(fun i j => (b.repr (v j) i : ℝ)) *ᵥ ca‖ ≤ Real.exp ((p + 2) ^ 3) * ‖ca‖ := hnorm ca
        _ ≤ Real.exp ((p + 2) ^ 3) * (Real.exp ((p + 2) ^ 18 + p) / monomialScale T α) :=
          mul_le_mul_of_nonneg_left hslow (Real.exp_pos _).le
        _ = _ := by rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring
    · rw [realGeneratorCombination_coordinates]
      exact realDenominatorGrid_subset_of_dvd hBm (dvd_mul_left _ _)
        (real_matrix_denominator_grid B m cq hgrid)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ProjectedHorizontalFactorization
noncomputable section
namespace OAI

section

namespace Erdos3.DegreeRankLieFiltration

open Module
open scoped TensorProduct

variable {σ ι L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t r : ℕ} (G : DegreeRankLieFiltration L s r) (F : NilpotentLieFiltration M t)
  (φ : M →ₗ⁅ℚ⁆ (Fin 4 → L))
  (hφ : ∀ d x, x ∈ F.layer d → ∀ k, φ x k ∈ G.layer d 1)

theorem projectedHorizontal_factorization (ht : 1 ≤ t) (b : Basis ι ℚ M) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (T : σ → ℝ) (X : F.RealPolynomialSymbolGroup (fun _ : σ => 1)) (p : ℝ) (l : ℕ)
    (U : LieSubalgebra ℚ F.AssociatedGraded)
    (hfactor : F.SymbolFactorizationIn b ω hF T X p l U) :
    ∃ E R : F.RealPolynomialSymbolGroup (fun _ : σ => 1),
      F.SymbolSlowBound b ω hF (fun _ => 1) T (Real.exp p) E ∧
      F.SymbolRationalGrid b ω hF (fun _ => 1) l R ∧
      ∀ α : σ →₀ ℕ,
        (G.projectedHorizontalSymbolCoefficient F φ hφ (fun _ => 1) α).baseChange ℝ X.coord -
          (G.projectedHorizontalSymbolCoefficient F φ hφ (fun _ => 1) α).baseChange ℝ E.coord -
          (G.projectedHorizontalSymbolCoefficient F φ hφ (fun _ => 1) α).baseChange ℝ R.coord ∈
        (G.layerHorizontalImage (F.gradedRefiltrationLayer U) φ
          (fun d x hx => hφ d x (F.gradedRefiltrationLayer_le U d hx))
            (Finsupp.weight (fun _ => 1) α)).baseChange ℝ := by
  obtain ⟨E, P, R, hprod, hE, hR, hP⟩ := hfactor
  refine ⟨E, R, hE, hR, ?_⟩
  intro α
  let f := (G.projectedHorizontalSymbolCoefficient F φ hφ (fun _ : σ => 1) α).baseChange ℝ
  have hsum := congrArg (G.realProjectedHorizontalSymbolHom F φ hφ ht (fun _ : σ => 1) α) hprod
  rw [map_mul, map_mul] at hsum
  have hsum' := congrArg Multiplicative.toAdd hsum
  change f E.coord + f P.coord + f R.coord = f X.coord at hsum'
  have hres : f X.coord - f E.coord - f R.coord = f P.coord := by
    rw [← hsum']
    abel
  change f X.coord - f E.coord - f R.coord ∈ _
  rw [hres]
  exact G.real_projectedHorizontalSymbolCoefficient_mem F φ hφ b ω hF (fun _ => 1) U P.coord hP α

end Erdos3.DegreeRankLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealSparseFourProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

variable {ι : Type*} [Fintype ι]

theorem real_fourCoordinateKernel_mem_iff (S : Finset (Fin 4))
    (x : ℝ ⊗[ℚ] (Fin 4 → ι → ℚ)) :
    x ∈ (fourCoordinateKernel (V := ι → ℚ) S).baseChange ℝ ↔
      ∀ k ∈ S, ∀ i, DegreeRankLieFiltration.realFourCoordinateEquiv x ⟨k, i⟩ = 0 := by
  have hker : fourCoordinateKernel (V := ι → ℚ) S =
      ⨅ k : S, LinearMap.ker (LinearMap.proj (k : Fin 4) : (Fin 4 → ι → ℚ) →ₗ[ℚ] (ι → ℚ)) := by
    ext v
    constructor
    · intro hv
      apply (Submodule.mem_iInf _).mpr
      intro k
      exact (mem_fourCoordinateKernel S v).mp hv k k.property
    · intro hv
      apply (mem_fourCoordinateKernel S v).mpr
      intro k hk
      exact (Submodule.mem_iInf _).mp hv ⟨k, hk⟩
  rw [hker, real_baseChange_iInf]
  constructor
  · intro hx k hk i
    have hz := (Submodule.mem_iInf _).mp hx ⟨k, hk⟩
    rw [realification_ker] at hz
    have hzero : (LinearMap.proj k : (Fin 4 → ι → ℚ) →ₗ[ℚ] (ι → ℚ)).baseChange ℝ x = 0 := hz
    rw [← realCoordinate_projection]
    simpa only [map_zero, Pi.zero_apply] using
      congrFun (congrArg realRationalCoordinateEquiv hzero) i
  · intro hx
    apply (Submodule.mem_iInf _).mpr
    intro k
    rw [realification_ker]
    change (LinearMap.proj (k : Fin 4) : (Fin 4 → ι → ℚ) →ₗ[ℚ] (ι → ℚ)).baseChange ℝ x = 0
    apply realRationalCoordinateEquiv.injective
    funext i
    simpa only [map_zero, Pi.zero_apply, realCoordinate_projection] using hx k k.property i

theorem mem_realSparseFirstProjection_of_zero
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (S : Finset (Fin 4))
    (y : (Σ _ : Fin 4, ι) → ℝ) (hy : y ∈ realFourCoordinateSpan J)
    (hzero : ∀ k ∈ S, ∀ i, y ⟨k, i⟩ = 0) :
    (fun i => y ⟨0, i⟩) ∈ realRationalCoordinateSpan (fourSparseFirstProjection J S) := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hxK := (real_fourCoordinateKernel_mem_iff S x).mpr hzero
  have hxJK : x ∈ (J ⊓ fourCoordinateKernel S).baseChange ℝ := by
    rw [realification_inf]
    exact ⟨hx, hxK⟩
  have hproj : (LinearMap.proj (0 : Fin 4)).baseChange ℝ x ∈
      (fourSparseFirstProjection J S).baseChange ℝ := by
    change _ ∈ ((J ⊓ fourCoordinateKernel S).map (LinearMap.proj 0)).baseChange ℝ
    rw [realification_map]
    exact ⟨x, hxJK, rfl⟩
  have hmem : realRationalCoordinateEquiv ((LinearMap.proj (0 : Fin 4)).baseChange ℝ x) ∈
      realRationalCoordinateSpan (fourSparseFirstProjection J S) := ⟨_, hproj, rfl⟩
  have heq : realRationalCoordinateEquiv ((LinearMap.proj (0 : Fin 4)).baseChange ℝ x) =
      fun i => DegreeRankLieFiltration.realFourCoordinateEquiv x ⟨0, i⟩ := by
    funext i
    exact realCoordinate_projection x 0 i
  rwa [heq] at hmem

theorem realRationalCoordinateSpan_inf (U V : Submodule ℚ (ι → ℚ)) :
    realRationalCoordinateSpan (U ⊓ V) =
      realRationalCoordinateSpan U ⊓ realRationalCoordinateSpan V := by
  unfold realRationalCoordinateSpan
  rw [realification_inf]
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hv⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hv, rfl⟩⟩
  · rintro ⟨⟨x, hx, hxy⟩, ⟨z, hz, hzy⟩⟩
    have hxz : x = z := realRationalCoordinateEquiv.injective (hxy.trans hzy.symm)
    exact ⟨x, ⟨hx, hxz.symm ▸ hz⟩, hxy⟩

theorem real_fourDependentProjection_eq (J : Submodule ℚ (Fin 4 → ι → ℚ)) :
    realRationalCoordinateSpan (fourDependentProjection J) =
      realRationalCoordinateSpan (fourSparseFirstProjection J {1, 2}) ⊓
        realRationalCoordinateSpan (fourSparseFirstProjection J {1, 3}) :=
  realRationalCoordinateSpan_inf _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SparseCoordinateCorrections
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem exists_sparse_coordinate_corrections
    {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (K : Finset (Fin 4))
    (v : κ → Fin 4 → ι → ℚ) (hv : Submodule.span ℚ (Set.range v) = J)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hvH : ∀ a k i, RationalHeightLE (v a k i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card (Σ _ : Fin 4, ι) : ℝ) ≤ p)
    (hK : (Fintype.card (Σ _ : K, ι) : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + 2) ^ 3 + (p + 2) ^ 36) ∧
      ∀ (α : σ →₀ ℕ), α ≠ 0 →
      ∀ (a b : (Σ _ : K, ι) → ℝ) (x : (Σ _ : Fin 4, ι) → ℝ),
        x ∈ realFourCoordinateSpan J →
        ‖a‖ ≤ Real.exp p / monomialScale T α → b ∈ realDenominatorGrid l →
        (∀ j : Σ _ : K, ι, x ⟨j.1, j.2⟩ = a j + b j) →
        ∃ e q : (Σ _ : Fin 4, ι) → ℝ,
          e ∈ realFourCoordinateSpan J ∧ q ∈ realFourCoordinateSpan J ∧
          (∀ j : Σ _ : K, ι, e ⟨j.1, j.2⟩ = a j) ∧
          (∀ j : Σ _ : K, ι, q ⟨j.1, j.2⟩ = b j) ∧
          ‖e‖ ≤ Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p) / monomialScale T α ∧
          q ∈ realDenominatorGrid m ∧
          x - e - q ∈ realFourCoordinateSpan J ∧
          (fun i => (x - e - q) ⟨0, i⟩) ∈
            realRationalCoordinateSpan (fourSparseFirstProjection J K) := by
  let A : Matrix (Σ _ : Fin 4, ι) κ ℚ := fun j a => v a j.1 j.2
  let ρ : (Σ _ : K, ι) → (Σ _ : Fin 4, ι) := fun j => ⟨j.1, j.2⟩
  have hspan : realFourCoordinateSpan J =
      LinearMap.range (Matrix.mulVecLin (fun i j => (A i j : ℝ))) := by
    ext x
    rw [← hv, realFourCoordinateSpan_span]
    exact real_column_span_mem_iff A x
  obtain ⟨S, m, hm, hmp, hsolve⟩ := exists_selected_image_corrections A ρ hH hl
    (fun i a => hvH a i.1 i.2) hp hι hK hκ hHp hlp T hT
  refine ⟨m, hm, hmp, ?_⟩
  intro α hα a b x hx ha hb hselect
  obtain ⟨he, hq, heq, hqq, hslow, hgrid, hrem, hzero⟩ :=
    hsolve α hα a b x (hspan ▸ hx) ha hb hselect
  refine ⟨_, _, hspan.symm ▸ he, hspan.symm ▸ hq, heq, hqq, hslow, hgrid,
    hspan.symm ▸ hrem, ?_⟩
  apply mem_realSparseFirstProjection_of_zero J K _ (hspan.symm ▸ hrem)
  intro k hk i
  exact hzero ⟨⟨k, hk⟩, i⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AnchoredSparseFamilies
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_anchored_sparse_corrections
    {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (K : Finset (Fin 4))
    (v : κ → Fin 4 → ι → ℚ) (hv : Submodule.span ℚ (Set.range v) = J)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hvH : ∀ a k i, RationalHeightLE (v a k i) H)
    {p : ℝ} (hp : 0 ≤ p)
    (hι : (Fintype.card (Σ _ : Fin 4, ι) : ℝ) ≤ p)
    (hK : (Fintype.card (Σ _ : K, ι) : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) ∧
      l ∣ m ∧ ∀ (α : σ →₀ ℕ), α ≠ 0 →
      ∀ (u u₀ E E₀ Q Q₀ : (Σ _ : Fin 4, ι) → ℝ),
        u - E - Q ∈ realFourCoordinateSpan J →
        u₀ - E₀ - Q₀ ∈ realFourCoordinateSpan J →
        (∀ j : Σ _ : K, ι, u ⟨j.1, j.2⟩ = u₀ ⟨j.1, j.2⟩) →
        ‖E - E₀‖ ≤ Real.exp p / monomialScale T α →
        Q ∈ realDenominatorGrid l → Q₀ ∈ realDenominatorGrid l →
        ∃ e q : (Σ _ : Fin 4, ι) → ℝ,
          ‖e‖ ≤ (Real.exp p + Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p)) /
            monomialScale T α ∧
          q ∈ realDenominatorGrid m ∧
          (fun i => (u - u₀ - e - q) ⟨0, i⟩) ∈
            realRationalCoordinateSpan (fourSparseFirstProjection J K) := by
  obtain ⟨m, hm, hmp, hsolve⟩ := exists_sparse_coordinate_corrections J K v hv hH hl hvH
    hp hι hK hκ hHp hlp T hT
  refine ⟨l * m, Nat.mul_pos hl hm, ?_, dvd_mul_right l m, ?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hlp hmp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
  · intro α hα u u₀ E E₀ Q Q₀ hu hu₀ hanchor hE hQ hQ₀
    let ρ : (Σ _ : K, ι) → (Σ _ : Fin 4, ι) := fun j => ⟨j.1, j.2⟩
    let x := (u - E - Q) - (u₀ - E₀ - Q₀)
    let a := (E₀ - E) ∘ ρ
    let b := (Q₀ - Q) ∘ ρ
    have hx : x ∈ realFourCoordinateSpan J := Submodule.sub_mem _ hu hu₀
    have ha : ‖a‖ ≤ Real.exp p / monomialScale T α := by
      apply (pi_norm_restriction_le (E₀ - E) ρ).trans
      simpa only [norm_sub_rev] using hE
    have hb : b ∈ realDenominatorGrid l :=
      realDenominatorGrid_comp l _ (realDenominatorGrid_sub l Q₀ Q hQ₀ hQ) ρ
    have hselect (j : Σ _ : K, ι) : x ⟨j.1, j.2⟩ = a j + b j := by
      change (u ⟨j.1, j.2⟩ - E ⟨j.1, j.2⟩ - Q ⟨j.1, j.2⟩) -
        (u₀ ⟨j.1, j.2⟩ - E₀ ⟨j.1, j.2⟩ - Q₀ ⟨j.1, j.2⟩) =
        (E₀ ⟨j.1, j.2⟩ - E ⟨j.1, j.2⟩) + (Q₀ ⟨j.1, j.2⟩ - Q ⟨j.1, j.2⟩)
      rw [hanchor j]
      ring
    obtain ⟨e, q, _, _, _, _, he, hq, _, hrem⟩ := hsolve α hα a b x hx ha hb hselect
    refine ⟨E - E₀ + e, Q - Q₀ + q, ?_, ?_, ?_⟩
    · calc
        ‖E - E₀ + e‖ ≤ ‖E - E₀‖ + ‖e‖ := norm_add_le _ _
        _ ≤ Real.exp p / monomialScale T α +
            Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p) / monomialScale T α :=
          add_le_add hE he
        _ = _ := (add_div _ _ _).symm
    · simpa only [sub_neg_eq_add] using realDenominatorGrid_sub_product l m
        (Q - Q₀) (-q) (realDenominatorGrid_sub l Q Q₀ hQ hQ₀) (realDenominatorGrid_neg m hq)
    · have heq : u - u₀ - (E - E₀ + e) - (Q - Q₀ + q) = x - e - q := by
        funext j
        change u j - u₀ j - (E j - E₀ j + e j) - (Q j - Q₀ j + q j) =
          ((u j - E j - Q j) - (u₀ j - E₀ j - Q₀ j)) - e j - q j
        ring
      simpa only [heq] using hrem

end Erdos3

end

section

namespace Erdos3

theorem exists_anchored_sparse_family
    {ι κ σ η : Type*} [Fintype ι] [Fintype κ]
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (K : Finset (Fin 4))
    (v : κ → Fin 4 → ι → ℚ) (hv : Submodule.span ℚ (Set.range v) = J)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l) (hvH : ∀ a k i, RationalHeightLE (v a k i) H)
    {p : ℝ} (hp : 0 ≤ p) (hfour : (Fintype.card (Σ _ : Fin 4, ι) : ℝ) ≤ p)
    (hK : (Fintype.card (Σ _ : K, ι) : ℝ) ≤ p) (hcols : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) ∧
      l ∣ m ∧ ∀ (α : σ →₀ ℕ), α ≠ 0 →
      ∀ (u : η → (Σ _ : Fin 4, ι) → ℝ) (β : η → ι → ℝ) (a₀ : η) (M : ℝ),
        2 * M ≤ Real.exp p →
        (∀ a i, u a ⟨0, i⟩ = β a i) →
        (∀ a (j : Σ _ : K, ι), u a ⟨j.1, j.2⟩ = u a₀ ⟨j.1, j.2⟩) →
        (∀ a, ∃ E Q : (Σ _ : Fin 4, ι) → ℝ,
          ‖E‖ ≤ M / monomialScale T α ∧ Q ∈ realDenominatorGrid l ∧
          u a - E - Q ∈ realFourCoordinateSpan J) →
        ∀ a, ∃ e q : ι → ℝ,
          ‖e‖ ≤ (Real.exp p + Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p)) /
            monomialScale T α ∧ q ∈ realDenominatorGrid m ∧
          β a - β a₀ - e - q ∈ realRationalCoordinateSpan (fourSparseFirstProjection J K) := by
  obtain ⟨m, hm, hmp, hlm, hsolve⟩ := exists_anchored_sparse_corrections J K v hv hH hl hvH
    hp hfour hK hcols hHp hlp T hT
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro α hα u β a₀ M hM hfirst hanchor hcorrect a
  obtain ⟨E₀, Q₀, hE₀, hQ₀, hu₀⟩ := hcorrect a₀
  obtain ⟨E, Q, hE, hQ, hu⟩ := hcorrect a
  have hscale : 0 < monomialScale T α :=
    monomialScale_pos T (fun i => (Real.exp_pos _).trans_le (hT i)) α
  have hdiff : ‖E - E₀‖ ≤ Real.exp p / monomialScale T α := by
    calc
      ‖E - E₀‖ ≤ ‖E‖ + ‖E₀‖ := norm_sub_le _ _
      _ ≤ M / monomialScale T α + M / monomialScale T α := add_le_add hE hE₀
      _ = (2 * M) / monomialScale T α := by ring
      _ ≤ Real.exp p / monomialScale T α := div_le_div_of_nonneg_right hM hscale.le
  obtain ⟨e, q, he, hq, hrem⟩ :=
    hsolve α hα (u a) (u a₀) E E₀ Q Q₀ hu hu₀ (hanchor a) hdiff hQ hQ₀
  refine ⟨(fun i => e ⟨0, i⟩), (fun i => q ⟨0, i⟩),
    (pi_norm_restriction_le e (fun i => ⟨0, i⟩)).trans he,
    realDenominatorGrid_comp m q hq (fun i => ⟨0, i⟩), ?_⟩
  have heq : (fun i => (u a - u a₀ - e - q) ⟨0, i⟩) =
      β a - β a₀ - (fun i => e ⟨0, i⟩) - (fun i => q ⟨0, i⟩) := by
    funext i
    simp only [Pi.sub_apply, hfirst]
  rwa [heq] at hrem

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.DependentCoordinateCorrections
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_coordinate_intersection_corrections
    {ι κ ν σ : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (U V : Submodule ℚ (ι → ℚ)) (v : κ → ι → ℚ) (w : ν → ι → ℚ)
    (hv : Submodule.span ℚ (Set.range v) = U) (hw : Submodule.span ℚ (Set.range w) = V)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l)
    (hvH : ∀ a i, RationalHeightLE (v a i) H) (hwH : ∀ a i, RationalHeightLE (w a i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ ν) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ) (hT : ∀ i, Real.exp (separationBudget p) ≤ T i) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (p + ((p + 2) ^ 3 + (p + 2) ^ 36)) ∧
      l ∣ m ∧ ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (β e₁ e₂ q₁ q₂ : ι → ℝ),
        β - e₁ - q₁ ∈ realRationalCoordinateSpan U →
        β - e₂ - q₂ ∈ realRationalCoordinateSpan V →
        ‖e₁‖ ≤ Real.exp p / monomialScale T α →
        ‖e₂ - e₁‖ ≤ Real.exp p / monomialScale T α →
        q₁ ∈ realDenominatorGrid l → q₂ ∈ realDenominatorGrid l →
        ∃ e q : ι → ℝ,
          ‖e‖ ≤ (Real.exp p + Real.exp ((p + 2) ^ 3 + (p + 2) ^ 18 + p)) /
            monomialScale T α ∧ q ∈ realDenominatorGrid m ∧
          β - e - q ∈ realRationalCoordinateSpan (U ⊓ V) := by
  simpa only [realRationalCoordinateSpan_inf, realRationalCoordinateSpan_eq_image U v hv,
    realRationalCoordinateSpan_eq_image V w hw] using
    exists_common_intersection_corrections (fun i a => v a i) (fun i a => w a i)
      hH hl (fun i a => hvH a i) (fun i a => hwH a i) hp hι hcols hHp hlp T hT

end Erdos3

end

section

namespace Erdos3

theorem exists_dependent_coordinate_corrections
    {ι κ σ : Type*} [Fintype ι] [Fintype κ]
    (J : Submodule ℚ (Fin 4 → ι → ℚ)) (v : κ → Fin 4 → ι → ℚ)
    (hv : Submodule.span ℚ (Set.range v) = J)
    {H l : ℕ} (hH : 1 ≤ H) (hl : 0 < l) (hvH : ∀ a k i, RationalHeightLE (v a k i) H)
    {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι : ℝ) ≤ p)
    (h₁₂ : (Fintype.card (Σ _ : ({1, 2} : Finset (Fin 4)), ι) : ℝ) ≤ p)
    (h₁₃ : (Fintype.card (Σ _ : ({1, 3} : Finset (Fin 4)), ι) : ℝ) ≤ p)
    (hcols : (Fintype.card (κ ⊕ κ) : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (T : σ → ℝ)
    (hT : ∀ i, Real.exp (separationBudget (p + sparseGeneratorBudget p)) ≤ T i) :
    let P := p + sparseGeneratorBudget p
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp (P + ((P + 2) ^ 3 + (P + 2) ^ 36)) ∧
      l ∣ m ∧ ∀ (α : σ →₀ ℕ), α ≠ 0 → ∀ (β e₁ e₂ q₁ q₂ : ι → ℝ),
        β - e₁ - q₁ ∈ realRationalCoordinateSpan (fourSparseFirstProjection J {1, 2}) →
        β - e₂ - q₂ ∈ realRationalCoordinateSpan (fourSparseFirstProjection J {1, 3}) →
        ‖e₁‖ ≤ Real.exp P / monomialScale T α →
        ‖e₂ - e₁‖ ≤ Real.exp P / monomialScale T α →
        q₁ ∈ realDenominatorGrid l → q₂ ∈ realDenominatorGrid l →
        ∃ e q : ι → ℝ,
          ‖e‖ ≤ (Real.exp P + Real.exp ((P + 2) ^ 3 + (P + 2) ^ 18 + P)) /
            monomialScale T α ∧ q ∈ realDenominatorGrid m ∧
          β - e - q ∈ realRationalCoordinateSpan (fourDependentProjection J) := by
  intro P
  have hκ : (Fintype.card κ : ℝ) ≤ p := by
    rw [Fintype.card_sum, Nat.cast_add] at hcols
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  have hpP : p ≤ P := le_add_of_nonneg_right (sparseGeneratorBudget_nonneg hp)
  have hP : 0 ≤ P := hp.trans hpP
  obtain ⟨M₁, hM₁, hM₁p, w₁, hw₁, hw₁H⟩ :=
    exists_sparse_generators_exp_height J {1, 2} v hv hH hvH hp h₁₂ hκ hHp
  obtain ⟨M₂, hM₂, hM₂p, w₂, hw₂, hw₂H⟩ :=
    exists_sparse_generators_exp_height J {1, 3} v hv hH hvH hp h₁₃ hκ hHp
  have hMP : ((max M₁ M₂ : ℕ) : ℝ) ≤ Real.exp P := by
    rw [Nat.cast_max]
    apply (max_le hM₁p hM₂p).trans
    apply Real.exp_le_exp.mpr
    exact le_add_of_nonneg_left hp
  exact exists_coordinate_intersection_corrections
    (fourSparseFirstProjection J {1, 2}) (fourSparseFirstProjection J {1, 3})
    w₁ w₂ hw₁ hw₂ (hM₁.trans (le_max_left _ _)) hl
    (fun a i => (hw₁H a i).mono (le_max_left _ _))
    (fun a i => (hw₂H a i).mono (le_max_right _ _))
    hP (hι.trans hpP) (hcols.trans hpP) hMP
    (hlp.trans (Real.exp_le_exp.mpr hpP)) T hT

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerPeriodPivot
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem integerPeriod_exists_pivot {O J : Type*} [Fintype O] [DecidableEq O] [Fintype J]
    (A : Matrix O J ℤ) {a : ℤ} (ha : a ≠ 0)
    (hperiod : integerScalarLattice O a ≤ A.mulVecLin.range) :
    ∃ s : O ↪ J, (A.submatrix id s).det ≠ 0 := by
  classical
  have hcol (i : O) : ∃ v : J → ℤ, A *ᵥ v = a • Pi.single i 1 :=
    hperiod ((integerScalarLattice_mem a _).mpr ⟨Pi.single i 1, rfl⟩)
  choose v hv using hcol
  let B : Matrix J O ℤ := fun j i => v i j
  have hAB : A * B = a • (1 : Matrix O O ℤ) := by
    ext i k
    change (A *ᵥ v k) i = (a • (1 : Matrix O O ℤ)) i k
    simpa only [Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.one_apply,
      Pi.single_apply, eq_comm] using congrFun (hv k) i
  have hdet : (A * B).det ≠ 0 := by
    rw [hAB, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ ha
  rw [rectangular_det_expansion] at hdet
  obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hminor : (A.submatrix id s).det ≠ 0 := left_ne_zero_of_mul hs
  refine ⟨⟨s, ?_⟩, hminor⟩
  intro i j hij
  by_contra hne
  apply hminor
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp only [Matrix.submatrix_apply, hij])

theorem boundedCoefficientJetMatrix_exists_pivot {α K O : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] [Fintype O] [DecidableEq O]
    (root : K → ℤ) (A : Matrix α K ℤ) {a : ℤ} (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ A.mulVecLin.range)
    (h : ℕ) (rows : O → Finset α) (hinj : Function.Injective rows)
    (hdegree : ∀ o, (rows o).card ≤ h) :
    ∃ s : O ↪ VectorPolynomial.BoundedCoefficientExponent K h,
      ((boundedCoefficientJetMatrix root A h rows).submatrix id s).det ≠ 0 :=
  integerPeriod_exists_pivot (boundedCoefficientJetMatrix root A h rows) (pow_ne_zero _ ha)
    (boundedCoefficientJetMatrix_period root A a hperiod h rows hinj hdegree)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointPrincipalCoefficientComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem principalCoefficientImage_family {Z K D α I J N : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (A : Matrix I J ℤ) (s : I ↪ J) (hA : (A.submatrix id s).det ≠ 0)
    (S : J → ℝ) (hS : ∀ j, 0 < S j) {H ℓ C U G : ℝ} (hH : 0 < H) (hℓ : 0 < ℓ)
    (hC0 : 0 ≤ C) (hU0 : 0 ≤ U) (hG0 : 0 ≤ G)
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ JointBlockParameter B h α)
    (zi : Z → ℤ) (zr : Z → ℝ) (T : K → ℝ) (hT : ∀ k, 0 < T k)
    (rows : I → Finset α) (degree : ℕ)
    (c w : J ⊕ N → ℝ) (hw : ∀ j, 0 < w j) {δ : ℝ≥0} (hδ : 0 < δ)
    (hwidth : ∀ j, (δ : ℝ) ≤ w j) (R : ℝ≥0) (hsupport : ∀ j, |c j|+w j ≤ R)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : ℕ) (hm : 0 < m) (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (hn : ∀ (y : PrincipalIntegerTuples B h α L) k a,
      ((Sum.elim zi (principalTupleIntegers y) (input k a) : ℤ) : ℝ)/T k =
        Sum.elim zr (principalTupleNormalized L y) (input k a))
    (ctrl : ∀ y, (principalResidueWeights B h L hL m hm r hsize).weight y ≠ 0 →
      CoefficientFiberControl
        (Matrix.fromCols A (integerMappedJetMatrix e input zi rows (principalTupleIntegers y)))
        (s.trans Function.Embedding.inl) (Sum.elim S (fun n => H/monomialScale T (e n)))
        H ℓ degree C U G)
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range)
    (ref : JointBlockParameter B h α → ℤ) (href : integerResidueMap _ m ref = principalTupleResidues r)
    {b t ε : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (hε : 0 < ε)
    (hG : G ≤ Real.exp b) (hU : U ≤ Real.exp b) (hC : C ≤ Real.exp b) (hR : (R : ℝ) ≤ Real.exp b)
    (hi : (δ : ℝ)⁻¹ ≤ Real.exp t)
    (hlarge : coefficientReplacementScale (J := J ⊕ N) (s.trans Function.Embedding.inl) b t ε ℓ degree ≤ H) :
    let E := normalizedPivotEquiv (A.submatrix id s) hA (fun i => S (s i)) (fun _ => H)
      (fun i => hS (s i)) (fun _ => hH)
    let F := matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns A s) (fun j => S j.val) (fun _ => H))
    let mask := coefficientResidueMultiplier A (integerResidueMatrix (integerMappedJetMatrix e input zi rows ref) m)
    ∃ hZ : 0 < coefficientWeightSum (affineProductProfile c w)
        (Sum.elim S (fun n => H/monomialScale T (e n))),
      (∀ v, 0 ≤ mask v ∧ mask v ≤ G) ∧
      ∀ y, (principalResidueWeights B h L hL m hm r hsize).weight y ≠ 0 → ∀ v,
        |H^Fintype.card I *
          (coefficientImagePMF
            (Matrix.fromCols A (integerMappedJetMatrix e input zi rows (principalTupleIntegers y)))
            (affineProductProfile c w) (affineProductProfile_nonneg c w hw)
            (Sum.elim S (fun n => H/monomialScale T (e n)))
            (Sum.rec hS (fun n => div_pos hH (monomialScale_pos T hT (e n))))
            (affineProductProfile_zero_outside c w hw R.coe_nonneg hsupport) hZ v).toReal -
          mask v * affineSelectedJetDensity s E F e input zr rows c w (principalTupleNormalized L y)
            (fun i => (v i : ℝ)/H)| ≤ ε := by
  dsimp only
  obtain ⟨hZ, hmask, herr⟩ := affineCoefficientImage_residue_family
    (principalResidueWeights B h L hL m hm r hsize) A s hA
    (fun y => integerMappedJetMatrix e input zi rows (principalTupleIntegers y))
    S (fun n => H/monomialScale T (e n)) hS (fun n => div_pos hH (monomialScale_pos T hT (e n)))
    degree ctrl hℓ hH hC0 hU0 hG0 c w hw hδ hwidth R hsupport hb ht hε hG hU hC hR hi hlarge
    m (integerResidueMatrix (integerMappedJetMatrix e input zi rows ref) m) hperiod
    (principalResidueWeights_matrix B h L hL m hm r hsize e input zi rows ref href)
  refine ⟨hZ, hmask, fun y hy v => ?_⟩
  have he := herr y hy v
  have hid := kernelCoefficientDensity_eq_jet A s hA S hS hH e input zr rows
    (principalTupleNormalized L y) (integerMappedCubeTuple input zi (principalTupleIntegers y)) T
    (integerMappedCubeTuple_normalized input zi (principalTupleIntegers y) zr
      (principalTupleNormalized L y) T (hn y)) c w
  simpa only [integerMappedJetMatrix, hid] using he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem jointPrincipalCoefficientImage_comparison {Q Z K D α : Type*}
    [Fintype Q] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {I J N : Q → Type*} [∀ q, Fintype (I q)] [∀ q, DecidableEq (I q)]
    [∀ q, Fintype (J q)] [∀ q, DecidableEq (J q)] [∀ q, Fintype (N q)] [∀ q, DecidableEq (N q)]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (A : ∀ q, Matrix (I q) (J q) ℤ) (s : ∀ q, I q ↪ J q)
    (hA : ∀ q, ((A q).submatrix id (s q)).det ≠ 0)
    (S : ∀ q, J q → ℝ) (hS : ∀ q j, 0 < S q j) (H ℓ C U : Q → ℝ) (G : ℝ)
    (hH : ∀ q, 0 < H q) (hℓ : ∀ q, 0 < ℓ q) (hC0 : ∀ q, 0 ≤ C q) (hU0 : ∀ q, 0 ≤ U q) (hG0 : 0 ≤ G)
    (e : ∀ q, N q → K →₀ ℕ) (input : K → Option α → Z ⊕ JointBlockParameter B h α)
    (zi : Z → ℤ) (zr : Z → ℝ) (hz : ∀ j, |zr j| ≤ 1) (T : K → ℝ) (hT : ∀ k, 0 < T k)
    (rows : ∀ q, I q → Finset α) (degree : Q → ℕ)
    (hd : ∀ q n, (e q n).sum (fun _ k => k) ≤ degree q)
    (c w : ∀ q, J q ⊕ N q → ℝ) (hw : ∀ q j, 0 < w q j) (δ R : Q → ℝ≥0)
    (hδ : ∀ q, 0 < δ q) (hwidth : ∀ q j, (δ q : ℝ) ≤ w q j)
    (hsupport : ∀ q j, |c q j|+w q j ≤ R q)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : ℕ) (hm : 0 < m) (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((m : ℝ)/L j) < volume.real (scalarCubeDomain α))
    (hn : ∀ (y : PrincipalIntegerTuples B h α L) k a,
      ((Sum.elim zi (principalTupleIntegers y) (input k a) : ℤ) : ℝ)/T k =
        Sum.elim zr (principalTupleNormalized L y) (input k a))
    (ctrl : ∀ q y, (principalResidueWeights B h L hL m hm r hsize).weight y ≠ 0 →
      CoefficientFiberControl
        (Matrix.fromCols (A q) (integerMappedJetMatrix (e q) input zi (rows q) (principalTupleIntegers y)))
        ((s q).trans Function.Embedding.inl) (Sum.elim (S q) (fun n => H q/monomialScale T (e q n)))
        (H q) (ℓ q) (degree q) (C q) (U q) G)
    (hperiod : ∀ q, integerScalarLattice (I q) (m : ℤ) ≤ (A q).mulVecLin.range)
    (ref : JointBlockParameter B h α → ℤ) (href : integerResidueMap _ m ref = principalTupleResidues r)
    (b t : Q → ℝ) {ε : ℝ} (hb : ∀ q, 0 ≤ b q) (ht : ∀ q, 0 ≤ t q) (hε : 0 < ε)
    (hG : ∀ q, G ≤ Real.exp (b q)) (hU : ∀ q, U q ≤ Real.exp (b q))
    (hC : ∀ q, C q ≤ Real.exp (b q)) (hR : ∀ q, (R q : ℝ) ≤ Real.exp (b q))
    (hi : ∀ q, (δ q : ℝ)⁻¹ ≤ Real.exp (t q))
    (hlarge : ∀ q, coefficientReplacementScale (J := J q ⊕ N q)
      ((s q).trans Function.Embedding.inl) (b q) (t q) ε (ℓ q) (degree q) ≤ H q)
    (Cap Lip : ℝ≥0) (hCap : 1 ≤ Cap) :
    let E := fun q => normalizedPivotEquiv ((A q).submatrix id (s q)) (hA q)
      (fun i => S q (s q i)) (fun _ => H q) (fun i => hS q (s q i)) (fun _ => hH q)
    let F := fun q => matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns (A q) (s q))
      (fun j => S q j.val) (fun _ => H q))
    let mask := fun q => coefficientResidueMultiplier (A q)
      (integerResidueMatrix (integerMappedJetMatrix (e q) input zi (rows q) ref) m)
    (∀ q, pivotKernelCap (UnselectedColumn (s q)) (E q) (R q) ((δ q)⁻¹^Fintype.card (J q)) ≤ Cap) →
    (∀ q, pivotKernelLip (UnselectedColumn (s q)) (E q) (R q) (affineProductProfileLip (J q) (δ q)) *
      (Fintype.card (N q) * polynomialBoxLip (Fintype.card (JointBlockParameter B h α)) (degree q)
        (normalizedJetMass α (degree q))) * R q ≤ Lip) →
    ∃ hZ : ∀ q, 0 < coefficientWeightSum (affineProductProfile (c q) (w q))
        (Sum.elim (S q) (fun n => H q/monomialScale T (e q n))), ∀ v : ∀ q, I q → ℤ,
      |(principalResidueWeights B h L hL m hm r hsize).mean
        (fun y => (∏ q, H q^Fintype.card (I q)) *
          (dependentProductPMF (fun q => coefficientImagePMF
            (Matrix.fromCols (A q) (integerMappedJetMatrix (e q) input zi (rows q) (principalTupleIntegers y)))
            (affineProductProfile (c q) (w q)) (affineProductProfile_nonneg (c q) (w q) (hw q))
            (Sum.elim (S q) (fun n => H q/monomialScale T (e q n)))
            (Sum.rec (hS q) (fun n => div_pos (hH q) (monomialScale_pos T hT (e q n))))
            (affineProductProfile_zero_outside (c q) (w q) (hw q) (R q).coe_nonneg (hsupport q)) (hZ q)) v).toReal) -
        (∏ q, mask q (v q)) *
          (∫ x, jointAffineJetDensity s E F e input zr rows c w x (fun q i => (v q i : ℝ)/H q)
            ∂jointBooleanSource h)| ≤
        Fintype.card Q*ε*(1+G*Cap+ε)^Fintype.card Q +
          G^Fintype.card Q*jointTupleQuadratureError (α := α) B h (Fintype.card Q) Cap Lip L m := by
  classical
  dsimp only
  intro hcap hlip
  have hfamily (q : Q) := principalCoefficientImage_family B h (A q) (s q) (hA q) (S q) (hS q)
    (hH q) (hℓ q) (hC0 q) (hU0 q) hG0 (e q) input zi zr T hT (rows q) (degree q)
    (c q) (w q) (hw q) (hδ q) (hwidth q) (R q) (hsupport q) L hL m hm r hsize hn (ctrl q)
    (hperiod q) ref href (hb q) (ht q) hε (hG q) (hU q) (hC q) (hR q) (hi q) (hlarge q)
  choose hZ hmask herr using hfamily
  refine ⟨hZ, fun v => ?_⟩
  let E := fun q => normalizedPivotEquiv ((A q).submatrix id (s q)) (hA q)
    (fun i => S q (s q i)) (fun _ => H q) (fun i => hS q (s q i)) (fun _ => hH q)
  let F := fun q => matrixSupCLM (normalizedIntegerColumns (remainingMatrixColumns (A q) (s q))
    (fun j => S q j.val) (fun _ => H q))
  have hreg (q : Q) (v : I q → ℤ) := affineSelectedJetDensity_bounds (s q) (E q) (F q) (e q)
    input zr hz (rows q) (hd q) (c q) (w q) (hw q) (hδ q) (fun j => hwidth q (.inl j))
    (R q) (hsupport q) (fun i => (v i : ℝ)/H q)
  apply jointCoefficient_principalTuple_comparison B h L hL m hm r hsize hsmall
    (fun y q => coefficientImagePMF
      (Matrix.fromCols (A q) (integerMappedJetMatrix (e q) input zi (rows q) (principalTupleIntegers y)))
      (affineProductProfile (c q) (w q)) (affineProductProfile_nonneg (c q) (w q) (hw q))
      (Sum.elim (S q) (fun n => H q/monomialScale T (e q n)))
      (Sum.rec (hS q) (fun n => div_pos (hH q) (monomialScale_pos T hT (e q n))))
      (affineProductProfile_zero_outside (c q) (w q) (hw q) (R q).coe_nonneg (hsupport q)) (hZ q))
    (fun q => H q^Fintype.card (I q))
    (fun q => coefficientResidueMultiplier (A q)
      (integerResidueMatrix (integerMappedJetMatrix (e q) input zi (rows q) ref) m))
    (fun x q v => affineSelectedJetDensity (s q) (E q) (F q) (e q) input zr (rows q) (c q) (w q)
      x (fun i => (v i : ℝ)/H q)) Cap Lip hCap hG0 hε.le
  · intro x q v
    exact ((hreg q v).1 x).trans (hcap q)
  · intro q v
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact ((hreg q v).2.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right (show (_ : ℝ) ≤ Lip from hlip q) dist_nonneg)
  · exact hmask
  · intro y hy q v
    exact herr q y hy v

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FixedPositiveCoefficientSource
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

noncomputable def fixedPositiveCoefficientSource (k : ℕ) : NormalizedScalarCubeSource Empty :=
  normalizedUniformCubeSource Empty (k + 1) (k + 1) (Nat.succ_pos k)
    (fun _ => k + 1) (fun _ => (k : ZMod (k + 1)))
    (fun _ => Nat.succ_pos k) (fun _ => le_rfl) (by simp)

@[simp] theorem fixedPositiveCoefficientSource_length (k : ℕ) :
    (fixedPositiveCoefficientSource k).length = k + 1 := rfl

@[simp] theorem fixedPositiveCoefficientSource_weightBound (k : ℕ) :
    (fixedPositiveCoefficientSource k).weightBound = 1 := rfl

@[simp] theorem fixedPositiveCoefficientSource_weightLipschitz (k : ℕ) :
    (fixedPositiveCoefficientSource k).weightLipschitz = 0 := rfl

theorem fixedPositiveCoefficientSource_residueSet (k : ℕ) :
    coefficientResidueSet (k + 1) (k + 1) (k : ZMod (k + 1)) = {(k : ℤ)} := by
  ext z
  simp only [coefficientResidueSet, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hz, he⟩
    have he' : (z : ZMod (k + 1)) = ((k : ℤ) : ZMod (k + 1)) := by
      simpa only [Int.cast_natCast] using he
    rw [ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt hz.1 hz.2,
      Int.emod_eq_of_lt (Int.natCast_nonneg k) (by omega)] at he'
    exact he'
  · rintro rfl
    exact ⟨⟨by omega, by omega⟩, by simp⟩

theorem fixedPositiveCoefficientSource_mean (k : ℕ) (f : ℤ → ℝ) :
    (fixedPositiveCoefficientSource k).source.mean (fun x => f (x none : ℤ)) = f k := by
  rw [NormalizedScalarCubeSource.source_coefficient_mean,
    NormalizedScalarCubeSource.coefficientWeights, FiniteProbabilityWeights.ofDensity_mean]
  change (𝔼 z : coefficientResidueSet (k + 1) (k + 1) (k : ZMod (k + 1)),
    (1 : ℝ) * f z.val) = f k
  rw [fixedPositiveCoefficientSource_residueSet]
  simp

theorem fixedPositiveCoefficientSource_complexMean (k : ℕ) (f : ℤ → ℂ) :
    (fixedPositiveCoefficientSource k).source.complexMean (fun x => f (x none : ℤ)) =
      f k := by
  apply Complex.ext
  · rw [FiniteProbabilityWeights.complexMean_re]
    exact fixedPositiveCoefficientSource_mean k (fun x => (f x).re)
  · rw [FiniteProbabilityWeights.complexMean_im]
    exact fixedPositiveCoefficientSource_mean k (fun x => (f x).im)

theorem fixedPositiveCoefficientSource_law (k : ℕ) :
    (fixedPositiveCoefficientSource k).source.toPMF.map (fun x => (x none : ℤ)) =
      PMF.pure (k : ℤ) := by
  ext z
  apply ENNReal.ofReal_toReal (PMF.apply_ne_top _ _) |>.symm.trans
  apply Eq.trans _ (ENNReal.ofReal_toReal (PMF.apply_ne_top _ _))
  congr 1
  rw [FiniteProbabilityWeights.toPMF_map_toReal,
    fixedPositiveCoefficientSource_mean k
      (fun a => @ite ℝ (a = z) (Classical.propDecidable _) 1 0)]
  by_cases h : (k : ℤ) = z
  · simp [h]
  · simp [h, Ne.symm h, PMF.pure_apply]

theorem fixedPositiveCoefficientSource_support (k : ℕ)
    (x : IntegerScalarCubeBox Empty (fixedPositiveCoefficientSource k).length)
    (hx : (fixedPositiveCoefficientSource k).source.weight x ≠ 0) :
    (x none : ℤ) = k := by
  have hx' : x ∈ (fixedPositiveCoefficientSource k).source.toPMF.support := by
    change ENNReal.ofReal ((fixedPositiveCoefficientSource k).source.weight x) ≠ 0
    exact ENNReal.ofReal_ne_zero_iff.mpr
      (lt_of_le_of_ne ((fixedPositiveCoefficientSource k).source.nonneg x) (Ne.symm hx))
  have hy : (x none : ℤ) ∈
      ((fixedPositiveCoefficientSource k).source.toPMF.map (fun y => (y none : ℤ))).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx', rfl⟩
  rw [fixedPositiveCoefficientSource_law] at hy
  simpa using hy

theorem fixedPositiveCoefficientSource_positive (k : ℕ) (hk : 0 < k)
    (x : IntegerScalarCubeBox Empty (fixedPositiveCoefficientSource k).length)
    (hx : (fixedPositiveCoefficientSource k).source.weight x ≠ 0) :
    ((fixedPositiveCoefficientSource k).length : ℝ) / 4 ≤ (x none : ℝ) := by
  have he := fixedPositiveCoefficientSource_support k x hx
  have heR : (x none : ℝ) = (k : ℝ) := by exact_mod_cast he
  rw [heR, fixedPositiveCoefficientSource_length]
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  linarith

theorem fixedPositiveCoefficientSource_primitive (k : ℕ) (A : ℝ≥0) :
    ScalarCubePrimitiveBudget (fixedPositiveCoefficientSource k) A
      (scalarCubePrimitiveEnvelope Empty A 1 0 (k + 1)) :=
  scalarCubePrimitiveBudget_of_raw_bounds _ A 1 0 (k + 1) le_rfl le_rfl le_rfl

theorem fixedPositiveCoefficientSource_primitive_of_le {k K : ℕ} (hk : k ≤ K)
    (A : ℝ≥0) :
    ScalarCubePrimitiveBudget (fixedPositiveCoefficientSource k) A
      (scalarCubePrimitiveEnvelope Empty A 1 0 (K + 1)) :=
  scalarCubePrimitiveBudget_of_raw_bounds _ A 1 0 (K + 1)
    (Nat.add_le_add_right hk 1) le_rfl le_rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientJetHaar
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

theorem coefficientBooleanJetTorusMap_measurePreserving {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (O j)] [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [∀ j, MeasurableSpace (SubspaceArrayTorus (O j) (U j))]
    [∀ j, BorelSpace (SubspaceArrayTorus (O j) (U j))]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (rows : ∀ j, O j → Finset α) (hinj : ∀ j, Function.Injective (rows j))
    (hdegree : ∀ j o, (rows j o).card ≤ j.val + 1)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (SubspaceArrayTorus (O j) (U j)))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)] :
    MeasurePreserving (coefficientBooleanJetTorusMap U root D rows) μ (Measure.pi ν) := by
  have hc := coefficientBooleanJetTorusMap_continuous U root D rows
  have hs := coefficientBooleanJetTorusMap_surjective U root D a ha hperiod rows hinj hdegree
  let _ : CompactSpace (BooleanJetTorus O U) := by
    have h := isCompact_univ.image hc
    rw [Set.image_univ, Set.range_eq_univ.mpr hs] at h
    exact ⟨h⟩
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
  exact AddMonoidHom.measurePreserving hc hs (by simp)

theorem coefficientSiteImage_booleanJet_haar {α K : Type*}
    [Fintype α] [DecidableEq α] [Fintype K] {m : ℕ} {O J : Fin m → Type*}
    [∀ j, Fintype (O j)] [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [CompactSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]
    [MeasurableSpace (SiteTorus (Finset α) U)] [BorelSpace (SiteTorus (Finset α) U)]
    [∀ j, MeasurableSpace (SubspaceArrayTorus (O j) (U j))]
    [∀ j, BorelSpace (SubspaceArrayTorus (O j) (U j))]
    (root : K → ℤ) (D : Matrix α K ℤ) (a : ℤ) (ha : a ≠ 0)
    (hperiod : integerScalarLattice α a ≤ D.mulVecLin.range)
    (rows : ∀ j, O j → Finset α) (hinj : ∀ j, Function.Injective (rows j))
    (hdegree : ∀ j o, (rows j o).card ≤ j.val + 1)
    (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (SubspaceArrayTorus (O j) (U j)))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)] :
    let E := coefficientSiteTorusMap U (integerAffineCube root D)
    (μ.map (Set.rangeFactorization E)).map
      (fun y : Set.range E => siteBooleanJetTorusMap U rows y.val) = Measure.pi ν := by
  intro E
  have hc := (siteBooleanJetTorusMap_continuous U rows).comp
    (continuous_subtype_val : Continuous (Subtype.val : Set.range E → SiteTorus (Finset α) U))
  have hπ : Measurable (Set.rangeFactorization E) :=
    (coefficientSiteTorusMap_continuous U (integerAffineCube root D)).rangeFactorization.measurable
  have hκ : Measurable (fun y : Set.range E => siteBooleanJetTorusMap U rows y.val) := hc.measurable
  exact (Measure.map_map hκ hπ).trans
    (coefficientBooleanJetTorusMap_measurePreserving U root D a ha hperiod rows hinj hdegree μ ν).map_eq

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteFiberPMF
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped Classical

theorem toPMF_fiberLaw {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (f : X → Y) :
    (p.fiberLaw f).toPMF = p.toPMF.map f := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((p.fiberLaw f).toPMF.apply_ne_top y)
    ((p.toPMF.map f).apply_ne_top y)).mp
  rw [toPMF_toReal, toPMF_map_toReal]
  rfl

theorem toPMF_map_congr_on_support {X Y : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (f g : X → Y)
    (h : ∀ x, p.weight x ≠ 0 → f x = g x) : p.toPMF.map f = p.toPMF.map g := by
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' ((p.toPMF.map f).apply_ne_top y)
    ((p.toPMF.map g).apply_ne_top y)).mp
  rw [toPMF_map_toReal, toPMF_map_toReal]
  apply p.mean_congr_on_support
  intro x hx
  rw [h x hx]

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerOrbitTranslation
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

@[simp] theorem integerOrbitPoint_translate
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (c n : ℤ) :
    D.integerOrbitPoint (g.translate (fun _ => Nat.zero_lt_one) (fun _ => c)) n =
      D.integerOrbitPoint g (n + c) := by
  unfold integerOrbitPoint
  rw [NilpotentLieFiltration.polynomialOrbitEval_translate]
  rfl

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CyclicProductBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def cyclicProductInputBudget (p : ℝ) : ℝ := productNiltestBudget p + 3 * p + 17

def cyclicProductVolumeBudget (p : ℝ) : ℝ := p ^ 2 + 3 * p + 16

def cyclicProductCutoffBudget (s c : ℕ) (p : ℝ) : ℝ :=
  ((s + 3) ^ (s + 3) : ℕ) + (s + 3 : ℕ) * cyclicProductVolumeBudget p +
    (2 ^ (s + 2) : ℕ) * (cyclicProductInputBudget p + c) ^ c

def cyclicProductDetectionBudget (s c : ℕ) (p : ℝ) : ℝ :=
  (2 ^ (s + 2) + 1 : ℕ) * (cyclicProductCutoffBudget s c p + 1) + 4

theorem cyclicProductInputBudget_bounds {p : ℝ} (hp : 0 ≤ p) :
    1 ≤ cyclicProductInputBudget p ∧ productNiltestBudget p ≤ cyclicProductInputBudget p ∧
      3 * p + 16 ≤ cyclicProductInputBudget p := by
  have hn : 0 ≤ productNiltestBudget p := (sq_nonneg (p + 2)).trans (productNiltestBudget_geometry hp)
  unfold cyclicProductInputBudget
  constructor
  · linarith
  constructor <;> linarith

theorem cyclicProductCutoffBudget_nonneg (s c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ cyclicProductCutoffBudget s c p := by
  have hq := (cyclicProductInputBudget_bounds hp).1
  unfold cyclicProductCutoffBudget cyclicProductVolumeBudget
  positivity

theorem cyclic_product_retained_correlation (m : ℕ) {p : ℝ} (hm : (m : ℝ) ≤ p) :
    Real.exp (-(3 * p + 16)) ≤ Real.exp (-p) / (2 * ((m : ℝ) + 8)) := by
  have hd : 2 * ((m : ℝ) + 8) ≤ Real.exp (2 * p + 16) := by
    linarith [Real.add_one_le_exp (2 * p + 16)]
  calc
    _ = Real.exp (-p) / Real.exp (2 * p + 16) := by rw [← Real.exp_sub]; congr 1; ring
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hd

theorem cyclic_product_retained_volume (m : ℕ) {p : ℝ} (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p) :
    Real.exp (-cyclicProductVolumeBudget p) ≤
      Real.exp (-p) / (2 * ((m : ℝ) + 8) * Real.exp ((m : ℝ) * p)) := by
  have hd : 2 * ((m : ℝ) + 8) ≤ Real.exp (2 * p + 16) := by
    linarith [Real.add_one_le_exp (2 * p + 16)]
  have he : Real.exp ((m : ℝ) * p) ≤ Real.exp (p ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hden : 2 * ((m : ℝ) + 8) * Real.exp ((m : ℝ) * p) ≤
      Real.exp (2 * p + 16 + p ^ 2) := by
    rw [Real.exp_add]
    exact mul_le_mul hd he (Real.exp_nonneg _) (Real.exp_nonneg _)
  calc
    _ = Real.exp (-p) / Real.exp (2 * p + 16 + p ^ 2) := by
      rw [← Real.exp_sub]
      congr 1
      unfold cyclicProductVolumeBudget
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden

theorem cyclic_product_cutoff_exponential (s c : ℕ) (p : ℝ) :
    Real.exp (-cyclicProductCutoffBudget s c p) ≤
      ((1 : ℝ) / ((s : ℝ) + 3) ^ (s + 3)) *
        Real.exp (-cyclicProductVolumeBudget p) ^ (s + 3) *
        Real.exp (-((cyclicProductInputBudget p + c) ^ c)) ^ (2 ^ (s + 2)) := by
  have hc : Real.exp (-(((s + 3) ^ (s + 3) : ℕ) : ℝ)) ≤
      (1 : ℝ) / ((s : ℝ) + 3) ^ (s + 3) := by
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, mul_one, pow_one] using
      exp_neg_nat_mul_le_inverse_pow ((s + 3) ^ (s + 3)) 1 (by positivity) (p := 1) (by norm_num)
  calc
    _ = Real.exp (-(((s + 3) ^ (s + 3) : ℕ) : ℝ)) *
        Real.exp (-cyclicProductVolumeBudget p) ^ (s + 3) *
        Real.exp (-((cyclicProductInputBudget p + c) ^ c)) ^ (2 ^ (s + 2)) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold cyclicProductCutoffBudget
      ring
    _ ≤ _ := by gcongr

theorem cyclic_product_transfer_exponential (s c : ℕ) (p : ℝ) :
    Real.exp (-cyclicProductDetectionBudget s c p) ≤
      (Real.exp (-cyclicProductCutoffBudget s c p) / 2) ^ (2 ^ (s + 2) + 1) / 4 := by
  have h4 : Real.exp (-(4 : ℝ)) ≤ 1 / 4 := by
    simpa only [Nat.cast_ofNat, mul_one, pow_one] using
      exp_neg_nat_mul_le_inverse_pow 4 1 (by norm_num) (p := 1) (by norm_num)
  calc
    _ = Real.exp (-cyclicProductCutoffBudget s c p - 1) ^ (2 ^ (s + 2) + 1) * Real.exp (-4) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      unfold cyclicProductDetectionBudget
      push_cast
      ring
    _ ≤ (Real.exp (-cyclicProductCutoffBudget s c p) / 2) ^ (2 ^ (s + 2) + 1) * (1 / 4) := by
      gcongr
      exact exp_sub_one_le_half_exp _
    _ = _ := by ring

theorem exists_cyclicProductDetectionBudget_bound (s c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → cyclicProductDetectionBudget s c p ≤ (p + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let B := (X + 2) ^ 2 + X + (X + (X ^ 2 + X + 3) ^ 2) + X ^ 2 + 4
  let Q := B + 3 * X + 17
  let V := X ^ 2 + 3 * X + 16
  let R := Polynomial.C ((s + 3) ^ (s + 3)) + Polynomial.C (s + 3) * V +
    Polynomial.C (2 ^ (s + 2)) * (Q + Polynomial.C c) ^ c
  let P := Polynomial.C (2 ^ (s + 2) + 1) * (R + 1) + 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, R, V, Q, B, X, Polynomial.eval₂_pow, cyclicProductDetectionBudget,
    cyclicProductCutoffBudget, cyclicProductInputBudget, cyclicProductVolumeBudget,
    productNiltestBudget, productObservableLipBudget] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.FixedListPowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def fixedListWorkingBudget (p b : ℝ) : ℝ := 10 * (p + b + 2)

theorem fixedListWorkingBudget_lower {p b : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) :
    2 ≤ fixedListWorkingBudget p b ∧ p ≤ fixedListWorkingBudget p b := by
  unfold fixedListWorkingBudget
  constructor <;> linarith

def fixedListComparisonBudget (B c : ℕ) (p : ℝ) : ℝ :=
  (fixedListWorkingBudget p ((p + 2) ^ B) + 2) ^ c

def fixedListRequiredBudget (B c : ℕ) (p : ℝ) : ℝ :=
  fixedListComparisonBudget B c p +
    productNiltestBudget (raisedNiltestBudget (fixedListComparisonBudget B c p))

noncomputable def fixedListBudgetPolynomial (B c : ℕ) : Polynomial ℕ :=
  let X := Polynomial.X
  let q := Polynomial.C 10 * (X + (X + 2) ^ B + 2)
  let R := (q + 2) ^ c
  let S := R + (R + 2) ^ 2 + 3
  R + ((S + 2) ^ 2 + S + (S + (S ^ 2 + S + 3) ^ 2) + S ^ 2 + 4)

theorem fixedListBudgetPolynomial_eval (B c : ℕ) (p : ℝ) :
    (fixedListBudgetPolynomial B c).eval₂ (Nat.castRingHom ℝ) p =
      fixedListRequiredBudget B c p := by
  simp [fixedListBudgetPolynomial, fixedListRequiredBudget, fixedListComparisonBudget,
    fixedListWorkingBudget, productNiltestBudget, productObservableLipBudget,
    raisedNiltestBudget, Polynomial.eval₂_pow]

theorem exists_fixedListBudget_power (B c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      fixedListComparisonBudget B c p ≤ (p + 2) ^ C ∧
      productNiltestBudget (raisedNiltestBudget (fixedListComparisonBudget B c p)) ≤
        (p + 2) ^ C := by
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget (fixedListBudgetPolynomial B c)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have hsum : fixedListRequiredBudget B c p ≤ (p + 2) ^ C := by
    simpa only [fixedListBudgetPolynomial_eval] using hbound p hp
  have hR : 0 ≤ fixedListComparisonBudget B c p := by
    unfold fixedListComparisonBudget fixedListWorkingBudget
    positivity
  have hprod : 0 ≤ productNiltestBudget (raisedNiltestBudget (fixedListComparisonBudget B c p)) := by
    unfold productNiltestBudget productObservableLipBudget raisedNiltestBudget
    positivity
  unfold fixedListRequiredBudget at hsum
  exact ⟨by linarith, by linarith⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CoefficientLatticeCompact
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module

theorem coefficientTorus_compact_of_lattice {K : Type*} [Fintype K] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    [∀ j, IsZLattice ℝ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))] :
    CompactSpace (CoefficientTorus (K := K) U) := by
  classical
  let Λ := fun j => latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))
  let : ∀ j, Module.Finite ℤ (Λ j) := fun j => ZLattice.module_finite ℝ (Λ j)
  let b := fun j => Module.Free.chooseBasis ℤ (Λ j)
  let e := fun j => (euclideanSubspaceArrayEquiv (U j)).toLinearEquiv.trans
    (LinearEquiv.piUnique ℝ (fun _ : Unit => U j))
  apply coefficientTorus_compact_of_basis U
    (fun j => ((b j).ofZLatticeBasis ℝ (Λ j)).map (e j))
  intro j i a
  have hi := (euclideanSubspaceArrayEquiv_mem_lattice (U j)
    ((b j i : Λ j) : euclideanSubspace (U j))).mpr (b j i).property
  simpa only [Basis.map_apply, Basis.ofZLatticeBasis_apply, e,
    LinearEquiv.trans_apply, LinearEquiv.piUnique_apply, Equiv.piUnique,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] using hi default a

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.MaskedComparisonBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_masked_comparison_budget (a b : ℕ) {xi : ℝ} (hxi : 0 < xi) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p →
      let R := (p + 2) ^ (max a b)
      (p + 2) ^ a ≤ R ∧ (p + 2) ^ b ≤ R ∧
      R + 1 ≤ (p + 2) ^ C ∧
      productNiltestBudget (raisedNiltestBudget R) ≤ (p + 2) ^ C ∧
      Real.exp (-((p + 2) ^ C)) ≤ xi := by
  obtain ⟨ell, hell⟩ := exists_nat_ge (-Real.log xi)
  let X : Polynomial ℕ := Polynomial.X
  let Y := (X + 2) ^ (max a b)
  let Q := Y + (Y + 2) ^ 2 + 3
  let E := (Q + 2) ^ 2 + Q + (Q + (Q ^ 2 + Q + 3) ^ 2) + Q ^ 2 + 4
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget (E + Y + 1 + Polynomial.C ell)
  refine ⟨C, hC, ?_⟩
  intro p hp
  dsimp only
  have hp0 : 0 ≤ p := by linarith
  have hell0 : (0 : ℝ) ≤ (ell : ℝ) := Nat.cast_nonneg ell
  have hbase : 1 ≤ p + 2 := by linarith
  have hR0 : 0 ≤ (p + 2) ^ (max a b) := pow_nonneg (by linarith) _
  have hQ0 : 0 ≤ raisedNiltestBudget ((p + 2) ^ (max a b)) :=
    hR0.trans (le_raisedNiltestBudget _)
  have hE0 : 0 ≤ productNiltestBudget (raisedNiltestBudget ((p + 2) ^ (max a b))) :=
    (sq_nonneg _).trans (productNiltestBudget_geometry hQ0)
  have hsum : productNiltestBudget (raisedNiltestBudget ((p + 2) ^ (max a b))) +
      (p + 2) ^ (max a b) + 1 + ell ≤ (p + 2) ^ C := by
    simpa [X, Y, Q, E, raisedNiltestBudget, productNiltestBudget,
      productObservableLipBudget, Polynomial.eval₂_pow] using hbound p hp0
  have hR : (p + 2) ^ (max a b) + 1 ≤ (p + 2) ^ C := by
    linarith
  have hE : productNiltestBudget (raisedNiltestBudget ((p + 2) ^ (max a b))) ≤
      (p + 2) ^ C := by linarith
  have hellP : (ell : ℝ) ≤ (p + 2) ^ C := by linarith
  refine ⟨pow_le_pow_right₀ hbase (le_max_left _ _),
    pow_le_pow_right₀ hbase (le_max_right _ _), hR, hE, ?_⟩
  calc
    _ ≤ Real.exp (Real.log xi) := Real.exp_le_exp.mpr (by linarith)
    _ = xi := Real.exp_log hxi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PositiveScoreComparison
noncomputable section
namespace OAI

section

universe u

namespace Erdos3

open scoped BigOperators TensorProduct

theorem CyclicNiltestUpperComparison.of_positive_scores {degree N : ℕ} [NeZero N]
    {P epsilon : ℝ} {f g : ZMod N → ℝ}
    (h : ∀ T : ZMod N → ℝ, PositiveCyclicNiltest.{u} degree N P T →
      (𝔼 x, (f x - g x) * T x) ≤ epsilon) :
    CyclicNiltestUpperComparison.{u} degree N P epsilon f g := by
  intro L _ _ s dim _ _ _ _ D hs T hT hTc
  exact h (fun x => (T.evalCyclic N (fun _ => x)).re)
    (.of_test D hs T hT hTc (fun _ => rfl))

theorem exists_positive_score_of_not_upperComparison {degree N : ℕ} [NeZero N]
    {P epsilon : ℝ} {f g : ZMod N → ℝ}
    (h : ¬ CyclicNiltestUpperComparison.{u} degree N P epsilon f g) :
    ∃ T : ZMod N → ℝ, PositiveCyclicNiltest.{u} degree N P T ∧
      epsilon < 𝔼 x, (f x - g x) * T x := by
  by_contra hnone
  apply h
  apply CyclicNiltestUpperComparison.of_positive_scores
  intro T hT
  by_contra he
  exact hnone ⟨T, hT, lt_of_not_ge he⟩

theorem CyclicNiltestUpperComparison.normalize {degree N : ℕ} [NeZero N]
    {P epsilon alpha c : ℝ} {f : ZMod N → ℝ}
    (h : CyclicNiltestUpperComparison.{u} degree N P epsilon f (fun _ => c * alpha))
    (halpha : 0 < alpha) :
    CyclicNiltestUpperComparison.{u} degree N P (epsilon / alpha)
      (fun x => f x / alpha) (fun _ => c) := by
  intro L _ _ s dim _ _ _ _ D hs T hT hTc
  have he (x : ZMod N) : (f x / alpha - c) * (T.evalCyclic N (fun _ => x)).re =
      ((f x - c * alpha) * (T.evalCyclic N (fun _ => x)).re) / alpha := by
    field_simp [halpha.ne']
  simp only [he, ← Finset.expect_div]
  exact div_le_div_of_nonneg_right (h D hs T hT hTc) halpha.le

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedRetainedCoefficients
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem weightedCube_uniform_absolute_cap {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hlen : ∀ b j, L ≤ (s b j).length)
    (M t : ℕ) (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ∏ j, ((s b j).length : ℝ) ≤ V) :
    (∑ k, ‖∏ b, weightedCubeGridCoefficient (s b) M J k‖) ≤ uniformSpectrumAbsoluteCap n J.card t U V W := by
  rw [← Fintype.card_coe]
  apply uniformBlockSpectrum_absolute_cap M n t (fun b => weightedCubeGridCoefficient (s b) M J) hU hV hW hL
    (by simpa only [Fintype.card_coe] using hB) (by simpa only [Fintype.card_coe] using hsize)
  · exact fun b k => weightedCubeGridCoefficient_norm_le_one (s b) M J k
  · intro δ hδ hδ1 hlength b k hk
    exact weightedCubeGridCoefficient_minor_polynomial (s b) A hA (h b) hV hδ hδ1
      (fun j => hlength.trans (hlen b j)) hM (hscale b) J hJ k
      (by simpa only [Fintype.card_coe] using hk)

theorem weightedModerate_uniform_absolute_cap {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin n → NormalizedScalarCubeSource I) (offset : B → ℝ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (h : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hclen : ∀ b, L ≤ (c b).length) (hlen : ∀ b j, L ≤ (s b j).length)
    (M t : ℕ) (hM : 0 < M) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hB : uniformSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t)
    (hscale : ∀ b, (M : ℝ) / ((((c b).modulus none : ℝ) * (c b).length) *
      ∏ j, ((s b j).length : ℝ)) ≤ V) :
    (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b) M J k‖) ≤
      uniformSpectrumAbsoluteCap n J.card t U V W := by
  rw [← Fintype.card_coe]
  apply uniformBlockSpectrum_absolute_cap M n t
    (fun b => weightedModerateGridCoefficient (c b) (s b) (offset b) M J) hU hV hW hL
    (by simpa only [Fintype.card_coe] using hB) (by simpa only [Fintype.card_coe] using hsize)
  · exact fun b k => weightedModerateGridCoefficient_norm_le_one (c b) (s b) (offset b) M J k
  · intro δ hδ hδ1 hlength b k hk
    exact weightedModerateGridCoefficient_minor_polynomial (c b) (s b) A hA (hc b) (h b)
      hV hδ hδ1 (hlength.trans (hclen b)) (fun j => hlength.trans (hlen b j)) (offset b)
      hM (hscale b) J hJ k (by simpa only [Fintype.card_coe] using hk)

theorem weightedCube_grid_density_bound {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] {n : ℕ}
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, weightedCubeGridCoefficient (s b) M J k‖) ≤ C)
    (shift z : J → ℤ) :
    integerGridDensity (weightedCubeIntegerSource s) (weightedCubeIntegerJetSum s J shift) K M z ≤
      ((K : ℝ) / M) ^ J.card * C := by
  have ht := integerGridDensity_absolute_cap (weightedCubeIntegerSource s)
    (weightedCubeIntegerJetSum s J shift) K M z
  simp only [Fintype.card_coe, weightedCubeIntegerJetSum_coefficient, norm_mul,
    rectangularGridCharacter_norm, one_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hcap (by positivity))

theorem weightedModerate_grid_density_bound {B I : Type*}
    [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M J k‖) ≤ C)
    (shift z : J → ℤ) :
    integerGridDensity (weightedModerateIntegerProductSource c s)
      (weightedModerateIntegerJetSum c s J offset shift) K M z ≤ ((K : ℝ) / M) ^ J.card * C := by
  have ht := integerGridDensity_absolute_cap (weightedModerateIntegerProductSource c s)
    (weightedModerateIntegerJetSum c s J offset shift) K M z
  simp only [Fintype.card_coe, weightedModerateIntegerJetSum_coefficient, norm_mul,
    rectangularGridCharacter_norm, one_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hcap (by positivity))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def weightedCubeRetainedCoefficient {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (center : J → ℤ) (k : J → Fin M) : ℂ :=
  ((K : ℂ) / M) ^ J.card * (∏ b, weightedCubeGridCoefficient (s b) M J k) * rectangularGridCharacter M k center

theorem weightedCubeGridApproximation_eq_sum {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (center z : J → ℤ) (S : Finset (J → Fin M)) :
    weightedCubeGridApproximation s K M J center z S =
      ∑ k ∈ S, weightedCubeRetainedCoefficient s K M J center k * star (rectangularGridCharacter M k z) := by
  rw [weightedCubeGridApproximation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold weightedCubeRetainedCoefficient
  ring

theorem weightedCubeRetainedCoefficient_norm {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (center : J → ℤ) (k : J → Fin M) :
    ‖weightedCubeRetainedCoefficient s K M J center k‖ =
      ((K : ℝ) / M) ^ J.card * ‖∏ b, weightedCubeGridCoefficient (s b) M J k‖ := by
  simp only [weightedCubeRetainedCoefficient, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, rectangularGridCharacter_norm, mul_one]

theorem weightedCubeRetainedCoefficient_mass {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (center : J → ℤ) (S : Finset (J → Fin M))
    {C : ℝ} (hC : (∑ k, ‖∏ b, weightedCubeGridCoefficient (s b) M J k‖) ≤ C) :
    (∑ k ∈ S, ‖weightedCubeRetainedCoefficient s K M J center k‖) ≤ ((K : ℝ) / M) ^ J.card * C := by
  classical
  simp only [weightedCubeRetainedCoefficient_norm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (finite_product_retained_mass_le _ S hC) (by positivity)

noncomputable def weightedModerateRetainedCoefficient {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (center : J → ℤ) (k : J → Fin M) : ℂ :=
  ((K : ℂ) / M) ^ J.card * (∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M J k) *
    rectangularGridCharacter M k center

theorem weightedModerateGridApproximation_eq_sum {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (center z : J → ℤ) (S : Finset (J → Fin M)) :
    weightedModerateGridApproximation c s K M J offset center z S =
      ∑ k ∈ S, weightedModerateRetainedCoefficient c s K M J offset center k *
        star (rectangularGridCharacter M k z) := by
  rw [weightedModerateGridApproximation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  unfold weightedModerateRetainedCoefficient
  ring

theorem weightedModerateRetainedCoefficient_norm {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (center : J → ℤ) (k : J → Fin M) :
    ‖weightedModerateRetainedCoefficient c s K M J offset center k‖ =
      ((K : ℝ) / M) ^ J.card * ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M J k‖ := by
  simp only [weightedModerateRetainedCoefficient, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, rectangularGridCharacter_norm, mul_one]

theorem weightedModerateRetainedCoefficient_mass {B I : Type*} [Fintype B] [Fintype I] [DecidableEq I]
    {n : ℕ} (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin n → NormalizedScalarCubeSource I)
    (K M : ℕ) [NeZero M] (J : Finset (Finset I)) (offset : B → ℤ) (center : J → ℤ) (S : Finset (J → Fin M))
    {C : ℝ} (hC : (∑ k, ‖∏ b, weightedModerateGridCoefficient (c b) (s b) (offset b : ℝ) M J k‖) ≤ C) :
    (∑ k ∈ S, ‖weightedModerateRetainedCoefficient c s K M J offset center k‖) ≤
      ((K : ℝ) / M) ^ J.card * C := by
  classical
  simp only [weightedModerateRetainedCoefficient_norm, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (finite_product_retained_mass_le _ S hC) (by positivity)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.UniformSpectrumLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3

def majorArcBiasLog {A : Type*} [Semiring A] (n : ℕ) (p : A) : A :=
  (denseProductDensityConstant n * (2 * 3 ^ n) ^ denseProductExponent n : ℕ) +
    ((n + 1) * majorArcBiasExponent n : ℕ) * (1 + 2 * p)

def majorArcLocalizationLog {A : Type*} [Semiring A] (n : ℕ) (p : A) : A :=
  256 + 6 * p + ((n + 1) * 2 : ℕ) * (1 + 2 * p)

def majorArcLengthLog {A : Type*} [Semiring A] (n : ℕ) (p : A) : A :=
  majorArcLocalizationLog n p + majorArcBiasLog n p + 1

def majorArcErrorLog {A : Type*} [Semiring A] (n : ℕ) (p : A) : A :=
  majorArcBiasLog n p + (n + 1 : ℕ) * majorArcLocalizationLog n p

def majorArcCoverLog {A : Type*} [Semiring A] (n j : ℕ) (p v : A) : A :=
  j * (majorArcBiasLog n p + (n + 1 : ℕ) * p) + v + majorArcErrorLog n p + 2

theorem majorArcBaseLogs_nonneg (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ majorArcBiasLog n p ∧ 0 ≤ majorArcLocalizationLog n p ∧
      0 ≤ majorArcLengthLog n p ∧ 0 ≤ majorArcErrorLog n p := by
  unfold majorArcLengthLog majorArcErrorLog majorArcBiasLog majorArcLocalizationLog
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem majorArcCoverLog_nonneg (n j : ℕ) {p v : ℝ} (hp : 0 ≤ p) (hv : 0 ≤ v) :
    0 ≤ majorArcCoverLog n j p v := by
  obtain ⟨hb, _, _, he⟩ := majorArcBaseLogs_nonneg n hp
  unfold majorArcCoverLog
  positivity

theorem majorArcConstants_exp_bounds (n : ℕ) {U p : ℝ}
    (hU : 0 ≤ U) (hp : 0 ≤ p) (hUp : U ≤ Real.exp p) :
    majorArcBiasConstant n U ≤ Real.exp (majorArcBiasLog n p) ∧
      majorArcLocalizationConstant n U ≤ Real.exp (majorArcLocalizationLog n p) ∧
      majorArcLengthConstant n U ≤ Real.exp (majorArcLengthLog n p) ∧
      majorArcErrorConstant n U ≤ Real.exp (majorArcErrorLog n p) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hU2 : U ^ 2 ≤ Real.exp (2 * p) :=
    pow_le_exp_mul_of_le_exp hU hUp hp 2 le_rfl
  have hbase : 2 * U ^ 2 ≤ Real.exp (1 + 2 * p) :=
    (mul_le_mul htwo hU2 (sq_nonneg U) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have hbpow := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ 2 * U ^ 2)
    hbase (by positivity) ((n + 1) * majorArcBiasExponent n) le_rfl
  let c : ℕ := denseProductDensityConstant n * (2 * 3 ^ n) ^ denseProductExponent n
  have hc : (c : ℝ) ≤ Real.exp (c : ℝ) := by linarith [Real.add_one_le_exp (c : ℝ)]
  have hb : majorArcBiasConstant n U ≤ Real.exp (majorArcBiasLog n p) := by
    calc
      _ = (c : ℝ) * (2 * U ^ 2) ^ ((n + 1) * majorArcBiasExponent n) := by
        simp only [majorArcBiasConstant, c, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ Real.exp (c : ℝ) * Real.exp (((n + 1) * majorArcBiasExponent n : ℕ) * (1 + 2 * p)) :=
        mul_le_mul hc hbpow (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hU6 : U ^ 6 ≤ Real.exp (6 * p) :=
    pow_le_exp_mul_of_le_exp hU hUp hp 6 le_rfl
  have hlpow := pow_le_exp_mul_of_le_exp (by positivity : 0 ≤ 2 * U ^ 2)
    hbase (by positivity) ((n + 1) * 2) le_rfl
  have h256 : (256 : ℝ) ≤ Real.exp 256 := by linarith [Real.add_one_le_exp (256 : ℝ)]
  have hl : majorArcLocalizationConstant n U ≤ Real.exp (majorArcLocalizationLog n p) := by
    unfold majorArcLocalizationConstant majorArcLocalizationLog
    calc
      _ ≤ Real.exp 256 * Real.exp (6 * p) * Real.exp (((n + 1) * 2 : ℕ) * (1 + 2 * p)) := by
        gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]
  obtain ⟨hb0, hl0, _, _⟩ := majorArcBaseLogs_nonneg n hp
  have hbc : 0 ≤ majorArcBiasConstant n U := by unfold majorArcBiasConstant; positivity
  have hlc : 0 ≤ majorArcLocalizationConstant n U := by unfold majorArcLocalizationConstant; positivity
  have hplus : majorArcBiasConstant n U + 1 ≤ Real.exp (majorArcBiasLog n p + 1) := by
    rw [add_comm]
    exact one_add_le_exp_succ hb0 hb
  have hlength : majorArcLengthConstant n U ≤ Real.exp (majorArcLengthLog n p) := by
    have hmul := (mul_le_mul hl hplus (by positivity) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm
    exact hmul.trans_eq (by unfold majorArcLengthLog; congr 1; ring)
  have hlpow' := pow_le_exp_mul_of_le_exp hlc hl hl0 (n + 1) le_rfl
  have herror : majorArcErrorConstant n U ≤ Real.exp (majorArcErrorLog n p) :=
    (mul_le_mul hb hlpow' (pow_nonneg hlc _) (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  exact ⟨hb, hl, hlength, herror⟩

theorem majorArcCoverConstant_exp_bound (n j : ℕ) {U V p v : ℝ}
    (hU : 0 ≤ U) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) :
    majorArcCoverConstant n j U V ≤ Real.exp (majorArcCoverLog n j p v) := by
  obtain ⟨hb, _, _, he⟩ := majorArcConstants_exp_bounds n hU hp hUp
  obtain ⟨hb0, _, _, he0⟩ := majorArcBaseLogs_nonneg n hp
  have hbc : 0 ≤ majorArcBiasConstant n U := by unfold majorArcBiasConstant; positivity
  have hec : 0 ≤ majorArcErrorConstant n U := by
    unfold majorArcErrorConstant majorArcBiasConstant majorArcLocalizationConstant
    positivity
  have hUpow := pow_le_exp_mul_of_le_exp hU hUp hp (n + 1) le_rfl
  have hmul := (mul_le_mul hb hUpow (pow_nonneg hU _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hpow := pow_le_exp_mul_of_le_exp (mul_nonneg hbc (pow_nonneg hU _)) hmul
    (by positivity) j le_rfl
  have hfirst := one_add_le_exp_succ
    (by positivity : 0 ≤ (j : ℝ) * (majorArcBiasLog n p + (n + 1 : ℕ) * p)) hpow
  have hsecond := (mul_le_mul hVv he hec (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have hsum := add_le_exp_add_one
    (by positivity : 0 ≤ (j : ℝ) * (majorArcBiasLog n p + (n + 1 : ℕ) * p) + 1)
    (add_nonneg hv he0) hfirst hsecond
  exact hsum.trans_eq (by unfold majorArcCoverLog; congr 1; ring)

end Erdos3

end

section

namespace Erdos3

def majorArcSpectrumLog {A : Type*} [Semiring A] (n j : ℕ) (p v : A) : A :=
  j * (195 + 4 * majorArcCoverLog n j p v)

def uniformBlockAccuracyLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w : A) : A :=
  1 + majorArcSpectrumLog n j p v + (majorArcSpectrumExponent n j : ℕ) +
    (w + t * ((majorArcLengthExponent n : ℕ) + majorArcLengthLog n p)) + 2

def uniformSpectrumSizeLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w : A) : A :=
  majorArcSpectrumLog n j p v + (w + t * majorArcLengthLog n p) + 1 +
    (max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t) : ℕ) *
      uniformBlockAccuracyLog n j t p v w

theorem uniformSpectrumLogs_nonneg (n j t : ℕ) {p v w : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    0 ≤ majorArcSpectrumLog n j p v ∧ 0 ≤ uniformBlockAccuracyLog n j t p v w ∧
      0 ≤ uniformSpectrumSizeLog n j t p v w := by
  have hC := majorArcCoverLog_nonneg n j hp hv
  have hL := (majorArcBaseLogs_nonneg n hp).2.2.1
  have hS : 0 ≤ majorArcSpectrumLog n j p v := by
    unfold majorArcSpectrumLog
    positivity
  have hA : 0 ≤ uniformBlockAccuracyLog n j t p v w := by
    unfold uniformBlockAccuracyLog
    positivity
  refine ⟨hS, hA, ?_⟩
  unfold uniformSpectrumSizeLog
  positivity

theorem majorArcSpectrumConstant_exp_bound (n j : ℕ) {U V p v : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hp : 0 ≤ p) (hv : 0 ≤ v)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) :
    majorArcSpectrumConstant n j U V ≤ Real.exp (majorArcSpectrumLog n j p v) := by
  have hc := majorArcCoverConstant_exp_bound n j (zero_le_one.trans hU) hp hv hUp hVv
  have hc0 := zero_le_one.trans (majorArcCoverConstant_one_le n j hU hV)
  have hlog := majorArcCoverLog_nonneg n j hp hv
  have hp4 := pow_le_exp_mul_of_le_exp hc0 hc hlog 4 le_rfl
  have h195 : (195 : ℝ) ≤ Real.exp 195 := by linarith [Real.add_one_le_exp (195 : ℝ)]
  have hbase := (mul_le_mul h195 hp4 (pow_nonneg hc0 _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  exact pow_le_exp_mul_of_le_exp (by positivity) hbase (by positivity) j le_rfl

theorem uniformBlockSpectrumAccuracy_exp_bound (n j t : ℕ) {U V W p v w : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w) :
    uniformBlockSpectrumAccuracyConstant n j t U V W + 1 ≤
      Real.exp (uniformBlockAccuracyLog n j t p v w) := by
  have hlen := (majorArcConstants_exp_bounds n (zero_le_one.trans hU) hp hUp).2.2.1
  have hspec := majorArcSpectrumConstant_exp_bound n j hU hV hp hv hUp hVv
  have hL := (majorArcBaseLogs_nonneg n hp).2.2.1
  have hS := (uniformSpectrumLogs_nonneg n j t hp hv hw).1
  have hlen0 := (majorArcLengthConstant_pos n hU).le
  have hspec0 := majorArcSpectrumConstant_nonneg n j U V
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hpowS : (2 : ℝ) ^ majorArcSpectrumExponent n j ≤
      Real.exp (majorArcSpectrumExponent n j : ℝ) := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (majorArcSpectrumExponent n j) le_rfl
  have hpowL : (2 : ℝ) ^ majorArcLengthExponent n ≤ Real.exp (majorArcLengthExponent n : ℝ) := by
    simpa only [mul_one] using pow_le_exp_mul_of_le_exp (by norm_num) htwo
      (by norm_num) (majorArcLengthExponent n) le_rfl
  have hfirst : 2 * majorArcSpectrumConstant n j U V * 2 ^ majorArcSpectrumExponent n j ≤
      Real.exp (1 + majorArcSpectrumLog n j p v + (majorArcSpectrumExponent n j : ℝ)) := by
    have hh := mul_le_mul (mul_le_mul htwo hspec hspec0 (Real.exp_pos _).le) hpowS
      (by positivity) (by positivity)
    simpa only [← Real.exp_add] using hh
  have hbase := (mul_le_mul hpowL hlen hlen0 (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have hbasepow := pow_le_exp_mul_of_le_exp (by positivity) hbase (by positivity) t le_rfl
  have hsecond := (mul_le_mul hWw hbasepow (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hsum := add_le_exp_add_one
    (by positivity : 0 ≤ 1 + majorArcSpectrumLog n j p v + (majorArcSpectrumExponent n j : ℝ))
    (by positivity : 0 ≤ w + (t : ℝ) * ((majorArcLengthExponent n : ℝ) + majorArcLengthLog n p))
    hfirst hsecond
  have hplus := one_add_le_exp_succ (by positivity) hsum
  calc
    _ = 1 + (2 * majorArcSpectrumConstant n j U V * 2 ^ majorArcSpectrumExponent n j +
        W * (2 ^ majorArcLengthExponent n * majorArcLengthConstant n U) ^ t) := by
      unfold uniformBlockSpectrumAccuracyConstant
      ring
    _ ≤ _ := hplus
    _ = _ := by unfold uniformBlockAccuracyLog; congr 1; ring

theorem uniformSpectrumSizeConstant_exp_bound (n j t : ℕ) {U V W p v w : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w) :
    uniformSpectrumSizeConstant n j t U V W ≤ Real.exp (uniformSpectrumSizeLog n j t p v w) := by
  have hS := majorArcSpectrumConstant_exp_bound n j hU hV hp hv hUp hVv
  have hL := (majorArcConstants_exp_bounds n (zero_le_one.trans hU) hp hUp).2.2.1
  have hA := uniformBlockSpectrumAccuracy_exp_bound n j t hU hV hp hv hw hUp hVv hWw
  have hL0 := (majorArcBaseLogs_nonneg n hp).2.2.1
  obtain ⟨hS0, hA0, _⟩ := uniformSpectrumLogs_nonneg n j t hp hv hw
  have hlen0 := (majorArcLengthConstant_pos n hU).le
  have hspec0 := majorArcSpectrumConstant_nonneg n j U V
  have hLt := pow_le_exp_mul_of_le_exp hlen0 hL hL0 t le_rfl
  have hsecond := (mul_le_mul hWw hLt (pow_nonneg hlen0 _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hsum := add_le_exp_add_one hS0 (by positivity) hS hsecond
  have haccuracy0 : 0 ≤ uniformBlockSpectrumAccuracyConstant n j t U V W + 1 := by
    unfold uniformBlockSpectrumAccuracyConstant
    positivity
  have hpow := pow_le_exp_mul_of_le_exp haccuracy0 hA hA0
    (max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t)) le_rfl
  exact (mul_le_mul hsum hpow (pow_nonneg haccuracy0 _) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm

theorem uniformSpectrumAbsoluteCap_exp_bound (n j t : ℕ) {U V W p v w : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w) :
    uniformSpectrumAbsoluteCap n j t U V W ≤ Real.exp (uniformSpectrumSizeLog n j t p v w + 1) := by
  have hbound := uniformSpectrumSizeConstant_exp_bound n j t hU hV hW hp hv hw hUp hVv hWw
  have hplus := one_add_le_exp_succ (uniformSpectrumLogs_nonneg n j t hp hv hw).2.2 hbound
  simpa only [uniformSpectrumAbsoluteCap, add_comm] using hplus

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformScaledRetainedLogBounds
noncomputable section
namespace OAI

section

namespace Erdos3

def uniformRetainedBiasLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w E : A) : A :=
  uniformBlockAccuracyLog n j t p v w + E

def uniformSpectrumCardLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w E : A) : A :=
  uniformSpectrumSizeLog n j t p v w +
    (max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t) : ℕ) * E

def uniformRetainedFrequencyLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w E : A) : A :=
  1 + majorArcCoverLog n j p v + (majorArcCoverExponent n j : ℕ) *
    uniformRetainedBiasLog n j t p v w E

def uniformRetainedDenominatorLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w E : A) : A :=
  j * (3 + majorArcCoverLog n j p v) + (majorArcCoverExponent n j * j : ℕ) *
      uniformRetainedBiasLog n j t p v w E +
    (w + t * majorArcLengthLog n p + (majorArcLengthExponent n * t : ℕ) *
      uniformRetainedBiasLog n j t p v w E) + 2

theorem uniformRetainedLogs_nonneg (n j t : ℕ) {p v w E : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    0 ≤ uniformRetainedBiasLog n j t p v w E ∧
      0 ≤ uniformSpectrumCardLog n j t p v w E ∧
      0 ≤ uniformRetainedFrequencyLog n j t p v w E ∧
      0 ≤ uniformRetainedDenominatorLog n j t p v w E := by
  obtain ⟨_, hA, hS⟩ := uniformSpectrumLogs_nonneg n j t hp hv hw
  have hC := majorArcCoverLog_nonneg n j hp hv
  have hL := (majorArcBaseLogs_nonneg n hp).2.2.1
  have hB : 0 ≤ uniformRetainedBiasLog n j t p v w E := by
    unfold uniformRetainedBiasLog
    positivity
  refine ⟨hB, ?_, ?_, ?_⟩
  · unfold uniformSpectrumCardLog
    positivity
  · unfold uniformRetainedFrequencyLog
    positivity
  · unfold uniformRetainedDenominatorLog
    positivity

theorem uniformBlockRetainedBias_inverse_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    (uniformBlockRetainedBias n j t U V W ε)⁻¹ ≤
      Real.exp (uniformRetainedBiasLog n j t p v w E) := by
  have hA := uniformBlockSpectrumAccuracy_exp_bound n j t hU hV hp hv hw hUp hVv hWw
  rw [uniformBlockRetainedBias_eq n j t hU hW hε1, inv_div, div_eq_mul_inv]
  exact (mul_le_mul hA hεE (inv_nonneg.mpr hε.le) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm

theorem uniformSpectrumCardBound_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    uniformSpectrumSizeConstant n j t U V W /
        ε ^ max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t) ≤
      Real.exp (uniformSpectrumCardLog n j t p v w E) := by
  have hS := uniformSpectrumSizeConstant_exp_bound n j t hU hV hW hp hv hw hUp hVv hWw
  have hpow := pow_le_exp_mul_of_le_exp (inv_nonneg.mpr hε.le) hεE hE
    (max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t)) le_rfl
  have hbound := (mul_le_mul hS hpow (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  simpa only [uniformSpectrumCardLog, div_eq_mul_inv, inv_pow] using hbound

theorem uniformBlockSpectrumCardBudget_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    uniformBlockSpectrumCardBudget n j t U V W (uniformBlockRetainedBias n j t U V W ε) ≤
      Real.exp (uniformSpectrumCardLog n j t p v w E) := by
  exact (uniformBlockSpectrumCardBudget_le_accuracy_power n j t hU hW hε hε1).trans
    (uniformSpectrumCardBound_exp_bound n j t hU hV hW hε hp hv hw hE hUp hVv hWw hεE)

theorem uniformRetainedFrequency_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    2 * majorArcCoverConstant n j U V /
        (uniformBlockRetainedBias n j t U V W ε) ^ majorArcCoverExponent n j ≤
      Real.exp (uniformRetainedFrequencyLog n j t p v w E) := by
  have hζ : 0 ≤ uniformBlockRetainedBias n j t U V W ε :=
    (uniformBlockRetainedBias_spec n j t hU hW hε).1.le
  have hB := uniformBlockRetainedBias_inverse_exp_bound n j t hU hV hW hε hε1 hp hv hw
    hUp hVv hWw hεE
  have hB0 := (uniformRetainedLogs_nonneg n j t hp hv hw hE).1
  have hC := majorArcCoverConstant_exp_bound n j (zero_le_one.trans hU) hp hv hUp hVv
  have hC0 := zero_le_one.trans (majorArcCoverConstant_one_le n j hU hV)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hbase := (mul_le_mul htwo hC hC0 (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have hpow := pow_le_exp_mul_of_le_exp (inv_nonneg.mpr hζ) hB hB0
    (majorArcCoverExponent n j) le_rfl
  have hbound := (mul_le_mul hbase hpow (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  simpa only [uniformRetainedFrequencyLog, div_eq_mul_inv, inv_pow] using hbound

theorem uniformCharacterDenominatorBound_exp_bound (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    uniformCharacterDenominatorBound n j t U V W (uniformBlockRetainedBias n j t U V W ε) ≤
      Real.exp (uniformRetainedDenominatorLog n j t p v w E) := by
  let ζ := uniformBlockRetainedBias n j t U V W ε
  have hζ : 0 ≤ ζ := (uniformBlockRetainedBias_spec n j t hU hW hε).1.le
  have hB := uniformBlockRetainedBias_inverse_exp_bound n j t hU hV hW hε hε1 hp hv hw
    hUp hVv hWw hεE
  have hB0 := (uniformRetainedLogs_nonneg n j t hp hv hw hE).1
  have hC := majorArcCoverConstant_exp_bound n j (zero_le_one.trans hU) hp hv hUp hVv
  have hC0 := zero_le_one.trans (majorArcCoverConstant_one_le n j hU hV)
  have hClog := majorArcCoverLog_nonneg n j hp hv
  have hL := (majorArcConstants_exp_bounds n (zero_le_one.trans hU) hp hUp).2.2.1
  have hL0 := (majorArcLengthConstant_pos n hU).le
  have hLlog := (majorArcBaseLogs_nonneg n hp).2.2.1
  have hthree : (3 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hbase := (mul_le_mul hthree hC hC0 (Real.exp_pos _).le).trans_eq (Real.exp_add _ _).symm
  have hnum := pow_le_exp_mul_of_le_exp (by positivity) hbase (by positivity) j le_rfl
  have hpowC := pow_le_exp_mul_of_le_exp (inv_nonneg.mpr hζ) hB hB0
    (majorArcCoverExponent n j * j) le_rfl
  have hfirst := (mul_le_mul hnum hpowC (by positivity) (Real.exp_pos _).le).trans_eq
    (Real.exp_add _ _).symm
  have hLt := pow_le_exp_mul_of_le_exp hL0 hL hLlog t le_rfl
  have hpowL := pow_le_exp_mul_of_le_exp (inv_nonneg.mpr hζ) hB hB0
    (majorArcLengthExponent n * t) le_rfl
  have hsecond := mul_le_mul
    (mul_le_mul hWw hLt (pow_nonneg hL0 _) (Real.exp_pos _).le) hpowL (by positivity) (by positivity)
  simp only [← Real.exp_add] at hsecond
  have hsum := add_le_exp_add_one
    (by positivity : 0 ≤ (j : ℝ) * (3 + majorArcCoverLog n j p v) +
      ((majorArcCoverExponent n j * j : ℕ) : ℝ) * uniformRetainedBiasLog n j t p v w E)
    (by positivity : 0 ≤ w + (t : ℝ) * majorArcLengthLog n p +
      ((majorArcLengthExponent n * t : ℕ) : ℝ) * uniformRetainedBiasLog n j t p v w E)
    hfirst hsecond
  have hplus := one_add_le_exp_succ (by positivity) hsum
  unfold uniformCharacterDenominatorBound
  simp only [div_eq_mul_inv]
  calc
    _ = 1 + ((3 * majorArcCoverConstant n j U V) ^ j * ζ⁻¹ ^ (majorArcCoverExponent n j * j) +
        W * majorArcLengthConstant n U ^ t * ζ⁻¹ ^ (majorArcLengthExponent n * t)) := by ring
    _ ≤ _ := hplus
    _ = _ := by unfold uniformRetainedDenominatorLog; congr 1; ring

end Erdos3

end

section

namespace Erdos3

theorem uniformScaledRetainedFrequencyBound_le (n d : ℕ) {U V ζ : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    uniformScaledRetainedFrequencyBound n d U V ζ ≤
      2 * majorArcCoverConstant n d U V / ζ ^ majorArcCoverExponent n d := by
  have hX := one_le_inverse_power (majorArcCoverConstant_one_le n d hU hV) hζ hζ1
    (majorArcCoverExponent n d)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ majorArcCoverConstant n d U V /
    ζ ^ majorArcCoverExponent n d by linarith)
  unfold uniformScaledRetainedFrequencyBound
  rw [mul_div_assoc]
  linarith

theorem uniformScaledRetainedDenominatorBound_le (n d t : ℕ) {U V W ζ : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) :
    uniformScaledRetainedDenominatorBound n d t U V W ζ ≤
      uniformCharacterDenominatorBound n d t U V W ζ := by
  have hX := one_le_inverse_power (majorArcCoverConstant_one_le n d hU hV) hζ hζ1
    (majorArcCoverExponent n d)
  have hf := uniformScaledRetainedFrequencyBound_le n d hU hV hζ hζ1
  rw [mul_div_assoc] at hf
  have hnonneg := uniformScaledRetainedFrequencyBound_nonneg n d U V ζ
  have hb : uniformScaledRetainedFrequencyBound n d U V ζ + 1 ≤
      3 * (majorArcCoverConstant n d U V / ζ ^ majorArcCoverExponent n d) := by linarith
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ uniformScaledRetainedFrequencyBound n d U V ζ + 1) hb d
  have he : (3 * (majorArcCoverConstant n d U V / ζ ^ majorArcCoverExponent n d)) ^ d =
      (3 * majorArcCoverConstant n d U V) ^ d / ζ ^ (majorArcCoverExponent n d * d) := by
    rw [← mul_div_assoc, div_pow, pow_mul]
  rw [he] at hp
  have hl : 0 ≤ W * majorArcLengthConstant n U ^ t / ζ ^ (majorArcLengthExponent n * t) :=
    div_nonneg (mul_nonneg hW (pow_nonneg (majorArcLengthConstant_pos n hU).le _)) (pow_pos hζ _).le
  have hn : 0 ≤ (3 * majorArcCoverConstant n d U V) ^ d / ζ ^ (majorArcCoverExponent n d * d) := by
    have := (majorArcCoverConstant_one_le n d hU hV)
    positivity
  unfold uniformScaledRetainedDenominatorBound uniformCharacterDenominatorBound
  exact max_le (by linarith) (by linarith)

theorem uniformScaledRetained_exp_bounds (n d t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    let ζ := uniformBlockRetainedBias n d t U V W ε
    uniformScaledRetainedFrequencyBound n d U V ζ ≤ Real.exp (uniformRetainedFrequencyLog n d t p v w E) ∧
    uniformScaledRetainedDenominatorBound n d t U V W ζ ≤ Real.exp (uniformRetainedDenominatorLog n d t p v w E) := by
  obtain ⟨hζ, hζ1, _⟩ := uniformBlockRetainedBias_spec n d t hU hW hε
  exact ⟨(uniformScaledRetainedFrequencyBound_le n d hU hV hζ hζ1).trans
      (uniformRetainedFrequency_exp_bound n d t hU hV hW hε hε1 hp hv hw hE hUp hVv hWw hεE),
    (uniformScaledRetainedDenominatorBound_le n d t hU hV hW hζ hζ1).trans
      (uniformCharacterDenominatorBound_exp_bound n d t hU hV hW hε hε1 hp hv hw hE hUp hVv hWw hεE)⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.UniformRetainedComplexityBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def uniformRetainedComplexityLog {A : Type*} [Semiring A]
    (n j t : ℕ) (p v w E : A) : A :=
  uniformSpectrumSizeLog n j t p v w + 2 + uniformSpectrumCardLog n j t p v w E +
    uniformRetainedFrequencyLog n j t p v w E + uniformRetainedDenominatorLog n j t p v w E

theorem uniformRetainedComplexityLog_bounds (n j t : ℕ) {p v w E : ℝ}
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E) :
    0 ≤ uniformRetainedComplexityLog n j t p v w E ∧
      uniformSpectrumSizeLog n j t p v w + 2 ≤ uniformRetainedComplexityLog n j t p v w E ∧
      uniformSpectrumCardLog n j t p v w E ≤ uniformRetainedComplexityLog n j t p v w E ∧
      uniformRetainedFrequencyLog n j t p v w E ≤ uniformRetainedComplexityLog n j t p v w E ∧
      uniformRetainedDenominatorLog n j t p v w E ≤ uniformRetainedComplexityLog n j t p v w E := by
  have hS := (uniformSpectrumLogs_nonneg n j t hp hv hw).2.2
  obtain ⟨_, hC, hF, hD⟩ := uniformRetainedLogs_nonneg n j t hp hv hw hE
  unfold uniformRetainedComplexityLog
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem uniformRetainedComplexity_exp_bounds (n j t : ℕ) {U V W ε p v w E : ℝ}
    (hU : 1 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (hUp : U ≤ Real.exp p) (hVv : V ≤ Real.exp v) (hWw : W ≤ Real.exp w)
    (hεE : ε⁻¹ ≤ Real.exp E) :
    let ζ := uniformBlockRetainedBias n j t U V W ε
    let Λ := uniformRetainedComplexityLog n j t p v w E
    uniformSpectrumAbsoluteCap n j t U V W + 1 ≤ Real.exp Λ ∧
      uniformSpectrumSizeConstant n j t U V W /
        ε ^ max (majorArcSpectrumExponent n j) (majorArcLengthExponent n * t) ≤ Real.exp Λ ∧
      2 * majorArcCoverConstant n j U V / ζ ^ majorArcCoverExponent n j ≤ Real.exp Λ ∧
      uniformCharacterDenominatorBound n j t U V W ζ ≤ Real.exp Λ := by
  obtain ⟨_, hS, hC, hF, hD⟩ := uniformRetainedComplexityLog_bounds n j t hp hv hw hE
  have hcap := uniformSpectrumAbsoluteCap_exp_bound n j t hU hV hW hp hv hw hUp hVv hWw
  have hS0 := (uniformSpectrumLogs_nonneg n j t hp hv hw).2.2
  have hplus := one_add_le_exp_succ (by positivity : 0 ≤ uniformSpectrumSizeLog n j t p v w + 1) hcap
  have hcap' : uniformSpectrumAbsoluteCap n j t U V W + 1 ≤
      Real.exp (uniformSpectrumSizeLog n j t p v w + 2) := by
    rw [add_comm (uniformSpectrumAbsoluteCap n j t U V W) 1]
    simpa only [add_assoc, one_add_one_eq_two] using hplus
  exact ⟨hcap'.trans (Real.exp_le_exp.mpr hS),
    (uniformSpectrumCardBound_exp_bound n j t hU hV hW hε hp hv hw hE hUp hVv hWw hεE).trans
      (Real.exp_le_exp.mpr hC),
    (uniformRetainedFrequency_exp_bound n j t hU hV hW hε hε1 hp hv hw hE hUp hVv hWw hεE).trans
      (Real.exp_le_exp.mpr hF),
    (uniformCharacterDenominatorBound_exp_bound n j t hU hV hW hε hε1 hp hv hw hE hUp hVv hWw hεE).trans
      (Real.exp_le_exp.mpr hD)⟩

theorem exists_uniformRetainedComplexityLog_bound (n j t : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p →
      uniformRetainedComplexityLog n j t p p p p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ :=
    uniformRetainedComplexityLog n j t Polynomial.X Polynomial.X Polynomial.X Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, uniformRetainedComplexityLog, uniformSpectrumSizeLog, uniformSpectrumCardLog,
    uniformRetainedFrequencyLog, uniformRetainedDenominatorLog, uniformRetainedBiasLog,
    uniformBlockAccuracyLog, majorArcSpectrumLog, majorArcCoverLog, majorArcLengthLog,
    majorArcBiasLog, majorArcErrorLog, majorArcLocalizationLog, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.MixedSmoothUniformBadPrimeProduct
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem uniform_fiberLaw_surjective_hom {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) :
    (FiniteProbabilityWeights.uniform G).fiberLaw f =
      FiniteProbabilityWeights.uniform H := by
  apply FiniteProbabilityWeights.eq_of_weight_eq
  intro y
  have hh := uniform_mean_surjective_hom_fiber f hf y
  change _ = (Fintype.card H : ℝ)⁻¹
  convert hh using 1
  unfold FiniteProbabilityWeights.fiberLaw FiniteProbabilityWeights.fiberMean
  congr 1

theorem uniform_complexMean_surjective_hom {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    (f : G →+ H) (hf : Function.Surjective f) (g : H → ℂ) :
    (FiniteProbabilityWeights.uniform G).complexMean (fun x => g (f x)) =
      (FiniteProbabilityWeights.uniform H).complexMean g := by
  rw [← FiniteProbabilityWeights.fiberLaw_complexMean,
    uniform_fiberLaw_surjective_hom f hf]

theorem uniform_tupleResidueReduction_fiberLaw {D : Type*}
    [Fintype D] [DecidableEq D] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) :
    (FiniteProbabilityWeights.uniform (D → ZMod N)).fiberLaw (tupleResidueReduction hMN) =
      FiniteProbabilityWeights.uniform (D → ZMod M) :=
  uniform_fiberLaw_surjective_hom (tupleResidueReduction hMN)
    (tupleResidueReduction_surjective hMN)

theorem uniform_tupleResidueReduction_mean {D : Type*}
    [Fintype D] [DecidableEq D] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (g : (D → ZMod M) → ℝ) :
    (FiniteProbabilityWeights.uniform (D → ZMod N)).mean
      (fun x => g (tupleResidueReduction hMN x)) =
      (FiniteProbabilityWeights.uniform (D → ZMod M)).mean g :=
  uniform_mean_surjective_hom (tupleResidueReduction hMN)
    (tupleResidueReduction_surjective hMN) g

theorem uniform_tupleResidueReduction_complexMean {D : Type*}
    [Fintype D] [DecidableEq D] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (g : (D → ZMod M) → ℂ) :
    (FiniteProbabilityWeights.uniform (D → ZMod N)).complexMean
      (fun x => g (tupleResidueReduction hMN x)) =
      (FiniteProbabilityWeights.uniform (D → ZMod M)).complexMean g :=
  uniform_complexMean_surjective_hom (tupleResidueReduction hMN)
    (tupleResidueReduction_surjective hMN) g

theorem expect_tupleResidueReduction {D : Type*}
    [Fintype D] [DecidableEq D] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (g : (D → ZMod M) → ℝ) :
    (𝔼 x : D → ZMod N, g (tupleResidueReduction hMN x)) =
      𝔼 y : D → ZMod M, g y := by
  simpa only [FiniteProbabilityWeights.uniform_mean] using
    uniform_tupleResidueReduction_mean hMN g

theorem uniform_tupleResidueReduction_toPMF_map {D : Type*}
    [Fintype D] [DecidableEq D] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) :
    (FiniteProbabilityWeights.uniform (D → ZMod N)).toPMF.map (tupleResidueReduction hMN) =
      (FiniteProbabilityWeights.uniform (D → ZMod M)).toPMF := by
  rw [← FiniteProbabilityWeights.toPMF_fiberLaw,
    uniform_tupleResidueReduction_fiberLaw hMN]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open FiniteProbabilityWeights

theorem finiteWeights_prod_same_l1 {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : FiniteProbabilityWeights X) (u : FiniteProbabilityWeights Y) :
    (∑ z : X × Y, |(p.prod u).weight z - (q.prod u).weight z|) =
      ∑ x : X, |p.weight x - q.weight x| := by
  simp only [FiniteProbabilityWeights.prod, ← sub_mul, abs_mul,
    abs_of_nonneg (u.nonneg _), Fintype.sum_prod_type, ← Finset.mul_sum,
    u.total, mul_one]

def mixedResidueArrayEquiv (J D R : Type*) : ((J → R) × (D → R)) ≃ ((J ⊕ D) → R) where
  toFun p := Sum.elim p.1 p.2
  invFun f := (fun j => f (.inl j), fun d => f (.inr d))
  left_inv _ := rfl
  right_inv f := by funext t; cases t <;> rfl

private theorem uniform_pair_sum_complexMean {J D : Type*} [Fintype J] [Fintype D]
    (M : ℕ) [NeZero M] (f : ((J ⊕ D) → ZMod M) → ℂ) :
    ((uniform (J → ZMod M)).prod (uniform (D → ZMod M))).complexMean
      (fun p => f (Sum.elim p.1 p.2)) =
      (uniform ((J ⊕ D) → ZMod M)).complexMean f := by
  rw [complexMean_prod]
  simp_rw [uniform_complexMean]
  have hprod := Finset.expect_product' (Finset.univ : Finset (J → ZMod M))
    (Finset.univ : Finset (D → ZMod M)) (fun x y => f (Sum.elim x y))
  rw [Finset.univ_product_univ] at hprod
  rw [← hprod]
  exact Fintype.expect_equiv (mixedResidueArrayEquiv J D (ZMod M)) _ _ (fun _ => rfl)

theorem mixedSmoothUniform_residue_complexMean_eq {J D : Type*} [Fintype J] [Fintype D]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) (hZ : 0 < shiftedSmoothProductMass a S)
    {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (f : ((J ⊕ D) → ZMod M) → ℂ) :
    ((shiftedSmoothProductFiniteWeights a S hS hZ).prod (uniform (D → ZMod N))).complexMean
      (fun z => f (Sum.elim (fun j => (z.1.val j : ZMod M))
        (fun d => ZMod.castHom hMN (ZMod M) (z.2 d)))) =
    ((ofPMF ((shiftedSmoothProductPMF a S hS hZ).map
      (fun x j => (x j : ZMod M)))).prod (uniform (D → ZMod M))).complexMean
      (fun z => f (Sum.elim z.1 z.2)) := by
  rw [complexMean_prod, complexMean_prod]
  have hred (x : J → ZMod M) :
      (uniform (D → ZMod N)).complexMean (fun y => f (Sum.elim x
        (fun d => ZMod.castHom hMN (ZMod M) (y d)))) =
      (uniform (D → ZMod M)).complexMean (fun y => f (Sum.elim x y)) :=
    uniform_tupleResidueReduction_complexMean hMN (fun y => f (Sum.elim x y))
  simp_rw [hred]
  exact shiftedSmoothProductFiniteWeights_map_complexMean a S hS hZ
    (fun x j => (x j : ZMod M)) (fun x => (uniform (D → ZMod M)).complexMean
      (fun y => f (Sum.elim x y)))

theorem mixedSmoothUniform_residue_l1 {J D : Type*} [Fintype J] [Fintype D]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) (hZ : 0 < shiftedSmoothProductMass a S)
    (M : ℕ) [NeZero M]
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j) :
    (∑ z : (J → ZMod M) × (D → ZMod M),
      |((ofPMF ((shiftedSmoothProductPMF a S hS hZ).map
          (fun x j => (x j : ZMod M)))).prod (uniform (D → ZMod M))).weight z -
        ((uniform (J → ZMod M)).prod (uniform (D → ZMod M))).weight z|) ≤
      ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  rw [finiteWeights_prod_same_l1]
  exact shiftedSmoothProductPMF_residue_l1 a S hS hZ M hlarge

theorem mixedSmoothUniform_residue_complexMean_error {J D : Type*} [Fintype J] [Fintype D]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) (hZ : 0 < shiftedSmoothProductMass a S)
    {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j)
    (f : ((J ⊕ D) → ZMod M) → ℂ) (hf : ∀ r, ‖f r‖ ≤ 1) :
    ‖((shiftedSmoothProductFiniteWeights a S hS hZ).prod (uniform (D → ZMod N))).complexMean
      (fun z => f (Sum.elim (fun j => (z.1.val j : ZMod M))
        (fun d => ZMod.castHom hMN (ZMod M) (z.2 d)))) -
      (uniform ((J ⊕ D) → ZMod M)).complexMean f‖ ≤
      ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  rw [mixedSmoothUniform_residue_complexMean_eq a S hS hZ hMN,
    ← uniform_pair_sum_complexMean M f]
  let p : FiniteProbabilityWeights (J → ZMod M) :=
    ofPMF ((shiftedSmoothProductPMF a S hS hZ).map (fun x j => (x j : ZMod M)))
  let q : FiniteProbabilityWeights (J → ZMod M) := uniform (J → ZMod M)
  let u : FiniteProbabilityWeights (D → ZMod M) := uniform (D → ZMod M)
  let g : (J → ZMod M) × (D → ZMod M) → ℂ := fun z => f (Sum.elim z.1 z.2)
  have hg : ∀ z, ‖g z‖ ≤ 1 := fun z => hf (Sum.elim z.1 z.2)
  have htest := norm_complexMean_sub_le_weight_l1 (p.prod u) (q.prod u) g hg
  have hweight : (∑ z, |(p.prod u).weight z - (q.prod u).weight z|) ≤
      ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j :=
    mixedSmoothUniform_residue_l1 (D := D) a S hS hZ M hlarge
  exact htest.trans hweight

private theorem complexMean_indicator_eq_event {T : Type*} [Fintype T]
    (p : FiniteProbabilityWeights T) (E : T → Prop) :
    p.complexMean (fun x => if E x then (1 : ℂ) else 0) = (p.eventProbability E : ℂ) := by
  simp only [complexMean, eventProbability, mean, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem mixedSmoothUniform_residue_event_error {J D : Type*} [Fintype J] [Fintype D]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) (hZ : 0 < shiftedSmoothProductMass a S)
    {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j)
    (E : ((J ⊕ D) → ZMod M) → Prop) :
    |((shiftedSmoothProductFiniteWeights a S hS hZ).prod (uniform (D → ZMod N))).eventProbability
      (fun z => E (Sum.elim (fun j => (z.1.val j : ZMod M))
        (fun d => ZMod.castHom hMN (ZMod M) (z.2 d)))) -
      (uniform ((J ⊕ D) → ZMod M)).eventProbability E| ≤
      ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  have h := mixedSmoothUniform_residue_complexMean_error a S hS hZ hMN hlarge
    (fun r => if E r then (1 : ℂ) else 0) (fun r => by split_ifs <;> norm_num)
  rw [complexMean_indicator_eq_event, complexMean_indicator_eq_event,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  exact h

theorem mixedSmoothUniform_residue_event_error_of_width
    {J D : Type*} [Fintype J] [Fintype D]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) (hZ : 0 < shiftedSmoothProductMass a S)
    {B W η : ℝ} (hW : 0 < W) (hwidth : ∀ j, W ≤ S j)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) * B ≤ W)
    (herror : (Fintype.card J : ℝ) *
      (16 * (probabilityProfileLipschitz : ℝ) * B / W) ≤ η)
    {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N) (hM : (M : ℝ) ≤ B)
    (E : ((J ⊕ D) → ZMod M) → Prop) :
    |((shiftedSmoothProductFiniteWeights a S hS hZ).prod (uniform (D → ZMod N))).eventProbability
      (fun z => E (Sum.elim (fun j => (z.1.val j : ZMod M))
        (fun d => ZMod.castHom hMN (ZMod M) (z.2 d)))) -
      (uniform ((J ⊕ D) → ZMod M)).eventProbability E| ≤ η := by
  have hB : 0 ≤ B := (Nat.cast_nonneg M).trans hM
  have hscale (j) : 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j :=
    ((mul_le_mul_of_nonneg_left hM (by positivity)).trans hlarge).trans (hwidth j)
  apply (mixedSmoothUniform_residue_event_error a S hS hZ hMN hscale E).trans
  calc
    _ ≤ ∑ _j : J, 16 * (probabilityProfileLipschitz : ℝ) * B / W := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hM (by positivity))
        hW (hwidth j)
    _ ≤ η := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using herror

end Erdos3

end

section

namespace Erdos3

open scoped Classical

theorem FiniteProbabilityWeights.fiberLaw_comp {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z]
    (p : FiniteProbabilityWeights X) (f : X → Y) (g : Y → Z) :
    (p.fiberLaw f).fiberLaw g = p.fiberLaw (g ∘ f) := by
  apply FiniteProbabilityWeights.eq_of_weight_eq
  intro z
  change (p.fiberLaw f).mean (fun y => if g y = z then (1 : ℝ) else 0) =
    p.mean (fun x => if g (f x) = z then (1 : ℝ) else 0)
  exact p.fiberLaw_mean f _

theorem uniform_tupleResidueReduction_fiberLaw_postcompose {D Y : Type*}
    [Fintype D] [DecidableEq D] [Fintype Y]
    {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (f : (D → ZMod M) → Y) :
    (FiniteProbabilityWeights.uniform (D → ZMod N)).fiberLaw
        (fun x => f (tupleResidueReduction hMN x)) =
      (FiniteProbabilityWeights.uniform (D → ZMod M)).fiberLaw f := by
  rw [← uniform_tupleResidueReduction_fiberLaw hMN,
    FiniteProbabilityWeights.fiberLaw_comp]
  rfl

theorem tupleResidueReduction_affine {D : Type*} {M N : ℕ}
    (hMN : M ∣ N) (a x : D → ZMod N) (step : ℕ) :
    tupleResidueReduction hMN (fun d => a d + (step : ZMod N) * x d) =
      fun d => tupleResidueReduction hMN a d +
        (step : ZMod M) * tupleResidueReduction hMN x d := by
  funext d
  change ZMod.castHom hMN (ZMod M) (a d + (step : ZMod N) * x d) = _
  simp only [map_add, map_mul, map_natCast]
  rfl

theorem uniform_affine_tupleResidueReduction_fiberLaw {D : Type*}
    [Fintype D] [DecidableEq D] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (a : D → ZMod N) (step : ℕ) :
    ((FiniteProbabilityWeights.uniform (D → ZMod N)).fiberLaw
        (fun x d => a d + (step : ZMod N) * x d)).fiberLaw
          (tupleResidueReduction hMN) =
      (FiniteProbabilityWeights.uniform (D → ZMod M)).fiberLaw
        (fun y d => tupleResidueReduction hMN a d + (step : ZMod M) * y d) := by
  rw [FiniteProbabilityWeights.fiberLaw_comp]
  simp only [Function.comp_def, tupleResidueReduction_affine]
  exact uniform_tupleResidueReduction_fiberLaw_postcompose (D := D) hMN
    (fun y d => tupleResidueReduction hMN a d + (step : ZMod M) * y d)

theorem uniform_affine_tupleResidueReduction_complexMean {D : Type*}
    [Fintype D] [DecidableEq D] {M N : ℕ} [NeZero M] [NeZero N]
    (hMN : M ∣ N) (a : D → ZMod N) (step : ℕ)
    (f : (D → ZMod M) → ℂ) :
    (FiniteProbabilityWeights.uniform (D → ZMod N)).complexMean
        (fun x => f (tupleResidueReduction hMN
          (fun d => a d + (step : ZMod N) * x d))) =
      (FiniteProbabilityWeights.uniform (D → ZMod M)).complexMean
        (fun y => f (fun d => tupleResidueReduction hMN a d +
          (step : ZMod M) * y d)) := by
  simp only [tupleResidueReduction_affine]
  exact uniform_tupleResidueReduction_complexMean (D := D) hMN
    (fun y => f (fun d => tupleResidueReduction hMN a d + (step : ZMod M) * y d))

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical
open FiniteProbabilityWeights

theorem selectedPrimePower_product_dvd (S : Finset ℕ) (a : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) {N : ℕ}
    (hcover : ∀ p ∈ S, p ^ a p ∣ N) :
    (∏ p : S, p.val ^ a p) ∣ N := by
  apply Fintype.prod_dvd_of_isRelPrime
  · intro p q hpq
    exact Nat.coprime_iff_isRelPrime.mp (selectedPrimePower_coprime S a hprime hpq)
  · intro p
    exact hcover p p.property

theorem coefficientCRTEquiv_mixed_reduction {L J D : Type*} [Fintype L]
    (q : L → ℕ) (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    {N : ℕ} (hMN : (∏ l, q l) ∣ N) (x : J → ℤ) (r : D → ZMod N) :
    coefficientCRTEquiv q hq
      (Sum.elim (fun j => (x j : ZMod (∏ l, q l)))
        (fun d => ZMod.castHom hMN (ZMod (∏ l, q l)) (r d))) =
      (fun l => Sum.elim (fun j => (x j : ZMod (q l)))
        (fun d => ZMod.cast (r d))) := by
  funext l k
  cases k with
  | inl j =>
    rw [coefficientCRTEquiv_apply]
    exact map_intCast _ _
  | inr d =>
    rw [coefficientCRTEquiv_apply]
    change ZMod.castHom _ (ZMod (q l))
      (ZMod.castHom hMN (ZMod (∏ l, q l)) (r d)) = ZMod.cast (r d)
    rw [← RingHom.comp_apply, ZMod.castHom_comp, ZMod.castHom_apply]

private theorem uniform_event_fintype_congr {X : Type*} [Nonempty X]
    (i₁ i₂ : Fintype X) (E : X → Prop) :
    @eventProbability X i₁ (@uniform X i₁ inferInstance) E =
      @eventProbability X i₂ (@uniform X i₂ inferInstance) E := by
  cases Subsingleton.elim i₁ i₂
  rfl

theorem mixedSmoothUniform_primePower_event
    {J D : Type*} [Fintype J] [Fintype D] {N : ℕ} [NeZero N]
    (center width : J → ℝ) (hwidth : ∀ j, 0 < width j)
    (hZ : 0 < shiftedSmoothProductMass center width)
    (S : Finset ℕ) (a : ℕ → ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    (hcover : ∀ p ∈ S, p ^ a p ∣ N)
    [∀ p : S, NeZero (p.val ^ a p)]
    (E : ∀ p : S, ((J ⊕ D) → ZMod (p.val ^ a p)) → Prop)
    (hprob : ∀ p : S,
      (uniform ((J ⊕ D) → ZMod (p.val ^ a p))).eventProbability (E p) ≤
        1 / ((p.val ^ a p : ℕ) : ℝ) ^ 10)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (∏ p : S, p.val ^ a p) ≤ width j) :
    ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
      (uniform (D → ZMod N))).eventProbability
        (fun x => ∀ p : S, E p (Sum.elim
          (fun j => (x.1.val j : ZMod (p.val ^ a p)))
          (fun d => ZMod.cast (x.2 d)))) ≤
      1 / ((∏ p : S, p.val ^ a p : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (∏ p : S, p.val ^ a p) / width j := by
  let : NeZero (∏ p : S, p.val ^ a p) := ⟨(selectedPrimePower_nonzero S a hprime).2⟩
  let q : S → ℕ := fun p => p.val ^ a p
  let hq := selectedPrimePower_coprime S a hprime
  have hMN : (∏ p : S, q p) ∣ N := selectedPrimePower_product_dvd S a hprime hcover
  let F : ((J ⊕ D) → ZMod (∏ p : S, q p)) → Prop :=
    fun y => ∀ p : S, E p (coefficientCRTEquiv q hq y p)
  have htransfer := mixedSmoothUniform_residue_event_error center width hwidth hZ hMN hlarge F
  have hF (x : rectangularWeightIndices center width 1 × (D → ZMod N)) :
      F (Sum.elim (fun j => (x.1.val j : ZMod (∏ p : S, q p)))
        (fun d => ZMod.castHom hMN (ZMod (∏ p : S, q p)) (x.2 d))) =
      (∀ p : S, E p (Sum.elim (fun j => (x.1.val j : ZMod (p.val ^ a p)))
        (fun d => ZMod.cast (x.2 d)))) := by
    unfold F
    rw [coefficientCRTEquiv_mixed_reduction]
  simp only [hF] at htransfer
  have huniform : (uniform ((J ⊕ D) → ZMod (∏ p : S, q p))).eventProbability F ≤
      1 / ((∏ p : S, p.val ^ a p : ℕ) : ℝ) ^ 10 := by
    have hu : (uniform ((J ⊕ D) → ZMod (∏ p : S, q p))).eventProbability F =
        ∏ p : S, (uniform ((J ⊕ D) → ZMod (q p))).eventProbability (E p) := by
      convert uniform_coefficientCRT_event q hq E using 1
      · exact uniform_event_fintype_congr _ _ _
      · apply Finset.prod_congr rfl
        intro p _
        exact uniform_event_fintype_congr _ _ _
    rw [hu]
    calc
      _ ≤ ∏ p : S, 1 / ((p.val ^ a p : ℕ) : ℝ) ^ 10 :=
        Finset.prod_le_prod₀ (fun p _ => (uniform _).eventProbability_nonneg (E p))
          (fun p _ => hprob p)
      _ = _ := by
        simp only [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_pow, Nat.cast_prod]
  have hupper := (abs_le.mp htransfer).2
  dsimp only [q] at hupper huniform
  linarith only [hupper, huniform]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical
open FiniteProbabilityWeights

def mixedSmoothUniformResiduePrimeBad {J D : Type*} {N : ℕ} (P : Finset ℕ)
    (E : ∀ p : P, ∀ a : ℕ, ((J ⊕ D) → ZMod (p.val ^ a)) → Prop)
    (p a : ℕ) (x : (J → ℤ) × (D → ZMod N)) : Prop :=
  ∃ hp : p ∈ P, E ⟨p, hp⟩ a
    (Sum.elim (fun j => (x.1 j : ZMod (p ^ a))) (fun d => ZMod.cast (x.2 d)))

theorem mixedSmoothUniform_badPrimeProduct_probability
    {J D : Type*} [Fintype J] [Fintype D] {N : ℕ} [NeZero N]
    (center width : J → ℝ) (hwidth : ∀ j, 0 < width j)
    (hZ : 0 < shiftedSmoothProductMass center width)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (E : ∀ p : P, ∀ a : ℕ, ((J ⊕ D) → ZMod (p.val ^ a)) → Prop)
    {Qs Q R : ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hQs : 2 ≤ Qs) (hQ : 1 ≤ Q) (hR : 0 < R)
    (hdepth : ∀ p ∈ P, p ^ A p ≤ Q)
    (hprob : ∀ (p : P) a, 0 < a → a ≤ A p → Qs ≤ p.val ^ a →
      (uniform ((J ⊕ D) → ZMod (p.val ^ a))).eventProbability (E p a) ≤
        1 / ((p.val ^ a : ℕ) : ℝ) ^ 10)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (max Q (R ^ 2) : ℕ) ≤ width j)
    {η : ℝ} (hη : 0 ≤ η)
    (herror : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
      (max Q (R ^ 2) : ℕ) / width j) ≤ η) :
    ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
      (uniform (D → ZMod N))).eventProbability
      (fun x => smallPrimePowerCorrection Qs * R <
        ∏ p ∈ P, p ^ largestTestedBadDepth A
          (fun p a x => mixedSmoothUniformResiduePrimeBad P E p a (x.1.val, x.2)) p x) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  apply largestBadPrimeProduct_probability_bounded _ P A _ hprime hQs hQ hR hdepth hη
  intro T hTP a ha hd
  let (p : T) : NeZero (p.val ^ a p) :=
    ⟨pow_ne_zero _ (hprime p (hTP p.property)).ne_zero⟩
  let F (p : T) := E ⟨p.val, hTP p.property⟩ (a p)
  have hprod : (∏ p : T, p.val ^ a p) = ∏ p ∈ T, p ^ a p :=
    Finset.prod_coe_sort T (fun p => p ^ a p)
  have hd' : (∏ p : T, p.val ^ a p) ≤ max Q (R ^ 2) := by
    rw [hprod]
    exact hd
  have hs (j) : 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : T, p.val ^ a p) ≤ width j :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hd') (by positivity)).trans (hlarge j)
  have h := mixedSmoothUniform_primePower_event (D := D) (N := N)
    center width hwidth hZ T a (fun p hp => hprime p (hTP hp))
    (fun p hp => (pow_dvd_pow p (ha p hp).2.1).trans (hcover p (hTP hp))) F
    (fun p => hprob ⟨p.val, hTP p.property⟩ (a p) (ha p p.property).1
      (ha p p.property).2.1 (ha p p.property).2.2) hs
  have hevents :
      (fun x : rectangularWeightIndices center width 1 × (D → ZMod N) =>
        ∀ p ∈ T, mixedSmoothUniformResiduePrimeBad P E p (a p) (x.1.val, x.2)) =
      (fun x => ∀ p : T, F p
        (Sum.elim (fun j => (x.1.val j : ZMod (p.val ^ a p)))
          (fun d => ZMod.cast (x.2 d)))) := by
    funext x
    apply propext
    constructor
    · intro hx p
      obtain ⟨hp, he⟩ := hx p p.property
      exact he
    · intro hx p hp
      exact ⟨hTP hp, hx ⟨p, hp⟩⟩
  rw [hevents]
  have herr : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : T, p.val ^ a p) / width j) ≤ η := by
    apply le_trans (Finset.sum_le_sum (fun j _ => ?_)) herror
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd') (by positivity)) (hwidth j).le
  rw [hprod] at h herr
  exact h.trans (add_le_add le_rfl herr)

theorem exists_early_mixedSmoothUniform_badPrimeProduct_cutoff
    (Qs : ℕ) (hQs : 2 ≤ Qs) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (J D : Type*) [Fintype J] [Fintype D]
      (N : ℕ) [NeZero N]
      (center width : J → ℝ) (hwidth : ∀ j, 0 < width j)
      (hZ : 0 < shiftedSmoothProductMass center width)
      (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
      (E : ∀ p : P, ∀ a : ℕ, ((J ⊕ D) → ZMod (p.val ^ a)) → Prop) (Q : ℕ),
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ^ A p ∣ N) →
      1 ≤ Q → (∀ p ∈ P, p ^ A p ≤ Q) →
      (∀ (p : P) a, 0 < a → a ≤ A p → Qs ≤ p.val ^ a →
        (uniform ((J ⊕ D) → ZMod (p.val ^ a))).eventProbability (E p a) ≤
          1 / ((p.val ^ a : ℕ) : ℝ) ^ 10) →
      (∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
        (max Q (R ^ 2) : ℕ) ≤ width j) →
      (∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (max Q (R ^ 2) : ℕ) / width j) ≤
        δ / (2 * ((Q : ℝ) + (R : ℝ) ^ 2)) →
      ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
        (uniform (D → ZMod N))).eventProbability
        (fun x => smallPrimePowerCorrection Qs * R <
          ∏ p ∈ P, p ^ largestTestedBadDepth A
            (fun p a x => mixedSmoothUniformResiduePrimeBad P E p a (x.1.val, x.2)) p x) ≤ δ := by
  obtain ⟨R, hR, hradius⟩ := exists_early_badPrime_radius hδ
  refine ⟨R, hR, ?_⟩
  intro J D _ _ N _ center width hwidth hZ P A _ E Q hprime hcover hQ hdepth hprob hlarge herror
  exact (mixedSmoothUniform_badPrimeProduct_probability center width hwidth hZ P A E
    hprime hcover hQs hQ hR hdepth hprob hlarge
    (hradius Q hQ).1.le herror).trans (hradius Q hQ).2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.RationalCharacterIndividualModulus
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {O : Type*} {N : ℕ}

noncomputable def rationalCharacterIndividualModulus (qW : ℕ)
    (χ : AddChar (O → ZMod N) ℂ) : ℕ := Nat.lcm qW (orderOf χ)

theorem rationalCharacterIndividualModulus_dvd (qW : ℕ)
    (χ : AddChar (O → ZMod N) ℂ) (hW : qW ∣ N) :
    rationalCharacterIndividualModulus qW χ ∣ N :=
  Nat.lcm_dvd hW (zmod_character_order_dvd χ)

theorem rationalCharacterIndividualModulus_test_dvd (qW : ℕ)
    (χ : AddChar (O → ZMod N) ℂ) :
    qW ∣ rationalCharacterIndividualModulus qW χ := Nat.dvd_lcm_left _ _

theorem rationalCharacterIndividualModulus_order_dvd (qW : ℕ)
    (χ : AddChar (O → ZMod N) ℂ) :
    orderOf χ ∣ rationalCharacterIndividualModulus qW χ := Nat.dvd_lcm_right _ _

variable [NeZero N] (qW : ℕ) [NeZero qW] (χ : AddChar (O → ZMod N) ℂ)

theorem rationalCharacterIndividualModulus_pos :
    0 < rationalCharacterIndividualModulus qW χ :=
  Nat.lcm_pos (NeZero.pos qW) (zmod_character_order_pos χ)

noncomputable instance rationalCharacterIndividualModulus_neZero :
    NeZero (rationalCharacterIndividualModulus qW χ) :=
  ⟨(rationalCharacterIndividualModulus_pos qW χ).ne'⟩

theorem rationalCharacterIndividualModulus_le_mul {T : ℕ} (hχ : orderOf χ ≤ T) :
    rationalCharacterIndividualModulus qW χ ≤ qW * T := by
  exact (Nat.le_of_dvd (Nat.mul_pos (NeZero.pos qW) (zmod_character_order_pos χ))
    (Nat.lcm_dvd_mul qW (orderOf χ))).trans (Nat.mul_le_mul_left qW hχ)

variable (hW : qW ∣ N)

omit [NeZero qW] in
private theorem exists_rationalCharacterIndividualReduction [NeZero qW] :
    ∃ ψ : AddChar (O → ZMod (rationalCharacterIndividualModulus qW χ)) ℂ,
      characterPullback (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ hW)) ψ = χ ∧
        orderOf ψ = orderOf χ := by
  apply exists_zmodPiReduction_character (rationalCharacterIndividualModulus_dvd qW χ hW) χ
  exact orderOf_dvd_iff_pow_eq_one.mp (rationalCharacterIndividualModulus_order_dvd qW χ)

noncomputable def rationalCharacterIndividualReduction :
    AddChar (O → ZMod (rationalCharacterIndividualModulus qW χ)) ℂ :=
  (exists_rationalCharacterIndividualReduction qW χ hW).choose

theorem rationalCharacterIndividualReduction_order :
    orderOf (rationalCharacterIndividualReduction qW χ hW) = orderOf χ :=
  (exists_rationalCharacterIndividualReduction qW χ hW).choose_spec.2

theorem rationalCharacterIndividualReduction_apply (b : O → ZMod N) :
    rationalCharacterIndividualReduction qW χ hW
        (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ hW) b) = χ b :=
  congrArg (fun ψ : AddChar (O → ZMod N) ℂ => ψ b)
    (exists_rationalCharacterIndividualReduction qW χ hW).choose_spec.1

theorem rationalCharacterIndividualReduction_intCast (b : O → ℤ) :
    rationalCharacterIndividualReduction qW χ hW
        (fun o => (b o : ZMod (rationalCharacterIndividualModulus qW χ))) =
      χ (fun o => (b o : ZMod N)) := by
  have h := rationalCharacterIndividualReduction_apply qW χ hW (fun o => (b o : ZMod N))
  have hred : zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ hW)
      (fun o => (b o : ZMod N)) =
        (fun o => (b o : ZMod (rationalCharacterIndividualModulus qW χ))) := by
    funext o
    exact map_intCast (ZMod.castHom (rationalCharacterIndividualModulus_dvd qW χ hW)
      (ZMod (rationalCharacterIndividualModulus qW χ))) (b o)
  rwa [hred] at h

omit [NeZero N] [NeZero qW] in
theorem rationalCharacterIndividualModulus_reduce_test {D : Type*} (b : D → ZMod N) :
    zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ)
        (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ hW) b) =
      zmodPiReduction hW b := by
  funext o
  exact RingHom.congr_fun (ZMod.castHom_comp
    (rationalCharacterIndividualModulus_test_dvd qW χ)
    (rationalCharacterIndividualModulus_dvd qW χ hW)) (b o)

variable [Fintype O]

theorem rationalCharacterIndividualReduction_phase_uniform
    (phase : ℂ → ℂ) (test : (O → ZMod qW) → ℂ) :
    (𝔼 b : O → ZMod N, phase (χ b) * test (zmodPiReduction hW b)) =
      𝔼 b : O → ZMod (rationalCharacterIndividualModulus qW χ),
        phase (rationalCharacterIndividualReduction qW χ hW b) *
          test (zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ) b) := by
  have hu := uniform_complexMean_surjective_hom
    (zmodPiReduction (I := O) (rationalCharacterIndividualModulus_dvd qW χ hW))
    (zmodPiReduction_surjective (rationalCharacterIndividualModulus_dvd qW χ hW))
    (fun b => phase (rationalCharacterIndividualReduction qW χ hW b) *
      test (zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ) b))
  simpa only [FiniteProbabilityWeights.uniform_complexMean,
    rationalCharacterIndividualReduction_apply,
    rationalCharacterIndividualModulus_reduce_test qW χ hW]
    using hu

theorem rationalCharacterIndividualReduction_uniform
    (test : (O → ZMod qW) → ℂ) :
    (𝔼 b : O → ZMod N, χ b * test (zmodPiReduction hW b)) =
      𝔼 b : O → ZMod (rationalCharacterIndividualModulus qW χ),
        rationalCharacterIndividualReduction qW χ hW b *
          test (zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ) b) :=
  rationalCharacterIndividualReduction_phase_uniform qW χ hW id test

theorem rationalCharacterIndividualReduction_star_uniform
    (test : (O → ZMod qW) → ℂ) :
    (𝔼 b : O → ZMod N, star (χ b) * test (zmodPiReduction hW b)) =
      𝔼 b : O → ZMod (rationalCharacterIndividualModulus qW χ),
        star (rationalCharacterIndividualReduction qW χ hW b) *
          test (zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ) b) :=
  rationalCharacterIndividualReduction_phase_uniform qW χ hW star test

section Partial

variable {Aux D : Type*} [Fintype D]
variable (χ' : AddChar ((Aux ⊕ D) → ZMod N) ℂ)

theorem rationalCharacterIndividualReduction_partial_phase_uniform
    (aux : Aux → ZMod N) (phase : ℂ → ℂ) (test : (D → ZMod qW) → ℂ) :
    (𝔼 b : D → ZMod N, phase (χ' (Sum.elim aux b)) * test (zmodPiReduction hW b)) =
      𝔼 b : D → ZMod (rationalCharacterIndividualModulus qW χ'),
        phase (rationalCharacterIndividualReduction qW χ' hW
          (Sum.elim (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ' hW) aux) b)) *
            test (zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ') b) := by
  have hphase (b : D → ZMod N) :
      rationalCharacterIndividualReduction qW χ' hW
        (Sum.elim (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ' hW) aux)
          (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ' hW) b)) =
        χ' (Sum.elim aux b) := by
    have hred : zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ' hW)
        (Sum.elim aux b) =
      Sum.elim (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ' hW) aux)
        (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ' hW) b) := by
      funext o
      cases o <;> rfl
    rw [← hred]
    exact rationalCharacterIndividualReduction_apply qW χ' hW _
  have hu := uniform_complexMean_surjective_hom
    (zmodPiReduction (I := D) (rationalCharacterIndividualModulus_dvd qW χ' hW))
    (zmodPiReduction_surjective (rationalCharacterIndividualModulus_dvd qW χ' hW))
    (fun b => phase (rationalCharacterIndividualReduction qW χ' hW
      (Sum.elim (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ' hW) aux) b)) *
        test (zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ') b))
  simpa only [FiniteProbabilityWeights.uniform_complexMean, hphase,
    rationalCharacterIndividualModulus_reduce_test qW χ' hW] using hu

theorem rationalCharacterIndividualReduction_partial_star_uniform
    (aux : Aux → ZMod N) (test : (D → ZMod qW) → ℂ) :
    (𝔼 b : D → ZMod N, star (χ' (Sum.elim aux b)) * test (zmodPiReduction hW b)) =
      𝔼 b : D → ZMod (rationalCharacterIndividualModulus qW χ'),
        star (rationalCharacterIndividualReduction qW χ' hW
          (Sum.elim (zmodPiReduction (rationalCharacterIndividualModulus_dvd qW χ' hW) aux) b)) *
            test (zmodPiReduction (rationalCharacterIndividualModulus_test_dvd qW χ') b) :=
  rationalCharacterIndividualReduction_partial_phase_uniform qW hW χ' aux star test

end Partial

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ReducedTwistedSelectionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_reducedTwistedSelectionBudget (a c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (raisedNiltestBudget ((p + a) ^ a) + c) ^ c ≤ (p + C) ^ C := by
  let Q : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  let R : Polynomial ℕ := Q + (Q + 2) ^ 2 + 3
  let P : Polynomial ℕ := (R + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [P, R, Q, raisedNiltestBudget, Polynomial.eval₂_pow] using hbudget p hp

theorem le_reducedTwistedInputBudget {a : ℕ} (ha : 2 ≤ a)
    {p : ℝ} (hp : 0 ≤ p) : p ≤ (p + a) ^ a := by
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbase : 1 ≤ p + a := by linarith
  calc
    p ≤ p + a := le_add_of_nonneg_right (Nat.cast_nonneg _)
    _ = (p + a) ^ 1 := (pow_one _).symm
    _ ≤ (p + a) ^ a := pow_le_pow_right₀ hbase (by omega)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.TranslationMajorCorrelationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def translationMajorPairBudget (a : ℕ) (p : ℝ) : ℝ :=
  (raisedNiltestBudget p + (a : ℝ)) ^ a

theorem translationMajorPairBudget_controls (a : ℕ) {p : ℝ}
    (hp : 0 ≤ p) (ha : 2 ≤ a) :
    p ≤ raisedNiltestBudget p ∧
      raisedNiltestBudget p ≤ translationMajorPairBudget a p ∧
      2 ≤ translationMajorPairBudget a p := by
  have hq : (2 : ℝ) ≤ raisedNiltestBudget p := by
    unfold raisedNiltestBudget
    nlinarith [sq_nonneg (p + 2)]
  have hbase : (1 : ℝ) ≤ raisedNiltestBudget p + a := by
    linarith [Nat.cast_nonneg a (α := ℝ)]
  have hpow : raisedNiltestBudget p + a ≤ translationMajorPairBudget a p := by
    exact (pow_one (raisedNiltestBudget p + a)).symm.le.trans
      (pow_le_pow_right₀ hbase (by omega : 1 ≤ a))
  have hqr : raisedNiltestBudget p ≤ translationMajorPairBudget a p :=
    (le_add_of_nonneg_right (Nat.cast_nonneg a)).trans hpow
  exact ⟨le_raisedNiltestBudget p, hqr, hq.trans hqr⟩

theorem exists_translationMajorCorrelationBudget (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      translationMajorPairBudget a p ≤ (p + C) ^ C ∧
        (translationMajorPairBudget a p + (b : ℝ)) ^ b ≤ (p + C) ^ C := by
  let R : Polynomial ℕ :=
    (Polynomial.X + (Polynomial.X + 2) ^ 2 + 3 + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget (R + (R + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p hp
  have htotal : translationMajorPairBudget a p +
      (translationMajorPairBudget a p + (b : ℝ)) ^ b ≤ (p + C) ^ C := by
    simpa [R, translationMajorPairBudget, raisedNiltestBudget, Polynomial.eval₂_pow]
      using hbound p hp
  have hr : 0 ≤ translationMajorPairBudget a p := by
    unfold translationMajorPairBudget raisedNiltestBudget
    positivity
  have hproduct : 0 ≤ (translationMajorPairBudget a p + (b : ℝ)) ^ b := by positivity
  exact ⟨(le_add_of_nonneg_right hproduct).trans htotal,
    (le_add_of_nonneg_left hr).trans htotal⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SiteSourcePrimitiveBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def siteSourceParameter {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  canonicalScalarSourceLog m p + 4

noncomputable def siteSourceMaskLog {A : Type*} [Semiring A] (m : ℕ) (p : A) : A :=
  (m * 2 ^ (m + 1) : ℕ) * siteSourceParameter m p

theorem siteSourceParameter_bounds (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ siteSourceParameter m p ∧ p ≤ siteSourceParameter m p ∧
      p + 4 ≤ siteSourceParameter m p ∧ canonicalScalarSourceLog m p ≤ siteSourceParameter m p := by
  obtain ⟨hC, hpC⟩ := canonicalScalarSourceLog_bounds m hp
  unfold siteSourceParameter
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem siteSourceMaskLog_nonneg (m : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ siteSourceMaskLog m p :=
  mul_nonneg (Nat.cast_nonneg _) (siteSourceParameter_bounds m hp).1

theorem exists_siteSourceParameter_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → siteSourceParameter m p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := siteSourceParameter m Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, siteSourceParameter, canonicalScalarSourceLog] using hbound p hp

theorem exists_siteSourceMaskLog_bound (m : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → siteSourceMaskLog m p ≤ (p + a) ^ a := by
  let poly : Polynomial ℕ := siteSourceMaskLog m Polynomial.X
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨a, ha, ?_⟩
  intro p hp
  simpa [poly, siteSourceMaskLog, siteSourceParameter, canonicalScalarSourceLog, Polynomial.eval₂_pow] using hbound p hp

theorem canonicalScalarSourceEnvelope_le_siteParameter (m : ℕ) {M : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hM : (M : ℝ) ≤ Real.exp p) :
    canonicalScalarSourceEnvelope m M ≤ Real.exp (siteSourceParameter m p) :=
  (canonicalScalarSourceEnvelope_le_exp m hp hM).trans
    (Real.exp_le_exp.mpr (siteSourceParameter_bounds m hp).2.2.2)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.WeightedTranslationAssociatedGradedProjection
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialTranslationLie
open Module MvPolynomial

variable {σ L ι : Type*} [Fintype σ] [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L s)
    (w : σ → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (φ : L →ₗ⁅ℚ⁆ weightedSubalgebra w d)
    (hφ : ∀ j, ∀ x ∈ F.layer j, φ x ∈ (weightedFiltration w d hwd).layer j)

noncomputable def weightedTranslationGradedProjection :
    F.AssociatedGraded →ₗ⁅ℚ⁆ weightedSubalgebra w d :=
  F.homogeneousGradedProjection (weightedFiltration w d hwd)
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw) φ hφ

variable (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))

theorem weightedTranslationGradedProjection_basis_base (i : ι) (a : σ) :
    (weightedTranslationGradedProjection F w d hw hwd φ hφ
      (F.associatedGradedBasis b ω hF i)).val.base a =
      if ω i = w a then (φ (b i)).val.base a else 0 := by
  simpa only [weightedTranslationGradedProjection, weightedBasis_repr_inl, weightedBasisGrade_inl] using
    F.homogeneousGradedProjection_basis_repr (weightedFiltration w d hwd)
      (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd)
      (weightedBasis_homogeneous_brackets w d hw) φ hφ b ω hF i (Sum.inl a)

theorem weightedTranslationGradedProjection_basis_coeff (i : ι)
    (a : {a : σ →₀ ℕ | Finsupp.weight w a < d}) :
    (weightedTranslationGradedProjection F w d hw hwd φ hφ
      (F.associatedGradedBasis b ω hF i)).val.polynomial.coeff a.val =
      if ω i = d - Finsupp.weight w a.val then (φ (b i)).val.polynomial.coeff a.val else 0 := by
  simpa only [weightedTranslationGradedProjection, weightedBasis_repr_inr, weightedBasisGrade_inr] using
    F.homogeneousGradedProjection_basis_repr (weightedFiltration w d hwd)
      (weightedBasis w d hw) (weightedBasisGrade w d)
      (weightedFiltration_layer_eq_span w d hw hwd)
      (weightedBasis_homogeneous_brackets w d hw) φ hφ b ω hF i (Sum.inr a)

theorem weightedTranslationGradedProjection_image_graded
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (hW : BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule) :
    BasisGradedSubmodule (weightedBasis w d hw) (weightedBasisGrade w d)
      (W.map (weightedTranslationGradedProjection F w d hw hwd φ hφ)).toSubmodule :=
  F.homogeneousGradedProjection_image_graded (weightedFiltration w d hwd)
    (weightedBasis w d hw) (weightedBasisGrade w d)
    (weightedFiltration_layer_eq_span w d hw hwd)
    (weightedBasis_homogeneous_brackets w d hw) φ hφ b ω hF W hW

end Erdos3.PolynomialTranslationLie

end

end OAI
end

