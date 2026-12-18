import Mathlib

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.CovolumeFactorBounds
noncomputable section
namespace OAI

section

namespace Erdos3

theorem covolume_index_graph_bounds {a I E C d : ℝ}
    (hd : 0 < d) (ha : 1 / d ≤ a) (hI : 1 ≤ I) (hE : 1 ≤ E)
    (hprod : a * I * E ≤ C) : a ≤ C ∧ I ≤ C * d ∧ E ≤ C * d := by
  have ha0 : 0 ≤ a := (one_div_pos.mpr hd).le.trans ha
  have hI0 : 0 ≤ I := zero_le_one.trans hI
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have haI : a * I ≤ C :=
    (le_mul_of_one_le_right (mul_nonneg ha0 hI0) hE).trans hprod
  have haE : a * E ≤ C := by
    calc
      a * E ≤ (a * I) * E := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right ha0 hI) hE0
      _ ≤ C := hprod
  refine ⟨(le_mul_of_one_le_right ha0 hI).trans haI, ?_, ?_⟩
  · apply (div_le_iff₀ hd).mp
    calc
      I / d = (1 / d) * I := by ring
      _ ≤ a * I := mul_le_mul_of_nonneg_right ha hI0
      _ ≤ C := haI
  · apply (div_le_iff₀ hd).mp
    calc
      E / d = (1 / d) * E := by ring
      _ ≤ a * E := mul_le_mul_of_nonneg_right ha hE0
      _ ≤ C := haE

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HorizontalPivotExclusion
noncomputable section
namespace OAI

section

namespace Erdos3

theorem pivots_lt_of_weighted_bound {m k : ℕ}
    (p : Fin k → Fin m) (hp : Function.Injective p)
    (w : Fin m → ℝ) (hw : ∀ i, 1 ≤ w i)
    (l : ℕ) (hl : 0 < l) (a : ℕ) (T C v : ℝ)
    (hfar : ∀ i, a ≤ i.val → T ≤ w i)
    (hlower : 1 / (l : ℝ) ^ k * (∏ i, w (p i)) ≤ v)
    (hupper : v ≤ C) (hlarge : C * (l : ℝ) ^ m < T) :
    ∀ i, (p i).val < a := by
  have hkm : k ≤ m := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective p hp
  have hlr : (0 : ℝ) < l := by exact_mod_cast hl
  have hpow : 0 < (l : ℝ) ^ k := pow_pos hlr _
  have hprod : (∏ i, w (p i)) / (l : ℝ) ^ k ≤ C := by
    simpa only [one_div, div_eq_mul_inv, mul_one, mul_comm] using hlower.trans hupper
  have hC : 0 ≤ C := (div_nonneg
    (Finset.prod_nonneg (fun i _ => zero_le_one.trans (hw (p i)))) hpow.le).trans hprod
  have hprodm : (∏ i, w (p i)) ≤ C * (l : ℝ) ^ m := by
    apply ((div_le_iff₀ hpow).mp hprod).trans
    apply mul_le_mul_of_nonneg_left _ hC
    exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_iff.mpr hl) hkm
  intro j
  by_contra hj
  have hsingle : w (p j) ≤ ∏ i, w (p i) := by
    have h := Finset.prod_le_prod_of_subset_of_one_le₀
      (f := fun i => w (p i)) (Finset.subset_univ ({j} : Finset (Fin k)))
      (fun i _ => zero_le_one.trans (hw (p i))) (fun i _ _ => hw (p i))
    simpa only [Finset.prod_singleton] using h
  exact (not_le_of_gt hlarge) ((hfar (p j) (Nat.le_of_not_gt hj)).trans (hsingle.trans hprodm))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BaseChangeCoordinateProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem baseChange_coordinate_eq
    {V W ι κ : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (b : Basis ι ℚ V) (c : Basis κ ℚ W) (P : V →ₗ[ℚ] W) (r : κ → ι)
    (hP : ∀ x i, c.repr (P x) i = b.repr x (r i))
    (x : ℝ ⊗[ℚ] V) (i : κ) :
    (c.baseChange ℝ).repr (P.baseChange ℝ x) i = (b.baseChange ℝ).repr x (r i) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul t x =>
    rw [LinearMap.baseChange_tmul, Basis.baseChange_repr_tmul,
      Basis.baseChange_repr_tmul, hP]

theorem baseChange_coordinate_projector_repr
    {V W ι : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (b : Basis ι ℚ V) (P : V →ₗ[ℚ] W) (S : W →ₗ[ℚ] V)
    (p : ι → Prop) [DecidablePred p]
    (hproj : ∀ x i, b.repr (S (P x)) i = if p i then b.repr x i else 0)
    (x : ℝ ⊗[ℚ] V) (i : ι) :
    (b.baseChange ℝ).repr (S.baseChange ℝ (P.baseChange ℝ x)) i =
      if p i then (b.baseChange ℝ).repr x i else 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply] at *
    rw [hx, hy]
    split_ifs <;> simp
  | tmul r x =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      Basis.baseChange_repr_tmul, Basis.baseChange_repr_tmul, hproj]
    split_ifs <;> simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.IndependentColumnsMinor
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem independent_columns_of_nonzero_row_minor {K ι : Type*} [Field K] {k : ℕ}
    (Q : Matrix ι (Fin k) K) (p : Fin k → ι) (hp : (Q.submatrix p id).det ≠ 0) :
    LinearIndependent K Q.col := by
  apply Matrix.mulVec_injective_iff.mp
  intro x y hxy
  apply Matrix.mulVec_injective_of_isUnit
    ((Q.submatrix p id).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp))
  funext i
  exact congrFun hxy (p i)

theorem independent_columns_of_identity_minor {K ι : Type*} [Field K] {k : ℕ}
    (Q : Matrix ι (Fin k) K) (p : Fin k → ι) (hp : Q.submatrix p id = 1) :
    LinearIndependent K Q.col := by
  apply independent_columns_of_nonzero_row_minor Q p
  rw [hp, Matrix.det_one]
  exact one_ne_zero

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.TaggedSubmoduleBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {R T : Type*} [Semiring R] {J I : T → Type*}

def taggedSubmodule (U : ∀ t, Submodule R (J t → R)) : Submodule R ((Σ t, J t) → R) where
  carrier := {x | ∀ t, (fun j => x ⟨t, j⟩) ∈ U t}
  zero_mem' := fun t => (U t).zero_mem
  add_mem' := fun hx hy t => (U t).add_mem (hx t) (hy t)
  smul_mem' := fun c _ hx t => (U t).smul_mem c (hx t)

@[simp]
theorem mem_taggedSubmodule (U : ∀ t, Submodule R (J t → R)) (x : (Σ t, J t) → R) :
    x ∈ taggedSubmodule U ↔ ∀ t, (fun j => x ⟨t, j⟩) ∈ U t := Iff.rfl

def taggedSubmoduleEquiv (U : ∀ t, Submodule R (J t → R)) :
    (∀ t, U t) ≃ₗ[R] taggedSubmodule U where
  toFun x := ⟨fun j => (x j.1 : J j.1 → R) j.2, fun t => (x t).property⟩
  invFun x := fun t => ⟨fun j => (x : (Σ t, J t) → R) ⟨t, j⟩, x.property t⟩
  left_inv x := by
    funext t
    apply Subtype.ext
    rfl
  right_inv x := by
    apply Subtype.ext
    funext j
    rfl
  map_add' x y := rfl
  map_smul' c x := rfl

@[simp]
theorem taggedSubmoduleEquiv_apply (U : ∀ t, Submodule R (J t → R))
    (x : ∀ t, U t) (t : T) (j : J t) :
    (taggedSubmoduleEquiv U x : (Σ t, J t) → R) ⟨t, j⟩ = (x t : J t → R) j := rfl

@[simp]
theorem taggedSubmoduleEquiv_symm_apply (U : ∀ t, Submodule R (J t → R))
    (x : taggedSubmodule U) (t : T) (j : J t) :
    ((taggedSubmoduleEquiv U).symm x t : J t → R) j =
      (x : (Σ t, J t) → R) ⟨t, j⟩ := rfl

variable [Fintype T]

noncomputable def taggedSubmoduleBasis (U : ∀ t, Submodule R (J t → R))
    (b : ∀ t, Basis (I t) R (U t)) : Basis (Σ t, I t) R (taggedSubmodule U) :=
  (Pi.basis b).map (taggedSubmoduleEquiv U)

theorem taggedSubmoduleBasis_apply [DecidableEq T]
    (U : ∀ t, Submodule R (J t → R)) (b : ∀ t, Basis (I t) R (U t))
    (t : T) (i : I t) (t' : T) (j : J t') :
    (taggedSubmoduleBasis U b ⟨t, i⟩ : (Σ t, J t) → R) ⟨t', j⟩ =
      ((Pi.single (M := fun t => U t) t (b t i) t' : U t') : J t' → R) j := by
  rw [taggedSubmoduleBasis, Basis.map_apply, Pi.basis_apply]
  rfl

@[simp]
theorem taggedSubmoduleBasis_same
    (U : ∀ t, Submodule R (J t → R)) (b : ∀ t, Basis (I t) R (U t))
    (t : T) (i : I t) (j : J t) :
    (taggedSubmoduleBasis U b ⟨t, i⟩ : (Σ t, J t) → R) ⟨t, j⟩ = (b t i : J t → R) j := by
  classical
  rw [taggedSubmoduleBasis_apply, Pi.single_eq_same]

theorem taggedSubmoduleBasis_of_ne
    (U : ∀ t, Submodule R (J t → R)) (b : ∀ t, Basis (I t) R (U t))
    (t : T) (i : I t) (t' : T) (j : J t') (h : t' ≠ t) :
    (taggedSubmoduleBasis U b ⟨t, i⟩ : (Σ t, J t) → R) ⟨t', j⟩ = 0 := by
  classical
  rw [taggedSubmoduleBasis_apply, Pi.single_eq_of_ne h]
  rfl

theorem taggedSubmoduleBasis_repr
    (U : ∀ t, Submodule R (J t → R)) (b : ∀ t, Basis (I t) R (U t))
    (x : taggedSubmodule U) (t : T) (i : I t) :
    (taggedSubmoduleBasis U b).repr x ⟨t, i⟩ =
      (b t).repr ((taggedSubmoduleEquiv U).symm x t) i := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedLinearBounds
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem weighted_linear_bound_of_unit {E F ι κ : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : Basis ι ℝ E) (f : Basis κ ℝ F) (W : ι → ℝ) (V : κ → ℝ)
    (Φ : E →ₗ[ℝ] F) (C : ℝ)
    (hΦ : ∀ x, (∀ i, |e.repr x i| ≤ 1 / W i) → ∀ j, |f.repr (Φ x) j| ≤ C / V j)
    {M : ℝ} (hM : 0 ≤ M) (x : E) (hx : ∀ i, |e.repr x i| ≤ M / W i) :
    ∀ j, |f.repr (Φ x) j| ≤ C * M / V j := by
  by_cases hzero : M = 0
  · have hxi : x = 0 := by
      apply e.repr.injective
      ext i
      have hi : |e.repr x i| ≤ 0 := by simpa only [hzero, zero_div] using hx i
      simpa only [map_zero, Finsupp.zero_apply] using (abs_nonpos_iff.mp hi)
    intro j
    simp only [hxi, map_zero, Finsupp.zero_apply, abs_zero, hzero, mul_zero, zero_div, le_refl]
  · have hpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hzero)
    let y : E := M⁻¹ • x
    have hy : ∀ i, |e.repr y i| ≤ 1 / W i := by
      intro i
      change |e.repr (M⁻¹ • x) i| ≤ _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
      calc
        _ ≤ M⁻¹ * (M / W i) := mul_le_mul_of_nonneg_left (hx i) (inv_pos.mpr hpos).le
        _ = _ := by field_simp
    have hxy : x = M • y := by simp only [y, smul_smul, mul_inv_cancel₀ hzero, one_smul]
    intro j
    rw [hxy, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpos]
    calc
      _ ≤ M * (C / V j) := mul_le_mul_of_nonneg_left (hΦ y hy j) hM
      _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BlockQuotientTriangular
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

variable {K ι κ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [DecidableEq κ]

theorem block_quotient_unitriangular (ω : ι → ℕ) (ν : κ → ℕ)
    (D : Matrix κ ι K) (M : Matrix ι ι K) (S : Matrix ι κ K)
    (hD : ∀ k i, ν k ≠ ω i → D k i = 0)
    (hS : ∀ i k, ω i ≠ ν k → S i k = 0)
    (hDS : D * S = 1)
    (hM : ∀ i j, ω i ≤ ω j → M i j = (1 : Matrix ι ι K) i j)
    (a b : κ) (hab : ν a ≤ ν b) :
    (D * M * S) a b = (1 : Matrix κ κ K) a b := by
  have he : (D * M * S) a b = (D * (1 : Matrix ι ι K) * S) a b := by
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : ω j = ν b
    · apply congrArg (fun x => x * S j b)
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : ν a = ω i
      · rw [hM i j (by omega)]
      · rw [hD a i hi, zero_mul, zero_mul]
    · rw [hS j b hj, mul_zero, mul_zero]
  rw [he, Matrix.mul_one, hDS]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SplitPreimageSpanning
noncomputable section
namespace OAI

section

namespace Erdos3

variable {R V W ι κ : Type*} [Field R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

theorem comap_eq_section_image_sup_kernel (P : V →ₗ[R] W) (S : W →ₗ[R] V)
    (hS : ∀ x, P (S x) = x) (U : Submodule R W) :
    U.comap P = U.map S ⊔ LinearMap.ker P := by
  ext x
  constructor
  · intro hx
    apply Submodule.mem_sup.mpr
    refine ⟨S (P x), ⟨P x, hx, rfl⟩, x - S (P x), ?_, ?_⟩
    · change P (x - S (P x)) = 0
      rw [map_sub, hS, sub_self]
    · abel
  · intro hx
    obtain ⟨a, ⟨y, hy, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
    change P (S y + b) ∈ U
    rw [map_add, hS, show P b = 0 from hb, add_zero]
    exact hy

theorem span_range_sumElim (v : ι → V) (w : κ → V) :
    Submodule.span R (Set.range (Sum.elim v w)) =
      Submodule.span R (Set.range v) ⊔ Submodule.span R (Set.range w) := by
  have he : Set.range (Sum.elim v w) = Set.range v ∪ Set.range w := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  rw [he, Submodule.span_union]

theorem split_preimage_spanning (P : V →ₗ[R] W) (S : W →ₗ[R] V)
    (hS : ∀ x, P (S x) = x) (U : Submodule R W)
    (v : ι → W) (hv : Submodule.span R (Set.range v) = U)
    (k : κ → V) (hk : Submodule.span R (Set.range k) = LinearMap.ker P) :
    Submodule.span R (Set.range (Sum.elim (fun i => S (v i)) k)) = U.comap P := by
  rw [span_range_sumElim, hk, comap_eq_section_image_sup_kernel P S hS, ← hv,
    Submodule.map_span]
  congr 1
  exact congrArg (Submodule.span R) (Set.range_comp S v)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexPolarization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def polarizationPhase : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

noncomputable def polarizationWeight (k : Fin 4) : ℂ := polarizationPhase k / 4

theorem polarizationPhase_norm (k : Fin 4) : ‖polarizationPhase k‖ = 1 := by
  fin_cases k <;> norm_num [polarizationPhase]

theorem polarizationWeight_norm (k : Fin 4) : ‖polarizationWeight k‖ = (1 : ℝ) / 4 := by
  simp only [polarizationWeight, norm_div, polarizationPhase_norm]
  norm_num

theorem polarizationWeight_cost : (∑ k, ‖polarizationWeight k‖) = 1 := by
  simp only [polarizationWeight_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem complex_mixed_polarization (a b c d : ℂ) :
    a * star d = ∑ k, polarizationWeight k *
      ((a + polarizationPhase k * b) * star (c + polarizationPhase k * d)) := by
  norm_num [Fin.sum_univ_succ, polarizationWeight, polarizationPhase,
    star_add, star_mul, Complex.star_def]
  ring_nf
  norm_num [Complex.I_sq]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.NativeLocalPivotVerticalBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem nativeLocalPivotVertical_inverse_precision_le_exp
    {pLocal r q : ℝ} (hbudget : pLocal + r + 1 ≤ q) :
    (Real.exp (-pLocal) * Real.exp (-r) / 2)⁻¹ ≤ Real.exp q := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hinv : (Real.exp (-pLocal) * Real.exp (-r) / 2)⁻¹ =
      2 * Real.exp (pLocal + r) := by
    rw [← Real.exp_add, ← neg_add, Real.exp_neg]
    simp [div_eq_mul_inv, mul_comm]
  rw [hinv]
  calc
    2 * Real.exp (pLocal + r) ≤ Real.exp 1 * Real.exp (pLocal + r) :=
      mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
    _ = Real.exp (1 + (pLocal + r)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp q := Real.exp_le_exp.mpr (by linarith)

theorem nativeLocalPivotVertical_restore_correlation
    {c delta B x : ℝ} (hc : 0 < c)
    (h : c * delta / (2 * Real.exp B) ≤ c * x) :
    delta / (2 * Real.exp B) ≤ x := by
  rw [mul_div_assoc] at h
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CappedDistanceReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def cappedDistanceTest {X : Type*} [PseudoMetricSpace X] (a x : X) : ℂ :=
  (min 1 (dist a x) : ℝ)

theorem cappedDistanceTest_unit_interval {X : Type*} [PseudoMetricSpace X] (a x : X) :
    (cappedDistanceTest a x).im = 0 ∧ 0 ≤ (cappedDistanceTest a x).re ∧
      (cappedDistanceTest a x).re ≤ 1 :=
  ⟨rfl, le_min zero_le_one dist_nonneg, min_le_left _ _⟩

theorem cappedDistanceTest_lipschitz {X : Type*} [PseudoMetricSpace X] (a : X) :
    LipschitzWith 1 (cappedDistanceTest a) := by
  unfold cappedDistanceTest
  simpa only [one_mul, Function.comp_def] using
    Complex.isometry_ofReal.lipschitzWith.comp ((LipschitzWith.dist_right a).const_min 1)

theorem local_dist_le_of_positive_reconstruction {A X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : A → X) (g : A → Y) (L : ℝ≥0)
    (hrec : ∀ a : X, ∃ (v : Y → ℂ) (K : ℝ≥0), K ≤ L ∧ LipschitzWith K v ∧
      ∀ x, v (g x) = cappedDistanceTest a (f x))
    (x y : A) (hnear : (L : ℝ) * dist (g x) (g y) < 1) :
    dist (f x) (f y) ≤ L * dist (g x) (g y) := by
  obtain ⟨v, K, hK, hv, heval⟩ := hrec (f x)
  have hmin : min 1 (dist (f x) (f y)) ≤ (L : ℝ) * dist (g x) (g y) := by
    have h := hv.dist_le_mul (g y) (g x)
    rw [heval, heval] at h
    simpa only [cappedDistanceTest, dist_self, min_eq_right zero_le_one,
      Complex.ofReal_zero, dist_zero_right, dist_zero_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_min zero_le_one dist_nonneg), dist_comm] using
      h.trans (mul_le_mul_of_nonneg_right (show (K : ℝ) ≤ L from hK) dist_nonneg)
  have hdist : dist (f x) (f y) < 1 := by
    by_contra h
    rw [min_eq_left (le_of_not_gt h)] at hmin
    linarith
  simpa only [min_eq_right hdist.le] using hmin

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerIntervalOverlap
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerIco_card (c len : ℕ) :
    (Finset.Ico (c : ℤ) (c + len)).card = len := by
  simp

theorem integerIco_subset_range (c len N : ℕ) (hN : c + len ≤ N) :
    Finset.Ico (c : ℤ) (c + len) ⊆ Finset.Ico (0 : ℤ) N := by
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := Finset.mem_Ico.mp hx
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

theorem integerIco_intersection (c₁ l₁ c₂ l₂ N : ℕ)
    (hN₁ : c₁ + l₁ ≤ N) (hN₂ : c₂ + l₂ ≤ N)
    (hne : (Finset.Ico (c₁ : ℤ) (c₁ + l₁) ∩ Finset.Ico (c₂ : ℤ) (c₂ + l₂)).Nonempty) :
    ∃ c len : ℕ, 0 < len ∧ c + len ≤ N ∧ len ≤ l₁ ∧ len ≤ l₂ ∧
      Finset.Ico (c₁ : ℤ) (c₁ + l₁) ∩ Finset.Ico (c₂ : ℤ) (c₂ + l₂) =
        Finset.Ico (c : ℤ) (c + len) := by
  let c := max c₁ c₂
  let e := min (c₁ + l₁) (c₂ + l₂)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
  obtain ⟨hx₁₀, hx₁₁⟩ := Finset.mem_Ico.mp hx₁
  obtain ⟨hx₂₀, hx₂₁⟩ := Finset.mem_Ico.mp hx₂
  have hce : c < e := by dsimp [c, e]; omega
  have heq : c + (e - c) = e := by omega
  refine ⟨c, e - c, by omega, ?_, ?_, ?_, ?_⟩
  · dsimp [e] at heq
    omega
  · dsimp [c, e]
    omega
  · dsimp [c, e]
    omega
  · ext y
    simp only [Finset.mem_inter, Finset.mem_Ico]
    dsimp [c, e] at *
    omega

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteTripleAssembly
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem assemble_triple_fibers {G : Type*} (A : Finset G) (P : A → Finset (G × G)) :
    ∃ Q : Finset (G × G × G), Q.card = ∑ a : A, (P a).card ∧
      ∀ t, t ∈ Q ↔ ∃ a : A, a.val = t.1 ∧ t.2 ∈ P a := by
  classical
  let e : (Σ _ : A, G × G) ↪ G × G × G := {
    toFun := fun t => (t.1.val, t.2)
    inj' := by
      rintro ⟨a, u⟩ ⟨b, v⟩ h
      have hab : a = b := Subtype.ext (congrArg Prod.fst h)
      have huv : u = v := congrArg Prod.snd h
      cases hab
      cases huv
      rfl }
  refine ⟨(Finset.univ.sigma P).map e, ?_, ?_⟩
  · simp only [Finset.card_map, Finset.card_sigma]
  · intro t
    constructor
    · intro ht
      obtain ⟨⟨a, u⟩, hau, heq⟩ := Finset.mem_map.mp ht
      have ha := (Finset.mem_sigma.mp hau).2
      exact ⟨a, congrArg Prod.fst heq, (congrArg Prod.snd heq) ▸ ha⟩
    · rintro ⟨a, ha, ht⟩
      apply Finset.mem_map.mpr
      refine ⟨⟨a, t.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
      exact Prod.ext ha rfl

theorem dense_triple_fibers {G : Type*} [Fintype G]
    (A : Finset G) (P : A → Finset (G × G)) {α β : ℝ}
    (hβ : 0 ≤ β) (hA : α * (Fintype.card G : ℝ) ≤ A.card)
    (hP : ∀ a : A, β * (Fintype.card G : ℝ) ^ 2 ≤ (P a).card) :
    ∃ Q : Finset (G × G × G),
      α * β * (Fintype.card G : ℝ) ^ 3 ≤ (Q.card : ℝ) ∧
      ∀ t, t ∈ Q ↔ ∃ a : A, a.val = t.1 ∧ t.2 ∈ P a := by
  obtain ⟨Q, hcard, hmem⟩ := assemble_triple_fibers A P
  refine ⟨Q, ?_, hmem⟩
  calc
    _ = (α * Fintype.card G) * (β * (Fintype.card G : ℝ) ^ 2) := by ring
    _ ≤ (A.card : ℝ) * (β * (Fintype.card G : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hA (mul_nonneg hβ (sq_nonneg _))
    _ = ∑ _a : A, β * (Fintype.card G : ℝ) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ ∑ a : A, ((P a).card : ℝ) := Finset.sum_le_sum (fun a _ => hP a)
    _ = (Q.card : ℝ) := by rw [hcard, Nat.cast_sum]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteFourPointAnchors
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_dense_pair_slice {A B : Type*} [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (T : Finset (A × B)) {δ : ℝ} (hδ : 0 < δ)
    (hsize : δ * Fintype.card A * Fintype.card B ≤ (T.card : ℝ)) :
    ∃ (a : A) (S : Finset B), S.Nonempty ∧
      δ * Fintype.card B ≤ (S.card : ℝ) ∧ ∀ b ∈ S, (a, b) ∈ T := by
  classical
  have hcount : Fintype.card A • (δ * Fintype.card B) ≤ (Fintype.card T : ℝ) := by
    simpa only [nsmul_eq_mul, Fintype.card_coe, mul_left_comm, mul_assoc] using hsize
  obtain ⟨a, ha⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (fun t : T => t.val.1) hcount
  let F := Finset.univ.filter (fun t : T => t.val.1 = a)
  let e : F ↪ B := {
    toFun := fun t => t.val.val.2
    inj' := by
      intro u v huv
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext ((Finset.mem_filter.mp u.property).2.trans
        (Finset.mem_filter.mp v.property).2.symm) huv }
  let S := Finset.univ.map e
  have hS : δ * Fintype.card B ≤ (S.card : ℝ) := by
    simpa only [S, Finset.card_map, Finset.card_univ, Fintype.card_coe] using ha
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have hpos : (0 : ℝ) < S.card := (mul_pos hδ hB).trans_le hS
  refine ⟨a, S, Finset.card_pos.mp (by exact_mod_cast hpos), hS, ?_⟩
  intro b hb
  obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hb
  change (a, t.val.val.2) ∈ T
  rw [← (Finset.mem_filter.mp t.property).2]
  exact t.val.property

end Erdos3

end

section

namespace Erdos3

variable (G : Type*) [AddCommGroup G]

def fourSparse12Equiv : (G × G × G) ≃ (G × G) × G where
  toFun t := ((t.2.2, t.2.1), t.2.1 - t.1)
  invFun u := (u.1.2 - u.2, u.1.2, u.1.1)
  left_inv := by rintro ⟨a, b, c⟩; simp
  right_inv := by rintro ⟨⟨a, b⟩, h⟩; simp

def fourSparse13Equiv : (G × G × G) ≃ (G × G) × G where
  toFun t := ((t.2.2, t.2.2 - t.1), t.2.1 - t.1)
  invFun u := (u.1.1 - u.1.2, u.2 + (u.1.1 - u.1.2), u.1.1)
  left_inv := by rintro ⟨a, b, c⟩; simp
  right_inv := by rintro ⟨⟨a, b⟩, h⟩; simp

variable {G} [Fintype G]

theorem exists_dense_four_sparse12_slice (T : Finset (G × G × G)) {δ : ℝ}
    (hδ : 0 < δ) (hsize : δ * (Fintype.card G : ℝ) ^ 3 ≤ T.card) :
    ∃ (a b : G) (S : Finset G), S.Nonempty ∧
      δ * Fintype.card G ≤ (S.card : ℝ) ∧ ∀ h ∈ S, (b - h, b, a) ∈ T := by
  classical
  let e := fourSparse12Equiv G
  have hnew : δ * Fintype.card (G × G) * Fintype.card G ≤
      ((T.map e.toEmbedding).card : ℝ) := by
    rw [Finset.card_map, Fintype.card_prod, Nat.cast_mul]
    convert hsize using 1
    ring
  obtain ⟨⟨a, b⟩, S, hS, hSsize, hmem⟩ := exists_dense_pair_slice (T.map e.toEmbedding) hδ hnew
  refine ⟨a, b, S, hS, hSsize, ?_⟩
  intro h hh
  obtain ⟨t, ht, he⟩ := Finset.mem_map.mp (hmem h hh)
  have hinv : e.symm ((a, b), h) = t := by
    rw [← he]
    exact e.symm_apply_apply t
  change e.symm ((a, b), h) ∈ T
  rwa [hinv]

theorem exists_dense_four_sparse13_slice (T : Finset (G × G × G)) {δ : ℝ}
    (hδ : 0 < δ) (hsize : δ * (Fintype.card G : ℝ) ^ 3 ≤ T.card) :
    ∃ (a b : G) (S : Finset G), S.Nonempty ∧
      δ * Fintype.card G ≤ (S.card : ℝ) ∧ ∀ h ∈ S, (a - b, h + (a - b), a) ∈ T := by
  classical
  let e := fourSparse13Equiv G
  have hnew : δ * Fintype.card (G × G) * Fintype.card G ≤
      ((T.map e.toEmbedding).card : ℝ) := by
    rw [Finset.card_map, Fintype.card_prod, Nat.cast_mul]
    convert hsize using 1
    ring
  obtain ⟨⟨a, b⟩, S, hS, hSsize, hmem⟩ := exists_dense_pair_slice (T.map e.toEmbedding) hδ hnew
  refine ⟨a, b, S, hS, hSsize, ?_⟩
  intro h hh
  obtain ⟨t, ht, he⟩ := Finset.mem_map.mp (hmem h hh)
  have hinv : e.symm ((a, b), h) = t := by
    rw [← he]
    exact e.symm_apply_apply t
  change e.symm ((a, b), h) ∈ T
  rwa [hinv]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelLiftChart
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G H X : Type*} [AddCommGroup G] [AddCommGroup H]
variable (C : G →+ H) (s : X → G) (q : X → H)

theorem kernelLiftChart_injOn (hproj : ∀ x, C (s x) = q x)
    {S : Set X} (hq : Set.InjOn q S) :
    Set.InjOn (fun p : X × C.ker => s p.1 + p.2.val) (S ×ˢ Set.univ) := by
  intro x hx y hy he
  change s x.1 + x.2.val = s y.1 + y.2.val at he
  have hkx : C x.2.val = 0 := x.2.property
  have hky : C y.2.val = 0 := y.2.property
  have hb : q x.1 = q y.1 := by
    have ht := congrArg C he
    simpa only [map_add, hproj, hkx, hky, add_zero] using ht
  have hxy : x.1 = y.1 := hq hx.1 hy.1 hb
  apply Prod.ext hxy
  apply Subtype.ext
  rw [hxy] at he
  exact add_left_cancel he

theorem kernelLiftChart_image (hproj : ∀ x, C (s x) = q x) (S : Set X) :
    (fun p : X × C.ker => s p.1 + p.2.val) '' (S ×ˢ Set.univ) = C ⁻¹' (q '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.1, hx.1, ?_⟩
    have hk : C x.2.val = 0 := x.2.property
    simp only [map_add, hproj, hk, add_zero]
  · rintro ⟨x, hx, hxy⟩
    have hk : y - s x ∈ C.ker := by
      change C (y - s x) = 0
      rw [map_sub, hproj, ← hxy, sub_self]
    refine ⟨(x, ⟨y - s x, hk⟩), ⟨hx, Set.mem_univ _⟩, ?_⟩
    change s x + (y - s x) = y
    rw [← add_sub_assoc, add_sub_cancel_left]

theorem kernelLiftChart_relabel_injOn {R : Type*} (e : R ≃ C.ker)
    (hproj : ∀ x, C (s x) = q x) {S : Set X} (hq : Set.InjOn q S) :
    Set.InjOn (fun p : X × R => s p.1 + (e p.2).val) (S ×ˢ Set.univ) := by
  intro x hx y hy he
  have hp := kernelLiftChart_injOn C s q hproj hq
    (show (x.1, e x.2) ∈ S ×ˢ Set.univ from ⟨hx.1, Set.mem_univ _⟩)
    (show (y.1, e y.2) ∈ S ×ˢ Set.univ from ⟨hy.1, Set.mem_univ _⟩) he
  exact Prod.ext (congrArg (fun z : X × C.ker => z.1) hp)
    (e.injective (congrArg (fun z : X × C.ker => z.2) hp))

theorem kernelLiftChart_relabel_image {R : Type*} (e : R ≃ C.ker)
    (hproj : ∀ x, C (s x) = q x) (S : Set X) :
    (fun p : X × R => s p.1 + (e p.2).val) '' (S ×ˢ Set.univ) = C ⁻¹' (q '' S) := by
  rw [← kernelLiftChart_image C s q hproj S]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1, e x.2), ⟨hx.1, Set.mem_univ _⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x.1, e.symm x.2), ⟨hx.1, Set.mem_univ _⟩, by simp only [e.apply_symm_apply]⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.SigmaFiniteProductMeasure
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem sigmaFiniteProductMeasure_flatten {D : Type*} [Fintype D] {I : D → Type*}
    [∀ d, Fintype (I d)] {X : (Σ d, I d) → Type*}
    [∀ s, MeasurableSpace (X s)] (μ : ∀ s, Measure (X s)) [∀ s, SigmaFinite (μ s)] :
    (Measure.pi (fun d => Measure.pi (fun i => μ ⟨d, i⟩))).map
      (fun x (s : Σ d, I d) => x s.1 s.2) = Measure.pi μ := by
  have hm : Measurable (fun (x : ∀ d i, X ⟨d, i⟩) (s : Σ d, I d) => x s.1 s.2) :=
    Measurable.of_eval (fun s => (measurable_pi_apply s.2).comp (measurable_pi_apply s.1))
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have he : (fun (x : ∀ d i, X ⟨d, i⟩) (s : Σ d, I d) => x s.1 s.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun d => Set.univ.pi (fun i => s ⟨d, i⟩)) := by
    ext x
    constructor
    · intro hx d _ i _
      exact hx ⟨d, i⟩ (Set.mem_univ _)
    · intro hx t _
      exact hx t.1 (Set.mem_univ _) t.2 (Set.mem_univ _)
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.FiniteSamplingMoment
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicMZ

open Finset Fintype Nat

variable {ι : Type*} {A : Finset ι} {m n : ℕ}

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

lemma step_one (hA : A.Nonempty) (f : ι → ℝ) (a : Fin n → ι)
    (hf : ∀ i, ∑ a ∈ A ^^ n, f (a i) = 0) :
    |∑ i, f (a i)| ^ (m + 1) ≤
      (∑ b ∈ A ^^ n, |∑ i, (f (a i) - f (b i))| ^ (m + 1)) / #A ^ n := by
  let B := A ^^ n
  calc
    |∑ i, f (a i)| ^ (m + 1) =
        |∑ i, (f (a i) - (∑ b ∈ B, f (b i)) / #B)| ^ (m + 1) := by
      simp only [B, hf, sub_zero, zero_div]
    _ = |(∑ b ∈ B, ∑ i, (f (a i) - f (b i))) / #B| ^ (m + 1) := by
      simp only [sum_sub_distrib]
      rw [sum_const, sub_div, sum_comm, sum_div, nsmul_eq_mul, card_piFinset, prod_const,
        Finset.card_univ, Fintype.card_fin, Nat.cast_pow, mul_div_cancel_left₀]
      positivity
    _ = |∑ b ∈ B, ∑ i, (f (a i) - f (b i))| ^ (m + 1) / #B ^ (m + 1) := by
      rw [abs_div, div_pow, Nat.abs_cast]
    _ ≤ (∑ b ∈ B, |∑ i, (f (a i) - f (b i))|) ^ (m + 1) / #B ^ (m + 1) := by
      gcongr
      exact IsAbsoluteValue.abv_sum _ _ _
    _ = (∑ b ∈ B, |∑ i, (f (a i) - f (b i))|) ^ (m + 1) / #B ^ m / #B := by
      rw [div_div, ← _root_.pow_succ]
    _ ≤ (∑ b ∈ B, |∑ i, (f (a i) - f (b i))| ^ (m + 1)) / #B := by
      gcongr
      exact pow_sum_div_card_le_sum_pow (fun _ _ ↦ abs_nonneg _) _
    _ = _ := by simp [B]

lemma step_one' (hA : A.Nonempty) (f : ι → ℝ)
    (hf : ∀ i, ∑ a ∈ A ^^ n, f (a i) = 0) (m : ℕ) (a : Fin n → ι) :
    |∑ i, f (a i)| ^ m ≤
      (∑ b ∈ A ^^ n, |∑ i, (f (a i) - f (b i))| ^ m) / #A ^ n := by
  cases m
  · simp only [_root_.pow_zero, sum_const, prod_const, Nat.smul_one_eq_cast,
      Finset.card_fin, card_piFinset, ← Nat.cast_pow]
    rw [div_self]
    rw [Nat.cast_ne_zero, ← pos_iff_ne_zero]
    exact pow_pos (Finset.card_pos.2 hA) _
  exact step_one hA f a hf

lemma step_two_aux (A : Finset ι) (f : ι → ℝ) (ε : Fin n → ℝ)
    (hε : ε ∈ ({-1, 1} : Finset ℝ) ^^ n) (g : (Fin n → ℝ) → ℝ) :
    ∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n, g (ε * (f ∘ a - f ∘ b)) =
      ∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n, g (f ∘ a - f ∘ b) := by
  rw [← sum_product', ← sum_product']
  let swapper : (Fin n → ι) × (Fin n → ι) → (Fin n → ι) × (Fin n → ι) := by
    intro xy
    exact (fun i ↦ if ε i = 1 then xy.1 i else xy.2 i,
      fun i ↦ if ε i = 1 then xy.2 i else xy.1 i)
  have h₁ : ∀ a ∈ (A ^^ n) ×ˢ (A ^^ n), swapper a ∈ (A ^^ n) ×ˢ (A ^^ n) := by
    simp only [mem_product, mem_piFinset, ← forall_and, swapper]
    intro a h i
    split_ifs
    · exact h i
    · exact (h i).symm
  have h₂ : ∀ a ∈ (A ^^ n) ×ˢ (A ^^ n), swapper (swapper a) = a := fun a _ ↦ by
    ext <;> simp only [swapper] <;> split_ifs <;> rfl
  refine sum_nbij' swapper swapper h₁ h₁ h₂ h₂ ?_
  rintro ⟨a, b⟩ _
  congr with i : 1
  simp only [mem_piFinset, mem_insert, mem_singleton] at hε
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, swapper]
  split_ifs with h
  · simp [h]
  rw [(hε i).resolve_right h]
  ring

lemma step_two (f : ι → ℝ) :
    ∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n, (∑ i, (f (a i) - f (b i))) ^ (2 * m) =
      2⁻¹ ^ n * ∑ ε ∈ ({-1, 1} : Finset ℝ) ^^ n,
        ∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n,
          (∑ i, ε i * (f (a i) - f (b i))) ^ (2 * m) := by
  let B := A ^^ n
  have h : ∀ ε ∈ ({-1, 1} : Finset ℝ) ^^ n,
      ∑ a ∈ B, ∑ b ∈ B, (∑ i, ε i * (f (a i) - f (b i))) ^ (2 * m) =
        ∑ a ∈ B, ∑ b ∈ B, (∑ i, (f (a i) - f (b i))) ^ (2 * m) :=
    fun ε hε ↦ step_two_aux A f _ hε fun z : Fin n → ℝ ↦ univ.sum z ^ (2 * m)
  rw [Finset.sum_congr rfl h, sum_const, card_piFinset_const, card_pair, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_two, inv_pow, inv_mul_cancel_left₀]
  · positivity
  · norm_num

lemma step_three (f : ι → ℝ) :
    ∑ ε ∈ ({-1, 1} : Finset ℝ) ^^ n,
      ∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n,
        (∑ i, ε i * (f (a i) - f (b i))) ^ (2 * m) =
      ∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n, ∑ k ∈ piAntidiag univ (2 * m),
        (multinomial univ k * ∏ t, (f (a t) - f (b t)) ^ k t) *
          ∑ ε ∈ ({-1, 1} : Finset ℝ) ^^ n, ∏ t, ε t ^ k t := by
  simp only [@sum_comm _ _ (Fin n → ℝ) _ _ (A ^^ n), sum_pow_eq_sum_piAntidiag]
  refine sum_congr rfl fun a _ ↦ ?_
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [mul_pow, prod_mul_distrib, @sum_comm _ _ (Fin n → ℝ), ← mul_sum, ← sum_mul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, mul_right_comm]

lemma step_four {k : Fin n → ℕ} :
    ∑ ε ∈ ({-1, 1} : Finset ℝ) ^^ n, ∏ t, ε t ^ k t =
      2 ^ n * ite (∀ i, Even (k i)) 1 0 := by
  calc
    _ = ∏ i, ∑ j ∈ ({-1, 1} : Finset ℝ), j ^ k i := by rw [← sum_prod_piFinset]
    _ = ∏ i, if Even (k i) then 2 else 0 := by
      congr with i
      split_ifs <;> simp_all [sum_pair (show (-1 : ℝ) ≠ 1 by norm_num), one_add_one_eq_two]
    _ = _ := by simp [Fintype.prod_ite_zero]

lemma step_six {f : ι → ℝ} {a b : Fin n → ι} :
    ∑ k ∈ piAntidiag univ m,
        (multinomial univ fun a ↦ 2 * k a : ℝ) *
          ∏ i, (f (a i) - f (b i)) ^ (2 * k i) ≤
      m ^ m * (∑ i, (f (a i) - f (b i)) ^ 2) ^ m := by
  rw [sum_pow_eq_sum_piAntidiag, mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  rw [mem_piAntidiag] at hk
  simp only [← mul_assoc, pow_mul]
  gcongr
  norm_cast
  refine multinomial_two_mul_le_mul_multinomial.trans ?_
  rw [hk.1]

lemma step_seven {f : ι → ℝ} {a b : Fin n → ι} :
    m ^ m * (∑ i, (f (a i) - f (b i)) ^ 2 : ℝ) ^ m ≤
      m ^ m * 2 ^ m * (∑ i, (f (a i) ^ 2 + f (b i) ^ 2)) ^ m := by
  rw [← mul_pow, ← mul_pow, ← mul_pow, mul_assoc, mul_sum _ _ (2 : ℝ)]
  gcongr with i
  exact add_sq_le.trans_eq (by simp)

lemma step_eight {f : ι → ℝ} {a b : Fin n → ι} :
    m ^ m * 2 ^ m * (∑ i, (f (a i) ^ 2 + f (b i) ^ 2)) ^ m ≤
      m ^ m * 2 ^ (m + (m - 1)) *
        ((∑ i, f (a i) ^ 2) ^ m + (∑ i, f (b i) ^ 2) ^ m) := by
  rw [pow_add, ← mul_assoc _ _ (2 ^ _), mul_assoc _ (2 ^ (m - 1)), sum_add_distrib]
  gcongr
  refine add_pow_le ?_ ?_ m <;> positivity

lemma end_step {f : ι → ℝ} (hm : 1 ≤ m) (hA : A.Nonempty) :
    (∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n, ∑ k ∈ piAntidiag univ m,
      ↑(multinomial univ fun i ↦ 2 * k i) *
        ∏ t, (f (a t) - f (b t)) ^ (2 * k t)) / #A ^ n ≤
      (4 * m) ^ m * ∑ a ∈ A ^^ n, (∑ i, f (a i) ^ 2) ^ m := by
  let B := A ^^ n
  calc
    (∑ a ∈ B, ∑ b ∈ B, ∑ k ∈ piAntidiag univ m,
      (multinomial univ fun i ↦ 2 * k i : ℝ) *
        ∏ t, (f (a t) - f (b t)) ^ (2 * k t)) / #A ^ n ≤
      (∑ a ∈ B, ∑ b ∈ B, m ^ m * 2 ^ (m + (m - 1)) *
        ((∑ i, f (a i) ^ 2) ^ m + (∑ i, f (b i) ^ 2) ^ m) : ℝ) / #A ^ n := by
        gcongr
        exact step_six.trans <| step_seven.trans step_eight
    _ = _ := by
      simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      rw [← mul_add, ← two_mul, ← mul_assoc 2, ← mul_assoc 2, mul_right_comm 2,
        ← _root_.pow_succ', add_assoc, Nat.sub_add_cancel hm, pow_add, ← mul_pow, ← mul_pow,
        card_piFinset, prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
        mul_div_cancel_left₀]
      · norm_num
        dsimp [B]
      · positivity

namespace Real

attribute [-instance] decidableForallFin

theorem marcinkiewicz_zygmund' (m : ℕ) (f : ι → ℝ)
    (hf : ∀ i, ∑ a ∈ A ^^ n, f (a i) = 0) :
    ∑ a ∈ A ^^ n, (∑ i, f (a i)) ^ (2 * m) ≤
      (4 * m) ^ m * ∑ a ∈ A ^^ n, (∑ i, f (a i) ^ 2) ^ m := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  have hm' : 1 ≤ m := by rwa [Nat.succ_le_iff]
  obtain rfl | hA := A.eq_empty_or_nonempty
  · cases n <;> cases m <;> simp
  let B := A ^^ n
  calc
    ∑ a ∈ B, (∑ i, f (a i)) ^ (2 * m) ≤
        ∑ a ∈ A ^^ n,
          (∑ b ∈ B, |∑ i, (f (a i) - f (b i))| ^ (2 * m)) / #A ^ n := by
      gcongr
      simpa [pow_mul, sq_abs] using step_one' hA f hf (2 * m) _
    _ = (∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n,
        ∑ k ∈ piAntidiag univ (2 * m) with ∀ i, 2 ∣ k i,
          multinomial univ (fun i ↦ k i) * ∏ t, (f (a t) - f (b t)) ^ k t) / #A ^ n := by
      rw [← sum_div]
      simp_rw [pow_abs_two_mul]
      rw [step_two, step_three, mul_comm, inv_pow, ← div_eq_mul_inv, div_div]
      simp only [step_four, mul_ite, mul_zero, mul_one, ← sum_filter, ← sum_mul,
        even_iff_two_dvd]
      rw [mul_comm, mul_div_mul_left]
      positivity
    _ = (∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n,
        ∑ k ∈ (piAntidiag univ m).map
          ⟨(2 • ·), fun _ _ h ↦ funext fun i ↦
            mul_right_injective₀ two_ne_zero (congr_fun h i)⟩,
          multinomial univ (fun i ↦ k i) * ∏ t, (f (a t) - f (b t)) ^ k t) / #A ^ n := by
      rw [map_nsmul_piAntidiag_univ m (ι := Fin n) (n := 2) two_ne_zero]
    _ = (∑ a ∈ A ^^ n, ∑ b ∈ A ^^ n, ∑ k ∈ piAntidiag univ m,
        multinomial univ (fun i ↦ 2 * k i) *
          ∏ t, (f (a t) - f (b t)) ^ (2 * k t)) / #A ^ n := by
      simp
    _ ≤ _ := end_step hm' hA

theorem marcinkiewicz_zygmund (hm : m ≠ 0) (f : ι → ℝ)
    (hf : ∀ i, ∑ a ∈ A ^^ n, f (a i) = 0) :
    ∑ a ∈ A ^^ n, (∑ i, f (a i)) ^ (2 * m) ≤
      (4 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ A ^^ n, ∑ i, f (a i) ^ (2 * m) := by
  obtain _ | m := m
  · simp at hm
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  calc
    ∑ a ∈ A ^^ n, (∑ i, f (a i)) ^ (2 * (m + 1)) ≤
        (4 * ↑(m + 1)) ^ (m + 1) *
          ∑ a ∈ A ^^ n, (∑ i, f (a i) ^ 2) ^ (m + 1) :=
      marcinkiewicz_zygmund' _ f hf
    _ ≤ (4 * ↑(m + 1)) ^ (m + 1) *
        (∑ a ∈ A ^^ n, n ^ m * ∑ i, f (a i) ^ (2 * (m + 1))) := by
      gcongr with a
      rw [← div_le_iff₀' (by positivity)]
      simpa only [Finset.card_fin, pow_mul] using
        pow_sum_div_card_le_sum_pow (f := fun i ↦ f (a i) ^ 2)
          (s := univ) (fun i _ ↦ by positivity) m
    _ ≤ (4 * ↑(m + 1)) ^ (m + 1) * n ^ m *
        ∑ a ∈ A ^^ n, ∑ i, f (a i) ^ (2 * (m + 1)) := by
      simp_rw [mul_assoc, mul_sum]
      rfl

end Real

namespace RCLike

variable {𝕜 : Type*} [RCLike 𝕜]

theorem marcinkiewicz_zygmund (hm : m ≠ 0) (f : ι → 𝕜)
    (hf : ∀ i, ∑ a ∈ A ^^ n, f (a i) = 0) :
    ∑ a ∈ A ^^ n, ‖∑ i, f (a i)‖ ^ (2 * m) ≤
      (8 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ A ^^ n, ∑ i, ‖f (a i)‖ ^ (2 * m) := by
  let f₁ x : ℝ := _root_.RCLike.re (f x)
  let f₂ x : ℝ := _root_.RCLike.im (f x)
  let B := A ^^ n
  have hf₁ i : ∑ a ∈ B, f₁ (a i) = 0 := by rw [← map_sum, hf, map_zero]
  have hf₂ i : ∑ a ∈ B, f₂ (a i) = 0 := by rw [← map_sum, hf, map_zero]
  have h₁ := Real.marcinkiewicz_zygmund hm _ hf₁
  have h₂ := Real.marcinkiewicz_zygmund hm _ hf₂
  dsimp [f₁, f₂] at h₁ h₂
  simp only [pow_mul, RCLike.norm_sq_eq_def, ← sq, map_sum, map_sum]
  calc
    ∑ a ∈ B, ((∑ i, _root_.RCLike.re (f (a i))) ^ 2 +
        (∑ i, _root_.RCLike.im (f (a i))) ^ 2) ^ m ≤
        ∑ a ∈ B, 2 ^ (m - 1) *
          (((∑ i, _root_.RCLike.re (f (a i))) ^ 2) ^ m +
            ((∑ i, _root_.RCLike.im (f (a i))) ^ 2) ^ m) := by
      gcongr with a
      apply add_pow_le <;> positivity
    _ = 2 ^ (m - 1) *
        (∑ a ∈ B, (∑ i, _root_.RCLike.re (f (a i))) ^ (2 * m) +
          ∑ a ∈ B, (∑ i, _root_.RCLike.im (f (a i))) ^ (2 * m)) := by
      simp only [← sum_add_distrib, mul_sum, pow_mul]
    _ ≤ 2 ^ (m - 1) *
        ((4 * m) ^ m * n ^ (m - 1) *
            ∑ a ∈ B, ∑ i, _root_.RCLike.re (f (a i)) ^ (2 * m) +
          (4 * m) ^ m * n ^ (m - 1) *
            ∑ a ∈ B, ∑ i, _root_.RCLike.im (f (a i)) ^ (2 * m)) := by
      gcongr
    _ = 2 ^ (m - 1) * ((4 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ B, ∑ i,
          (_root_.RCLike.re (f (a i)) ^ (2 * m) +
            _root_.RCLike.im (f (a i)) ^ (2 * m))) := by
      simp_rw [sum_add_distrib, mul_add]
    _ ≤ 2 ^ (m - 1) * ((4 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ B, ∑ i,
          2 * (_root_.RCLike.re (f (a i)) ^ 2 +
            _root_.RCLike.im (f (a i)) ^ 2) ^ m) := by
      simp_rw [pow_mul]
      gcongr
      apply pow_add_pow_le' <;> positivity
    _ = (8 * m) ^ m * n ^ (m - 1) *
        ∑ a ∈ B, ∑ i,
          (_root_.RCLike.re (f (a i)) ^ 2 +
            _root_.RCLike.im (f (a i)) ^ 2) ^ m := by
      simp_rw [← mul_sum, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow,
        ← pow_sub_one_mul hm (2 : ℝ)]
      ring

end RCLike

end Erdos3.CyclicMZ

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalShiftFiber
noncomputable section
namespace OAI

section

namespace Erdos3

open Finset Fintype
open scoped BigOperators Pointwise

namespace CyclicCrootSisask

variable {N k m : ℕ} [NeZero N]

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

section LargeShifts

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {A S : Finset G} {r : ℕ}

omit [Fintype G] in
lemma bigShifts_step_one (L : Finset (Fin r → G)) (hr : r ≠ 0) :
    ∑ x ∈ L + S.piDiag (Fin r), ∑ l ∈ L, ∑ s ∈ S.piDiag (Fin r),
        (if l + s = x then 1 else 0) = L.card * S.card := by
  simp only [@Finset.sum_comm _ _ _ _ (L + _), Finset.sum_ite_eq]
  rw [Finset.sum_const_nat]
  intro l hl
  have := Fin.pos_iff_nonempty.1 (pos_iff_ne_zero.2 hr)
  rw [Finset.sum_const_nat, mul_one, Finset.card_piDiag]
  exact fun s hs ↦ ite_eq_left (Finset.add_mem_add hl hs)

lemma reindex_shift_count (L : Finset (Fin r → G)) (hr : r ≠ 0)
    (hL : L.Nonempty) (l₁ : Fin r → G) :
    ∑ l₂ ∈ L, ite (l₁ - l₂ ∈ (Finset.univ : Finset G).piDiag (Fin r)) 1 0 =
      ((Finset.univ : Finset G).filter fun t ↦ (l₁ - fun _ ↦ t) ∈ L).card := by
  calc
    _ = ∑ l₂ ∈ L, ∑ t : G, ite ((l₁ - fun _ ↦ t) = l₂) 1 0 := by
      refine Finset.sum_congr rfl fun l₂ _hl₂ ↦ ?_
      rw [Fintype.sum_ite_eq_ite_exists]
      · simp only [Finset.mem_piDiag, Finset.mem_univ, eq_sub_iff_add_eq, true_and,
          sub_eq_iff_eq_add', @eq_comm _ l₁]
        rfl
      rintro i j hij rfl
      cases r
      · simp at hr
      · simpa using congr_fun hij 0
    _ = ((Finset.univ : Finset G).filter fun t ↦ (l₁ - fun _ ↦ t) ∈ L).card := by
      simp only [Finset.sum_comm, Finset.sum_ite_eq, Finset.card_eq_sum_ones,
        Finset.sum_filter]

lemma bigShifts_step_two (L : Finset (Fin r → G)) (hr : r ≠ 0) :
    (∑ x ∈ L + S.piDiag (Fin r), ∑ l ∈ L, ∑ s ∈ S.piDiag (Fin r),
        ite (l + s = x) (1 : ℝ) 0) ^ 2 ≤
      ((L + S.piDiag (Fin r)).card : ℝ) * (S.card : ℝ) *
        ∑ l₁ ∈ L, ∑ l₂ ∈ L,
          ite (l₁ - l₂ ∈ (Finset.univ : Finset G).piDiag (Fin r)) (1 : ℝ) 0 := by
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  simp_rw [sq, Finset.sum_mul, @Finset.sum_comm _ _ _ _ (L + S.piDiag (Fin r)),
    boole_mul, Finset.sum_ite_eq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have erase_membership : ∀ f : (Fin r → G) → (Fin r → G) → ℝ,
      ∑ x ∈ L, ∑ y ∈ S.piDiag (Fin r),
          (if x + y ∈ L + S.piDiag (Fin r) then f x y else 0) =
        ∑ x ∈ L, ∑ y ∈ S.piDiag (Fin r), f x y := by
    refine fun f ↦ Finset.sum_congr rfl fun x hx ↦ ?_
    exact Finset.sum_congr rfl fun y hy ↦ ite_eq_left (Finset.add_mem_add hx hy)
  rw [erase_membership]
  have count_identity (x y : Fin r → G) :
      ∑ s₁ ∈ S.piDiag (Fin r), ∑ s₂ ∈ S.piDiag (Fin r),
          ite (y + s₂ = x + s₁) (1 : ℝ) 0 =
        ite (x - y ∈ (Finset.univ : Finset G).piDiag (Fin r)) 1 0 *
          ∑ s₁ ∈ S.piDiag (Fin r), ∑ s₂ ∈ S.piDiag (Fin r),
            ite (s₂ = x + s₁ - y) 1 0 := by
    simp_rw [mul_sum, boole_mul, ← ite_and]
    refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
    refine Finset.sum_congr rfl fun s₂ hs₂ ↦ ?_
    refine if_congr ?_ rfl rfl
    rw [eq_sub_iff_add_eq', and_iff_right_of_imp]
    intro h
    simp only [Finset.mem_piDiag] at hs₁ hs₂
    have hxy : x - y = s₂ - s₁ := by
      rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm]
    rw [hxy]
    obtain ⟨i, -, rfl⟩ := hs₁
    obtain ⟨j, -, rfl⟩ := hs₂
    exact Finset.mem_image.2 ⟨j - i, Finset.mem_univ _, rfl⟩
  simp_rw [@Finset.sum_comm _ _ _ _ (S.piDiag (Fin r)) L, count_identity,
    Finset.sum_ite_eq']
  have hbound :
      ∑ x ∈ L, ∑ y ∈ L,
          ite (x - y ∈ (Finset.univ : Finset G).piDiag (Fin r)) (1 : ℝ) 0 *
            ∑ z ∈ S.piDiag (Fin r), ite (x + z - y ∈ S.piDiag (Fin r)) 1 0 ≤
        ∑ x ∈ L, ∑ y ∈ L,
          ite (x - y ∈ (Finset.univ : Finset G).piDiag (Fin r)) (1 : ℝ) 0 *
            (S.card : ℝ) := by
    refine Finset.sum_le_sum fun l₁ _ ↦ Finset.sum_le_sum fun l₂ _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by split_ifs <;> norm_num)
    refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans_eq ?_
    · intro z _
      split_ifs <;> norm_num
    have := Fin.pos_iff_nonempty.1 (pos_iff_ne_zero.2 hr)
    rw [Finset.card_piDiag]
    simp only [nsmul_one]
  refine hbound.trans ?_
  simp_rw [← Finset.sum_mul, mul_comm]
  rfl

theorem bigShifts (A S : Finset G) (L : Finset (Fin r → G)) (hr : r ≠ 0)
    (hLne : L.Nonempty) (hL : L ⊆ A ^^ r) :
    ∃ a : Fin r → G, a ∈ L ∧
      L.card * S.card ≤ (A + S).card ^ r *
        ((Finset.univ : Finset G).filter fun t ↦ (a - fun _ ↦ t) ∈ L).card := by
  rcases S.eq_empty_or_nonempty with (rfl | hSne)
  · simpa [Finset.Nonempty, Set.Nonempty] using hLne
  have hSpos : 0 < S.card := by rwa [Finset.card_pos]
  have hsumcard : (L + S.piDiag (Fin r)).card ≤ (A + S).card ^ r := by
    refine (Finset.card_le_card (Finset.add_subset_add_right hL)).trans ?_
    rw [← Fintype.card_piFinset_const]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_add, Finset.mem_piDiag, Fintype.mem_piFinset,
      exists_exists_and_eq_and] at hi ⊢
    obtain ⟨y, hy, a, ha, rfl⟩ := hi
    intro j
    exact ⟨y j, hy _, a, ha, rfl⟩
  rsuffices ⟨a, ha, h⟩ : ∃ a ∈ L,
      L.card * S.card ≤ (L + S.piDiag (Fin r)).card *
        ((Finset.univ : Finset G).filter fun t ↦ (a - fun _ ↦ t) ∈ L).card
  · exact ⟨a, ha, h.trans (Nat.mul_le_mul_right _ hsumcard)⟩
  clear! A
  have hsquare : L.card ^ 2 * S.card ≤
      (L + S.piDiag (Fin r)).card *
        ∑ l₁ ∈ L, ∑ l₂ ∈ L,
          ite (l₁ - l₂ ∈ (Finset.univ : Finset G).piDiag (Fin r)) 1 0 := by
    refine Nat.le_of_mul_le_mul_left ?_ hSpos
    rw [mul_comm, mul_assoc, ← sq, ← mul_pow, mul_left_comm, ← mul_assoc,
      ← bigShifts_step_one L hr]
    exact_mod_cast @bigShifts_step_two G _ _ _ _ _ L hr
  simp only [reindex_shift_count L hr hLne] at hsquare
  rw [sq, mul_assoc, ← smul_eq_mul, mul_sum] at hsquare
  rw [← Finset.sum_const] at hsquare
  exact Finset.exists_le_of_sum_le hLne hsquare

end LargeShifts

noncomputable def setAverageTranslate
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  (∑ a ∈ A, f (x - a)) / A.card

noncomputable def centeredTranslate
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x a : ZMod N) : ℝ :=
  f (x - a) - setAverageTranslate A f x

noncomputable def sampleDeviation
    (A : Finset (ZMod N)) (f : ZMod N → ℝ)
    (a : Fin k → ZMod N) (x : ZMod N) : ℝ :=
  ∑ i, centeredTranslate A f x (a i)

omit [NeZero N] in
lemma sum_centeredTranslate_eq_zero
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ) (x : ZMod N) :
    ∑ a ∈ A, centeredTranslate A f x a = 0 := by
  have hcard : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hA
  unfold centeredTranslate setAverageTranslate
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp
  ring

omit [NeZero N] in

theorem pointwise_sampleDeviation_moment
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    (hm : m ≠ 0) (x : ZMod N) :
    ∑ a ∈ A ^^ k, |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ A ^^ k, ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
  let g : ZMod N → ℝ := centeredTranslate A f x
  have hg : ∀ i, ∑ a ∈ A ^^ k, g (a i) = 0 := by
    intro i
    rw [Fintype.sum_piFinset_apply]
    rw [show ∑ b ∈ A, g b = 0 by
      simpa [g] using sum_centeredTranslate_eq_zero hA f x]
    simp
  have h := Erdos3.CyclicMZ.RCLike.marcinkiewicz_zygmund
    (A := A) (n := k) hm g hg
  simpa only [Real.norm_eq_abs, sampleDeviation, g] using h

theorem global_sampleDeviation_moment
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    (hm : m ≠ 0) :
    ∑ a ∈ A ^^ k, ∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ A ^^ k, ∑ x : ZMod N, ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
  rw [Finset.sum_comm]
  calc
    ∑ x : ZMod N, ∑ a ∈ A ^^ k, |sampleDeviation A f a x| ^ (2 * m) ≤
        ∑ x : ZMod N, (8 * m) ^ m * k ^ (m - 1) *
          ∑ a ∈ A ^^ k, ∑ i,
            |centeredTranslate A f x (a i)| ^ (2 * m) := by
      exact Finset.sum_le_sum fun x _ ↦ pointwise_sampleDeviation_moment hA f hm x
    _ = (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ A ^^ k, ∑ x : ZMod N, ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]

omit [NeZero N] in

lemma abs_setAverageTranslate_le
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    {M : ℝ} (_ : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) (x : ZMod N) :
    |setAverageTranslate A f x| ≤ M := by
  have hcard : (0 : ℝ) < A.card := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hsum : ∑ a ∈ A, |f (x - a)| ≤ ∑ _a ∈ A, M := by
    exact Finset.sum_le_sum fun a _ ↦ hf (x - a)
  unfold setAverageTranslate
  calc
    |(∑ a ∈ A, f (x - a)) / (A.card : ℝ)| =
        |∑ a ∈ A, f (x - a)| / (A.card : ℝ) := by
      rw [abs_div, abs_of_pos hcard]
    _ ≤ (∑ a ∈ A, |f (x - a)|) / (A.card : ℝ) := by
      gcongr
      exact abs_sum_le_sum_abs _ _
    _ ≤ (∑ _a ∈ A, M) / (A.card : ℝ) := by gcongr
    _ = M := by
      rw [Finset.sum_const, nsmul_eq_mul]
      field_simp

omit [NeZero N] in

lemma abs_centeredTranslate_le
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) (x a : ZMod N) :
    |centeredTranslate A f x a| ≤ 2 * M := by
  unfold centeredTranslate
  calc
    |f (x - a) - setAverageTranslate A f x| ≤
        |f (x - a)| + |setAverageTranslate A f x| := abs_sub _ _
    _ ≤ M + M := add_le_add (hf (x - a))
      (abs_setAverageTranslate_le hA f hM hf x)
    _ = 2 * M := by ring

theorem global_sampleDeviation_moment_of_bounded
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x, |f x| ≤ M) (hm : m ≠ 0) :
    ∑ a ∈ A ^^ k, ∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) *
        (A.card : ℝ) ^ k * N * k * (2 * M) ^ (2 * m) := by
  refine (global_sampleDeviation_moment (k := k) hA f hm).trans ?_
  calc
    (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ A ^^ k, ∑ x : ZMod N, ∑ i,
          |centeredTranslate A f x (a i)| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) *
        ∑ a ∈ A ^^ k, ∑ _x : ZMod N, ∑ _i : Fin k,
          (2 * M) ^ (2 * m) := by
      apply mul_le_mul_of_nonneg_left
      · refine Finset.sum_le_sum fun a _ha ↦ ?_
        refine Finset.sum_le_sum fun x _hx ↦ ?_
        refine Finset.sum_le_sum fun i _hi ↦ ?_
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_centeredTranslate_le hA f hM hf x (a i)) _
      · positivity
    _ = (8 * m) ^ m * k ^ (m - 1) *
        (A.card : ℝ) ^ k * N * k * (2 * M) ^ (2 * m) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        Fintype.card_fin, Fintype.card_piFinset_const, ZMod.card, Nat.cast_pow]
      ring_nf

lemma markov_card_good
    {ι : Type*} {S : Finset ι} {g : ι → ℝ} {c ε : ℝ}
    (hc : 0 < c) (hg : ∀ a ∈ S, 0 ≤ g a)
    (h : ∑ a ∈ S, g a ≤ ε * c * S.card) :
    (1 - ε) * S.card ≤ (S.filter fun a ↦ g a ≤ c).card := by
  classical
  have hbad := h.trans'
    (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun a ↦ ¬g a ≤ c) S) fun i hi _ ↦ hg i hi)
  have hcount :=
    (Finset.card_nsmul_le_sum (S.filter fun a ↦ ¬g a ≤ c) g c
      (by simp +contextual [le_of_lt])).trans hbad
  rw [nsmul_eq_mul, mul_right_comm] at hcount
  have hcount' := le_of_mul_le_mul_right hcount hc
  rw [Finset.filter_not, Finset.cast_card_sdiff (Finset.filter_subset _ _)] at hcount'
  linarith

noncomputable def goodSamples
    (A : Finset (ZMod N)) (f : ZMod N → ℝ) (k m : ℕ) (C : ℝ) :
    Finset (Fin k → ZMod N) :=
  (A ^^ k).filter fun a ↦
    (∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m)) ≤ C

lemma mem_goodSamples
    {A : Finset (ZMod N)} {f : ZMod N → ℝ} {C : ℝ}
    {a : Fin k → ZMod N} :
    a ∈ goodSamples A f k m C ↔
      a ∈ A ^^ k ∧
        (∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m)) ≤ C := by
  simp [goodSamples]

theorem half_samples_are_good
    {A : Finset (ZMod N)} (hA : A.Nonempty) (f : ZMod N → ℝ)
    {M : ℝ} (hM : 0 < M) (hf : ∀ x, |f x| ≤ M)
    (hm : m ≠ 0) (hk : k ≠ 0) :
    (A.card : ℝ) ^ k / 2 ≤
      (goodSamples A f k m
        (2 * ((8 * m) ^ m * k ^ (m - 1) * N * k *
          (2 * M) ^ (2 * m)))).card := by
  let Q : ℝ := (8 * m) ^ m * k ^ (m - 1) * N * k * (2 * M) ^ (2 * m)
  let C : ℝ := 2 * Q
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hNpos : (0 : ℝ) < N := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hQ : 0 < Q := by
    dsimp only [Q]
    positivity
  have htotal := global_sampleDeviation_moment_of_bounded
    (k := k) hA f hM.le hf hm
  have htotal' :
      ∑ a ∈ A ^^ k, ∑ x : ZMod N,
          |sampleDeviation A f a x| ^ (2 * m) ≤
        (1 / 2 : ℝ) * C * (A ^^ k).card := by
    calc
      _ ≤ (8 * m) ^ m * k ^ (m - 1) *
          (A.card : ℝ) ^ k * N * k * (2 * M) ^ (2 * m) := htotal
      _ = (1 / 2 : ℝ) * C * (A ^^ k).card := by
        simp only [C, Q, Fintype.card_piFinset_const, Nat.cast_pow]
        ring
  have hmarkov := markov_card_good (S := A ^^ k)
    (g := fun a ↦ ∑ x : ZMod N,
      |sampleDeviation A f a x| ^ (2 * m))
    (c := C) (ε := (1 / 2 : ℝ)) (by positivity)
    (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) htotal'
  norm_num at hmarkov
  rw [div_eq_mul_inv, mul_comm ((A.card : ℝ) ^ k) (2 : ℝ)⁻¹]
  simpa [goodSamples, C, Q, Fintype.card_piFinset_const, Nat.cast_pow] using hmarkov

omit [NeZero N] in
lemma sampleDeviation_sub_const_identity
    (A : Finset (ZMod N)) (f : ZMod N → ℝ)
    (a : Fin k → ZMod N) (t x : ZMod N) :
    sampleDeviation A f (a - fun _ ↦ t) x -
        sampleDeviation A f a (x + t) =
      (k : ℝ) *
        (setAverageTranslate A f (x + t) - setAverageTranslate A f x) := by
  unfold sampleDeviation centeredTranslate
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  have harg (i : Fin k) : x - (a i - t) = x + t - a i := by abel
  simp_rw [harg]
  simp only [Finset.card_univ, Fintype.card_fin]
  ring

theorem goodSamples_give_almost_period
    {A : Finset (ZMod N)} {f : ZMod N → ℝ} {C : ℝ}
    {a : Fin k → ZMod N} {t : ZMod N}
    (ha : a ∈ goodSamples A f k m C)
    (hat : (a - fun _ ↦ t) ∈ goodSamples A f k m C) :
    (k : ℝ) ^ (2 * m) *
        ∑ x : ZMod N,
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) ≤
      2 ^ (2 * m) * C := by
  have haMoment := (mem_goodSamples (N := N) (k := k) (m := m)).1 ha |>.2
  have hatMoment := (mem_goodSamples (N := N) (k := k) (m := m)).1 hat |>.2
  have hshift :
      (∑ x : ZMod N, |sampleDeviation A f a (x + t)| ^ (2 * m)) =
        ∑ x : ZMod N, |sampleDeviation A f a x| ^ (2 * m) := by
    exact Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ ↦ rfl
  by_cases hm : m = 0
  · subst m
    simpa using haMoment
  have hpne : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  calc
    (k : ℝ) ^ (2 * m) *
        ∑ x : ZMod N,
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) =
      ∑ x : ZMod N,
        ((k : ℝ) ^ (2 * m) *
          |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m)) := by
      rw [Finset.mul_sum]
    _ = ∑ x : ZMod N,
        |sampleDeviation A f (a - fun _ ↦ t) x -
          sampleDeviation A f a (x + t)| ^ (2 * m) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_pow]
      have hkabs : |(k : ℝ)| = k := abs_of_nonneg (Nat.cast_nonneg k)
      rw [← hkabs, ← abs_mul, ← sampleDeviation_sub_const_identity]
    _ ≤ ∑ x : ZMod N, 2 ^ (2 * m - 1) *
        (|sampleDeviation A f (a - fun _ ↦ t) x| ^ (2 * m) +
          |sampleDeviation A f a (x + t)| ^ (2 * m)) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      calc
        |sampleDeviation A f (a - fun _ ↦ t) x -
            sampleDeviation A f a (x + t)| ^ (2 * m) ≤
          (|sampleDeviation A f (a - fun _ ↦ t) x| +
            |sampleDeviation A f a (x + t)|) ^ (2 * m) := by
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_sub _ _)
            _
        _ ≤ _ := add_pow_le (abs_nonneg _) (abs_nonneg _) _
    _ = 2 ^ (2 * m - 1) *
        ((∑ x : ZMod N,
            |sampleDeviation A f (a - fun _ ↦ t) x| ^ (2 * m)) +
          ∑ x : ZMod N, |sampleDeviation A f a (x + t)| ^ (2 * m)) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 ^ (2 * m - 1) * (C + C) := by
      apply mul_le_mul_of_nonneg_left
      · exact add_le_add hatMoment (by rwa [hshift])
      · positivity
    _ = 2 ^ (2 * m) * C := by
      conv_rhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_add, pow_one]
      ring

theorem exists_large_almostPeriod_set
    {A : Finset (ZMod N)} (hA : A.Nonempty) (S : Finset (ZMod N))
    (f : ZMod N → ℝ) {M : ℝ} (hM : 0 < M) (hf : ∀ x, |f x| ≤ M)
    (hm : m ≠ 0) (hk : k ≠ 0) :
    ∃ (a : Fin k → ZMod N) (T : Finset (ZMod N)),
      a ∈ goodSamples A f k m
        (2 * ((8 * m) ^ m * k ^ (m - 1) * N * k *
          (2 * M) ^ (2 * m))) ∧
      T = ((Finset.univ : Finset (ZMod N)).filter fun t ↦
        (a - fun _ ↦ t) ∈ goodSamples A f k m
          (2 * ((8 * m) ^ m * k ^ (m - 1) * N * k *
            (2 * M) ^ (2 * m)))) ∧
      (goodSamples A f k m
          (2 * ((8 * m) ^ m * k ^ (m - 1) * N * k *
            (2 * M) ^ (2 * m)))).card * S.card ≤
        (A + S).card ^ k * T.card ∧
      (∀ t ∈ T,
        (k : ℝ) ^ (2 * m) *
            ∑ x : ZMod N,
              |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) ≤
          2 ^ (2 * m) *
            (2 * ((8 * m) ^ m * k ^ (m - 1) * N * k *
              (2 * M) ^ (2 * m)))) ∧
      T ⊆ A - A := by
  let C : ℝ := 2 * ((8 * m) ^ m * k ^ (m - 1) * N * k *
    (2 * M) ^ (2 * m))
  let L := goodSamples A f k m C
  have hhalf := half_samples_are_good (N := N) (k := k) (m := m)
    hA f hM hf hm hk
  have hLpos : (0 : ℝ) < L.card := by
    refine (show 0 < (A.card : ℝ) ^ k / 2 by positivity).trans_le ?_
    simpa only [L, C] using hhalf
  have hLne : L.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast hLpos
  have hLsub : L ⊆ A ^^ k := by
    exact (Finset.filter_subset _ _)
  obtain ⟨a, ha, hcount⟩ := bigShifts A S L hk hLne hLsub
  let T : Finset (ZMod N) :=
    (Finset.univ : Finset (ZMod N)).filter fun t ↦
      (a - fun _ ↦ t) ∈ L
  refine ⟨a, T, ?_, rfl, ?_, ?_, ?_⟩
  · simpa only [L, C] using ha
  · simpa only [T] using hcount
  · intro t ht
    have hat : (a - fun _ ↦ t) ∈ L := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using ht
    have halmost := goodSamples_give_almost_period (N := N) (k := k) (m := m)
      (C := C) ha hat
    simpa only [C] using halmost
  · intro t ht
    have haA : a ∈ A ^^ k := (Finset.filter_subset _ _) ha
    have hat : (a - fun _ ↦ t) ∈ L := by
      simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using ht
    have hatA : (a - fun _ ↦ t) ∈ A ^^ k :=
      (Finset.filter_subset _ _) hat
    let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    let b : Fin k → ZMod N := a - fun _ ↦ t
    rw [Finset.mem_sub]
    refine ⟨a i, Fintype.mem_piFinset.mp haA i,
      b i, Fintype.mem_piFinset.mp hatA i, ?_⟩
    simp [b]

omit [NeZero N] in

lemma card_shiftSet_lower_bound
    {A S : Finset (ZMod N)} {L : Finset (Fin k → ZMod N)}
    {T : Finset (ZMod N)} {K : ℝ}
    (hA : A.Nonempty) (hK : 0 < K)
    (hhalf : (A.card : ℝ) ^ k / 2 ≤ L.card)
    (hcount : L.card * S.card ≤ (A + S).card ^ k * T.card)
    (hdoubling : ((A + S).card : ℝ) ≤ K * A.card) :
    (S.card : ℝ) / (2 * K ^ k) ≤ T.card := by
  have hAcard : (0 : ℝ) < A.card := by
    exact_mod_cast Finset.card_pos.mpr hA
  have hApow : (0 : ℝ) < (A.card : ℝ) ^ k := pow_pos hAcard _
  have hKpow : (0 : ℝ) < K ^ k := pow_pos hK _
  have hcountR : (L.card : ℝ) * S.card ≤
      ((A + S).card : ℝ) ^ k * T.card := by
    exact_mod_cast hcount
  have hpow : ((A + S).card : ℝ) ^ k ≤ (K * A.card) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdoubling _
  have hchain : ((A.card : ℝ) ^ k / 2) * S.card ≤
      (K * A.card) ^ k * T.card := by
    calc
      ((A.card : ℝ) ^ k / 2) * S.card ≤ (L.card : ℝ) * S.card := by
        exact mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)
      _ ≤ ((A + S).card : ℝ) ^ k * T.card := hcountR
      _ ≤ (K * A.card) ^ k * T.card := by
        exact mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
  have hcancel : (S.card : ℝ) / 2 ≤ K ^ k * T.card := by
    apply le_of_mul_le_mul_left (a := (A.card : ℝ) ^ k) _ hApow
    calc
      (A.card : ℝ) ^ k * ((S.card : ℝ) / 2) =
          ((A.card : ℝ) ^ k / 2) * S.card := by ring
      _ ≤ (K * A.card) ^ k * T.card := hchain
      _ = (A.card : ℝ) ^ k * (K ^ k * T.card) := by
        rw [mul_pow]
        ring
  calc
    (S.card : ℝ) / (2 * K ^ k) = ((S.card : ℝ) / 2) / K ^ k := by ring
    _ ≤ (K ^ k * T.card) / K ^ k := by
      exact div_le_div_of_nonneg_right hcancel hKpow.le
    _ = T.card := by field_simp

theorem exists_many_almostPeriods_of_smallDoubling
    {A : Finset (ZMod N)} (hA : A.Nonempty) (S : Finset (ZMod N))
    (f : ZMod N → ℝ) {M K : ℝ} (hM : 0 < M) (hf : ∀ x, |f x| ≤ M)
    (hK : 0 < K) (hdoubling : ((A + S).card : ℝ) ≤ K * A.card)
    (hm : m ≠ 0) (hk : k ≠ 0) :
    ∃ T : Finset (ZMod N),
      (S.card : ℝ) / (2 * K ^ k) ≤ T.card ∧
      (∀ t ∈ T,
        (k : ℝ) ^ (2 * m) *
            ∑ x : ZMod N,
              |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) ≤
          2 ^ (2 * m) *
            (2 * ((8 * m) ^ m * k ^ (m - 1) * N * k *
              (2 * M) ^ (2 * m)))) ∧
      T ⊆ A - A := by
  obtain ⟨a, T, ha, hT, hcount, halmost, hTsub⟩ :=
    exists_large_almostPeriod_set (N := N) (k := k) (m := m)
      hA S f hM hf hm hk
  have hhalf := half_samples_are_good (N := N) (k := k) (m := m)
    hA f hM hf hm hk
  refine ⟨T, ?_, halmost, hTsub⟩
  exact card_shiftSet_lower_bound hA hK hhalf hcount hdoubling

end CyclicCrootSisask
end Erdos3

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators Pointwise

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

theorem exists_local_shift_fiber {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A S : Finset G} (hA : A.Nonempty) (hS : S.Nonempty) {k : ℕ}
    (L : Finset (Fin k → G)) (hL : L.Nonempty) (hLA : L ⊆ A ^^ k) :
    ∃ (x : Fin k → G) (T : Finset G), T ⊆ S ∧ T.Nonempty ∧
      ((L.card : ℝ) * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card ∧
      ∀ t ∈ T, (x - fun _ => t) ∈ L := by
  classical
  let P := L ×ˢ S
  let X := (A + S) ^^ k
  let φ : ((Fin k → G) × G) → (Fin k → G) := fun z => z.1 + fun _ => z.2
  have hX : X.Nonempty := (hA.add hS).piFinset_const
  have hmap : ∀ z ∈ P, φ z ∈ X := by
    rintro ⟨a, t⟩ hat
    obtain ⟨ha, ht⟩ := Finset.mem_product.mp hat
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.add_mem_add (Fintype.mem_piFinset.mp (hLA ha) i) ht
  have hXcard : (X.card : ℝ) = ((A + S).card : ℝ) ^ k := by
    simp [X]
  have hXne : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  have hpigeon : ∃ x ∈ X, ((L.card : ℝ) * S.card) / X.card ≤
      ∑ z ∈ P with φ z = x, (1 : ℝ) := by
    apply Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmap hX
    simp only [nsmul_eq_mul, sum_const, P, card_product, Nat.cast_mul]
    rw [mul_comm (X.card : ℝ), div_mul_cancel₀ _ hXne, mul_one]
  obtain ⟨x, _hx, hx⟩ := hpigeon
  let Q := P.filter (fun z => φ z = x)
  let T := Q.image Prod.snd
  have hQcard : (Q.card : ℝ) = ∑ z ∈ P with φ z = x, (1 : ℝ) := by simp [Q]
  have hinj : _root_.Set.InjOn Prod.snd (Q : _root_.Set ((Fin k → G) × G)) := by
    rintro ⟨a, s⟩ has ⟨b, t⟩ hbt hst
    have hab : a + (fun _ => s) = b + fun _ => t :=
      (Finset.mem_filter.mp has).2.trans (Finset.mem_filter.mp hbt).2.symm
    cases hst
    apply Prod.ext
    · funext i
      exact add_right_cancel (congrFun hab i)
    · rfl
  have hTcard : T.card = Q.card := Finset.card_image_iff.mpr hinj
  have hQpos : (0 : ℝ) < Q.card := by
    have hratio : 0 < ((L.card : ℝ) * S.card) / X.card := by
      apply div_pos
      · exact mul_pos (by exact_mod_cast hL.card_pos) (by exact_mod_cast hS.card_pos)
      · exact_mod_cast hX.card_pos
    exact hratio.trans_le (by simpa only [← hQcard] using hx)
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, hTcard]
    exact_mod_cast hQpos
  refine ⟨x, T, ?_, hT, ?_, ?_⟩
  · intro t ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).2
  · rw [← hXcard, hTcard, hQcard]
    exact hx
  · intro t ht
    obtain ⟨⟨a, s⟩, has, hst⟩ := Finset.mem_image.mp ht
    have hax := (Finset.mem_filter.mp has).2
    have ha := (Finset.mem_product.mp (Finset.mem_filter.mp has).1).1
    have heq : (x - fun _ => t) = a := by
      funext i
      have h := congrFun hax i
      change a i + s = x i at h
      change s = t at hst
      simp only [Pi.sub_apply]
      rw [← h, hst, add_sub_cancel_right]
    rw [heq]
    exact ha

end Erdos3.CyclicCrootSisask

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CrootSisaskSampleBudget
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

def samplingMomentCost (m k : ℕ) : ℝ :=
  2 * ((8 * (m : ℝ)) ^ m * (k : ℝ) ^ (m - 1) * k * 2 ^ (2 * m))

theorem samplingMomentCost_nonneg (m k : ℕ) : 0 ≤ samplingMomentCost m k := by
  unfold samplingMomentCost
  positivity

theorem samplingMomentCost_error {m k : ℕ} (hm : 0 < m) {epsilon : ℝ}
    (hsize : 256 * (m : ℝ) ≤ epsilon ^ 2 * k) :
    2 ^ (2 * m) * samplingMomentCost m k ≤ (k : ℝ) ^ (2 * m) * epsilon ^ (2 * m) := by
  have hkpow : (k : ℝ) ^ (m - 1) * k = (k : ℝ) ^ m := pow_sub_one_mul hm.ne' _
  have hcoeff : (2 : ℝ) ^ (2 * m) * 2 ^ (2 * m) * (8 * (m : ℝ)) ^ m =
      (128 * (m : ℝ)) ^ m := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    congr 1
    ring
  have hidentity : (2 : ℝ) ^ (2 * m) * samplingMomentCost m k =
      2 * (128 * (m : ℝ)) ^ m * (k : ℝ) ^ m := by
    unfold samplingMomentCost
    calc
      _ = 2 * ((2 : ℝ) ^ (2 * m) * 2 ^ (2 * m) * (8 * (m : ℝ)) ^ m) *
          ((k : ℝ) ^ (m - 1) * k) := by ring
      _ = _ := by rw [hcoeff, hkpow]
  have htwo : (2 : ℝ) ≤ 2 ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
      (show 1 ≤ m by omega)
  have hbase : 2 * (128 * (m : ℝ)) ≤ epsilon ^ 2 * k := by linarith
  have hpower := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (128 * (m : ℝ))) hbase m
  have hnum : 2 * (128 * (m : ℝ)) ^ m ≤ epsilon ^ (2 * m) * (k : ℝ) ^ m := by
    calc
      _ ≤ 2 ^ m * (128 * (m : ℝ)) ^ m := mul_le_mul_of_nonneg_right htwo (by positivity)
      _ ≤ (epsilon ^ 2 * k) ^ m := by simpa only [mul_pow] using hpower
      _ = _ := by rw [mul_pow, ← pow_mul]
  rw [hidentity]
  calc
    _ ≤ (epsilon ^ (2 * m) * (k : ℝ) ^ m) * (k : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = _ := by rw [pow_mul]; ring

noncomputable def crootSisaskSampleSize (m : ℕ) (epsilon : ℝ) : ℕ :=
  ⌈256 * (m : ℝ) / epsilon ^ 2⌉₊

theorem crootSisaskSampleSize_pos {m : ℕ} (hm : 0 < m) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    0 < crootSisaskSampleSize m epsilon := by
  apply Nat.ceil_pos.mpr
  positivity

theorem crootSisaskSampleSize_bound (m : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    256 * (m : ℝ) ≤ epsilon ^ 2 * crootSisaskSampleSize m epsilon := by
  have h := Nat.le_ceil (256 * (m : ℝ) / epsilon ^ 2)
  have h' := (div_le_iff₀ (sq_pos_of_pos hepsilon)).mp h
  simpa only [crootSisaskSampleSize, mul_comm] using h'

end Erdos3.CyclicCrootSisask

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CyclicSamplingMoments
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

variable {N k m : ℕ} [NeZero N]

theorem sum_setAverageTranslate_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (n : ℕ) :
    ∑ x, |setAverageTranslate A f x| ^ n ≤ ∑ x, |f x| ^ n := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  cases n with
  | zero => simp
  | succ n =>
    have hpoint (x : ZMod N) : |setAverageTranslate A f x| ^ (n + 1) ≤
        (∑ a ∈ A, |f (x - a)| ^ (n + 1)) / A.card := by
      have habs : |setAverageTranslate A f x| ≤ (∑ a ∈ A, |f (x - a)|) / A.card := by
        rw [setAverageTranslate, abs_div, abs_of_pos hc]
        exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
      have hj := pow_sum_div_card_le_sum_pow (s := A)
        (fun a _ => abs_nonneg (f (x - a))) n
      calc
        _ ≤ ((∑ a ∈ A, |f (x - a)|) / A.card) ^ (n + 1) :=
          pow_le_pow_left₀ (abs_nonneg _) habs _
        _ = (∑ a ∈ A, |f (x - a)|) ^ (n + 1) / (A.card : ℝ) ^ n / A.card := by
          rw [div_pow, pow_succ (A.card : ℝ) n, div_mul_eq_div_div]
        _ ≤ _ := div_le_div_of_nonneg_right hj hc.le
    calc
      _ ≤ ∑ x, (∑ a ∈ A, |f (x - a)| ^ (n + 1)) / A.card :=
        Finset.sum_le_sum (fun x _ => hpoint x)
      _ = (∑ a ∈ A, ∑ x, |f (x - a)| ^ (n + 1)) / A.card := by
        rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ _a ∈ A, ∑ x, |f x| ^ (n + 1)) / A.card := by
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        exact Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
      _ = _ := by simp [hc.ne']

theorem sum_centeredTranslate_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (a : ZMod N) (hm : m ≠ 0) :
    ∑ x, |centeredTranslate A f x a| ^ (2 * m) ≤
      2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  have hpoint (x : ZMod N) : |centeredTranslate A f x a| ^ (2 * m) ≤
      2 ^ (2 * m - 1) * (|f (x - a)| ^ (2 * m) + |setAverageTranslate A f x| ^ (2 * m)) := by
    apply (pow_le_pow_left₀ (abs_nonneg _) (abs_sub _ _) _).trans
    exact add_pow_le (abs_nonneg _) (abs_nonneg _) _
  have hshift : (∑ x, |f (x - a)| ^ (2 * m)) = ∑ x, |f x| ^ (2 * m) :=
    Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)
  calc
    _ ≤ ∑ x, 2 ^ (2 * m - 1) *
        (|f (x - a)| ^ (2 * m) + |setAverageTranslate A f x| ^ (2 * m)) :=
      Finset.sum_le_sum (fun x _ => hpoint x)
    _ = 2 ^ (2 * m - 1) * ((∑ x, |f x| ^ (2 * m)) +
        ∑ x, |setAverageTranslate A f x| ^ (2 * m)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hshift]
    _ ≤ 2 ^ (2 * m - 1) * ((∑ x, |f x| ^ (2 * m)) + ∑ x, |f x| ^ (2 * m)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (sum_setAverageTranslate_pow_le hA f _)) (by positivity)
    _ = _ := by
      rw [← pow_sub_one_mul (show 2 * m ≠ 0 by omega) (2 : ℝ)]
      ring

theorem global_sampleDeviation_input_moment {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (hm : m ≠ 0) :
    ∑ a ∈ A ^^ k, ∑ x, |sampleDeviation A f a x| ^ (2 * m) ≤
      (8 * m) ^ m * k ^ (m - 1) * (A.card : ℝ) ^ k * k *
        (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
  apply (global_sampleDeviation_moment (k := k) hA f hm).trans
  have hsum (a : Fin k → ZMod N) :
      ∑ x, ∑ i, |centeredTranslate A f x (a i)| ^ (2 * m) ≤
        k * (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ i : Fin k, 2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m) :=
        Finset.sum_le_sum (fun i _ => sum_centeredTranslate_pow_le hA f (a i) hm)
      _ = _ := by simp
  calc
    _ ≤ (8 * m) ^ m * k ^ (m - 1) *
        ∑ _a ∈ A ^^ k, k * (2 ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum (fun a _ => hsum a)
      · positivity
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset_const, Nat.cast_pow]
      ring

end Erdos3.CyclicCrootSisask

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalBoostedAlmostPeriods
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem setAverageTranslate_sub (A : Finset (ZMod N)) (f g : ZMod N → ℝ) (x : ZMod N) :
    setAverageTranslate A (fun y => f y - g y) x =
      setAverageTranslate A f x - setAverageTranslate A g x := by
  simp only [setAverageTranslate, Finset.sum_sub_distrib, sub_div]

omit [NeZero N] in
theorem setAverageTranslate_rightTranslate (A : Finset (ZMod N)) (f : ZMod N → ℝ) (x t : ZMod N) :
    setAverageTranslate A (fun y => f (y + t)) x = setAverageTranslate A f (x + t) := by
  unfold setAverageTranslate
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change f (x - a + t) = f (x + t - a)
  rw [show x - a + t = x + t - a by abel]

omit [NeZero N] in
theorem setAverageTranslate_abs_pow_le {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (x : ZMod N) (n : ℕ) :
    |setAverageTranslate A f x| ^ n ≤ (∑ a ∈ A, |f (x - a)| ^ n) / A.card := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  cases n with
  | zero => simp [hc.ne']
  | succ n =>
    have habs : |setAverageTranslate A f x| ≤ (∑ a ∈ A, |f (x - a)|) / A.card := by
      rw [setAverageTranslate, abs_div, abs_of_pos hc]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
    have hj := pow_sum_div_card_le_sum_pow (s := A) (fun a _ => abs_nonneg (f (x - a))) n
    calc
      _ ≤ ((∑ a ∈ A, |f (x - a)|) / A.card) ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) habs _
      _ = (∑ a ∈ A, |f (x - a)|) ^ (n + 1) / (A.card : ℝ) ^ n / A.card := by
        rw [div_pow, pow_succ (A.card : ℝ) n, div_mul_eq_div_div]
      _ ≤ _ := div_le_div_of_nonneg_right hj hc.le

theorem setAverageTranslate_abs_pow_le_total {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (x : ZMod N) (n : ℕ) :
    |setAverageTranslate A f x| ^ n ≤ (∑ y, |f y| ^ n) / A.card := by
  apply (setAverageTranslate_abs_pow_le hA f x n).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ y, |f (x - y)| ^ n := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ A) (fun _ _ _ => by positivity)
    _ = _ := Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)

theorem convolution_period_moment_bound {L : Finset (ZMod N)} (hL : L.Nonempty)
    (u : ZMod N → ℝ) (t x : ZMod N) (n : ℕ) {E : ℝ}
    (hperiod : ∑ y, |u (y + t) - u y| ^ n ≤ E) :
    |setAverageTranslate L u (x + t) - setAverageTranslate L u x| ^ n ≤ E / L.card := by
  have h := setAverageTranslate_abs_pow_le_total hL (fun y => u (y + t) - u y) x n
  rw [setAverageTranslate_sub, setAverageTranslate_rightTranslate] at h
  exact h.trans (div_le_div_of_nonneg_right hperiod (Nat.cast_nonneg _))

def realSetIndicator (M : Finset (ZMod N)) (x : ZMod N) : ℝ := if x ∈ M then 1 else 0

theorem sum_realSetIndicator_moment (M : Finset (ZMod N)) {n : ℕ} (hn : n ≠ 0) :
    (∑ x, |realSetIndicator M x| ^ n) = (M.card : ℝ) := by
  have hp (x : ZMod N) : |realSetIndicator M x| ^ n = if x ∈ M then 1 else 0 := by
    by_cases hx : x ∈ M <;> simp [realSetIndicator, hx, hn]
  simp only [hp]
  simp

theorem triple_period_moment_bound {L : Finset (ZMod N)} (hL : L.Nonempty)
    (A M : Finset (ZMod N)) (t x : ZMod N) {n : ℕ} (hn : n ≠ 0) {epsilon : ℝ}
    (hperiod : ∑ y,
      |setAverageTranslate A (realSetIndicator M) (y + t) -
        setAverageTranslate A (realSetIndicator M) y| ^ n ≤
          epsilon ^ n * ∑ y, |realSetIndicator M y| ^ n) :
    |setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) (x + t) -
      setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x| ^ n ≤
        epsilon ^ n * ((M.card : ℝ) / L.card) := by
  have h := convolution_period_moment_bound hL
    (setAverageTranslate A (realSetIndicator M)) t x n hperiod
  simpa only [sum_realSetIndicator_moment M hn, mul_div_assoc] using h

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

theorem half_card_le_filter_of_sum_le {ι : Type*} (S : Finset ι) (g : ι → ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hg : ∀ a ∈ S, 0 ≤ g a)
    (htotal : ∑ a ∈ S, g a ≤ (1 / 2 : ℝ) * C * S.card) :
    (S.card : ℝ) / 2 ≤ (S.filter (fun a => g a ≤ C)).card := by
  classical
  by_cases hpos : 0 < C
  · have h := markov_card_good hpos hg htotal
    norm_num at h
    simpa only [div_eq_mul_inv, mul_comm, one_mul] using h
  · have hzero : C = 0 := le_antisymm (not_lt.mp hpos) hC
    have hsum : ∑ a ∈ S, g a = 0 := by
      apply le_antisymm
      · simpa only [hzero, mul_zero, zero_mul] using htotal
      · exact Finset.sum_nonneg hg
    have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hg).mp hsum
    have hfilter : S.filter (fun a => g a ≤ C) = S := by
      apply Finset.filter_eq_self.mpr
      intro a ha
      rw [hpoint a ha, hzero]
    rw [hfilter]
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith

variable {N k m : ℕ} [NeZero N]

theorem half_samples_good_input_moment {A : Finset (ZMod N)} (hA : A.Nonempty)
    (f : ZMod N → ℝ) (hm : m ≠ 0) :
    (A.card : ℝ) ^ k / 2 ≤
      (goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m))).card := by
  let C := samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)
  have hC : 0 ≤ C := mul_nonneg (samplingMomentCost_nonneg _ _)
    (Finset.sum_nonneg (fun _ _ => by positivity))
  have htotal : ∑ a ∈ A ^^ k, ∑ x, |sampleDeviation A f a x| ^ (2 * m) ≤
      (1 / 2 : ℝ) * C * (A ^^ k).card := by
    apply (global_sampleDeviation_input_moment (k := k) hA f hm).trans_eq
    simp only [C, samplingMomentCost, Fintype.card_piFinset_const, Nat.cast_pow]
    ring
  have h := half_card_le_filter_of_sum_le (A ^^ k)
    (fun a => ∑ x, |sampleDeviation A f a x| ^ (2 * m)) hC
    (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) htotal
  simpa only [goodSamples, C, Fintype.card_piFinset_const, Nat.cast_pow] using h

theorem goodSamples_relative_moment_bound {A : Finset (ZMod N)} {f : ZMod N → ℝ}
    (hm : 0 < m) (hk : 0 < k) {epsilon : ℝ}
    (hsize : 256 * (m : ℝ) ≤ epsilon ^ 2 * k)
    {a : Fin k → ZMod N} {t : ZMod N}
    (ha : a ∈ goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)))
    (hat : (a - fun _ => t) ∈
      goodSamples A f k m (samplingMomentCost m k * ∑ x, |f x| ^ (2 * m))) :
    ∑ x, |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m) ≤
      epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  have hraw := goodSamples_give_almost_period ha hat
  have hbudget := samplingMomentCost_error hm hsize
  have hS : (0 : ℝ) ≤ ∑ x, |f x| ^ (2 * m) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hupper := mul_le_mul_of_nonneg_right hbudget hS
  have hfinal : (k : ℝ) ^ (2 * m) *
      (∑ x, |setAverageTranslate A f (x + t) - setAverageTranslate A f x| ^ (2 * m)) ≤
        (k : ℝ) ^ (2 * m) * (epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m)) := by
    apply hraw.trans
    simpa only [mul_assoc] using hupper
  exact le_of_mul_le_mul_left hfinal (pow_pos (by exact_mod_cast hk) _)

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

variable {N : ℕ}

noncomputable def convolutionMomentOrder (M L : Finset (ZMod N)) : ℕ :=
  ⌈1 + Real.log (max 1 ((M.card : ℝ) / L.card))⌉₊

theorem convolutionMomentOrder_pos (M L : Finset (ZMod N)) :
    0 < convolutionMomentOrder M L := by
  apply Nat.ceil_pos.mpr
  have h := Real.log_nonneg (le_max_left 1 ((M.card : ℝ) / L.card))
  linarith

theorem cardinal_ratio_le_exp_momentOrder (M L : Finset (ZMod N)) :
    (M.card : ℝ) / L.card ≤ Real.exp (2 * (convolutionMomentOrder M L : ℝ)) := by
  let R : ℝ := max 1 ((M.card : ℝ) / L.card)
  have hR : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hceil : 1 + Real.log R ≤ (convolutionMomentOrder M L : ℝ) := Nat.le_ceil _
  have hm : (0 : ℝ) ≤ convolutionMomentOrder M L := Nat.cast_nonneg _
  calc
    _ ≤ R := le_max_right _ _
    _ = Real.exp (Real.log R) := (Real.exp_log hR).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem convolution_moment_to_pointwise (M L : Finset (ZMod N)) {delta z : ℝ}
    (hdelta : 0 < delta)
    (hz : |z| ^ (2 * convolutionMomentOrder M L) ≤
      (delta / Real.exp 1) ^ (2 * convolutionMomentOrder M L) * ((M.card : ℝ) / L.card)) :
    |z| ≤ delta := by
  let m := convolutionMomentOrder M L
  have hm : 0 < m := convolutionMomentOrder_pos M L
  have hexp : Real.exp (2 * (m : ℝ)) = Real.exp 1 ^ (2 * m) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 (2 * m)
  apply le_of_pow_le_pow_left₀ (show 2 * m ≠ 0 by omega) hdelta.le
  calc
    _ ≤ (delta / Real.exp 1) ^ (2 * m) * ((M.card : ℝ) / L.card) := hz
    _ ≤ (delta / Real.exp 1) ^ (2 * m) * Real.exp (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (cardinal_ratio_le_exp_momentOrder M L) (by positivity)
    _ = delta ^ (2 * m) := by
      rw [hexp, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (Real.exp_ne_zero _))]

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators

variable {N : ℕ}

theorem setAverageTranslate_approx_of_shifts {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ}
    (hshift : ∀ t ∈ A, ∀ x, |u (x + t) - u x| ≤ delta) (x : ZMod N) :
    |setAverageTranslate A u x - u x| ≤ delta := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have heq : setAverageTranslate A u x - u x =
      (∑ t ∈ A, (u (x - t) - u x)) / A.card := by
    rw [setAverageTranslate, Finset.sum_sub_distrib, sub_div]
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hpoint (t : ZMod N) (ht : t ∈ A) : |u (x - t) - u x| ≤ delta := by
    have h := hshift t ht (x - t)
    simpa only [sub_add_cancel, abs_sub_comm] using h
  rw [heq, abs_div, abs_of_pos hc]
  calc
    _ ≤ (∑ t ∈ A, |u (x - t) - u x|) / A.card :=
      div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hc.le
    _ ≤ (∑ _t ∈ A, delta) / A.card :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hpoint) hc.le
    _ = delta := by simp [hc.ne']

noncomputable def iteratedSetAverage (A : Finset (ZMod N)) (u : ZMod N → ℝ) :
    ℕ → ZMod N → ℝ
  | 0 => u
  | n + 1 => setAverageTranslate A (iteratedSetAverage A u n)

theorem iteratedSetAverage_uniform_error {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hstep : ∀ x, |setAverageTranslate A u x - u x| ≤ delta) (n : ℕ) :
    ∀ x, |iteratedSetAverage A u n x - u x| ≤ n * delta := by
  induction n with
  | zero => intro x; simp [iteratedSetAverage]
  | succ n ih =>
    intro x
    change |setAverageTranslate A (iteratedSetAverage A u n) x - u x| ≤ _
    have herror : |setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x| ≤
        n * delta := by
      rw [← setAverageTranslate_sub]
      exact abs_setAverageTranslate_le hA (fun y => iteratedSetAverage A u n y - u y)
        (mul_nonneg (Nat.cast_nonneg _) hdelta) ih x
    calc
      _ = |(setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x) +
          (setAverageTranslate A u x - u x)| := by congr 1; ring
      _ ≤ |setAverageTranslate A (iteratedSetAverage A u n) x - setAverageTranslate A u x| +
          |setAverageTranslate A u x - u x| := abs_add_le _ _
      _ ≤ n * delta + delta := add_le_add herror (hstep x)
      _ = _ := by push_cast; ring

theorem iteratedSetAverage_approx_of_shifts {A : Finset (ZMod N)} (hA : A.Nonempty)
    (u : ZMod N → ℝ) {delta : ℝ} (hdelta : 0 ≤ delta)
    (hshift : ∀ t ∈ A, ∀ x, |u (x + t) - u x| ≤ delta) (n : ℕ) (x : ZMod N) :
    |iteratedSetAverage A u n x - u x| ≤ n * delta :=
  iteratedSetAverage_uniform_error hA u hdelta (setAverageTranslate_approx_of_shifts hA u hshift) n x

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators Pointwise

local notation:70 s:70 " ^^ " n:71 => Fintype.piFinset fun _ : Fin n ↦ s

variable {N : ℕ} [NeZero N]

theorem exists_local_almostPeriods {A S : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (f : ZMod N → ℝ)
    {m : ℕ} (hm : 0 < m) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    let k := crootSisaskSampleSize m epsilon
    ∃ T : Finset (ZMod N), T ⊆ S ∧ T.Nonempty ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ s ∈ T, ∀ t ∈ T,
        ∑ x, |setAverageTranslate A f (x + (t - s)) - setAverageTranslate A f x| ^ (2 * m) ≤
          epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  classical
  intro k
  let C := samplingMomentCost m k * ∑ x, |f x| ^ (2 * m)
  let L := goodSamples A f k m C
  have hhalf : (A.card : ℝ) ^ k / 2 ≤ L.card := half_samples_good_input_moment hA f hm.ne'
  have hLpos : (0 : ℝ) < L.card :=
    (div_pos (pow_pos (by exact_mod_cast hA.card_pos) _) (by norm_num)).trans_le hhalf
  have hL : L.Nonempty := Finset.card_pos.mp (by exact_mod_cast hLpos)
  have hLA : L ⊆ A ^^ k := Finset.filter_subset _ _
  obtain ⟨x, T, hTS, hT, hcount, hgood⟩ := exists_local_shift_fiber hA hS L hL hLA
  refine ⟨T, hTS, hT, ?_, ?_⟩
  · apply le_trans _ hcount
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg _)) (by positivity)
  · intro s hs t ht
    have hbase : (x - fun _ => s) ∈ goodSamples A f k m C := hgood s hs
    have hshift : ((x - fun _ => s) - fun _ => t - s) ∈ goodSamples A f k m C := by
      have heq : ((x - fun _ => s) - fun _ => t - s) = x - fun _ => t := by
        funext i
        simp only [Pi.sub_apply]
        abel
      rw [heq]
      exact hgood t ht
    exact goodSamples_relative_moment_bound hm (crootSisaskSampleSize_pos hm hepsilon)
      (crootSisaskSampleSize_bound m hepsilon) hbase hshift

theorem exists_local_almostPeriods_of_smallDoubling {A S : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (f : ZMod N → ℝ)
    {m : ℕ} (hm : 0 < m) {epsilon K : ℝ} (hepsilon : 0 < epsilon) (hK : 0 < K)
    (hdoubling : ((A + S).card : ℝ) ≤ K * A.card) :
    let k := crootSisaskSampleSize m epsilon
    ∃ T : Finset (ZMod N), T ⊆ S ∧ T.Nonempty ∧
      (S.card : ℝ) / (2 * K ^ k) ≤ T.card ∧
      ∀ s ∈ T, ∀ t ∈ T,
        ∑ x, |setAverageTranslate A f (x + (t - s)) - setAverageTranslate A f x| ^ (2 * m) ≤
          epsilon ^ (2 * m) * ∑ x, |f x| ^ (2 * m) := by
  intro k
  obtain ⟨T, hTS, hT, hcount, halmost⟩ := exists_local_almostPeriods hA hS f hm hepsilon
  refine ⟨T, hTS, hT, ?_, halmost⟩
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hsumpos : (0 : ℝ) < (A + S).card := by exact_mod_cast (hA.add hS).card_pos
  have hden : 0 < ((A + S).card : ℝ) ^ k := pow_pos hsumpos _
  have hKden : 0 < 2 * K ^ k := mul_pos (by norm_num) (pow_pos hK _)
  apply le_trans _ hcount
  apply (div_le_div_iff₀ hKden hden).mpr
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hdoubling k
  have hmul := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
  calc
    _ ≤ (S.card : ℝ) * (K * A.card) ^ k := hmul
    _ = _ := by rw [mul_pow]; ring

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open scoped BigOperators Pointwise

variable {N : ℕ} [NeZero N]

theorem exists_local_triple_almostPeriods {A S L : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (M : Finset (ZMod N)) {delta : ℝ} (hdelta : 0 < delta) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m (delta / Real.exp 1)
    ∃ T : Finset (ZMod N), T ⊆ S ∧ T.Nonempty ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ s ∈ T, ∀ t ∈ T, ∀ x : ZMod N,
        |setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) (x + (t - s)) -
          setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x| ≤ delta := by
  intro m k
  obtain ⟨T, hTS, hT, hcount, hperiod⟩ := exists_local_almostPeriods hA hS (realSetIndicator M)
    (convolutionMomentOrder_pos M L) (div_pos hdelta (Real.exp_pos _))
  refine ⟨T, hTS, hT, hcount, ?_⟩
  intro s hs t ht x
  apply convolution_moment_to_pointwise M L hdelta
  exact triple_period_moment_bound hL A M (t - s) x
    (show 2 * m ≠ 0 by have := convolutionMomentOrder_pos M L; dsimp only [m]; omega)
    (hperiod s hs t ht)

theorem exists_local_triple_almostPeriods_of_smallDoubling {A S L : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (M : Finset (ZMod N)) {delta K : ℝ} (hdelta : 0 < delta) (hK : 0 < K)
    (hdoubling : ((A + S).card : ℝ) ≤ K * A.card) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m (delta / Real.exp 1)
    ∃ T : Finset (ZMod N), T ⊆ S ∧ T.Nonempty ∧
      (S.card : ℝ) / (2 * K ^ k) ≤ T.card ∧
      ∀ s ∈ T, ∀ t ∈ T, ∀ x : ZMod N,
        |setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) (x + (t - s)) -
          setAverageTranslate L (setAverageTranslate A (realSetIndicator M)) x| ≤ delta := by
  intro m k
  obtain ⟨T, hTS, hT, hcount, hperiod⟩ := exists_local_almostPeriods_of_smallDoubling
    hA hS (realSetIndicator M) (convolutionMomentOrder_pos M L)
    (div_pos hdelta (Real.exp_pos _)) hK hdoubling
  refine ⟨T, hTS, hT, hcount, ?_⟩
  intro s hs t ht x
  apply convolution_moment_to_pointwise M L hdelta
  exact triple_period_moment_bound hL A M (t - s) x
    (show 2 * m ≠ 0 by have := convolutionMomentOrder_pos M L; dsimp only [m]; omega)
    (hperiod s hs t ht)

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3.CyclicCrootSisask

open Finset
open scoped BigOperators Pointwise

variable {N : ℕ} [NeZero N]

theorem exists_local_boosted_triple_almostPeriods {A S L : Finset (ZMod N)}
    (hA : A.Nonempty) (hS : S.Nonempty) (hL : L.Nonempty)
    (M : Finset (ZMod N)) (q : ℕ) (hq : 0 < q) {delta : ℝ} (hdelta : 0 < delta) :
    let m := convolutionMomentOrder M L
    let k := crootSisaskSampleSize m ((delta / q) / Real.exp 1)
    let u := setAverageTranslate L (setAverageTranslate A (realSetIndicator M))
    ∃ (T X : Finset (ZMod N)) (z : ZMod N), T ⊆ S ∧ z ∈ T ∧
      X = T.map (Equiv.subRight z).toEmbedding ∧ 0 ∈ X ∧ X ⊆ S - S ∧
      (((A.card : ℝ) ^ k / 2 * S.card) / ((A + S).card : ℝ) ^ k ≤ T.card) ∧
      ∀ x, |iteratedSetAverage X u q x - u x| ≤ delta := by
  intro m k u
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdeltaq : 0 < delta / (q : ℝ) := div_pos hdelta hqR
  obtain ⟨T, hTS, hT, hcount, hperiod⟩ := exists_local_triple_almostPeriods hA hS hL M hdeltaq
  obtain ⟨z, hz⟩ := hT
  let X := T.map (Equiv.subRight z).toEmbedding
  have hzero : (0 : ZMod N) ∈ X := by
    apply Finset.mem_map.mpr
    exact ⟨z, hz, sub_self z⟩
  have hXS : X ⊆ S - S := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.sub_mem_sub (hTS ha) (hTS hz)
  refine ⟨T, X, z, hTS, hz, rfl, hzero, hXS, hcount, ?_⟩
  have hshift : ∀ t ∈ X, ∀ x, |u (x + t) - u x| ≤ delta / (q : ℝ) := by
    intro t ht x
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact hperiod z hz a ha x
  intro x
  have h := iteratedSetAverage_approx_of_shifts (show X.Nonempty from ⟨0, hzero⟩)
    u hdeltaq.le hshift q x
  have hcancel : (q : ℝ) * (delta / q) = delta := by field_simp
  exact h.trans_eq hcancel

end Erdos3.CyclicCrootSisask

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.LocalSamplingBudget
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

theorem crootSisaskSampleSize_le (m : ℕ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    (crootSisaskSampleSize m epsilon : ℝ) ≤ 256 * (m : ℝ) / epsilon ^ 2 + 1 := by
  apply (Nat.ceil_lt_add_one (show 0 ≤ 256 * (m : ℝ) / epsilon ^ 2 by positivity)).le

variable {N : ℕ}

theorem convolutionMomentOrder_le (M L : Finset (ZMod N)) :
    (convolutionMomentOrder M L : ℝ) ≤ 2 + Real.log (max 1 ((M.card : ℝ) / L.card)) := by
  have hlog := Real.log_nonneg (le_max_left 1 ((M.card : ℝ) / L.card))
  have h := Nat.ceil_lt_add_one (show 0 ≤ 1 + Real.log (max 1 ((M.card : ℝ) / L.card)) by linarith)
  change (⌈1 + Real.log (max 1 ((M.card : ℝ) / L.card))⌉₊ : ℝ) ≤ _
  linarith

theorem convolutionMomentOrder_le_of_ratio (M L : Finset (ZMod N)) {p : ℝ} (hp : 0 ≤ p)
    (hratio : (M.card : ℝ) / L.card ≤ Real.exp p) :
    (convolutionMomentOrder M L : ℝ) ≤ p + 2 := by
  have hmax : max 1 ((M.card : ℝ) / L.card) ≤ Real.exp p :=
    max_le (Real.one_le_exp_iff.mpr hp) hratio
  have hpos : (0 : ℝ) < max 1 ((M.card : ℝ) / L.card) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlog := Real.log_le_log hpos hmax
  rw [Real.log_exp] at hlog
  exact (convolutionMomentOrder_le M L).trans (by linarith)

theorem localBoostedSampleSize_le (M L : Finset (ZMod N)) {p delta : ℝ}
    (hp : 0 ≤ p) (hratio : (M.card : ℝ) / L.card ≤ Real.exp p)
    (hdelta : 0 < delta) (q : ℕ) (hq : 0 < q) :
    (crootSisaskSampleSize (convolutionMomentOrder M L) ((delta / q) / Real.exp 1) : ℝ) ≤
      (256 * Real.exp 1 ^ 2 / delta ^ 2) * (p + 2) * (q : ℝ) ^ 2 + 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have he : 0 < (delta / (q : ℝ)) / Real.exp 1 := by positivity
  have hm := convolutionMomentOrder_le_of_ratio M L hp hratio
  apply (crootSisaskSampleSize_le _ he).trans
  have hid : 256 * (convolutionMomentOrder M L : ℝ) / ((delta / q) / Real.exp 1) ^ 2 + 1 =
      (256 * Real.exp 1 ^ 2 / delta ^ 2) * (convolutionMomentOrder M L : ℝ) * (q : ℝ) ^ 2 + 1 := by
    field_simp
  rw [hid]
  gcongr

end Erdos3.CyclicCrootSisask

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.SpectralLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3.CyclicCrootSisask

noncomputable def spectralIterations (epsilon p : ℝ) : ℕ :=
  ⌈(p + Real.log (16 / epsilon)) / Real.log 2⌉₊ + 1

noncomputable def spectralIterationFactor (epsilon : ℝ) : ℝ :=
  (1 + Real.log (16 / epsilon)) / Real.log 2 + 2

theorem spectralIterations_pos (epsilon p : ℝ) : 0 < spectralIterations epsilon p := by
  unfold spectralIterations
  omega

theorem spectralIterationFactor_pos {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hepsilon1 : epsilon ≤ 1) : 0 < spectralIterationFactor epsilon := by
  have hlog : 0 ≤ Real.log (16 / epsilon) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hepsilon]
    linarith
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold spectralIterationFactor
  positivity

theorem spectralIterations_le {epsilon p : ℝ} (hepsilon : 0 < epsilon)
    (hepsilon1 : epsilon ≤ 1) (hp : 0 ≤ p) :
    (spectralIterations epsilon p : ℝ) ≤ spectralIterationFactor epsilon * (p + 1) := by
  have hlog : 0 ≤ Real.log (16 / epsilon) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hepsilon]
    linarith
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (p + Real.log (16 / epsilon)) / Real.log 2 by positivity)
  have hfirst : (spectralIterations epsilon p : ℝ) ≤
      (p + Real.log (16 / epsilon)) / Real.log 2 + 2 := by
    unfold spectralIterations
    push_cast
    linarith
  apply hfirst.trans
  unfold spectralIterationFactor
  apply (le_of_sub_nonneg ?_)
  have hid : ((1 + Real.log (16 / epsilon)) / Real.log 2 + 2) * (p + 1) -
      ((p + Real.log (16 / epsilon)) / Real.log 2 + 2) =
      (1 + p * Real.log (16 / epsilon)) / Real.log 2 + 2 * p := by ring
  rw [hid]
  positivity

theorem half_pow_spectralIterations_mul_exp_le {epsilon p : ℝ} (hepsilon : 0 < epsilon) :
    (1 / 2 : ℝ) ^ spectralIterations epsilon p * Real.exp p ≤ epsilon / 16 := by
  let q := spectralIterations epsilon p
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : (p + Real.log (16 / epsilon)) / Real.log 2 ≤ (q : ℝ) := by
    apply (Nat.le_ceil _).trans
    dsimp [q, spectralIterations]
    exact_mod_cast Nat.le_succ _
  have hmul := (div_le_iff₀ htwo).mp hq
  have hpow : (1 / 2 : ℝ) ^ q = Real.exp (-((q : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [one_div, inv_pow]
  calc
    (1 / 2 : ℝ) ^ q * Real.exp p = Real.exp (-((q : ℝ) * Real.log 2) + p) := by
      rw [hpow, ← Real.exp_add]
    _ ≤ Real.exp (-Real.log (16 / epsilon)) := Real.exp_le_exp.mpr (by linarith)
    _ = epsilon / 16 := by
      rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 16 / epsilon)]
      field_simp

end Erdos3.CyclicCrootSisask

end

section

namespace Erdos3

theorem log_sixteen_div_le {epsilon A : ℝ} (hepsilon : 0 < epsilon)
    (hinverse : epsilon⁻¹ ≤ Real.exp A) : Real.log (16 / epsilon) ≤ A + 4 := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    calc
      16 = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) htwo 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hb : 16 / epsilon ≤ Real.exp (A + 4) := by
    calc
      _ = 16 * epsilon⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.exp 4 * Real.exp A :=
        mul_le_mul h16 hinverse (inv_nonneg.mpr hepsilon.le) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 16 / epsilon) hb
  simpa only [Real.log_exp] using hlog

theorem CyclicCrootSisask.spectralIterations_le_logBudget {epsilon p A : ℝ}
    (hepsilon : 0 < epsilon) (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hinverse : epsilon⁻¹ ≤ Real.exp A) :
    (spectralIterations epsilon p : ℝ) ≤ 2 * (p + A + 4) + 2 := by
  have hlog := log_sixteen_div_le hepsilon hinverse
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (p + Real.log (16 / epsilon)) / Real.log 2 ≤ 2 * (p + A + 4) := by
    apply (div_le_iff₀ htwo).mpr
    have hm := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * (p + A + 4))
    nlinarith
  have hm : (⌈(p + Real.log (16 / epsilon)) / Real.log 2⌉₊ : ℝ) ≤
      (⌈2 * (p + A + 4)⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_mono hdiv
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (p + A + 4))
  unfold spectralIterations
  push_cast
  linarith

theorem affineAllowance_inverse_le_exp {epsilon A : ℝ}
    (hepsilon : 0 < epsilon) (hepsilon1 : epsilon ≤ 1)
    (hinverse : epsilon⁻¹ ≤ Real.exp A) :
    (epsilon / (2 + epsilon))⁻¹ ≤ Real.exp (A + 2) := by
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  rw [inv_div, div_eq_mul_inv]
  calc
    _ ≤ 3 * Real.exp A := mul_le_mul (by linarith) hinverse
      (inv_nonneg.mpr hepsilon.le) (by norm_num)
    _ ≤ Real.exp 2 * Real.exp A := mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add, add_comm]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteGraphEnergy
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

def shiftedAdditiveQuadruples (A : Finset G) (d : G) : Finset ((G × G) × (G × G)) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun x => x.1.1 + x.1.2 = x.2.1 + x.2.2 + d)

theorem shiftedAdditiveQuadruples_card (A : Finset G) (d : G) :
    (shiftedAdditiveQuadruples A d).card =
      ∑ r : G, ((A ×ˢ A).filter (fun x => x.1 + x.2 = r)).card *
        ((A ×ˢ A).filter (fun x => x.1 + x.2 = r - d)).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun x : (G × G) × (G × G) => x.1.1 + x.1.2)
    (t := Finset.univ) (by intro x _; exact Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro r _
  have heq : (shiftedAdditiveQuadruples A d).filter
      (fun x => x.1.1 + x.1.2 = r) =
        ((A ×ˢ A).filter (fun x => x.1 + x.2 = r)) ×ˢ
          ((A ×ˢ A).filter (fun x => x.1 + x.2 = r - d)) := by
    ext x
    simp only [shiftedAdditiveQuadruples, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨h₁, h₂⟩, hsum⟩, hr⟩
      exact ⟨⟨h₁, hr⟩, h₂, (eq_sub_iff_add_eq).mpr (hsum.symm.trans hr)⟩
    · rintro ⟨⟨h₁, hr⟩, h₂, hd⟩
      exact ⟨⟨⟨h₁, h₂⟩, hr.trans ((eq_sub_iff_add_eq).mp hd).symm⟩, hr⟩
  rw [heq, Finset.card_product]

theorem shiftedAdditiveQuadruples_card_le_energy (A : Finset G) (d : G) :
    (shiftedAdditiveQuadruples A d).card ≤ Finset.addEnergy A A := by
  rw [shiftedAdditiveQuadruples_card, Finset.addEnergy_eq_sum_sq]
  let f : G → ℕ := fun r => ((A ×ˢ A).filter (fun x => x.1 + x.2 = r)).card
  change (∑ r : G, f r * f (r - d)) ≤ ∑ r : G, f r ^ 2
  have hshift : (∑ r : G, f (r - d) ^ 2) = ∑ r : G, f r ^ 2 :=
    Fintype.sum_equiv (Equiv.subRight d) _ _ (fun _ => rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun r => f (r - d))
  rw [hshift] at hcs
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by simpa only [pow_two] using hcs)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G K : Type*} [AddCommGroup G] [AddCommGroup K]
  [Fintype G] [Fintype K] [DecidableEq G] [DecidableEq K]

def additiveGraph (H : Finset G) (b : G → K) : Finset (G × K) :=
  H.image (fun h => (h, b h))

omit [AddCommGroup G] [AddCommGroup K] [Fintype G] [Fintype K] in
theorem additiveGraph_card (H : Finset G) (b : G → K) :
    (additiveGraph H b).card = H.card :=
  Finset.card_image_of_injective H (fun _ _ h => congrArg Prod.fst h)

def additiveGraphQuadruple (b : G → K) (t : G × G × G) :
    ((G × K) × (G × K)) × ((G × K) × (G × K)) :=
  (((t.2.1 - t.1, b (t.2.1 - t.1)), (t.2.2, b t.2.2)),
    ((t.2.1, b t.2.1), (t.2.2 - t.1, b (t.2.2 - t.1))))

omit [AddCommGroup K] [Fintype G] [Fintype K] [DecidableEq G] [DecidableEq K] in
theorem additiveGraphQuadruple_injective (b : G → K) :
    Function.Injective (additiveGraphQuadruple b) := by
  intro t u h
  have hh : t.2.1 = u.2.1 := congrArg (fun x => x.2.1.1) h
  have hk : t.2.2 = u.2.2 := congrArg (fun x => x.1.2.1) h
  have hs : t.2.1 - t.1 = u.2.1 - u.1 := congrArg (fun x => x.1.1.1) h
  rw [hh, sub_eq_add_neg, sub_eq_add_neg] at hs
  exact Prod.ext (neg_injective (add_left_cancel hs)) (Prod.ext hh hk)

theorem graph_energy_of_few_quadruple_differences
    (H : Finset G) (S : Finset (G × G × G)) (b : G → K) (D : Finset K)
    (hH : ∀ t ∈ S, t.2.1 ∈ H ∧ t.2.1 - t.1 ∈ H ∧ t.2.2 ∈ H ∧ t.2.2 - t.1 ∈ H)
    (hD : ∀ t ∈ S, b (t.2.1 - t.1) + b t.2.2 - b t.2.1 - b (t.2.2 - t.1) ∈ D) :
    S.card ≤ D.card * Finset.addEnergy (additiveGraph H b) (additiveGraph H b) := by
  let δ : G × G × G → K := fun t =>
    b (t.2.1 - t.1) + b t.2.2 - b t.2.1 - b (t.2.2 - t.1)
  have hcard (d : K) : (S.filter (fun t => δ t = d)).card ≤
      (shiftedAdditiveQuadruples (additiveGraph H b) (0, d)).card := by
    apply Finset.card_le_card_of_injOn (additiveGraphQuadruple b) _
      (fun _ _ _ _ h => additiveGraphQuadruple_injective b h)
    intro t ht
    obtain ⟨htS, hδ⟩ := Finset.mem_filter.mp ht
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hH t htS
    have hmem (x : G) (hx : x ∈ H) : (x, b x) ∈ additiveGraph H b :=
      Finset.mem_image.mpr ⟨x, hx, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hmem _ h₁, hmem _ h₂⟩,
        Finset.mem_product.mpr ⟨hmem _ h₀, hmem _ h₃⟩⟩, ?_⟩
    apply Prod.ext
    · change (t.2.1 - t.1) + t.2.2 = (t.2.1 + (t.2.2 - t.1)) + 0
      abel
    · change b (t.2.1 - t.1) + b t.2.2 = (b t.2.1 + b (t.2.2 - t.1)) + d
      rw [← hδ]
      dsimp only [δ]
      abel
  calc
    S.card = ∑ d ∈ D, (S.filter (fun t => δ t = d)).card :=
      Finset.card_eq_sum_card_fiberwise hD
    _ ≤ ∑ d ∈ D, (shiftedAdditiveQuadruples (additiveGraph H b) (0, d)).card :=
      Finset.sum_le_sum (fun d _ => hcard d)
    _ ≤ ∑ _d ∈ D, Finset.addEnergy (additiveGraph H b) (additiveGraph H b) :=
      Finset.sum_le_sum (fun d _ => shiftedAdditiveQuadruples_card_le_energy _ (0, d))
    _ = _ := by simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RoundingRecoveryScale
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_rounding_modulus (l : ℕ) (hl : 0 < l) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 2 * (l : ℝ) * ε ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ 1 / (2 * (l : ℝ) * ε) ≤ (M : ℝ) ∧
      (M : ℝ) * l * ε ≤ 1 := by
  let u : ℝ := (l : ℝ) * ε
  have hu : 0 < u := mul_pos (by exact_mod_cast hl) hε
  have hu2 : 2 * u ≤ 1 := by simpa only [u, mul_assoc] using hsmall
  have hx : 2 ≤ 1 / u := (le_div_iff₀ hu).mpr hu2
  let M := ⌊1 / u⌋₊
  have hM : 0 < M := Nat.floor_pos.mpr (by linarith)
  have hfloor : (M : ℝ) ≤ 1 / u := Nat.floor_le (by positivity)
  have hlt : 1 / u < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨M, hM, ?_, ?_⟩
  · have heq : 1 / (2 * (l : ℝ) * ε) = (1 / u) / 2 := by
      dsimp only [u]
      ring
    rw [heq]
    linarith
  · have h := (le_div_iff₀ hu).mp hfloor
    simpa only [u, mul_assoc] using h

end Erdos3

end

section

namespace Erdos3

theorem rounding_recovery_error_le (M l : ℕ) [NeZero M] (hl : 0 < l)
    {ε : ℝ} (hε : 0 < ε) (hM : 1 / (2 * (l : ℝ) * ε) ≤ (M : ℝ)) :
    1 / ((M : ℝ) * l) ≤ 2 * ε := by
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hMR : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hmul := (div_le_iff₀ (by positivity : 0 < 2 * (l : ℝ) * ε)).mp hM
  apply (div_le_iff₀ (mul_pos hMR hlR)).mpr
  nlinarith

theorem exists_rounding_modulus_with_recovery (l : ℕ) (hl : 0 < l) {ε : ℝ}
    (hε : 0 < ε) (hsmall : 2 * (l : ℝ) * ε ≤ 1) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) * l * ε ≤ 1 ∧ 1 / ((M : ℝ) * l) ≤ 2 * ε := by
  obtain ⟨M, hM, hlower, hupper⟩ := exists_rounding_modulus l hl hε hsmall
  let _ : NeZero M := ⟨hM.ne'⟩
  exact ⟨M, hM, hupper, rounding_recovery_error_le M l hl hε hlower⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FreimanInverseLift
noncomputable section
namespace OAI

section

open scoped BigOperators Pointwise

namespace Erdos3.FreimanModel

def badMultipliers (q M : ℕ) [NeZero q] (x : ℤ) : Finset (ZMod q) :=
  Finset.univ.filter fun lam => M ∣ (lam * (x : ZMod q)).val

@[simp] lemma mem_badMultipliers {q M : ℕ} [NeZero q] {x : ℤ} {lam : ZMod q} :
    lam ∈ badMultipliers q M x ↔ M ∣ (lam * (x : ZMod q)).val := by
  simp [badMultipliers]

lemma card_badMultipliers_le {q M : ℕ} [NeZero q] [Fact q.Prime]
    (_hM : 0 < M) {x : ℤ} (hx : (x : ZMod q) ≠ 0) :
    (badMultipliers q M x).card ≤ q / M + 1 := by
  let f : ZMod q → ℕ := fun lam => (lam * (x : ZMod q)).val / M
  rw [← Finset.card_range (q / M + 1)]
  apply Finset.card_le_card_of_injOn f
      (s := badMultipliers q M x) (t := Finset.range (q / M + 1))
  · intro lam hlam
    dsimp only [f]
    have hval := (lam * (x : ZMod q)).val_lt
    have hdiv : (lam * (x : ZMod q)).val / M ≤ q / M :=
      Nat.div_le_div_right hval.le
    simpa only [Finset.mem_coe, Finset.mem_range, Nat.succ_eq_add_one] using
      Nat.lt_succ_of_le hdiv
  · intro lam hlam mu hmu heq
    have hlamDiv : M ∣ (lam * (x : ZMod q)).val :=
      mem_badMultipliers.mp hlam
    have hmuDiv : M ∣ (mu * (x : ZMod q)).val :=
      mem_badMultipliers.mp hmu
    dsimp only [f] at heq
    have hval : (lam * (x : ZMod q)).val = (mu * (x : ZMod q)).val := by
      calc
        (lam * (x : ZMod q)).val =
            M * ((lam * (x : ZMod q)).val / M) :=
              (Nat.mul_div_cancel' hlamDiv).symm
        _ = M * ((mu * (x : ZMod q)).val / M) := by rw [heq]
        _ = (mu * (x : ZMod q)).val := Nat.mul_div_cancel' hmuDiv
    have hprod : lam * (x : ZMod q) = mu * (x : ZMod q) := by
      rw [← ZMod.natCast_zmod_val (lam * (x : ZMod q)),
        ← ZMod.natCast_zmod_val (mu * (x : ZMod q)), hval]
    exact mul_right_cancel₀ hx hprod

lemma intCast_zmod_ne_zero_of_natAbs_lt {q : ℕ} [NeZero q]
    {x : ℤ} (hx0 : x ≠ 0) (hxq : x.natAbs < q) :
    (x : ZMod q) ≠ 0 := by
  intro hx
  have hdiv : (q : ℤ) ∣ x :=
    (CharP.intCast_eq_zero_iff (ZMod q) q x).mp hx
  have hqle : q ≤ x.natAbs := by
    exact_mod_cast Int.natAbs_le_of_dvd_ne_zero hdiv hx0
  omega

lemma card_biUnion_badMultipliers_le {q M : ℕ} [NeZero q] [Fact q.Prime]
    (hM : 0 < M) {D : Finset ℤ}
    (hx : ∀ x ∈ D, (x : ZMod q) ≠ 0) :
    (D.biUnion (badMultipliers q M)).card ≤ D.card * (q / M + 1) := by
  calc
    (D.biUnion (badMultipliers q M)).card ≤
        ∑ x ∈ D, (badMultipliers q M x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ D, (q / M + 1) := by
      gcongr with x hxD
      exact card_badMultipliers_le hM (hx x hxD)
    _ = D.card * (q / M + 1) := by simp

lemma multiplier_union_card_lt {N q : ℕ} (hN : 0 < N)
    (hq : 4 * N < q) :
    N * (q / (2 * N) + 1) < q := by
  have hden : 0 < 2 * N := by omega
  have hdiv := Nat.mul_div_le q (2 * N)
  have hmul : 2 * (N * (q / (2 * N))) ≤ q := by
    calc
      2 * (N * (q / (2 * N))) = (2 * N) * (q / (2 * N)) := by ring
      _ ≤ q := hdiv
  nlinarith

theorem exists_good_multiplier {D : Finset ℤ} {N q : ℕ}
    [NeZero q] [Fact q.Prime] (hN : 0 < N) (hcard : D.card ≤ N)
    (habs : ∀ x ∈ D, x.natAbs < q) (hq : 4 * N < q) :
    ∃ lam : ZMod q, lam ≠ 0 ∧
      ∀ x ∈ D, x ≠ 0 → ¬ (2 * N ∣ (lam * (x : ZMod q)).val) := by
  classical
  let D₀ := D.erase 0
  by_cases hD₀ : D₀.Nonempty
  · let U : Finset (ZMod q) := D₀.biUnion (badMultipliers q (2 * N))
    have hxcast : ∀ x ∈ D₀, (x : ZMod q) ≠ 0 := by
      intro x hxD
      have hxD' := Finset.mem_erase.mp hxD
      exact intCast_zmod_ne_zero_of_natAbs_lt hxD'.1 (habs x hxD'.2)
    have hUcard : U.card < q := by
      calc
        U.card ≤ D₀.card * (q / (2 * N) + 1) :=
          card_biUnion_badMultipliers_le (by omega) hxcast
        _ ≤ N * (q / (2 * N) + 1) := by
          gcongr
          exact Finset.card_erase_le.trans hcard
        _ < q := multiplier_union_card_lt hN hq
    have hUne : U ≠ Finset.univ := by
      intro hEq
      have : U.card = q := by simp [hEq]
      omega
    have hex : ∃ lam : ZMod q, lam ∉ U := by
      by_contra h
      push Not at h
      apply hUne
      ext lam
      simp [h lam]
    obtain ⟨lam, hlamU⟩ := hex
    refine ⟨lam, ?_, ?_⟩
    · intro hlam0
      have hxU : (0 : ZMod q) ∈ U := by
        obtain ⟨x, hxD₀⟩ := hD₀
        apply Finset.mem_biUnion.mpr
        refine ⟨x, hxD₀, ?_⟩
        simp
      exact hlamU (by simpa [hlam0] using hxU)
    · intro x hxD hx0 hbad
      apply hlamU
      apply Finset.mem_biUnion.mpr
      exact ⟨x, Finset.mem_erase.mpr ⟨hx0, hxD⟩,
        mem_badMultipliers.mpr hbad⟩
  · refine ⟨1, one_ne_zero, ?_⟩
    intro x hxD hx0
    exfalso
    apply hD₀
    exact ⟨x, Finset.mem_erase.mpr ⟨hx0, hxD⟩⟩

lemma multiset_sum_mem_nsmul (A : Finset ℤ) {T : Multiset ℤ}
    (hT : ∀ x ∈ T, x ∈ A) : T.sum ∈ T.card • A := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons a T ih =>
      rw [Multiset.card_cons, succ_nsmul, Finset.mem_add]
      refine ⟨T.sum, ih ?_, a, hT a (by simp), ?_⟩
      · intro x hx
        exact hT x (by simp [hx])
      · simp [add_comm]

def ruzsaRepresentative (q : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) : ℕ :=
  (lam * (a : ZMod q)).val

def ruzsaColor (q s : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) : ℕ :=
  ruzsaRepresentative q lam a / (q / (2 * s) + 1)

def ruzsaModelMap (q M : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) : ZMod M :=
  ruzsaRepresentative q lam a

lemma ruzsaRepresentative_lt (q : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) :
    ruzsaRepresentative q lam a < q := by
  exact (lam * (a : ZMod q)).val_lt

lemma ruzsaRepresentative_cast (q : ℕ) [NeZero q] (lam : ZMod q) (a : ℤ) :
    (ruzsaRepresentative q lam a : ZMod q) = lam * (a : ZMod q) := by
  exact ZMod.natCast_zmod_val _

lemma ruzsaColor_lt {q s : ℕ} [NeZero q] (lam : ZMod q)
    (hs : 0 < s) (_hq : 2 * s < q) (a : ℤ) :
    ruzsaColor q s lam a < 2 * s := by
  let L := q / (2 * s) + 1
  have hden : 0 < 2 * s := by omega
  have hqL : q < (2 * s) * L := by
    simp only [L]
    exact Nat.lt_mul_div_succ q hden
  have hrep : ruzsaRepresentative q lam a < q := ruzsaRepresentative_lt q lam a
  dsimp [ruzsaColor]
  rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]
  simpa only [L] using hrep.trans hqL

lemma ruzsaRepresentative_sub_lt_of_color_eq {q s : ℕ} [NeZero q]
    (lam : ZMod q) {a b : ℤ}
    (hcolor : ruzsaColor q s lam a = ruzsaColor q s lam b) :
    (ruzsaRepresentative q lam a : ℤ) - ruzsaRepresentative q lam b <
      (q / (2 * s) + 1 : ℕ) := by
  let L := q / (2 * s) + 1
  have hL : 0 < L := by exact Nat.succ_pos _
  have hmoda := Nat.mod_lt (ruzsaRepresentative q lam a) hL
  have hmodb := Nat.mod_lt (ruzsaRepresentative q lam b) hL
  have ha := Nat.mod_add_div (ruzsaRepresentative q lam a) L
  have hb := Nat.mod_add_div (ruzsaRepresentative q lam b) L
  have hdiv : ruzsaRepresentative q lam a / L = ruzsaRepresentative q lam b / L := by
    simpa [ruzsaColor, L] using hcolor
  have habNat : ruzsaRepresentative q lam a < ruzsaRepresentative q lam b + L := by
    calc
      ruzsaRepresentative q lam a =
          ruzsaRepresentative q lam a % L +
            L * (ruzsaRepresentative q lam a / L) := ha.symm
      _ < L + L * (ruzsaRepresentative q lam a / L) := by omega
      _ = L + L * (ruzsaRepresentative q lam b / L) := by rw [hdiv]
      _ ≤ ruzsaRepresentative q lam b + L := by omega
  have habZ : (ruzsaRepresentative q lam a : ℤ) <
      (ruzsaRepresentative q lam b : ℤ) + L := by
    exact_mod_cast habNat
  simpa only [L, Nat.cast_add, Nat.cast_one] using (show
    (ruzsaRepresentative q lam a : ℤ) - ruzsaRepresentative q lam b < (L : ℤ) by
      omega)

lemma ruzsaRepresentative_bounds_of_color_eq {q s c : ℕ} [NeZero q]
    (lam : ZMod q) {a : ℤ} (hcolor : ruzsaColor q s lam a = c) :
    c * (q / (2 * s) + 1) ≤ ruzsaRepresentative q lam a ∧
      ruzsaRepresentative q lam a < (c + 1) * (q / (2 * s) + 1) := by
  have hL : 0 < q / (2 * s) + 1 := Nat.succ_pos _
  have hdiv : ruzsaRepresentative q lam a / (q / (2 * s) + 1) = c := by
    simpa [ruzsaColor] using hcolor
  constructor
  · rw [← hdiv]
    simpa [mul_comm] using Nat.div_mul_le_self
      (ruzsaRepresentative q lam a) (q / (2 * s) + 1)
  · rw [← hdiv]
    simpa [mul_comm] using Nat.lt_mul_div_succ (ruzsaRepresentative q lam a) hL

def ruzsaRepresentativeSum (q : ℕ) [NeZero q] (lam : ZMod q)
    (T : Multiset ℤ) : ℕ :=
  (T.map (ruzsaRepresentative q lam)).sum

lemma ruzsaRepresentativeSum_bounds {q s c : ℕ} [NeZero q]
    (lam : ZMod q) {T : Multiset ℤ} (hcard : T.card = s) (hs : 0 < s)
    (hcolor : ∀ x ∈ T, ruzsaColor q s lam x = c) :
    s * (c * (q / (2 * s) + 1)) ≤ ruzsaRepresentativeSum q lam T ∧
      ruzsaRepresentativeSum q lam T < s * ((c + 1) * (q / (2 * s) + 1)) := by
  let L := q / (2 * s) + 1
  have hlo : T.card • (c * L) ≤ ruzsaRepresentativeSum q lam T := by
    have hlo' := Multiset.card_nsmul_le_sum
      (s := T.map (ruzsaRepresentative q lam)) (a := c * L) (by
        intro y hy
        rw [Multiset.mem_map] at hy
        obtain ⟨x, hxT, rfl⟩ := hy
        simpa only [L] using
          (ruzsaRepresentative_bounds_of_color_eq lam (hcolor x hxT)).1)
    simpa only [ruzsaRepresentativeSum, Multiset.card_map] using hlo'
  have hTne : T ≠ 0 := by
    intro hT
    simp [hT] at hcard
    omega
  have hhi : ruzsaRepresentativeSum q lam T < T.card • ((c + 1) * L) := by
    have hhi' := Multiset.sum_lt_sum_of_nonempty hTne fun x hxT =>
      (ruzsaRepresentative_bounds_of_color_eq lam (hcolor x hxT)).2
    simpa only [ruzsaRepresentativeSum, Multiset.map_const',
      Multiset.sum_replicate, L] using hhi'
  simpa only [hcard, L, Nat.nsmul_eq_mul] using And.intro hlo hhi

lemma ruzsaRepresentativeSum_sub_abs_lt {q s c : ℕ} [NeZero q]
    (lam : ZMod q) {T U : Multiset ℤ}
    (hTcard : T.card = s) (hUcard : U.card = s) (hs : 0 < s)
    (hTcolor : ∀ x ∈ T, ruzsaColor q s lam x = c)
    (hUcolor : ∀ x ∈ U, ruzsaColor q s lam x = c) :
    (ruzsaRepresentativeSum q lam T : ℤ) - ruzsaRepresentativeSum q lam U <
        s * (q / (2 * s) + 1) ∧
      -((s * (q / (2 * s) + 1) : ℕ) : ℤ) <
        (ruzsaRepresentativeSum q lam T : ℤ) - ruzsaRepresentativeSum q lam U := by
  obtain ⟨hTlo, hThi⟩ :=
    ruzsaRepresentativeSum_bounds lam hTcard hs hTcolor
  obtain ⟨hUlo, hUhi⟩ :=
    ruzsaRepresentativeSum_bounds lam hUcard hs hUcolor
  have hTU : ruzsaRepresentativeSum q lam T <
      ruzsaRepresentativeSum q lam U + s * (q / (2 * s) + 1) := by
    nlinarith
  have hUT : ruzsaRepresentativeSum q lam U <
      ruzsaRepresentativeSum q lam T + s * (q / (2 * s) + 1) := by
    nlinarith
  have hTU' : (ruzsaRepresentativeSum q lam T : ℤ) <
      (ruzsaRepresentativeSum q lam U : ℤ) + s * (q / (2 * s) + 1) := by
    exact_mod_cast hTU
  have hUT' : (ruzsaRepresentativeSum q lam U : ℤ) <
      (ruzsaRepresentativeSum q lam T : ℤ) + s * (q / (2 * s) + 1) := by
    exact_mod_cast hUT
  constructor <;> omega

lemma ruzsaRepresentativeSum_cast (q : ℕ) [NeZero q] (lam : ZMod q)
    (T : Multiset ℤ) :
    (ruzsaRepresentativeSum q lam T : ZMod q) = lam * (T.sum : ZMod q) := by
  induction T using Multiset.induction_on with
  | empty => simp [ruzsaRepresentativeSum]
  | @cons a T ih =>
      rw [show ruzsaRepresentativeSum q lam (a ::ₘ T) =
        ruzsaRepresentative q lam a + ruzsaRepresentativeSum q lam T by
          simp [ruzsaRepresentativeSum]]
      rw [Nat.cast_add, ruzsaRepresentative_cast, ih, Multiset.sum_cons,
        Int.cast_add]
      ring

lemma ruzsaModelMap_sum (q M : ℕ) [NeZero q] [NeZero M]
    (lam : ZMod q) (T : Multiset ℤ) :
    (T.map (ruzsaModelMap q M lam)).sum =
      (ruzsaRepresentativeSum q lam T : ZMod M) := by
  induction T using Multiset.induction_on with
  | empty => simp [ruzsaRepresentativeSum]
  | @cons a T ih =>
      simp only [ruzsaModelMap, ruzsaRepresentativeSum, Multiset.map_cons,
        Multiset.sum_cons, Nat.cast_add, ih]

lemma ruzsaBlockWidth_lt {q s : ℕ} (_hs : 0 < s) (hq : 2 * s < q) :
    s * (q / (2 * s) + 1) < q := by
  have hdiv := Nat.mul_div_le q (2 * s)
  have hhalf : 2 * (s * (q / (2 * s))) ≤ q := by
    simpa only [mul_assoc] using hdiv
  nlinarith

lemma ruzsaRepresentativeSum_sub_cast (q : ℕ) [NeZero q]
    (lam : ZMod q) (T U : Multiset ℤ) :
    (((ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U : ℤ) : ZMod q) =
      lam * ((T.sum - U.sum : ℤ) : ZMod q) := by
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    ruzsaRepresentativeSum_cast, ruzsaRepresentativeSum_cast, Int.cast_sub]
  ring

lemma ruzsaModelMap_sum_eq_iff_dvd (q M : ℕ) [NeZero q] [NeZero M]
    (lam : ZMod q) (T U : Multiset ℤ) :
    (T.map (ruzsaModelMap q M lam)).sum =
        (U.map (ruzsaModelMap q M lam)).sum ↔
      (M : ℤ) ∣ ((ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U) := by
  rw [ruzsaModelMap_sum, ruzsaModelMap_sum]
  constructor
  · intro h
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, h, sub_self]
  · intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mpr h
    simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] using hz

lemma zmod_val_eq_natAbs_of_nonneg {q : ℕ} [NeZero q]
    {y : ℤ} {z : ZMod q} (hy : 0 ≤ y) (hyq : y.natAbs < q)
    (hcast : (y : ZMod q) = z) : z.val = y.natAbs := by
  have hycoe : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
  have hcastNat : (y.natAbs : ZMod q) = z := by
    rw [← hcast]
    simpa using congrArg (fun t : ℤ => (t : ZMod q)) hycoe
  rw [← hcastNat, ZMod.val_natCast_of_lt hyq]

lemma int_natAbs_lt_of_neg_lt_and_lt {y : ℤ} {B : ℕ}
    (hlo : -(B : ℤ) < y) (hhi : y < B) : y.natAbs < B := by
  by_cases hy : 0 ≤ y
  · have hcast : (y.natAbs : ℤ) < B := by
      rw [Int.natAbs_of_nonneg hy]
      exact hhi
    exact_mod_cast hcast
  · have hyneg : 0 ≤ -y := by omega
    have hcast : ((-y).natAbs : ℤ) < B := by
      rw [Int.natAbs_of_nonneg hyneg]
      omega
    rw [Int.natAbs_neg] at hcast
    exact_mod_cast hcast

lemma ruzsaModelMap_multiset_sum_eq_iff
    {A : Finset ℤ} {s M q c : ℕ} [NeZero q] [NeZero M]
    (lam : ZMod q) (hs : 0 < s) (hq : 2 * s < q)
    (hmono : ∀ a ∈ A, ruzsaColor q s lam a = c)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 →
      ¬ (M ∣ (lam * (x : ZMod q)).val))
    {T U : Multiset ℤ}
    (hTA : ∀ x ∈ T, x ∈ A) (hUA : ∀ x ∈ U, x ∈ A)
    (hTcard : T.card = s) (hUcard : U.card = s) :
    (T.map (ruzsaModelMap q M lam)).sum =
        (U.map (ruzsaModelMap q M lam)).sum ↔ T.sum = U.sum := by
  have hTsum : T.sum ∈ s • A := by
    simpa only [hTcard] using multiset_sum_mem_nsmul A hTA
  have hUsum : U.sum ∈ s • A := by
    simpa only [hUcard] using multiset_sum_mem_nsmul A hUA
  have hTUmem : T.sum - U.sum ∈ s • A - s • A :=
    Finset.mem_sub.mpr ⟨T.sum, hTsum, U.sum, hUsum, rfl⟩
  have hUTmem : U.sum - T.sum ∈ s • A - s • A :=
    Finset.mem_sub.mpr ⟨U.sum, hUsum, T.sum, hTsum, rfl⟩
  have hshort := ruzsaRepresentativeSum_sub_abs_lt lam hTcard hUcard hs
    (fun x hx => hmono x (hTA x hx)) (fun x hx => hmono x (hUA x hx))
  have hwidth := ruzsaBlockWidth_lt hs hq
  have hsmall :
      (((ruzsaRepresentativeSum q lam T : ℤ) -
          ruzsaRepresentativeSum q lam U : ℤ)).natAbs < q := by
    have hwidthZ : ((s * (q / (2 * s) + 1) : ℕ) : ℤ) < q := by
      exact_mod_cast hwidth
    apply int_natAbs_lt_of_neg_lt_and_lt
    · exact (by omega : -(q : ℤ) <
        -((s * (q / (2 * s) + 1) : ℕ) : ℤ)).trans hshort.2
    · exact hshort.1.trans hwidthZ
  constructor
  · intro hmap
    by_contra hsum
    have hx : T.sum - U.sum ≠ 0 := sub_ne_zero.mpr hsum
    by_cases hy : 0 ≤ (ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U
    · have hdiv : (M : ℤ) ∣
          ((ruzsaRepresentativeSum q lam T : ℤ) -
            ruzsaRepresentativeSum q lam U) :=
        (ruzsaModelMap_sum_eq_iff_dvd q M lam T U).mp hmap
      have hdivNat : M ∣ (((ruzsaRepresentativeSum q lam T : ℤ) -
          ruzsaRepresentativeSum q lam U : ℤ)).natAbs :=
        Int.natCast_dvd.mp hdiv
      have hval : (lam * ((T.sum - U.sum : ℤ) : ZMod q)).val =
          (((ruzsaRepresentativeSum q lam T : ℤ) -
            ruzsaRepresentativeSum q lam U : ℤ)).natAbs := by
        apply zmod_val_eq_natAbs_of_nonneg hy hsmall
        exact ruzsaRepresentativeSum_sub_cast q lam T U
      exact hgood (T.sum - U.sum) hTUmem hx (by rwa [hval])
    · have hswapNonneg : 0 ≤ (ruzsaRepresentativeSum q lam U : ℤ) -
          ruzsaRepresentativeSum q lam T := by omega
      have hswapShort := ruzsaRepresentativeSum_sub_abs_lt lam hUcard hTcard hs
        (fun x hx => hmono x (hUA x hx)) (fun x hx => hmono x (hTA x hx))
      have hswapSmall :
          (((ruzsaRepresentativeSum q lam U : ℤ) -
            ruzsaRepresentativeSum q lam T : ℤ)).natAbs < q := by
        have hwidthZ : ((s * (q / (2 * s) + 1) : ℕ) : ℤ) < q := by
          exact_mod_cast hwidth
        apply int_natAbs_lt_of_neg_lt_and_lt
        · exact (by omega : -(q : ℤ) <
            -((s * (q / (2 * s) + 1) : ℕ) : ℤ)).trans hswapShort.2
        · exact hswapShort.1.trans hwidthZ
      have hdiv : (M : ℤ) ∣
          ((ruzsaRepresentativeSum q lam U : ℤ) -
            ruzsaRepresentativeSum q lam T) :=
        (ruzsaModelMap_sum_eq_iff_dvd q M lam U T).mp hmap.symm
      have hdivNat : M ∣ (((ruzsaRepresentativeSum q lam U : ℤ) -
          ruzsaRepresentativeSum q lam T : ℤ)).natAbs :=
        Int.natCast_dvd.mp hdiv
      have hval : (lam * ((U.sum - T.sum : ℤ) : ZMod q)).val =
          (((ruzsaRepresentativeSum q lam U : ℤ) -
            ruzsaRepresentativeSum q lam T : ℤ)).natAbs := by
        apply zmod_val_eq_natAbs_of_nonneg hswapNonneg hswapSmall
        exact ruzsaRepresentativeSum_sub_cast q lam U T
      have hx' : U.sum - T.sum ≠ 0 := sub_ne_zero.mpr (Ne.symm hsum)
      exact hgood (U.sum - T.sum) hUTmem hx' (by rwa [hval])
  · intro hsum
    have hcast : ((((ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U : ℤ) : ZMod q)) = 0 := by
      rw [ruzsaRepresentativeSum_sub_cast, hsum, sub_self, Int.cast_zero, mul_zero]
    have hdiv : (q : ℤ) ∣ ((ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hcast
    have hzero : (ruzsaRepresentativeSum q lam T : ℤ) -
        ruzsaRepresentativeSum q lam U = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
      simpa only [Int.natAbs_natCast] using hsmall
    have hrepeq : ruzsaRepresentativeSum q lam T =
        ruzsaRepresentativeSum q lam U := by omega
    rw [ruzsaModelMap_sum, ruzsaModelMap_sum, hrepeq]

theorem isAddFreimanIso_ruzsaModelMap
    {A : Finset ℤ} {s M q c : ℕ} [NeZero q] [NeZero M]
    (lam : ZMod q) (hs : 0 < s) (hq : 2 * s < q)
    (hmono : ∀ a ∈ A, ruzsaColor q s lam a = c)
    (hgood : ∀ x ∈ s • A - s • A, x ≠ 0 →
      ¬ (M ∣ (lam * (x : ZMod q)).val)) :
    IsAddFreimanIso s (A : Set ℤ)
      (A.image (ruzsaModelMap q M lam) : Set (ZMod M))
      (ruzsaModelMap q M lam) := by
  let f := ruzsaModelMap q M lam
  have hrel {T U : Multiset ℤ}
      (hTA : ∀ x ∈ T, x ∈ A) (hUA : ∀ x ∈ U, x ∈ A)
      (hTcard : T.card = s) (hUcard : U.card = s) :
      (T.map f).sum = (U.map f).sum ↔ T.sum = U.sum :=
    ruzsaModelMap_multiset_sum_eq_iff lam hs hq hmono hgood
      hTA hUA hTcard hUcard
  have hinj : Set.InjOn f (A : Set ℤ) := by
    intro a ha b hb hab
    have hrepl := hrel
      (T := Multiset.replicate s a) (U := Multiset.replicate s b)
      (by intro x hx; simpa [Multiset.eq_of_mem_replicate hx] using ha)
      (by intro x hx; simpa [Multiset.eq_of_mem_replicate hx] using hb)
      (by simp) (by simp)
    have hsum := hrepl.mp (by simp [f, hab])
    simp only [Multiset.sum_replicate, nsmul_eq_mul] at hsum
    have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
    nlinarith
  refine ⟨⟨?_, hinj, ?_⟩, ?_⟩
  · intro a ha
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, Finset.mem_coe.mp ha, rfl⟩)
  · intro z hz
    rw [Finset.mem_coe, Finset.mem_image] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  · intro T U hTA hUA hTcard hUcard
    apply hrel
    · intro x hx
      exact Finset.mem_coe.mp (hTA hx)
    · intro x hx
      exact Finset.mem_coe.mp (hUA hx)
    · exact hTcard
    · exact hUcard

lemma exists_nonempty_large_color_fiber {A : Finset ℤ} {k : ℕ}
    (hA : A.Nonempty) (hk : 0 < k) (f : ℤ → ℕ)
    (hf : ∀ a ∈ A, f a < k) :
    ∃ c < k, let B := A.filter fun a => f a = c
      B.Nonempty ∧ A.card / k ≤ B.card := by
  classical
  by_cases hquot : A.card / k = 0
  · obtain ⟨a, ha⟩ := hA
    refine ⟨f a, hf a ha, ?_⟩
    dsimp
    constructor
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    · simp [hquot]
  · obtain ⟨c, hc, hcard⟩ :=
      Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
        (s := A) (t := Finset.range k) (f := f)
        (fun a ha => Finset.mem_range.mpr (hf a ha))
        ⟨0, Finset.mem_range.mpr hk⟩
        (by simpa using Nat.mul_div_le A.card k)
    refine ⟨c, Finset.mem_range.mp hc, ?_⟩
    dsimp
    exact ⟨Finset.card_pos.mp ((Nat.pos_of_ne_zero hquot).trans_le hcard), hcard⟩

lemma exists_nonempty_large_color_fiber_mul {A : Finset ℤ} {k : ℕ}
    (hA : A.Nonempty) (hk : 0 < k) (f : ℤ → ℕ)
    (hf : ∀ a ∈ A, f a < k) :
    ∃ c < k, let B := A.filter fun a => f a = c
      B.Nonempty ∧ A.card ≤ k * B.card := by
  classical
  let n := (A.card - 1) / k
  have hApos : 0 < A.card := Finset.card_pos.mpr hA
  have hkn : k * n < A.card := by
    have hle : k * n ≤ A.card - 1 := by
      simpa only [n] using Nat.mul_div_le (A.card - 1) k
    omega
  obtain ⟨c, hc, hcard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := A) (t := Finset.range k) (f := f)
      (fun a ha => Finset.mem_range.mpr (hf a ha)) (by simpa using hkn)
  refine ⟨c, Finset.mem_range.mp hc, ?_⟩
  dsimp
  have hceil : A.card - 1 < k * (n + 1) := by
    simpa only [n] using Nat.lt_mul_div_succ (A.card - 1) hk
  have hmul : k * (n + 1) ≤
      k * (A.filter fun a => f a = c).card := by
    exact Nat.mul_le_mul_left k (by omega)
  constructor
  · exact Finset.card_pos.mp ((Nat.zero_le n).trans_lt hcard)
  · have hpred : A.card - 1 + 1 = A.card :=
      Nat.sub_one_add_one hApos.ne'
    have hlt : A.card - 1 <
        k * (A.filter fun a => f a = c).card := hceil.trans_le hmul
    omega

theorem exists_large_cyclic_freiman_model (A : Finset ℤ) (s : ℕ)
    (hA : A.Nonempty) (hs : 0 < s) :
    let D := s • A - s • A
    ∃ (A' : Finset ℤ) (B : Finset (ZMod (2 * D.card)))
      (f : ℤ → ZMod (2 * D.card)),
      A'.Nonempty ∧ A' ⊆ A ∧ A.card ≤ (2 * s) * A'.card ∧
        B = A'.image f ∧ IsAddFreimanIso s (A' : Set ℤ) (B : Set _) f := by
  classical
  let D := s • A - s • A
  have hD : D.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    have hsum : (Multiset.replicate s a).sum ∈ s • A := by
      simpa using multiset_sum_mem_nsmul A (T := Multiset.replicate s a)
        (by intro x hx; simpa [Multiset.eq_of_mem_replicate hx] using ha)
    exact ⟨0, Finset.mem_sub.mpr ⟨_, hsum, _, hsum, sub_self _⟩⟩
  have hDcard : 0 < D.card := Finset.card_pos.mpr hD
  let R := D.sup Int.natAbs
  let K := max (max (4 * D.card) (2 * s)) R + 1
  obtain ⟨q, hKq, hqPrime⟩ := Nat.exists_infinite_primes K
  have h4q : 4 * D.card < q := by
    dsimp [K] at hKq
    omega
  have h2sq : 2 * s < q := by
    dsimp [K] at hKq
    omega
  have hRq : R < q := by
    dsimp [K] at hKq
    omega
  let : Fact q.Prime := ⟨hqPrime⟩
  let : NeZero q := ⟨hqPrime.ne_zero⟩
  obtain ⟨lam, hlam, hgood⟩ := exists_good_multiplier
    (D := D) (N := D.card) (q := q) hDcard le_rfl
    (fun x hx => (Finset.le_sup hx).trans_lt hRq) h4q
  obtain ⟨c, hc, hfiber⟩ :=
    exists_nonempty_large_color_fiber_mul hA (by omega)
      (ruzsaColor q s lam) (fun a _ha => ruzsaColor_lt lam hs h2sq a)
  let A' := A.filter fun a => ruzsaColor q s lam a = c
  have hA'ne : A'.Nonempty := hfiber.1
  have hA'card : A.card ≤ (2 * s) * A'.card := hfiber.2
  have hA'sub : A' ⊆ A := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  have hmono : ∀ a ∈ A', ruzsaColor q s lam a = c := by
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  have hsumSub : s • A' ⊆ s • A := by
    exact nsmul_le_nsmul_right hA'sub s
  have hdiffSub : s • A' - s • A' ⊆ D := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
    exact Finset.mem_sub.mpr ⟨u, hsumSub hu, v, hsumSub hv, rfl⟩
  have hgood' : ∀ x ∈ s • A' - s • A', x ≠ 0 →
      ¬ (2 * D.card ∣ (lam * (x : ZMod q)).val) := by
    intro x hx hx0
    exact hgood x (hdiffSub hx) hx0
  have hM : 0 < 2 * D.card := by omega
  let : NeZero (2 * D.card) := ⟨hM.ne'⟩
  let f : ℤ → ZMod (2 * D.card) := ruzsaModelMap q (2 * D.card) lam
  let B := A'.image f
  refine ⟨A', B, f, hA'ne, hA'sub, hA'card, rfl, ?_⟩
  exact isAddFreimanIso_ruzsaModelMap lam hs h2sq hmono hgood'

end Erdos3.FreimanModel

end

section

open scoped BigOperators Pointwise

namespace Erdos3.FreimanModel

noncomputable section

structure FourfoldPresentation (β : Type*) where
  pos₁ : β
  pos₂ : β
  neg₁ : β
  neg₂ : β

namespace FourfoldPresentation

variable {β : Type*} [AddCommGroup β]

def eval (p : FourfoldPresentation β) : β :=
  p.pos₁ + p.pos₂ - p.neg₁ - p.neg₂

def Mem (B : Finset β) (p : FourfoldPresentation β) : Prop :=
  p.pos₁ ∈ B ∧ p.pos₂ ∈ B ∧ p.neg₁ ∈ B ∧ p.neg₂ ∈ B

end FourfoldPresentation

variable {α β : Type*} [AddCommGroup α] [AddCommGroup β]
  [DecidableEq β]

lemma mem_two_nsmul_sub_two_nsmul_iff
    {B : Finset β} {x : β} :
    x ∈ 2 • B - 2 • B ↔
      ∃ p : FourfoldPresentation β,
        p.Mem B ∧ p.eval = x := by
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_sub.mp hx
    rw [show 2 • B = B + B by simp [two_nsmul]] at hu hv
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hu
    obtain ⟨c, hc, d, hd, hcd⟩ := Finset.mem_add.mp hv
    refine ⟨⟨a, b, c, d⟩, ⟨ha, hb, hc, hd⟩, ?_⟩
    dsimp only [FourfoldPresentation.eval]
    rw [← huv, ← hab, ← hcd]
    abel
  · rintro ⟨p, hp, rfl⟩
    apply Finset.mem_sub.mpr
    refine ⟨p.pos₁ + p.pos₂, ?_, p.neg₁ + p.neg₂, ?_, ?_⟩
    · rw [show 2 • B = B + B by simp [two_nsmul]]
      exact Finset.mem_add.mpr ⟨p.pos₁, hp.1, p.pos₂, hp.2.1, rfl⟩
    · rw [show 2 • B = B + B by simp [two_nsmul]]
      exact Finset.mem_add.mpr ⟨p.neg₁, hp.2.2.1, p.neg₂, hp.2.2.2, rfl⟩
    · dsimp only [FourfoldPresentation.eval]
      abel

noncomputable def defaultFourfoldPresentation (B : Finset β)
    (hB : B.Nonempty) : FourfoldPresentation β :=
  let b := Classical.choose hB
  ⟨b, b, b, b⟩

noncomputable def selectedFourfoldPresentation (B : Finset β)
    (hB : B.Nonempty) (x : β) : FourfoldPresentation β := by
  classical
  exact if hx : ∃ p : FourfoldPresentation β, p.Mem B ∧ p.eval = x then
      Classical.choose hx
    else defaultFourfoldPresentation B hB

lemma selectedFourfoldPresentation_spec (B : Finset β)
    (hB : B.Nonempty) {x : β} (hx : x ∈ 2 • B - 2 • B) :
    (selectedFourfoldPresentation B hB x).Mem B ∧
      (selectedFourfoldPresentation B hB x).eval = x := by
  have hex := mem_two_nsmul_sub_two_nsmul_iff.mp hx
  simp only [selectedFourfoldPresentation, dite_eq_left hex]
  exact Classical.choose_spec hex

def fourfoldMapValue (g : β → α) (p : FourfoldPresentation β) : α :=
  g p.pos₁ + g p.pos₂ - g p.neg₁ - g p.neg₂

lemma fourfold_sub_eq_iff_cross_add {G : Type*} [AddCommGroup G]
    (a b c d e f g h : G) :
    a + b - c - d = e + f - g - h ↔
      a + b + g + h = e + f + c + d := by
  constructor
  · intro heq
    calc
      a + b + g + h = (a + b - c - d) + (c + d + g + h) := by abel
      _ = (e + f - g - h) + (c + d + g + h) := by rw [heq]
      _ = e + f + c + d := by abel
  · intro heq
    calc
      a + b - c - d =
          (a + b + g + h) - (c + d + g + h) := by abel
      _ = (e + f + c + d) - (c + d + g + h) := by rw [heq]
      _ = e + f - g - h := by abel

lemma add_fourfold_sub_eq_iff_cross_add {G : Type*} [AddCommGroup G]
    (a₁ a₂ c₁ c₂ b₁ b₂ d₁ d₂
      e₁ e₂ g₁ g₂ f₁ f₂ h₁ h₂ : G) :
    (a₁ + a₂ - c₁ - c₂) + (b₁ + b₂ - d₁ - d₂) =
        (e₁ + e₂ - g₁ - g₂) + (f₁ + f₂ - h₁ - h₂) ↔
      a₁ + a₂ + b₁ + b₂ + g₁ + g₂ + h₁ + h₂ =
        e₁ + e₂ + f₁ + f₂ + c₁ + c₂ + d₁ + d₂ := by
  constructor
  · intro heq
    calc
      a₁ + a₂ + b₁ + b₂ + g₁ + g₂ + h₁ + h₂ =
          ((a₁ + a₂ - c₁ - c₂) + (b₁ + b₂ - d₁ - d₂)) +
            (c₁ + c₂ + d₁ + d₂ + g₁ + g₂ + h₁ + h₂) := by abel
      _ = ((e₁ + e₂ - g₁ - g₂) + (f₁ + f₂ - h₁ - h₂)) +
            (c₁ + c₂ + d₁ + d₂ + g₁ + g₂ + h₁ + h₂) := by rw [heq]
      _ = e₁ + e₂ + f₁ + f₂ + c₁ + c₂ + d₁ + d₂ := by abel
  · intro heq
    calc
      (a₁ + a₂ - c₁ - c₂) + (b₁ + b₂ - d₁ - d₂) =
          (a₁ + a₂ + b₁ + b₂ + g₁ + g₂ + h₁ + h₂) -
            (c₁ + c₂ + d₁ + d₂ + g₁ + g₂ + h₁ + h₂) := by abel
      _ = (e₁ + e₂ + f₁ + f₂ + c₁ + c₂ + d₁ + d₂) -
            (c₁ + c₂ + d₁ + d₂ + g₁ + g₂ + h₁ + h₂) := by rw [heq]
      _ = (e₁ + e₂ - g₁ - g₂) + (f₁ + f₂ - h₁ - h₂) := by abel

omit [DecidableEq β] in
lemma fourfoldMapValue_eq_iff_eval_eq
    {A : Set α} {B : Finset β} {g : β → α}
    (hg : IsAddFreimanIso 4 (B : Set β) A g)
    {p r : FourfoldPresentation β} (hp : p.Mem B) (hr : r.Mem B) :
    fourfoldMapValue g p = fourfoldMapValue g r ↔ p.eval = r.eval := by
  let s : Multiset β :=
    p.pos₁ ::ₘ p.pos₂ ::ₘ r.neg₁ ::ₘ r.neg₂ ::ₘ 0
  let t : Multiset β :=
    r.pos₁ ::ₘ r.pos₂ ::ₘ p.neg₁ ::ₘ p.neg₂ ::ₘ 0
  have hsB : ∀ ⦃x⦄, x ∈ s → x ∈ (B : Set β) := by
    intro x hx
    simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hp.1, hp.2.1, hr.2.2.1, hr.2.2.2]
  have htB : ∀ ⦃x⦄, x ∈ t → x ∈ (B : Set β) := by
    intro x hx
    simp only [t, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hr.1, hr.2.1, hp.2.2.1, hp.2.2.2]
  have hrel := hg.map_sum_eq_map_sum hsB htB (by simp [s]) (by simp [t])
  have hs : s.sum = p.pos₁ + p.pos₂ + r.neg₁ + r.neg₂ := by
    simp [s]
    abel
  have ht : t.sum = r.pos₁ + r.pos₂ + p.neg₁ + p.neg₂ := by
    simp [t]
    abel
  have hgs : (s.map g).sum =
      g p.pos₁ + g p.pos₂ + g r.neg₁ + g r.neg₂ := by
    simp [s]
    abel
  have hgt : (t.map g).sum =
      g r.pos₁ + g r.pos₂ + g p.neg₁ + g p.neg₂ := by
    simp [t]
    abel
  rw [hs, ht, hgs, hgt] at hrel
  exact (fourfold_sub_eq_iff_cross_add
    (g p.pos₁) (g p.pos₂) (g p.neg₁) (g p.neg₂)
    (g r.pos₁) (g r.pos₂) (g r.neg₁) (g r.neg₂)).trans
      (hrel.trans (fourfold_sub_eq_iff_cross_add
        p.pos₁ p.pos₂ p.neg₁ p.neg₂ r.pos₁ r.pos₂ r.neg₁ r.neg₂).symm)

noncomputable def freimanFourfoldLift (B : Finset β) (hB : B.Nonempty)
    (g : β → α) (x : β) : α :=
  fourfoldMapValue g (selectedFourfoldPresentation B hB x)

lemma freimanFourfoldLift_eq_of_presentation
    {A : Set α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : IsAddFreimanIso 4 (B : Set β) A g)
    {x : β} (hx : x ∈ 2 • B - 2 • B)
    {p : FourfoldPresentation β} (hp : p.Mem B) (hpx : p.eval = x) :
    freimanFourfoldLift B hB g x = fourfoldMapValue g p := by
  have hs := selectedFourfoldPresentation_spec B hB hx
  apply (fourfoldMapValue_eq_iff_eval_eq hg hs.1 hp).mpr
  exact hs.2.trans hpx.symm

lemma freimanFourfoldLift_mem_two_nsmul_sub_two_nsmul [DecidableEq α]
    {A : Finset α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : Set.MapsTo g (B : Set β) (A : Set α))
    {x : β} (hx : x ∈ 2 • B - 2 • B) :
    freimanFourfoldLift B hB g x ∈ 2 • A - 2 • A := by
  let p := selectedFourfoldPresentation B hB x
  have hp := selectedFourfoldPresentation_spec B hB hx
  rw [mem_two_nsmul_sub_two_nsmul_iff]
  refine ⟨⟨g p.pos₁, g p.pos₂, g p.neg₁, g p.neg₂⟩, ?_, rfl⟩
  exact ⟨hg hp.1.1, hg hp.1.2.1, hg hp.1.2.2.1, hg hp.1.2.2.2⟩

theorem freimanFourfoldLift_injOn
    {A : Set α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : IsAddFreimanIso 4 (B : Set β) A g) :
    Set.InjOn (freimanFourfoldLift B hB g) (2 • B - 2 • B : Finset β) := by
  intro x hx y hy hxy
  have hsx := selectedFourfoldPresentation_spec B hB hx
  have hsy := selectedFourfoldPresentation_spec B hB hy
  have heval := (fourfoldMapValue_eq_iff_eval_eq hg hsx.1 hsy.1).mp hxy
  rw [hsx.2, hsy.2] at heval
  exact heval

lemma freimanFourfoldLift_add_eq_add
    {A : Set α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : IsAddFreimanIso 8 (B : Set β) A g)
    {x y z w : β}
    (hx : x ∈ 2 • B - 2 • B) (hy : y ∈ 2 • B - 2 • B)
    (hz : z ∈ 2 • B - 2 • B) (hw : w ∈ 2 • B - 2 • B) :
    freimanFourfoldLift B hB g x + freimanFourfoldLift B hB g y =
        freimanFourfoldLift B hB g z + freimanFourfoldLift B hB g w ↔
      x + y = z + w := by
  let px := selectedFourfoldPresentation B hB x
  let py := selectedFourfoldPresentation B hB y
  let pz := selectedFourfoldPresentation B hB z
  let pw := selectedFourfoldPresentation B hB w
  have hpx := selectedFourfoldPresentation_spec B hB hx
  have hpy := selectedFourfoldPresentation_spec B hB hy
  have hpz := selectedFourfoldPresentation_spec B hB hz
  have hpw := selectedFourfoldPresentation_spec B hB hw
  let s : Multiset β := px.pos₁ ::ₘ px.pos₂ ::ₘ py.pos₁ ::ₘ py.pos₂ ::ₘ
    pz.neg₁ ::ₘ pz.neg₂ ::ₘ pw.neg₁ ::ₘ pw.neg₂ ::ₘ 0
  let t : Multiset β := pz.pos₁ ::ₘ pz.pos₂ ::ₘ pw.pos₁ ::ₘ pw.pos₂ ::ₘ
    px.neg₁ ::ₘ px.neg₂ ::ₘ py.neg₁ ::ₘ py.neg₂ ::ₘ 0
  have hsB : ∀ ⦃a⦄, a ∈ s → a ∈ (B : Set β) := by
    intro a ha
    simp only [s, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hpx.1.1, hpx.1.2.1, hpy.1.1, hpy.1.2.1,
      hpz.1.2.2.1, hpz.1.2.2.2, hpw.1.2.2.1, hpw.1.2.2.2]
  have htB : ∀ ⦃a⦄, a ∈ t → a ∈ (B : Set β) := by
    intro a ha
    simp only [t, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hpz.1.1, hpz.1.2.1, hpw.1.1, hpw.1.2.1,
      hpx.1.2.2.1, hpx.1.2.2.2, hpy.1.2.2.1, hpy.1.2.2.2]
  have hrel := hg.map_sum_eq_map_sum hsB htB (by simp [s]) (by simp [t])
  have hs : s.sum = px.pos₁ + px.pos₂ + py.pos₁ + py.pos₂ +
      pz.neg₁ + pz.neg₂ + pw.neg₁ + pw.neg₂ := by
    simp [s]
    abel
  have ht : t.sum = pz.pos₁ + pz.pos₂ + pw.pos₁ + pw.pos₂ +
      px.neg₁ + px.neg₂ + py.neg₁ + py.neg₂ := by
    simp [t]
    abel
  have hgs : (s.map g).sum =
      g px.pos₁ + g px.pos₂ + g py.pos₁ + g py.pos₂ +
        g pz.neg₁ + g pz.neg₂ + g pw.neg₁ + g pw.neg₂ := by
    simp [s]
    abel
  have hgt : (t.map g).sum =
      g pz.pos₁ + g pz.pos₂ + g pw.pos₁ + g pw.pos₂ +
        g px.neg₁ + g px.neg₂ + g py.neg₁ + g py.neg₂ := by
    simp [t]
    abel
  rw [hs, ht, hgs, hgt] at hrel
  have hmapCross := add_fourfold_sub_eq_iff_cross_add
    (g px.pos₁) (g px.pos₂) (g px.neg₁) (g px.neg₂)
    (g py.pos₁) (g py.pos₂) (g py.neg₁) (g py.neg₂)
    (g pz.pos₁) (g pz.pos₂) (g pz.neg₁) (g pz.neg₂)
    (g pw.pos₁) (g pw.pos₂) (g pw.neg₁) (g pw.neg₂)
  have horiginalCross := add_fourfold_sub_eq_iff_cross_add
    px.pos₁ px.pos₂ px.neg₁ px.neg₂ py.pos₁ py.pos₂ py.neg₁ py.neg₂
    pz.pos₁ pz.pos₂ pz.neg₁ pz.neg₂ pw.pos₁ pw.pos₂ pw.neg₁ pw.neg₂
  have hvalues :
      px.eval + py.eval = pz.eval + pw.eval ↔ x + y = z + w := by
    rw [hpx.2, hpy.2, hpz.2, hpw.2]
  exact hmapCross.trans (hrel.trans (horiginalCross.symm.trans hvalues))

theorem freimanFourfoldLift_isAddFreimanIso
    {A : Set α} {B : Finset β} (hB : B.Nonempty) {g : β → α}
    (hg : IsAddFreimanIso 8 (B : Set β) A g) :
    IsAddFreimanIso 2 ((2 • B - 2 • B : Finset β) : Set β)
      ((freimanFourfoldLift B hB g) ''
        ((2 • B - 2 • B : Finset β) : Set β))
      (freimanFourfoldLift B hB g) := by
  rw [isAddFreimanIso_two]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      exact ⟨x, hx, rfl⟩
    · exact freimanFourfoldLift_injOn hB (hg.mono (hmn := by omega))
    · intro y hy
      exact hy
  · intro x hx y hy z hz w hw
    exact freimanFourfoldLift_add_eq_add hB hg hx hy hz hw

end

end Erdos3.FreimanModel

end

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_fourfold_lift_of_eight_iso {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (A : Finset G) (B : Finset H) (hB : B.Nonempty) (f : G → H)
    (hf : IsAddFreimanIso 8 (A : Set G) (B : Set H) f) :
    ∃ L : H → G,
      Set.MapsTo L (2 • B - 2 • B : Finset H) (2 • A - 2 • A : Finset G) ∧
      Set.InjOn L (2 • B - 2 • B : Finset H) ∧ L 0 = 0 ∧
      ∀ x ∈ 2 • B - 2 • B, ∀ y ∈ 2 • B - 2 • B,
        ∀ z ∈ 2 • B - 2 • B, ∀ w ∈ 2 • B - 2 • B,
          L x + L y = L z + L w ↔ x + y = z + w := by
  classical
  let g := Function.invFunOn f (A : Set G)
  have hg : IsAddFreimanIso 8 (B : Set H) (A : Set G) g := hf.invFunOn
  have hg4 : IsAddFreimanIso 4 (B : Set H) (A : Set G) g := hg.mono (hmn := by decide)
  let L := freimanFourfoldLift B hB g
  refine ⟨L, ?_, freimanFourfoldLift_injOn hB hg4, ?_, ?_⟩
  · intro x hx
    exact freimanFourfoldLift_mem_two_nsmul_sub_two_nsmul hB hg.bijOn.mapsTo hx
  · obtain ⟨b, hb⟩ := hB.exists_mem
    let p : FourfoldPresentation H := ⟨b, b, b, b⟩
    have hp : p.Mem B := ⟨hb, hb, hb, hb⟩
    have hpx : p.eval = 0 := by simp [p, FourfoldPresentation.eval]
    have hz : (0 : H) ∈ 2 • B - 2 • B :=
      mem_two_nsmul_sub_two_nsmul_iff.mpr ⟨p, hp, hpx⟩
    change freimanFourfoldLift B hB g 0 = 0
    rw [freimanFourfoldLift_eq_of_presentation hB hg4 hz hp hpx]
    simp [fourfoldMapValue, p]
  · intro x hx y hy z hz w hw
    exact freimanFourfoldLift_add_eq_add hB hg hx hy hz hw

end Erdos3.FreimanModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SmallDifferenceGrowth
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Pointwise

theorem higher_difference_card_le {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (hA : A.Nonempty) {K : ℝ}
    (hsmall : ((A - A).card : ℝ) ≤ K * A.card) (m n : ℕ) :
    ((m • A - n • A).card : ℝ) ≤ K ^ (m + n) * A.card := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hA A m n
  have hreal : ((m • A - n • A).card : ℝ) ≤
      (((A - A).card : ℝ) / A.card) ^ (m + n) * A.card := by
    have hc := (NNRat.cast_le (K := ℝ)).mpr h
    simpa only [NNRat.cast_natCast, NNRat.cast_mul, NNRat.cast_pow,
      NNRat.cast_div] using hc
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hratio : ((A - A).card : ℝ) / A.card ≤ K :=
    (div_le_iff₀ hcard).mpr hsmall
  exact hreal.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hratio _) hcard.le)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BSGIndicator
noncomputable section
namespace OAI

section

section BSGIndicatorNotation

scoped[Indicator] notation3 "𝟭_[" s ", " R "]" => Set.indicator s fun _ ↦ (1 : R)

open scoped Indicator

scoped[Indicator] notation3 "𝟭_[" s "]" => 𝟭_[s, _]

end BSGIndicatorNotation

section BSGIndicatorAlgebra

open scoped Indicator

variable {F α β M₀ N₀ : Type*}

namespace Set
open scoped _root_.Set
variable [MonoidWithZero M₀] [MonoidWithZero N₀] {s : Set α}

lemma indicator_one_inter_apply (s t : Set α) (x : α) : 𝟭_[s ∩ t, M₀] x = 𝟭_[s] x * 𝟭_[t] x := by
  classical simp [_root_.Set.indicator_apply, ← ite_and, and_comm]

lemma indicator_one_inter (s t : Set α) : 𝟭_[s ∩ t, M₀] = 𝟭_[s] * 𝟭_[t] :=
  funext <| indicator_one_inter_apply _ _

lemma map_indicator_one [FunLike F M₀ N₀] [MonoidWithZeroHomClass F M₀ N₀] (f : F) (s : Set α)
    (x : α) : f (𝟭_[s] x) = 𝟭_[s] x := by classical exact MonoidWithZeroHom.map_ite_one_zero ..

variable (M₀) in
@[simp] lemma indicator_one_image (e : α ≃ β) (s : Set α) (b : β) :
    𝟭_[e '' s, M₀] b = 𝟭_[s] (e.symm b) := by classical simp [_root_.Set.indicator_apply]

variable [Nontrivial M₀] {a : α}

@[simp high] lemma indicator_one_apply_eq_zero : 𝟭_[s, M₀] a = 0 ↔ a ∉ s := by
  classical exact one_ne_zero.ite_eq_right_iff

lemma indicator_one_apply_ne_zero : 𝟭_[s, M₀] a ≠ 0 ↔ a ∈ s := by
  classical exact one_ne_zero.ite_ne_right_iff

@[simp high] lemma indicator_one_eq_zero : 𝟭_[s, M₀] = 0 ↔ s = ∅ := by
  simp [funext_iff, _root_.Set.eq_empty_iff_forall_notMem]

lemma indicator_one_ne_zero : 𝟭_[s, M₀] ≠ 0 ↔ s.Nonempty := by simp [_root_.Set.nonempty_iff_ne_empty]

variable (M₀) in
@[simp high] lemma support_indicator_one : 𝟭_[s, M₀].support = s := by
  ext; exact indicator_one_apply_ne_zero

end Set

end BSGIndicatorAlgebra

section BSGIndicatorOrder

open scoped Indicator

namespace Set
open scoped _root_.Set
variable {α M : Type*} [Zero M] [One M]

section Preorder
variable [Preorder M] [ZeroLEOneClass M] {s : Set α}

@[simp] lemma indicator_one_nonneg : 0 ≤ s.indicator (fun _ ↦ (1 : M)) :=
  _root_.Set.indicator_nonneg (by simp)

@[simp] lemma indicator_one_apply_nonneg {a : α} :
    0 ≤ s.indicator (fun _ ↦ (1 : M)) a := indicator_one_nonneg a

end Preorder

section PartialOrder
variable [PartialOrder M] [ZeroLEOneClass M] [NeZero (1 : M)] {s : Set α}

@[simp]
lemma indicator_one_pos [Nontrivial M] : 0 < s.indicator (fun _ ↦ (1 : M)) ↔ s.Nonempty := by
  classical
  simp [_root_.Set.indicator_apply, lt_iff_le_not_ge, Pi.le_def, apply_ite, ite_apply, Set.Nonempty,
    zero_lt_one.not_ge]

end PartialOrder
end Set

end BSGIndicatorOrder

section BSGIndicatorStar

open scoped ComplexConjugate Indicator

namespace Set
open scoped _root_.Set
variable {α R : Type*} [CommSemiring R] [StarRing R]

@[simp] lemma conj_indicator_one_apply (s : Set α) (a : α) : conj (𝟭_[s, R] a) = 𝟭_[s] a := by
  classical simp [_root_.Set.indicator_apply]

@[simp] lemma conj_indicator_one (s : Set α) : conj 𝟭_[s, R] = 𝟭_[s] := by ext; simp

end Set

end BSGIndicatorStar

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.BSGDensity
noncomputable section
namespace OAI

section

section BSGCast

namespace NNRat
open scoped _root_.NNRat
variable {K : Type*} [DivisionRing K] [CharZero K]

@[simp] lemma cast_sub {p q : ℚ≥0} (h : p ≤ q) : (↑(q - p) : K) = q - p := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact tsub_add_cancel_of_le h

end NNRat

end BSGCast

section BSGDensity

namespace Finset
open scoped _root_.Finset
variable {K α β : Type*} [DivisionRing K] [CharZero K] [Fintype α] [Fintype β]
  {s t : Finset α} {a : α}

@[simp] lemma dens_product (s : Finset α) (t : Finset β) : (s ×ˢ t).dens = s.dens * t.dens := by
  simp [_root_.Finset.dens, mul_div_mul_comm]

variable [DecidableEq α]

lemma dens_union_eq_dens_add_dens : (s ∪ t).dens = s.dens + t.dens ↔ Disjoint s t := by
  rw [← _root_.Finset.dens_union_add_dens_inter]; simp [_root_.Finset.disjoint_iff_inter_eq_empty]

@[grind =]
lemma dens_sdiff_of_subset (h : s ⊆ t) : (t \ s).dens = t.dens - s.dens := by
  suffices (t \ s).dens = (t \ s ∪ s).dens - s.dens by rwa [_root_.Finset.sdiff_union_of_subset h] at this
  rw [_root_.Finset.dens_union_of_disjoint _root_.Finset.sdiff_disjoint, add_tsub_cancel_right]

lemma cast_dens_inter : ((s ∩ t).dens : K) = s.dens + t.dens - (s ∪ t).dens := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact _root_.Finset.dens_inter_add_dens_union ..

lemma cast_dens_union : ((s ∪ t).dens : K) = s.dens + t.dens - (s ∩ t).dens := by
  rw [eq_sub_iff_add_eq]; norm_cast; exact _root_.Finset.dens_union_add_dens_inter ..

lemma cast_dens_sdiff (h : s ⊆ t) : ((t \ s).dens : K) = t.dens - s.dens := by
  rw [dens_sdiff_of_subset h, NNRat.cast_sub (_root_.Finset.dens_mono h)]

end Finset

end BSGDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RoundedModelDensityBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def roundedModelLogBudget (P : ℝ) (d : ℕ) : ℝ :=
  736 + 96 * max P 0 + 1504 * d

theorem roundedModelLogBudget_nonneg (P : ℝ) (d : ℕ) : 0 ≤ roundedModelLogBudget P d := by
  unfold roundedModelLogBudget
  positivity

theorem roundedModelScale_le_exp (P : ℝ) (d : ℕ) :
    (2 ^ 14 : ℝ) * (Real.exp (P + 13 * d)) ^ 6 * 16 ^ (d + 1) ≤
      Real.exp (44 + 6 * max P 0 + 94 * d) := by
  have h2 : (2 ^ 14 : ℝ) ≤ Real.exp 28 := by
    calc
      (2 ^ 14 : ℝ) ≤ (Real.exp 2) ^ 14 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)]) _
      _ = Real.exp 28 := by rw [← Real.exp_nat_mul]; norm_num
  have h16 : (16 : ℝ) ^ (d + 1) ≤ Real.exp (16 * ((d : ℝ) + 1)) := by
    calc
      (16 : ℝ) ^ (d + 1) ≤ (Real.exp 16) ^ (d + 1) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (16 : ℝ)]) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  calc
    (2 ^ 14 : ℝ) * (Real.exp (P + 13 * d)) ^ 6 * 16 ^ (d + 1) ≤
        Real.exp 28 * (Real.exp (P + 13 * d)) ^ 6 * Real.exp (16 * ((d : ℝ) + 1)) := by
      gcongr
    _ = Real.exp (44 + 6 * P + 94 * d) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      norm_num
      ring
    _ ≤ Real.exp (44 + 6 * max P 0 + 94 * d) := by
      apply Real.exp_le_exp.mpr
      nlinarith [le_max_left P 0]

theorem exp_neg_roundedModelLogBudget_le_density (P : ℝ) (d : ℕ) :
    Real.exp (-roundedModelLogBudget P d) ≤
      (32 * ((2 ^ 14 : ℝ) * (Real.exp (P + 13 * d)) ^ 6 * 16 ^ (d + 1)) ^ 16)⁻¹ := by
  let C := (2 ^ 14 : ℝ) * (Real.exp (P + 13 * d)) ^ 6 * 16 ^ (d + 1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hbound : 32 * C ^ 16 ≤ Real.exp (roundedModelLogBudget P d) := by
    calc
      32 * C ^ 16 ≤ Real.exp 32 * (Real.exp (44 + 6 * max P 0 + 94 * d)) ^ 16 := by
        gcongr
        · linarith [Real.add_one_le_exp (32 : ℝ)]
        · exact roundedModelScale_le_exp P d
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        unfold roundedModelLogBudget
        norm_num
        ring
  rw [Real.exp_neg]
  exact inv_le_inv₀ (Real.exp_pos _) (by positivity) |>.mpr hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DenseTranslate
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Pointwise

theorem exists_dense_translate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A P : Finset G) (hA : A.Nonempty) {δ q : ℝ} (hδ : 0 < δ) (hq : 0 < q)
    (hbound : ((A - P).card : ℝ) ≤ q) (hsize : δ * q ≤ (P.card : ℝ)) :
    ∃ t ∈ A - P, ∃ F ⊆ A, F.Nonempty ∧ δ * A.card ≤ (F.card : ℝ) ∧
      ∀ a ∈ F, a - t ∈ P := by
  classical
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hPpos : (0 : ℝ) < P.card := (mul_pos hδ hq).trans_le hsize
  have hP : P.Nonempty := Finset.card_pos.mp (by exact_mod_cast hPpos)
  have hD : (A - P).Nonempty := by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨p, hp⟩ := hP
    exact ⟨a - p, Finset.mem_sub.mpr ⟨a, ha, p, hp, rfl⟩⟩
  have hcount : (A - P).card • (δ * (A.card : ℝ)) ≤ ((A ×ˢ P).card : ℝ) := by
    rw [nsmul_eq_mul, Finset.card_product, Nat.cast_mul]
    calc
      _ ≤ q * (δ * A.card) := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = (A.card : ℝ) * (δ * q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg A.card)
  obtain ⟨t, ht, hlarge⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (s := A ×ˢ P) (t := A - P) (f := fun x => x.1 - x.2)
    (fun x hx => Finset.mem_sub.mpr
      ⟨x.1, (Finset.mem_product.mp hx).1, x.2, (Finset.mem_product.mp hx).2, rfl⟩)
    hD hcount
  let T := (A ×ˢ P).filter fun x => x.1 - x.2 = t
  let F := T.image Prod.fst
  have hinj : Set.InjOn (Prod.fst : G × G → G) (T : Set (G × G)) := by
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    apply Prod.ext hxy
    have h := hx'.trans hy'.symm
    rw [hxy] at h
    exact sub_right_inj.mp h
  have hcard : F.card = T.card := Finset.card_image_of_injOn hinj
  have hFlarge : δ * A.card ≤ (F.card : ℝ) := by rw [hcard]; exact hlarge
  have hFpos : (0 : ℝ) < F.card := (mul_pos hδ hApos).trans_le hFlarge
  refine ⟨t, ht, F, ?_, Finset.card_pos.mp (by exact_mod_cast hFpos), hFlarge, ?_⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  · intro a ha
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
    have hx' := Finset.mem_filter.mp hx
    have heq : a - t = x.2 := by rw [← hxa, ← hx'.2]; abel
    rw [heq]
    exact (Finset.mem_product.mp hx'.1).2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.VariableRoundedGraphCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

def variableRoundedGraphModuli {I : Type*} (N : ℕ) (M : I → ℕ) : Option I → ℕ
  | none => N
  | some i => M i

def variableRoundedGraphCoordinateEquiv {I : Type*} (N : ℕ) (M : I → ℕ) :
    (ZMod N × (∀ i, ZMod (M i))) ≃+ (∀ i : Option I, ZMod (variableRoundedGraphModuli N M i)) where
  toFun x i := match i with
    | none => x.1
    | some j => x.2 j
  invFun x := (x none, fun i => x (some i))
  left_inv x := rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl

theorem variableRoundedGraphModuli_neZero {I : Type*} (N : ℕ) (M : I → ℕ) [NeZero N] [∀ i, NeZero (M i)] :
    ∀ i : Option I, NeZero (variableRoundedGraphModuli N M i) := by
  intro i
  cases i <;> dsimp [variableRoundedGraphModuli] <;> infer_instance

end Erdos3.FreimanModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerVectorFreimanEmbedding
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

open scoped BigOperators Pointwise

noncomputable def coordinatePolynomial (n : ℕ) : (Fin n → ℤ) →+ Polynomial ℤ where
  toFun x := ∑ i : Fin n, Polynomial.monomial (i : ℕ) (x i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

theorem coordinatePolynomial_coeff {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (coordinatePolynomial n x).coeff (i : ℕ) = x i := by
  change (∑ j : Fin n, Polynomial.monomial (j : ℕ) (x j)).coeff (i : ℕ) = x i
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Polynomial.coeff_monomial, Fin.val_inj.ne.mpr hji]
  · simp

theorem coordinatePolynomial_injective (n : ℕ) :
    Function.Injective (coordinatePolynomial n) := by
  intro x y h
  funext i
  simpa only [coordinatePolynomial_coeff] using
    congrArg (fun p : Polynomial ℤ => p.coeff (i : ℕ)) h

theorem exists_fin_integer_embedding {n : ℕ} (A : Finset (Fin n → ℤ)) :
    ∃ f : (Fin n → ℤ) →+ ℤ, Set.InjOn f (A : Set _) := by
  classical
  let P := coordinatePolynomial n
  let R := (A ×ˢ A).biUnion fun xy => (P xy.1 - P xy.2).roots.toFinset
  obtain ⟨t, ht⟩ := R.exists_notMem
  let f := (Polynomial.evalRingHom t).toAddMonoidHom.comp P
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  have hP : P x - P y ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (coordinatePolynomial_injective n h))
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
  change (P x - P y).eval t = 0
  rw [Polynomial.eval_sub, sub_eq_zero]
  exact hxy

theorem exists_integer_vector_embedding {I : Type*} [Fintype I]
    (A : Finset (I → ℤ)) : ∃ f : (I → ℤ) →+ ℤ, Set.InjOn f (A : Set _) := by
  classical
  let e := Fintype.equivFin I
  let r : (I → ℤ) →+ (Fin (Fintype.card I) → ℤ) :=
    { toFun := fun x j => x (e.symm j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    intro x y h
    funext i
    simpa only [r, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.symm_apply_apply] using
      congrFun h (e i)
  obtain ⟨f, hf⟩ := exists_fin_integer_embedding (A.image r)
  refine ⟨f.comp r, ?_⟩
  intro x hx y hy hxy
  exact hr (hf (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    (Finset.mem_image.mpr ⟨y, hy, rfl⟩) hxy)

theorem multiset_sum_mem_iterated_sumset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) {T : Multiset G} (hT : ∀ x ∈ T, x ∈ A) :
    T.sum ∈ T.card • A := by
  induction T using Multiset.induction_on with
  | empty => simp
  | @cons a T ih =>
      rw [Multiset.card_cons, succ_nsmul, Finset.mem_add]
      refine ⟨T.sum, ih ?_, a, hT a (by simp), ?_⟩
      · intro x hx
        exact hT x (by simp [hx])
      · simp [add_comm]

theorem isAddFreimanIso_of_injOn_iterated_sums
    {G H : Type*} [AddCommMonoid G] [AddCommMonoid H] [DecidableEq G] [DecidableEq H]
    (f : G →+ H) (A : Finset G) (s : ℕ) (hinj : Set.InjOn f (A : Set G))
    (hsinj : Set.InjOn f (s • A : Finset G)) :
    IsAddFreimanIso s (A : Set G) (A.image f : Set H) f := by
  refine ⟨⟨?_, hinj, ?_⟩, ?_⟩
  · intro x hx
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  · intro y hy
    exact Finset.mem_image.mp hy
  · intro T U hT hU hTc hUc
    rw [← map_multiset_sum, ← map_multiset_sum]
    have hTs : T.sum ∈ s • A := by
      simpa only [hTc] using multiset_sum_mem_iterated_sumset A (fun x hx => hT hx)
    have hUs : U.sum ∈ s • A := by
      simpa only [hUc] using multiset_sum_mem_iterated_sumset A (fun x hx => hU hx)
    exact ⟨fun h => hsinj hTs hUs h, congrArg f⟩

theorem exists_integer_freiman_embedding {I : Type*} [Fintype I]
    (A : Finset (I → ℤ)) (s : ℕ) :
    ∃ f : (I → ℤ) →+ ℤ, IsAddFreimanIso s (A : Set _)
      (A.image f : Set ℤ) f := by
  classical
  obtain ⟨f, hf⟩ := exists_integer_vector_embedding (A ∪ s • A)
  refine ⟨f, isAddFreimanIso_of_injOn_iterated_sums f A s ?_ ?_⟩
  · exact hf.mono (fun _ hx => Finset.mem_union_left _ hx)
  · exact hf.mono (fun _ hx => Finset.mem_union_right _ hx)

end Erdos3.FreimanModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DenseCyclicFreimanModel
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem exists_dense_cyclic_model (A : Finset ℤ) (hA : A.Nonempty)
    {K : ℝ} (hK : 0 < K) (hsmall : ((A - A).card : ℝ) ≤ K * A.card)
    (s : ℕ) (hs : 0 < s) :
    ∃ (N : ℕ) (A' : Finset ℤ) (B : Finset (ZMod N)) (f : ℤ → ZMod N),
      0 < N ∧ A'.Nonempty ∧ A' ⊆ A ∧ A.card ≤ (2 * s) * A'.card ∧
      B.Nonempty ∧ B = A'.image f ∧ B.card = A'.card ∧
      IsAddFreimanIso s (A' : Set ℤ) (B : Set _) f ∧
      (N : ℝ) ≤ 2 * K ^ (2 * s) * A.card ∧
      (4 * (s : ℝ) * K ^ (2 * s))⁻¹ ≤ (B.card : ℝ) / N := by
  classical
  let D := s • A - s • A
  have hD : D.Nonempty := by
    obtain ⟨a, ha⟩ := hA
    have hsum : (Multiset.replicate s a).sum ∈ s • A := by
      simpa using multiset_sum_mem_nsmul A (T := Multiset.replicate s a)
        (by intro x hx; simpa [Multiset.eq_of_mem_replicate hx] using ha)
    exact ⟨0, Finset.mem_sub.mpr ⟨_, hsum, _, hsum, sub_self _⟩⟩
  have hN : 0 < 2 * D.card := Nat.mul_pos (by decide) hD.card_pos
  obtain ⟨A', B, f, hA'ne, hA'sub, hsize, hB, hf⟩ :=
    exists_large_cyclic_freiman_model A s hA hs
  have hBcard : B.card = A'.card := by
    rw [hB]
    exact Finset.card_image_of_injOn hf.bijOn.injOn
  have hBne : B.Nonempty := Finset.card_pos.mp (hBcard ▸ hA'ne.card_pos)
  have hDsize : (D.card : ℝ) ≤ K ^ (2 * s) * A.card := by
    simpa only [D, two_mul] using Erdos3.higher_difference_card_le A hA hsmall s s
  have hNsize : ((2 * D.card : ℕ) : ℝ) ≤ 2 * K ^ (2 * s) * A.card := by
    push_cast
    calc
      2 * (D.card : ℝ) ≤ 2 * (K ^ (2 * s) * A.card) :=
        mul_le_mul_of_nonneg_left hDsize (by norm_num)
      _ = _ := by ring
  have hsizeR : (A.card : ℝ) ≤ (2 * (s : ℝ)) * B.card := by
    rw [hBcard]
    exact_mod_cast hsize
  have hmodelSize : ((2 * D.card : ℕ) : ℝ) ≤
      (4 * (s : ℝ) * K ^ (2 * s)) * B.card := by
    calc
      ((2 * D.card : ℕ) : ℝ) ≤ 2 * K ^ (2 * s) * A.card := hNsize
      _ ≤ 2 * K ^ (2 * s) * ((2 * (s : ℝ)) * B.card) :=
        mul_le_mul_of_nonneg_left hsizeR (by positivity)
      _ = _ := by ring
  have hdensity : (4 * (s : ℝ) * K ^ (2 * s))⁻¹ ≤
      (B.card : ℝ) / (2 * D.card : ℕ) := by
    apply (le_div_iff₀ (by exact_mod_cast hN)).mpr
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hmodelSize
  exact ⟨2 * D.card, A', B, f, hN, hA'ne, hA'sub, hsize, hBne, hB,
    hBcard, hf, hNsize, hdensity⟩

end Erdos3.FreimanModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MissingCoordinateProducts
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def missingCoordinateProduct {I K α : Type*} [Fintype I]
    (coordinate : I → K) (f : I → (K → α) → ℂ) (k : K) (x : K → α) : ℂ := by
  classical
  exact ∏ i ∈ Finset.univ with coordinate i = k, f i x

theorem missingCoordinateProduct_prod {I K α : Type*} [Fintype I] [Fintype K]
    (coordinate : I → K) (f : I → (K → α) → ℂ) (x : K → α) :
    (∏ k, missingCoordinateProduct coordinate f k x) = ∏ i, f i x := by
  classical
  exact Finset.prod_fiberwise Finset.univ coordinate (fun i => f i x)

theorem missingCoordinateProduct_norm {I K α : Type*} [Fintype I]
    (coordinate : I → K) (f : I → (K → α) → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (k : K) (x : K → α) : ‖missingCoordinateProduct coordinate f k x‖ ≤ 1 := by
  classical
  unfold missingCoordinateProduct
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hf i x)

theorem missingCoordinateProduct_independent {I K α : Type*} [Fintype I]
    (coordinate : I → K) (f : I → (K → α) → ℂ)
    (hf : ∀ i x y, (∀ k, k ≠ coordinate i → x k = y k) → f i x = f i y)
    (k : K) (x y : K → α) (hxy : ∀ l, l ≠ k → x l = y l) :
    missingCoordinateProduct coordinate f k x = missingCoordinateProduct coordinate f k y := by
  classical
  apply Finset.prod_congr rfl
  intro i hi
  have heq : coordinate i = k := (Finset.mem_filter.mp hi).2
  apply hf i x y
  simpa only [heq] using hxy

theorem exists_missing_coordinate_product_factors {I K α : Type*} [Fintype I] [Fintype K]
    (f : I → (K → α) → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (hind : ∀ i, ∃ k, ∀ x y, (∀ l, l ≠ k → x l = y l) → f i x = f i y) :
    ∃ A : K → (K → α) → ℂ,
      (∀ k x, ‖A k x‖ ≤ 1) ∧
      (∀ k x y, (∀ l, l ≠ k → x l = y l) → A k x = A k y) ∧
      ∀ x, (∏ k, A k x) = ∏ i, f i x := by
  classical
  choose coordinate homit using hind
  exact ⟨missingCoordinateProduct coordinate f, missingCoordinateProduct_norm coordinate f hf,
    missingCoordinateProduct_independent coordinate f homit, missingCoordinateProduct_prod coordinate f⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteAssignmentPartition
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

abbrev MissingAssignment (s : ℕ) := {v : Fin s → Fin s // ¬Function.Surjective v}

def assignmentSplitMap (s : ℕ) : Equiv.Perm (Fin s) ⊕ MissingAssignment s → (Fin s → Fin s)
  | Sum.inl e => e
  | Sum.inr v => v.val

theorem assignmentSplitMap_bijective (s : ℕ) : Function.Bijective (assignmentSplitMap s) := by
  classical
  constructor
  · intro a b h
    rcases a with a | a <;> rcases b with b | b
    · apply congrArg Sum.inl
      exact Equiv.ext (congrFun h)
    · exfalso
      apply b.property
      change (a : Fin s → Fin s) = b.val at h
      exact h ▸ a.surjective
    · exfalso
      apply a.property
      change a.val = (b : Fin s → Fin s) at h
      exact h.symm ▸ b.surjective
    · apply congrArg Sum.inr
      exact Subtype.ext h
  · intro v
    by_cases hv : Function.Surjective v
    · exact ⟨Sum.inl (Equiv.ofBijective v (Finite.surjective_iff_bijective.mp hv)), rfl⟩
    · exact ⟨Sum.inr ⟨v, hv⟩, rfl⟩

noncomputable def assignmentSplitEquiv (s : ℕ) :
    Equiv.Perm (Fin s) ⊕ MissingAssignment s ≃ (Fin s → Fin s) :=
  Equiv.ofBijective (assignmentSplitMap s) (assignmentSplitMap_bijective s)

theorem missingAssignment_coordinate {s : ℕ} (v : MissingAssignment s) :
    ∃ j : Fin s, ∀ i : Fin s, v.val i ≠ j := by
  classical
  have h := v.property
  simpa only [Function.Surjective, not_forall, not_exists] using h

theorem assignmentSplit_card (s : ℕ) :
    s.factorial + Fintype.card (MissingAssignment s) = s ^ s := by
  classical
  have h := Fintype.card_congr (assignmentSplitEquiv s)
  simpa only [Fintype.card_sum, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin] using h

theorem assignment_product_split {s : ℕ} {I M : Type*} [CommMonoid M]
    (F : (Fin s → Fin s) → I → M)
    (a : Equiv.Perm (Fin s) ⊕ MissingAssignment s → I) :
    (∏ v : Fin s → Fin s, F v (a ((assignmentSplitEquiv s).symm v))) =
      (∏ e : Equiv.Perm (Fin s), F e (a (Sum.inl e))) *
        ∏ v : MissingAssignment s, F v.val (a (Sum.inr v)) := by
  classical
  calc
    _ = ∏ r : Equiv.Perm (Fin s) ⊕ MissingAssignment s,
        F (assignmentSplitEquiv s r) (a r) := by
      have h := (assignmentSplitEquiv s).prod_comp
        (fun v => F v (a ((assignmentSplitEquiv s).symm v)))
      simpa only [Equiv.symm_apply_apply] using h.symm
    _ = _ := by rw [Fintype.prod_sum_type]; rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RoundedGraphCyclicCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

def roundedGraphModuli {I : Type*} (N M : ℕ) : Option I → ℕ
  | none => N
  | some _ => M

def roundedGraphCoordinateEquiv {I : Type*} (N M : ℕ) :
    (ZMod N × (I → ZMod M)) ≃+ (∀ i : Option I, ZMod (roundedGraphModuli N M i)) where
  toFun x i := match i with
    | none => x.1
    | some j => x.2 j
  invFun x := (x none, fun i => x (some i))
  left_inv x := rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl

theorem roundedGraphModuli_neZero {I : Type*} (N M : ℕ) [NeZero N] [NeZero M] :
    ∀ i : Option I, NeZero (roundedGraphModuli N M i) := by
  intro i
  cases i <;> dsimp [roundedGraphModuli] <;> infer_instance

end Erdos3.FreimanModel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DependentPiProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory MeasureTheory.Measure MeasurableSpace

def dependentPiProd (I : Type*) (X Y : I → Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)] :
    (∀ i, X i × Y i) ≃ᵐ ((∀ i, X i) × (∀ i, Y i)) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (Measurable.of_eval (fun index =>
    measurable_fst.comp (measurable_pi_apply index))).prodMk
      (Measurable.of_eval (fun index => measurable_snd.comp (measurable_pi_apply index)))
  measurable_invFun := Measurable.of_eval (fun index =>
    ((measurable_pi_apply index).comp measurable_fst).prodMk
      ((measurable_pi_apply index).comp measurable_snd))

theorem dependentPiProd_measurePreserving {I : Type*} [Fintype I] {X Y : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    MeasurePreserving (dependentPiProd I X Y) (Measure.pi (fun i => (μ i).prod (ν i)))
      ((Measure.pi μ).prod (Measure.pi ν)) where
  measurable := (dependentPiProd I X Y).measurable
  map_eq := by
    refine (FiniteSpanningSetsIn.ext ?_ (isPiSystem_pi.prod isPiSystem_pi)
      ((FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).prod
        (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn)) ?_).symm
    · refine (generateFrom_eq_prod generateFrom_pi generateFrom_pi ?_ ?_).symm
      · exact (FiniteSpanningSetsIn.pi fun i => (μ i).toFiniteSpanningSetsIn).isCountablySpanning
      · exact (FiniteSpanningSetsIn.pi fun i => (ν i).toFiniteSpanningSetsIn).isCountablySpanning
    · rintro _ ⟨s, ⟨s, _, rfl⟩, ⟨_, ⟨t, _, rfl⟩, rfl⟩⟩
      rw [MeasurableEquiv.map_apply]
      rw [show (dependentPiProd I X Y) ⁻¹' (Set.univ.pi s ×ˢ Set.univ.pi t) =
          Set.univ.pi (fun i => s i ×ˢ t i) by
        ext x
        simp [dependentPiProd, Set.mem_pi, forall_and]]
      simp_rw [Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Finset.prod_mul_distrib]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RecursivePatchStepBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem recursive_patch_step_rank_bound {s d₀ d D E detector j : ℕ}
    (hD : D ≤ d) (hE : E ≤ d₀ + s * (d - D))
    (hdetector : detector ≤ j * D) (hj : j ≤ s) :
    detector + E ≤ d₀ + s * d := by
  have hd : detector ≤ s * D := hdetector.trans (Nat.mul_le_mul_right D hj)
  calc
    detector + E ≤ s * D + (d₀ + s * (d - D)) := Nat.add_le_add hd hE
    _ = d₀ + s * ((d - D) + D) := by ring
    _ = d₀ + s * d := by rw [Nat.sub_add_cancel hD]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteTupleFibers
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem assemble_tuple_fibers {G : Type*} (d : ℕ)
    (A : Finset G) (P : A → Finset (Fin d → G)) :
    ∃ Q : Finset (Fin (d + 1) → G), Q.card = ∑ a : A, (P a).card ∧
      ∀ t, t ∈ Q ↔ ∃ a : A, a.val = t 0 ∧ Fin.tail t ∈ P a := by
  classical
  let e : (Σ _ : A, Fin d → G) ↪ (Fin (d + 1) → G) := {
    toFun := fun t => Fin.cons t.1.val t.2
    inj' := by
      rintro ⟨a, u⟩ ⟨b, v⟩ h
      have hab : a = b := Subtype.ext (congrFun h 0)
      have huv : u = v := by funext i; exact congrFun h i.succ
      cases hab
      cases huv
      rfl }
  refine ⟨(Finset.univ.sigma P).map e, ?_, ?_⟩
  · simp only [Finset.card_map, Finset.card_sigma]
  · intro t
    constructor
    · intro ht
      obtain ⟨⟨a, u⟩, hau, heq⟩ := Finset.mem_map.mp ht
      have hu := (Finset.mem_sigma.mp hau).2
      have hut : u = Fin.tail t := by funext i; exact congrFun heq i.succ
      exact ⟨a, congrFun heq 0, hut ▸ hu⟩
    · rintro ⟨a, ha, ht⟩
      apply Finset.mem_map.mpr
      refine ⟨⟨a, Fin.tail t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
      funext i
      refine Fin.cases ?_ (fun _ => rfl) i
      exact ha

theorem dense_tuple_fibers {G : Type*} [Fintype G] (d : ℕ)
    (A : Finset G) (P : A → Finset (Fin d → G)) {α β : ℝ}
    (hβ : 0 ≤ β) (hA : α * (Fintype.card G : ℝ) ≤ A.card)
    (hP : ∀ a : A, β * (Fintype.card G : ℝ) ^ d ≤ (P a).card) :
    ∃ Q : Finset (Fin (d + 1) → G),
      α * β * (Fintype.card G : ℝ) ^ (d + 1) ≤ (Q.card : ℝ) ∧
      ∀ t, t ∈ Q ↔ ∃ a : A, a.val = t 0 ∧ Fin.tail t ∈ P a := by
  obtain ⟨Q, hcard, hmem⟩ := assemble_tuple_fibers d A P
  refine ⟨Q, ?_, hmem⟩
  calc
    _ = (α * Fintype.card G) * (β * (Fintype.card G : ℝ) ^ d) := by rw [pow_succ]; ring
    _ ≤ (A.card : ℝ) * (β * (Fintype.card G : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_right hA (mul_nonneg hβ (pow_nonneg (Nat.cast_nonneg _) _))
    _ = ∑ _a : A, β * (Fintype.card G : ℝ) ^ d := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ ∑ a : A, ((P a).card : ℝ) := Finset.sum_le_sum (fun a _ => hP a)
    _ = (Q.card : ℝ) := by rw [hcard, Nat.cast_sum]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RecoveryPrecision
noncomputable section
namespace OAI

section

namespace Erdos3

theorem recovery_precision_bounds {r K ε : ℝ} (hr : 0 ≤ r)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hinv : 1 / ε ≤ Real.exp K) :
    let δ := ε * Real.exp (-r)
    0 < δ ∧ δ ≤ ε ∧ δ ≤ Real.exp (-r) ∧
      Real.exp r * δ = ε ∧ 1 / δ ≤ Real.exp (K + r) := by
  dsimp only
  have hexp : Real.exp (-r) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hr)
  refine ⟨mul_pos hε (Real.exp_pos _), ?_, ?_, ?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp hε.le
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hε1 (Real.exp_pos _).le
  · calc
      _ = ε * (Real.exp r * Real.exp (-r)) := by ring
      _ = ε := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · calc
      1 / (ε * Real.exp (-r)) = (1 / ε) * Real.exp r := by
        simp only [one_div, Real.exp_neg, mul_inv_rev, inv_inv]
        exact mul_comm _ _
      _ ≤ Real.exp K * Real.exp r := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
      _ = _ := (Real.exp_add K r).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RefilteredExpansionErrorBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem refiltered_expansion_error_budget {cost metric ε R : ℝ}
    (hc : 0 ≤ cost) (hm : 0 ≤ metric) (hε : 0 ≤ ε)
    (hbudget : cost + metric + 10 ≤ R) :
    Real.exp cost * (Real.exp metric + 2) * ε + 6 * ε ≤ Real.exp R * ε := by
  have hE : 1 ≤ Real.exp cost := Real.one_le_exp hc
  have hK : 1 ≤ Real.exp metric := Real.one_le_exp hm
  have hEK : 1 ≤ Real.exp cost * Real.exp metric := by nlinarith
  have hEE : Real.exp cost ≤ Real.exp cost * Real.exp metric := by nlinarith [Real.exp_pos cost]
  have hsmall : Real.exp cost * (Real.exp metric + 2) + 6 ≤
      9 * (Real.exp cost * Real.exp metric) := by nlinarith
  have h9 : (9 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
  have hlarge : Real.exp cost * (Real.exp metric + 2) + 6 ≤ Real.exp R := by
    calc
      _ ≤ 9 * (Real.exp cost * Real.exp metric) := hsmall
      _ ≤ Real.exp 10 * (Real.exp cost * Real.exp metric) :=
        mul_le_mul_of_nonneg_right h9 (by positivity)
      _ = Real.exp (cost + metric + 10) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp R := Real.exp_le_exp.mpr hbudget
  nlinarith [mul_le_mul_of_nonneg_right hlarge hε]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BinaryTupleSorting
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem binary_eq_zero_of_ne_one (b : Fin 2) (h : b ≠ 1) : b = 0 := by
  apply Fin.ext
  have hb := b.isLt
  have hn : b.val ≠ 1 := fun heq => h (Fin.ext heq)
  change b.val = 0
  omega

theorem binary_eq_one_of_ne_zero (b : Fin 2) (h : b ≠ 0) : b = 1 := by
  apply Fin.ext
  have hb := b.isLt
  have hn : b.val ≠ 0 := fun heq => h (Fin.ext heq)
  change b.val = 1
  omega

def binaryZeroCount {n : ℕ} (f : Fin n → Fin 2) : ℕ :=
  Fintype.card {i : Fin n // f i = 0}

def binarySorted {n : ℕ} (f : Fin n → Fin 2) : Fin n → Fin 2 := f ∘ Tuple.sort f

theorem binaryZeroCount_comp {n : ℕ} (f : Fin n → Fin 2) (e : Equiv.Perm (Fin n)) :
    binaryZeroCount (f ∘ e) = binaryZeroCount f := by
  exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))

theorem binarySorted_comp {n : ℕ} (f : Fin n → Fin 2) (e : Equiv.Perm (Fin n)) :
    binarySorted (f ∘ e) = binarySorted f :=
  Tuple.comp_perm_comp_sort_eq_comp_sort

theorem binarySorted_threshold {n : ℕ} (f : Fin n → Fin 2) (k : Fin n) :
    binarySorted f k = if k.val < binaryZeroCount f then 0 else 1 := by
  have hle (a : Fin 2) : a ≤ 0 ↔ a = 0 :=
    ⟨fun h => le_antisymm h (Fin.zero_le _), fun h => h ▸ le_rfl⟩
  have hiff : k.val < binaryZeroCount (binarySorted f) ↔ binarySorted f k = 0 := by
    have H := Tuple.lt_card_le_iff_apply_le_of_monotone
      (f := binarySorted f) (j := k) (a := (0 : Fin 2)) (Tuple.monotone_sort f)
    unfold binaryZeroCount
    rw [Fintype.card_subtype]
    have hfilter : (Finset.univ.filter (fun i : Fin n => binarySorted f i = 0)) =
        Finset.univ.filter (fun i : Fin n => binarySorted f i ≤ 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hle]
    rw [hfilter]
    exact H.trans (hle _)
  have hcount : binaryZeroCount (binarySorted f) = binaryZeroCount f :=
    binaryZeroCount_comp f (Tuple.sort f)
  rw [hcount] at hiff
  split_ifs with hk
  · exact hiff.mp hk
  · exact binary_eq_one_of_ne_zero _ (fun h => hk (hiff.mpr h))

def zeroFixedPermutation {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.cases 0 (fun j => (e j).succ)
  invFun := Fin.cases 0 (fun j => (e.symm j).succ)
  left_inv j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp only [Fin.cases_succ, Equiv.symm_apply_apply]
  right_inv j := by
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp only [Fin.cases_succ, Equiv.apply_symm_apply]

theorem binarySorted_tail {n : ℕ} (f : Fin (n + 1) → Fin 2) (h0 : f 0 = 0) :
    binarySorted f = f ∘ zeroFixedPermutation (Tuple.sort (fun j => f j.succ)) := by
  have hm : Monotone (f ∘ zeroFixedPermutation (Tuple.sort (fun j => f j.succ))) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j _
      change f 0 ≤ _
      rw [h0]
      exact Fin.zero_le _
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        have hi : ¬ i.succ ≤ (0 : Fin (n + 1)) := by
          intro h
          simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at h
          omega
        exact (hi hij).elim
      · intro hij
        exact (Tuple.monotone_sort (fun j : Fin n => f j.succ))
          (by simpa only [Fin.succ_le_succ_iff] using hij)
  exact Tuple.unique_monotone (Tuple.monotone_sort f) hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BinaryWordSupports
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def binaryWordSupport {n : ℕ} (v : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i = 1)

def binaryWordSupportEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun := binaryWordSupport
  invFun S i := if i ∈ S then 1 else 0
  left_inv v := by
    funext i
    by_cases h : v i = 1
    · simp [binaryWordSupport, h]
    · simpa only [binaryWordSupport, Finset.mem_filter, Finset.mem_univ, true_and,
        ite_eq_right h] using (binary_eq_zero_of_ne_one (v i) h).symm
  right_inv S := by
    ext i
    simp [binaryWordSupport]

theorem binaryWordSupport_card {n : ℕ} (v : Fin n → Fin 2) :
    (binaryWordSupport v).card = ∑ i, (v i).val := by
  rw [binaryWordSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : v i = 1
  · simp [h]
  · rw [ite_eq_right h, binary_eq_zero_of_ne_one (v i) h]
    rfl

theorem binaryWordSupport_zero (n : ℕ) :
    binaryWordSupport (fun _ : Fin n => 0) = ∅ := by
  ext i
  simp [binaryWordSupport]

theorem binaryWordSupport_one (n : ℕ) :
    binaryWordSupport (fun _ : Fin n => 1) = Finset.univ := by
  ext i
  simp [binaryWordSupport]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SlicedSourceAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exp_neg_le_exp_neg_div_eight {A B : ℝ} (hAB : B + 4 ≤ A) :
    Real.exp (-A) ≤ Real.exp (-B) / 8 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 4 := by
    calc
      8 ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  calc
    _ ≤ Real.exp (-(B + 4)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-B) / Real.exp 4 := by simp only [neg_add, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h8

theorem exp_neg_le_half_exp_neg {A B : ℝ} (hAB : B + 1 ≤ A) :
    Real.exp (-A) ≤ (1 / 2) * Real.exp (-B) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ Real.exp (-(B + 1)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-B) / Real.exp 1 := by simp only [neg_add, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
    _ ≤ Real.exp (-B) / 2 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) h2
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

theorem slicedSourceAccuracy_bounds {Q G E : ℝ} (hQ : 0 ≤ Q) (hG : 0 ≤ G) (hE : 0 ≤ E) :
    let εgrid := Real.exp (-(Q + E + 1))
    let εlong := Real.exp (-(G + E + 1))
    0 < εgrid ∧ εgrid ≤ 1 ∧ εgrid⁻¹ = Real.exp (Q + E + 1) ∧
    0 < εlong ∧ εlong ≤ 1 ∧ εlong⁻¹ = Real.exp (G + E + 1) ∧
    ∀ C : ℝ, C ≤ Real.exp G → Real.exp Q * εgrid + εlong * C ≤ Real.exp (-E) := by
  intro εgrid εlong
  have hg : εgrid ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hQ, hE])
  have hl : εlong ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hG, hE])
  refine ⟨Real.exp_pos _, hg, ?_, Real.exp_pos _, hl, ?_, ?_⟩
  · simp only [εgrid, Real.exp_neg, inv_inv]
  · simp only [εlong, Real.exp_neg, inv_inv]
  · intro C hC
    have hhalf := exp_neg_le_half_exp_neg (A := E + 1) (B := E) le_rfl
    have hgrid : Real.exp Q * εgrid = Real.exp (-(E + 1)) := by
      dsimp [εgrid]
      rw [← Real.exp_add]
      congr 1
      ring
    have hlong : εlong * Real.exp G = Real.exp (-(E + 1)) := by
      dsimp [εlong]
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ Real.exp Q * εgrid + εlong * Real.exp G :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hC (Real.exp_nonneg _))
      _ = 2 * Real.exp (-(E + 1)) := by rw [hgrid, hlong]; ring
      _ ≤ Real.exp (-E) := by linarith only [hhalf]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.FixedDensity.Energy
noncomputable section
namespace OAI

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def mean {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  𝔼 x, f x

def finsetIndicator {α : Type*} [DecidableEq α]
    (A : Finset α) (x : α) : ℝ :=
  if x ∈ A then 1 else 0

@[simp]
theorem finsetIndicator_of_mem {α : Type*} [DecidableEq α]
    {A : Finset α} {x : α} (hx : x ∈ A) :
    finsetIndicator A x = 1 := by
  simp [finsetIndicator, hx]

@[simp]
theorem finsetIndicator_of_not_mem {α : Type*} [DecidableEq α]
    {A : Finset α} {x : α} (hx : x ∉ A) :
    finsetIndicator A x = 0 := by
  simp [finsetIndicator, hx]

theorem mean_finsetIndicator {α : Type*}
    [Fintype α] [DecidableEq α] (A : Finset α) :
    mean (finsetIndicator A) =
      (A.card : ℝ) / Fintype.card α := by
  rw [mean, Fintype.expect_eq_sum_div_card]
  simp [finsetIndicator]

@[simp]
theorem mean_empty {α : Type*} [Fintype α] [IsEmpty α] (f : α → ℝ) :
    mean f = 0 := by
  simp [mean]

@[simp]
theorem mean_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  exact Fintype.expect_const c

@[simp]
theorem mean_zero {α : Type*} [Fintype α] :
    mean (fun _ : α => (0 : ℝ)) = 0 := by
  simp [mean]

theorem mean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  exact Finset.expect_add_distrib Finset.univ f g

theorem mean_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  exact Finset.expect_sub_distrib Finset.univ f g

theorem mean_smul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    mean (fun x => c * f x) = c * mean f := by
  exact (Finset.mul_expect Finset.univ f c).symm

theorem mean_nonneg {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ mean f := by
  rw [mean, Fintype.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun x _ => hf x) (Nat.cast_nonneg _)

theorem mean_mono {α : Type*} [Fintype α] {f g : α → ℝ}
    (hfg : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  rw [mean, mean, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => hfg x) (Nat.cast_nonneg _)

theorem mean_le_of_le_const {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) :
    mean f ≤ c := by
  simpa using mean_mono (f := f) (g := fun _ => c) hf

theorem const_le_mean {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {c : ℝ} (hf : ∀ x, c ≤ f x) :
    c ≤ mean f := by
  simpa using mean_mono (f := fun _ => c) (g := f) hf

noncomputable def mean₂ {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) : ℝ :=
  mean (fun x => mean (f x))

theorem mean₂_comm {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β → ℝ) :
    mean₂ f = mean₂ (fun y x => f x y) := by
  exact Finset.expect_comm Finset.univ Finset.univ f

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

def cyclicAPTerm {k N : ℕ} (a d : ZMod N) (j : Fin k) : ZMod N :=
  a + (j : ZMod N) * d

def cyclicAPProduct (k N : ℕ) (f : ZMod N → ℝ)
    (a d : ZMod N) : ℝ :=
  ∏ j : Fin k, f (cyclicAPTerm a d j)

noncomputable def cyclicAPCount (k N : ℕ) [NeZero N]
    (f : ZMod N → ℝ) : ℝ :=
  mean₂ (fun a d => cyclicAPProduct k N f a d)

theorem cyclicAPProduct_nonneg {k N : ℕ} {f : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (a d : ZMod N) :
    0 ≤ cyclicAPProduct k N f a d := by
  exact Finset.prod_nonneg fun j _ => hf (cyclicAPTerm a d j)

theorem cyclicAPCount_nonneg {k N : ℕ} [NeZero N]
    {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cyclicAPCount k N f := by
  apply mean_nonneg
  intro a
  apply mean_nonneg
  intro d
  exact cyclicAPProduct_nonneg hf a d

@[simp]
theorem cyclicAPProduct_const (k N : ℕ) (c : ℝ) (a d : ZMod N) :
    cyclicAPProduct k N (fun _ => c) a d = c ^ k := by
  simp [cyclicAPProduct]

theorem cyclicAPProduct_smul
    (k N : ℕ) (c : ℝ) (f : ZMod N → ℝ)
    (a d : ZMod N) :
    cyclicAPProduct k N (fun x => c * f x) a d =
      c ^ k * cyclicAPProduct k N f a d := by
  simp [cyclicAPProduct, Finset.prod_mul_distrib]

@[simp]
theorem cyclicAPCount_const (k N : ℕ) [NeZero N] (c : ℝ) :
    cyclicAPCount k N (fun _ => c) = c ^ k := by
  simp [cyclicAPCount, mean₂]

theorem cyclicAPCount_smul
    (k N : ℕ) [NeZero N] (c : ℝ) (f : ZMod N → ℝ) :
    cyclicAPCount k N (fun x => c * f x) =
      c ^ k * cyclicAPCount k N f := by
  simp_rw [cyclicAPCount, mean₂, cyclicAPProduct_smul, mean_smul]

theorem cyclicAPProduct_mono {k N : ℕ} {f g : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x)
    (a d : ZMod N) :
    cyclicAPProduct k N f a d ≤ cyclicAPProduct k N g a d := by
  exact Finset.prod_le_prod₀
    (fun j _ => hf (cyclicAPTerm a d j))
    (fun j _ => hfg (cyclicAPTerm a d j))

theorem cyclicAPCount_mono {k N : ℕ} [NeZero N]
    {f g : ZMod N → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    cyclicAPCount k N f ≤ cyclicAPCount k N g := by
  apply mean_mono
  intro a
  apply mean_mono
  intro d
  exact cyclicAPProduct_mono hf hfg a d

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem mean_finset_sum {α κ : Type*}
    [Fintype α]
    (s : Finset κ) (f : κ → α → ℝ) :
    mean (fun x => ∑ q ∈ s, f q x) =
      ∑ q ∈ s, mean (f q) := by
  simpa [mean] using
    (Finset.expect_sum_comm
      (s := (Finset.univ : Finset α)) s
      (fun x q => f q x))

theorem one_sub_sum_le_prod_one_sub
    {κ : Type*} [Fintype κ]
    (I : κ → ℝ)
    (hI0 : ∀ q, 0 ≤ I q)
    (hI01 : ∀ q, I q = 0 ∨ I q = 1) :
    1 - ∑ q, I q ≤ ∏ q, (1 - I q) := by
  by_cases hone : ∃ q, I q = 1
  · obtain ⟨q, hq⟩ := hone
    have hsum : 1 ≤ ∑ r, I r := by
      simpa [hq] using
        (Finset.single_le_sum
          (s := (Finset.univ : Finset κ))
          (f := I) (fun r _ => hI0 r)
          (Finset.mem_univ q))
    have hprod : (∏ r, (1 - I r)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ q)
      rw [hq]
      norm_num
    rw [hprod]
    linarith
  · have hzero : ∀ q, I q = 0 := by
      intro q
      exact (hI01 q).resolve_right fun hq =>
        hone ⟨q, hq⟩
    simp [hzero]

theorem prod_one_sub_le_orderedPair_bonferroni
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (I : κ → ℝ)
    (hI0 : ∀ q, 0 ≤ I q)
    (hI01 : ∀ q, I q = 0 ∨ I q = 1) :
    (∏ q, (1 - I q)) ≤
      1 - ∑ q, I q +
        ∑ q, ∑ r ∈ (Finset.univ : Finset κ).erase q,
          I q * I r := by
  by_cases hone : ∃ q, I q = 1
  · obtain ⟨q, hq⟩ := hone
    have hprod : (∏ r, (1 - I r)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ q)
      rw [hq]
      norm_num
    have hsum :
        (∑ r, I r) =
          1 + ∑ r ∈ (Finset.univ : Finset κ).erase q, I r := by
      rw [← Finset.add_sum_erase
        (Finset.univ : Finset κ) I (Finset.mem_univ q), hq]
    have hrow :
        (∑ r ∈ (Finset.univ : Finset κ).erase q, I r) ≤
          ∑ a, ∑ r ∈ (Finset.univ : Finset κ).erase a,
            I a * I r := by
      calc
        (∑ r ∈ (Finset.univ : Finset κ).erase q, I r) =
            ∑ r ∈ (Finset.univ : Finset κ).erase q,
              I q * I r := by simp [hq]
        _ ≤ ∑ a, ∑ r ∈ (Finset.univ : Finset κ).erase a,
              I a * I r := by
          apply Finset.single_le_sum
            (s := (Finset.univ : Finset κ))
            (f := fun a =>
              ∑ r ∈ (Finset.univ : Finset κ).erase a,
                I a * I r)
          · intro a _
            exact Finset.sum_nonneg fun r _ =>
              mul_nonneg (hI0 a) (hI0 r)
          · exact Finset.mem_univ q
    rw [hprod, hsum]
    linarith
  · have hzero : ∀ q, I q = 0 := by
      intro q
      exact (hI01 q).resolve_right fun hq =>
        hone ⟨q, hq⟩
    simp [hzero]

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

theorem mean_prod_type
    {α β : Type*} [Fintype α] [Fintype β]
    (F : α → β → ℝ) :
    mean (fun p : α × β => F p.1 p.2) = mean₂ F := by
  simpa [mean, mean₂] using
    (Finset.expect_product'
      (Finset.univ : Finset α) (Finset.univ : Finset β) F)

theorem mean_fin_cons
    {G : Type*} [Fintype G] {n : ℕ}
    (F : (Fin (n + 1) → G) → ℝ) :
    mean F =
      mean₂ (fun a : G => fun y : Fin n → G => F (Fin.cons a y)) := by
  calc
    mean F =
        mean (fun p : G × (Fin n → G) =>
          F (Fin.cons p.1 p.2)) := by
      unfold mean
      apply Fintype.expect_equiv
        (Fin.consEquiv (fun _ : Fin (n + 1) => G)).symm
      intro x
      congr 1
      simp
    _ = mean₂ (fun a : G => fun y : Fin n → G =>
          F (Fin.cons a y)) :=
      mean_prod_type
        (fun a : G => fun y : Fin n → G => F (Fin.cons a y))

theorem prod_mean
    {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [Nonempty β]
    (F : ι → β → ℝ) :
    (∏ i, mean (F i)) =
      mean (fun y : ι → β => ∏ i, F i (y i)) := by
  classical
  simp_rw [mean, Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Fintype.prod_sum]
  simp

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

noncomputable def conditionalMean {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) (x : Ω) : ℝ :=
  Finset.expect (P.part x) f

theorem conditionalMean_eq_of_part_eq {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) {x y : Ω}
    (hxy : P.part x = P.part y) :
    conditionalMean P f x = conditionalMean P f y := by
  rw [conditionalMean, conditionalMean, hxy]

theorem conditionalMean_eq_of_mem_part {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) {x y : Ω}
    (hy : y ∈ P.part x) :
    conditionalMean P f y = conditionalMean P f x := by
  apply conditionalMean_eq_of_part_eq
  apply P.part_eq_of_mem
  · simp
  · exact hy

theorem conditionalMean_nonneg {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) (x : Ω) :
    0 ≤ conditionalMean P f x := by
  exact Finset.expect_nonneg fun y _ => hf y

theorem conditionalMean_add {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f g : Ω → ℝ) (x : Ω) :
    conditionalMean P (fun y => f y + g y) x =
      conditionalMean P f x + conditionalMean P g x := by
  exact Finset.expect_add_distrib (P.part x) f g

theorem conditionalMean_sub {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f g : Ω → ℝ) (x : Ω) :
    conditionalMean P (fun y => f y - g y) x =
      conditionalMean P f x - conditionalMean P g x := by
  exact Finset.expect_sub_distrib (P.part x) f g

theorem conditionalMean_smul {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (c : ℝ) (f : Ω → ℝ) (x : Ω) :
    conditionalMean P (fun y => c * f y) x =
      c * conditionalMean P f x := by
  exact (Finset.mul_expect (P.part x) f c).symm

theorem conditionalMean_le_one {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    {f : Ω → ℝ} (hf : ∀ x, f x ≤ 1) (x : Ω) :
    conditionalMean P f x ≤ 1 := by
  apply Finset.expect_le
  · simp
  · exact fun y _ => hf y

@[simp]
theorem conditionalMean_const {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (c : ℝ) (x : Ω) :
    conditionalMean P (fun _ => c) x = c := by
  rw [conditionalMean]
  exact Finset.expect_const (by simp) c

@[simp]
theorem conditionalMean_idem {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) (x : Ω) :
    conditionalMean P (conditionalMean P f) x =
      conditionalMean P f x := by
  rw [conditionalMean]
  calc
    Finset.expect (P.part x) (conditionalMean P f) =
        Finset.expect (P.part x)
          (fun _ => conditionalMean P f x) := by
      apply Finset.expect_congr rfl
      intro y hy
      exact conditionalMean_eq_of_mem_part P f hy
    _ = conditionalMean P f x :=
      Finset.expect_const (by simp) _

theorem sum_conditionalMean_on_part {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) {s : Finset Ω} (hs : s ∈ P.parts) :
    ∑ x ∈ s, conditionalMean P f x = ∑ x ∈ s, f x := by
  calc
    ∑ x ∈ s, conditionalMean P f x =
        ∑ x ∈ s, Finset.expect s f := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [conditionalMean, P.part_eq_of_mem hs hx]
    _ = (s.card : ℝ) * Finset.expect s f := by
      simp
    _ = ∑ x ∈ s, f x := Finset.card_mul_expect s f

theorem sum_conditionalMean {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) :
    ∑ x, conditionalMean P f x = ∑ x, f x := by
  classical
  have hparts :
      P.parts.biUnion id = (Finset.univ : Finset Ω) :=
    P.biUnion_parts
  calc
    ∑ x, conditionalMean P f x =
        ∑ x ∈ P.parts.biUnion id, conditionalMean P f x := by
      exact Finset.sum_congr hparts.symm fun _ _ => rfl
    _ =
        ∑ s ∈ P.parts, ∑ x ∈ s, conditionalMean P f x := by
      exact Finset.sum_biUnion P.disjoint
    _ = ∑ s ∈ P.parts, ∑ x ∈ s, f x := by
      apply Finset.sum_congr rfl
      intro s hs
      exact sum_conditionalMean_on_part P f hs
    _ = ∑ x ∈ P.parts.biUnion id, f x :=
      (Finset.sum_biUnion P.disjoint).symm
    _ = ∑ x, f x := by
      exact Finset.sum_congr hparts fun _ _ => rfl

theorem mean_conditionalMean {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) :
    mean (conditionalMean P f) = mean f := by
  change (𝔼 x, conditionalMean P f x) = 𝔼 x, f x
  rw [Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, sum_conditionalMean P f]

theorem conditionalMean_sq_le {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) (x : Ω) :
    conditionalMean P f x ^ 2 ≤
      conditionalMean P (fun y => f y ^ 2) x := by
  have h :=
    Finset.expect_mul_sq_le_sq_mul_sq
      (P.part x) f (fun _ : Ω => (1 : ℝ))
  simpa [conditionalMean,
    Finset.expect_const (s := P.part x) (by simp) (1 : ℝ)] using h

noncomputable def partitionEnergy {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) : ℝ :=
  mean fun x => conditionalMean P f x ^ 2

theorem partitionEnergy_nonneg {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) :
    0 ≤ partitionEnergy P f := by
  exact mean_nonneg fun x => sq_nonneg _

theorem partitionEnergy_le_mean_sq {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    (f : Ω → ℝ) :
    partitionEnergy P f ≤ mean fun x => f x ^ 2 := by
  calc
    partitionEnergy P f ≤
        mean (conditionalMean P fun x => f x ^ 2) :=
      mean_mono fun x => conditionalMean_sq_le P f x
    _ = mean (fun x => f x ^ 2) :=
      mean_conditionalMean P fun x => f x ^ 2

theorem partitionEnergy_le_one {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (P : Finpartition (Finset.univ : Finset Ω))
    {f : Ω → ℝ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) :
    partitionEnergy P f ≤ 1 := by
  apply mean_le_of_le_const
  intro x
  have h0 := conditionalMean_nonneg P hf0 x
  have h1 := conditionalMean_le_one P hf1 x
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

abbrev FacePartition (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :=
  Finpartition (Finset.univ : Finset Ω)

namespace FacePartition

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem ext_of_part_eq {P Q : FacePartition Ω}
    (h : ∀ x, P.part x = Q.part x) : P = Q := by
  apply Finpartition.ext
  ext s
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hs
    have hxs : Q.part x = s :=
      (h x).symm.trans (P.part_eq_of_mem hs hx)
    rw [← hxs]
    exact Q.part_mem.2 (Finset.mem_univ x)
  · intro hs
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hs
    have hxs : P.part x = s :=
      (h x).trans (Q.part_eq_of_mem hs hx)
    rw [← hxs]
    exact P.part_mem.2 (Finset.mem_univ x)

theorem part_subset_of_le {P Q : FacePartition Ω}
    (h : P ≤ Q) (x : Ω) :
    P.part x ⊆ Q.part x := by
  obtain ⟨s, hs, hsub⟩ :=
    h (P.part_mem.2 (Finset.mem_univ x))
  have hxs : x ∈ s :=
    hsub (P.mem_part (Finset.mem_univ x))
  rw [Q.part_eq_of_mem hs hxs]
  exact hsub

theorem le_iff_part_subset {P Q : FacePartition Ω} :
    P ≤ Q ↔ ∀ x, P.part x ⊆ Q.part x := by
  constructor
  · exact fun h x => part_subset_of_le h x
  · intro h s hs
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hs
    refine ⟨Q.part x, Q.part_mem.2 (Finset.mem_univ x), ?_⟩
    rw [← P.part_eq_of_mem hs hx]
    exact h x

def indiscrete : FacePartition Ω :=
  ⊤

def discrete : FacePartition Ω :=
  ⊥

@[simp]
theorem part_indiscrete (x : Ω) :
    (indiscrete : FacePartition Ω).part x = Finset.univ := by
  change (⊤ : FacePartition Ω).part x = Finset.univ
  have hmem :
      (⊤ : FacePartition Ω).part x ∈
        (⊤ : FacePartition Ω).parts :=
    (⊤ : FacePartition Ω).part_mem.2 (Finset.mem_univ x)
  exact Finset.mem_singleton.mp
    (Finpartition.parts_top_subset
      (Finset.univ : Finset Ω) hmem)

@[simp]
theorem part_discrete (x : Ω) :
    (discrete : FacePartition Ω).part x = {x} := by
  apply Finpartition.part_eq_of_mem
  · rw [discrete, Finpartition.mem_bot_iff]
    exact ⟨x, Finset.mem_univ x, rfl⟩
  · exact Finset.mem_singleton_self x

def complexity (P : FacePartition Ω) : ℕ :=
  P.parts.card

noncomputable def representative
    (P : FacePartition Ω) (a : P.parts) : Ω :=
  Classical.choose (P.nonempty_of_mem_parts a.2)

theorem representative_mem
    (P : FacePartition Ω) (a : P.parts) :
    P.representative a ∈ a.1 :=
  Classical.choose_spec (P.nonempty_of_mem_parts a.2)

theorem part_representative
    (P : FacePartition Ω) (a : P.parts) :
    P.part (P.representative a) = a.1 :=
  P.part_eq_of_mem a.2 (P.representative_mem a)

theorem complexity_antitone {P Q : FacePartition Ω}
    (h : P ≤ Q) :
    complexity Q ≤ complexity P :=
  Finpartition.card_mono h

theorem complexity_le_card (P : FacePartition Ω) :
    complexity P ≤ Fintype.card Ω := by
  simpa [complexity] using P.card_parts_le_card

@[simp]
theorem complexity_discrete :
    complexity (discrete : FacePartition Ω) = Fintype.card Ω := by
  simp [complexity, discrete]

@[simp]
theorem complexity_indiscrete [Nonempty Ω] :
    complexity (indiscrete : FacePartition Ω) = 1 := by
  let x : Ω := Classical.choice inferInstance
  have huniv :
      (Finset.univ : Finset Ω) ∈
        (⊤ : FacePartition Ω).parts := by
    have hx :=
      (⊤ : FacePartition Ω).part_mem.2
        (Finset.mem_univ x)
    change
      (indiscrete : FacePartition Ω).part x ∈
        (indiscrete : FacePartition Ω).parts at hx
    rw [part_indiscrete] at hx
    exact hx
  have hparts :
      (⊤ : FacePartition Ω).parts =
        {(Finset.univ : Finset Ω)} := by
    apply Finset.Subset.antisymm
    · exact Finpartition.parts_top_subset _
    · intro s hs
      rw [Finset.mem_singleton] at hs
      simpa [hs] using huniv
  simp [complexity, indiscrete, hparts]

def join (P Q : FacePartition Ω) : FacePartition Ω :=
  P ⊓ Q

theorem join_le_left (P Q : FacePartition Ω) :
    join P Q ≤ P :=
  inf_le_left

theorem join_le_right (P Q : FacePartition Ω) :
    join P Q ≤ Q :=
  inf_le_right

theorem le_join_iff {P Q R : FacePartition Ω} :
    R ≤ join P Q ↔ R ≤ P ∧ R ≤ Q :=
  le_inf_iff

@[simp]
theorem part_join (P Q : FacePartition Ω) (x : Ω) :
    (join P Q).part x = P.part x ∩ Q.part x := by
  apply Finpartition.part_eq_of_mem
  · rw [join, Finpartition.parts_inf]
    apply Finset.mem_erase.mpr
    constructor
    · exact Finset.nonempty_iff_ne_empty.mp ⟨x, by simp⟩
    · apply Finset.mem_image.mpr
      refine ⟨(P.part x, Q.part x), ?_, rfl⟩
      simp
  · simp

theorem complexity_join_le (P Q : FacePartition Ω) :
    complexity (join P Q) ≤ complexity P * complexity Q := by
  change (P ⊓ Q).parts.card ≤ P.parts.card * Q.parts.card
  calc
    (P ⊓ Q).parts.card =
        (((P.parts ×ˢ Q.parts).image
          (fun st => st.1 ⊓ st.2)).erase ⊥).card :=
      congrArg Finset.card (Finpartition.parts_inf P Q)
    _ ≤
        ((P.parts ×ˢ Q.parts).image
          (fun st => st.1 ⊓ st.2)).card :=
      Finset.card_le_card (Finset.erase_subset _ _)
    _ ≤ (P.parts ×ˢ Q.parts).card :=
      Finset.card_image_le
    _ = P.parts.card * Q.parts.card :=
      Finset.card_product P.parts Q.parts

def joinFinset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → FacePartition Ω) :
    FacePartition Ω :=
  s.inf P

@[simp]
theorem joinFinset_empty {ι : Type*} [DecidableEq ι]
    (P : ι → FacePartition Ω) :
    joinFinset ∅ P = indiscrete :=
  rfl

@[simp]
theorem joinFinset_insert {ι : Type*} [DecidableEq ι]
    (a : ι) (s : Finset ι) (P : ι → FacePartition Ω) :
    joinFinset (insert a s) P =
      join (P a) (joinFinset s P) := by
  simp [joinFinset, join]

theorem joinFinset_le_of_mem {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (P : ι → FacePartition Ω)
    {i : ι} (hi : i ∈ s) :
    joinFinset s P ≤ P i :=
  Finset.inf_le hi

theorem le_joinFinset_iff {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {P : ι → FacePartition Ω}
    {Q : FacePartition Ω} :
    Q ≤ joinFinset s P ↔ ∀ i ∈ s, Q ≤ P i :=
  Finset.le_inf_iff

theorem mem_part_joinFinset_iff {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → FacePartition Ω)
    (x y : Ω) :
    y ∈ (joinFinset s P).part x ↔
      ∀ i ∈ s, y ∈ (P i).part x := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [joinFinset_empty]
      simp
  | @insert a s ha ih =>
      simp only [joinFinset_insert, part_join,
        Finset.mem_inter, Finset.mem_insert, forall_eq_or_imp,
        ih]

theorem complexity_joinFinset_le [Nonempty Ω]
    {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (P : ι → FacePartition Ω) :
    complexity (joinFinset s P) ≤
      ∏ i ∈ s, complexity (P i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      change complexity (indiscrete : FacePartition Ω) ≤ 1
      simp
  | @insert a s ha ih =>
      calc
        complexity (joinFinset (insert a s) P) ≤
            complexity (P a) *
              complexity (joinFinset s P) := by
          rw [joinFinset_insert]
          exact complexity_join_le _ _
        _ ≤
            complexity (P a) *
              (∏ i ∈ s, complexity (P i)) :=
          Nat.mul_le_mul_left _ ih
        _ = ∏ i ∈ insert a s, complexity (P i) := by
          simp [ha]

def generatedBy (F : Finset (Finset Ω)) : FacePartition Ω :=
  Finpartition.atomise Finset.univ F

@[simp]
theorem mem_part_generatedBy_iff (F : Finset (Finset Ω))
    (x y : Ω) :
    y ∈ (generatedBy F).part x ↔
      ∀ s ∈ F, (x ∈ s ↔ y ∈ s) := by
  classical
  let P : FacePartition Ω := generatedBy F
  have hp : P.part x ∈ P.parts :=
    P.part_mem.2 (Finset.mem_univ x)
  have hpAtom :
      P.part x ∈
        (Finpartition.atomise
          (Finset.univ : Finset Ω) F).parts := by
    change
      (Finpartition.atomise
        (Finset.univ : Finset Ω) F).part x ∈
        (Finpartition.atomise
          (Finset.univ : Finset Ω) F).parts at hp
    exact hp
  obtain ⟨_, Q, hQ, hpart⟩ :=
    Finpartition.mem_atomise.mp hpAtom
  have hmem := Finset.ext_iff.mp hpart
  have hx : x ∈ P.part x :=
    P.mem_part (Finset.mem_univ x)
  have hxAtom := (hmem x).2 hx
  simp only [Finset.mem_filter] at hxAtom
  constructor
  · intro hy s hs
    have hyAtom := (hmem y).2 hy
    simp only [Finset.mem_filter] at hyAtom
    exact (hxAtom.2 s hs).symm.trans (hyAtom.2 s hs)
  · intro hsignature
    apply (hmem y).1
    simp only [Finset.mem_filter]
    refine ⟨Finset.mem_univ y, ?_⟩
    intro s hs
    exact (hxAtom.2 s hs).trans (hsignature s hs)

theorem generatedBy_antitone {F G : Finset (Finset Ω)}
    (hFG : F ⊆ G) :
    generatedBy G ≤ generatedBy F := by
  rw [le_iff_part_subset]
  intro x y hy
  rw [mem_part_generatedBy_iff] at hy ⊢
  intro s hs
  exact hy s (hFG hs)

theorem complexity_generatedBy_le (F : Finset (Finset Ω)) :
    complexity (generatedBy F) ≤ 2 ^ F.card := by
  exact Finpartition.card_atomise_le

@[simp]
theorem generatedBy_empty :
    generatedBy (∅ : Finset (Finset Ω)) =
      indiscrete := by
  apply ext_of_part_eq
  intro x
  ext y
  simp [mem_part_generatedBy_iff, part_indiscrete]

theorem generatedBy_union
    (F G : Finset (Finset Ω)) :
    generatedBy (F ∪ G) =
      join (generatedBy F) (generatedBy G) := by
  apply ext_of_part_eq
  intro x
  ext y
  simp only [part_join, Finset.mem_inter,
    mem_part_generatedBy_iff]
  simp only [Finset.mem_union]
  constructor
  · intro h
    constructor
    · intro s hs
      exact h s (Or.inl hs)
    · intro s hs
      exact h s (Or.inr hs)
  · rintro ⟨hF, hG⟩ s (hs | hs)
    · exact hF s hs
    · exact hG s hs

theorem generatedBy_insert
    (A : Finset Ω) (F : Finset (Finset Ω)) :
    generatedBy (insert A F) =
      join (generatedBy F)
        (generatedBy ({A} : Finset (Finset Ω))) := by
  rw [show insert A F = F ∪ {A} by
    ext s
    simp]
  exact generatedBy_union F {A}

abbrev atomSetoid (P : FacePartition Ω) : Setoid Ω :=
  Setoid.ker P.part

@[simp]
theorem atomSetoid_rel (P : FacePartition Ω) (x y : Ω) :
    atomSetoid P x y ↔ P.part x = P.part y :=
  Iff.rfl

def pullbackSetoid {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (f : Ω → Λ) (Q : FacePartition Λ) : Setoid Ω where
  r x y := Q.part (f x) = Q.part (f y)
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := fun h₁ h₂ => h₁.trans h₂ }

instance instDecidableRelPullbackSetoid {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ]
    (f : Ω → Λ) (Q : FacePartition Λ) :
    DecidableRel (pullbackSetoid f Q) := by
  intro x y
  change Decidable (Q.part (f x) = Q.part (f y))
  infer_instance

def pullback {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (f : Ω → Λ) (Q : FacePartition Λ) : FacePartition Ω :=
  Finpartition.ofSetoid (pullbackSetoid f Q)

@[simp]
theorem mem_part_pullback_iff {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ]
    (f : Ω → Λ) (Q : FacePartition Λ) (x y : Ω) :
    y ∈ (pullback f Q).part x ↔
      Q.part (f x) = Q.part (f y) := by
  change
    y ∈
        (Finpartition.ofSetoid
          (pullbackSetoid f Q)).part x ↔
      Q.part (f x) = Q.part (f y)
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

theorem mem_part_pullback_iff_image_mem {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ]
    (f : Ω → Λ) (Q : FacePartition Λ) (x y : Ω) :
    y ∈ (pullback f Q).part x ↔
      f y ∈ Q.part (f x) := by
  rw [mem_part_pullback_iff]
  constructor
  · intro h
    exact
      (Q.mem_part_iff_part_eq_part
        (Finset.mem_univ (f y))
        (Finset.mem_univ (f x))).2 h.symm
  · intro h
    exact
      ((Q.mem_part_iff_part_eq_part
        (Finset.mem_univ (f y))
        (Finset.mem_univ (f x))).1 h).symm

theorem part_pullback_eq_filter {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ]
    (f : Ω → Λ) (Q : FacePartition Λ) (x : Ω) :
    (pullback f Q).part x =
      Finset.univ.filter (fun y => f y ∈ Q.part (f x)) := by
  ext y
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact mem_part_pullback_iff_image_mem f Q x y

theorem pullback_mono {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ]
    (f : Ω → Λ) {P Q : FacePartition Λ}
    (h : P ≤ Q) :
    pullback f P ≤ pullback f Q := by
  rw [le_iff_part_subset]
  intro x y hy
  rw [mem_part_pullback_iff_image_mem] at hy ⊢
  exact part_subset_of_le h (f x) hy

@[simp]
theorem pullback_id (P : FacePartition Ω) :
    pullback id P = P := by
  apply ext_of_part_eq
  intro x
  ext y
  simp only [mem_part_pullback_iff_image_mem, id_eq]

theorem pullback_comp {Λ Γ : Type*}
    [Fintype Λ] [DecidableEq Λ]
    [Fintype Γ] [DecidableEq Γ]
    (f : Ω → Λ) (g : Γ → Ω) (Q : FacePartition Λ) :
    pullback g (pullback f Q) =
      pullback (f ∘ g) Q := by
  apply ext_of_part_eq
  intro x
  ext y
  simp only [mem_part_pullback_iff_image_mem,
    Function.comp_apply]

theorem complexity_pullback_le {Λ : Type*}
    [Fintype Λ] [DecidableEq Λ]
    (f : Ω → Λ) (Q : FacePartition Λ) :
    complexity (pullback f Q) ≤ complexity Q := by
  classical
  let R : FacePartition Ω := pullback f Q
  let representative : R.parts → Ω := fun s =>
    Classical.choose (R.nonempty_of_mem_parts s.2)
  have representative_mem (s : R.parts) :
      representative s ∈ s.1 :=
    Classical.choose_spec (R.nonempty_of_mem_parts s.2)
  let atomMap : R.parts → Q.parts := fun s =>
    ⟨Q.part (f (representative s)),
      Q.part_mem.2 (Finset.mem_univ _)⟩
  have atomMap_injective : Function.Injective atomMap := by
    intro s t hst
    apply Subtype.ext
    have htarget :=
      congrArg (fun u : Q.parts => u.1) hst
    change
      Q.part (f (representative s)) =
        Q.part (f (representative t)) at htarget
    have htInPart :
        representative t ∈ R.part (representative s) := by
      change
        representative t ∈
          (pullback f Q).part (representative s)
      exact
        (mem_part_pullback_iff f Q
          (representative s) (representative t)).2 htarget
    have htInS : representative t ∈ s.1 := by
      rw [← R.part_eq_of_mem s.2 (representative_mem s)]
      exact htInPart
    exact
      R.eq_of_mem_parts s.2 t.2 htInS
        (representative_mem t)
  have hcard :=
    Fintype.card_le_of_injective atomMap atomMap_injective
  simpa only [complexity, R, Fintype.card_coe] using hcard

end FacePartition

end Erdos3.FixedDensity

end

section

namespace Erdos3.FixedDensity

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

theorem sum_conditionalMean_on_coarser_part
    (P Q : FacePartition Ω) (hPQ : P ≤ Q)
    (f : Ω → ℝ) {s : Finset Ω} (hs : s ∈ Q.parts) :
    ∑ x ∈ s, conditionalMean P f x = ∑ x ∈ s, f x := by
  let fineParts : Finset (Finset Ω) :=
    P.parts.filter (fun t => t ⊆ s)
  have hUnion : fineParts.biUnion id = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp ht).2 hxt
    · intro hxs
      obtain ⟨t, ht, hxt⟩ :=
        P.exists_mem (Finset.mem_univ x)
      obtain ⟨u, hu, htu⟩ := hPQ ht
      have hus : u = s :=
        Q.eq_of_mem_parts hu hs (htu hxt) hxs
      have hts : t ⊆ s := by
        simpa [hus] using htu
      exact Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_filter.mpr ⟨ht, hts⟩, hxt⟩
  have hdisjoint :
      (↑fineParts : Set (Finset Ω)).PairwiseDisjoint id := by
    apply Set.Pairwise.mono ?_ P.disjoint
    intro t ht
    exact (Finset.mem_filter.mp ht).1
  calc
    ∑ x ∈ s, conditionalMean P f x =
        ∑ x ∈ fineParts.biUnion id,
          conditionalMean P f x := by
      exact Finset.sum_congr hUnion.symm fun _ _ => rfl
    _ =
        ∑ t ∈ fineParts,
          ∑ x ∈ t, conditionalMean P f x :=
      Finset.sum_biUnion hdisjoint
    _ = ∑ t ∈ fineParts, ∑ x ∈ t, f x := by
      apply Finset.sum_congr rfl
      intro t ht
      exact sum_conditionalMean_on_part P f
        (Finset.mem_filter.mp ht).1
    _ = ∑ x ∈ fineParts.biUnion id, f x :=
      (Finset.sum_biUnion hdisjoint).symm
    _ = ∑ x ∈ s, f x := by
      exact Finset.sum_congr hUnion fun _ _ => rfl

@[simp]
theorem conditionalMean_tower_of_le
    (P Q : FacePartition Ω) (hPQ : P ≤ Q)
    (f : Ω → ℝ) (x : Ω) :
    conditionalMean Q (conditionalMean P f) x =
      conditionalMean Q f x := by
  change
    Finset.expect (Q.part x) (conditionalMean P f) =
      Finset.expect (Q.part x) f
  rw [Finset.expect_eq_sum_div_card,
    Finset.expect_eq_sum_div_card,
    sum_conditionalMean_on_coarser_part P Q hPQ f
      (Q.part_mem.2 (Finset.mem_univ x))]

@[simp]
theorem conditionalMean_reverse_tower_of_le
    (P Q : FacePartition Ω) (hPQ : P ≤ Q)
    (f : Ω → ℝ) (x : Ω) :
    conditionalMean P (conditionalMean Q f) x =
      conditionalMean Q f x := by
  rw [conditionalMean]
  calc
    Finset.expect (P.part x) (conditionalMean Q f) =
        Finset.expect (P.part x)
          (fun _ => conditionalMean Q f x) := by
      apply Finset.expect_congr rfl
      intro y hy
      exact conditionalMean_eq_of_mem_part Q f
        (FacePartition.part_subset_of_le hPQ x hy)
    _ = conditionalMean Q f x :=
      Finset.expect_const (by simp) _

theorem conditionalMean_mul_right_of_constant_on_part
    (P : FacePartition Ω) (u v : Ω → ℝ) (x : Ω)
    (hv : ∀ y ∈ P.part x, v y = v x) :
    conditionalMean P (fun y => u y * v y) x =
      conditionalMean P u x * v x := by
  calc
    conditionalMean P (fun y => u y * v y) x =
        conditionalMean P (fun y => v x * u y) x := by
      rw [conditionalMean, conditionalMean]
      apply Finset.expect_congr rfl
      intro y hy
      rw [hv y hy]
      ring
    _ = v x * conditionalMean P u x :=
      conditionalMean_smul P (v x) u x
    _ = conditionalMean P u x * v x := by
      ring

theorem conditionalMean_mul_conditionalMean_right
    (P : FacePartition Ω) (u v : Ω → ℝ) (x : Ω) :
    conditionalMean P
        (fun y => u y * conditionalMean P v y) x =
      conditionalMean P u x * conditionalMean P v x := by
  apply conditionalMean_mul_right_of_constant_on_part
  intro y hy
  exact conditionalMean_eq_of_mem_part P v hy

theorem mean_conditionalMean_mul_eq_sq_of_le
    (P Q : FacePartition Ω) (hPQ : P ≤ Q)
    (f : Ω → ℝ) :
    mean (fun x =>
      conditionalMean P f x * conditionalMean Q f x) =
      mean (fun x => conditionalMean Q f x ^ 2) := by
  calc
    mean (fun x =>
        conditionalMean P f x * conditionalMean Q f x) =
        mean (conditionalMean Q (fun x =>
          conditionalMean P f x * conditionalMean Q f x)) :=
      (mean_conditionalMean Q _).symm
    _ =
        mean (fun x =>
          conditionalMean Q (conditionalMean P f) x *
            conditionalMean Q f x) := by
      apply congrArg mean
      funext x
      exact conditionalMean_mul_conditionalMean_right
        Q (conditionalMean P f) f x
    _ =
        mean (fun x =>
          conditionalMean Q f x * conditionalMean Q f x) := by
      apply congrArg mean
      funext x
      rw [conditionalMean_tower_of_le P Q hPQ]
    _ = mean (fun x => conditionalMean Q f x ^ 2) := by
      apply congrArg mean
      funext x
      rw [pow_two]

theorem partitionEnergy_pythagorean
    (P Q : FacePartition Ω) (hPQ : P ≤ Q)
    (f : Ω → ℝ) :
    partitionEnergy P f =
      partitionEnergy Q f +
        mean (fun x =>
          (conditionalMean P f x -
            conditionalMean Q f x) ^ 2) := by
  have hcross :=
    mean_conditionalMean_mul_eq_sq_of_le P Q hPQ f
  have hdiff :
      mean (fun x =>
        (conditionalMean P f x -
          conditionalMean Q f x) ^ 2) =
        mean (fun x => conditionalMean P f x ^ 2) -
          2 * mean (fun x =>
            conditionalMean P f x * conditionalMean Q f x) +
          mean (fun x => conditionalMean Q f x ^ 2) := by
    calc
      mean (fun x =>
          (conditionalMean P f x -
            conditionalMean Q f x) ^ 2) =
          mean (fun x =>
            conditionalMean P f x ^ 2 -
              2 * (conditionalMean P f x *
                conditionalMean Q f x) +
              conditionalMean Q f x ^ 2) := by
        apply congrArg mean
        funext x
        ring
      _ =
          mean (fun x => conditionalMean P f x ^ 2) -
            2 * mean (fun x =>
              conditionalMean P f x * conditionalMean Q f x) +
            mean (fun x => conditionalMean Q f x ^ 2) := by
        rw [mean_add, mean_sub, mean_smul]
  change
    mean (fun x => conditionalMean P f x ^ 2) =
      mean (fun x => conditionalMean Q f x ^ 2) +
        mean (fun x =>
          (conditionalMean P f x -
            conditionalMean Q f x) ^ 2)
  rw [hdiff, hcross]
  ring

theorem partitionEnergy_sub_eq_mean_sq
    (P Q : FacePartition Ω) (hPQ : P ≤ Q)
    (f : Ω → ℝ) :
    partitionEnergy P f - partitionEnergy Q f =
      mean (fun x =>
        (conditionalMean P f x -
          conditionalMean Q f x) ^ 2) := by
  rw [partitionEnergy_pythagorean P Q hPQ f]
  ring

theorem partitionEnergy_mono
    (P Q : FacePartition Ω) (hPQ : P ≤ Q)
    (f : Ω → ℝ) :
    partitionEnergy Q f ≤ partitionEnergy P f := by
  rw [partitionEnergy_pythagorean P Q hPQ f]
  exact le_add_of_nonneg_right
    (mean_nonneg fun x => sq_nonneg _)

theorem partitionEnergy_mem_Icc [Nonempty Ω]
    (P : FacePartition Ω) {f : Ω → ℝ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) :
    partitionEnergy P f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨partitionEnergy_nonneg P f,
    partitionEnergy_le_one P hf0 hf1⟩

theorem partitionEnergy_refinement_bounds [Nonempty Ω]
    (P Q : FacePartition Ω) (hPQ : P ≤ Q)
    {f : Ω → ℝ}
    (hf0 : ∀ x, 0 ≤ f x)
    (hf1 : ∀ x, f x ≤ 1) :
    0 ≤ partitionEnergy Q f ∧
      partitionEnergy Q f ≤ partitionEnergy P f ∧
      partitionEnergy P f ≤ 1 :=
  ⟨partitionEnergy_nonneg Q f,
    partitionEnergy_mono P Q hPQ f,
    partitionEnergy_le_one P hf0 hf1⟩

end Erdos3.FixedDensity

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineSourceAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators NNReal

theorem affineSourceAccuracy_budget
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Dout Dgrid Prho Pbox Op E F C : ℝ}
    (hDout : 0 ≤ Dout) (hDgrid : 0 ≤ Dgrid) (hPrho : 0 ≤ Prho)
    (hPbox : 0 ≤ Pbox) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hout : (Fintype.card κ : ℝ) ≤ Dout) (hgrid : (Fintype.card ι : ℝ) ≤ Dgrid)
    (ρ : ℝ≥0) (hρ : (ρ : ℝ)⁻¹ ≤ Real.exp Prho)
    (hC0 : 0 ≤ C) (hC : C ≤ Real.exp F) :
    let G := Dgrid * max Op 0
    let εgrid := Real.exp (-(Dout * Prho + (E + F) + 1))
    let εlong := Real.exp (-(G + (E + F) + 1))
    let Plong := Pbox + Prho + G + (E + F) + 2
    0 < εgrid ∧ εgrid ≤ 1 ∧ εgrid⁻¹ = Real.exp (Dout * Prho + (E + F) + 1) ∧
      0 < εlong ∧ εlong ≤ 1 ∧ εlong⁻¹ ≤ Real.exp Plong ∧
      0 ≤ Plong ∧ Pbox ≤ Plong ∧ (ρ : ℝ)⁻¹ ≤ Real.exp Plong ∧
      C * ((ρ⁻¹ ^ Fintype.card κ : ℝ≥0) * εgrid +
        εlong * ∏ _i : ι, Real.exp Op) ≤ Real.exp (-E) := by
  intro G εgrid εlong Plong
  have hG : 0 ≤ G := mul_nonneg hDgrid (le_max_right _ _)
  obtain ⟨hg0, hg1, hgi, hl0, hl1, hli, herr⟩ :=
    slicedSourceAccuracy_bounds (mul_nonneg hDout hPrho) hG (add_nonneg hE hF)
  have hPlong : G + (E + F) + 1 ≤ Plong := by dsimp [Plong]; linarith
  have hb : Pbox ≤ Plong := by dsimp [Plong]; linarith
  have hr : Prho ≤ Plong := by dsimp [Plong]; linarith
  have hcap : (ρ⁻¹ ^ Fintype.card κ : ℝ≥0) ≤ Real.exp (Dout * Prho) := by
    rw [NNReal.coe_pow, NNReal.coe_inv]
    calc
      _ ≤ (Real.exp Prho) ^ Fintype.card κ := pow_le_pow_left₀ (inv_nonneg.mpr ρ.coe_nonneg) hρ _
      _ = Real.exp (Fintype.card κ * Prho) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hout hPrho)
  have hprod : (∏ _i : ι, Real.exp Op) ≤ Real.exp G := by
    simp only [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hgrid (le_max_right _ _))
  refine ⟨hg0, hg1, hgi, hl0, hl1, hli.trans_le (Real.exp_le_exp.mpr hPlong),
    hPbox.trans hb, hb, hρ.trans (Real.exp_le_exp.mpr hr), ?_⟩
  calc
    _ ≤ C * (Real.exp (Dout * Prho) * εgrid + εlong * ∏ _i : ι, Real.exp Op) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      exact add_le_add (mul_le_mul_of_nonneg_right hcap hg0.le) le_rfl
    _ ≤ C * Real.exp (-(E + F)) := mul_le_mul_of_nonneg_left (herr _ hprod) hC0
    _ ≤ Real.exp F * Real.exp (-(E + F)) := mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SquareSamplingAccuracy
noncomputable section
namespace OAI

section

namespace Erdos3

theorem squareSamplingAccuracy_bound {Q L δ E M η ε : ℝ}
    (hQ : 0 ≤ Q) (hδ0 : 0 ≤ δ) (hM0 : 0 ≤ M) (hη0 : 0 ≤ η) (hε0 : 0 ≤ ε)
    (hδ : δ ≤ Real.exp (-(Q + 20))) (hE : E ≤ Real.exp (-(Q + 20)))
    (hM : M ≤ Real.exp L)
    (hη : η ≤ Real.exp (-(Q + 2 * L + 20)))
    (hε : ε ≤ Real.exp (-(Q + 2 * L + 20))) :
    6 * δ ^ 2 + 4 * E + 2 * M ^ 2 * (2 * η + ε) ≤ Real.exp (-Q) := by
  let b := Real.exp (-(Q + 20))
  have hb : 0 ≤ b := (Real.exp_pos _).le
  have hb1 : b ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hδ2 : δ ^ 2 ≤ b :=
    (pow_le_pow_left₀ hδ0 hδ 2).trans (by nlinarith)
  have hmass : M ^ 2 ≤ Real.exp (2 * L) := by
    calc
      M ^ 2 ≤ (Real.exp L) ^ 2 := pow_le_pow_left₀ hM0 hM 2
      _ = Real.exp (2 * L) := (Real.exp_nat_mul L 2).symm
  have herror : 2 * η + ε ≤ 3 * Real.exp (-(Q + 2 * L + 20)) := by linarith
  have hp := mul_le_mul hmass herror (by positivity : 0 ≤ 2 * η + ε) (Real.exp_pos _).le
  have heq : Real.exp (2 * L) * (3 * Real.exp (-(Q + 2 * L + 20))) = 3 * b := by
    rw [← mul_assoc, mul_comm (Real.exp (2 * L)) 3, mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  rw [heq] at hp
  have hsum : 6 * δ ^ 2 + 4 * E + 2 * M ^ 2 * (2 * η + ε) ≤ 16 * b := by
    dsimp only [b] at hδ2 hp ⊢
    nlinarith
  have h20 : (16 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
  calc
    _ ≤ 16 * b := hsum
    _ ≤ Real.exp 20 * b := mul_le_mul_of_nonneg_right h20 hb
    _ = Real.exp (-Q) := by
      dsimp only [b]
      rw [← Real.exp_add]
      congr 1
      ring

theorem sourceSquareAccuracy_cost {M C V E W B D Q : ℝ}
    (hC0 : 0 ≤ C) (hV0 : 0 ≤ V) (hE0 : 0 ≤ E)
    (hM : M ≤ Real.exp W) (hC : C ≤ Real.exp B) (hV : V ≤ Real.exp D)
    (hE : E ≤ Real.exp (-(2 * Q + W + B + D + 4))) :
    M * (C * (V * E)) ≤ (Real.exp (-Q) / 2) ^ 2 := by
  have hprod : M * (C * (V * E)) ≤ Real.exp (-(2 * Q + 4)) := by
    calc
      _ ≤ Real.exp W * (Real.exp B * (Real.exp D * Real.exp (-(2 * Q + W + B + D + 4)))) := by
        gcongr
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hh := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-(2 * Q + 4))).le
  have heq : Real.exp (-(2 * Q + 4)) * Real.exp 4 = Real.exp (-Q) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [heq] at hh
  have hdiv : Real.exp (-(2 * Q + 4)) ≤ (Real.exp (-Q) / 2) ^ 2 := by
    nlinarith
  exact hprod.trans hdiv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerRadixCoding
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def integerRadixValue : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℤ) → ℤ
  | 0, _, _ => 0
  | n + 1, R, x => x 0 + (R 0 : ℤ) * integerRadixValue (fun i : Fin n => R i.succ) (fun i => x i.succ)

theorem integerRadixValue_zero {n : ℕ} (R : Fin n → ℕ) :
    integerRadixValue R 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (0 : ℤ) + (R 0 : ℤ) * integerRadixValue (fun i : Fin n => R i.succ) 0 = 0
      rw [ih, mul_zero, add_zero]

theorem integerRadixValue_add {n : ℕ} (R : Fin n → ℕ) (x y : Fin n → ℤ) :
    integerRadixValue R (x + y) = integerRadixValue R x + integerRadixValue R y := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [integerRadixValue, Pi.add_apply]
      rw [show (fun i : Fin n => x i.succ + y i.succ) =
        (fun i => x i.succ) + (fun i => y i.succ) from rfl, ih]
      ring

def integerRadixHom {n : ℕ} (R : Fin n → ℕ) : (Fin n → ℤ) →+ ℤ where
  toFun := integerRadixValue R
  map_zero' := integerRadixValue_zero R
  map_add' := integerRadixValue_add R

theorem integerRadixValue_bounds {n : ℕ} (R : Fin n → ℕ) (x : Fin n → ℤ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < (R i : ℤ)) :
    0 ≤ integerRadixValue R x ∧ integerRadixValue R x < ((∏ i, R i : ℕ) : ℤ) := by
  induction n with
  | zero => simp [integerRadixValue]
  | succ n ih =>
      have h0 := hx 0
      have ht := ih (fun i => R i.succ) (fun i => x i.succ) (fun i => hx i.succ)
      have hm := mul_le_mul_of_nonneg_left
        (show integerRadixValue (fun i : Fin n => R i.succ) (fun i => x i.succ) ≤
          ((∏ i : Fin n, R i.succ : ℕ) : ℤ) - 1 by omega)
        (Nat.cast_nonneg (R 0) : (0 : ℤ) ≤ R 0)
      rw [integerRadixValue, Fin.prod_univ_succ, Nat.cast_mul]
      constructor
      · exact add_nonneg h0.1 (mul_nonneg (Nat.cast_nonneg _) ht.1)
      · nlinarith

theorem integerRadixValue_injective_on_digits {n : ℕ} (R : Fin n → ℕ)
    (x y : Fin n → ℤ) (hx : ∀ i, 0 ≤ x i ∧ x i < (R i : ℤ))
    (hy : ∀ i, 0 ≤ y i ∧ y i < (R i : ℤ))
    (he : integerRadixValue R x = integerRadixValue R y) : x = y := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
      have hx0 := hx 0
      have hy0 := hy 0
      have hR : (R 0 : ℤ) ≠ 0 := ne_of_gt (lt_of_le_of_lt hx0.1 hx0.2)
      have h0 : x 0 = y 0 := by
        have h := congrArg (fun z : ℤ => z % (R 0 : ℤ)) he
        simpa only [integerRadixValue, Int.add_emod, Int.mul_emod, Int.emod_self,
          zero_mul, Int.zero_emod, add_zero, Int.emod_eq_of_lt hx0.1 hx0.2,
          Int.emod_eq_of_lt hy0.1 hy0.2] using h
      have ht : integerRadixValue (fun i : Fin n => R i.succ) (fun i => x i.succ) =
          integerRadixValue (fun i : Fin n => R i.succ) (fun i => y i.succ) := by
        apply mul_left_cancel₀ hR
        simpa only [integerRadixValue, h0, add_left_cancel_iff] using he
      have hh := ih (fun i => R i.succ) (fun i => x i.succ) (fun i => y i.succ)
        (fun i => hx i.succ) (fun i => hy i.succ) ht
      funext i
      exact Fin.cases h0 (fun j => congrFun hh j) i

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MetricOpenCharts
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem exists_openPartialHomeomorph_of_metric_bounds
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Nonempty X]
    (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f) (U : Set X) (hU : IsOpen U) (K : ℝ≥0)
    (hupper : ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ K * dist x y)
    (hlower : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ K * dist (f x) (f y)) :
    ∃ e : OpenPartialHomeomorph X Y, (∀ x, e x = f x) ∧ e.source = U ∧ e.target = f '' U ∧
      LipschitzOnWith K e e.source ∧ LipschitzOnWith K e.symm e.target := by
  have hinj : Set.InjOn f U := by
    intro x hx y hy hxy
    apply dist_eq_zero.mp
    exact le_antisymm (by simpa only [hxy, dist_self, mul_zero] using hlower x hx y hy) dist_nonneg
  let e := OpenPartialHomeomorph.ofContinuousOpen (hinj.toPartialEquiv f U) hf.continuousOn ho hU
  refine ⟨e, fun _ => rfl, rfl, rfl, ?_, ?_⟩
  · exact LipschitzOnWith.of_dist_le_mul hupper
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have h := hlower (e.symm x) (e.map_target hx) (e.symm y) (e.map_target hy)
    change dist (e.symm x) (e.symm y) ≤ K * dist (e (e.symm x)) (e (e.symm y)) at h
    simpa only [e.right_inv hx, e.right_inv hy] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SelectedProductEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem selected_nonnegative_product_le {A D : Type*} [Fintype A] [Fintype D]
    (f : D → ℝ) (hf : ∀ d, 0 ≤ f d) (selected : A → D)
    (hselected : Function.Injective selected) :
    (∏ a, f (selected a)) ≤ (1 + ∑ d, f d) ^ Fintype.card D := by
  let C := 1 + ∑ d, f d
  have hs : 0 ≤ ∑ d, f d := Finset.sum_nonneg (fun d _ => hf d)
  have hC : 1 ≤ C := by dsimp only [C]; linarith
  have hbound (a : A) : f (selected a) ≤ C := by
    have h := Finset.single_le_sum (fun d _ => hf d) (Finset.mem_univ (selected a))
    dsimp only [C]
    linarith
  calc
    _ ≤ ∏ _a : A, C := Finset.prod_le_prod₀ (fun index _ => hf (selected index))
      (fun index _ => hbound index)
    _ = C ^ Fintype.card A := by simp only [Finset.prod_const, Finset.card_univ]
    _ ≤ C ^ Fintype.card D := pow_le_pow_right₀ hC (Fintype.card_le_of_injective selected hselected)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CoordinateZeroProjection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped ContDiff

variable {D : Type*} [Fintype D] (P : D → Prop) [DecidablePred P]

def coordinateZeroProjection (v : D → ℝ) : D → ℝ := fun d => if P d then 0 else v d

theorem coordinateZeroProjection_lipschitz : LipschitzWith 1 (coordinateZeroProjection P) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro d
  by_cases h : P d
  · simp only [coordinateZeroProjection, h, ite_true, dist_self]
    exact dist_nonneg
  · simpa only [coordinateZeroProjection, h, ite_false] using dist_le_pi_dist v w d

theorem coordinateZeroProjection_contDiff : ContDiff ℝ ∞ (coordinateZeroProjection P) := by
  apply contDiff_pi.mpr
  intro d
  by_cases h : P d
  · simpa only [coordinateZeroProjection, h, ite_true] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : D → ℝ => (0 : ℝ)))
  · simpa only [coordinateZeroProjection, h, ite_false] using
      (contDiff_apply ℝ (fun _ => ℝ) d : ContDiff ℝ ∞ (fun v : D → ℝ => v d))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SourceDetectionError
noncomputable section
namespace OAI

section

namespace Erdos3

theorem sourceDetection_error_share {A E η : ℝ}
    (hE : A + 5 ≤ E) (hη : η ≤ Real.exp (-(A + 5))) :
    Real.exp (-(A + 1)) + (2 * Real.exp (-E) + η) ≤ Real.exp (-A) := by
  have h1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    have hp : Real.exp (-1) * Real.exp 1 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 : ℝ))
      (Real.exp_nonneg (-1))
    nlinarith
  have h5 : Real.exp (-5) ≤ (1 / 6 : ℝ) := by
    have hp : Real.exp (-5) * Real.exp 5 = 1 := by
      rw [← Real.exp_add]
      norm_num
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (5 : ℝ))
      (Real.exp_nonneg (-5))
    nlinarith
  have hE' := Real.exp_le_exp.mpr (neg_le_neg hE)
  have hadd (c : ℝ) : Real.exp (-(A + c)) = Real.exp (-A) * Real.exp (-c) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hadd 5] at hE' hη
  rw [hadd 1]
  have hc1 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-A))
  have hc5 := mul_le_mul_of_nonneg_left h5 (Real.exp_nonneg (-A))
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastContinuousNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem forecastContinuous_normalized_bounds {Y : Type*} [PseudoMetricSpace Y]
    (density : Y → ℝ) (H : ℝ) (hH : 1 ≤ H) (hcap : ∀ y, ‖density y‖ ≤ H)
    (LG : ℝ≥0) (hLG : LipschitzWith LG density) :
    (∀ y, ‖(density y : ℂ) / (H : ℂ)‖ ≤ 1) ∧
      LipschitzWith LG (fun y => (density y : ℂ) / (H : ℂ)) ∧
      ∀ y, (density y : ℂ) = (H : ℂ) * ((density y : ℂ) / (H : ℂ)) := by
  have hHpos : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast hHpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hHpos.le]
    exact (div_le_one hHpos).mpr (hcap y)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← sub_div, ← Complex.ofReal_sub, norm_div,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hHpos.le]
    exact (div_le_self (norm_nonneg _) hH).trans
      (by simpa only [dist_eq_norm] using hLG.dist_le_mul x y)
  · intro y
    exact (mul_div_cancel₀ (density y : ℂ) hHne).symm

theorem forecastContinuous_scaled_error {Y : Type*}
    (density : Y → ℝ) (H : ℝ) (hH : 1 ≤ H) (hcap : ∀ y, ‖density y‖ ≤ H)
    (y : Y) {target model : ℂ} {ε : ℝ} (happrox : ‖target - model‖ ≤ ε) :
    ‖(density y : ℂ) * target - (density y : ℂ) * model‖ ≤ H * ε := by
  rw [← mul_sub, norm_mul, Complex.norm_real]
  exact mul_le_mul (hcap y) happrox (norm_nonneg _) (zero_le_one.trans hH)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.GenericProbabilityProductMapIntegral
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω]

theorem probability_partial_map_integral_measurable
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → β) (hf : Measurable f)
    (φ : α × β → ℂ) (hφ : Measurable φ) :
    Measurable (fun a => ∫ x, φ (a, f x) ∂ν) := by
  have h : Measurable (fun p : α × Ω => φ (p.1, f p.2)) :=
    hφ.comp (measurable_fst.prodMk (hf.comp measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace α] [MeasurableSpace β] in
theorem probability_partial_map_integral_norm_le
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → β)
    (φ : α × β → ℂ) {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C) (a : α) :
    ‖∫ x, φ (a, f x) ∂ν‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := ν) (Filter.Eventually.of_forall (fun x => hC (a, f x)))

theorem probability_partial_map_integral_integrable
    (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → β) (hf : Measurable f)
    (φ : α × β → ℂ) (hφ : Measurable φ) {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C) :
    Integrable (fun a => ∫ x, φ (a, f x) ∂ν) μ := by
  refine ⟨(probability_partial_map_integral_measurable ν f hf φ hφ).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := C) (Filter.Eventually.of_forall ?_)⟩
  exact probability_partial_map_integral_norm_le ν f φ hC

theorem probability_prod_map_integral
    (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → β) (hf : Measurable f)
    (φ : α × β → ℂ) (hφ : Measurable φ) {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C) :
    ∫ p, φ p ∂(μ.prod (ν.map f)) = ∫ a, ∫ x, φ (a, f x) ∂ν ∂μ := by
  have : IsProbabilityMeasure (ν.map f) := inferInstance
  have hi : Integrable φ (μ.prod (ν.map f)) :=
    ⟨hφ.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩
  rw [integral_prod φ hi]
  apply integral_congr_ae
  filter_upwards [] with a
  exact integral_map_of_stronglyMeasurable hf
    (hφ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable

theorem probability_prod_map_real_integral
    (μ : Measure α) [IsProbabilityMeasure μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (f : Ω → β) (hf : Measurable f)
    (φ : α × β → ℝ) (hφ : Measurable φ) {C : ℝ} (hC : ∀ p, ‖φ p‖ ≤ C) :
    ∫ p, φ p ∂(μ.prod (ν.map f)) = ∫ a, ∫ x, φ (a, f x) ∂ν ∂μ := by
  have : IsProbabilityMeasure (ν.map f) := inferInstance
  have hi : Integrable φ (μ.prod (ν.map f)) :=
    ⟨hφ.aestronglyMeasurable, HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩
  rw [integral_prod φ hi]
  apply integral_congr_ae
  filter_upwards [] with a
  exact integral_map_of_stronglyMeasurable hf
    (hφ.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CRTValuationProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem crtValuationProduct_finset_dvd {L : Type*} (p : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    (step : ℕ) (s : Finset L) :
    (∏ l ∈ s, p l ^ padicValNat (p l) step) ∣ step := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert l s hls ih =>
      rw [Finset.prod_insert hls]
      have hd : p l ^ padicValNat (p l) step ∣ step := by
        rw [Nat.padicValNat_def]
        exact pow_multiplicity_dvd _ _
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hd ih
      apply Nat.coprime_prod_right_iff.mpr
      intro k hk
      exact Nat.coprime_pow_primes _ _ (hp l) (hp k)
        (fun h => hls (hinj h ▸ hk))

theorem crtValuationProduct_dvd {L : Type*} [Fintype L] (p : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p) (step : ℕ) :
    (∏ l, p l ^ padicValNat (p l) step) ∣ step :=
  crtValuationProduct_finset_dvd p hp hinj step Finset.univ

theorem crtValuationProduct_le {L : Type*} [Fintype L] (p : L → ℕ)
    (hp : ∀ l, (p l).Prime) (hinj : Function.Injective p)
    {step : ℕ} (hstep : step ≠ 0) :
    (∏ l, p l ^ padicValNat (p l) step) ≤ step :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hstep) (crtValuationProduct_dvd p hp hinj step)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerResidueLatticeSum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {J : Type*} (q : ℕ) [NeZero q]

def integerResidueLatticePoint (r : J → ZMod q) (k : J → ℤ) : J → ℤ :=
  fun j => (r j).val + q * k j

@[simp] theorem integerResidueLatticePoint_cast
    (r : J → ZMod q) (k : J → ℤ) (j : J) :
    (integerResidueLatticePoint q r k j : ZMod q) = r j := by
  exact (ZMod.intCast_eq_iff q _ _).2 ⟨k j, rfl⟩

theorem integerResidueLatticePoint_bijective :
    Function.Bijective (fun p : (J → ZMod q) × (J → ℤ) =>
      integerResidueLatticePoint q p.1 p.2) := by
  constructor
  · rintro ⟨r, k⟩ ⟨r', k'⟩ h
    have hr : r = r' := by
      funext j
      have hj := congrArg (fun x : J → ℤ => (x j : ZMod q)) h
      simpa only [integerResidueLatticePoint_cast] using hj
    subst r'
    have hk : k = k' := by
      funext j
      have hj := congrFun h j
      change (r j).val + (q : ℤ) * k j = (r j).val + (q : ℤ) * k' j at hj
      exact mul_left_cancel₀ (show (q : ℤ) ≠ 0 by exact_mod_cast NeZero.ne q)
        (add_left_cancel hj)
    exact Prod.ext rfl hk
  · intro x
    refine ⟨(fun j => (x j : ZMod q), fun j => x j / q), ?_⟩
    funext j
    change ((x j : ZMod q).val : ℤ) + q * (x j / q) = x j
    rw [ZMod.val_intCast, Int.emod_add_mul_ediv]

noncomputable def integerResidueLatticeEquiv :
    ((J → ZMod q) × (J → ℤ)) ≃ (J → ℤ) :=
  Equiv.ofBijective _ (integerResidueLatticePoint_bijective q)

@[simp] theorem integerResidueLatticeEquiv_apply
    (r : J → ZMod q) (k : J → ℤ) :
    integerResidueLatticeEquiv q (r, k) = integerResidueLatticePoint q r k := rfl

theorem summable_integerResidueLatticePoint
    (f : (J → ℤ) → ℂ) (hf : Summable f) (r : J → ZMod q) :
    Summable (fun k => f (integerResidueLatticePoint q r k)) := by
  have he : Summable (fun p => f (integerResidueLatticeEquiv (J := J) q p)) :=
    (integerResidueLatticeEquiv q).summable_iff.2 hf
  exact he.prod_factor r

theorem tsum_integerResidueLatticePoint [Fintype J]
    (f : (J → ℤ) → ℂ) (hf : Summable f) :
    ∑' x, f x = ∑ r : J → ZMod q, ∑' k, f (integerResidueLatticePoint q r k) := by
  classical
  let e := integerResidueLatticeEquiv (J := J) q
  have he : Summable (fun p => f (e p)) := e.summable_iff.2 hf
  calc
    _ = ∑' p, f (e p) := (e.tsum_eq f).symm
    _ = ∑' r, ∑' k, f (integerResidueLatticePoint q r k) := he.tsum_prod
    _ = _ := tsum_fintype _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDifferencePermanentCombinatorics
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {I R : Type*} [DecidableEq I] [CommSemiring R]

noncomputable def squarefreePermanent :
    (n : ℕ) → Finset I → (Fin n → I → R) → R
  | 0, S, _ => if S = ∅ then 1 else 0
  | n + 1, S, u => ∑ j ∈ S, u 0 j * squarefreePermanent n (S.erase j) (Fin.tail u)

noncomputable def squarefreeEmbeddingHeadEquiv (n : ℕ) (S : Finset I) :
    (Fin (n + 1) ↪ S) ≃ Σ j : S, Fin n ↪ (S.erase j.val) where
  toFun f := ⟨f 0, ⟨fun i => ⟨(f i.succ).val,
    Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero i (f.injective (Subtype.ext h)),
      (f i.succ).property⟩⟩,
    fun i j h => Fin.succ_injective _ (f.injective (Subtype.ext (congrArg (fun z : S.erase (f 0).val => z.val) h)))⟩⟩
  invFun p := ⟨Fin.cons p.1 (fun i => ⟨(p.2 i).val, (Finset.mem_erase.mp (p.2 i).property).2⟩), by
    intro i j h
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        exact False.elim ((Finset.mem_erase.mp (p.2 j).property).1 (congrArg Subtype.val h).symm)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exact False.elim ((Finset.mem_erase.mp (p.2 i).property).1 (congrArg Subtype.val h))
      | succ j => exact congrArg Fin.succ (p.2.injective (Subtype.ext (congrArg (fun z : S => z.val) h)))⟩
  left_inv f := by
    ext i
    cases i using Fin.cases <;> rfl
  right_inv p := by
    cases p with
    | mk j f =>
      congr 1

theorem squarefreePermanent_eq_embedding_sum (n : ℕ) (S : Finset I)
    (hS : S.card = n) (u : Fin n → I → R) :
    squarefreePermanent n S u = ∑ f : Fin n ↪ S, ∏ i, u i (f i).val := by
  induction n generalizing S with
  | zero =>
    have : S = ∅ := Finset.card_eq_zero.mp hS
    subst S
    simp [squarefreePermanent]
  | succ n ih =>
    rw [squarefreePermanent]
    have hterm (j : S) :
        squarefreePermanent n (S.erase j.val) (Fin.tail u) =
          ∑ f : Fin n ↪ S.erase j.val, ∏ i, Fin.tail u i (f i).val :=
      ih _ (by rw [Finset.card_erase_of_mem j.property, hS]; omega) _
    calc
      _ = ∑ j : S, u 0 j.val * squarefreePermanent n (S.erase j.val) (Fin.tail u) := by
        exact (Finset.sum_coe_sort S (fun j => u 0 j * squarefreePermanent n (S.erase j) (Fin.tail u))).symm
      _ = ∑ j : S, ∑ f : Fin n ↪ S.erase j.val,
            u 0 j.val * ∏ i, Fin.tail u i (f i).val := by
        simp_rw [hterm, Finset.mul_sum]
      _ = ∑ p : Σ j : S, Fin n ↪ S.erase j.val,
            u 0 p.1.val * ∏ i, Fin.tail u i (p.2 i).val := by rw [Fintype.sum_sigma]
      _ = _ := by
        apply Fintype.sum_equiv (squarefreeEmbeddingHeadEquiv n S).symm
        intro p
        rw [Fin.prod_univ_succ]
        rfl

theorem squarefreePermanent_eq_matrix_permanent (n : ℕ) (S : Finset I)
    (e : Fin n ≃ S) (u : Fin n → I → R) :
    squarefreePermanent n S u = Matrix.permanent (fun i j => u i (e j).val) := by
  have hS : S.card = n := by
    simpa using (Fintype.card_congr e).symm
  rw [squarefreePermanent_eq_embedding_sum n S hS]
  rw [← Matrix.permanent_transpose (fun i j : Fin n => u i (e j).val)]
  let E : (Fin n ↪ S) ≃ Equiv.Perm (Fin n) :=
    ((Equiv.refl (Fin n)).embeddingCongr e.symm).trans (Equiv.embeddingEquivOfFinite (Fin n))
  unfold Matrix.permanent
  symm
  apply Fintype.sum_equiv E.symm
  intro σ
  apply Finset.prod_congr rfl
  intro i _
  rfl

theorem squarefreePermanent_image_eq_permanent (n : ℕ) (v : Fin n → I)
    (hv : Function.Injective v) (u : Fin n → I → R) :
    squarefreePermanent n (Finset.univ.image v) u =
      Matrix.permanent (fun i j => u i (v j)) := by
  let e : Fin n ≃ (Finset.univ.image v : Finset I) :=
    Equiv.ofBijective (fun i => ⟨v i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact hv (congrArg Subtype.val h)
      · intro j
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp j.property
        exact ⟨i, Subtype.ext hi⟩)
  exact squarefreePermanent_eq_matrix_permanent n _ e u

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankPreparationPotential
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def layerRankPotential {s : ℕ} (d : Fin s → ℕ) : ℕ :=
  ∑ i, (i.val + 1) * d i

theorem layerRankPotential_add {s : ℕ} (d e : Fin s → ℕ) :
    layerRankPotential (d + e) = layerRankPotential d + layerRankPotential e := by
  simp only [layerRankPotential, Pi.add_apply, Nat.mul_add, Finset.sum_add_distrib]

theorem layerRankPotential_mono {s : ℕ} {d e : Fin s → ℕ}
    (h : ∀ i, d i ≤ e i) : layerRankPotential d ≤ layerRankPotential e :=
  Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (h i))

theorem layerRankPotential_single {s : ℕ} (i : Fin s) (n : ℕ) :
    layerRankPotential (Pi.single i n) = (i.val + 1) * n := by
  classical
  simp [layerRankPotential, Pi.single_apply]

theorem sum_ranks_le_potential {s : ℕ} (d : Fin s → ℕ) :
    ∑ i, d i ≤ layerRankPotential d := by
  apply Finset.sum_le_sum
  intro i _
  exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem layerRankPotential_transfer {s : ℕ} (upper lower : Fin s)
    (hlevel : upper.val = lower.val + 1) {d e : Fin s → ℕ}
    (hstep : ∀ i, (e + Pi.single upper 1 : Fin s → ℕ) i ≤ (d + Pi.single lower 1 : Fin s → ℕ) i) :
    layerRankPotential e + 1 ≤ layerRankPotential d := by
  have h := layerRankPotential_mono hstep
  rw [layerRankPotential_add, layerRankPotential_add,
    layerRankPotential_single, layerRankPotential_single, Nat.mul_one, Nat.mul_one] at h
  omega

theorem layerRankPotential_absorb_constant {s : ℕ} (lowest : Fin s) (hlowest : lowest.val = 0)
    {d e : Fin s → ℕ} (hstep : ∀ i, (e + Pi.single lowest 1 : Fin s → ℕ) i ≤ d i) :
    layerRankPotential e + 1 ≤ layerRankPotential d := by
  have h := layerRankPotential_mono hstep
  simpa only [layerRankPotential_add, layerRankPotential_single, hlowest] using h

theorem layerRankPotential_iteration_bound {s n : ℕ} (d : ℕ → Fin s → ℕ)
    (hstep : ∀ t < n, layerRankPotential (d (t + 1)) + 1 ≤ layerRankPotential (d t)) :
    n + layerRankPotential (d n) ≤ layerRankPotential (d 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun t ht => hstep t (by omega))
    have hlast := hstep n (Nat.lt_succ_self n)
    omega

theorem layerRankPotential_initial {s : ℕ} (D : ℕ) :
    layerRankPotential (Pi.single (Fin.last s) D) = (s + 1) * D :=
  layerRankPotential_single (Fin.last s) D

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularMultilinearSublevelFiber
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem zmod_affine_zero_card_le_gcd (N : ℕ) [NeZero N] (c d : ZMod N) :
    (Finset.univ.filter fun x : ZMod N => c * x + d = 0).card ≤ Nat.gcd c.val N := by
  by_cases h : ∃ y : ZMod N, c * y + d = 0
  · obtain ⟨y, hy⟩ := h
    let f : {x : ZMod N // c * x + d = 0} →
        (nsmulAddMonoidHom c.val : ZMod N →+ ZMod N).ker := fun x =>
      ⟨x.val - y, by
        change c.val • (x.val - y) = 0
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_sub]
        have hx := x.property
        linear_combination hx - hy⟩
    have hf : Function.Injective f := by
      intro x z hxz
      apply Subtype.ext
      have he := congrArg Subtype.val hxz
      change x.val - y = z.val - y at he
      exact sub_left_injective he
    have hc := Nat.card_le_card_of_injective f hf
    rw [IsAddCyclic.card_nsmulAddMonoidHom_ker] at hc
    simp only [Nat.card_eq_fintype_card, ZMod.card, Nat.gcd_comm N c.val] at hc
    simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hc
  · have he : (Finset.univ.filter fun x : ZMod N => c * x + d = 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ⟨x, (Finset.mem_filter.mp hx).2⟩
    rw [he, Finset.card_empty]
    exact Nat.zero_le _

theorem zmod_mul_zero_card_eq_gcd (N : ℕ) [NeZero N] (c : ZMod N) :
    (Finset.univ.filter fun x : ZMod N => c * x = 0).card = Nat.gcd c.val N := by
  have hk := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod N) c.val
  simpa [Nat.card_eq_fintype_card, Fintype.card_subtype, nsmul_eq_mul,
    ZMod.card, Nat.gcd_comm] using hk

theorem zmod_mul_zero_expect_eq_gcd (N : ℕ) [NeZero N] (c : ZMod N) :
    (𝔼 x : ZMod N, if c * x = 0 then (1 : ℝ) else 0) =
      (Nat.gcd c.val N : ℝ) / N := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  have hsum : (∑ x : ZMod N, if c * x = 0 then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun x : ZMod N => c * x = 0).card : ℝ) := by simp
  rw [hsum, zmod_mul_zero_card_eq_gcd]

theorem zmod_affine_zero_expect_le_gcd (N : ℕ) [NeZero N] (c d : ZMod N) :
    (𝔼 x : ZMod N, if c * x + d = 0 then (1 : ℝ) else 0) ≤
      (Nat.gcd c.val N : ℝ) / N := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  have hsum : (∑ x : ZMod N, if c * x + d = 0 then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun x : ZMod N => c * x + d = 0).card : ℝ) := by simp
  rw [hsum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast zmod_affine_zero_card_le_gcd N c d

theorem zmod_affine_zero_conditional_expect_le_gcd {Ω : Type*} [Fintype Ω]
    (N : ℕ) [NeZero N] (c d : Ω → ZMod N) :
    (𝔼 y : Ω, 𝔼 x : ZMod N, if c y * x + d y = 0 then (1 : ℝ) else 0) ≤
      𝔼 y : Ω, (Nat.gcd (c y).val N : ℝ) / N := by
  apply Finset.expect_le_expect
  intro y _
  exact zmod_affine_zero_expect_le_gcd N (c y) (d y)

theorem zmod_gcd_expect_eq_mul_zero_expect {Ω : Type*} [Fintype Ω]
    (N : ℕ) [NeZero N] (c : Ω → ZMod N) :
    (𝔼 y : Ω, (Nat.gcd (c y).val N : ℝ) / N) =
      𝔼 y : Ω, 𝔼 x : ZMod N, if c y * x = 0 then (1 : ℝ) else 0 := by
  apply Finset.expect_congr rfl
  intro y _
  exact (zmod_mul_zero_expect_eq_gcd N (c y)).symm

theorem zmod_prime_power_affine_zero_card_le {p a b : ℕ} [NeZero p] (hp : p.Prime)
    (c d : ZMod (p ^ a)) (hc : ¬p ^ b ∣ c.val) :
    (Finset.univ.filter fun x : ZMod (p ^ a) => c * x + d = 0).card ≤ p ^ (b - 1) := by
  refine (zmod_affine_zero_card_le_gcd (p ^ a) c d).trans ?_
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right c.val (p ^ a))
  have hjb : j < b := by
    by_contra hn
    have hbj : b ≤ j := by omega
    exact hc ((pow_dvd_pow p hbj).trans (hj ▸ Nat.gcd_dvd_left c.val (p ^ a)))
  rw [hj]
  exact Nat.pow_le_pow_right hp.pos (by omega)

theorem zmod_prime_power_affine_zero_expect_le {p a b : ℕ} [NeZero p]
    (hp : p.Prime) (hba : b ≤ a) (c d : ZMod (p ^ a))
    (hc : ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b)) c ≠ 0) :
    (𝔼 x : ZMod (p ^ a), if c * x + d = 0 then (1 : ℝ) else 0) ≤
      (p : ℝ) ^ (b - 1) / (p : ℝ) ^ a := by
  have hc' : ¬p ^ b ∣ c.val := by
    intro hd
    apply hc
    rw [← ZMod.natCast_zmod_val c, map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hcard := zmod_prime_power_affine_zero_card_le hp c d hc'
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  have hsum : (∑ x : ZMod (p ^ a), if c * x + d = 0 then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun x : ZMod (p ^ a) => c * x + d = 0).card : ℝ) := by
    simp
  rw [hsum, Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hcard

theorem zmod_prime_power_affine_zero_expect_le_rpow {p a b : ℕ} [NeZero p]
    (hp : p.Prime) (hb : 1 ≤ b) (hba : b ≤ a) (c d : ZMod (p ^ a))
    (hc : ZMod.castHom (pow_dvd_pow p hba) (ZMod (p ^ b)) c ≠ 0) :
    (𝔼 x : ZMod (p ^ a), if c * x + d = 0 then (1 : ℝ) else 0) ≤
      (p : ℝ) ^ ((b : ℝ) - 1 - a) := by
  have hr : (p : ℝ) ^ ((b : ℝ) - 1 - a) =
      (p : ℝ) ^ (b - 1) / (p : ℝ) ^ a := by
    have he : (b : ℝ) - 1 = ((b - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hb, Nat.cast_one]
    rw [Real.rpow_sub (by exact_mod_cast hp.pos), he,
      Real.rpow_natCast, Real.rpow_natCast]
  rw [hr]
  exact zmod_prime_power_affine_zero_expect_le hp hba c d hc

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularMultilinearSublevelNumerics
noncomputable section
namespace OAI

section

namespace Erdos3

theorem modularSublevel_half_depth {a : ℕ} (ha : 0 < a) :
    0 < (a + 1) / 2 ∧ (a + 1) / 2 ≤ a ∧
      (a : ℝ) / 2 ≤ ((a + 1) / 2 : ℕ) ∧
      (((a + 1) / 2 : ℕ) : ℝ) - 1 - a ≤ -(a : ℝ) / 2 := by
  have h₁ : a ≤ 2 * ((a + 1) / 2) := by omega
  have h₂ : 2 * ((a + 1) / 2) ≤ a + 1 := by omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have : (a : ℝ) ≤ 2 * (((a + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h₁
    linarith
  · have : 2 * (((a + 1) / 2 : ℕ) : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast h₂
    linarith

theorem modularSublevel_fiber_exponent {p : ℝ} (hp : 1 ≤ p) {a : ℕ} (ha : 0 < a) :
    p ^ ((((a + 1) / 2 : ℕ) : ℝ) - 1 - a) ≤ p ^ (-(a : ℝ) / 2) :=
  Real.rpow_le_rpow_of_exponent_le hp (modularSublevel_half_depth ha).2.2.2

theorem modularSublevel_induction_bound {p : ℝ} (hp : 1 ≤ p)
    {a r : ℕ} (ha : 0 < a) (hr : 0 < r) :
    (r : ℝ) * p ^ (-(((a + 1) / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1)) +
        p ^ (-(a : ℝ) / 2) ≤
      ((r + 1 : ℕ) : ℝ) * p ^ (-(a : ℝ) / (2 : ℝ) ^ r) := by
  have hpow : (2 : ℝ) ^ r = 2 * (2 : ℝ) ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have hpos : 0 < (2 : ℝ) ^ (r - 1) := by positivity
  have hdepth := (modularSublevel_half_depth ha).2.2.1
  have hexp : -(((a + 1) / 2 : ℕ) : ℝ) / (2 : ℝ) ^ (r - 1) ≤
      -(a : ℝ) / (2 : ℝ) ^ r := by
    rw [hpow]
    apply (div_le_div_iff₀ hpos (by positivity)).2
    nlinarith
  have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ r := by
    calc
      (2 : ℝ) = 2 ^ (1 : ℕ) := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hexp2 : -(a : ℝ) / 2 ≤ -(a : ℝ) / (2 : ℝ) ^ r := by
    apply (div_le_div_iff₀ (by norm_num) (by positivity)).2
    nlinarith [show (0 : ℝ) ≤ a from Nat.cast_nonneg a]
  have h₁ := Real.rpow_le_rpow_of_exponent_le hp hexp
  have h₂ := Real.rpow_le_rpow_of_exponent_le hp hexp2
  have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
  push_cast
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearRestrictionHeight
noncomputable section
namespace OAI

section

namespace Erdos3

def linearRestrictionHeight (n m d H K : ℕ) : ℕ :=
  (((n + 1) ^ d * K) * (m * H + 1) ^ d) *
    (K ^ ((n + 1) ^ d) * H ^ ((n * m) * d))

theorem linearRestrictionHeight_pos (n m d : ℕ) {H K : ℕ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) : 0 < linearRestrictionHeight n m d H K := by
  unfold linearRestrictionHeight
  positivity

theorem linearRestrictionHeight_one_le (n m d : ℕ) {H K : ℕ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) : 1 ≤ linearRestrictionHeight n m d H K :=
  linearRestrictionHeight_pos n m d hH hK

theorem linearRestrictionHeight_mono {n n' m m' d H H' K K' : ℕ}
    (hH : 1 ≤ H) (hK : 1 ≤ K) (hn : n ≤ n') (hm : m ≤ m')
    (hHH' : H ≤ H') (hKK' : K ≤ K') :
    linearRestrictionHeight n m d H K ≤ linearRestrictionHeight n' m' d H' K' := by
  have hN : (n + 1) ^ d ≤ (n' + 1) ^ d :=
    pow_le_pow_left₀ (Nat.zero_le _) (Nat.add_le_add_right hn 1) d
  have hM : (m * H + 1) ^ d ≤ (m' * H' + 1) ^ d :=
    pow_le_pow_left₀ (Nat.zero_le _)
      (Nat.add_le_add_right (Nat.mul_le_mul hm hHH') 1) d
  have hKP : K ^ ((n + 1) ^ d) ≤ K' ^ ((n' + 1) ^ d) :=
    (pow_le_pow_left₀ (Nat.zero_le _) hKK' _).trans
      (pow_le_pow_right₀ (hK.trans hKK') hN)
  have hHP : H ^ ((n * m) * d) ≤ H' ^ ((n' * m') * d) :=
    (pow_le_pow_left₀ (Nat.zero_le _) hHH' _).trans
      (pow_le_pow_right₀ (hH.trans hHH')
        (Nat.mul_le_mul_right d (Nat.mul_le_mul hn hm)))
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hN hKK') hM)
    (Nat.mul_le_mul hKP hHP)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.TranslationParameterPolynomialPacking
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {U B R : Type*} [CommSemiring R]

noncomputable def packTranslationPolynomial :
    MvPolynomial B (MvPolynomial U R) ≃ₐ[R] MvPolynomial (U ⊕ B) R :=
  (commAlgEquiv R B U).trans (sumAlgEquiv R U B).symm

@[simp] theorem packTranslationPolynomial_X (i : B) :
    packTranslationPolynomial (R := R) (U := U) (X i) = X (Sum.inr i) := by
  simp [packTranslationPolynomial]

@[simp] theorem packTranslationPolynomial_C_X (i : U) :
    packTranslationPolynomial (R := R) (B := B) (C (X i)) = X (Sum.inl i) := by
  simp only [packTranslationPolynomial, AlgEquiv.trans_apply, commAlgEquiv_C_X,
    sumAlgEquiv_symm_X]

@[simp] theorem packTranslationPolynomial_C (P : MvPolynomial U R) :
    packTranslationPolynomial (B := B) (C P) = rename Sum.inl P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [packTranslationPolynomial]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, hP, rename_X]
    rw [packTranslationPolynomial_C_X]

theorem coeff_packTranslationPolynomial (Q : MvPolynomial B (MvPolynomial U R))
    (α : U →₀ ℕ) (β : B →₀ ℕ) :
    (packTranslationPolynomial Q).coeff (α.sumElim β) = (Q.coeff β).coeff α := by
  classical
  simp only [packTranslationPolynomial, sumAlgEquiv, commAlgEquiv,
    AlgEquiv.trans_apply, AlgEquiv.symm_trans_apply]
  change (AddMonoidAlgebra.domCongr R R
    (Finsupp.sumFinsuppAddEquivProdFinsupp.symm)
      ((AddMonoidAlgebra.curryAlgEquiv R).symm
        ((AddMonoidAlgebra.commAlgEquiv R) Q))).coeff (α.sumElim β) = _
  rw [AddMonoidAlgebra.coeff_domCongr]
  simp only [AddEquiv.symm_symm, Finsupp.sumFinsuppAddEquivProdFinsupp_apply,
    Finsupp.comapDomain_inl_sumElim, Finsupp.comapDomain_inr_sumElim]
  change ((AddMonoidAlgebra.curryAlgEquiv R).symm
    ((AddMonoidAlgebra.commAlgEquiv R) Q)).coeff (α, β) = (Q.coeff β).coeff α
  rw [AddMonoidAlgebra.commAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, AddMonoidAlgebra.coeff_domCongr]
  rfl

theorem packTranslationPolynomial_specialize (u : U → R)
    (Q : MvPolynomial B (MvPolynomial U R)) :
    aeval (Sum.elim (fun i => C (u i)) X) (packTranslationPolynomial Q) =
      MvPolynomial.map (eval u) Q := by
  induction Q using MvPolynomial.induction_on with
  | C P =>
    rw [packTranslationPolynomial_C, map_C]
    induction P using MvPolynomial.induction_on with
    | C c => simp
    | add P Q hP hQ => simp only [map_add, hP, hQ]
    | mul_X P i hP => simp only [map_mul, rename_X, aeval_X, Sum.elim_inl, eval_X, hP]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, packTranslationPolynomial_X, aeval_X,
      Sum.elim_inr, map_X, hP]

theorem packTranslationPolynomial_eval (u : U → R) (b : B → R)
    (Q : MvPolynomial B (MvPolynomial U R)) :
    eval (Sum.elim u b) (packTranslationPolynomial Q) =
      eval b (MvPolynomial.map (eval u) Q) := by
  rw [← packTranslationPolynomial_specialize u Q]
  change (aeval (Sum.elim u b)) _ = (aeval b) ((aeval _) _)
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  cases i <;> simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.StagedForecastResidualBudget
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem stagedForecastResidual_gain_lower
    {n : ℕ} {stageLog gainLog gain : ℝ}
    (hstage : (n : ℝ) + 1 ≤ Real.exp stageLog)
    (hgain : Real.exp (-gainLog) ≤ gain) :
    Real.exp (-(gainLog + stageLog)) ≤ gain / ((n : ℝ) + 1) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  calc
    Real.exp (-(gainLog + stageLog)) * ((n : ℝ) + 1) ≤
        Real.exp (-(gainLog + stageLog)) * Real.exp stageLog :=
      mul_le_mul_of_nonneg_left hstage (Real.exp_pos _).le
    _ = Real.exp (-gainLog) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ gain := hgain

theorem stagedForecastResidual_sum_bound
    {Stage : Type*} [Fintype Stage] {gain : ℝ} (hgain : 0 ≤ gain) :
    (∑ _k : Stage, (gain / ((Fintype.card Stage : ℝ) + 1)) / 32) ≤ gain / 32 := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hden : (Fintype.card Stage : ℝ) + 1 ≠ 0 := by positivity
  calc
    (Fintype.card Stage : ℝ) * (gain / ((Fintype.card Stage : ℝ) + 1) / 32) ≤
        ((Fintype.card Stage : ℝ) + 1) *
          (gain / ((Fintype.card Stage : ℝ) + 1) / 32) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = gain / 32 := by field_simp

theorem stagedForecastResidual_stageLog_bound (n : ℕ) :
    (n : ℝ) + 1 ≤ Real.exp ((n : ℝ) + 1) := by
  have h := Real.add_one_le_exp ((n : ℝ) + 1)
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularVectorCoefficientDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {A B I R : Type*} [Fintype A] [Fintype B] [DecidableEq B] [CommRing R]

noncomputable def designatedVectorComponent (S : B → A → Finset I)
    (Q : B → MvPolynomial I R) (c : B → A → R) (b : B) : MvPolynomial I R :=
  Q b + ∑ a, c b a • ∏ i ∈ S b a, X i

theorem designatedVectorComponent_update_row (S : B → A → Finset I)
    (Q : B → MvPolynomial I R) (w : B → R) (c : B → A → R)
    (b₀ : B) (d : A → R) :
    (∑ b, w b • designatedVectorComponent S Q (Function.update c b₀ d) b) =
      (∑ b ∈ Finset.univ.erase b₀, w b • designatedVectorComponent S Q c b) +
        w b₀ • Q b₀ + ∑ a, (w b₀ * d a) • ∏ i ∈ S b₀ a, X i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b₀)]
  have hrest : (∑ b ∈ Finset.univ.erase b₀,
      w b • designatedVectorComponent S Q (Function.update c b₀ d) b) =
      ∑ b ∈ Finset.univ.erase b₀, w b • designatedVectorComponent S Q c b := by
    apply Finset.sum_congr rfl
    intro b hb
    simp only [designatedVectorComponent, Function.update_of_ne (Finset.ne_of_mem_erase hb)]
  rw [hrest]
  simp only [designatedVectorComponent, Function.update_self, smul_add, Finset.smul_sum, smul_smul,
    add_assoc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformIntegralSeries
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Filter

theorem integral_tsum_of_uniform_domination {ι X V : Type*} [Countable ι]
    [MeasurableSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (μ : Measure X) [IsFiniteMeasure μ] (f : ι → X → V) (C : ι → ℝ)
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) (hC : Summable C)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C i) :
    (∫ x, ∑' i, f i x ∂μ) = ∑' i, ∫ x, f i x ∂μ := by
  symm
  apply HasSum.tsum_eq
  apply hasSum_integral_of_dominated_convergence (fun i _ => C i) hf hbound
  · exact Eventually.of_forall (fun _ => hC)
  · exact integrable_const _
  · filter_upwards [ae_all_iff.mpr hbound] with x hx
    exact (hC.of_norm_bounded hx).hasSum

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteMixedArrayRefresh
noncomputable section
namespace OAI

section

namespace Erdos3

variable {A B J K C V S T U W : Type*}

def mixedArrayEmbedding (e : A ↪ J) (d : B ↪ K) : A ⊕ B ↪ J ⊕ (K ⊕ C) where
  toFun := Sum.elim (fun a => Sum.inl (e a)) (fun b => Sum.inr (Sum.inl (d b)))
  inj' := by
    intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => exact congrArg Sum.inl (e.injective (Sum.inl.inj h))
      | inr b => cases h
    | inr a =>
      cases b with
      | inl b => cases h
      | inr b => exact congrArg Sum.inr (d.injective (Sum.inl.inj (Sum.inr.inj h)))

@[simp] theorem mixedArrayEmbedding_inl (e : A ↪ J) (d : B ↪ K) (a : A) :
    mixedArrayEmbedding (C := C) e d (Sum.inl a) = Sum.inl (e a) := rfl

@[simp] theorem mixedArrayEmbedding_inr (e : A ↪ J) (d : B ↪ K) (b : B) :
    mixedArrayEmbedding (C := C) e d (Sum.inr b) = Sum.inr (Sum.inl (d b)) := rfl

theorem mixedArray_extend (e : A ↪ J) (d : B ↪ K)
    (xs : A → V) (xd : B → V) (fs : J → V) (fd : K → V) (fc : C → V) :
    Sum.elim (Function.extend e xs fs) (Sum.elim (Function.extend d xd fd) fc) =
      Function.extend (mixedArrayEmbedding e d) (Sum.elim xs xd)
        (Sum.elim fs (Sum.elim fd fc)) := by
  classical
  funext x
  cases x with
  | inl j =>
    by_cases hj : ∃ a, e a = j
    · obtain ⟨a, rfl⟩ := hj
      exact (e.injective.extend_apply xs fs a).trans
        ((mixedArrayEmbedding (C := C) e d).injective.extend_apply
          (Sum.elim xs xd) (Sum.elim fs (Sum.elim fd fc)) (Sum.inl a)).symm
    · have hnone : ¬ ∃ x, mixedArrayEmbedding (C := C) e d x = Sum.inl j := by
        rintro ⟨a | b, h⟩
        · exact hj ⟨a, Sum.inl.inj h⟩
        · cases h
      simp only [Sum.elim_inl, Function.extend_apply' _ _ _ hj,
        Function.extend_apply' _ _ _ hnone]
  | inr x =>
    cases x with
    | inl k =>
      by_cases hk : ∃ b, d b = k
      · obtain ⟨b, rfl⟩ := hk
        exact (d.injective.extend_apply xd fd b).trans
          ((mixedArrayEmbedding (C := C) e d).injective.extend_apply
            (Sum.elim xs xd) (Sum.elim fs (Sum.elim fd fc)) (Sum.inr b)).symm
      · have hnone : ¬ ∃ x, mixedArrayEmbedding (C := C) e d x = Sum.inr (Sum.inl k) := by
          rintro ⟨a | b, h⟩
          · cases h
          · exact hk ⟨b, Sum.inl.inj (Sum.inr.inj h)⟩
        simp only [Sum.elim_inr, Sum.elim_inl, Function.extend_apply' _ _ _ hk,
          Function.extend_apply' _ _ _ hnone]
    | inr c =>
      have hnone : ¬ ∃ x, mixedArrayEmbedding (C := C) e d x = Sum.inr (Sum.inr c) := by
        rintro ⟨a | b, h⟩ <;> cases h
      simp only [Function.extend_apply' _ _ _ hnone, Sum.elim_inr]

theorem extend_comp_equiv (p : S ≃ U) (q : T ≃ W) (actual : S ↪ T) (g : U ↪ W)
    (h : ∀ s, q (actual s) = g (p s)) (selected : U → V) (base : W → V) :
    Function.extend g selected base ∘ q =
      Function.extend actual (selected ∘ p) (base ∘ q) := by
  classical
  funext t
  by_cases ht : ∃ s, actual s = t
  · obtain ⟨s, rfl⟩ := ht
    change Function.extend g selected base (q (actual s)) = _
    rw [h, g.injective.extend_apply, actual.injective.extend_apply]
    rfl
  · have hnone : ¬ ∃ u, g u = q t := by
      rintro ⟨u, hu⟩
      apply ht
      refine ⟨p.symm u, q.injective ?_⟩
      rw [h, p.apply_symm_apply, hu]
    change Function.extend g selected base (q t) = _
    rw [Function.extend_apply' _ _ _ hnone, Function.extend_apply' _ _ _ ht]
    rfl

theorem mixedArray_extend_comp_equiv (e : A ↪ J) (d : B ↪ K)
    (p : S ≃ A ⊕ B) (q : T ≃ J ⊕ (K ⊕ C)) (actual : S ↪ T)
    (h : ∀ s, q (actual s) = mixedArrayEmbedding e d (p s))
    (xs : A → V) (xd : B → V) (fs : J → V) (fd : K → V) (fc : C → V) :
    Sum.elim (Function.extend e xs fs) (Sum.elim (Function.extend d xd fd) fc) ∘ q =
      Function.extend actual ((Sum.elim xs xd) ∘ p)
        ((Sum.elim fs (Sum.elim fd fc)) ∘ q) := by
  rw [mixedArray_extend]
  exact extend_comp_equiv p q actual (mixedArrayEmbedding e d) h _ _

theorem map_coordinate_extend (e : A ↪ J) (F : J → V → W)
    (selected : A → V) (fixed : J → V) :
    (fun j => F j (Function.extend e selected fixed j)) =
      Function.extend e (fun a => F (e a) (selected a)) (fun j => F j (fixed j)) := by
  classical
  funext j
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a, rfl⟩ := hj
    rw [e.injective.extend_apply, e.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModularUnitGCD
noncomputable section
namespace OAI

section

namespace Erdos3

theorem zmod_gcd_unit_mul {N : ℕ} (u : (ZMod N)ˣ) (t : ZMod N) :
    Nat.gcd ((u : ZMod N) * t).val N = Nat.gcd t.val N := by
  rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.Coprime.gcd_mul_left_cancel t.val (ZMod.val_coe_unit_coprime u)

theorem zmod_gcd_mul_unit {N : ℕ} (t : ZMod N) (u : (ZMod N)ˣ) :
    Nat.gcd (t * (u : ZMod N)).val N = Nat.gcd t.val N := by
  rw [mul_comm]
  exact zmod_gcd_unit_mul u t

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ModularAffineSpatialGCD
noncomputable section
namespace OAI

section

namespace Erdos3

theorem nat_gcd_primePower_eq_pow_min_factorization {stride p : ℕ}
    (hstride : 0 < stride) (hp : p.Prime) (a : ℕ) :
    Nat.gcd stride (p ^ a) = p ^ min (stride.factorization p) a := by
  obtain ⟨b, hba, hb⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right stride (p ^ a))
  have hbs : p ^ b ∣ stride := by
    rw [← hb]
    exact Nat.gcd_dvd_left stride (p ^ a)
  have hbval : b ≤ stride.factorization p :=
    (hp.pow_dvd_iff_le_factorization hstride.ne').mp hbs
  apply Nat.dvd_antisymm
  · rw [hb]
    exact pow_dvd_pow p (le_min hbval hba)
  · exact Nat.dvd_gcd
      ((hp.pow_dvd_iff_le_factorization hstride.ne').mpr (min_le_left _ _))
      (pow_dvd_pow p (min_le_right _ _))

theorem zmod_natCast_gcd_primePower_eq_pow_min_factorization {stride p : ℕ}
    (hstride : 0 < stride) (hp : p.Prime) (a : ℕ) :
    Nat.gcd ((stride : ZMod (p ^ a)).val) (p ^ a) =
      p ^ min (stride.factorization p) a := by
  rw [ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
  exact nat_gcd_primePower_eq_pow_min_factorization hstride hp a

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastFiniteSpatialFamily
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators

variable {K Z : Type*} [Countable K] [MeasurableSpace K]
  [MeasurableSingletonClass K] [MeasurableSpace Z]
  (μ : Measure Z) [SFinite μ]

omit [Countable K] in

theorem forecastFiniteSpatialFamily_integrable
    (F : K → Z → ℂ) (s : Finset K)
    (hf : ∀ k ∈ s, Integrable (F k) μ)
    (hzero : ∀ k ∉ s, ∀ z, F k z = 0) :
    Integrable (fun p : K × Z => F p.1 p.2) (Measure.count.prod μ) := by
  classical
  have hi (k : K) : Integrable (fun j : K => if j = k then (1 : ℂ) else 0)
      Measure.count := by
    apply integrable_count_iff.mpr
    apply summable_of_ne_finset_zero (s := {k})
    intro j hj
    simp only [Finset.mem_singleton] at hj
    simp [hj]
  have hs := integrable_finsetSum s (fun k hk => (hi k).mul_prod (hf k hk))
  have heq : (fun p : K × Z => F p.1 p.2) =
      (fun p : K × Z => ∑ k ∈ s, (if p.1 = k then (1 : ℂ) else 0) * F k p.2) := by
    funext p
    by_cases hp : p.1 ∈ s
    · rw [Finset.sum_eq_single p.1]
      · simp
      · intro b hb hbp
        simp [Ne.symm hbp]
      · exact fun hn => (hn hp).elim
    · rw [hzero p.1 hp p.2]
      symm
      apply Finset.sum_eq_zero
      intro b hb
      have hpb : p.1 ≠ b := fun h => hp (h ▸ hb)
      simp [hpb]
  rw [heq]
  exact hs

theorem forecastFiniteSpatialFamily_sum_integral
    (F : K → Z → ℂ) (s : Finset K)
    (hf : ∀ k ∈ s, Integrable (F k) μ)
    (hzero : ∀ k ∉ s, ∀ z, F k z = 0) :
    (∑ k ∈ s, ∫ z, F k z ∂μ) =
      ∫ p : K × Z, F p.1 p.2 ∂(Measure.count.prod μ) := by
  classical
  have hi := forecastFiniteSpatialFamily_integrable μ F s hf hzero
  rw [integral_prod _ hi, integral_countable hi.integral_prod_left]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  symm
  apply tsum_eq_sum
  intro k hk
  simp [hzero k hk]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.WeightedFourierExtraction
noncomputable section
namespace OAI

section

namespace Erdos3

theorem summable_weighted_unit_coefficients {ι : Type*} (w : ι → ℝ) (c : ι → ℂ)
    (hw : Summable w) (hwpos : ∀ i, 0 ≤ w i) (hc : ∀ i, ‖c i‖ ≤ 1) :
    Summable (fun i => (w i : ℂ) * c i) := by
  apply hw.of_norm_bounded
  intro i
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwpos i)]
  exact mul_le_of_le_one_right (hwpos i) (hc i)

theorem exists_large_allowed_coefficient {ι : Type*} (w : ι → ℝ) (c : ι → ℂ)
    (allowed : ι → Prop) [DecidablePred allowed] (z : ι) {A δ τ : ℝ}
    (hw : Summable w) (hwpos : ∀ i, 0 ≤ w i) (hwz : w z = 1) (hcz : c z = 1)
    (hc : ∀ i, ‖c i‖ ≤ 1) (hδ : 0 ≤ δ) (hA : ∑' i, w i ≤ A)
    (htail : (∑' i, if allowed i then 0 else w i) ≤ τ)
    (hsmall : (∑' i, (w i : ℂ) * c i).re < 1 - δ * A - τ) :
    ∃ i, i ≠ z ∧ allowed i ∧ δ < ‖c i‖ := by
  classical
  by_contra! hnone
  let tail : ι → ℝ := fun i => if allowed i then 0 else w i
  have ht : Summable tail := by
    convert! hw.indicator {i | ¬ allowed i} using 1
    funext i
    simp only [tail, Set.indicator_apply, Set.mem_ofPred_eq, ite_not]
  have hsum := summable_weighted_unit_coefficients w c hw hwpos hc
  have hr : Summable (fun i => ((w i : ℂ) * c i).re) :=
    (Complex.hasSum_re hsum.hasSum).summable
  let f : ι → ℝ := fun i => ((w i : ℂ) * c i).re + δ * w i + tail i
  have hf : Summable f := (hr.add (hw.mul_left δ)).add ht
  have hnonneg (i : ι) : 0 ≤ f i := by
    have hre : -‖c i‖ ≤ (c i).re := (abs_le.mp (Complex.abs_re_le_norm (c i))).1
    by_cases hi : i = z
    · subst i
      simp only [f, hwz, hcz, Complex.ofReal_one, mul_one, Complex.one_re]
      have htz : 0 ≤ tail z := by simp only [tail]; split_ifs <;> positivity
      linarith
    · by_cases ha : allowed i
      · have hci := hnone i hi ha
        have he : 0 ≤ (c i).re + δ := by linarith
        have hm := mul_nonneg (hwpos i) he
        simpa only [f, tail, ha, ite_true, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, add_zero] using (by nlinarith : 0 ≤ w i * (c i).re + δ * w i)
      · have he : 0 ≤ (c i).re + 1 := by linarith [hc i]
        have hm := mul_nonneg (hwpos i) he
        have hd := mul_nonneg hδ (hwpos i)
        simp only [f, tail, ha, ite_false, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        nlinarith
  have hz : 1 ≤ f z := by
    have htz : 0 ≤ tail z := by simp only [tail]; split_ifs <;> positivity
    simp only [f, hwz, hcz, Complex.ofReal_one, mul_one, Complex.one_re]
    linarith
  have hone : 1 ≤ ∑' i, f i := hz.trans (hf.le_tsum z (fun i _ => hnonneg i))
  rw [show (∑' i, f i) = (∑' i, ((w i : ℂ) * c i).re) + δ * (∑' i, w i) + ∑' i, tail i by
    simp only [f, Summable.tsum_add (hr.add (hw.mul_left δ)) ht,
      Summable.tsum_add hr (hw.mul_left δ), tsum_mul_left]] at hone
  rw [← Complex.re_tsum hsum] at hone
  have hweight := mul_le_mul_of_nonneg_left hA hδ
  change (∑' i, tail i) ≤ τ at htail
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerIntervalReindex
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem sum_integerInterval_eq_range {M : Type*} [AddCommMonoid M]
    (f : ℤ → M) (u v : ℤ) :
    (∑ x ∈ Finset.Ico u v, f x) =
      ∑ n ∈ Finset.range (v - u).toNat, f (u + (n : ℤ)) := by
  symm
  apply Finset.sum_bij (fun (n : ℕ) _ => u + (n : ℤ))
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_Ico]
    omega
  · intro n hn m hm heq
    omega
  · intro x hx
    simp only [Finset.mem_Ico] at hx
    refine ⟨(x - u).toNat, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro n hn
    rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.WeylStepScales
noncomputable section
namespace OAI

section

namespace Erdos3

def weylNextBudget (k B K : ℕ) : ℕ :=
  2 * K + 32 * B ^ 2 + 128 * B ^ 2 * K +
    65536 * 2 ^ k * B ^ 4 * K ^ 3 +
    128 * (k + 1) * B ^ 2 * K ^ 2 + 98304 * 2 ^ k * B ^ 4 * K ^ 3

theorem weylNextBudget_bounds (k B K : ℕ) :
    2 * K ≤ weylNextBudget k B K ∧
    32 * B ^ 2 ≤ weylNextBudget k B K ∧
    128 * B ^ 2 * K ≤ weylNextBudget k B K ∧
    65536 * 2 ^ k * B ^ 4 * K ^ 3 ≤ weylNextBudget k B K ∧
    128 * (k + 1) * B ^ 2 * K ^ 2 ≤ weylNextBudget k B K ∧
    98304 * 2 ^ k * B ^ 4 * K ^ 3 ≤ weylNextBudget k B K := by
  unfold weylNextBudget
  omega

def weylBudget : ℕ → ℕ → ℕ
  | 0, B => B
  | j + 1, B => weylNextBudget (j + 1) B (weylBudget j (8 * B ^ 2))

theorem weylBudget_pos (j : ℕ) {B : ℕ} (hB : 0 < B) : 0 < weylBudget j B := by
  cases j with
  | zero => exact hB
  | succ j =>
    have hb : 0 < 32 * B ^ 2 := by positivity
    exact lt_of_lt_of_le hb (weylNextBudget_bounds _ _ _).2.1

end Erdos3

end

section

namespace Erdos3

open Polynomial
open scoped BigOperators

noncomputable def weylBudgetPolynomial : ℕ → Polynomial ℕ
  | 0 => X
  | j + 1 =>
    let R := (weylBudgetPolynomial j).comp (C 8 * X ^ 2)
    C 2 * R + C 32 * X ^ 2 + C 128 * X ^ 2 * R +
      C (65536 * 2 ^ (j + 1)) * X ^ 4 * R ^ 3 +
      C (128 * (j + 2)) * X ^ 2 * R ^ 2 + C (98304 * 2 ^ (j + 1)) * X ^ 4 * R ^ 3

theorem weylBudgetPolynomial_eval (j B : ℕ) :
    (weylBudgetPolynomial j).eval B = weylBudget j B := by
  induction j generalizing B with
  | zero => simp only [weylBudgetPolynomial, eval_X, weylBudget]
  | succ j ih =>
    simp only [weylBudgetPolynomial, eval_add, eval_mul, eval_pow, eval_C, eval_X,
      eval_comp, ih, weylBudget, weylNextBudget]

theorem natPolynomial_eval_le_one_mul_pow (P : Polynomial ℕ) {B : ℕ} (hB : 1 ≤ B) :
    P.eval B ≤ P.eval 1 * B ^ P.natDegree := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  simp only [one_pow, mul_one, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  exact Nat.mul_le_mul_left _ (pow_le_pow_right' hB (by simpa only [Finset.mem_range,
    Nat.lt_succ_iff] using hi))

theorem weylBudget_polynomial_bound (j : ℕ) :
    ∃ A d : ℕ, 0 < A ∧ 0 < d ∧ ∀ B : ℕ, 1 ≤ B → weylBudget j B ≤ A * B ^ d := by
  let P := weylBudgetPolynomial j
  refine ⟨P.eval 1, P.natDegree + 1, ?_, by omega, ?_⟩
  · change 0 < (weylBudgetPolynomial j).eval 1
    rw [weylBudgetPolynomial_eval]
    exact weylBudget_pos j (by decide)
  · intro B hB
    rw [← weylBudgetPolynomial_eval]
    exact (natPolynomial_eval_le_one_mul_pow P hB).trans
      (Nat.mul_le_mul_left _ (pow_le_pow_right' hB (by omega)))

end Erdos3

end

section

namespace Erdos3

def weylShiftDenom (B K : ℕ) : ℕ := 128 * B ^ 2 * K

noncomputable def weylShiftDensity (B K : ℕ) : ℝ := 1 / (32 * (B : ℝ) ^ 2 * K)

noncomputable def weylShiftError (k N K : ℕ) : ℝ := (2 : ℝ) ^ k * K / (N : ℝ) ^ k

theorem weylShiftDenom_pos {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    0 < weylShiftDenom B K := by unfold weylShiftDenom; positivity

theorem weylShiftDensity_pos {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    0 < weylShiftDensity B K := by unfold weylShiftDensity; positivity

theorem weylShiftDensity_le_one {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    weylShiftDensity B K ≤ 1 := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  unfold weylShiftDensity
  apply (div_le_one (by positivity : 0 < 32 * (B : ℝ) ^ 2 * K)).mpr
  have hsq : (1 : ℝ) ≤ (B : ℝ) ^ 2 := one_le_pow₀ hBR
  nlinarith only [mul_le_mul hsq hKR (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg (B : ℝ))]

theorem weylShiftDensity_mul_denom {B K : ℕ} (hB : 0 < B) (hK : 0 < K) :
    weylShiftDensity B K * weylShiftDenom B K = 4 := by
  unfold weylShiftDensity weylShiftDenom
  push_cast
  have hb : (B : ℝ) ≠ 0 := by positivity
  have hk : (K : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem weylShiftDensity_card_bound {N B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    (hN : 2 ≤ N) :
    (K : ℝ) * (weylShiftDensity B K * N) ≤ (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) / 8 := by
  have hb : (B : ℝ) ≠ 0 := by positivity
  have hk : (K : ℝ) ≠ 0 := by positivity
  have hn : (N : ℝ) ≤ 4 * (N / 2 : ℕ) := by exact_mod_cast (show N ≤ 4 * (N / 2) by omega)
  have hleft : (K : ℝ) * (weylShiftDensity B K * N) = (N : ℝ) / (32 * (B : ℝ) ^ 2) := by
    unfold weylShiftDensity
    field_simp
  have hright : (1 / (B : ℝ)) ^ 2 * (N / 2 : ℕ) / 8 =
      (4 * (N / 2 : ℕ) : ℝ) / (32 * (B : ℝ) ^ 2) := by field_simp; ring
  rw [hleft, hright]
  exact div_le_div_of_nonneg_right hn (by positivity)

theorem weylShiftError_small {k N B K : ℕ} (hk : 0 < k) (hB : 0 < B)
    (hK : 0 < K) (hN : 0 < N)
    (hlarge : 65536 * 2 ^ k * B ^ 4 * K ^ 3 ≤ N) :
    16 * ((weylShiftDenom B K : ℝ) * weylShiftError k N K) ≤ weylShiftDensity B K := by
  have hBR : (B : ℝ) ≠ 0 := by positivity
  have hKR : (K : ℝ) ≠ 0 := by positivity
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpower : (N : ℝ) ≤ (N : ℝ) ^ k := le_self_pow₀ hNR hk.ne'
  have hl : (65536 : ℝ) * 2 ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3 ≤ (N : ℝ) ^ k :=
    (by exact_mod_cast hlarge : (65536 : ℝ) * 2 ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3 ≤ N).trans hpower
  unfold weylShiftDensity
  apply (le_div_iff₀ (by positivity : 0 < 32 * (B : ℝ) ^ 2 * K)).mpr
  have hid : 16 * ((weylShiftDenom B K : ℝ) * weylShiftError k N K) *
      (32 * (B : ℝ) ^ 2 * K) =
      (65536 * (2 : ℝ) ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3) / (N : ℝ) ^ k := by
    unfold weylShiftDenom weylShiftError
    push_cast
    ring
  rw [hid]
  exact (div_le_one (by positivity : 0 < (N : ℝ) ^ k)).mpr hl

theorem weylShiftError_of_half_length {k N M K : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hhalf : N ≤ 2 * M) :
    (K : ℝ) / (M : ℝ) ^ k ≤ weylShiftError k N K := by
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : (N : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hhalf
  have hp := pow_le_pow_left₀ hNR.le hh k
  rw [mul_pow] at hp
  unfold weylShiftError
  apply (div_le_div_iff₀ (by positivity : 0 < (M : ℝ) ^ k) (by positivity : 0 < (N : ℝ) ^ k)).mpr
  have hm := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) K)
  nlinarith only [hm]

theorem weylShiftError_output (k N B K : ℕ) :
    24 * weylShiftDenom B K * weylShiftError k N K / (weylShiftDensity B K * N) =
      (98304 * (2 : ℝ) ^ k * (B : ℝ) ^ 4 * (K : ℝ) ^ 3) / (N : ℝ) ^ (k + 1) := by
  unfold weylShiftDenom weylShiftError weylShiftDensity
  push_cast
  rw [pow_succ]
  field_simp
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.TriangularCorrectionRows
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def triangularCorrectionSolutions {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) (B : ℝ) (q : ℕ) :
    Set ((Fin n → ℝ) × (Fin n → ℚ)) :=
  {sr | (∀ i, |sr.1 i| ≤ B) ∧
    (∀ i, ∃ z : ℤ, sr.2 i = (z : ℚ) / q) ∧
    ∀ i, c i = ∑ j, A i j * sr.1 j + (sr.2 i : ℝ)}

theorem triangularCorrectionSolutions_prefix {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : Fin (n + 1) → ℝ} {B : ℝ} {q : ℕ}
    {sr : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℚ)}
    (htri : ∀ i j, i < j → A i j = 0)
    (hsr : sr ∈ triangularCorrectionSolutions A c B q) :
    ((fun i : Fin n => sr.1 i.castSucc), (fun i : Fin n => sr.2 i.castSucc)) ∈
      triangularCorrectionSolutions (fun i j => A i.castSucc j.castSucc)
        (fun i => c i.castSucc) B q := by
  refine ⟨fun i => hsr.1 i.castSucc, fun i => hsr.2.1 i.castSucc, ?_⟩
  intro i
  have hi := hsr.2.2 i.castSucc
  rw [Fin.sum_univ_castSucc] at hi
  simpa only [htri i.castSucc (Fin.last n) i.castSucc_lt_last, zero_mul, add_zero]
    using hi

theorem triangularCorrectionSolutions_last_eq {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : Fin (n + 1) → ℝ} {B : ℝ} {q : ℕ}
    {sr : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℚ)}
    (hsr : sr ∈ triangularCorrectionSolutions A c B q)
    (hdiag : A (Fin.last n) (Fin.last n) ≠ 0) :
    sr.1 (Fin.last n) =
      (c (Fin.last n) - ∑ j : Fin n, A (Fin.last n) j.castSucc * sr.1 j.castSucc -
        (sr.2 (Fin.last n) : ℝ)) / A (Fin.last n) (Fin.last n) := by
  apply (eq_div_iff hdiag).2
  have hi := hsr.2.2 (Fin.last n)
  rw [Fin.sum_univ_castSucc] at hi
  linarith

theorem triangularCorrectionSolutions_last_window {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {c : Fin (n + 1) → ℝ} {B : ℝ} {q : ℕ}
    {sr : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℚ)}
    (hsr : sr ∈ triangularCorrectionSolutions A c B q)
    (_hB : 0 ≤ B) (hdiag : |A (Fin.last n) (Fin.last n)| ≤ 1) :
    |(sr.2 (Fin.last n) : ℝ) -
      (c (Fin.last n) - ∑ j : Fin n, A (Fin.last n) j.castSucc * sr.1 j.castSucc)| ≤ B := by
  have hi := hsr.2.2 (Fin.last n)
  rw [Fin.sum_univ_castSucc] at hi
  have heq : (sr.2 (Fin.last n) : ℝ) -
      (c (Fin.last n) - ∑ j : Fin n, A (Fin.last n) j.castSucc * sr.1 j.castSucc) =
      -(A (Fin.last n) (Fin.last n) * sr.1 (Fin.last n)) := by linarith
  rw [heq, abs_neg, abs_mul]
  calc
    _ ≤ 1 * |sr.1 (Fin.last n)| :=
      mul_le_mul_of_nonneg_right hdiag (abs_nonneg _)
    _ ≤ B := by simpa only [one_mul] using hsr.1 (Fin.last n)

theorem triangularCorrectionSolutions_slow_unique {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ} {B : ℝ} {q : ℕ}
    {sr tr : (Fin n → ℝ) × (Fin n → ℚ)}
    (htri : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0)
    (hsr : sr ∈ triangularCorrectionSolutions A c B q)
    (htr : tr ∈ triangularCorrectionSolutions A c B q)
    (hr : sr.2 = tr.2) : sr.1 = tr.1 := by
  induction n with
  | zero =>
      funext i
      exact Fin.elim0 i
  | succ n ih =>
      have hp : (fun i : Fin n => sr.1 i.castSucc) =
          (fun i : Fin n => tr.1 i.castSucc) := by
        apply ih (fun i j hij => htri i.castSucc j.castSucc hij)
          (fun i => hdiag i.castSucc)
          (triangularCorrectionSolutions_prefix htri hsr)
          (triangularCorrectionSolutions_prefix htri htr)
        exact congrArg (fun r => fun i : Fin n => r i.castSucc) hr
      funext i
      refine Fin.lastCases ?_ (fun j => congrFun hp j) i
      rw [triangularCorrectionSolutions_last_eq hsr (hdiag (Fin.last n)),
        triangularCorrectionSolutions_last_eq htr (hdiag (Fin.last n)), hr]
      have hsum : (∑ j : Fin n, A (Fin.last n) j.castSucc * sr.1 j.castSucc) =
          ∑ j : Fin n, A (Fin.last n) j.castSucc * tr.1 j.castSucc := by
        apply Finset.sum_congr rfl
        intro j _
        rw [congrFun hp j]
      rw [hsum]

theorem triangularCorrectionSolutions_eq_of_rational_eq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ} {B : ℝ} {q : ℕ}
    {sr tr : (Fin n → ℝ) × (Fin n → ℚ)}
    (htri : ∀ i j, i < j → A i j = 0)
    (hdiag : ∀ i, A i i ≠ 0)
    (hsr : sr ∈ triangularCorrectionSolutions A c B q)
    (htr : tr ∈ triangularCorrectionSolutions A c B q)
    (hr : sr.2 = tr.2) : sr = tr :=
  Prod.ext (triangularCorrectionSolutions_slow_unique htri hdiag hsr htr hr) hr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerGaussianGeometric
noncomputable section
namespace OAI

section

namespace Erdos3

theorem hasSum_geometric_natAbs {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℤ => r ^ n.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) := by
  have h := hasSum_geometric_of_lt_one hr hr1
  apply HasSum.of_nat_of_neg_add_one
  · simpa using h
  · convert! h.mul_left r using 1
    funext n
    have hn : (-((n : ℤ) + 1)).natAbs = n + 1 := by
      rw [Int.natAbs_neg, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
      rfl
    rw [hn, pow_succ, mul_comm]

theorem integer_geometric_sum_bound {t : ℝ} (ht : 0 < t) :
    (∑' n : ℤ, (Real.exp (-1 / t)) ^ n.natAbs) ≤ 1 + 2 * t := by
  let r := Real.exp (-1 / t)
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht)
  rw [(hasSum_geometric_natAbs hr.le hr1).tsum_eq]
  have hs : 0 < 1 - r := by linarith
  have he : r * Real.exp (1 / t) = 1 := by
    dsimp [r]
    rw [← Real.exp_add, show -1 / t + 1 / t = 0 by ring, Real.exp_zero]
  have hlin : t * r + r ≤ t := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / t)) (mul_pos ht hr).le
    have hl : t * r * (1 / t + 1) = t * r + r := by field_simp; ring
    have hu : t * r * Real.exp (1 / t) = t := by rw [mul_assoc, he, mul_one]
    rwa [hl, hu] at h
  have hid : (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) := by ring
  rw [hid]
  apply (div_le_iff₀ hs).mpr
  nlinarith

theorem integer_gaussian_le_geometric (n : ℤ) {t : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi / t * (n : ℝ) ^ 2) ≤ (Real.exp (-1 / t)) ^ n.natAbs := by
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hn : (n.natAbs : ℝ) ≤ (n.natAbs : ℝ) ^ 2 := by
    exact_mod_cast (show n.natAbs ≤ n.natAbs ^ 2 by simpa only [pow_two] using Nat.le_mul_self n.natAbs)
  have habs : (n.natAbs : ℝ) = |(n : ℝ)| := by simp
  rw [habs, sq_abs] at hn
  have hpi : |(n : ℝ)| ≤ Real.pi * (n : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ Real.pi - 1 by linarith [Real.pi_gt_three]) (sq_nonneg (n : ℝ))]
  have hmul := mul_le_mul_of_nonneg_right hpi (inv_nonneg.mpr ht.le)
  rw [habs]
  simp only [div_eq_mul_inv] at hmul ⊢
  nlinarith

theorem integer_gaussian_sum_bound {t : ℝ} (ht : 0 < t) (s : Finset ℤ) :
    (∑ n ∈ s, Real.exp (-Real.pi / t * (n : ℝ) ^ 2)) ≤ 1 + 2 * t := by
  have hr0 : 0 ≤ Real.exp (-1 / t) := (Real.exp_pos _).le
  have hr1 : Real.exp (-1 / t) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) ht)
  calc
    _ ≤ ∑ n ∈ s, (Real.exp (-1 / t)) ^ n.natAbs :=
      Finset.sum_le_sum fun n _ => integer_gaussian_le_geometric n ht
    _ ≤ ∑' n : ℤ, (Real.exp (-1 / t)) ^ n.natAbs :=
      (hasSum_geometric_natAbs hr0 hr1).summable.sum_le_tsum s (fun n _ => by positivity)
    _ ≤ _ := integer_geometric_sum_bound ht

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteProductMassBound
noncomputable section
namespace OAI

section

namespace Erdos3

theorem finite_product_mass_bound {ι κ : Type*} [Fintype ι]
    (f : κ → ℝ) (hf : ∀ x, 0 ≤ f x) {B : ℝ}
    (hB : ∀ s : Finset κ, ∑ x ∈ s, f x ≤ B) (s : Finset (ι → κ)) :
    (∑ z ∈ s, ∏ i, f (z i)) ≤ B ^ Fintype.card ι := by
  classical
  let T := s.biUnion (fun z => Finset.univ.image z)
  have hsub : s ⊆ Fintype.piFinset (fun _ : ι => T) := by
    intro z hz
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  calc
    _ ≤ ∑ z ∈ Fintype.piFinset (fun _ : ι => T), ∏ i, f (z i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => Finset.prod_nonneg fun i _ => hf (z i))
    _ = (∑ x ∈ T, f x) ^ Fintype.card ι := by
      rw [Finset.sum_prod_piFinset]
      simp only [Finset.prod_const, Finset.card_univ]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hf x) (hB T) _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteDescendingRankOrder
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_finite_descending_rank_equiv {I : Type*} [Fintype I]
    (rank : I → ℕ) :
    ∃ e : Fin (Fintype.card I) ≃ I, ∀ i j, i ≤ j → rank (e j) ≤ rank (e i) := by
  classical
  let key : I → OrderDual ℕ ×ₗ Fin (Fintype.card I) :=
    fun i => toLex (rank i, Fintype.equivFin I i)
  have hkey : Function.Injective key := by
    intro i j hij
    apply (Fintype.equivFin I).injective
    exact congrArg (fun z => (ofLex z).2) hij
  let _ : LinearOrder I := LinearOrder.lift' key hkey
  let e : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  refine ⟨e.toEquiv, ?_⟩
  intro i j hij
  have hle : key (e i) ≤ key (e j) := e.monotone hij
  exact Prod.Lex.monotone_fst _ _ hle

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MonomialSignedIndex
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_positive_monomial_index (Λ : Submodule ℤ E) (α : E) (k N : ℕ)
    (n : ℤ) (hn : n ≠ 0) (hnN : |n| ≤ (N : ℤ))
    (m : E) (hm : m ∈ Λ) {R : ℝ} (happrox : ‖(n : ℝ) ^ k • α - m‖ < R) :
    ∃ q : ℕ, 0 < q ∧ q ≤ N ∧ ∃ v ∈ Λ, ‖(q : ℝ) ^ k • α - v‖ < R := by
  by_cases hsign : 0 ≤ n
  · let q := n.toNat
    have hqZ : (q : ℤ) = n := Int.toNat_of_nonneg hsign
    have hqR : (q : ℝ) = (n : ℝ) := by exact_mod_cast hqZ
    refine ⟨q, by omega, ?_, m, hm, ?_⟩
    · rw [abs_of_nonneg hsign] at hnN
      omega
    · simpa only [hqR] using happrox
  · let q := (-n).toNat
    have hqZ : (q : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have hqR : (q : ℝ) = -(n : ℝ) := by exact_mod_cast hqZ
    have hv : (-1 : ℝ) ^ k • m ∈ Λ := by
      have h := Λ.smul_mem ((-1 : ℤ) ^ k) hm
      simpa only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow, Int.cast_neg, Int.cast_one] using h
    refine ⟨q, by omega, ?_, (-1 : ℝ) ^ k • m, hv, ?_⟩
    · rw [abs_of_neg (by omega)] at hnN
      omega
    · rw [hqR, neg_eq_neg_one_mul, mul_pow, mul_smul, ← smul_sub, norm_smul]
      simpa only [norm_pow, norm_neg, norm_one, one_pow, one_mul] using happrox

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPartitionBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem polynomial_partition_exponent_step (k p w d : ℕ) :
    (p * (d + 1) ^ (2 * k)) * ((k + 3) * w * (d + 1) ^ 2 + 1) ≤
      (p * ((k + 3) * w + 1)) * (d + 1) ^ (2 * (k + 1)) := by
  have hd : 1 ≤ (d + 1) ^ 2 := one_le_pow₀ (by omega)
  have hfactor : (k + 3) * w * (d + 1) ^ 2 + 1 ≤
      ((k + 3) * w + 1) * (d + 1) ^ 2 := by nlinarith
  have h := Nat.mul_le_mul_left (p * (d + 1) ^ (2 * k)) hfactor
  have hid : (p * (d + 1) ^ (2 * k)) * (((k + 3) * w + 1) * (d + 1) ^ 2) =
      (p * ((k + 3) * w + 1)) * (d + 1) ^ (2 * (k + 1)) := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    ring
  rwa [hid] at h

theorem polynomial_partition_error_step (k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {H T : ℕ} (hH : 0 < H) (hHT : H ≤ T) :
    L / T + (k : ℝ) * L / H ≤ ((k + 1 : ℕ) : ℝ) * L / H := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hHTR : (H : ℝ) ≤ T := by exact_mod_cast hHT
  have h := div_le_div_of_nonneg_left hL hHR hHTR
  calc
    _ ≤ L / H + (k : ℝ) * L / H := add_le_add h le_rfl
    _ = _ := by push_cast; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SchmidtIntervalBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_schmidt_shorter_interval {K : ℝ} (hK : 0 < K) (N : ℕ)
    (hN : 2 * K ≤ N) :
    ∃ H : ℕ, 0 < H ∧ K * H ≤ N ∧ (N : ℝ) ≤ 2 * K * H := by
  let H := ⌊(N : ℝ) / K⌋₊
  have hquot : 2 ≤ (N : ℝ) / K := (le_div_iff₀ hK).mpr (by nlinarith)
  have hH : 1 ≤ H := (Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith)
  have hupper : K * (H : ℝ) ≤ N := by
    have h := Nat.floor_le (show 0 ≤ (N : ℝ) / K by positivity)
    simpa only [mul_comm] using (le_div_iff₀ hK).mp h
  have hlower : (N : ℝ) < K * ((H : ℝ) + 1) := by
    exact (div_lt_iff₀ hK).mp (Nat.lt_floor_add_one ((N : ℝ) / K)) |>.trans_eq (by ring)
  refine ⟨H, by omega, hupper, ?_⟩
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  nlinarith

theorem schmidt_monomial_interval_budget (j : ℕ) {H N Q B S ε : ℝ}
    (hH : 0 ≤ H) (hN : 0 < N) (hQ : 0 ≤ Q) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hHQ : H * Q ≤ N) (hHBS : H * B * S ≤ ε * N) :
    H ^ (j + 1) * Q ^ j * (B / N ^ (j + 1)) * S ≤ ε := by
  have hp := pow_le_pow_left₀ (mul_nonneg hH hQ) hHQ j
  have hmul := mul_le_mul hp hHBS (by positivity : 0 ≤ H * B * S)
    (pow_nonneg hN.le j)
  have hid : H ^ (j + 1) * Q ^ j * (B / N ^ (j + 1)) * S =
      ((H * Q) ^ j * (H * B * S)) / N ^ (j + 1) := by
    rw [mul_pow, pow_succ H]
    ring
  rw [hid]
  apply (div_le_iff₀ (pow_pos hN _)).mpr
  calc
    _ ≤ N ^ j * (ε * N) := hmul
    _ = ε * N ^ (j + 1) := by rw [pow_succ]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteDifferenceStability
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped fwdDiff

theorem norm_fwdDiff_iter_le_local {V : Type*} [SeminormedAddCommGroup V]
    (f : ℕ → V) (n x : ℕ) {ε : ℝ}
    (h : ∀ k ≤ n, ‖f (x + k)‖ ≤ ε) : ‖(Δ_[1])^[n] f x‖ ≤ (2 : ℝ) ^ n * ε := by
  induction n generalizing x with
  | zero => simpa using h 0 (by omega)
  | succ n ih =>
    have hleft : ‖(Δ_[1])^[n] f (x + 1)‖ ≤ (2 : ℝ) ^ n * ε := by
      apply ih
      intro k hk
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (k + 1) (by omega)
    have hright : ‖(Δ_[1])^[n] f x‖ ≤ (2 : ℝ) ^ n * ε :=
      ih x (fun k hk => h k (by omega))
    rw [Function.iterate_succ_apply']
    change ‖(Δ_[1])^[n] f (x + 1) - (Δ_[1])^[n] f x‖ ≤ _
    exact (norm_sub_le _ _).trans (by rw [pow_succ]; linarith)

theorem fwdDiff_iter_sub {V : Type*} [AddCommGroup V]
    (f g : ℕ → V) (n x : ℕ) :
    (Δ_[1])^[n] (fun k => f k - g k) x = (Δ_[1])^[n] f x - (Δ_[1])^[n] g x := by
  simp only [fwdDiff_iter_eq_sum_shift, smul_sub, Finset.sum_sub_distrib]

theorem fwdDiff_iter_intCast (g : ℕ → ℤ) (n x : ℕ) :
    (Δ_[1])^[n] (fun k => (g k : ℝ)) x = ((Δ_[1])^[n] g x : ℤ) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Int.cast_sub]

theorem fwdDiff_iter_natCast (f : ℝ → ℝ) (n x : ℕ) :
    (Δ_[1])^[n] (fun k : ℕ => f k) x = (Δ_[(1 : ℝ)])^[n] f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, ih, Nat.cast_add, Nat.cast_one]

theorem integer_fwdDiff_eq_zero_of_close (g : ℕ → ℤ) (f : ℕ → ℝ) (n x : ℕ)
    {ε : ℝ} (hsmall : (2 : ℝ) ^ n * ε < 1)
    (happrox : ∀ k ≤ n, ‖(g (x + k) : ℝ) - f (x + k)‖ ≤ ε)
    (hf : (Δ_[1])^[n] f x = 0) : (Δ_[1])^[n] g x = 0 := by
  have hbound := norm_fwdDiff_iter_le_local (fun k => (g k : ℝ) - f k) n x happrox
  rw [fwdDiff_iter_sub, fwdDiff_iter_intCast, hf, sub_zero] at hbound
  have habs : |(((Δ_[1])^[n] g x : ℤ) : ℝ)| < 1 := by
    simpa only [Real.norm_eq_abs] using hbound.trans_lt hsmall
  have hleft : (-1 : ℤ) < (Δ_[1])^[n] g x := by exact_mod_cast (abs_lt.mp habs).1
  have hright : (Δ_[1])^[n] g x < (1 : ℤ) := by exact_mod_cast (abs_lt.mp habs).2
  omega

theorem integer_polynomial_lift_differences (P : Polynomial ℝ) (g : ℕ → ℤ)
    {s N : ℕ} {ε : ℝ} (hdegree : P.natDegree ≤ s)
    (hsmall : (2 : ℝ) ^ (s + 1) * ε < 1)
    (happrox : ∀ n < N, ‖(g n : ℝ) - P.eval (n : ℝ)‖ ≤ ε) :
    ∀ x, x + s + 1 < N → (Δ_[1])^[s + 1] g x = 0 := by
  intro x hx
  apply integer_fwdDiff_eq_zero_of_close g (fun n => P.eval n) (s + 1) x hsmall
  · intro k hk
    exact happrox (x + k) (by omega)
  · rw [fwdDiff_iter_natCast P.eval]
    have hzero := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) (by omega : P.natDegree < s + 1)
    exact congrFun hzero (x : ℝ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FiniteSupportedPolynomialSubstitution
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {V W R : Type*} [CommSemiring R]

noncomputable def polynomialOfFiniteCoefficientVector (S : Finset (V →₀ ℕ))
    (c : S → R) : MvPolynomial V R :=
  ∑ α : S, MvPolynomial.monomial α.val (c α)

theorem polynomialOfFiniteCoefficientVector_coeff (S : Finset (V →₀ ℕ))
    (c : S → R) (α : S) :
    (polynomialOfFiniteCoefficientVector S c).coeff α.val = c α := by
  classical
  rw [polynomialOfFiniteCoefficientVector, coeff_sum, Finset.sum_eq_single α]
  · simp
  · intro β _ hβα
    rw [coeff_monomial, ite_eq_right]
    exact fun h => hβα (Subtype.ext h)
  · simp

theorem polynomialOfFiniteCoefficientVector_coeff_eq_zero_of_not_mem
    (S : Finset (V →₀ ℕ)) (c : S → R) (β : V →₀ ℕ) (hβ : β ∉ S) :
    (polynomialOfFiniteCoefficientVector S c).coeff β = 0 := by
  classical
  rw [polynomialOfFiniteCoefficientVector, coeff_sum]
  apply Finset.sum_eq_zero
  intro α _
  rw [coeff_monomial, ite_eq_right]
  exact fun h => hβ (h ▸ α.property)

theorem polynomialOfFiniteCoefficientVector_support_subset (S : Finset (V →₀ ℕ))
    (c : S → R) : (polynomialOfFiniteCoefficientVector S c).support ⊆ S := by
  classical
  intro β hβ
  by_contra hout
  exact (MvPolynomial.mem_support_iff.mp hβ)
    (polynomialOfFiniteCoefficientVector_coeff_eq_zero_of_not_mem S c β hout)

theorem polynomialOfFiniteCoefficientVector_reconstruct (S : Finset (V →₀ ℕ))
    (P : MvPolynomial V R) (hP : P.support ⊆ S) :
    polynomialOfFiniteCoefficientVector S (fun exponent => P.coeff exponent.val) = P := by
  classical
  ext β
  by_cases hβ : β ∈ S
  · exact polynomialOfFiniteCoefficientVector_coeff S _ ⟨β, hβ⟩
  · rw [polynomialOfFiniteCoefficientVector_coeff_eq_zero_of_not_mem S _ β hβ]
    exact (MvPolynomial.notMem_support_iff.mp (fun h => hβ (hP h))).symm

theorem polynomialOfFiniteCoefficientVector_aeval_coeff (S : Finset (V →₀ ℕ))
    (c : S → R) (f : V → MvPolynomial W R) (β : W →₀ ℕ) :
    (MvPolynomial.aeval f (polynomialOfFiniteCoefficientVector S c)).coeff β =
      ∑ α : S, (MvPolynomial.aeval f (MvPolynomial.monomial α.val 1)).coeff β * c α := by
  classical
  rw [polynomialOfFiniteCoefficientVector, map_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro α _
  simp only [aeval_monomial, MvPolynomial.algebraMap_eq, map_one, one_mul, coeff_C_mul]
  exact mul_comm _ _

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem coeff_aeval_of_support_subset {V W R : Type*} [CommSemiring R]
    (S : Finset (V →₀ ℕ)) (P : MvPolynomial V R) (hP : P.support ⊆ S)
    (f : V → MvPolynomial W R) (β : W →₀ ℕ) :
    (MvPolynomial.aeval f P).coeff β =
      ∑ α : S, (MvPolynomial.aeval f (MvPolynomial.monomial α.val 1)).coeff β *
        P.coeff α.val := by
  calc
    _ = (MvPolynomial.aeval f
        (polynomialOfFiniteCoefficientVector S (fun exponent => P.coeff exponent.val))).coeff β :=
      congrArg (fun polynomial => (MvPolynomial.aeval f polynomial).coeff β)
        (polynomialOfFiniteCoefficientVector_reconstruct S P hP).symm
    _ = _ := polynomialOfFiniteCoefficientVector_aeval_coeff S
      (fun exponent => P.coeff exponent.val) f β

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteLowLevelSeries
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem low_level_series_bound {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (r : ℕ) :
    (∑ j ∈ Finset.range r, u ^ (j + 1)) ≤ 2 * u := by
  have hs (n : ℕ) : (∑ j ∈ Finset.range n, u ^ j) ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [geom_sum_succ]
        nlinarith [mul_le_mul_of_nonneg_left ih hu0]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul]
  nlinarith [mul_le_mul_of_nonneg_right (hs r) hu0]

end Erdos3

end

end OAI
end

