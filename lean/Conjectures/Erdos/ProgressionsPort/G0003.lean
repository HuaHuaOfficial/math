import Mathlib

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.PowerSubgroup
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G : Type*} [Group G]

def powerSubgroup (G : Type*) [Group G] (m : ℕ) : Subgroup G :=
  Subgroup.closure (Set.range (fun g : G => g ^ m))

theorem pow_mem_powerSubgroup (g : G) (m : ℕ) : g ^ m ∈ powerSubgroup G m :=
  Subgroup.subset_closure ⟨g, rfl⟩

theorem powerSubgroup_map_le (f : G →* G) (m : ℕ) :
    (powerSubgroup G m).map f ≤ powerSubgroup G m := by
  rw [Subgroup.map_le_iff_le_comap]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨g, rfl⟩
  change f (g ^ m) ∈ powerSubgroup G m
  rw [map_pow]
  exact pow_mem_powerSubgroup _ _

instance powerSubgroup_characteristic (m : ℕ) : (powerSubgroup G m).Characteristic :=
  Subgroup.characteristic_iff_map_le.mpr (fun f => powerSubgroup_map_le f.toMonoidHom m)

def subgroupPowerCover (Γ : Subgroup G) (m : ℕ) : Subgroup G :=
  (powerSubgroup Γ m).map Γ.subtype

theorem subgroupPowerCover_le (Γ : Subgroup G) (m : ℕ) : subgroupPowerCover Γ m ≤ Γ := by
  rintro _ ⟨g, _, rfl⟩
  exact g.property

theorem pow_mem_subgroupPowerCover (Γ : Subgroup G) {g : G} (hg : g ∈ Γ) (m : ℕ) :
    g ^ m ∈ subgroupPowerCover Γ m :=
  Subgroup.mem_map.mpr ⟨(⟨g, hg⟩ : Γ) ^ m, pow_mem_powerSubgroup _ _, rfl⟩

theorem subgroupPowerCover_le_iff (Γ Λ : Subgroup G) (m : ℕ) :
    subgroupPowerCover Γ m ≤ Λ ↔ ∀ g ∈ Γ, g ^ m ∈ Λ := by
  constructor
  · intro h g hg
    exact h (pow_mem_subgroupPowerCover Γ hg m)
  · intro h
    apply Subgroup.map_le_iff_le_comap.mpr
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g, rfl⟩
    exact h g g.property

theorem subgroupPowerCover_subgroupOf (Γ : Subgroup G) (m : ℕ) :
    (subgroupPowerCover Γ m).subgroupOf Γ = powerSubgroup Γ m := by
  change ((powerSubgroup Γ m).map Γ.subtype).comap Γ.subtype = _
  exact Subgroup.comap_map_eq_self_of_injective (f := Γ.subtype) Subtype.val_injective _

instance subgroupPowerCover_characteristic (Γ : Subgroup G) (m : ℕ) :
    ((subgroupPowerCover Γ m).subgroupOf Γ).Characteristic := by
  rw [subgroupPowerCover_subgroupOf]
  infer_instance

instance subgroupPowerCover_normal (Γ : Subgroup G) (m : ℕ) :
    ((subgroupPowerCover Γ m).subgroupOf Γ).Normal := inferInstance

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RescaledLieBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]

noncomputable def inverseScaledBasis (e : Basis ι ℝ L) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) : Basis ι ℝ L :=
  e.unitsSMul (fun i => (Units.mk0 (d i) (hd i).ne')⁻¹)

theorem inverseScaledBasis_apply (e : Basis ι ℝ L) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (i : ι) :
    inverseScaledBasis e d hd i = (d i)⁻¹ • e i := by
  simp only [inverseScaledBasis, Basis.unitsSMul_apply, Units.smul_def,
    Units.val_inv_eq_inv_val, Units.val_mk0]

theorem inverseScaledBasis_repr (e : Basis ι ℝ L) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i) (x : L) (i : ι) :
    (inverseScaledBasis e d hd).repr x i = d i * e.repr x i := by
  simp only [inverseScaledBasis, Basis.repr_unitsSMul, inv_inv,
    Units.smul_def, Units.val_mk0, smul_eq_mul]

theorem inverseScaledBasis_bracket (e : Basis ι ℝ L) (d : ι → ℝ)
    (hd : ∀ i, 0 < d i)
    (hcompat : ∀ i j k, e.repr ⁅e i, e j⁆ k ≠ 0 → d k = d i * d j)
    (i j k : ι) :
    (inverseScaledBasis e d hd).repr
      ⁅inverseScaledBasis e d hd i, inverseScaledBasis e d hd j⁆ k =
        e.repr ⁅e i, e j⁆ k := by
  rw [inverseScaledBasis_repr, inverseScaledBasis_apply, inverseScaledBasis_apply]
  simp only [smul_lie, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : e.repr ⁅e i, e j⁆ k = 0
  · simp only [h, mul_zero]
  · rw [hcompat i j k h]
    field_simp [(hd i).ne', (hd j).ne']

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FourBalancedRelations
noncomputable section
namespace OAI

section

namespace Erdos3

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def fourAlternatingMap : (Fin 4 → V) →ₗ[R] V :=
  (LinearMap.proj 0 : (Fin 4 → V) →ₗ[R] V) + LinearMap.proj 1 - LinearMap.proj 2 - LinearMap.proj 3

theorem fourAlternatingMap_apply (v : Fin 4 → V) :
    fourAlternatingMap (R := R) v = v 0 + v 1 - v 2 - v 3 := rfl

def fourCommonModulo (C D : Submodule R V) : Submodule R (Fin 4 → V) :=
  Submodule.pi Set.univ (fun _ => C) ⊓
    ⨅ k : Fin 4, D.comap ((LinearMap.proj k : (Fin 4 → V) →ₗ[R] V) - LinearMap.proj 0)

theorem mem_fourCommonModulo (C D : Submodule R V) (v : Fin 4 → V) :
    v ∈ fourCommonModulo C D ↔ (∀ k, v k ∈ C) ∧ ∀ k, v k - v 0 ∈ D := by
  simp [fourCommonModulo, Submodule.mem_pi]

def fourBalancedDependent (D : Submodule R V) : Submodule R (Fin 4 → V) :=
  Submodule.pi Set.univ (fun _ => D) ⊓ LinearMap.ker (fourAlternatingMap (R := R))

theorem mem_fourBalancedDependent (D : Submodule R V) (v : Fin 4 → V) :
    v ∈ fourBalancedDependent D ↔ (∀ k, v k ∈ D) ∧ v 0 + v 1 - v 2 - v 3 = 0 := by
  simp [fourBalancedDependent, Submodule.mem_pi, fourAlternatingMap_apply]

theorem fourBalancedDependent_le_common (C D : Submodule R V) (hDC : D ≤ C) :
    fourBalancedDependent D ≤ fourCommonModulo C D := by
  intro v hv
  obtain ⟨hv, _⟩ := (mem_fourBalancedDependent D v).mp hv
  exact (mem_fourCommonModulo C D v).mpr
    ⟨fun k => hDC (hv k), fun k => D.sub_mem (hv k) (hv 0)⟩

def fourRefinedRelation (C D : Submodule R V) (K : Submodule R (Fin 4 → V)) :
    Submodule R (Fin 4 → V) :=
  (K ⊓ fourCommonModulo C D) ⊔ fourBalancedDependent D

theorem fourRefinedRelation_le_common (C D : Submodule R V) (hDC : D ≤ C)
    (K : Submodule R (Fin 4 → V)) : fourRefinedRelation C D K ≤ fourCommonModulo C D :=
  sup_le inf_le_right (fourBalancedDependent_le_common C D hDC)

theorem fourBalancedDependent_le_refined (C D : Submodule R V)
    (K : Submodule R (Fin 4 → V)) : fourBalancedDependent D ≤ fourRefinedRelation C D K :=
  le_sup_right

def fourPetalSpace (D : Submodule R V) (K : Submodule R (Fin 4 → V)) : Submodule R V :=
  D ⊓ K.comap (LinearMap.single R (fun _ : Fin 4 => V) 0)

theorem mem_fourPetalSpace (D : Submodule R V) (K : Submodule R (Fin 4 → V)) (v : V) :
    v ∈ fourPetalSpace D K ↔ v ∈ D ∧ LinearMap.single R (fun _ : Fin 4 => V) 0 v ∈ K := Iff.rfl

theorem fourPetalSpace_le_first (D : Submodule R V) (K : Submodule R (Fin 4 → V)) :
    fourPetalSpace D K ≤ K.map (LinearMap.proj 0) := by
  intro v hv
  exact ⟨LinearMap.single R (fun _ : Fin 4 => V) 0 v, hv.2, by simp [LinearMap.single_apply]⟩

theorem fourAlternatingMap_mem_dependent (C D : Submodule R V) (v : Fin 4 → V)
    (hv : v ∈ fourCommonModulo C D) : fourAlternatingMap (R := R) v ∈ D := by
  have h := (mem_fourCommonModulo C D v).mp hv
  have heq : fourAlternatingMap (R := R) v = (v 1 - v 0) - (v 2 - v 0) - (v 3 - v 0) := by
    rw [fourAlternatingMap_apply]
    abel
  rw [heq]
  exact D.sub_mem (D.sub_mem (h.2 1) (h.2 2)) (h.2 3)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MultilinearCoordinateExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem multilinear_coordinate_expansion {H I R : Type*} [Fintype H] [Fintype I]
    [DecidableEq H] [DecidableEq I] [CommRing R]
    (F : MultilinearMap (RingHom.id R) (fun _ : H => I → R) R) (u : H → I → R) :
    F u = ∑ j : H → I, F (fun i => Pi.single (j i) (1 : R)) * ∏ i, u i (j i) := by
  have hu : u = fun h => ∑ i, u h i • Pi.single i (1 : R) := by
    funext h i
    simp [Pi.single_apply]
  calc
    F u = F (fun h => ∑ i, u h i • Pi.single i (1 : R)) := congrArg F hu
    _ = ∑ j : H → I, F (fun h => u h (j h) • Pi.single (j h) (1 : R)) :=
      F.map_sum (fun h i => u h i • Pi.single i (1 : R))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [F.map_smul_univ, smul_eq_mul, mul_comm]
      rfl

theorem multilinear_diagonal_expansion {H I R : Type*} [Fintype H] [Fintype I]
    [DecidableEq H] [DecidableEq I] [CommRing R]
    (F : MultilinearMap (RingHom.id R) (fun _ : H => I → R) R) (w : I → R) :
    F (fun _ => w) = ∑ j : H → I, F (fun i => Pi.single (j i) (1 : R)) * ∏ i, w (j i) :=
  multilinear_coordinate_expansion F (fun _ => w)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SubmoduleSupRestriction
noncomputable section
namespace OAI

section

namespace Erdos3

theorem submodule_comap_iSup_of_le_range {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {I : Sort*} (f : M →ₗ[R] N) (hf : Function.Injective f)
    (P : I → Submodule R N) (hP : ∀ i, P i ≤ LinearMap.range f) :
    (⨆ i, P i).comap f = ⨆ i, (P i).comap f := by
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_comap_eq_of_le (iSup_le hP), Submodule.map_iSup]
  exact iSup_congr (fun i => (Submodule.map_comap_eq_of_le (hP i)).symm)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexNormalizationError
noncomputable section
namespace OAI

section

namespace Erdos3

theorem complex_normalization_error {M F : ℂ} {Z E ε D : ℝ}
    (hZ : 1 / 2 ≤ Z) (herror : ‖M - F‖ ≤ E)
    (hmass : |Z - 1| ≤ ε) (hcap : ‖F‖ ≤ D) :
    ‖M / (Z : ℂ) - F‖ ≤ 2 * E + 2 * D * ε := by
  have hZpos : 0 < Z := by linarith
  have hZc : (Z : ℂ) ≠ 0 := by exact_mod_cast hZpos.ne'
  have hE : 0 ≤ E := (norm_nonneg _).trans herror
  have hε : 0 ≤ ε := (abs_nonneg _).trans hmass
  have hD : 0 ≤ D := (norm_nonneg _).trans hcap
  have he : M / (Z : ℂ) - F = ((M - F) + F * (1 - (Z : ℂ))) / (Z : ℂ) := by
    field_simp
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_of_nonneg hZpos.le]
  have hz : ‖1 - (Z : ℂ)‖ ≤ ε := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simpa only [abs_sub_comm] using hmass
  have hn : ‖(M - F) + F * (1 - (Z : ℂ))‖ ≤ E + D * ε :=
    (norm_add_le _ _).trans (add_le_add herror (by
      rw [norm_mul]
      exact mul_le_mul hcap hz (norm_nonneg _) hD))
  calc
    _ ≤ (E + D * ε) / Z := div_le_div_of_nonneg_right hn hZpos.le
    _ ≤ 2 * E + 2 * D * ε := (div_le_iff₀ hZpos).mpr (by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * Z - 1) (by positivity : 0 ≤ E + D * ε)])

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SimultaneousDirichlet
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def fractionalPartBin (Q : ℕ) (hQ : 0 < Q) (x : ℝ) : Fin Q :=
  ⟨⌊(Q : ℝ) * Int.fract x⌋₊, by
    apply (Nat.floor_lt' hQ.ne').mpr
    have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one x) hQR⟩

theorem fractionalPartBin_eq_error {Q : ℕ} (hQ : 0 < Q) {x y : ℝ}
    (heq : fractionalPartBin Q hQ x = fractionalPartBin Q hQ y) :
    |Int.fract x - Int.fract y| < 1 / (Q : ℝ) := by
  have hfloor : ⌊(Q : ℝ) * Int.fract x⌋₊ = ⌊(Q : ℝ) * Int.fract y⌋₊ :=
    congrArg Fin.val heq
  have hxlo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg x))
  have hylo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) (Int.fract_nonneg y))
  have hxhi := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract x)
  have hyhi := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract y)
  rw [hfloor] at hxlo hxhi
  have habs : |(Q : ℝ) * (Int.fract x - Int.fract y)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [abs_mul, abs_of_pos hQR] at habs
  apply (lt_div_iff₀ hQR).mpr
  simpa only [mul_comm] using habs

theorem simultaneous_dirichlet {ι : Type*} [Fintype ι]
    (alpha : ι → ℝ) (Q : ℕ) (hQ : 0 < Q) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ Fintype.card ι ∧
      ∃ m : ι → ℤ, ∀ i, |(q : ℝ) * alpha i - m i| ≤ 1 / (Q : ℝ) := by
  classical
  let code : Fin (Q ^ Fintype.card ι + 1) → (ι → Fin Q) :=
    fun n i => fractionalPartBin Q hQ ((n.val : ℝ) * alpha i)
  have hcard : Fintype.card (ι → Fin Q) < Fintype.card (Fin (Q ^ Fintype.card ι + 1)) := by
    simp
  obtain ⟨x, y, hxy, hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt code hcard
  have hordered : ∃ x y : Fin (Q ^ Fintype.card ι + 1), x < y ∧ code x = code y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, hcode⟩
    · exact ⟨y, x, h, hcode.symm⟩
  obtain ⟨x, y, hxy, hcode⟩ := hordered
  let q := y.val - x.val
  refine ⟨q, Nat.sub_pos_of_lt hxy, ?_,
    (fun i => ⌊(y.val : ℝ) * alpha i⌋ - ⌊(x.val : ℝ) * alpha i⌋), ?_⟩
  · exact (Nat.sub_le _ _).trans (Nat.le_of_lt_succ y.isLt)
  · intro i
    have herr := fractionalPartBin_eq_error hQ (congrFun hcode i)
    have hidentity : (q : ℝ) * alpha i -
        ((⌊(y.val : ℝ) * alpha i⌋ - ⌊(x.val : ℝ) * alpha i⌋ : ℤ) : ℝ) =
        Int.fract ((y.val : ℝ) * alpha i) - Int.fract ((x.val : ℝ) * alpha i) := by
      dsimp [q]
      rw [Nat.cast_sub hxy.le, Int.cast_sub]
      simp only [Int.fract]
      ring
    rw [hidentity, abs_sub_comm]
    exact herr.le

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ReconstructionConstantBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem ambientReconstructionConstant_le_exp (L K B T ε : ℝ≥0) (r : ℝ) (hr : 1 ≤ r)
    (hL : (L : ℝ) ≤ Real.exp r) (hK : (K : ℝ) ≤ Real.exp r)
    (hB : (B : ℝ) ≤ Real.exp r) (hT : (T : ℝ) ≤ Real.exp r)
    (hε : (ε : ℝ)⁻¹ ≤ Real.exp r) :
    ((2 * max (L * (2 * K)) (2 * B / (min T⁻¹ ε / 2)) : ℝ≥0) : ℝ) ≤ Real.exp (5 * r) := by
  have h2 : (2 : ℝ) ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
  let m := min T⁻¹ ε
  have hm : (m : ℝ)⁻¹ ≤ Real.exp r := by
    by_cases h : T⁻¹ ≤ ε
    · simp only [m, min_eq_left h, NNReal.coe_inv, inv_inv]
      exact hT
    · simp only [m, min_eq_right (le_of_not_ge h)]
      exact hε
  have hfirst : (L : ℝ) * (2 * K) ≤ Real.exp (4 * r) := by
    calc
      _ ≤ Real.exp r * (Real.exp r * Real.exp r) := by gcongr
      _ = Real.exp (3 * r) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hsecond : 2 * (B : ℝ) / ((m : ℝ) / 2) ≤ Real.exp (4 * r) := by
    calc
      _ = 2 * 2 * (B : ℝ) * (m : ℝ)⁻¹ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
      _ ≤ Real.exp r * Real.exp r * Real.exp r * Real.exp r := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  change 2 * max ((L : ℝ) * (2 * K)) (2 * (B : ℝ) / ((m : ℝ) / 2)) ≤ _
  calc
    _ ≤ Real.exp r * Real.exp (4 * r) := mul_le_mul h2 (max_le hfirst hsecond) (by positivity) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem generalReconstructionConstant_le_exp (L B A N T D Q X Y ε : ℝ≥0) (r : ℝ) (hr : 1 ≤ r)
    (hL : (L : ℝ) ≤ Real.exp r) (hB : (B : ℝ) ≤ Real.exp r)
    (hA : (A : ℝ) ≤ Real.exp r) (hN : (N : ℝ) ≤ Real.exp r)
    (hT : (T : ℝ) ≤ Real.exp r) (hD : (D : ℝ) ≤ Real.exp r)
    (hQ : (Q : ℝ) ≤ Real.exp r) (hX : (X : ℝ) ≤ Real.exp r)
    (hY : (Y : ℝ) ≤ Real.exp r)
    (hε : (ε : ℝ)⁻¹ = (T : ℝ) * Y + D * Q * X * T * Y + 1) :
    ((2 * max (L * (2 * (A * N * T))) (2 * B / (min T⁻¹ ε / 2)) : ℝ≥0) : ℝ) ≤
      Real.exp (40 * r) := by
  have h15 : 1 ≤ Real.exp (5 * r) := Real.one_le_exp (by linarith)
  have hTY : (T : ℝ) * Y ≤ Real.exp (5 * r) := by
    calc
      _ ≤ Real.exp r * Real.exp r := by gcongr
      _ = Real.exp (2 * r) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hprod : (D : ℝ) * Q * X * T * Y ≤ Real.exp (5 * r) := by
    calc
      _ ≤ Real.exp r * Real.exp r * Real.exp r * Real.exp r * Real.exp r := by gcongr
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  have heps : (ε : ℝ)⁻¹ ≤ Real.exp (8 * r) := by
    rw [hε]
    calc
      _ ≤ 3 * Real.exp (5 * r) := by linarith
      _ ≤ Real.exp (3 * r) * Real.exp (5 * r) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        linarith [Real.add_one_le_exp (3 * r)]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hK : ((A * N * T : ℝ≥0) : ℝ) ≤ Real.exp (8 * r) := by
    calc
      _ ≤ Real.exp r * Real.exp r * Real.exp r := by simp only [NNReal.coe_mul]; gcongr
      _ = Real.exp (3 * r) := by simp only [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hshift : Real.exp r ≤ Real.exp (8 * r) := Real.exp_le_exp.mpr (by linarith)
  have h := ambientReconstructionConstant_le_exp L (A * N * T) B T ε (8 * r)
    (by linarith) (hL.trans hshift) hK (hB.trans hshift) (hT.trans hshift) heps
  convert h using 1
  congr 1
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialDerivationIntertwine
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ τ R : Type*} [CommRing R]

theorem polynomialDerivation_intertwine_of_X
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial τ R)
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (E : Derivation R (MvPolynomial τ R) (MvPolynomial τ R))
    (hX : ∀ i, φ (D (X i)) = E (φ (X i))) (P : MvPolynomial σ R) :
    φ (D P) = E (φ P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
      have hC : φ (C c) = C c := φ.commutes c
      simp only [hC, MvPolynomial.derivation_C, map_zero]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hX, hP]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteImageCover
noncomputable section
namespace OAI

section

namespace Erdos3

theorem finite_cover_inside_image {X Y I : Type*} [Nonempty X] [PseudoMetricSpace Y]
    (f : X → Y) (c : I → Y) {δ : ℝ} (hcover : ∀ x, ∃ i, dist (f x) (c i) ≤ δ) :
    ∃ a : I → X, ∀ x, ∃ i, dist (f x) (f (a i)) ≤ 2 * δ := by
  classical
  let a : I → X := fun i => if h : ∃ x, dist (f x) (c i) ≤ δ then Classical.choose h
    else Classical.ofNonempty
  have ha (i : I) (h : ∃ x, dist (f x) (c i) ≤ δ) : dist (f (a i)) (c i) ≤ δ := by
    simpa only [a, dite_eq_left h] using Classical.choose_spec h
  refine ⟨a, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  refine ⟨i, (dist_triangle (f x) (c i) (f (a i))).trans ?_⟩
  rw [dist_comm (c i)]
  linarith [ha i ⟨x, hi⟩]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerLiftOffset
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integer_lift_offset_eq {d m : ℕ} (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ)
    (x x' : Fin d → ℝ) (k k' : Fin d → ℤ) (β β' : Fin m → ℤ) {K r : ℝ}
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hr : 0 ≤ r) (hgap : 2 * K * r + 1 / 2 < 1)
    (hx : ∀ j, |x j - (k j : ℝ) - a j| ≤ r)
    (hx' : ∀ j, |x' j - (k' j : ℝ) - a j| ≤ r)
    (hβ : ∀ i, |(∑ j, (M i j : ℝ) * x j) - β i| ≤ 1 / 4)
    (hβ' : ∀ i, |(∑ j, (M i j : ℝ) * x' j) - β' i| ≤ 1 / 4) :
    (fun i => β i - ∑ j, M i j * k j) = fun i => β' i - ∑ j, M i j * k' j := by
  funext i
  have herr (j : Fin d) :
      |(x j - (k j : ℝ) - a j) - (x' j - (k' j : ℝ) - a j)| ≤ 2 * r :=
    (abs_sub _ _).trans (by linarith [hx j, hx' j])
  have hsum : |∑ j, (M i j : ℝ) *
      ((x j - (k j : ℝ) - a j) - (x' j - (k' j : ℝ) - a j))| ≤ K * (2 * r) := by
    calc
      _ ≤ ∑ j, |(M i j : ℝ) *
          ((x j - (k j : ℝ) - a j) - (x' j - (k' j : ℝ) - a j))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(M i j : ℝ)| * (2 * r) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (herr j) (abs_nonneg _)
      _ = (∑ j, |(M i j : ℝ)|) * (2 * r) := (Finset.sum_mul _ _ _).symm
      _ ≤ K * (2 * r) := mul_le_mul_of_nonneg_right (hM i) (by positivity)
  have hlifts : |((∑ j, (M i j : ℝ) * x j) - β i) -
      ((∑ j, (M i j : ℝ) * x' j) - β' i)| ≤ 1 / 2 :=
    (abs_sub _ _).trans (by linarith [hβ i, hβ' i])
  have hid : (((β i - ∑ j, M i j * k j) - (β' i - ∑ j, M i j * k' j) : ℤ) : ℝ) =
      (∑ j, (M i j : ℝ) *
        ((x j - (k j : ℝ) - a j) - (x' j - (k' j : ℝ) - a j))) -
      (((∑ j, (M i j : ℝ) * x j) - β i) - ((∑ j, (M i j : ℝ) * x' j) - β' i)) := by
    push_cast
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hbound := (abs_sub _ _).trans (add_le_add hsum hlifts)
  rw [← hid] at hbound
  have habs : |(((β i - ∑ j, M i j * k j) - (β' i - ∑ j, M i j * k' j) : ℤ) : ℝ)| < 1 :=
    hbound.trans_lt (by nlinarith [hgap])
  have hlo : (-1 : ℤ) < (β i - ∑ j, M i j * k j) - (β' i - ∑ j, M i j * k' j) := by
    exact_mod_cast (abs_lt.mp habs).1
  have hhi : (β i - ∑ j, M i j * k j) - (β' i - ∑ j, M i j * k' j) < (1 : ℤ) := by
    exact_mod_cast (abs_lt.mp habs).2
  omega

theorem exists_integer_lift_offset {Ω : Type*} {d m : ℕ} (S : Set Ω)
    (M : Fin m → Fin d → ℤ) (a : Fin d → ℝ) (x : Ω → Fin d → ℝ)
    (k : Ω → Fin d → ℤ) (β : Ω → Fin m → ℤ) {K r : ℝ}
    (hM : ∀ i, (∑ j, |(M i j : ℝ)|) ≤ K) (hr : 0 ≤ r) (hgap : 2 * K * r + 1 / 2 < 1)
    (hx : ∀ u ∈ S, ∀ j, |x u j - (k u j : ℝ) - a j| ≤ r)
    (hβ : ∀ u ∈ S, ∀ i, |(∑ j, (M i j : ℝ) * x u j) - β u i| ≤ 1 / 4) :
    ∃ c : Fin m → ℤ, ∀ u ∈ S, β u = fun i => c i + ∑ j, M i j * k u j := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨v, hv⟩ := hS
    refine ⟨fun i => β v i - ∑ j, M i j * k v j, ?_⟩
    intro u hu
    have heq := integer_lift_offset_eq M a (x u) (x v) (k u) (k v) (β u) (β v)
      hM hr hgap (hx u hu) (hx v hv) (hβ u hu) (hβ v hv)
    funext i
    have hi := congrFun heq i
    dsimp only at hi ⊢
    omega
  · exact ⟨0, fun u hu => (hS ⟨u, hu⟩).elim⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PositivePartitionScore
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_weighted_partition_score {Ω ι : Type*} [Fintype Ω] [Fintype ι] [Nonempty ι]
    (a : Ω → ℝ) (w : ι → Ω → ℝ) (hsum : ∀ x, ∑ i, w i x = 1)
    {S : ℝ} (hS : S ≤ 𝔼 x, a x) :
    ∃ i, S / Fintype.card ι ≤ 𝔼 x, a x * w i x := by
  have htotal : (∑ i, 𝔼 x, a x * w i x) = 𝔼 x, a x := by
    rw [← Finset.expect_sum_comm]
    apply Finset.expect_congr rfl
    intro x _
    rw [← Finset.mul_sum, hsum, mul_one]
  have hmean : (𝔼 i, 𝔼 x, a x * w i x) = (𝔼 x, a x) / Fintype.card ι := by
    rw [Fintype.expect_eq_sum_div_card, htotal]
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty
    (show S / Fintype.card ι ≤ 𝔼 i, 𝔼 x, a x * w i x from
      hmean.symm ▸ div_le_div_of_nonneg_right hS (Nat.cast_nonneg _))
  exact ⟨i, hi⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.HomogenizingMonomial
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def homogenizingMonomial {I R : Type*} [CommRing R]
    (h : ℕ) (d : I →₀ ℕ) : MvPolynomial (Option I) R :=
  MvPolynomial.X none ^ (h - d.degree) *
    MvPolynomial.rename some (MvPolynomial.monomial d 1)

noncomputable def dehomogenizingSubstitution {I R : Type*} [CommRing R] : Option I → MvPolynomial I R
  | none => 1
  | some i => MvPolynomial.X i

theorem homogenizingMonomial_homogeneous {I R : Type*} [CommRing R]
    (h : ℕ) (d : I →₀ ℕ) (hd : d.degree ≤ h) :
    (homogenizingMonomial (R := R) h d).IsHomogeneous h := by
  have hh := (MvPolynomial.isHomogeneous_X_pow (R := R) (none : Option I) (h - d.degree)).mul
    ((MvPolynomial.isHomogeneous_monomial (1 : R) (rfl : d.degree = d.degree)).rename_isHomogeneous
      (f := some))
  simpa only [homogenizingMonomial, Nat.sub_add_cancel hd] using hh

theorem homogenizingMonomial_dehomogenize {I R : Type*} [CommRing R]
    (h : ℕ) (d : I →₀ ℕ) :
    MvPolynomial.aeval (dehomogenizingSubstitution (R := R)) (homogenizingMonomial (R := R) h d) =
      MvPolynomial.monomial d (1 : R) := by
  simp only [homogenizingMonomial, map_mul, map_pow, MvPolynomial.aeval_X,
    dehomogenizingSubstitution, one_pow, one_mul, MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SeparatedPositiveSum
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem separated_tsum_lipschitz {ι X : Type*} [PseudoMetricSpace X]
    (f : ι → X → ℝ) {K : ℝ≥0} (hf : ∀ i, LipschitzWith K (f i))
    (hpos : ∀ i x, 0 ≤ f i x)
    (hsep : ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    LipschitzWith K (fun x => ∑' i, f i x) := by
  have hsingle (x : X) (i : ι) (hi : f i x ≠ 0) : (∑' j, f j x) = f i x := by
    apply tsum_eq_single i
    intro j hji
    by_contra hj
    exact hji (hsep x j i hj hi)
  have hdom (x : X) (i : ι) : f i x ≤ ∑' j, f j x := by
    by_cases hi : f i x = 0
    · rw [hi]
      exact tsum_nonneg (fun j => hpos j x)
    · rw [hsingle x i hi]
  have hsub (x y : X) : (∑' i, f i x) - (∑' i, f i y) ≤ K * dist x y := by
    by_cases hx : ∃ i, f i x ≠ 0
    · obtain ⟨i, hi⟩ := hx
      rw [hsingle x i hi]
      have h := (le_abs_self (f i x - f i y)).trans ((hf i).dist_le_mul x y)
      linarith [hdom y i]
    · have hz : ∀ i, f i x = 0 := fun i => not_ne_iff.mp (fun hi => hx ⟨i, hi⟩)
      simp only [hz, tsum_zero, zero_sub]
      exact le_trans (neg_nonpos.mpr (tsum_nonneg (fun i => hpos i y)))
        (mul_nonneg K.coe_nonneg dist_nonneg)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, abs_le]
  have hxy := hsub x y
  have hyx := hsub y x
  rw [dist_comm y x] at hyx
  constructor <;> linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitRangeLocalLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem lipschitzWith_of_unit_range_near_nonzero {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) (C L : ℝ≥0) (hzero : ∀ x, 0 ≤ f x) (hone : ∀ x, f x ≤ 1)
    (hnear : ∀ x y, f x ≠ 0 → (C : ℝ) * dist x y < 1 →
      |f x - f y| ≤ (L : ℝ) * dist x y) :
    LipschitzWith (max C L) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  by_cases hclose : (C : ℝ) * dist x y < 1
  · have hxy : |f x - f y| ≤ (L : ℝ) * dist x y := by
      by_cases hx : f x = 0
      · by_cases hy : f y = 0
        · rw [hx, hy, sub_self, abs_zero]
          positivity
        · have h := hnear y x hy (by simpa only [dist_comm] using hclose)
          simpa only [abs_sub_comm, dist_comm] using h
      · exact hnear x y hx hclose
    exact hxy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right C L) dist_nonneg)
  · have hxy : |f x - f y| ≤ 1 := abs_le.mpr ⟨by linarith [hzero x, hone y], by linarith [hone x, hzero y]⟩
    exact hxy.trans ((le_of_not_gt hclose).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left C L) dist_nonneg))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedBoxLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem lipschitzWith_of_unit_range_support_box {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) (R L : ℝ≥0)
    (hzero : ∀ x, 0 ≤ f x) (hone : ∀ x, f x ≤ 1)
    (hsupport : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R)
    (hlip : LipschitzOnWith L f {x | ∀ i, |x i| ≤ (R : ℝ) + 1}) :
    LipschitzWith (max 1 L) f := by
  have hL : (L : ℝ) ≤ (max 1 L : ℝ≥0) := by exact_mod_cast (le_max_right 1 L)
  have hnear (x y : I → ℝ) (hx : f x ≠ 0) (hxy : dist x y < 1) :
      dist (f x) (f y) ≤ L * dist x y := by
    have hxR : ∀ i, |x i| ≤ (R : ℝ) + 1 := fun i => (hsupport x hx i).trans (by linarith)
    have hyR : ∀ i, |y i| ≤ (R : ℝ) + 1 := by
      intro i
      have hi : |y i - x i| ≤ dist x y := by
        calc
          |y i - x i| ≤ dist y x := by simpa only [Real.dist_eq] using dist_le_pi_dist y x i
          _ = dist x y := dist_comm y x
      calc
        |y i| = |(y i - x i) + x i| := by ring_nf
        _ ≤ |y i - x i| + |x i| := abs_add_le _ _
        _ ≤ (R : ℝ) + 1 := by linarith [hsupport x hx i]
    exact hlip.dist_le_mul x hxR y hyR
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hxy : dist x y < 1
  · by_cases hx : f x = 0
    · by_cases hy : f y = 0
      · rw [hx, hy, dist_self]
        positivity
      · have h := hnear y x hy (by simpa only [dist_comm] using hxy)
        rw [dist_comm (f y) (f x), dist_comm y x] at h
        exact h.trans (mul_le_mul_of_nonneg_right hL dist_nonneg)
    · exact (hnear x y hx hxy).trans (mul_le_mul_of_nonneg_right hL dist_nonneg)
  · have hdist : dist (f x) (f y) ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hzero x, hzero y, hone x, hone y]
    have hlarge : (1 : ℝ) ≤ dist x y := le_of_not_gt hxy
    have hmax : (1 : ℝ) ≤ (max 1 L : ℝ≥0) := by exact_mod_cast (le_max_left 1 L)
    exact hdist.trans (hlarge.trans (by nlinarith [dist_nonneg (x := x) (y := y)]))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RecursiveDensityDiscount
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators

theorem recursive_density_discount_pow {s n : ℕ} {δ ε : ℝ}
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hn : n ≤ s + 1)
    (hbudget : ((s + 1 : ℕ) : ℝ) * δ ≤ ε) :
    1 - ε ≤ (1 - δ) ^ n := by
  have hbern : 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
    simpa only [sub_eq_add_neg, mul_neg] using
      (one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith [hδ.2]) n)
  have hcount : (n : ℝ) * δ ≤ ((s + 1 : ℕ) : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ.1
  exact (sub_le_sub_left (hcount.trans hbudget) 1).trans hbern

theorem recursive_density_discount_prod {ι : Type*} (S : Finset ι)
    {s : ℕ} {δ ε : ℝ} (discount : ι → ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hcount : S.card ≤ s + 1)
    (hbudget : ((s + 1 : ℕ) : ℝ) * δ ≤ ε)
    (hdiscount : ∀ i ∈ S, discount i ∈ Set.Icc (0 : ℝ) δ) :
    1 - ε ≤ ∏ i ∈ S, (1 - discount i) := by
  calc
    1 - ε ≤ (1 - δ) ^ S.card := recursive_density_discount_pow hδ hcount hbudget
    _ = ∏ _i ∈ S, (1 - δ) := (Finset.prod_const _).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => sub_nonneg.mpr hδ.2)
      (fun i hi => sub_le_sub_left (hdiscount i hi).2 1)

theorem recursive_density_discount_scaled {s n : ℕ} {δ ε Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hn : n ≤ s + 1)
    (hbudget : ((s + 1 : ℕ) : ℝ) * δ ≤ ε) :
    (1 - ε) * Λ ≤ (1 - δ) ^ n * Λ :=
  mul_le_mul_of_nonneg_right (recursive_density_discount_pow hδ hn hbudget) hΛ

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.LocalizationPolynomialScales
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def localizationRadius (U ε : ℝ) : ℝ := ε / (8 * U ^ 2)
noncomputable def localizationMesh (U ε : ℝ) : ℝ := ε ^ 2 / (128 * U ^ 5)
noncomputable def localizationLengthBudget (U ε W : ℝ) : ℝ := 256 * U ^ 6 * W / ε ^ 2

theorem localizationRadius_pos {U ε : ℝ} (hU : 1 ≤ U) (hε : 0 < ε) :
    0 < localizationRadius U ε := by unfold localizationRadius; positivity

theorem localizationMesh_pos {U ε : ℝ} (hU : 1 ≤ U) (hε : 0 < ε) :
    0 < localizationMesh U ε := by unfold localizationMesh; positivity

theorem localizationRadius_le_one {U ε : ℝ} (hU : 1 ≤ U) (hε1 : ε ≤ 1) :
    localizationRadius U ε ≤ 1 := by
  have hp : 1 ≤ U ^ 2 := one_le_pow₀ hU
  unfold localizationRadius
  apply (div_le_one (by positivity)).mpr
  linarith

theorem localizationMesh_le_one {U ε : ℝ} (hU : 1 ≤ U) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    localizationMesh U ε ≤ 1 := by
  have hp : 1 ≤ U ^ 5 := one_le_pow₀ hU
  unfold localizationMesh
  apply (div_le_one (by positivity)).mpr
  nlinarith

theorem localizationRadius_scale {U ε : ℝ} (hU : 1 ≤ U) :
    U ^ 2 * localizationRadius U ε = ε / 8 := by
  have hU0 : U ≠ 0 := by linarith
  unfold localizationRadius
  field_simp

theorem localizationMesh_scale {U ε : ℝ} (hU : 1 ≤ U) (hε : 0 < ε) :
    (2 * U ^ 3 / localizationRadius U ε) * localizationMesh U ε = ε / 8 := by
  have hU0 : U ≠ 0 := by linarith
  unfold localizationRadius localizationMesh
  field_simp
  ring

theorem localizationMesh_length {U ε W : ℝ} (hU : 1 ≤ U) (hε : 0 < ε) :
    localizationMesh U ε * localizationLengthBudget U ε W = 2 * U * W := by
  have hU0 : U ≠ 0 := by linarith
  unfold localizationMesh localizationLengthBudget
  field_simp
  ring

theorem localizationRadius_length {U ε W : ℝ} (hU : 1 ≤ U) (hε : 0 < ε) :
    localizationRadius U ε * localizationLengthBudget U ε W * ε = 32 * U ^ 4 * W := by
  have hU0 : U ≠ 0 := by linarith
  unfold localizationRadius localizationLengthBudget
  field_simp
  ring

theorem localizationMesh_margin {U ε : ℝ} (hU : 1 ≤ U) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    U * localizationMesh U ε < localizationRadius U ε := by
  have hU0 : 0 < U := by linarith
  have hp : 1 ≤ U ^ 2 := one_le_pow₀ hU
  have he : U * localizationMesh U ε = localizationRadius U ε * (ε / (16 * U ^ 2)) := by
    unfold localizationRadius localizationMesh
    field_simp
    ring
  rw [he]
  apply mul_lt_of_lt_one_right (localizationRadius_pos hU hε)
  apply (div_lt_one (by positivity)).mpr
  linarith

theorem localizationLengthBudget_ge_square {U ε W : ℝ}
    (hU : 1 ≤ U) (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : 1 ≤ W) :
    U ^ 2 ≤ localizationLengthBudget U ε W := by
  have hp : U ^ 2 ≤ U ^ 6 := pow_le_pow_right₀ hU (by decide : 2 ≤ 6)
  have he : ε ^ 2 ≤ 1 := by nlinarith
  have hU6 : 0 ≤ U ^ 6 := by positivity
  have hprod : U ^ 6 ≤ U ^ 6 * W := le_mul_of_one_le_right hU6 hW
  unfold localizationLengthBudget
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  have hsmall := mul_le_of_le_one_right (sq_nonneg U) he
  nlinarith

theorem localization_inverse_length_error {U ε W L : ℝ}
    (hU : 1 ≤ U) (hε : 0 < ε) (hW : 1 ≤ W) (hL : 0 < L)
    (hlen : localizationLengthBudget U ε W ≤ L) :
    2 * U ^ 3 / (localizationRadius U ε * L) ≤ ε / 4 := by
  have hr := localizationRadius_pos hU hε
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hr.le) hε.le
  rw [localizationRadius_length hU hε] at hmul
  have hp : U ^ 3 ≤ U ^ 4 := pow_le_pow_right₀ hU (by decide : 3 ≤ 4)
  have hprod : U ^ 4 ≤ U ^ 4 * W := le_mul_of_one_le_right (by positivity) hW
  have hp0 : 0 ≤ U ^ 3 := by positivity
  apply (div_le_iff₀ (mul_pos hr hL)).mpr
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DensityTestParameter
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem density_bounded_test_error {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (φ : X → ℝ) (hφ : Measurable φ) {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) :
    |(∫ x, f x * φ x ∂μ) - ∫ x, g x * φ x ∂μ| ≤ B * ∫ x, |f x-g x| ∂μ := by
  rw [← integral_sub (hf.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb))
    (hg.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb))]
  apply abs_integral_le_integral_abs.trans
  calc
    _ ≤ ∫ x, B * |f x-g x| ∂μ := by
      apply integral_mono
      · exact ((hf.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb)).sub
          (hg.mul_bdd hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb))).abs
      · exact (hf.sub hg).abs.const_mul B
      · intro x
        change |f x * φ x - g x * φ x| ≤ B * |f x-g x|
        rw [← sub_mul, abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hb x) (abs_nonneg _)
    _ = _ := integral_const_mul _ _

theorem density_rounding_test_error {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) (hgmass : (∫ x, g x ∂μ) = 1)
    (R : X → X) (hR : Measurable R) {δ ε B : ℝ} (hB : 0 ≤ B)
    (herr : ∫ x, |f x-g x| ∂μ ≤ ε) (hmove : ∀ x, dist (R x) x ≤ δ)
    (φ : X → ℝ) {K : ℝ≥0} (hφ : LipschitzWith K φ) (hb : ∀ x, ‖φ x‖ ≤ B) :
    |(∫ x, f x * φ (R x) ∂μ) - ∫ x, g x * φ x ∂μ| ≤ B*ε + K*δ := by
  have hφR : Measurable (fun x => φ (R x)) := hφ.continuous.measurable.comp hR
  have hfirst := density_bounded_test_error μ f g hf hg (φ ∘ R) hφR (fun x => hb (R x))
  have hsecond : |(∫ x, g x * φ (R x) ∂μ) - ∫ x, g x * φ x ∂μ| ≤ K*δ := by
    rw [← integral_sub (hg.mul_bdd hφR.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => hb (R x))))
      (hg.mul_bdd hφ.continuous.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hb))]
    apply abs_integral_le_integral_abs.trans
    calc
      _ ≤ ∫ x, g x * (K*δ) ∂μ := by
        apply integral_mono
        · exact ((hg.mul_bdd hφR.aestronglyMeasurable (Filter.Eventually.of_forall (fun x => hb (R x)))).sub
            (hg.mul_bdd hφ.continuous.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hb))).abs
        · exact hg.mul_const _
        · intro x
          change |g x * φ (R x) - g x * φ x| ≤ g x * (K*δ)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hg0 x)]
          apply mul_le_mul_of_nonneg_left _ (hg0 x)
          exact (hφ.dist_le_mul (R x) x).trans (mul_le_mul_of_nonneg_left (hmove x) K.coe_nonneg)
      _ = _ := by rw [integral_mul_const, hgmass, one_mul]
  have ht := abs_sub_le (∫ x, f x * φ (R x) ∂μ) (∫ x, g x * φ (R x) ∂μ) (∫ x, g x * φ x ∂μ)
  exact ht.trans (add_le_add (hfirst.trans (mul_le_mul_of_nonneg_left herr hB)) hsecond)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem density_test_norm_le_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : (∫ x, f x ∂μ) = 1)
    (φ : X → ℝ) (hφ : ∀ x, ‖φ x‖ ≤ 1) : ‖∫ x, f x * φ x ∂μ‖ ≤ 1 := by
  rw [← hf1]
  apply norm_integral_le_of_norm_le hf
  filter_upwards [] with x
  rw [norm_mul, Real.norm_of_nonneg (hf0 x)]
  exact (mul_le_mul_of_nonneg_left (hφ x) (hf0 x)).trans_eq (mul_one _)

theorem density_test_lipschitzOn {T X : Type*} [PseudoMetricSpace T] [MeasurableSpace X]
    (μ : Measure X) (f : T → X → ℝ) (S : Set T) {K : ℝ≥0}
    (hi : ∀ t ∈ S, Integrable (f t) μ)
    (hlip : ∀ a ∈ S, ∀ b ∈ S, (∫ x, |f a x - f b x| ∂μ) ≤ K * dist a b)
    (φ : X → ℝ) (hφ : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    LipschitzOnWith K (fun t => ∫ x, f t x * φ x ∂μ) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb'
  rw [Real.dist_eq]
  have he := density_bounded_test_error μ (f a) (f b) (hi a ha) (hi b hb') φ hφ hb
  rw [one_mul] at he
  exact he.trans (hlip a ha b hb')

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LowerTriangularMinor
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_nonzero_row_minor {K ι : Type*} [Field K] [Fintype ι] {k : ℕ}
    (A : Matrix ι (Fin k) K) (hA : LinearIndependent K A.col) :
    ∃ p : Fin k → ι, (A.submatrix p id).det ≠ 0 := by
  classical
  have ht : LinearIndependent K A.transpose.row := hA
  have hr : Module.finrank K (Submodule.span K (Set.range A.row)) = k := by
    rw [← A.rank_eq_finrank_span_row, ← Matrix.rank_transpose]
    simpa only [Fintype.card_fin] using ht.rank_matrix
  have hex := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  rw [hr] at hex
  obtain ⟨v, hv, _, hli⟩ := hex
  choose p hp using hv
  have he : (A.submatrix p id).row = v := by
    funext i
    exact hp i
  have hind : LinearIndependent K (A.submatrix p id).row := he.symm ▸ hli
  exact ⟨p, ((A.submatrix p id).isUnit_iff_isUnit_det.mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hind)).ne_zero⟩

theorem nonzero_row_minor_injective {K ι : Type*} [Field K] {k : ℕ}
    (A : Matrix ι (Fin k) K) (p : Fin k → ι) (hp : (A.submatrix p id).det ≠ 0) :
    Function.Injective p := by
  have h := Matrix.linearIndependent_rows_of_det_ne_zero hp
  intro i j hij
  apply h.injective
  change A (p i) = A (p j)
  rw [hij]

end Erdos3

end

section

namespace Erdos3

theorem exists_minimal_row_minor {K : Type*} [Field K] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) K) (hA : LinearIndependent K A.col) :
    ∃ p : Fin k → Fin m, (A.submatrix p id).det ≠ 0 ∧
      ∀ q : Fin k → Fin m, (A.submatrix q id).det ≠ 0 →
        (∑ j, (p j).val) ≤ ∑ j, (q j).val := by
  classical
  let S := Finset.univ.filter (fun p : Fin k → Fin m => (A.submatrix p id).det ≠ 0)
  obtain ⟨p, hp⟩ := exists_nonzero_row_minor A hA
  have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨q, hq, hmin⟩ := S.exists_min_image (fun p => ∑ j, (p j).val) hS
  exact ⟨q, (Finset.mem_filter.mp hq).2,
    fun p hp => hmin p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)⟩

theorem row_minor_update_det {K ι : Type*} [Field K] {k : ℕ}
    (A : Matrix ι (Fin k) K) (p : Fin k → ι)
    (C : Matrix ι (Fin k) K) (hC : C * A.submatrix p id = A)
    (i : ι) (j : Fin k) :
    (A.submatrix (Function.update p j i) id).det = C i j * (A.submatrix p id).det := by
  have he : A.submatrix (Function.update p j i) id =
      (A.submatrix p id).updateRow j (fun b => A i b) := by
    ext a b
    by_cases h : a = j
    · subst a
      simp only [Matrix.submatrix_apply, Function.update_self, id_eq, Matrix.updateRow_apply,
        ite_true]
    · simp only [Matrix.submatrix_apply, Function.update_of_ne h, id_eq, Matrix.updateRow_apply,
        ite_eq_right h]
  have hr : (fun b => A i b) = ∑ a, C i a • (A.submatrix p id) a := by
    funext b
    simpa only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using (congrArg (fun M : Matrix ι (Fin k) K => M i b) hC).symm
  rw [he, hr]
  simpa only [smul_eq_mul] using
    Matrix.det_updateRow_sum (A.submatrix p id) j (fun a => C i a)

theorem minimal_row_minor_coordinate_zero {K : Type*} [Field K] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) K) (p : Fin k → Fin m)
    (hp : (A.submatrix p id).det ≠ 0)
    (hmin : ∀ q : Fin k → Fin m, (A.submatrix q id).det ≠ 0 →
      (∑ j, (p j).val) ≤ ∑ j, (q j).val)
    (C : Matrix (Fin m) (Fin k) K) (hC : C * A.submatrix p id = A)
    (i : Fin m) (j : Fin k) (hij : i < p j) : C i j = 0 := by
  classical
  by_contra hne
  have hdet : (A.submatrix (Function.update p j i) id).det ≠ 0 := by
    rw [row_minor_update_det A p C hC i j]
    exact mul_ne_zero hne hp
  have hle := hmin (Function.update p j i) hdet
  have hfun : (fun a => (Function.update p j i a).val) =
      Function.update (fun a => (p a).val) j i.val := by
    funext a
    by_cases h : a = j <;> simp [h]
  rw [hfun, Finset.sum_update_of_mem (Finset.mem_univ j)] at hle
  have hsum : (∑ a, (p a).val) =
      (p j).val + ∑ a ∈ Finset.univ \ {j}, (p a).val := by
    simpa only [Function.update_eq_self] using
      (Finset.sum_update_of_mem (Finset.mem_univ j) (fun a => (p a).val) (p j).val)
  rw [hsum] at hle
  exact (not_le_of_gt hij) (Nat.le_of_add_le_add_right hle)

end Erdos3

end

section

namespace Erdos3

theorem det_eq_one_of_triangular_labels {K ι α : Type*} [CommRing K]
    [Fintype ι] [DecidableEq ι] [LinearOrder α]
    (B : Matrix ι ι K) (p : ι → α) (hp : Function.Injective p)
    (htri : ∀ i j, p i < p j → B i j = 0) (hdiag : ∀ i, B i i = 1) : B.det = 1 := by
  let : LinearOrder ι := LinearOrder.lift' p hp
  have hB : B.IsLowerTriangular := fun {i j} hij => htri i j hij
  rw [Matrix.det_of_isLowerTriangular B hB]
  simp only [hdiag, Finset.prod_const_one]

theorem lower_unitriangular_preserves_minimal_minor
    {K : Type*} [Field K] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) K) (p : Fin k → Fin m)
    (hp : (A.submatrix p id).det ≠ 0)
    (hmin : ∀ q : Fin k → Fin m, (A.submatrix q id).det ≠ 0 →
      (∑ j, (p j).val) ≤ ∑ j, (q j).val)
    (M : Matrix (Fin m) (Fin m) K)
    (hM : ∀ i j, i < j → M i j = 0) (hdiag : ∀ i, M i i = 1) :
    ((M * A).submatrix p id).det = (A.submatrix p id).det := by
  classical
  let B := A.submatrix p id
  let C := A * B⁻¹
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hp
  have hC : C * B = A := Matrix.nonsing_inv_mul_cancel_right B A hB
  have hCp : C.submatrix p id = 1 := by
    change (A * B⁻¹).submatrix p id = 1
    rw [Matrix.submatrix_mul A B⁻¹ p id id Function.bijective_id, Matrix.submatrix_id_id]
    exact Matrix.mul_nonsing_inv B hB
  have hzero (a : Fin m) (j : Fin k) (haj : a < p j) : C a j = 0 :=
    minimal_row_minor_coordinate_zero A p hp hmin C hC a j haj
  let T := (M * C).submatrix p id
  have hTtri (i j : Fin k) (hij : p i < p j) : T i j = 0 := by
    change ∑ a, M (p i) a * C a j = 0
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : a ≤ p i
    · rw [hzero a j (lt_of_le_of_lt ha hij), mul_zero]
    · rw [hM (p i) a (lt_of_not_ge ha), zero_mul]
  have hTdiag (i : Fin k) : T i i = 1 := by
    change ∑ a, M (p i) a * C a i = 1
    rw [Finset.sum_eq_single (p i)]
    · have hc : C (p i) i = 1 := by
        simpa using congrArg (fun N : Matrix (Fin k) (Fin k) K => N i i) hCp
      rw [hdiag, hc, one_mul]
    · intro a _ hne
      by_cases ha : a < p i
      · rw [hzero a i ha, mul_zero]
      · have hi : p i < a := lt_of_le_of_ne (le_of_not_gt ha) (Ne.symm hne)
        rw [hM (p i) a hi, zero_mul]
    · simp
  have hT : T.det = 1 := det_eq_one_of_triangular_labels T p
    (nonzero_row_minor_injective A p hp) hTtri hTdiag
  have he : (M * A).submatrix p id = T * B := by
    rw [← hC, ← Matrix.mul_assoc]
    exact Matrix.submatrix_mul (M * C) B p id id Function.bijective_id
  rw [he, Matrix.det_mul, hT, one_mul]

theorem exists_preserved_nonzero_row_minor
    {K : Type*} [Field K] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) K) (hA : LinearIndependent K A.col) :
    ∃ p : Fin k → Fin m, Function.Injective p ∧ (A.submatrix p id).det ≠ 0 ∧
      ∀ M : Matrix (Fin m) (Fin m) K,
        (∀ i j, i < j → M i j = 0) → (∀ i, M i i = 1) →
        ((M * A).submatrix p id).det = (A.submatrix p id).det := by
  obtain ⟨p, hp, hmin⟩ := exists_minimal_row_minor A hA
  exact ⟨p, nonzero_row_minor_injective A p hp, hp,
    fun M hM hdiag => lower_unitriangular_preserves_minimal_minor A p hp hmin M hM hdiag⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.GeometricLocalizationThreshold
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def localizationThreshold (U ζ : ℝ) (i : ℕ) : ℝ := ζ / (2 * U ^ 2) ^ i

theorem localizationThreshold_pos {U ζ : ℝ} (hU : 1 ≤ U) (hζ : 0 < ζ) (i : ℕ) :
    0 < localizationThreshold U ζ i := by unfold localizationThreshold; positivity

theorem localizationThreshold_zero (U ζ : ℝ) : localizationThreshold U ζ 0 = ζ := by
  simp only [localizationThreshold, pow_zero, div_one]

theorem localizationThreshold_antitone {U ζ : ℝ} (hU : 1 ≤ U) (hζ : 0 ≤ ζ)
    {i j : ℕ} (hij : i ≤ j) : localizationThreshold U ζ j ≤ localizationThreshold U ζ i := by
  have hC : 1 ≤ 2 * U ^ 2 := by nlinarith [one_le_pow₀ hU (n := 2)]
  apply div_le_div_of_nonneg_left hζ (by positivity)
  exact pow_le_pow_right₀ hC hij

theorem localizationThreshold_le_one {U ζ : ℝ} (hU : 1 ≤ U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (i : ℕ) :
    localizationThreshold U ζ i ≤ 1 := by
  have h := localizationThreshold_antitone hU hζ.le (Nat.zero_le i)
  rw [localizationThreshold_zero] at h
  exact h.trans hζ1

theorem localizationThreshold_step {U ζ : ℝ} (hU : 1 ≤ U) (hζ : 0 < ζ)
    {i m : ℕ} (hi : i + 1 ≤ m) :
    localizationThreshold U ζ m + U ^ 2 * localizationThreshold U ζ (i + 1) ≤
      localizationThreshold U ζ i := by
  have hε := localizationThreshold_antitone hU hζ.le hi
  have hη := localizationThreshold_pos hU hζ (i + 1)
  have hp : 1 ≤ U ^ 2 := one_le_pow₀ hU
  have he : localizationThreshold U ζ i =
      2 * U ^ 2 * localizationThreshold U ζ (i + 1) := by
    have hC : 2 * U ^ 2 ≠ 0 := by positivity
    unfold localizationThreshold
    rw [pow_succ]
    field_simp
    exact pow_succ' _ _
  rw [he]
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OrderedLayerSplit
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem sum_subtype_gt {A M : Type*} [Fintype A] [LinearOrder A] [AddCommMonoid M]
    (i : A) (f : A → M) :
    (∑ j : {j : A // i < j}, f j.val) = ∑ j, if i < j then f j else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) f).symm

theorem sum_split_at_layer {A M : Type*} [Fintype A] [LinearOrder A] [AddCommMonoid M]
    (i : A) (f : A → M) :
    (∑ j, f j) = f i + (∑ j, if j < i then f j else 0) +
      ∑ j : {j : A // i < j}, f j.val := by
  classical
  rw [sum_subtype_gt]
  have he (j : A) : f j =
      (if j = i then f j else 0) + (if j < i then f j else 0) +
        (if i < j then f j else 0) := by
    rcases lt_trichotomy j i with h | h | h
    · simp [h, ne_of_lt h, not_lt_of_ge h.le]
    · subst j; simp
    · simp [h, ne_of_gt h, not_lt_of_ge h.le]
  conv_lhs => arg 2; ext j; rw [he j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem exists_highest_exceptional_layer {A : Type*} [Fintype A] [LinearOrder A]
    (good : A → Prop) (hbad : ∃ i, ¬good i) :
    ∃ i, ¬good i ∧ ∀ j, i < j → good j := by
  classical
  let bad := Finset.univ.filter (fun i => ¬good i)
  have hne : bad.Nonempty := by
    obtain ⟨i, hi⟩ := hbad
    exact ⟨i, by simp [bad, hi]⟩
  refine ⟨bad.max' hne, (Finset.mem_filter.mp (Finset.max'_mem bad hne)).2, ?_⟩
  intro j hj
  by_contra hn
  have hm : j ∈ bad := by simp [bad, hn]
  exact (not_le_of_gt hj) (Finset.le_max' bad j hm)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HomogeneousScaledSubstitution
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem homogeneous_aeval_scaled {I J R : Type*} [CommRing R]
    (P : MvPolynomial I R) {h : ℕ} (hP : P.IsHomogeneous h)
    (w : I → R) (Q : MvPolynomial J R) :
    aeval (fun i => C (w i) * Q) P = C (eval w P) * Q ^ h := by
  have hm (a : I →₀ ℕ) (ha : a ∈ P.support) :
      aeval (fun i => C (w i) * Q) (monomial a (P.coeff a)) =
        C (eval w (monomial a (P.coeff a))) * Q ^ h := by
    have hd : (∑ i ∈ a.support, a i) = h := by
      simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
        hP (mem_support_iff.mp ha)
    rw [aeval_monomial, eval_monomial]
    simp only [algebraMap_eq, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
      ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum, hd, map_mul, mul_assoc]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl hm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoarseLocalizationError
noncomputable section
namespace OAI

section

namespace Erdos3

theorem coarse_localization_error {U B C D H T M r δ L η : ℝ}
    (hU : 1 ≤ U) (hB0 : 0 ≤ B) (_hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hH0 : 0 ≤ H) (hT0 : 0 ≤ T) (hM0 : 0 ≤ M)
    (hB : B ≤ U) (hC : C ≤ U) (hD : D ≤ U) (hH : H ≤ U) (hT : T ≤ U) (hM : M ≤ U)
    (hr : 0 < r) (hr1 : r ≤ 1) (hδ : 0 ≤ δ) (hL : 0 < L) (hη : 0 ≤ η)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ U) :
    B * (A * r + (D + H / r) * (M / L)) + C * ((T + B * H / r) * δ + B * η) ≤
      U ^ 2 * r + 2 * U ^ 3 / (r * L) + (2 * U ^ 3 / r) * δ + U ^ 2 * η := by
  have hU0 : 0 < U := by linarith
  have hsum : D + H / r ≤ 2 * U / r := by
    apply (le_div_iff₀ hr).mpr
    have hDr : D * r ≤ U := (mul_le_mul_of_nonneg_right hD hr.le).trans
      (mul_le_of_le_one_right hU0.le hr1)
    have he : (D + H / r) * r = D * r + H := by field_simp
    rw [he]
    linarith
  have hsum' : T + B * H / r ≤ 2 * U ^ 2 / r := by
    apply (le_div_iff₀ hr).mpr
    have hTr : T * r ≤ U := (mul_le_mul_of_nonneg_right hT hr.le).trans
      (mul_le_of_le_one_right hU0.le hr1)
    have hBH : B * H ≤ U ^ 2 := by nlinarith [mul_le_mul hB hH hH0 hU0.le]
    have he : (T + B * H / r) * r = T * r + B * H := by field_simp
    rw [he]
    nlinarith
  calc
    _ ≤ U * (U * r + (2 * U / r) * (U / L)) + U * ((2 * U ^ 2 / r) * δ + U * η) := by
      gcongr
    _ = _ := by field_simp; ring

theorem polynomial_localization_error {U B C D H T M L η ε W : ℝ}
    (hU : 1 ≤ U) (hB0 : 0 ≤ B) (hC0 : 0 ≤ C) (hD0 : 0 ≤ D)
    (hH0 : 0 ≤ H) (hT0 : 0 ≤ T) (hM0 : 0 ≤ M)
    (hB : B ≤ U) (hC : C ≤ U) (hD : D ≤ U) (hH : H ≤ U) (hT : T ≤ U) (hM : M ≤ U)
    (hL : 0 < L) (hη : 0 ≤ η) (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : 1 ≤ W)
    (hlen : localizationLengthBudget U ε W ≤ L) {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ U) :
    B * (A * localizationRadius U ε + (D + H / localizationRadius U ε) * (M / L)) +
      C * ((T + B * H / localizationRadius U ε) * localizationMesh U ε + B * η) ≤ ε + U ^ 2 * η := by
  have hc := coarse_localization_error hU hB0 hC0 hD0 hH0 hT0 hM0 hB hC hD hH hT hM
    (localizationRadius_pos hU hε) (localizationRadius_le_one hU hε1)
    (localizationMesh_pos hU hε).le hL hη hA0 hA
  rw [localizationRadius_scale hU, localizationMesh_scale hU hε] at hc
  have hi := localization_inverse_length_error hU hε hW hL hlen
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MatrixModuleAction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def matrixModuleAction {I J W : Type*} [Fintype J]
    [AddCommGroup W] [Module ℝ W] (A : Matrix I J ℝ) : (J → W) →ₗ[ℝ] (I → W) where
  toFun x i := ∑ j, A i j • x j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm (A i j) r (x j)

theorem matrixModuleAction_apply {I J W : Type*} [Fintype J]
    [AddCommGroup W] [Module ℝ W] (A : Matrix I J ℝ) (x : J → W) (i : I) :
    matrixModuleAction A x i = ∑ j, A i j • x j := rfl

theorem matrixModuleAction_mul {I J K W : Type*} [Fintype J] [Fintype K]
    [AddCommGroup W] [Module ℝ W] (A : Matrix I J ℝ) (B : Matrix J K ℝ) (x : K → W) :
    matrixModuleAction A (matrixModuleAction B x) = matrixModuleAction (A * B) x := by
  funext i
  simp only [matrixModuleAction_apply, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

theorem matrixModuleAction_image_section {I J W : Type*} [Fintype I] [Fintype J]
    [AddCommGroup W] [Module ℝ W] (A : Matrix I J ℝ) (S : Matrix J I ℝ)
    (hS : A * S * A = A) (x : J → W) :
    matrixModuleAction A (matrixModuleAction S (matrixModuleAction A x)) = matrixModuleAction A x := by
  rw [matrixModuleAction_mul, matrixModuleAction_mul, hS]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.BoxCertificate
noncomputable section
namespace OAI

section

namespace Erdos3.BohrLattice.BoxCertificate

open scoped BigOperators

def realBox {n : ℕ} (r : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (-r) r

structure SuccessiveProductCertificate {n : ℕ} (Λ : AddSubgroup (Fin n → ℝ))
    (r : Fin n → ℝ) (B : ℝ) where
  scale : Fin n → ℝ
  point : Fin n → Fin n → ℝ
  scale_nonneg : ∀ i, 0 ≤ scale i
  point_mem : ∀ i, point i ∈ Λ
  independent : LinearIndependent ℝ point
  mem_scaledBox : ∀ i, point i ∈ realBox (scale i • r)
  product_le : ∏ i, scale i ≤ B

end Erdos3.BohrLattice.BoxCertificate

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BasisImageSection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem basis_projection_injective_of_minor {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] {k : ℕ}
    (b : Module.Basis (Fin k) K E) (P : E →ₗ[K] (ι → K)) (p : Fin k → ι)
    (hdet : (Matrix.of (fun i j => P (b j) (p i))).det ≠ 0) : Function.Injective P := by
  let B := Matrix.of (fun i j => P (b j) (p i))
  have hB : IsUnit B := B.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  have hxP : P x = 0 := hx
  have hcoord : B *ᵥ (fun j => b.repr x j) = 0 := by
    funext i
    have hs := congrArg (fun y => P y (p i)) (b.sum_repr x)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
    change (∑ j, B i j * b.repr x j) = 0
    calc
      _ = P x (p i) := by simpa only [B, Matrix.of_apply, mul_comm] using hs
      _ = 0 := congrFun hxP (p i)
  have hz : (fun j => b.repr x j) = 0 := Matrix.mulVec_injective_of_isUnit hB
    (hcoord.trans (Matrix.mulVec_zero B).symm)
  apply b.repr.injective
  simp only [map_zero]
  exact Finsupp.ext (fun j => congrFun hz j)

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem basis_coordinate_matrix_mulVec {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] {k : ℕ}
    (b : Module.Basis (Fin k) K E) (f : E →ₗ[K] (ι → K)) (x : E) :
    Matrix.of (fun i j => f (b j) i) *ᵥ (fun j => b.repr x j) = f x := by
  funext i
  have hs := congrArg (fun y => f y i) (b.sum_repr x)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hs
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm] using hs

theorem basis_image_reconstruct_from_minor {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] {k : ℕ}
    (b : Module.Basis (Fin k) K E) (f : E →ₗ[K] (ι → K)) (p : Fin k → ι)
    (hp : (Matrix.of (fun i j => f (b j) (p i))).det ≠ 0) (x : E) :
    let F := Matrix.of (fun i j => f (b j) i)
    (F * (F.submatrix p id)⁻¹) *ᵥ (fun j => f x (p j)) = f x := by
  let F := Matrix.of (fun i j => f (b j) i)
  have hF : F *ᵥ (fun j => b.repr x j) = f x := basis_coordinate_matrix_mulVec b f x
  have hsub : (F.submatrix p id) *ᵥ (fun j => b.repr x j) = fun j => f x (p j) := by
    funext i
    exact congrFun hF (p i)
  have hp' : (F.submatrix p id).det ≠ 0 := hp
  change (F * (F.submatrix p id)⁻¹) *ᵥ (fun j => f x (p j)) = f x
  rw [← hsub, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul (F.submatrix p id) (isUnit_iff_ne_zero.mpr hp'), Matrix.mul_one]
  exact hF

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem basis_projection_coefficients {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] {k : ℕ}
    (b : Module.Basis (Fin k) K E) (P : E →ₗ[K] (ι → K)) (p : Fin k → ι)
    (hp : (Matrix.of (fun i j => P (b j) (p i))).det ≠ 0) (x : E) :
    (Matrix.of (fun i j => P (b j) (p i)))⁻¹ *ᵥ (fun i => P x (p i)) =
      fun j => b.repr x j := by
  let H := Matrix.of (fun i j => P (b j) (p i))
  have he : H *ᵥ (fun j => b.repr x j) = fun i => P x (p i) := by
    funext i
    exact congrFun (basis_coordinate_matrix_mulVec b P x) (p i)
  change H⁻¹ *ᵥ (fun i => P x (p i)) = _
  rw [← he, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hp), Matrix.one_mulVec]

theorem basis_map_from_projection_minor {K E ι κ : Type*} [Field K]
    [AddCommGroup E] [Module K E] {k : ℕ}
    (b : Module.Basis (Fin k) K E) (P : E →ₗ[K] (ι → K))
    (g : E →ₗ[K] (κ → K)) (p : Fin k → ι)
    (hp : (Matrix.of (fun i j => P (b j) (p i))).det ≠ 0) (x : E) :
    g x = (Matrix.of (fun i j => g (b j) i)) *ᵥ
      ((Matrix.of (fun i j => P (b j) (p i)))⁻¹ *ᵥ (fun i => P x (p i))) := by
  rw [basis_projection_coefficients b P p hp x]
  exact (basis_coordinate_matrix_mulVec b g x).symm

theorem exists_bounded_range_section {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : E →ₗ[ℝ] F) (hP : Function.Injective P) (C : ℝ)
    (hbound : ∀ x, ‖x‖ ≤ C * ‖P x‖) :
    ∃ J : LinearMap.range P →ₗ[ℝ] E,
      (∀ x, P (J x) = x.val) ∧ (∀ x, ‖J x‖ ≤ C * ‖x‖) := by
  let e := LinearEquiv.ofInjective P hP
  have he (x : LinearMap.range P) : P (e.symm x) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply x)
  refine ⟨e.symm.toLinearMap, he, ?_⟩
  intro x
  calc
    ‖e.symm x‖ ≤ C * ‖P (e.symm x)‖ := hbound _
    _ = C * ‖x‖ := by rw [he]; rfl

theorem exists_normalized_basis_vector {K E ι : Type*} [Field K]
    [AddCommGroup E] [Module K E] {k : ℕ}
    (b : Module.Basis (Fin k) K E) (g : E →ₗ[K] (ι → K))
    (B : Matrix ι (Fin k) K) (hB : ∀ i j, B i j = g (b j) i)
    (N : Matrix (Fin k) (Fin k) K) (j : Fin k) :
    ∃ v : E, g v = (B * N).col j := by
  refine ⟨∑ t, N t j • b t, ?_⟩
  funext i
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ t, N t j * g (b t) i) = ∑ t, B i t * N t j
  apply Finset.sum_congr rfl
  intro t _
  rw [hB, mul_comm]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GramCovolume
noncomputable section
namespace OAI

section

namespace Erdos3

open Module RealInnerProductSpace

theorem zspan_covolume_sq_eq_det_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {r : ℕ} (b : Basis (Fin r) ℝ E) :
    ZLattice.covolume (Submodule.span ℤ (Set.range b)) ^ 2 = (Matrix.gram ℝ b).det := by
  let b₀ : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
  have hrank : Module.finrank ℝ E = r := by simpa using Module.finrank_eq_card_basis b
  let e : Fin (Module.finrank ℝ E) ≃ Fin r := Fin.castOrderIso hrank
  let o : OrthonormalBasis (Fin r) ℝ E := b₀.reindex e
  have hoVolume : MeasureTheory.volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [MeasureTheory.measureReal_def]
    have hfd : MeasureTheory.volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
      rw [MeasureTheory.measure_congr
        (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis MeasureTheory.volume)]
      exact o.volume_parallelepiped
    rw [hfd]
    simp
  have hcov : ZLattice.covolume (Submodule.span ℤ (Set.range b)) = |o.toBasis.det b| := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain
      (Submodule.span ℤ (Set.range b)) MeasureTheory.volume
      (ZSpan.isAddFundamentalDomain b MeasureTheory.volume),
      ZSpan.measureReal_fundamentalDomain b MeasureTheory.volume o.toBasis, hoVolume, mul_one]
  rw [hcov, sq_abs, o.toBasis.det_apply]
  rw [Matrix.gram_eq_conjTranspose_mul o b, Matrix.det_mul, Matrix.det_conjTranspose]
  have hm : o.toBasis.toMatrix b = Matrix.of fun i j => o.repr (b j) i := by
    ext i j
    rfl
  rw [hm]
  simp [pow_two]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BasisAxisNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped BigOperators

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def basisAxisScale (b : Basis I ℝ E) (i : I) : ℕ := ⌈‖b i‖⁻¹⌉₊

theorem basisAxisScale_pos (b : Basis I ℝ E) (i : I) : 0 < basisAxisScale b i := by
  apply Nat.ceil_pos.mpr
  exact inv_pos.mpr (norm_pos_iff.mpr (b.ne_zero i))

theorem basisAxisScale_eq_max (b : Basis I ℝ E) (i : I) :
    basisAxisScale b i = max 1 ⌈‖b i‖⁻¹⌉₊ := by
  exact (max_eq_right (basisAxisScale_pos b i)).symm

theorem basisAxisScale_mul_norm (b : Basis I ℝ E) (i : I) :
    1 ≤ (basisAxisScale b i : ℝ) * ‖b i‖ ∧
      (basisAxisScale b i : ℝ) * ‖b i‖ < ‖b i‖ + 1 := by
  have hpos : 0 < ‖b i‖ := norm_pos_iff.mpr (b.ne_zero i)
  have hlo := mul_le_mul_of_nonneg_right (Nat.le_ceil ‖b i‖⁻¹) hpos.le
  have hhi := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (inv_nonneg.mpr hpos.le)) hpos
  constructor
  · simpa only [basisAxisScale, inv_mul_cancel₀ hpos.ne'] using hlo
  · have he : (‖b i‖⁻¹ + 1) * ‖b i‖ = ‖b i‖ + 1 := by
      rw [add_mul, inv_mul_cancel₀ hpos.ne', one_mul, add_comm]
    simpa only [basisAxisScale, he] using hhi

noncomputable def normalizedAxisBasis (b : Basis I ℝ E) : Basis I ℝ E :=
  b.unitsSMul (fun i => Units.mk0 (basisAxisScale b i : ℝ)
    (Nat.cast_ne_zero.mpr (basisAxisScale_pos b i).ne'))

theorem normalizedAxisBasis_apply (b : Basis I ℝ E) (i : I) :
    normalizedAxisBasis b i = (basisAxisScale b i : ℝ) • b i := by
  simp only [normalizedAxisBasis, Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]

theorem normalizedAxisBasis_norm (b : Basis I ℝ E) (i : I) :
    ‖normalizedAxisBasis b i‖ = (basisAxisScale b i : ℝ) * ‖b i‖ := by
  rw [normalizedAxisBasis_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]

theorem normalizedAxisBasis_norm_bounds (b : Basis I ℝ E) {B : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ B) (i : I) :
    1 ≤ ‖normalizedAxisBasis b i‖ ∧ ‖normalizedAxisBasis b i‖ ≤ B + 1 := by
  rw [normalizedAxisBasis_norm]
  refine ⟨(basisAxisScale_mul_norm b i).1, ?_⟩
  have h := (basisAxisScale_mul_norm b i).2
  have hi := hb i
  linarith

variable [Fintype I]

theorem normalizedAxisBasis_coordinates (b : Basis I ℝ E) (x : E) (i : I) :
    (normalizedAxisBasis b).equivFun x i = b.equivFun x i / (basisAxisScale b i : ℝ) := by
  simp only [normalizedAxisBasis, Basis.equivFun_apply, Basis.repr_unitsSMul,
    Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_eq_mul, div_eq_mul_inv]
  exact mul_comm _ _

theorem normalizedAxisBasis_norm_product (b : Basis I ℝ E) :
    (∏ i, ‖normalizedAxisBasis b i‖) = (∏ i, (basisAxisScale b i : ℝ)) * ∏ i, ‖b i‖ := by
  simp only [normalizedAxisBasis_norm, Finset.prod_mul_distrib]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ModeShiftLengths
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def modeShiftLength (H T : ℝ) (stride : ℕ) : ℕ :=
  ⌊H / ((stride : ℝ) * T)⌋₊

theorem modeShiftLength_bounds {H T B : ℝ} {stride : ℕ}
    (hs : 0 < stride) (hT : 0 < T) (hB : 1 ≤ B)
    (hsize : (stride : ℝ) * T * (B + 1) ≤ H) :
    B ≤ (modeShiftLength H T stride : ℝ) ∧
      ((stride : ℝ) * T) * (modeShiftLength H T stride : ℝ) ≤ H ∧
      H ≤ (2 * T) * ((stride : ℝ) * (modeShiftLength H T stride : ℝ)) := by
  have hs' : 0 < (stride : ℝ) := by exact_mod_cast hs
  have hd : 0 < (stride : ℝ) * T := mul_pos hs' hT
  have hx : B + 1 ≤ H / ((stride : ℝ) * T) :=
    (le_div_iff₀ hd).mpr (by nlinarith [hsize])
  have hx0 : 0 ≤ H / ((stride : ℝ) * T) := by linarith
  have hf := Nat.lt_floor_add_one (H / ((stride : ℝ) * T))
  have hnb : B < (modeShiftLength H T stride : ℝ) := by
    dsimp [modeShiftLength]
    linarith
  have hu := (le_div_iff₀ hd).mp (Nat.floor_le hx0)
  have hl := (div_lt_iff₀ hd).mp hf
  have hn1 : 1 ≤ (modeShiftLength H T stride : ℝ) := hB.trans hnb.le
  have hprod := mul_le_mul_of_nonneg_left hn1 hd.le
  refine ⟨hnb.le, ?_, ?_⟩
  · change ((stride : ℝ) * T) * (⌊H / ((stride : ℝ) * T)⌋₊ : ℝ) ≤ H
    nlinarith [hu]
  · change H ≤ (2 * T) * ((stride : ℝ) * (⌊H / ((stride : ℝ) * T)⌋₊ : ℝ))
    dsimp [modeShiftLength] at hprod
    nlinarith [hl]

theorem exists_mode_shift_lengths {I K : Type*} (m : ℕ) {D T B ρ r : ℝ}
    (hT : 0 < T) (hB : 1 ≤ B) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (hmove : (m : ℝ) * D ≤ r * ρ * T)
    (H : I → ℝ) (stride : I → ℕ) (hs : ∀ j, 0 < stride j)
    (hsize : ∀ j, (stride j : ℝ) * T * (B + 1) ≤ H j)
    (V : K × I → ℝ) (hwidth : ∀ z, ρ * H z.2 ≤ V z) :
    ∃ N : I → ℕ, (∀ j, B ≤ (N j : ℝ)) ∧
      (∀ j, H j ≤ (2 * T) * ((stride j : ℝ) * (N j : ℝ))) ∧
      ∀ z, (m : ℝ) * D * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z := by
  let N := fun j => modeShiftLength (H j) T (stride j)
  have hn j := modeShiftLength_bounds (hs j) hT hB (hsize j)
  refine ⟨N, (fun j => (hn j).1), (fun j => (hn j).2.2), ?_⟩
  intro z
  have hn0 : 0 ≤ (stride z.2 : ℝ) * (N z.2 : ℝ) := by positivity
  calc
    _ ≤ (r * ρ * T) * ((stride z.2 : ℝ) * (N z.2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hmove hn0
    _ = (r * ρ) * (((stride z.2 : ℝ) * T) * (N z.2 : ℝ)) := by ring
    _ ≤ (r * ρ) * H z.2 := mul_le_mul_of_nonneg_left (hn z.2).2.1 (mul_nonneg hr hρ.le)
    _ = r * (ρ * H z.2) := by ring
    _ ≤ r * V z := mul_le_mul_of_nonneg_left (hwidth z) hr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ArrayFunctionalSection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def subspaceArrayFunctional {I J : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℝ) : (I → U) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, ∑ a, frequency i a * (x i).val a
  map_add' x y := by
    simp only [Pi.add_apply, Submodule.coe_add, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_left_comm]

theorem subspaceArrayFunctional_smul {I J : Type*} [Fintype I] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (frequency : Matrix I J ℝ) (r : ℝ) (x : I → U) :
    subspaceArrayFunctional U (r • frequency) x = r * subspaceArrayFunctional U frequency x := by
  change (∑ i, ∑ a, (r * frequency i a) * (x i).val a) = r * (∑ i, ∑ a, frequency i a * (x i).val a)
  simp only [Finset.mul_sum, mul_assoc]

theorem subspaceArrayFunctional_matrix {I S J : Type*} [Fintype I] [Fintype S] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (A : Matrix I S ℝ) (frequency : Matrix I J ℝ) (x : S → U) :
    subspaceArrayFunctional U frequency (matrixModuleAction A x) =
      subspaceArrayFunctional U (Aᵀ * frequency) x := by
  change (∑ i, ∑ a, frequency i a * (∑ s, A i s • x s).val a) =
    ∑ s, ∑ a, (∑ i, A i s * frequency i a) * (x s).val a
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∑ s, ∑ a, frequency i a * (A i s * (x s).val a) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ s, ∑ i, ∑ a, frequency i a * (A i s * (x s).val a) := Finset.sum_comm
    _ = ∑ s, ∑ a, ∑ i, frequency i a * (A i s * (x s).val a) := by
      apply Finset.sum_congr rfl
      intro s _
      exact Finset.sum_comm
    _ = _ := by simp only [mul_left_comm, mul_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem subspaceArrayFunctional_factor_section {I S J : Type*} [Fintype I] [Fintype S] [Fintype J]
    (U : Submodule ℝ (J → ℝ)) (E : Matrix S I ℝ) (T : Matrix I S ℝ)
    (hT : E * T * E = E) (frequency : Matrix I J ℝ)
    (M : (S → U) →ₗ[ℝ] ℝ)
    (hfactor : ∀ x, subspaceArrayFunctional U frequency x = M (matrixModuleAction E x))
    (x : I → U) :
    subspaceArrayFunctional U frequency x =
      subspaceArrayFunctional U (Tᵀ * frequency) (matrixModuleAction E x) := by
  rw [← subspaceArrayFunctional_matrix U T frequency]
  rw [hfactor, hfactor, matrixModuleAction_image_section E T hT]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeHyperplaneBasis
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def latticeHyperplane (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) : Submodule ℤ f.ker :=
  ZLattice.comap ℝ Λ f.ker.subtype

@[simp]
theorem mem_latticeHyperplane (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ) (x : f.ker) :
    x ∈ latticeHyperplane Λ f ↔ (x : E) ∈ Λ := Iff.rfl

noncomputable def hyperplaneRetraction (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) :
    E →ₗ[ℝ] f.ker where
  toFun x := ⟨x - f x • w, by simp only [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]⟩
  map_add' x y := by
    apply Subtype.ext
    change (x + y) - f (x + y) • w = (x - f x • w) + (y - f y • w)
    rw [map_add, add_smul]
    abel
  map_smul' a x := by
    apply Subtype.ext
    change a • x - f (a • x) • w = a • (x - f x • w)
    rw [map_smul, smul_eq_mul, smul_sub, smul_smul]

@[simp]
theorem hyperplaneRetraction_coe (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) (x : E) :
    (hyperplaneRetraction f w hw x : E) = x - f x • w := rfl

@[simp]
theorem hyperplaneRetraction_on_kernel (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) (x : f.ker) :
    hyperplaneRetraction f w hw (x : E) = x := by
  apply Subtype.ext
  simp only [hyperplaneRetraction_coe, LinearMap.mem_ker.mp x.property, zero_smul, sub_zero]

theorem hyperplaneRetraction_surjective (f : E →ₗ[ℝ] ℝ) (w : E) (hw : f w = 1) :
    Function.Surjective (hyperplaneRetraction f w hw) :=
  fun x => ⟨x, hyperplaneRetraction_on_kernel f w hw x⟩

theorem hyperplaneRetraction_mem (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (x : E) (hx : x ∈ Λ) :
    hyperplaneRetraction f w hw x ∈ latticeHyperplane Λ f := by
  change x - f x • w ∈ Λ
  obtain ⟨n, hn⟩ := hint x hx
  rw [hn]
  simpa only [Int.cast_smul_eq_zsmul] using Λ.sub_mem hx (Λ.smul_mem n hwΛ)

theorem latticeHyperplane_span_top (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    Submodule.span ℝ (latticeHyperplane Λ f : Set f.ker) = ⊤ := by
  let S := Submodule.span ℝ (latticeHyperplane Λ f : Set f.ker)
  have hall : ∀ x : E, hyperplaneRetraction f w hw x ∈ S := by
    intro x
    have hx : x ∈ Submodule.span ℝ (Λ : Set E) := by rw [hspan]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hyperplaneRetraction_mem Λ f hint w hwΛ hw x hx)
    | zero => simpa only [map_zero] using S.zero_mem
    | add x y hx hy hpx hpy => simpa only [map_add] using S.add_mem hpx hpy
    | smul a x hx hpx => simpa only [map_smul] using S.smul_mem a hpx
  apply top_le_iff.mp
  intro x hx
  simpa only [hyperplaneRetraction_on_kernel] using hall (x : E)

instance latticeHyperplane_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (f : E →ₗ[ℝ] ℝ) : DiscreteTopology (latticeHyperplane Λ f) :=
  ZLattice.comap_discreteTopology ℝ Λ (by fun_prop) Subtype.val_injective

theorem latticeHyperplane_isZLattice (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    IsZLattice ℝ (latticeHyperplane Λ f) :=
  ⟨latticeHyperplane_span_top Λ f (IsZLattice.span_top (K := ℝ)) hint w hwΛ hw⟩

theorem hyperplane_finrank [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] ℝ)
    (w : E) (hw : f w = 1) : Module.finrank ℝ f.ker + 1 = Module.finrank ℝ E := by
  have hsurj : Function.Surjective f := by
    intro a
    exact ⟨a • w, by simp only [map_smul, hw, smul_eq_mul, mul_one]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h
  omega

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def integralLatticeValue (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) : ℤ :=
  (hint x x.property).choose

theorem integralLatticeValue_cast (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) :
    (integralLatticeValue Λ f hint x : ℝ) = f (x : E) :=
  (hint x x.property).choose_spec.symm

noncomputable def integralLatticeCoordinate (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) : Λ →ₗ[ℤ] ℤ where
  toFun := integralLatticeValue Λ f hint
  map_add' x y := by
    apply Int.cast_injective (α := ℝ)
    simp only [Int.cast_add, integralLatticeValue_cast, Submodule.coe_add, map_add]
  map_smul' a x := by
    apply Int.cast_injective (α := ℝ)
    simp only [integralLatticeValue_cast, Submodule.coe_smul, map_zsmul, RingHom.id_apply,
      smul_eq_mul, Int.cast_mul, zsmul_eq_mul]

theorem integralLatticeCoordinate_cast (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) :
    (integralLatticeCoordinate Λ f hint x : ℝ) = f (x : E) :=
  integralLatticeValue_cast Λ f hint x

theorem integralLatticeCoordinate_eq_iff (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (x : Λ) (n : ℤ) :
    integralLatticeCoordinate Λ f hint x = n ↔ f (x : E) = (n : ℝ) := by
  rw [← integralLatticeCoordinate_cast Λ f hint x]
  exact Int.cast_inj.symm

theorem integralLatticeCoordinate_surjective (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    Function.Surjective (integralLatticeCoordinate Λ f hint) := by
  have hw' : integralLatticeCoordinate Λ f hint ⟨w, hwΛ⟩ = 1 :=
    (integralLatticeCoordinate_eq_iff Λ f hint ⟨w, hwΛ⟩ 1).mpr (by simpa using hw)
  intro n
  exact ⟨n • (⟨w, hwΛ⟩ : Λ), by rw [map_smul, hw']; simp⟩

end Erdos3

end

section

namespace Erdos3

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem lattice_gaussian_summable (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (x : E) :
    Summable (fun m : Λ => Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2)) := by
  let r : ℝ := -(Module.finrank ℤ Λ : ℝ) - 1
  have hr : r < -(Module.finrank ℤ Λ : ℝ) := by dsimp [r]; linarith
  have hs := ZLattice.summable_norm_sub_rpow Λ r hr x
  have hc : IsClosed (Λ : Set E) := @AddSubgroup.isClosed_of_discreteTopology E _ _ _ _
    Λ.toAddSubgroup (inferInstanceAs (DiscreteTopology Λ))
  have he : Topology.IsClosedEmbedding (fun m : Λ => (m : E) - x) := by
    exact (Homeomorph.subRight x).isClosedEmbedding.comp (Λ.isClosedEmbedding_subtype hc)
  have hn : Tendsto (fun m : Λ => ‖(m : E) - x‖) cofinite atTop :=
    tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding he
  have hd := (rexp_neg_quadratic_isLittleO_rpow_atTop
    (show -Real.pi * t < 0 by nlinarith [Real.pi_pos]) 0 r).isBigO.comp_tendsto hn
  have hsum := summable_of_isBigO hs hd
  simpa only [Function.comp_def, zero_mul, add_zero, norm_sub_rev] using hsum

noncomputable def latticeGaussianMass (Λ : Submodule ℤ E) (t : ℝ) (x : E) : ℝ :=
  ∑' m : Λ, Real.exp (-Real.pi * t * ‖x - (m : E)‖ ^ 2)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_nonneg (Λ : Submodule ℤ E) (t : ℝ) (x : E) :
    0 ≤ latticeGaussianMass Λ t x := tsum_nonneg (fun _ => (Real.exp_pos _).le)

theorem latticeGaussianMass_pos (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (x : E) : 0 < latticeGaussianMass Λ t x := by
  have h := (lattice_gaussian_summable Λ ht x).le_tsum (0 : Λ) (fun _ _ => (Real.exp_pos _).le)
  exact (Real.exp_pos _).trans_le h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_add_lattice (Λ : Submodule ℤ E) (t : ℝ) (x : E) (v : Λ) :
    latticeGaussianMass Λ t (x + (v : E)) = latticeGaussianMass Λ t x := by
  have h := (Equiv.addRight v).tsum_eq (fun m : Λ => Real.exp (-Real.pi * t * ‖x + (v : E) - (m : E)‖ ^ 2))
  simpa only [latticeGaussianMass, Equiv.coe_addRight, Submodule.coe_add, add_sub_add_right_eq_sub] using h.symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem latticeGaussianMass_eq_of_sub_mem (Λ : Submodule ℤ E) (t : ℝ) {x y : E}
    (hxy : x - y ∈ Λ) : latticeGaussianMass Λ t x = latticeGaussianMass Λ t y := by
  have h := latticeGaussianMass_add_lattice Λ t y ⟨x - y, hxy⟩
  simpa only [add_sub_cancel] using h

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def latticeHyperplaneRetraction (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) : Λ →ₗ[ℤ] latticeHyperplane Λ f where
  toFun x := ⟨hyperplaneRetraction f w hw x, hyperplaneRetraction_mem Λ f hint w hwΛ hw x x.property⟩
  map_add' x y := by
    apply Subtype.ext
    change hyperplaneRetraction f w hw ((x : E) + y) = _
    exact map_add (hyperplaneRetraction f w hw) (x : E) (y : E)
  map_smul' n x := by
    apply Subtype.ext
    change hyperplaneRetraction f w hw (n • (x : E)) = n • hyperplaneRetraction f w hw x
    exact map_zsmul (hyperplaneRetraction f w hw) n (x : E)

@[simp]
theorem latticeHyperplaneRetraction_coe (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (x : Λ) :
    (((latticeHyperplaneRetraction Λ f hint w hwΛ hw x : latticeHyperplane Λ f) : f.ker) : E) =
      (x : E) - f (x : E) • w := rfl

noncomputable def latticeHyperplaneSplit (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) :
    Λ ≃ₗ[ℤ] (latticeHyperplane Λ f × ℤ) :=
  { (latticeHyperplaneRetraction Λ f hint w hwΛ hw).prod (integralLatticeCoordinate Λ f hint) with
    invFun y := ⟨((y.1 : f.ker) : E) + y.2 • w,
      Λ.add_mem ((mem_latticeHyperplane Λ f (y.1 : f.ker)).mp y.1.property) (Λ.smul_mem y.2 hwΛ)⟩
    left_inv x := by
      apply Subtype.ext
      change (x : E) - f (x : E) • w + integralLatticeCoordinate Λ f hint x • w = (x : E)
      rw [← Int.cast_smul_eq_zsmul ℝ, integralLatticeCoordinate_cast]
      exact sub_add_cancel _ _
    right_inv y := by
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        change ((y.1 : f.ker) : E) + y.2 • w -
          f (((y.1 : f.ker) : E) + y.2 • w) • w = ((y.1 : f.ker) : E)
        have hy : f ((y.1 : f.ker) : E) = 0 := (y.1 : f.ker).property
        rw [map_add, map_zsmul, hy, hw, zero_add, zsmul_eq_mul, mul_one,
          Int.cast_smul_eq_zsmul]
        exact add_sub_cancel_right _ _
      · apply Int.cast_injective (α := ℝ)
        change (integralLatticeCoordinate Λ f hint _ : ℝ) = (y.2 : ℝ)
        rw [integralLatticeCoordinate_cast]
        change f (((y.1 : f.ker) : E) + y.2 • w) = (y.2 : ℝ)
        have hy : f ((y.1 : f.ker) : E) = 0 := (y.1 : f.ker).property
        simp only [map_add, map_zsmul, hy, hw, zero_add, zsmul_eq_mul, mul_one] }

theorem latticeHyperplaneSplit_symm_coe (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1) (y : latticeHyperplane Λ f × ℤ) :
    ((latticeHyperplaneSplit Λ f hint w hwΛ hw).symm y : E) =
      ((y.1 : f.ker) : E) + y.2 • w := rfl

end Erdos3

end

section

namespace Erdos3

theorem integer_functional_image_generator {M : Type*} [AddCommGroup M] [Module ℤ M]
    (f : M →ₗ[ℤ] ℤ) (hf : f ≠ 0) :
    ∃ (m : ℤ) (w : M), m ≠ 0 ∧ f w = m ∧ ∀ x, ∃ n : ℤ, f x = n * m := by
  let m := Submodule.IsPrincipal.generator f.range
  have hspan : Submodule.span ℤ {m} = f.range := Submodule.IsPrincipal.span_singleton_generator _
  obtain ⟨w, hw⟩ := Submodule.IsPrincipal.generator_mem f.range
  have hm : m ≠ 0 := by
    intro hm
    have hz : f.range = ⊥ := by rw [← hspan, hm]; simp
    exact hf (LinearMap.range_eq_bot.mp hz)
  refine ⟨m, w, hm, hw, ?_⟩
  intro x
  have hx : f x ∈ Submodule.span ℤ {m} := by rw [hspan]; exact ⟨x, rfl⟩
  obtain ⟨n, hn⟩ := Submodule.mem_span_singleton.mp hx
  exact ⟨n, (by simpa only [smul_eq_mul] using hn.symm)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integralLatticeCoordinate_ne_zero (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (hf : f ≠ 0) :
    integralLatticeCoordinate Λ f hint ≠ 0 := by
  intro hz
  apply hf
  apply LinearMap.ext_on hspan
  intro x hx
  have h := integralLatticeCoordinate_cast Λ f hint ⟨x, hx⟩
  rw [hz, LinearMap.zero_apply, Int.cast_zero] at h
  exact h.symm

theorem exists_primitive_lattice_functional (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ)) (hf : f ≠ 0) :
    ∃ (m : ℤ) (g : E →ₗ[ℝ] ℝ) (w : E), m ≠ 0 ∧
      f = (m : ℝ) • g ∧ (∀ x ∈ Λ, ∃ n : ℤ, g x = (n : ℝ)) ∧
      w ∈ Λ ∧ g w = 1 ∧ g.ker = f.ker := by
  obtain ⟨m, w, hm, hw, hmult⟩ := integer_functional_image_generator
    (integralLatticeCoordinate Λ f hint) (integralLatticeCoordinate_ne_zero Λ f hspan hint hf)
  let g : E →ₗ[ℝ] ℝ := (m : ℝ)⁻¹ • f
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hg (x : E) : g x = f x / m := by simp only [g, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hfw : f (w : E) = (m : ℝ) := by
    rw [← integralLatticeCoordinate_cast Λ f hint w, hw]
  refine ⟨m, g, w, hm, ?_, ?_, w.property, ?_, ?_⟩
  · ext x
    simp only [LinearMap.smul_apply, smul_eq_mul, hg]
    field_simp
  · intro x hx
    obtain ⟨n, hn⟩ := hmult ⟨x, hx⟩
    refine ⟨n, ?_⟩
    rw [hg, ← integralLatticeCoordinate_cast Λ f hint ⟨x, hx⟩, hn, Int.cast_mul]
    exact mul_div_cancel_right₀ (n : ℝ) hmR
  · rw [hg, hfw, div_self hmR]
  · ext x
    simp only [LinearMap.mem_ker, hg, div_eq_zero_iff, hmR, or_false]

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem gaussian_translate_bound (t R : ℝ) (ht : 0 ≤ t) (hR : 0 ≤ R)
    (x m : E) (hx : ‖x‖ ≤ R) :
    Real.exp (-Real.pi * t * ‖x - m‖ ^ 2) ≤
      Real.exp (Real.pi * t * R ^ 2) * Real.exp (-Real.pi * (t / 2) * ‖m‖ ^ 2) := by
  have htriangle : ‖m‖ ≤ ‖x - m‖ + ‖x‖ := by
    calc
      ‖m‖ = ‖(m - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖m - x‖ + ‖x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have hsquare : ‖m‖ ^ 2 ≤ 2 * ‖x - m‖ ^ 2 + 2 * R ^ 2 := by
    have hx0 := norm_nonneg x
    have hm0 := norm_nonneg m
    have hxm0 := norm_nonneg (x - m)
    nlinarith [sq_nonneg (‖x - m‖ - ‖x‖)]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le ht)
    (sub_nonneg.mpr hsquare)]

variable [FiniteDimensional ℝ E]

theorem continuousOn_latticeGaussianMass (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) (R : ℝ) (hR : 0 ≤ R) :
    ContinuousOn (latticeGaussianMass Λ t) (Metric.closedBall 0 R) := by
  have hs := (lattice_gaussian_summable Λ (half_pos ht) 0).mul_left
    (Real.exp (Real.pi * t * R ^ 2))
  apply continuousOn_tsum (fun _ => (by fun_prop : Continuous _).continuousOn) hs
  intro m x hx
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), zero_sub, norm_neg]
  exact gaussian_translate_bound t R ht.le hR x m (by simpa using hx)

theorem continuous_latticeGaussianMass (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    {t : ℝ} (ht : 0 < t) : Continuous (latticeGaussianMass Λ t) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (continuousOn_latticeGaussianMass Λ ht (‖x‖ + 1) (by positivity)).continuousAt
    (Metric.closedBall_mem_nhds_of_mem (by simp))

end Erdos3

end

section

namespace Erdos3

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def latticeHyperplaneBasis (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) : Module.Basis (ι ⊕ Unit) ℤ Λ :=
  (b.prod (Module.Basis.singleton Unit ℤ)).map
    (latticeHyperplaneSplit Λ f hint w hwΛ hw).symm

@[simp]
theorem latticeHyperplaneBasis_inl (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) (i : ι) :
    (latticeHyperplaneBasis Λ f hint w hwΛ hw b (Sum.inl i) : E) = (b i : f.ker) := by
  simp [latticeHyperplaneBasis, latticeHyperplaneSplit_symm_coe]

@[simp]
theorem latticeHyperplaneBasis_inr (Λ : Submodule ℤ E) (f : E →ₗ[ℝ] ℝ)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, f x = (n : ℝ))
    (w : E) (hwΛ : w ∈ Λ) (hw : f w = 1)
    (b : Module.Basis ι ℤ (latticeHyperplane Λ f)) (j : Unit) :
    (latticeHyperplaneBasis Λ f hint w hwΛ hw b (Sum.inr j) : E) = w := by
  simp [latticeHyperplaneBasis, latticeHyperplaneSplit_symm_coe]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.OrthogonalBasisChart
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {E : Type*} {n : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def orthogonalBasisCoordinates (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ) :
    E ≃ₗ[ℝ] W × (Fin n → ℝ) where
  toFun x := (W.orthogonalProjectionOnto x, b.equivFun (Wᗮ.orthogonalProjectionOnto x))
  invFun p := p.1.val + (b.equivFun.symm p.2).val
  left_inv x := by
    change W.starProjection x + (b.equivFun.symm (b.equivFun (Wᗮ.orthogonalProjectionOnto x))).val = x
    rw [LinearEquiv.symm_apply_apply]
    exact W.starProjection_add_starProjection_orthogonal x
  right_inv p := by
    apply Prod.ext
    · change W.orthogonalProjectionOnto (p.1.val + (b.equivFun.symm p.2).val) = p.1
      rw [map_add, W.orthogonalProjectionOnto_apply_of_mem_orthogonal
        (b.equivFun.symm p.2).property, add_zero]
      apply Subtype.ext
      exact W.starProjection_eq_self_iff.mpr p.1.property
    · change b.equivFun (Wᗮ.orthogonalProjectionOnto (p.1.val + (b.equivFun.symm p.2).val)) = p.2
      rw [map_add, W.orthogonalProjectionOnto_orthogonal_apply_eq_zero p.1.property, zero_add]
      have he : Wᗮ.orthogonalProjectionOnto (b.equivFun.symm p.2).val = b.equivFun.symm p.2 := by
        apply Subtype.ext
        exact Wᗮ.starProjection_eq_self_iff.mpr (b.equivFun.symm p.2).property
      rw [he, LinearEquiv.apply_symm_apply]
  map_add' x y := by
    apply Prod.ext <;> simp
  map_smul' a x := by
    apply Prod.ext <;> simp

noncomputable def orthogonalBasisChart (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ) :
    E ≃L[ℝ] W × (Fin n → ℝ) := (orthogonalBasisCoordinates W b).toContinuousLinearEquiv

theorem orthogonalBasisChart_apply (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ) (x : E) :
    orthogonalBasisChart W b x =
      (W.orthogonalProjectionOnto x, b.equivFun (Wᗮ.orthogonalProjectionOnto x)) := rfl

theorem orthogonalBasisChart_symm_apply (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ)
    (p : W × (Fin n → ℝ)) :
    (orthogonalBasisChart W b).symm p = p.1.val + (b.equivFun.symm p.2).val := rfl

theorem orthogonalBasisChart_norm_le (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖b.equivFun x‖ ≤ C * ‖x‖) (x : E) :
    ‖orthogonalBasisChart W b x‖ ≤ (1 + C) * ‖x‖ := by
  rw [orthogonalBasisChart_apply, Prod.norm_def]
  apply max_le
  · have h := W.norm_orthogonalProjectionOnto_apply_le x
    nlinarith [norm_nonneg x]
  · calc
      _ ≤ C * ‖Wᗮ.orthogonalProjectionOnto x‖ := hb _
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_left (Wᗮ.norm_orthogonalProjectionOnto_apply_le x) hC
      _ ≤ _ := by nlinarith [norm_nonneg x]

theorem orthogonalBasisChart_symm_norm_le (W : Submodule ℝ E) (b : Basis (Fin n) ℝ Wᗮ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ‖b.equivFun.symm x‖ ≤ C * ‖x‖)
    (p : W × (Fin n → ℝ)) :
    ‖(orthogonalBasisChart W b).symm p‖ ≤ (1 + C) * ‖p‖ := by
  rw [orthogonalBasisChart_symm_apply]
  calc
    _ ≤ ‖p.1‖ + ‖b.equivFun.symm p.2‖ := norm_add_le _ _
    _ ≤ ‖p.1‖ + C * ‖p.2‖ := by gcongr; exact hb _
    _ ≤ ‖p‖ + C * ‖p‖ := by gcongr; exact norm_fst_le p; exact norm_snd_le p
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SplitSurjectionBasis
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

def splitSurjectionEquiv (q : E →ₗ[R] F) (s : F →ₗ[R] E)
    (hs : ∀ x, q (s x) = x) : (LinearMap.ker q × F) ≃ₗ[R] E where
  toFun p := p.1.val + s p.2
  invFun x := (⟨x - s (q x), by rw [LinearMap.mem_ker, map_sub, hs, sub_self]⟩, q x)
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change p.1.val + s p.2 - s (q (p.1.val + s p.2)) = p.1.val
      rw [map_add, show q p.1.val = 0 from p.1.property, hs, zero_add, add_sub_cancel_right]
    · change q (p.1.val + s p.2) = p.2
      rw [map_add, show q p.1.val = 0 from p.1.property, hs, zero_add]
  right_inv x := sub_add_cancel x (s (q x))
  map_add' x y := by
    change x.1.val + y.1.val + s (x.2 + y.2) = (x.1.val + s x.2) + (y.1.val + s y.2)
    rw [map_add]
    abel
  map_smul' a x := by
    change a • x.1.val + s (a • x.2) = a • (x.1.val + s x.2)
    rw [map_smul, smul_add]

@[simp] theorem splitSurjectionEquiv_apply (q : E →ₗ[R] F) (s : F →ₗ[R] E)
    (hs : ∀ x, q (s x) = x) (p : LinearMap.ker q × F) :
    splitSurjectionEquiv q s hs p = p.1.val + s p.2 := rfl

theorem exists_basis_of_surjection [Projective R F] {α β : Type*}
    (q : E →ₗ[R] F) (hq : Function.Surjective q)
    (bK : Basis α R (LinearMap.ker q)) (bI : Basis β R F) :
    ∃ b : Basis (α ⊕ β) R E,
      (∀ i, b (Sum.inl i) = (bK i).val) ∧ (∀ j, q (b (Sum.inr j)) = bI j) := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hret : ∀ x, q (s x) = x := fun x => LinearMap.congr_fun hs x
  let b := (bK.prod bI).map (splitSurjectionEquiv q s hret)
  refine ⟨b, ?_, ?_⟩
  · intro i
    simp [b]
  · intro j
    simp [b, hret]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LinearDerivativeRemoval
noncomputable section
namespace OAI

section

namespace Erdos3

variable {R E K : Type*} [Field R] [AddCommGroup E] [Module R E]
  [AddCommGroup K] [Module R K]

theorem linear_action_triple {G : Type*} [Group G] (ρ : G →* (E ≃ₗ[R] E))
    (a b c : G) (x : E) : ρ (a * b * c) x = ρ a (ρ b (ρ c x)) := by
  rw [map_mul, map_mul]
  rfl

theorem linear_cocycle_triple {G : Type*} [Group G] (ρ : G →* (E ≃ₗ[R] E))
    (Y : G → E) (hY : ∀ a b, Y (a * b) = Y a + ρ a (Y b)) (a b c : G) :
    Y (a * b * c) = Y a + ρ a (Y b) + ρ a (ρ b (Y c)) := by
  rw [hY, hY, map_mul]
  rfl

theorem linear_derivative_remove (a b f g : E ≃ₗ[R] E)
    (hcomp : ∀ x, f x = a (g (b x)))
    (y ya yn yb s r z : E)
    (hprod : y = ya + a yn + a (g yb)) (hsystem : y = s + f r + z) :
    yn = a.symm (s - ya) + g (b r - yb) + a.symm z := by
  apply a.injective
  simp only [map_add, map_sub, LinearEquiv.apply_symm_apply]
  calc
    a yn = y - ya - a (g yb) := by rw [hprod]; abel
    _ = _ := by rw [hsystem, hcomp]; abel

theorem linear_lift_remove (a b f g : E ≃ₗ[R] E)
    (hcomp : ∀ x, f x = a (g (b x))) (S T : K →ₗ[R] E)
    (hST : S = f.toLinearMap.comp T) :
    a.symm.toLinearMap.comp S = g.toLinearMap.comp (b.toLinearMap.comp T) := by
  apply LinearMap.ext
  intro x
  change a.symm (S x) = g (b (T x))
  rw [hST]
  change a.symm (f (T x)) = _
  rw [hcomp, LinearEquiv.symm_apply_apply]

theorem linear_derivative_absorb (f : E →ₗ[R] E) (S T : K →ₗ[R] E)
    (hST : S = f.comp T) (y s r : E) (k ks kr : K)
    (hsystem : y = s + f r + S k) :
    y = (s - S ks) + f (r - T kr) + S (k + ks + kr) := by
  rw [hsystem]
  simp only [map_add, map_sub]
  have hkr : S kr = f (T kr) := DFunLike.congr_fun hST kr
  rw [hkr]
  abel

theorem horizontal_lift_remove {H : Type*} [AddCommGroup H] [Module R H]
    (P : E →ₗ[R] H) (a b : E ≃ₗ[R] E)
    (ha : ∀ x, P (a x) = P x) (hb : ∀ x, P (b x) = P x)
    (S T : K →ₗ[R] E) (ι : K →ₗ[R] H)
    (hS : P.comp S = ι) (hT : P.comp T = ι) :
    P.comp (a.symm.toLinearMap.comp S) = ι ∧
      P.comp (b.toLinearMap.comp T) = ι := by
  constructor
  · apply LinearMap.ext
    intro x
    change P (a.symm (S x)) = ι x
    have h := ha (a.symm (S x))
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm.trans (DFunLike.congr_fun hS x)
  · apply LinearMap.ext
    intro x
    change P (b (T x)) = ι x
    rw [hb]
    exact DFunLike.congr_fun hT x

theorem horizontal_derivative_absorb {H : Type*} [AddCommGroup H] [Module R H]
    (P : E →ₗ[R] H) (S T : K →ₗ[R] E) (ι : K →ₗ[R] H)
    (hS : P.comp S = ι) (hT : P.comp T = ι)
    (s r : E) (ks kr : K) (u v : H)
    (hs : P s = u + ι ks) (hr : P r = v + ι kr) :
    P (s - S ks) = u ∧ P (r - T kr) = v := by
  constructor
  · rw [map_sub, hs, show P (S ks) = ι ks from DFunLike.congr_fun hS ks]
    abel
  · rw [map_sub, hr, show P (T kr) = ι kr from DFunLike.congr_fun hT kr]
    abel

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GaussianPerturbation
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_sq_le_four_add_dilated_norm_sq (x y : E) {ε : ℝ}
    (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hxy : ‖x - y‖ ≤ ε) :
    ‖x‖ ^ 2 ≤ 4 + ‖(1 + ε) • y‖ ^ 2 := by
  have hnorm : ‖x‖ ≤ ε + ‖y‖ := by
    calc
      ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ ε + ‖y‖ := add_le_add hxy le_rfl
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + ε)]
  by_cases hx : ‖x‖ ≤ 2
  · nlinarith [norm_nonneg x, sq_nonneg ((1 + ε) * ‖y‖)]
  · have hlarge : 2 < ‖x‖ := lt_of_not_ge hx
    have hc : 0 ≤ ε * (‖x‖ - 1 - ε) := mul_nonneg hε (by linarith)
    have hm := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ 1 + ε by linarith)
    have hbound : ‖x‖ ≤ (1 + ε) * ‖y‖ := by nlinarith only [hc, hm]
    nlinarith only [hbound, sq_nonneg ((1 + ε) * ‖y‖ - ‖x‖), norm_nonneg x]

theorem gaussian_perturbation_lower (x y : E) {ε : ℝ}
    (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hxy : ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * Real.exp (-Real.pi * ‖(1 + ε) • y‖ ^ 2) ≤
      Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left (norm_sq_le_four_add_dilated_norm_sq x y hε hεone hxy)
    Real.pi_pos.le
  nlinarith only [hm]

theorem gaussian_orbit_perturbation_lower (α β m : E) {N k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hclose : (N : ℝ) ^ k * ‖α - β‖ ≤ ε)
    (n : ℤ) (hn : |n| ≤ (N : ℤ)) :
    Real.exp (-4 * Real.pi) *
        Real.exp (-Real.pi * ‖(1 + ε) • ((n : ℝ) ^ k • β - m)‖ ^ 2) ≤
      Real.exp (-Real.pi * ‖(n : ℝ) ^ k • α - m‖ ^ 2) := by
  apply gaussian_perturbation_lower _ _ hε hεone
  have hid : ((n : ℝ) ^ k • α - m) - ((n : ℝ) ^ k • β - m) =
      (n : ℝ) ^ k • (α - β) := by module
  rw [hid, norm_smul, Real.norm_eq_abs, abs_pow]
  have hnR : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hnR k) (norm_nonneg _)).trans hclose

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.BasisSurjectionSection
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {R E F I : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
    [AddCommMonoid F] [Module R F]

noncomputable def basisSurjectionSection (q : E →ₗ[R] F) (hq : Function.Surjective q)
    (b : Basis I R F) : F →ₗ[R] E :=
  b.constr R (fun i => (hq (b i)).choose)

theorem basisSurjectionSection_rightInverse (q : E →ₗ[R] F) (hq : Function.Surjective q)
    (b : Basis I R F) (x : F) : q (basisSurjectionSection q hq b x) = x := by
  have he : q.comp (basisSurjectionSection q hq b) = LinearMap.id := by
    apply b.ext
    intro i
    change q (b.constr R (fun j => (hq (b j)).choose) (b i)) = b i
    rw [b.constr_basis]
    exact (hq (b i)).choose_spec
  exact LinearMap.congr_fun he x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.GaussianScaledShortVectorBound
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem latticeGaussianMass_ge_multiples (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (ξ : E) (hξΛ : ξ ∈ Λ) (hξ : ξ ≠ 0) (M : ℕ) (hM : (M : ℝ) * ‖ξ‖ ≤ 1) :
    ((M : ℝ) + 1) * Real.exp (-Real.pi) ≤ latticeGaussianMass Λ 1 0 := by
  classical
  let v : ℕ → Λ := fun n => n • (⟨ξ, hξΛ⟩ : Λ)
  have hv (n : ℕ) : (v n : E) = (n : ℝ) • ξ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact map_nsmul Λ.subtype n ⟨ξ, hξΛ⟩
  have hinj : Function.Injective v := by
    intro n m h
    have he := congrArg (fun x : Λ => (x : E)) h
    rw [hv, hv] at he
    exact Nat.cast_injective (smul_left_injective ℝ hξ he)
  have hterm (n : ℕ) (hn : n ∈ Finset.range (M + 1)) :
      Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * 1 * ‖(0 : E) - (v n : E)‖ ^ 2) := by
    have hnM : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hnorm : ‖(0 : E) - (v n : E)‖ ≤ 1 := by
      rw [zero_sub, norm_neg, hv, norm_smul, Real.norm_natCast]
      exact (mul_le_mul_of_nonneg_right hnM (norm_nonneg ξ)).trans hM
    apply Real.exp_le_exp.mpr
    have hsq : ‖(0 : E) - (v n : E)‖ ^ 2 ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hnorm
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsq)]
  have hsum := Finset.sum_le_sum hterm
  have hbound := (lattice_gaussian_summable Λ (show (0 : ℝ) < 1 by norm_num) 0).sum_le_tsum
    ((Finset.range (M + 1)).image v) (fun _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hbound
  have hcount : (∑ _n ∈ Finset.range (M + 1), Real.exp (-Real.pi)) =
      ((M : ℝ) + 1) * Real.exp (-Real.pi) := by simp
  rw [hcount] at hsum
  exact hsum.trans hbound

theorem latticeGaussianMass_mul_norm_ge (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (ξ : E) (hξΛ : ξ ∈ Λ) (hξ : ξ ≠ 0) :
    Real.exp (-Real.pi) ≤ ‖ξ‖ * latticeGaussianMass Λ 1 0 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let M := ⌊‖ξ‖⁻¹⌋₊
  have hM : (M : ℝ) * ‖ξ‖ ≤ 1 := by
    calc
      _ ≤ ‖ξ‖⁻¹ * ‖ξ‖ := mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hn.le)) hn.le
      _ = 1 := inv_mul_cancel₀ hn.ne'
  have hmass := latticeGaussianMass_ge_multiples Λ ξ hξΛ hξ M hM
  have hlarge : 1 ≤ ‖ξ‖ * ((M : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one ‖ξ‖⁻¹).le hn.le
    rw [mul_inv_cancel₀ hn.ne'] at h
    exact h
  calc
    _ ≤ (‖ξ‖ * ((M : ℝ) + 1)) * Real.exp (-Real.pi) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hlarge
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hmass hn.le]

theorem latticeGaussianMass_controls_integer_factor (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (ξ ζ : E) (hζΛ : ζ ∈ Λ) (hζ : ζ ≠ 0) (m : ℤ) (hξ : ξ = (m : ℝ) • ζ) :
    |(m : ℝ)| ≤ Real.exp Real.pi * ‖ξ‖ * latticeGaussianMass Λ 1 0 := by
  have hnorm : ‖ξ‖ = |(m : ℝ)| * ‖ζ‖ := by rw [hξ, norm_smul, Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left (latticeGaussianMass_mul_norm_ge Λ ζ hζΛ hζ)
    (abs_nonneg (m : ℝ))
  have hexp : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos Real.pi).le
  have hl : Real.exp Real.pi * (|(m : ℝ)| * Real.exp (-Real.pi)) = |(m : ℝ)| := by
    calc
      _ = |(m : ℝ)| * (Real.exp Real.pi * Real.exp (-Real.pi)) := by ring
      _ = _ := by rw [hexp, mul_one]
  rw [hl] at hh
  rw [hnorm]
  simpa only [mul_assoc] using hh

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem latticeGaussianMass_ge_multiples_at_temperature
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (ξ : E) (hξΛ : ξ ∈ Λ) (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) (M : ℕ) (hM : (M : ℝ) * (Real.sqrt t * ‖ξ‖) ≤ 1) :
    ((M : ℝ) + 1) * Real.exp (-Real.pi) ≤ latticeGaussianMass Λ t 0 := by
  classical
  let v : ℕ → Λ := fun n => n • (⟨ξ, hξΛ⟩ : Λ)
  have hv (n : ℕ) : (v n : E) = (n : ℝ) • ξ := by
    rw [Nat.cast_smul_eq_nsmul]
    exact map_nsmul Λ.subtype n ⟨ξ, hξΛ⟩
  have hinj : Function.Injective v := by
    intro n m h
    have he := congrArg (fun x : Λ => (x : E)) h
    rw [hv, hv] at he
    exact Nat.cast_injective (smul_left_injective ℝ hξ he)
  have hterm (n : ℕ) (hn : n ∈ Finset.range (M + 1)) :
      Real.exp (-Real.pi) ≤ Real.exp (-Real.pi * t * ‖(0 : E) - (v n : E)‖ ^ 2) := by
    have hnM : (n : ℝ) ≤ M := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hnorm : Real.sqrt t * ‖(0 : E) - (v n : E)‖ ≤ 1 := by
      rw [zero_sub, norm_neg, hv, norm_smul, Real.norm_natCast]
      calc
        _ = (n : ℝ) * (Real.sqrt t * ‖ξ‖) := by ring
        _ ≤ (M : ℝ) * (Real.sqrt t * ‖ξ‖) :=
          mul_le_mul_of_nonneg_right hnM (by positivity)
        _ ≤ 1 := hM
    have hsq := pow_le_one₀ (by positivity : 0 ≤ Real.sqrt t * ‖(0 : E) - (v n : E)‖) hnorm (n := 2)
    rw [mul_pow, Real.sq_sqrt ht.le] at hsq
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsq)]
  have hsum := Finset.sum_le_sum hterm
  have hbound := (lattice_gaussian_summable Λ ht 0).sum_le_tsum
    ((Finset.range (M + 1)).image v) (fun _ _ => (Real.exp_pos _).le)
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hbound
  have hcount : (∑ _n ∈ Finset.range (M + 1), Real.exp (-Real.pi)) =
      ((M : ℝ) + 1) * Real.exp (-Real.pi) := by simp
  rw [hcount] at hsum
  exact hsum.trans hbound

theorem latticeGaussianMass_mul_scaled_norm_ge
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (ξ : E) (hξΛ : ξ ∈ Λ) (hξ : ξ ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    Real.exp (-Real.pi) ≤ (Real.sqrt t * ‖ξ‖) * latticeGaussianMass Λ t 0 := by
  have hn : 0 < Real.sqrt t * ‖ξ‖ := mul_pos (Real.sqrt_pos.mpr ht) (norm_pos_iff.mpr hξ)
  let M := ⌊(Real.sqrt t * ‖ξ‖)⁻¹⌋₊
  have hM : (M : ℝ) * (Real.sqrt t * ‖ξ‖) ≤ 1 := by
    calc
      _ ≤ (Real.sqrt t * ‖ξ‖)⁻¹ * (Real.sqrt t * ‖ξ‖) :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (inv_nonneg.mpr hn.le)) hn.le
      _ = 1 := inv_mul_cancel₀ hn.ne'
  have hmass := latticeGaussianMass_ge_multiples_at_temperature Λ ξ hξΛ hξ ht M hM
  have hlarge : 1 ≤ (Real.sqrt t * ‖ξ‖) * ((M : ℝ) + 1) := by
    have h := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (Real.sqrt t * ‖ξ‖)⁻¹).le hn.le
    rw [mul_inv_cancel₀ hn.ne'] at h
    exact h
  calc
    _ ≤ ((Real.sqrt t * ‖ξ‖) * ((M : ℝ) + 1)) * Real.exp (-Real.pi) :=
      le_mul_of_one_le_left (Real.exp_pos _).le hlarge
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hmass hn.le]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SignedSplitCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {R E F I J : Type*} [Ring R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] [Fintype I] [Fintype J]

noncomputable def signedSplitCoordinates (q : E →ₗ[R] F) (s : F →ₗ[R] E)
    (hs : ∀ x, q (s x) = x) (bK : Basis I R (LinearMap.ker q)) (bI : Basis J R F) :
    E ≃ₗ[R] (J → R) × (I → R) :=
  (splitSurjectionEquiv q s hs).symm.trans
    ((bK.equivFun.prodCongr bI.equivFun).trans
      ((LinearEquiv.prodComm R (I → R) (J → R)).trans
        ((LinearEquiv.neg R : (J → R) ≃ₗ[R] (J → R)).prodCongr
          (LinearEquiv.refl R (I → R)))))

theorem signedSplitCoordinates_fst (q : E →ₗ[R] F) (s : F →ₗ[R] E)
    (hs : ∀ x, q (s x) = x) (bK : Basis I R (LinearMap.ker q)) (bI : Basis J R F) (x : E) :
    (signedSplitCoordinates q s hs bK bI x).1 = -(bI.equivFun (q x)) := rfl

theorem signedSplitCoordinates_symm_apply (q : E →ₗ[R] F) (s : F →ₗ[R] E)
    (hs : ∀ x, q (s x) = x) (bK : Basis I R (LinearMap.ker q)) (bI : Basis J R F)
    (z : J → R) (w : I → R) :
    (signedSplitCoordinates q s hs bK bI).symm (z, w) =
      (bK.equivFun.symm w).val - s (bI.equivFun.symm z) := by
  change (bK.equivFun.symm w).val + s (bI.equivFun.symm (-z)) = _
  rw [map_neg, map_neg, sub_eq_add_neg]

theorem signedSplitCoordinates_reconstruction (q : E →ₗ[R] F) (s : F →ₗ[R] E)
    (hs : ∀ x, q (s x) = x) (bK : Basis I R (LinearMap.ker q)) (bI : Basis J R F) (x : E) :
    x + s (bI.equivFun.symm (signedSplitCoordinates q s hs bK bI x).1) =
      (bK.equivFun.symm (signedSplitCoordinates q s hs bK bI x).2).val := by
  have h := signedSplitCoordinates_symm_apply q s hs bK bI
    (signedSplitCoordinates q s hs bK bI x).1 (signedSplitCoordinates q s hs bK bI x).2
  change (signedSplitCoordinates q s hs bK bI).symm
    (signedSplitCoordinates q s hs bK bI x) = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact eq_sub_iff_add_eq.mp h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.GramBasisChange
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem gram_det_basis_change {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis ι ℝ E) (v : ι → E) :
    (Matrix.gram ℝ v).det = (b.det v) ^ 2 * (Matrix.gram ℝ b).det := by
  classical
  let o : OrthonormalBasis ι ℝ E := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_fin] using finrank_eq_card_basis b))
  have hd (w : ι → E) : (Matrix.gram ℝ w).det = (o.toBasis.toMatrix w).det ^ 2 := by
    rw [Matrix.gram_eq_conjTranspose_mul o w, Matrix.det_mul, Matrix.det_conjTranspose]
    have he : o.toBasis.toMatrix w = Matrix.of (fun i j => o.repr (w j) i) := by
      ext i j
      rfl
    rw [he]
    simp [pow_two]
  rw [hd v, hd b, b.det_apply, ← o.toBasis.toMatrix_mul_toMatrix b v, Matrix.det_mul]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LatticeGaussianTemperature
noncomputable section
namespace OAI

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem latticeGaussianMass_stability (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (x y : E) {ε : ℝ} (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hxy : ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * latticeGaussianMass Λ ((1 + ε) ^ 2) y ≤
      latticeGaussianMass Λ 1 x := by
  unfold latticeGaussianMass
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _
    ((lattice_gaussian_summable Λ (sq_pos_of_pos (by linarith)) y).mul_left _)
    (lattice_gaussian_summable Λ (by norm_num) x)
  intro m
  have he : ‖(x - (m : E)) - (y - (m : E))‖ ≤ ε := by
    simpa only [sub_sub_sub_cancel_right] using hxy
  have h := gaussian_perturbation_lower (x - (m : E)) (y - (m : E)) hε hεone he
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + ε), mul_pow] at h
  convert h using 1 <;> congr 2 <;> ring

theorem latticeGaussianMass_orbit_stability (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (α β : E) {N k : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (hεone : ε ≤ 1) (hclose : (N : ℝ) ^ k * ‖α - β‖ ≤ ε)
    (n : ℤ) (hn : |n| ≤ (N : ℤ)) :
    Real.exp (-4 * Real.pi) * latticeGaussianMass Λ ((1 + ε) ^ 2) ((n : ℝ) ^ k • β) ≤
      latticeGaussianMass Λ 1 ((n : ℝ) ^ k • α) := by
  apply latticeGaussianMass_stability Λ _ _ hε hεone
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_pow]
  have hnR : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hnR k) (norm_nonneg _)).trans hclose

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gaussian_perturbation_at_temperature (x y : E) {t ε : ℝ}
    (ht : 0 ≤ t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hxy : Real.sqrt t * ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * Real.exp (-Real.pi * (t * (1 + ε) ^ 2) * ‖y‖ ^ 2) ≤
      Real.exp (-Real.pi * t * ‖x‖ ^ 2) := by
  have he : ‖Real.sqrt t • x - Real.sqrt t • y‖ ≤ ε := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t)]
    exact hxy
  have h := gaussian_perturbation_lower (Real.sqrt t • x) (Real.sqrt t • y) hε hεone he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg t),
    abs_of_nonneg (show 0 ≤ 1 + ε by linarith), mul_pow, Real.sq_sqrt ht] at h
  rw [show -Real.pi * (t * (1 + ε) ^ 2) * ‖y‖ ^ 2 =
    -Real.pi * ((1 + ε) ^ 2 * (t * ‖y‖ ^ 2)) by ring,
    show -Real.pi * t * ‖x‖ ^ 2 = -Real.pi * (t * ‖x‖ ^ 2) by ring]
  exact h

variable [FiniteDimensional ℝ E]

theorem latticeGaussianMass_temperature_stability (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (x y : E) {t ε : ℝ} (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hxy : Real.sqrt t * ‖x - y‖ ≤ ε) :
    Real.exp (-4 * Real.pi) * latticeGaussianMass Λ (t * (1 + ε) ^ 2) y ≤
      latticeGaussianMass Λ t x := by
  unfold latticeGaussianMass
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum _
    ((lattice_gaussian_summable Λ (mul_pos ht (sq_pos_of_pos (by linarith))) y).mul_left _)
    (lattice_gaussian_summable Λ ht x)
  intro m
  apply gaussian_perturbation_at_temperature _ _ ht.le hε hεone
  simpa only [sub_sub_sub_cancel_right] using hxy

theorem latticeGaussianMass_temperature_orbit_stability (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (α β : E) {N k : ℕ} {t ε : ℝ}
    (ht : 0 < t) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hclose : Real.sqrt t * ((N : ℝ) ^ k * ‖α - β‖) ≤ ε)
    (n : ℤ) (hn : |n| ≤ (N : ℤ)) :
    Real.exp (-4 * Real.pi) * latticeGaussianMass Λ (t * (1 + ε) ^ 2) ((n : ℝ) ^ k • β) ≤
      latticeGaussianMass Λ t ((n : ℝ) ^ k • α) := by
  apply latticeGaussianMass_temperature_stability Λ _ _ ht hε hεone
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_pow]
  have hnR : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast hn
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) hnR k) (norm_nonneg _)) (Real.sqrt_nonneg t)).trans hclose

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.FiniteLatticeBasis
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def finiteLatticeBasis {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Module.Basis (Fin (Module.finrank ℝ E)) ℤ Λ :=
  (Module.Free.chooseBasis ℤ Λ).reindex (Fintype.equivOfCardEq
    (by rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, Fintype.card_fin]))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuotientTranslatePartition
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem additiveFundamentalDomain_op {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    (Γ : AddSubgroup E) {F : Set E} {μ : Measure E}
    (hF : IsAddFundamentalDomain Γ F μ) : IsAddFundamentalDomain Γ.op F μ := by
  have h := hF.preimage_of_equiv (MeasurePreserving.id μ).quasiMeasurePreserving
    (Γ.equivOp.bijective) (fun g x => ?_)
  · exact h
  · change x + (g : E) = (g : E) + x
    exact add_comm _ _

end Erdos3

end

section

namespace Erdos3

open MeasureTheory Set
open scoped Pointwise

theorem quotient_preimage_image_vadd {E : Type*} [AddCommGroup E]
    (Γ : AddSubgroup E) (A : Set E) :
    (QuotientAddGroup.mk : E → E ⧸ Γ) ⁻¹'
      ((QuotientAddGroup.mk : E → E ⧸ Γ) '' A) = ⋃ g : Γ, g +ᵥ A := by
  rw [QuotientAddGroup.preimage_image_mk_eq_iUnion_image]
  congr 1
  funext g
  change (fun x : E => x + g.val) '' A = (fun x : E => g.val + x) '' A
  simp only [add_comm]

theorem quotient_injective_translates_disjoint {E : Type*} [AddCommGroup E]
    (Γ : AddSubgroup E) {A : Set E}
    (hA : InjOn (QuotientAddGroup.mk : E → E ⧸ Γ) A) :
    Pairwise (fun g h : Γ => Disjoint (g +ᵥ A) (h +ᵥ A)) := by
  intro g h hgh
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha, hga⟩ ⟨b, hb, hhb⟩
  change g.val + a = x at hga
  change h.val + b = x at hhb
  have hg0 : QuotientAddGroup.mk' Γ g.val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr g.property
  have hh0 : QuotientAddGroup.mk' Γ h.val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr h.property
  have hab : a = b := hA ha hb (by
    have he := congrArg (QuotientAddGroup.mk' Γ) (hga.trans hhb.symm)
    simpa only [map_add, hg0, hh0, zero_add, QuotientAddGroup.mk'_apply] using he)
  subst b
  exact hgh (Subtype.ext (add_right_cancel (hga.trans hhb.symm)))

theorem quotient_injective_lift_measure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (Γ : AddSubgroup E) [Countable Γ]
    (ν : Measure E) [ν.IsAddLeftInvariant]
    {F A : Set E} (hF : IsAddFundamentalDomain Γ F ν) (hFm : MeasurableSet F)
    (hAm : MeasurableSet A) (hA : InjOn (QuotientAddGroup.mk : E → E ⧸ Γ) A) :
    ν (((QuotientAddGroup.mk : E → E ⧸ Γ) ⁻¹'
      ((QuotientAddGroup.mk : E → E ⧸ Γ) '' A)) ∩ F) = ν A := by
  rw [quotient_preimage_image_vadd, Set.iUnion_inter]
  rw [measure_iUnion]
  · exact (hF.measure_eq_tsum A).symm
  · intro g h hgh
    exact (quotient_injective_translates_disjoint Γ hA hgh).mono inter_subset_left inter_subset_left
  · intro g
    exact (hAm.const_vadd g).inter hFm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OrthogonalBlockGram
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

theorem basis_inr_repr_zero_of_mem_inl_span
    {α β E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Basis (α ⊕ β) ℝ E) {x : E}
    (hx : x ∈ Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))) (j : β) :
    b.repr x (Sum.inr j) = 0 := by
  classical
  have hle : Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i))) ≤
      LinearMap.ker (b.coord (Sum.inr j)) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    simp
  exact hle hx

theorem gram_det_orthogonal_block
    {α β E : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : Basis (α ⊕ β) ℝ E) :
    let U := Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))
    (Matrix.gram ℝ b).det = (Matrix.gram ℝ (fun i : α => b (Sum.inl i))).det *
      (Matrix.gram ℝ (fun j : β => b (Sum.inr j) - U.starProjection (b (Sum.inr j)))).det := by
  classical
  let U := Submodule.span ℝ (Set.range (fun i : α => b (Sum.inl i)))
  let w : β → E := fun j => b (Sum.inr j) - U.starProjection (b (Sum.inr j))
  let g : (α ⊕ β) → E := Sum.elim (fun i => b (Sum.inl i)) w
  let C : Matrix α β ℝ := fun i j => -b.repr (U.starProjection (b (Sum.inr j))) (Sum.inl i)
  have hz (i j : β) : b.repr (U.starProjection (b (Sum.inr j))) (Sum.inr i) = 0 :=
    basis_inr_repr_zero_of_mem_inl_span b (U.starProjection_apply_mem _) i
  have hM : b.toMatrix g = Matrix.fromBlocks 1 C 0 1 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change b.repr (b (Sum.inl j)) (Sum.inl i) = (1 : Matrix α α ℝ) i j
        simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
      | inr j =>
        change b.repr (w j) (Sum.inl i) = C i j
        simp [w, C]
    | inr i =>
      cases j with
      | inl j =>
        change b.repr (b (Sum.inl j)) (Sum.inr i) = 0
        simp
      | inr j =>
        change b.repr (w j) (Sum.inr i) = (1 : Matrix β β ℝ) i j
        simp [w, hz, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have hdet : b.det g = 1 := by
    rw [b.det_apply, hM, Matrix.det_fromBlocks_zero₂₁]
    simp
  have hgram : (Matrix.gram ℝ g).det = (Matrix.gram ℝ b).det := by
    rw [gram_det_basis_change b g, hdet, one_pow, one_mul]
  have horth (i : α) (j : β) : inner ℝ (b (Sum.inl i)) (w j) = 0 := by
    have hi : b (Sum.inl i) ∈ U := Submodule.subset_span ⟨i, rfl⟩
    exact Submodule.inner_right_of_mem_orthogonal hi
      (Submodule.sub_starProjection_mem_orthogonal (K := U) (b (Sum.inr j)))
  have hblock : Matrix.gram ℝ g = Matrix.fromBlocks
      (Matrix.gram ℝ (fun i : α => b (Sum.inl i))) 0 0 (Matrix.gram ℝ w) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => exact horth i j
    | inr i =>
      cases j with
      | inl j =>
        change inner ℝ (w i) (b (Sum.inl j)) = 0
        rw [real_inner_comm]
        exact horth j i
      | inr j => rfl
  rw [← hgram, hblock, Matrix.det_fromBlocks_zero₂₁]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.OrthogonalSection
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_orthogonal_section
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] (π : E →ₗ[ℝ] F) (hπ : Function.Surjective π) :
    ∃ L : F →ₗ[ℝ] E, (∀ y, π (L y) = y) ∧
      ∀ x, L (π x) = x - (LinearMap.ker π).starProjection x := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hπ)
  have hret : ∀ y, π (s y) = y := fun y => LinearMap.congr_fun hs y
  let K := LinearMap.ker π
  let L : F →ₗ[ℝ] E := (LinearMap.id - K.starProjection.toLinearMap).comp s
  have hL (y : F) : L y = s y - K.starProjection (s y) := rfl
  have hzero (x : E) : π (K.starProjection x) = 0 := K.starProjection_apply_mem x
  have hright (y : F) : π (L y) = y := by rw [hL, map_sub, hret, hzero, sub_zero]
  have horth (y : F) : L y ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (s y)
  refine ⟨L, hright, ?_⟩
  intro x
  let w := x - K.starProjection x
  have hw : w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hpw : π w = π x := by change π (x - K.starProjection x) = π x; rw [map_sub, hzero, sub_zero]
  have hk : L (π x) - w ∈ K := by
    change π (L (π x) - w) = 0
    rw [map_sub, hright, hpw, sub_self]
  have ho : L (π x) - w ∈ Kᗮ := Kᗮ.sub_mem (horth _) hw
  have hz : inner ℝ (L (π x) - w) (L (π x) - w) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hk ho
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InactiveAxisScale
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def inactiveSideLength (h K q : ℕ) : ℕ :=
  if 2 * q ≤ K then Nat.nthRoot h (K / q) else 1

def inactivePrincipalCoefficient (K q : ℕ) : ℤ := if 2 * q ≤ K then 1 else 0

theorem inactiveSideLength_pos {h K q : ℕ} (hh : 0 < h) (hq : 0 < q) :
    0 < inactiveSideLength h K q := by
  by_cases hlarge : 2 * q ≤ K
  · have hdiv : 2 ≤ K / q := (Nat.le_div_iff_mul_le hq).mpr hlarge
    have hroot : 1 ≤ Nat.nthRoot h (K / q) :=
      (Nat.le_nthRoot_iff hh.ne').mpr (by simpa only [one_pow] using (by omega : 1 ≤ K / q))
    simpa [inactiveSideLength, hlarge, Nat.succ_le_iff] using hroot
  · simp [inactiveSideLength, hlarge]

theorem inactiveSideLength_power {h K q : ℕ} (hh : 0 < h) (hlarge : 2 * q ≤ K) :
    inactiveSideLength h K q ^ h ≤ K / q := by
  simpa [inactiveSideLength, hlarge] using (Nat.pow_nthRoot_le (.inl hh.ne') : Nat.nthRoot h (K / q) ^ h ≤ K / q)

theorem inactiveSideLength_le {h K q L : ℕ} (hh : 0 < h) (hL : 0 < L)
    (hK : K ≤ L ^ h) : inactiveSideLength h K q ≤ L := by
  by_cases hlarge : 2 * q ≤ K
  · apply (Nat.pow_left_strictMono hh.ne').le_iff_le.mp
    exact (inactiveSideLength_power hh hlarge).trans ((Nat.div_le_self K q).trans hK)
  · simpa [inactiveSideLength, hlarge] using (show 1 ≤ L by omega)

theorem inactiveSideLength_lower_power {h K q : ℕ} (hh : 0 < h) (hq : 0 < q)
    (hlarge : 2 * q ≤ K) : K < q * 2 ^ h * inactiveSideLength h K q ^ h := by
  have hpos := inactiveSideLength_pos (K := K) hh hq
  have hnext : K / q < (inactiveSideLength h K q + 1) ^ h := by
    simpa [inactiveSideLength, hlarge] using Nat.lt_pow_nthRoot_add_one hh.ne' (K / q)
  have hdiv : K < q * (K / q + 1) := by
    have hm := Nat.mod_lt K hq
    have he := Nat.mod_add_div K q
    nlinarith
  calc
    K < q * (K / q + 1) := hdiv
    _ ≤ q * (inactiveSideLength h K q + 1) ^ h :=
      Nat.mul_le_mul_left q (Nat.succ_le_of_lt hnext)
    _ ≤ q * (2 * inactiveSideLength h K q) ^ h := by gcongr; omega
    _ = _ := by rw [mul_pow]; ring

theorem inactivePrincipal_small {K q : ℕ} (hsmall : K < 2 * q) :
    inactivePrincipalCoefficient K q = 0 := by
  simp [inactivePrincipalCoefficient, not_le.mpr hsmall]

theorem inactivePrincipal_large {K q : ℕ} (hlarge : 2 * q ≤ K) :
    inactivePrincipalCoefficient K q = 1 := by
  simp [inactivePrincipalCoefficient, hlarge]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ExponentialBohrVolume
noncomputable section
namespace OAI

section

namespace Erdos3

open AddChar Finset
open scoped BigOperators

namespace CyclicBohr

variable {N : ℕ} [NeZero N]

noncomputable def character (r : ZMod N) : AddChar (ZMod N) ℂ :=
  AddChar.zmodAddEquiv r

@[simp] lemma character_zero (r : ZMod N) : character r 0 = 1 := by
  exact AddChar.map_zero_eq_one _

@[simp] lemma character_add (r x y : ZMod N) :
    character r (x + y) = character r x * character r y := by
  exact AddChar.map_add_eq_mul _ _ _

@[simp] lemma norm_character (r x : ZMod N) : ‖character r x‖ = 1 := by
  simp [character]

lemma character_comm (r x : ZMod N) : character r x = character x r := by
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective r
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  change (↑(AddChar.zmod N (r : ZMod N) (x : ZMod N)) : ℂ) =
    ↑(AddChar.zmod N (x : ZMod N) (r : ZMod N))
  rw [AddChar.zmod_intCast, AddChar.zmod_intCast]
  congr 1
  ring_nf
  rfl

@[simp] lemma character_zero_index (x : ZMod N) : character 0 x = 1 := by
  rw [character_comm, character_zero]

@[simp] lemma character_add_index (r s x : ZMod N) :
    character (r + s) x = character r x * character s x := by
  rw [character_comm, character_add, character_comm x r, character_comm x s]

lemma norm_one_sub_mul_of_norm_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖1 - a * b‖ ≤ ‖1 - a‖ + ‖1 - b‖ := by
  calc
    ‖1 - a * b‖ = ‖(1 - a) + a * (1 - b)‖ := by ring_nf
    _ ≤ ‖1 - a‖ + ‖a * (1 - b)‖ := norm_add_le _ _
    _ ≤ ‖1 - a‖ + ‖1 - b‖ := by
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha)

structure Set (N : ℕ) [NeZero N] where
  frequencies : Finset (ZMod N)
  radius : ℝ
  radius_nonneg : 0 ≤ radius

namespace Set

noncomputable def carrier (B : Set N) : Finset (ZMod N) :=
  Finset.univ.filter fun x ↦
    ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius

instance : Membership (ZMod N) (Set N) := ⟨fun B x ↦ x ∈ B.carrier⟩

@[simp] lemma mem_carrier {B : Set N} {x : ZMod N} :
    x ∈ B.carrier ↔
      ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius := by
  simp [carrier]

lemma mem_iff {B : Set N} {x : ZMod N} :
    x ∈ B ↔ ∀ r ∈ B.frequencies, ‖1 - character r x‖ ≤ B.radius :=
  mem_carrier

def rank (B : Set N) : ℕ := B.frequencies.card

def dilate (ρ : ℝ) (B : Set N) : Set N where
  frequencies := B.frequencies
  radius := |ρ| * B.radius
  radius_nonneg := mul_nonneg (abs_nonneg _) B.radius_nonneg

def ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) : Set N where
  frequencies := Γ
  radius := ρ
  radius_nonneg := hρ

def meet (B C : Set N) : Set N where
  frequencies := B.frequencies ∪ C.frequencies
  radius := min B.radius C.radius
  radius_nonneg := le_min B.radius_nonneg C.radius_nonneg

@[simp] lemma frequencies_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).frequencies = Γ := rfl

@[simp] lemma radius_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).radius = ρ := rfl

@[simp] lemma rank_ofFrequencies (Γ : Finset (ZMod N)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (ofFrequencies Γ ρ hρ).rank = Γ.card := rfl

@[simp] lemma frequencies_meet (B C : Set N) :
    (B.meet C).frequencies = B.frequencies ∪ C.frequencies := rfl

@[simp] lemma radius_meet (B C : Set N) :
    (B.meet C).radius = min B.radius C.radius := rfl

lemma rank_meet_le (B C : Set N) : (B.meet C).rank ≤ B.rank + C.rank := by
  exact Finset.card_union_le _ _

@[simp] lemma frequencies_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).frequencies = B.frequencies := rfl

@[simp] lemma radius_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).radius = |ρ| * B.radius := rfl

@[simp] lemma rank_dilate (ρ : ℝ) (B : Set N) :
    (B.dilate ρ).rank = B.rank := rfl

@[simp] lemma zero_mem (B : Set N) : (0 : ZMod N) ∈ B := by
  rw [mem_iff]
  intro r hr
  simp [B.radius_nonneg]

lemma carrier_nonempty (B : Set N) : B.carrier.Nonempty :=
  ⟨0, B.zero_mem⟩

lemma card_pos (B : Set N) : 0 < B.carrier.card :=
  Finset.card_pos.mpr B.carrier_nonempty

lemma neg_mem_iff (B : Set N) (x : ZMod N) : -x ∈ B ↔ x ∈ B := by
  rw [mem_iff, mem_iff]
  have hnorm (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
    simpa using (RCLike.norm_conj (1 - z))
  constructor
  · intro h r hr
    have hr' := h r hr
    rw [AddChar.map_neg_eq_conj, hnorm] at hr'
    exact hr'
  · intro h r hr
    rw [AddChar.map_neg_eq_conj, hnorm]
    exact h r hr

lemma add_mem_of_mem {B₁ B₂ B₃ : Set N}
    (hfreq₁ : B₃.frequencies ⊆ B₁.frequencies)
    (hfreq₂ : B₃.frequencies ⊆ B₂.frequencies)
    (hradius : B₁.radius + B₂.radius ≤ B₃.radius)
    {x y : ZMod N} (hx : x ∈ B₁) (hy : y ∈ B₂) : x + y ∈ B₃ := by
  rw [mem_iff] at hx hy ⊢
  intro r hr
  calc
    ‖1 - character r (x + y)‖ =
        ‖1 - character r x * character r y‖ := by rw [character_add]
    _ ≤ ‖1 - character r x‖ + ‖1 - character r y‖ :=
      norm_one_sub_mul_of_norm_le_one (by rw [norm_character])
    _ ≤ B₁.radius + B₂.radius := add_le_add (hx r (hfreq₁ hr)) (hy r (hfreq₂ hr))
    _ ≤ B₃.radius := hradius

lemma add_mem_dilate {B : Set N} {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    {x y : ZMod N} (hx : x ∈ B.dilate ρ) (hy : y ∈ B.dilate σ) :
    x + y ∈ B.dilate (ρ + σ) := by
  apply add_mem_of_mem (B₁ := B.dilate ρ) (B₂ := B.dilate σ)
      (B₃ := B.dilate (ρ + σ))
  · simp
  · simp
  · simp [abs_of_nonneg hρ, abs_of_nonneg hσ, abs_of_nonneg (add_nonneg hρ hσ), add_mul]
  · exact hx
  · exact hy

lemma sub_mem_dilate {B : Set N} {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    {x y : ZMod N} (hx : x ∈ B.dilate ρ) (hy : y ∈ B.dilate σ) :
    x - y ∈ B.dilate (ρ + σ) := by
  rw [sub_eq_add_neg]
  apply add_mem_dilate hρ hσ hx
  exact (B.dilate σ).neg_mem_iff y |>.2 hy

lemma carrier_mono {B₁ B₂ : Set N} (hfreq : B₂.frequencies ⊆ B₁.frequencies)
    (hradius : B₁.radius ≤ B₂.radius) : B₁.carrier ⊆ B₂.carrier := by
  intro x hx
  rw [mem_carrier] at hx ⊢
  intro r hr
  exact (hx r (hfreq hr)).trans hradius

lemma carrier_meet_subset_left (B C : Set N) : (B.meet C).carrier ⊆ B.carrier := by
  apply carrier_mono
  · exact Finset.subset_union_left
  · exact min_le_left _ _

lemma carrier_meet_subset_right (B C : Set N) : (B.meet C).carrier ⊆ C.carrier := by
  apply carrier_mono
  · exact Finset.subset_union_right
  · exact min_le_right _ _

lemma dilate_mono (B : Set N) {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) :
    (B.dilate ρ).carrier ⊆ (B.dilate σ).carrier := by
  apply carrier_mono
  · simp
  · have hσ : 0 ≤ σ := hρ.trans hρσ
    simp only [radius_dilate, ge_iff_le]
    rw [abs_of_nonneg hρ, abs_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_right hρσ B.radius_nonneg

lemma carrier_eq_univ_of_two_le_radius (B : Set N) (hB : 2 ≤ B.radius) :
    B.carrier = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  rw [mem_carrier]
  intro r hr
  calc
    ‖1 - character r x‖ ≤ ‖(1 : ℂ)‖ + ‖character r x‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_character]; norm_num
    _ ≤ B.radius := hB

@[simp] lemma dilate_one (B : Set N) : B.dilate 1 = B := by
  cases B
  simp [dilate]

@[simp] lemma dilate_dilate (B : Set N) (s t : ℝ) :
    (B.dilate s).dilate t = B.dilate (t * s) := by
  cases B
  simp [dilate, abs_mul, mul_assoc]

end Set
end CyclicBohr
end Erdos3

end

section

namespace Erdos3

open AddChar Finset
open scoped BigOperators

namespace CyclicBohr

variable {N : ℕ} [NeZero N]

lemma norm_sub_le_abs_arg_sub_of_norm_eq_one {z w : ℂ}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ≤ |z.arg - w.arg| := by
  have hzexp : Complex.exp (z.arg * Complex.I) = z := by
    calc
      Complex.exp (z.arg * Complex.I) =
          ‖z‖ * Complex.exp (z.arg * Complex.I) := by simp [hz]
      _ = z := Complex.norm_mul_exp_arg_mul_I z
  have hwexp : Complex.exp (w.arg * Complex.I) = w := by
    calc
      Complex.exp (w.arg * Complex.I) =
          ‖w‖ * Complex.exp (w.arg * Complex.I) := by simp [hw]
      _ = w := Complex.norm_mul_exp_arg_mul_I w
  calc
    ‖z - w‖ =
        ‖Complex.exp (z.arg * Complex.I) - Complex.exp (w.arg * Complex.I)‖ := by
      rw [hzexp, hwexp]
    _ =
        ‖Complex.exp (w.arg * Complex.I) *
          (Complex.exp ((z.arg - w.arg) * Complex.I) - 1)‖ := by
      congr 1
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      ring
    _ = ‖Complex.exp ((z.arg - w.arg) * Complex.I) - 1‖ := by
      rw [norm_mul, Complex.norm_exp]
      simp
    _ ≤ |z.arg - w.arg| := by
      simpa [mul_comm, Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := z.arg - w.arg))

noncomputable def scaledArg (m : ℕ) (z : ℂ) : ℝ :=
  (z.arg + Real.pi) * m / (2 * Real.pi)

lemma scaledArg_nonneg (m : ℕ) (z : ℂ) : 0 ≤ scaledArg m z := by
  unfold scaledArg
  have hz : 0 ≤ z.arg + Real.pi := by linarith [Complex.neg_pi_lt_arg z]
  positivity

lemma scaledArg_le (m : ℕ) (z : ℂ) : scaledArg m z ≤ m := by
  unfold scaledArg
  have hz : z.arg + Real.pi ≤ 2 * Real.pi := by
    linarith [Complex.arg_le_pi z]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [div_le_iff₀ hpi]
  nlinarith

noncomputable def argBin (m : ℕ) (z : ℂ) : Fin (m + 1) :=
  ⟨⌊scaledArg m z⌋₊, by
    rw [Nat.floor_lt' (Nat.add_one_ne_zero m)]
    exact (scaledArg_le m z).trans_lt (by exact_mod_cast Nat.lt_succ_self m)⟩

lemma abs_scaledArg_sub_lt_one_of_argBin_eq {m : ℕ} {z w : ℂ}
    (hbin : argBin m z = argBin m w) :
    |scaledArg m z - scaledArg m w| < 1 := by
  have hfloor : ⌊scaledArg m z⌋₊ = ⌊scaledArg m w⌋₊ :=
    congrArg Fin.val hbin
  have hfloorR : (⌊scaledArg m z⌋₊ : ℝ) = ⌊scaledArg m w⌋₊ := by
    exact_mod_cast hfloor
  have hzlow : (⌊scaledArg m z⌋₊ : ℝ) ≤ scaledArg m z :=
    Nat.floor_le (scaledArg_nonneg m z)
  have hwlow : (⌊scaledArg m w⌋₊ : ℝ) ≤ scaledArg m w :=
    Nat.floor_le (scaledArg_nonneg m w)
  have hzup : scaledArg m z < (⌊scaledArg m z⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hwup : scaledArg m w < (⌊scaledArg m w⌋₊ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  rw [abs_lt]
  constructor <;> nlinarith

lemma abs_arg_sub_lt_of_argBin_eq {m : ℕ} (hm : 0 < m) {z w : ℂ}
    (hbin : argBin m z = argBin m w) :
    |z.arg - w.arg| < 2 * Real.pi / m := by
  have h := abs_scaledArg_sub_lt_one_of_argBin_eq hbin
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi : 0 < 2 * Real.pi := by positivity
  have hscale :
      |scaledArg m z - scaledArg m w| =
        |z.arg - w.arg| * (m : ℝ) / (2 * Real.pi) := by
    have heq : scaledArg m z - scaledArg m w =
        (z.arg - w.arg) * (m : ℝ) / (2 * Real.pi) := by
      unfold scaledArg
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos hmR, abs_of_pos hpi]
  rw [hscale] at h
  rw [lt_div_iff₀ hmR]
  exact (div_lt_one hpi).mp h

noncomputable def argumentCode (B : Set N) (m : ℕ) (x : ZMod N) :
    (r : ↥B.frequencies) → Fin (m + 1) :=
  fun r ↦ argBin m (character r.1 x)

@[simp] lemma card_argumentCodeSpace (B : Set N) (m : ℕ) :
    Fintype.card ((r : ↥B.frequencies) → Fin (m + 1)) =
      (m + 1) ^ B.rank := by
  simp [Set.rank]

lemma norm_one_sub_character_sub (r x y : ZMod N) :
    ‖1 - character r (x - y)‖ = ‖character r x - character r y‖ := by
  have hy : character r y ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_character]; norm_num)
  rw [AddChar.map_sub_eq_div, one_sub_div hy, norm_div, norm_character]
  simp [norm_sub_rev]

lemma sub_mem_of_argumentCode_eq (B : Set N) {m : ℕ} (hm : 0 < m)
    (hwidth : 2 * Real.pi / m ≤ B.radius) {x y : ZMod N}
    (hcode : argumentCode B m x = argumentCode B m y) :
    x - y ∈ B := by
  rw [Set.mem_iff]
  intro r hr
  have hbin : argBin m (character r x) = argBin m (character r y) := by
    exact congrFun hcode ⟨r, hr⟩
  calc
    ‖1 - character r (x - y)‖ = ‖character r x - character r y‖ :=
      norm_one_sub_character_sub r x y
    _ ≤ |(character r x).arg - (character r y).arg| :=
      norm_sub_le_abs_arg_sub_of_norm_eq_one (norm_character r x) (norm_character r y)
    _ ≤ 2 * Real.pi / m := (abs_arg_sub_lt_of_argBin_eq hm hbin).le
    _ ≤ B.radius := hwidth

theorem natDiv_codeCard_le_card_carrier (B : Set N) {m : ℕ} (hm : 0 < m)
    (hwidth : 2 * Real.pi / m ≤ B.radius) :
    N / (m + 1) ^ B.rank ≤ B.carrier.card := by
  let Q := (r : ↥B.frequencies) → Fin (m + 1)
  let code : ZMod N → Q := argumentCode B m
  have hQ : Fintype.card Q = (m + 1) ^ B.rank := by
    simpa [Q] using card_argumentCodeSpace B m
  have hpigeon : Fintype.card Q * (N / Fintype.card Q) ≤
      Fintype.card (ZMod N) := by
    rw [ZMod.card]
    exact Nat.mul_div_le N (Fintype.card Q)
  obtain ⟨q, hq⟩ :=
    Fintype.exists_le_card_fiber_of_mul_le_card (f := code) hpigeon
  let S : Finset (ZMod N) := Finset.univ.filter fun x ↦ code x = q
  have hScard : N / Fintype.card Q ≤ S.card := by
    simpa [S] using hq
  by_cases hzero : N / Fintype.card Q = 0
  · rw [hQ] at hzero
    rw [hzero]
    exact Nat.zero_le _
  have hSnonempty : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le
    (Nat.pos_of_ne_zero hzero) hScard)
  obtain ⟨x₀, hx₀⟩ := hSnonempty
  let e : ZMod N ↪ ZMod N := (Equiv.subRight x₀).toEmbedding
  have hmap : S.map e ⊆ B.carrier := by
    intro z hz
    rw [Finset.mem_map] at hz
    obtain ⟨x, hxS, rfl⟩ := hz
    have hcodex : code x = q := by simpa [S] using hxS
    have hcodex₀ : code x₀ = q := by simpa [S] using hx₀
    exact sub_mem_of_argumentCode_eq B hm hwidth (hcodex.trans hcodex₀.symm)
  calc
    N / (m + 1) ^ B.rank = N / Fintype.card Q := by rw [hQ]
    _ ≤ S.card := hScard
    _ = (S.map e).card := (Finset.card_map e).symm
    _ ≤ B.carrier.card := Finset.card_le_card hmap

lemma abs_arg_character_le_two_radius (B : Set N) {x r : ZMod N}
    (hx : x ∈ B) (hr : r ∈ B.frequencies) :
    |(character r x).arg| ≤ 2 * B.radius := by
  have hnorm := Set.mem_iff.mp hx r hr
  have hangle := Complex.angle_le_mul_norm_sub
    (norm_character r x) (by norm_num : ‖(1 : ℂ)‖ = 1)
  calc
    |(character r x).arg| = InnerProductGeometry.angle (character r x) 1 :=
      (Complex.angle_one_right (norm_ne_zero_iff.mp (by
        rw [norm_character]
        norm_num))).symm
    _ ≤ Real.pi / 2 * ‖character r x - 1‖ := hangle
    _ = Real.pi / 2 * ‖1 - character r x‖ := by rw [norm_sub_rev]
    _ ≤ Real.pi / 2 * B.radius :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ 2 * B.radius := by
      apply mul_le_mul_of_nonneg_right _ B.radius_nonneg
      linarith [Real.pi_lt_four]

noncomputable def localScaledArg (B : Set N) (z : ℂ) : ℝ :=
  2 * (z.arg + 2 * B.radius) / B.radius

lemma localScaledArg_nonneg (B : Set N) {x r : ZMod N}
    (hB : 0 < B.radius) (hx : x ∈ B) (hr : r ∈ B.frequencies) :
    0 ≤ localScaledArg B (character r x) := by
  have harg := abs_arg_character_le_two_radius B hx hr
  rw [abs_le] at harg
  unfold localScaledArg
  have hsum : 0 ≤ (character r x).arg + 2 * B.radius := by linarith [harg.1]
  exact div_nonneg (mul_nonneg (by norm_num) hsum) hB.le

lemma localScaledArg_le_eight (B : Set N) {x r : ZMod N}
    (hB : 0 < B.radius) (hx : x ∈ B) (hr : r ∈ B.frequencies) :
    localScaledArg B (character r x) ≤ 8 := by
  have harg := abs_arg_character_le_two_radius B hx hr
  rw [abs_le] at harg
  unfold localScaledArg
  rw [div_le_iff₀ hB]
  linarith

noncomputable def localArgBin (B : Set N) (hB : 0 < B.radius)
    (x : ↥B.carrier) (r : ↥B.frequencies) : Fin 9 :=
  ⟨⌊localScaledArg B (character r.1 x.1)⌋₊, by
    rw [Nat.floor_lt' (by norm_num : (9 : ℕ) ≠ 0)]
    exact (localScaledArg_le_eight B hB x.2 r.2).trans_lt (by norm_num)⟩

noncomputable def localArgumentCode (B : Set N) (hB : 0 < B.radius)
    (x : ↥B.carrier) : (r : ↥B.frequencies) → Fin 9 :=
  fun r ↦ localArgBin B hB x r

@[simp] lemma card_localArgumentCodeSpace (B : Set N) :
    Fintype.card ((r : ↥B.frequencies) → Fin 9) = 9 ^ B.rank := by
  simp [Set.rank]

lemma abs_localScaledArg_sub_lt_one_of_localArgBin_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    {r : ↥B.frequencies}
    (hbin : localArgBin B hB x r = localArgBin B hB y r) :
    |localScaledArg B (character r.1 x.1) -
      localScaledArg B (character r.1 y.1)| < 1 := by
  have hfloor :
      ⌊localScaledArg B (character r.1 x.1)⌋₊ =
        ⌊localScaledArg B (character r.1 y.1)⌋₊ :=
    congrArg Fin.val hbin
  have hfloorR :
      (⌊localScaledArg B (character r.1 x.1)⌋₊ : ℝ) =
        ⌊localScaledArg B (character r.1 y.1)⌋₊ := by
    exact_mod_cast hfloor
  have hxlow :
      (⌊localScaledArg B (character r.1 x.1)⌋₊ : ℝ) ≤
        localScaledArg B (character r.1 x.1) :=
    Nat.floor_le (localScaledArg_nonneg B hB x.2 r.2)
  have hylow :
      (⌊localScaledArg B (character r.1 y.1)⌋₊ : ℝ) ≤
        localScaledArg B (character r.1 y.1) :=
    Nat.floor_le (localScaledArg_nonneg B hB y.2 r.2)
  have hxup := Nat.lt_floor_add_one
    (localScaledArg B (character r.1 x.1))
  have hyup := Nat.lt_floor_add_one
    (localScaledArg B (character r.1 y.1))
  rw [abs_lt]
  constructor <;> nlinarith

lemma abs_arg_sub_lt_half_radius_of_localArgBin_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    {r : ↥B.frequencies}
    (hbin : localArgBin B hB x r = localArgBin B hB y r) :
    |(character r.1 x.1).arg - (character r.1 y.1).arg| < B.radius / 2 := by
  have h := abs_localScaledArg_sub_lt_one_of_localArgBin_eq B hB hbin
  have hscale :
      |localScaledArg B (character r.1 x.1) -
        localScaledArg B (character r.1 y.1)| =
      2 * |(character r.1 x.1).arg - (character r.1 y.1).arg| / B.radius := by
    have heq :
        localScaledArg B (character r.1 x.1) -
          localScaledArg B (character r.1 y.1) =
        2 * ((character r.1 x.1).arg - (character r.1 y.1).arg) /
          B.radius := by
      unfold localScaledArg
      ring
    rw [heq, abs_div, abs_mul, abs_of_pos hB]
    norm_num
  rw [hscale] at h
  rw [div_lt_iff₀ hB] at h
  linarith

lemma sub_mem_half_dilate_of_localArgumentCode_eq
    (B : Set N) (hB : 0 < B.radius) {x y : ↥B.carrier}
    (hcode : localArgumentCode B hB x = localArgumentCode B hB y) :
    x.1 - y.1 ∈ B.dilate (1 / 2 : ℝ) := by
  rw [Set.mem_iff]
  intro r hr
  have hbin : localArgBin B hB x ⟨r, hr⟩ =
      localArgBin B hB y ⟨r, hr⟩ := congrFun hcode ⟨r, hr⟩
  calc
    ‖1 - character r (x.1 - y.1)‖ =
        ‖character r x.1 - character r y.1‖ :=
      norm_one_sub_character_sub r x.1 y.1
    _ ≤ |(character r x.1).arg - (character r y.1).arg| :=
      norm_sub_le_abs_arg_sub_of_norm_eq_one
        (norm_character r x.1) (norm_character r y.1)
    _ ≤ B.radius / 2 :=
      (abs_arg_sub_lt_half_radius_of_localArgBin_eq B hB hbin).le
    _ = (B.dilate (1 / 2 : ℝ)).radius := by
      simp [div_eq_mul_inv, mul_comm]

theorem card_carrier_le_nine_pow_rank_mul_card_half
    (B : Set N) (hB : 0 < B.radius) :
    B.carrier.card ≤ 9 ^ B.rank * (B.dilate (1 / 2 : ℝ)).carrier.card := by
  let Q := (r : ↥B.frequencies) → Fin 9
  let code : ↥B.carrier → Q := localArgumentCode B hB
  have hQ : Fintype.card Q = 9 ^ B.rank := by
    simpa [Q] using card_localArgumentCodeSpace B
  have hmain : Fintype.card ↥B.carrier ≤
      Fintype.card Q * (B.dilate (1 / 2 : ℝ)).carrier.card := by
    by_contra hbound
    rw [not_le] at hbound
    obtain ⟨q, hq⟩ :=
      Fintype.exists_lt_card_fiber_of_mul_lt_card (f := code) hbound
    let S : Finset ↥B.carrier := Finset.univ.filter fun x ↦ code x = q
    have hScard : (B.dilate (1 / 2 : ℝ)).carrier.card < S.card := by
      simpa [S] using hq
    have hSnonempty : S.Nonempty := Finset.card_pos.mp
      (lt_of_le_of_lt (Nat.zero_le _) hScard)
    obtain ⟨x₀, hx₀⟩ := hSnonempty
    let e : ↥B.carrier ↪ ZMod N :=
      ⟨fun x ↦ x.1 - x₀.1, by
        intro x y hxy
        apply Subtype.ext
        exact (Equiv.subRight x₀.1).injective hxy⟩
    have hmap : S.map e ⊆ (B.dilate (1 / 2 : ℝ)).carrier := by
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨x, hxS, rfl⟩ := hz
      have hcodex : code x = q := by simpa [S] using hxS
      have hcodex₀ : code x₀ = q := by simpa [S] using hx₀
      exact sub_mem_half_dilate_of_localArgumentCode_eq B hB
        (hcodex.trans hcodex₀.symm)
    have hle : S.card ≤ (B.dilate (1 / 2 : ℝ)).carrier.card := by
      calc
        S.card = (S.map e).card := (Finset.card_map e).symm
        _ ≤ (B.dilate (1 / 2 : ℝ)).carrier.card := Finset.card_le_card hmap
    omega
  rw [hQ] at hmain
  have hcardcoe : Fintype.card ↥B.carrier = B.carrier.card :=
    Fintype.card_coe B.carrier
  rw [hcardcoe] at hmain
  exact hmain

end CyclicBohr
end Erdos3

end

section

namespace Erdos3.CyclicBohr.Set

open scoped BigOperators

variable {N : ℕ} [NeZero N]

lemma norm_one_sub_prod_le_sum {ι : Type*}
    (s : Finset ι) (f : ι → ℂ) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖1 - ∏ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖1 - f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (norm_one_sub_mul_of_norm_le_one (hf a (by simp))).trans
        (add_le_add le_rfl (ih fun i hi ↦ hf i (by simp [hi])))

lemma character_sum {ι : Type*} (s : Finset ι)
    (f : ι → ZMod N) (x : ZMod N) :
    character (∑ i ∈ s, f i) x = ∏ i ∈ s, character (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, character_add_index]

@[simp] lemma character_neg_index (r x : ZMod N) :
    character (-r) x = (starRingEnd ℂ) (character r x) := by
  rw [character_comm, AddChar.map_neg_eq_conj, character_comm]

@[simp]
lemma norm_one_sub_character_neg_index (r x : ZMod N) :
    ‖1 - character (-r) x‖ = ‖1 - character r x‖ := by
  rw [character_neg_index]
  simpa using (RCLike.norm_conj (1 - character r x))

def signedSpan (B : Set N) : _root_.Set (ZMod N) :=
  B.frequencies.addSpan

lemma norm_one_sub_character_le_rank_mul {B : Set N} {r x : ZMod N}
    (hr : r ∈ B.signedSpan) (hx : x ∈ B) :
    ‖1 - character r x‖ ≤ B.rank * B.radius := by
  rw [signedSpan] at hr
  obtain ⟨ε, hε, hsum⟩ := Finset.mem_addSpan.mp hr
  rw [← hsum]
  rw [character_sum]
  calc
    ‖1 - ∏ g ∈ B.frequencies, character (ε g • g) x‖ ≤
        ∑ g ∈ B.frequencies, ‖1 - character (ε g • g) x‖ :=
      norm_one_sub_prod_le_sum B.frequencies (fun g ↦ character (ε g • g) x)
        (fun g hg ↦ by rw [norm_character])
    _ ≤ ∑ _g ∈ B.frequencies, B.radius := by
      apply Finset.sum_le_sum
      intro g hg
      rcases hε g with hneg | hzero | hone
      · rw [hneg, neg_one_zsmul, norm_one_sub_character_neg_index]
        exact mem_iff.mp hx g hg
      · simp [hzero, B.radius_nonneg]
      · simpa [hone] using mem_iff.mp hx g hg
    _ = B.rank * B.radius := by simp [rank]

end Erdos3.CyclicBohr.Set

end

section

namespace Erdos3.CyclicBohr

lemma character_eq_one_mul {N : ℕ} [NeZero N] (r x : ZMod N) :
    character r x = character 1 (r * x) := by
  change (↑(AddChar.zmod N r x) : ℂ) = ↑(AddChar.zmod N 1 (r * x))
  simp [AddChar.zmod]

lemma norm_one_sub_character_intCast {N : ℕ} [NeZero N] (t : ℤ) :
    ‖1 - character 1 (t : ZMod N)‖ ≤ 8 * |(t : ℝ)| / N := by
  change ‖1 - (↑(AddChar.zmod N 1 (t : ZMod N)) : ℂ)‖ ≤ _
  rw [show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp]
  rw [AddChar.zmod_intCast, Circle.coe_exp, norm_sub_rev]
  simp only [Int.cast_one, one_mul]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hnorm : ‖Complex.exp ((2 * Real.pi * ((t : ℝ) / N) : ℝ) *
      Complex.I) - 1‖ ≤ |2 * Real.pi * ((t : ℝ) / N)| := by
    simpa only [mul_comm, Real.norm_eq_abs]
      using (Real.norm_exp_I_mul_ofReal_sub_one_le
        (x := 2 * Real.pi * ((t : ℝ) / N)))
  refine hnorm.trans ?_
  rw [← mul_div_assoc, abs_div, abs_mul, abs_mul, abs_of_pos hN,
    abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr
  linarith [Real.pi_le_four]

lemma norm_one_sub_character_le_of_mul_eq_intCast {N : ℕ} [NeZero N]
    (r x : ZMod N) (t : ℤ) (h : r * x = (t : ZMod N)) :
    ‖1 - character r x‖ ≤ 8 * |(t : ℝ)| / N := by
  rw [character_eq_one_mul, h]
  exact norm_one_sub_character_intCast t

end Erdos3.CyclicBohr

end

section

namespace Erdos3.CyclicBohr

open Finset
open scoped BigOperators

variable {N : ℕ} [NeZero N]

theorem card_le_codeCard_mul_card (B : Set N) {m : ℕ} (hm : 0 < m)
    (hwidth : 2 * Real.pi / m ≤ B.radius) :
    N ≤ (m + 1) ^ B.rank * B.carrier.card := by
  classical
  let Q := (r : ↥B.frequencies) → Fin (m + 1)
  let code : ZMod N → Q := argumentCode B m
  have hQ : Fintype.card Q = (m + 1) ^ B.rank := card_argumentCodeSpace B m
  by_contra h
  have hsmall : Fintype.card Q * B.carrier.card < Fintype.card (ZMod N) := by
    simpa only [hQ, ZMod.card] using (not_le.mp h)
  obtain ⟨q, hq⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := code) hsmall
  let A := Finset.univ.filter (fun x : ZMod N => code x = q)
  have hA : B.carrier.card < A.card := by simpa only [A] using hq
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt hA)
  let e : ZMod N ↪ ZMod N := (Equiv.subRight x₀).toEmbedding
  have hmap : A.map e ⊆ B.carrier := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    exact sub_mem_of_argumentCode_eq B hm hwidth
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx₀).2.symm)
  have hcard := Finset.card_le_card hmap
  rw [Finset.card_map] at hcard
  omega

theorem card_lower_bound (B : Set N) (hB : 0 < B.radius) (hB1 : B.radius ≤ 1) :
    (B.radius / 10) ^ B.rank * N ≤ (B.carrier.card : ℝ) := by
  let m := ⌈2 * Real.pi / B.radius⌉₊
  have hratio : 0 < 2 * Real.pi / B.radius := div_pos (by positivity) hB
  have hm : 0 < m := Nat.ceil_pos.mpr hratio
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hwidth : 2 * Real.pi / m ≤ B.radius := by
    rw [div_le_iff₀ hmR]
    have h := (div_le_iff₀ hB).mp (Nat.le_ceil (2 * Real.pi / B.radius))
    nlinarith
  have hcode : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ B.rank * B.carrier.card := by
    exact_mod_cast card_le_codeCard_mul_card B hm hwidth
  have hmUpper : ((m + 1 : ℕ) : ℝ) ≤ 10 / B.radius := by
    have hceil := Nat.ceil_lt_add_one hratio.le
    rw [Nat.cast_add, Nat.cast_one]
    change (⌈2 * Real.pi / B.radius⌉₊ : ℝ) + 1 ≤ _
    rw [le_div_iff₀ hB]
    have hceilmul := mul_lt_mul_of_pos_right hceil hB
    have hquot : (2 * Real.pi / B.radius) * B.radius = 2 * Real.pi :=
      div_mul_cancel₀ _ hB.ne'
    nlinarith [Real.pi_lt_four]
  have hpower : ((B.radius / 10) * ((m + 1 : ℕ) : ℝ)) ^ B.rank ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hmUpper (show 0 ≤ B.radius / 10 by positivity)
    have heq : B.radius / 10 * (10 / B.radius) = 1 := by field_simp
    exact hmul.trans_eq heq
  calc
    _ ≤ (B.radius / 10) ^ B.rank * (((m + 1 : ℕ) : ℝ) ^ B.rank * B.carrier.card) :=
      mul_le_mul_of_nonneg_left hcode (by positivity)
    _ = ((B.radius / 10) * ((m + 1 : ℕ) : ℝ)) ^ B.rank * B.carrier.card := by
      rw [mul_pow]
      ring
    _ ≤ 1 * (B.carrier.card : ℝ) := mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg _)
    _ = _ := one_mul _

theorem card_two_le_nine_pow_three_rank_mul_card_quarter (B : Set N) (hB : 0 < B.radius) :
    (B.dilate 2).carrier.card ≤ 9 ^ (3 * B.rank) * (B.dilate (1 / 4)).carrier.card := by
  have h₂ := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate 2)
    (show 0 < (B.dilate 2).radius by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hB)
  have h₁ := card_carrier_le_nine_pow_rank_mul_card_half B hB
  have hh := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate (1 / 2))
    (show 0 < (B.dilate (1 / 2)).radius by simpa using mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hB)
  simp only [Set.rank_dilate, Set.dilate_dilate] at h₂ hh
  norm_num at h₂ hh
  calc
    _ ≤ 9 ^ B.rank * B.carrier.card := h₂
    _ ≤ 9 ^ B.rank * (9 ^ B.rank * (B.dilate (1 / 2)).carrier.card) := Nat.mul_le_mul_left _ h₁
    _ ≤ 9 ^ B.rank * (9 ^ B.rank * (9 ^ B.rank * (B.dilate (1 / 4)).carrier.card)) := by
      gcongr
    _ = _ := by
      rw [← mul_assoc, ← pow_add, ← mul_assoc, ← pow_add]
      congr 2
      omega

end Erdos3.CyclicBohr

end

section

namespace Erdos3.CyclicBohr

variable {N : ℕ} [NeZero N]

theorem card_le_dyadic_dilate (B : Set N) (hB : 0 < B.radius) (k : ℕ) :
    B.carrier.card ≤ 9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < (B.dilate ((1 / 2 : ℝ) ^ k)).radius := by
      simp only [Set.radius_dilate, abs_of_nonneg (pow_nonneg (by norm_num) _)]
      positivity
    have hh := card_carrier_le_nine_pow_rank_mul_card_half (B.dilate ((1 / 2 : ℝ) ^ k)) hpos
    have heq : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [pow_succ, mul_comm]
    simp only [Set.rank_dilate, Set.dilate_dilate, heq] at hh
    calc
      _ ≤ 9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := ih
      _ ≤ 9 ^ (k * B.rank) *
          (9 ^ B.rank * (B.dilate ((1 / 2 : ℝ) ^ (k + 1))).carrier.card) := Nat.mul_le_mul_left _ hh
      _ = _ := by simp only [Nat.add_mul, Nat.one_mul, pow_add, mul_assoc]

theorem relative_card_lower_bound (B : Set N) (hB : 0 < B.radius)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (r / 2) ^ (4 * B.rank) * (B.carrier.card : ℝ) ≤ (B.dilate r).carrier.card := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hr hr1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let k := n + 1
  have hk : (1 / 2 : ℝ) ^ k ≤ r := hn.le
  have hhalf : r / 2 ≤ (1 / 2 : ℝ) ^ k := by
    dsimp [k]
    rw [pow_succ]
    nlinarith
  have hd := card_le_dyadic_dilate B hB k
  have hdR : (B.carrier.card : ℝ) ≤
      (9 : ℝ) ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card := by exact_mod_cast hd
  have hcoef : ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) * 9 ^ (k * B.rank) ≤ 1 := by
    calc
      _ = ((1 / 2 : ℝ) ^ 4) ^ (k * B.rank) * 9 ^ (k * B.rank) := by
        congr 1
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
      _ = ((1 / 2 : ℝ) ^ 4 * 9) ^ (k * B.rank) := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) * B.carrier.card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf _) (Nat.cast_nonneg _)
    _ ≤ ((1 / 2 : ℝ) ^ k) ^ (4 * B.rank) *
        (9 ^ (k * B.rank) * (B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card) :=
      mul_le_mul_of_nonneg_left hdR (by positivity)
    _ ≤ 1 * ((B.dilate ((1 / 2 : ℝ) ^ k)).carrier.card : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ ≤ (B.dilate r).carrier.card := by
      rw [one_mul]
      exact_mod_cast Finset.card_le_card (B.dilate_mono (pow_nonneg (by norm_num) _) hk)

end Erdos3.CyclicBohr

end

section

namespace Erdos3.CyclicBohr.Set

theorem card_lower_bound_of_quartic_rank {N : ℕ} [NeZero N]
    (B : Set N) {C p : ℝ} (hC : 0 ≤ C) (hp : 0 ≤ p)
    (hB : 0 < B.radius) (hB1 : B.radius ≤ 1)
    (hrank : (B.rank : ℝ) ≤ 1 + C * (p + 1) ^ 4)
    (hwidth : Real.exp (-(C * (p + 1))) ≤ B.radius) :
    Real.exp (-((C + 10) * (C + 1) * (p + 1) ^ 5)) * N ≤ (B.carrier.card : ℝ) := by
  let u := p + 1
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hu4 : 1 ≤ u ^ 4 := one_le_pow₀ hu
  have hten : Real.exp (-10) ≤ (1 / 10 : ℝ) := by
    rw [Real.exp_neg, ← one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp (10 : ℝ)]
  have hbase : Real.exp (-((C + 10) * u)) ≤ B.radius / 10 := by
    calc
      Real.exp (-((C + 10) * u)) ≤ Real.exp (-(C * u)) * Real.exp (-10) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      _ ≤ Real.exp (-(C * u)) * (1 / 10) :=
        mul_le_mul_of_nonneg_left hten (Real.exp_pos _).le
      _ ≤ B.radius * (1 / 10) := mul_le_mul_of_nonneg_right hwidth (by norm_num)
      _ = B.radius / 10 := by ring
  have hr : (B.rank : ℝ) ≤ (C + 1) * u ^ 4 := by
    calc
      (B.rank : ℝ) ≤ 1 + C * u ^ 4 := hrank
      _ ≤ (C + 1) * u ^ 4 := by nlinarith
  have hexponent : (B.rank : ℝ) * ((C + 10) * u) ≤ (C + 10) * (C + 1) * u ^ 5 := by
    calc
      (B.rank : ℝ) * ((C + 10) * u) ≤ ((C + 1) * u ^ 4) * ((C + 10) * u) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _ := by ring
  have hpower : Real.exp (-((C + 10) * (C + 1) * u ^ 5)) ≤
      (B.radius / 10) ^ B.rank := by
    calc
      Real.exp (-((C + 10) * (C + 1) * u ^ 5)) ≤
          Real.exp ((B.rank : ℝ) * (-((C + 10) * u))) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = Real.exp (-((C + 10) * u)) ^ B.rank := Real.exp_nat_mul _ _
      _ ≤ (B.radius / 10) ^ B.rank := pow_le_pow_left₀ (by positivity) hbase _
  exact (mul_le_mul_of_nonneg_right hpower (Nat.cast_nonneg N)).trans
    (CyclicBohr.card_lower_bound B hB hB1)

end Erdos3.CyclicBohr.Set

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CoefficientProfileBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def coefficientProfileCenter {J : Type*} (P : Finset J) (γ : ℝ) (j : J) : ℝ := by
  classical
  exact if j ∈ P then 3 * γ / 2 else 0

noncomputable def coefficientProfileWidth {J : Type*} (P : Finset J) (j₀ : J)
    (ρ γ ε : ℝ) (j : J) : ℝ := by
  classical
  exact if j = j₀ then ρ else if j ∈ P then γ / 2 else ε

theorem coefficientProfileWidth_pos {J : Type*} (P : Finset J) (j₀ : J)
    {ρ γ ε : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) (hε : 0 < ε) (j : J) :
    0 < coefficientProfileWidth P j₀ ρ γ ε j := by
  classical
  unfold coefficientProfileWidth
  split_ifs <;> positivity

theorem coefficientProfile_budget {J : Type*} [Fintype J] (P : Finset J) (j₀ : J)
    (hj₀ : j₀ ∉ P) {ρ γ ε : ℝ} (hγ : 0 ≤ γ) (hε : 0 ≤ ε) :
    (∑ j, (|coefficientProfileCenter P γ j| + coefficientProfileWidth P j₀ ρ γ ε j)) ≤
      ρ + 2 * γ * P.card + ε * Fintype.card J := by
  classical
  have hpoint (j : J) : |coefficientProfileCenter P γ j| + coefficientProfileWidth P j₀ ρ γ ε j ≤
      (if j = j₀ then ρ else 0) + (if j ∈ P then 2 * γ else 0) + ε := by
    by_cases hj : j = j₀
    · subst j
      simp [coefficientProfileCenter, coefficientProfileWidth, hj₀, hε]
    · by_cases hP : j ∈ P
      · have hpos : 0 ≤ 3 * γ / 2 := by positivity
        simp only [coefficientProfileCenter, coefficientProfileWidth, hj, hP,
          ↓reduceIte, abs_of_nonneg hpos]
        linarith
      · simp [coefficientProfileCenter, coefficientProfileWidth, hj, hP]
  calc
    _ ≤ ∑ j, ((if j = j₀ then ρ else 0) + (if j ∈ P then 2 * γ else 0) + ε) :=
      Finset.sum_le_sum (fun j _ => hpoint j)
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_mem]; ring

noncomputable def principalProfileSize (R : ℝ) (b : ℕ) : ℝ := R / (8 * ((b : ℝ) + 1))

noncomputable def tailProfileSize (R σ : ℝ) (m : ℕ) : ℝ := σ * R / (4 * ((m : ℝ) + 1))

theorem principalProfileSize_pos {R : ℝ} (hR : 0 < R) (b : ℕ) : 0 < principalProfileSize R b := by
  unfold principalProfileSize
  positivity

theorem tailProfileSize_pos {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) (m : ℕ) :
    0 < tailProfileSize R σ m := by
  unfold tailProfileSize
  positivity

theorem allocatedProfile_budget {R σ : ℝ} (hR : 0 ≤ R) (hσ1 : σ ≤ 1) (b m : ℕ) :
    R / 4 + 2 * principalProfileSize R b * b + tailProfileSize R σ m * m ≤ 3 * R / 4 := by
  have hb : (b : ℝ) / ((b : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hm : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hp : 2 * principalProfileSize R b * b ≤ R / 4 := by
    calc
      _ = (R / 4) * ((b : ℝ) / ((b : ℝ) + 1)) := by
        unfold principalProfileSize
        field_simp; ring
      _ ≤ (R / 4) * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := mul_one _
  have ht : tailProfileSize R σ m * m ≤ R / 4 := by
    calc
      _ = σ * (R / 4) * ((m : ℝ) / ((m : ℝ) + 1)) := by
        unfold tailProfileSize
        field_simp
      _ ≤ 1 * (R / 4) * 1 := by gcongr
      _ = _ := by ring
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProductChartReference
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ENNReal

theorem ennreal_smul_sigmaFinite {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (c : ℝ≥0∞) (hc : c ≠ ∞) : SigmaFinite (c • μ) where
  out' := ⟨{
    set := spanningSets μ
    set_mem := fun _ => trivial
    finite := by
      intro i
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hc.lt_top (measure_spanningSets_lt_top μ i)
    spanning := iUnion_spanningSets μ }⟩

theorem piChart_reference_map {I : Type*} [Fintype I] {X Y : I → Type*}
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (ν : ∀ i, Measure (Y i)) [∀ i, SigmaFinite (ν i)]
    (q : ∀ i, X i → Y i) (hq : ∀ i, Measurable (q i)) (S : ∀ i, Set (X i))
    (hmap : ∀ i, ((μ i).restrict (S i)).map (q i) = (ν i).restrict (q i '' S i)) :
    ((Measure.pi μ).restrict (Set.univ.pi S)).map (fun x i => q i (x i)) =
      (Measure.pi ν).restrict ((fun x i => q i (x i)) '' Set.univ.pi S) := by
  let : ∀ i, SigmaFinite (((μ i).restrict (S i)).map (q i)) := by
    intro i
    rw [hmap i]
    infer_instance
  rw [Measure.restrict_pi_pi, Measure.pi_map_pi (fun i => (hq i).aemeasurable)]
  simp_rw [hmap]
  rw [← Measure.restrict_pi_pi]
  congr 1
  exact (Set.piMap_image_univ_pi q S).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.LayerTailDegree
noncomputable section
namespace OAI

section

namespace Erdos3

def layerTailDegree (m : ℕ) : ℕ := m * (2^(m+1)+1)

theorem le_layerTailDegree (m : ℕ) : m ≤ layerTailDegree m := by
  unfold layerTailDegree
  nlinarith [Nat.zero_le (2^(m+1))]

theorem layerDegree_le_tailDegree {m : ℕ} (j : Fin m) : j.val+1 ≤ layerTailDegree m :=
  (Nat.succ_le_of_lt j.isLt).trans (le_layerTailDegree m)

theorem layerTailDegree_dominates {m h q r : ℕ}
    (hh : h ≤ m) (hq : q ≤ m+1) (hr : r ≤ 2^q) :
    h*(r+1) < layerTailDegree m+1 := by
  apply Nat.lt_succ_of_le
  exact Nat.mul_le_mul hh (Nat.add_le_add_right
    (hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hq)) 1)

theorem layerTailDegree_row_bound {m h : ℕ} {α O : Type*}
    [Fintype α] [Fintype O] (rows : O → Finset α) (hinj : Function.Injective rows)
    (hh : h ≤ m) (hq : Fintype.card α ≤ m+1) :
    h*(Fintype.card O+1) < layerTailDegree m+1 := by
  apply layerTailDegree_dominates hh hq
  simpa only [Fintype.card_finset] using Fintype.card_le_of_injective rows hinj

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.DivisibleCharacterExtension
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_divisible_character_extension
    {A G Q : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup Q]
    [DivisibleBy Q ℤ] (η : A →+ G) (φ : A →+ Q)
    (hker : ∀ x, η x = 0 → φ x = 0) :
    ∃ θ : G →+ Q, ∀ x, θ (η x) = φ x := by
  let : Module.Injective ℤ Q := (Module.Baer.of_divisible Q).injective
  let f := (QuotientAddGroup.kerLift η).toIntLinearMap
  let g := (QuotientAddGroup.lift η.ker φ (fun x hx => hker x hx)).toIntLinearMap
  obtain ⟨θ, hθ⟩ := Module.Injective.out f (QuotientAddGroup.kerLift_injective η) g
  exact ⟨θ.toAddMonoidHom, fun x => hθ (QuotientAddGroup.mk x)⟩

theorem exists_cyclic_torus_character
    {A : Type} [AddCommGroup A] {N : ℕ} [NeZero N]
    (η : A →+ ZMod N) (φ : A →+ AddCircle (1 : ℝ))
    (hker : ∀ x, η x = 0 → φ x = 0) :
    ∃ θ : AddCircle (1 : ℝ), N • θ = 0 ∧ ∀ x, φ x = (η x).val • θ := by
  obtain ⟨χ, hχ⟩ := exists_divisible_character_extension η φ hker
  refine ⟨χ 1, ?_, fun x => ?_⟩
  · rw [← map_nsmul]
    simp [nsmul_eq_mul]
  · rw [← hχ x, ← map_nsmul]
    congr 1
    simp

theorem exists_cyclic_real_character
    {A : Type} [AddCommGroup A] {N : ℕ} [NeZero N]
    (η : A →+ ZMod N) (φ : A →+ AddCircle (1 : ℝ))
    (hker : ∀ x, η x = 0 → φ x = 0) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      (∃ k : ℤ, (N : ℝ) * t = (k : ℝ)) ∧
      ∀ x, φ x = ((((η x).val : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨θ, hN, hθ⟩ := exists_cyclic_torus_character η φ hker
  obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ico θ
  refine ⟨t, ht, ?_, fun x => ?_⟩
  · rw [← he, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hN
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by simpa [nsmul_eq_mul] using hk.symm⟩
  · rw [hθ, ← he, ← AddCircle.coe_nsmul]
    congr 1
    simp [nsmul_eq_mul]

theorem exists_cyclic_real_character_lift
    {A : Type} [AddCommGroup A] {N : ℕ} [NeZero N]
    (η : A →+ ZMod N) (φ : A →+ AddCircle (1 : ℝ))
    (hker : ∀ x, η x = 0 → φ x = 0) :
    ∃ t ∈ Set.Ico (0 : ℝ) 1,
      (∃ k : ℤ, (N : ℝ) * t = (k : ℝ)) ∧
      ∀ (x : A) (n : ℤ), η x = (n : ZMod N) →
        φ x = (((n : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨χ, hχ⟩ := exists_divisible_character_extension η φ hker
  obtain ⟨t, ht, he⟩ := AddCircle.eq_coe_Ico (χ 1)
  have hN : N • χ 1 = 0 := by rw [← map_nsmul]; simp [nsmul_eq_mul]
  refine ⟨t, ht, ?_, ?_⟩
  · rw [← he, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hN
    obtain ⟨k, hk⟩ := hN
    exact ⟨k, by simpa [nsmul_eq_mul] using hk.symm⟩
  · intro x n hn
    rw [← hχ x, hn]
    have hcast : (n : ZMod N) = n • (1 : ZMod N) := by simp [zsmul_eq_mul]
    rw [hcast, map_zsmul, ← he, ← AddCircle.coe_zsmul]
    congr 1
    simp [zsmul_eq_mul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SaturatedFlag
noncomputable section
namespace OAI

section

namespace Erdos3.IntegerBasisReduction.SaturatedFlag

open scoped BigOperators
open Function Set Submodule
open Module

variable {M : Type*} [AddCommGroup M]

def IsSaturated (P : Submodule ℤ M) : Prop :=
  ∀ (a : ℤ) (x : M), a ≠ 0 → a • x ∈ P → x ∈ P

def IsAdaptedTo {κ : Type*} (b : Basis κ ℤ M)
    (P : Submodule ℤ M) : Prop :=
  ∃ s : Set κ, P = Submodule.span ℤ (b '' s)

@[simp] theorem isSaturated_bot [Module.IsTorsionFree ℤ M] :
    IsSaturated (⊥ : Submodule ℤ M) := by
  intro a x ha hx
  rw [Submodule.mem_bot] at hx ⊢
  exact (smul_eq_zero.mp hx).resolve_left ha

@[simp] theorem isSaturated_top : IsSaturated (⊤ : Submodule ℤ M) := by
  intro _ _ _ _
  exact Submodule.mem_top

theorem IsSaturated.comap_subtype {P O : Submodule ℤ M}
    (hP : IsSaturated P) (_hPO : P ≤ O) :
    IsSaturated (P.comap O.subtype) := by
  intro a x ha hx
  change (a • (x : M)) ∈ P at hx
  change (x : M) ∈ P
  exact hP a x ha hx

theorem IsSaturated.comap_subtype_of_le {P O : Submodule ℤ M}
    (hP : IsSaturated P) (hPO : P ≤ O) :
    IsSaturated (P.comap O.subtype) :=
  hP.comap_subtype hPO

def rationalEmbed (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℚ) where
  toFun x i := (x i : ℚ)
  map_add' x y := by
    ext i
    simp
  map_smul' a x := by
    ext i
    simp

@[simp] theorem rationalEmbed_apply {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    rationalEmbed d x i = (x i : ℚ) := rfl

theorem rationalEmbed_zsmul {d : ℕ} (a : ℤ) (x : Fin d → ℤ) :
    rationalEmbed d (a • x) = (a : ℚ) • rationalEmbed d x := by
  ext i
  simp [rationalEmbed]

def rationalSpanLattice {d : ℕ} (S : Set (Fin d → ℤ)) :
    Submodule ℤ (Fin d → ℤ) :=
  ((Submodule.span ℚ (rationalEmbed d '' S)).restrictScalars ℤ).comap
    (rationalEmbed d)

@[simp] theorem mem_rationalSpanLattice {d : ℕ} {S : Set (Fin d → ℤ)}
    {x : Fin d → ℤ} :
    x ∈ rationalSpanLattice S ↔
      rationalEmbed d x ∈ Submodule.span ℚ (rationalEmbed d '' S) :=
  Iff.rfl

theorem isSaturated_rationalSpanLattice {d : ℕ}
    (S : Set (Fin d → ℤ)) : IsSaturated (rationalSpanLattice S) := by
  intro a x ha hx
  rw [mem_rationalSpanLattice] at hx ⊢
  have hax : (a : ℚ) • rationalEmbed d x ∈
      Submodule.span ℚ (rationalEmbed d '' S) := by
    rw [← rationalEmbed_zsmul]
    exact hx
  have hinv := (Submodule.span ℚ (rationalEmbed d '' S)).smul_mem
    (a : ℚ)⁻¹ hax
  simpa [smul_smul, ha] using hinv

theorem rationalSpanLattice_mono {d : ℕ} {S T : Set (Fin d → ℤ)}
    (hST : S ⊆ T) : rationalSpanLattice S ≤ rationalSpanLattice T := by
  intro x hx
  rw [mem_rationalSpanLattice] at hx ⊢
  exact Submodule.span_mono (Set.image_mono hST) hx

def realEmbed (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℝ) where
  toFun x i := (x i : ℝ)
  map_add' x y := by
    ext i
    simp
  map_smul' a x := by
    ext i
    simp

@[simp] theorem realEmbed_apply {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    realEmbed d x i = (x i : ℝ) := rfl

theorem realEmbed_zsmul {d : ℕ} (a : ℤ) (x : Fin d → ℤ) :
    realEmbed d (a • x) = (a : ℝ) • realEmbed d x := by
  ext i
  simp [realEmbed]

def realPrefixLattice {d n : ℕ} (x : Fin n → (Fin d → ℤ)) (i : Fin n) :
    Submodule ℤ (Fin d → ℤ) :=
  ((Submodule.span ℝ (realEmbed d '' (x '' Set.Iic i))).restrictScalars ℤ).comap
    (realEmbed d)

@[simp] theorem mem_realPrefixLattice {d n : ℕ}
    {x : Fin n → (Fin d → ℤ)} {i : Fin n} {z : Fin d → ℤ} :
    z ∈ realPrefixLattice x i ↔
      realEmbed d z ∈
        Submodule.span ℝ (realEmbed d '' (x '' Set.Iic i)) :=
  Iff.rfl

theorem isSaturated_realPrefixLattice {d n : ℕ}
    (x : Fin n → (Fin d → ℤ)) (i : Fin n) :
    IsSaturated (realPrefixLattice x i) := by
  intro a z ha hz
  rw [mem_realPrefixLattice] at hz ⊢
  have haz : (a : ℝ) • realEmbed d z ∈
      Submodule.span ℝ (realEmbed d '' (x '' Set.Iic i)) := by
    rw [← realEmbed_zsmul]
    exact hz
  have hinv :=
    (Submodule.span ℝ (realEmbed d '' (x '' Set.Iic i))).smul_mem
      (a : ℝ)⁻¹ haz
  simpa [smul_smul, ha] using hinv

theorem monotone_realPrefixLattice {d n : ℕ}
    (x : Fin n → (Fin d → ℤ)) : Monotone (realPrefixLattice x) := by
  intro i j hij z hz
  rw [mem_realPrefixLattice] at hz ⊢
  apply Submodule.span_mono (Set.image_mono (Set.image_mono ?_)) hz
  intro k hk
  exact hk.trans hij

theorem self_mem_realPrefixLattice {d n : ℕ}
    (x : Fin n → (Fin d → ℤ)) (i : Fin n) :
    x i ∈ realPrefixLattice x i := by
  rw [mem_realPrefixLattice]
  apply Submodule.subset_span
  exact ⟨x i, ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩, rfl⟩

section Smith

variable {ι : Type*} [Finite ι]

omit [Finite ι] in

theorem smithVector_mem_of_isSaturated (_b : Basis ι ℤ M)
    (P : Submodule ℤ M) (hP : IsSaturated P) {n : ℕ}
    (snf : Basis.SmithNormalForm P ι n) (i : Fin n) :
    snf.bM (snf.f i) ∈ P := by
  classical
  have hai : snf.a i ≠ 0 := by
    intro hai
    apply (snf.bN.ne_zero i)
    apply Subtype.ext
    simp [snf.snf i, hai]
  exact hP (snf.a i) (snf.bM (snf.f i)) hai <| by
    simpa [snf.snf i] using (snf.bN i).property

theorem exists_isCompl_of_isSaturated (b : Basis ι ℤ M)
    (P : Submodule ℤ M) (hP : IsSaturated P) :
    ∃ Q : Submodule ℤ M, IsCompl P Q := by
  classical
  let snf := P.smithNormalForm b
  let selected : Set ι := Set.range snf.2.f
  let Q : Submodule ℤ M :=
    Submodule.span ℤ (snf.2.bM '' selectedᶜ)
  have hselected :
      P = Submodule.span ℤ (snf.2.bM '' selected) := by
    apply le_antisymm
    · intro x hx
      let xp : P := ⟨x, hx⟩
      have hxp : xp ∈ Submodule.span ℤ (Set.range snf.2.bN) := by
        rw [snf.2.bN.span_eq]
        exact Submodule.mem_top
      exact Submodule.span_induction (R := ℤ) (s := Set.range snf.2.bN)
        (p := fun y _ ↦ (y : M) ∈
          Submodule.span ℤ (snf.2.bM '' selected))
        (fun y hy ↦ by
          obtain ⟨i, rfl⟩ := hy
          rw [snf.2.snf i]
          apply Submodule.smul_mem
          apply Submodule.subset_span
          exact ⟨snf.2.f i, ⟨i, rfl⟩, rfl⟩)
        (Submodule.zero_mem _)
        (fun _ _ _ _ hy hz ↦ Submodule.add_mem _ hy hz)
        (fun a _ _ hy ↦ Submodule.smul_mem _ a hy)
        hxp
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, ⟨i, rfl⟩, rfl⟩
      exact smithVector_mem_of_isSaturated b P hP snf.2 i
  refine ⟨Q, ?_⟩
  rw [hselected]
  exact snf.2.bM.linearIndependent.isCompl_span_image
    snf.2.bM.span_eq (isCompl_compl)

theorem exists_basis_extending_of_isSaturated (b : Basis ι ℤ M)
    (P : Submodule ℤ M) (hP : IsSaturated P)
    {κ : Type*} (bP : Basis κ ℤ P) :
    ∃ (m : ℕ) (bM : Basis (κ ⊕ Fin m) ℤ M),
      ∀ i, bM (Sum.inl i) = (bP i : M) := by
  classical
  obtain ⟨Q, hPQ⟩ := exists_isCompl_of_isSaturated b P hP
  obtain ⟨m, bQ⟩ := Submodule.basisOfPid b Q
  let e : (P × Q) ≃ₗ[ℤ] M := P.prodEquivOfIsCompl Q hPQ
  let bM : Basis (κ ⊕ Fin m) ℤ M := (bP.prod bQ).map e
  refine ⟨m, bM, ?_⟩
  intro i
  simp [bM, e]

theorem span_image_inl_eq_of_span_comap_eq
    {P R : Submodule ℤ M} (hRP : R ≤ P)
    {κ μ : Type*} (bP : Basis κ ℤ P) (bM : Basis (κ ⊕ μ) ℤ M)
    (hext : ∀ i, bM (Sum.inl i) = (bP i : M)) (s : Set κ)
    (hspan : R.comap P.subtype = Submodule.span ℤ (bP '' s)) :
    R = Submodule.span ℤ (bM '' (Sum.inl '' s)) := by
  have himage : P.subtype '' (bP '' s) = bM '' (Sum.inl '' s) := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨Sum.inl i, ⟨i, hi, rfl⟩, hext i⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨bP i, ⟨i, hi, rfl⟩, (hext i).symm⟩
  calc
    R = (R.comap P.subtype).map P.subtype :=
      (Submodule.map_comap_eq_self (by
        simpa [Submodule.range_subtype] using hRP)).symm
    _ = (Submodule.span ℤ (bP '' s)).map P.subtype := by rw [hspan]
    _ = Submodule.span ℤ (P.subtype '' (bP '' s)) := by
      rw [Submodule.map_span]
    _ = Submodule.span ℤ (bM '' (Sum.inl '' s)) := by rw [himage]

theorem span_range_inl_prod_eq {P Q : Submodule ℤ M} (hPQ : IsCompl P Q)
    {κ μ : Type*}
    (bP : Basis κ ℤ P) (bQ : Basis μ ℤ Q) :
    let bM := (bP.prod bQ).map (P.prodEquivOfIsCompl Q hPQ)
    P = Submodule.span ℤ (bM '' Set.range Sum.inl) := by
  classical
  let bM := (bP.prod bQ).map (P.prodEquivOfIsCompl Q hPQ)
  apply le_antisymm
  · intro x hx
    let xp : P := ⟨x, hx⟩
    have hxp : xp ∈ Submodule.span ℤ (Set.range bP) := by
      rw [bP.span_eq]
      exact Submodule.mem_top
    exact Submodule.span_induction (R := ℤ) (s := Set.range bP)
      (p := fun y _ ↦ (y : M) ∈
        Submodule.span ℤ (bM '' Set.range Sum.inl))
      (fun y hy ↦ by
        obtain ⟨i, rfl⟩ := hy
        apply Submodule.subset_span
        refine ⟨Sum.inl i, ⟨i, rfl⟩, ?_⟩
        simp [bM])
      (Submodule.zero_mem _)
      (fun _ _ _ _ hy hz ↦ Submodule.add_mem _ hy hz)
      (fun a _ _ hy ↦ Submodule.smul_mem _ a hy)
      hxp
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    simp

theorem exists_basis_with_repr_eq_zero_iff (b : Basis ι ℤ M)
    (P : Submodule ℤ M) (hP : IsSaturated P) :
    ∃ (κ : Type) (_ : Fintype κ) (bM : Basis κ ℤ M) (s : Set κ),
      ∀ x : M, x ∈ P ↔ ∀ j ∉ s, bM.repr x j = 0 := by
  classical
  obtain ⟨Q, hPQ⟩ := exists_isCompl_of_isSaturated b P hP
  obtain ⟨n, bP⟩ := Submodule.basisOfPid b P
  obtain ⟨m, bQ⟩ := Submodule.basisOfPid b Q
  let e : (P × Q) ≃ₗ[ℤ] M := P.prodEquivOfIsCompl Q hPQ
  let bM : Basis (Fin n ⊕ Fin m) ℤ M := (bP.prod bQ).map e
  let s : Set (Fin n ⊕ Fin m) := Set.range Sum.inl
  refine ⟨Fin n ⊕ Fin m, inferInstance, bM, s, ?_⟩
  intro x
  constructor
  · intro hxP j hj
    have hx : ((P.prodEquivOfIsCompl Q hPQ).symm x).2 = 0 :=
      (P.prodEquivOfIsCompl_symm_apply_snd_eq_zero Q hPQ).mpr hxP
    cases j with
    | inl i => exact False.elim (hj ⟨i, rfl⟩)
    | inr i =>
        change bQ.repr ((e.symm x).2) i = 0
        rw [hx]
        simp
  · intro hx
    apply (P.prodEquivOfIsCompl_symm_apply_snd_eq_zero Q hPQ).mp
    apply bQ.repr.injective
    ext i
    have hi := hx (Sum.inr i) (by simp [s])
    change bQ.repr ((e.symm x).2) i = 0 at hi
    simpa [e] using hi

end Smith

universe u

theorem exists_basis_with_nested_supports_of_saturated_flag (n : ℕ) :
    ∀ {N : Type u} [AddCommGroup N] {ι : Type} [Finite ι],
      (b₀ : Basis ι ℤ N) →
      (P : Fin n → Submodule ℤ N) →
      (∀ i, IsSaturated (P i)) → Antitone P →
      ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℤ N)
        (s : Fin n → Set κ), Antitone s ∧
          ∀ i, P i = Submodule.span ℤ (b '' s i) := by
  induction n with
  | zero =>
      intro N _ ι _ b₀ P _ _
      classical
      let := Fintype.ofFinite ι
      let b : Basis (Fin (Fintype.card ι)) ℤ N :=
        b₀.reindex (Fintype.equivFin ι)
      let s : Fin 0 → Set (Fin (Fintype.card ι)) := Fin.elim0
      exact ⟨Fin (Fintype.card ι), inferInstance, b, s,
        fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
      intro N _ ι _ b₀ P hsat hanti
      classical
      let P₀ : Submodule ℤ N := P 0
      obtain ⟨p, bP₀⟩ := Submodule.basisOfPid b₀ P₀
      let tail : Fin n → Submodule ℤ P₀ :=
        fun i ↦ (P i.succ).comap P₀.subtype
      have htail_sat : ∀ i, IsSaturated (tail i) := by
        intro i
        apply (hsat i.succ).comap_subtype
        exact hanti (Fin.zero_le i.succ)
      have htail_anti : Antitone tail := by
        intro i j hij
        apply Submodule.comap_mono
        exact hanti (by simpa using hij)
      obtain ⟨κ, instκ, bP, sP, hsPanti, hbP⟩ :=
        ih (N := P₀) (ι := Fin p) bP₀ tail htail_sat htail_anti
      let : Fintype κ := instκ
      obtain ⟨Q, hP₀Q⟩ :=
        exists_isCompl_of_isSaturated b₀ P₀ (hsat 0)
      obtain ⟨m, bQ⟩ := Submodule.basisOfPid b₀ Q
      let e : (P₀ × Q) ≃ₗ[ℤ] N := P₀.prodEquivOfIsCompl Q hP₀Q
      let b : Basis (κ ⊕ Fin m) ℤ N := (bP.prod bQ).map e
      let s : Fin (n + 1) → Set (κ ⊕ Fin m) :=
        fun i ↦ Fin.cases (Set.range Sum.inl)
          (fun j ↦ Sum.inl '' sP j) i
      refine ⟨κ ⊕ Fin m, inferInstance, b, s, ?_, ?_⟩
      · intro i j hij
        obtain rfl | ⟨i', rfl⟩ := i.eq_zero_or_eq_succ
        · obtain rfl | ⟨j', rfl⟩ := j.eq_zero_or_eq_succ
          · exact fun _ hx ↦ hx
          · rintro x ⟨k, hk, rfl⟩
            exact Set.mem_range.mpr ⟨k, rfl⟩
        · obtain rfl | ⟨j', rfl⟩ := j.eq_zero_or_eq_succ
          · exact False.elim ((not_le_of_gt (Fin.succ_pos i')) hij)
          · exact Set.image_mono (hsPanti (by simpa using hij))
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact span_range_inl_prod_eq hP₀Q bP bQ
        · apply span_image_inl_eq_of_span_comap_eq
            (P := P₀) (R := P j.succ) (hanti (Fin.zero_le j.succ))
            bP b (fun k ↦ by simp [b, e]) (sP j)
          simpa [tail, P₀] using hbP j

theorem exists_basis_adapted_to_saturated_flag (n : ℕ)
    {N : Type u} [AddCommGroup N] {ι : Type} [Finite ι]
    (b₀ : Basis ι ℤ N) (P : Fin n → Submodule ℤ N)
    (hsat : ∀ i, IsSaturated (P i)) (hanti : Antitone P) :
    ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℤ N),
      ∀ i, IsAdaptedTo b (P i) := by
  obtain ⟨κ, instκ, b, s, _hsanti, hs⟩ :=
    exists_basis_with_nested_supports_of_saturated_flag n b₀ P hsat hanti
  exact ⟨κ, instκ, b, fun i ↦ ⟨s i, hs i⟩⟩

theorem exists_basis_with_nested_supports_of_monotone_saturated_flag
    (n : ℕ) {N : Type u} [AddCommGroup N] {ι : Type} [Finite ι]
    (b₀ : Basis ι ℤ N) (P : Fin n → Submodule ℤ N)
    (hsat : ∀ i, IsSaturated (P i)) (hmono : Monotone P) :
    ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℤ N)
      (s : Fin n → Set κ), Monotone s ∧
        ∀ i, P i = Submodule.span ℤ (b '' s i) := by
  let Prev : Fin n → Submodule ℤ N := fun i ↦ P i.rev
  have hPrev : Antitone Prev := by
    intro i j hij
    exact hmono (Fin.rev_anti hij)
  obtain ⟨κ, instκ, b, t, htanti, ht⟩ :=
    exists_basis_with_nested_supports_of_saturated_flag n b₀ Prev
      (fun i ↦ hsat i.rev) hPrev
  let s : Fin n → Set κ := fun i ↦ t i.rev
  refine ⟨κ, instκ, b, s, ?_, ?_⟩
  · intro i j hij
    exact htanti (Fin.rev_anti hij)
  · intro i
    simpa [s, Prev] using ht i.rev

theorem repr_eq_zero_of_mem_span_image {N : Type*} [AddCommGroup N]
    {κ : Type*} (b : Basis κ ℤ N) (s : Set κ) {x : N}
    (hx : x ∈ Submodule.span ℤ (b '' s)) {j : κ} (hj : j ∉ s) :
    b.repr x j = 0 := by
  have hsupp := b.repr_support_subset_of_mem_span s hx
  by_contra hne
  exact hj (hsupp (Finsupp.mem_support_iff.mpr hne))

theorem exists_basis_with_nested_supports_rationalSpanLattice
    {d n : ℕ} (S : Fin n → Set (Fin d → ℤ)) (hS : Antitone S) :
    ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℤ (Fin d → ℤ))
      (s : Fin n → Set κ), Antitone s ∧
        ∀ i, rationalSpanLattice (S i) =
          Submodule.span ℤ (b '' s i) := by
  let P : Fin n → Submodule ℤ (Fin d → ℤ) :=
    fun i ↦ rationalSpanLattice (S i)
  have hPanti : Antitone P := by
    intro i j hij
    exact rationalSpanLattice_mono (hS hij)
  simpa [P] using
    (exists_basis_with_nested_supports_of_saturated_flag n
      (Pi.basisFun ℤ (Fin d)) P
      (fun i ↦ isSaturated_rationalSpanLattice (S i)) hPanti)

theorem exists_basis_with_nested_supports_realPrefixLattice
    {d n : ℕ} (x : Fin n → (Fin d → ℤ)) :
    ∃ (κ : Type) (_ : Fintype κ) (b : Basis κ ℤ (Fin d → ℤ))
      (s : Fin n → Set κ), Monotone s ∧
        ∀ i, realPrefixLattice x i =
          Submodule.span ℤ (b '' s i) := by
  exact exists_basis_with_nested_supports_of_monotone_saturated_flag n
    (Pi.basisFun ℤ (Fin d)) (realPrefixLattice x)
    (isSaturated_realPrefixLattice x) (monotone_realPrefixLattice x)

theorem exists_fin_basis_with_nested_supports_realPrefixLattice
    {n : ℕ} (x : Fin n → (Fin n → ℤ)) :
    ∃ (b : Basis (Fin n) ℤ (Fin n → ℤ)) (s : Fin n → Set (Fin n)),
      Monotone s ∧
      (∀ i, realPrefixLattice x i =
        Submodule.span ℤ (b '' s i)) ∧
      ∀ i j, j ∉ s i → b.repr (x i) j = 0 := by
  classical
  obtain ⟨κ, instκ, bκ, sκ, hsmono, hs⟩ :=
    exists_basis_with_nested_supports_realPrefixLattice x
  let : Fintype κ := instκ
  let e : κ ≃ Fin n := bκ.indexEquiv (Pi.basisFun ℤ (Fin n))
  let b : Basis (Fin n) ℤ (Fin n → ℤ) := bκ.reindex e
  let s : Fin n → Set (Fin n) := fun i ↦ e '' sκ i
  have himage (i : Fin n) : b '' s i = bκ '' sκ i := by
    ext y
    constructor
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by simp [b, e]⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨e k, ⟨k, hk, rfl⟩, by simp [b, e]⟩
  have hspan (i : Fin n) : realPrefixLattice x i =
      Submodule.span ℤ (b '' s i) := by
    rw [himage]
    exact hs i
  refine ⟨b, s, ?_, hspan, ?_⟩
  · intro i j hij
    exact Set.image_mono (hsmono hij)
  · intro i j hj
    apply repr_eq_zero_of_mem_span_image b (s i)
    · rw [← hspan i]
      exact self_mem_realPrefixLattice x i
    · exact hj

theorem exists_prefix_adapted_basis_realPrefixLattice
    {n : ℕ} (x : Fin n → (Fin n → ℤ))
    (hli : LinearIndependent ℝ (fun i ↦ realEmbed n (x i))) :
    ∃ b : Basis (Fin n) ℤ (Fin n → ℤ),
      (∀ i, realPrefixLattice x i =
        Submodule.span ℤ (b '' Set.Iic i)) ∧
      (∀ i j, i < j → b.repr (x i) j = 0) ∧
      ∀ i, b.repr (x i) i ≠ 0 := by
  classical
  obtain ⟨b, s, hsmono, hspan, hzero⟩ :=
    exists_fin_basis_with_nested_supports_realPrefixLattice x
  have hpivot : ∀ i : Fin n, ∃ j : Fin n,
      j ∈ s i ∧ b.repr (x i) j ≠ 0 ∧
        ∀ hi : 0 < i.val,
          j ∉ s (⟨i.val - 1, by omega⟩ : Fin n) := by
    intro i
    by_cases hi : 0 < i.val
    · let ip : Fin n := ⟨i.val - 1, by omega⟩
      have hset : Set.Iic ip = Set.Iio i := by
        ext k
        simp only [Set.mem_Iic, Set.mem_Iio, Fin.le_iff_val_le_val,
          Fin.lt_def, ip]
        omega
      have hnot : x i ∉ realPrefixLattice x ip := by
        intro hmem
        have him := (mem_realPrefixLattice.mp hmem)
        apply hli.notMem_span_image (s := Set.Iio i) (lt_irrefl i)
        simpa [Set.image_image, Function.comp_def, hset] using him
      have hnotspan : x i ∉ Submodule.span ℤ (b '' s ip) := by
        rw [← hspan ip]
        exact hnot
      have hnsub : ¬ ((b.repr (x i)).support : Set (Fin n)) ⊆ s ip := by
        simpa [b.mem_span_image] using hnotspan
      obtain ⟨j, hjmem, hjnot⟩ := Set.not_subset.mp hnsub
      have hjne : b.repr (x i) j ≠ 0 := Finsupp.mem_support_iff.mp hjmem
      have hjcur : j ∈ s i := by
        by_contra hj
        exact hjne (hzero i j hj)
      refine ⟨j, hjcur, hjne, ?_⟩
      intro _hi
      simpa [ip] using hjnot
    · have hxne : x i ≠ 0 := by
        intro hx
        apply hli.ne_zero i
        simp [hx]
      have hrepr : b.repr (x i) ≠ 0 := by
        intro hr
        apply hxne
        apply b.repr.injective
        simpa using hr
      obtain ⟨j, hjmem⟩ := Finsupp.support_nonempty_iff.mpr hrepr
      have hjne : b.repr (x i) j ≠ 0 := Finsupp.mem_support_iff.mp hjmem
      have hjcur : j ∈ s i := by
        by_contra hj
        exact hjne (hzero i j hj)
      exact ⟨j, hjcur, hjne, fun h ↦ (hi h).elim⟩
  choose p hp_mem hp_ne hp_prev using hpivot
  have hp_injective : Function.Injective p := by
    intro i j hpij
    by_contra hij
    rcases lt_or_gt_of_ne hij with hijlt | hjilt
    · have hjpos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hijlt
      let jp : Fin n := ⟨j.val - 1, by omega⟩
      have hijp : i ≤ jp := by
        apply Fin.le_iff_val_le_val.mpr
        change i.val ≤ j.val - 1
        omega
      have hpimem : p i ∈ s jp := hsmono hijp (hp_mem i)
      have hpjnot : p j ∉ s jp := by
        simpa [jp] using hp_prev j hjpos
      exact hpjnot (hpij ▸ hpimem)
    · have hipos : 0 < i.val := lt_of_le_of_lt (Nat.zero_le _) hjilt
      let ip : Fin n := ⟨i.val - 1, by omega⟩
      have hjip : j ≤ ip := by
        apply Fin.le_iff_val_le_val.mpr
        change j.val ≤ i.val - 1
        omega
      have hpjmem : p j ∈ s ip := hsmono hjip (hp_mem j)
      have hpinot : p i ∉ s ip := by
        simpa [ip] using hp_prev i hipos
      exact hpinot (hpij.symm ▸ hpjmem)
  have hp_bijective : Function.Bijective p :=
    (Fintype.bijective_iff_injective_and_card p).mpr
      ⟨hp_injective, rfl⟩
  let ep : Fin n ≃ Fin n := Equiv.ofBijective p hp_bijective
  have hs_eq (i : Fin n) : p '' Set.Iic i = s i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨k, hk, rfl⟩
      exact hsmono (Set.mem_Iic.mp hk) (hp_mem k)
    · intro q hq
      obtain ⟨k, rfl⟩ := hp_bijective.2 q
      refine ⟨k, ?_, rfl⟩
      apply Set.mem_Iic.mpr
      by_contra hki
      have hik : i < k := lt_of_not_ge hki
      have hkpos : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) hik
      let kp : Fin n := ⟨k.val - 1, by omega⟩
      have hikp : i ≤ kp := by
        apply Fin.le_iff_val_le_val.mpr
        change i.val ≤ k.val - 1
        omega
      exact (hp_prev k hkpos) (hsmono hikp hq)
  let b' : Basis (Fin n) ℤ (Fin n → ℤ) := b.reindex ep.symm
  have hbimage (i : Fin n) : b' '' Set.Iic i = b '' s i := by
    rw [← hs_eq i]
    ext y
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨p k, ⟨k, hk, rfl⟩, by simp [b', ep]⟩
    · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      exact ⟨k, hk, by simp [b', ep]⟩
  have hspan' (i : Fin n) : realPrefixLattice x i =
      Submodule.span ℤ (b' '' Set.Iic i) := by
    rw [hbimage]
    exact hspan i
  refine ⟨b', hspan', ?_, ?_⟩
  · intro i j hij
    apply repr_eq_zero_of_mem_span_image b' (Set.Iic i)
    · rw [← hspan' i]
      exact self_mem_realPrefixLattice x i
    · exact fun hj ↦ (not_le_of_gt hij) (Set.mem_Iic.mp hj)
  · intro i
    simpa [b', ep] using hp_ne i

end Erdos3.IntegerBasisReduction.SaturatedFlag

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NaturalScaleIntegerWindow
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]

noncomputable def centeredIntegerBox (R : ι → ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (-(R i : ℤ)) (R i : ℤ))

@[simp] theorem mem_centeredIntegerBox (R : ι → ℕ) (x : ι → ℤ) :
    x ∈ centeredIntegerBox R ↔ ∀ i, |x i| ≤ (R i : ℤ) := by
  simp only [centeredIntegerBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

@[simp] theorem card_centeredIntegerBox (R : ι → ℕ) :
    (centeredIntegerBox R).card = ∏ i, (2 * R i + 1) := by
  rw [centeredIntegerBox, Fintype.card_piFinset]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  omega

theorem card_doubled_centeredIntegerBox_le (R : ι → ℕ) :
    (centeredIntegerBox (fun i => 2 * R i)).card ≤
      2 ^ Fintype.card ι * (centeredIntegerBox R).card := by
  rw [card_centeredIntegerBox, card_centeredIntegerBox]
  calc
    (∏ i, (2 * (2 * R i) + 1)) ≤ ∏ i, (2 * (2 * R i + 1)) := by
      gcongr with i
      omega
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

omit [Fintype ι] [DecidableEq ι] in
theorem card_mul_le_of_kernel_translates (φ : (ι → ℤ) →+ G)
    (S X : Finset (ι → ℤ)) (k : ℕ) (v : ι → ℤ) (hv : v ≠ 0)
    (hker : φ v = 0) (hinj : Set.InjOn φ (S : Set _))
    (hsub : ∀ x ∈ S, ∀ j < k, x + j • v ∈ X) : S.card * k ≤ X.card := by
  classical
  rw [← Finset.card_range k, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun z : (ι → ℤ) × ℕ => z.1 + z.2 • v)
  · intro z hz
    exact hsub z.1 (Finset.mem_product.mp hz).1 z.2
      (Finset.mem_range.mp (Finset.mem_product.mp hz).2)
  · intro x hx y hy hxy
    change x.1 + x.2 • v = y.1 + y.2 • v at hxy
    have hφ : φ x.1 = φ y.1 := by
      have h := congrArg φ hxy
      simpa only [map_add, map_nsmul, hker, nsmul_zero, add_zero] using h
    have hbase : x.1 = y.1 := hinj (Finset.mem_product.mp hx).1
      (Finset.mem_product.mp hy).1 hφ
    apply Prod.ext hbase
    have hmul : x.2 • v = y.2 • v := by
      rw [hbase] at hxy
      exact add_left_cancel hxy
    have hnonzero : ¬ ∀ i, v i = 0 := fun h => hv (funext h)
    obtain ⟨i, hi⟩ := not_forall.mp hnonzero
    have hiEq := congrFun hmul i
    simp only [Pi.smul_apply, nsmul_eq_mul] at hiEq
    exact_mod_cast mul_right_cancel₀ hi hiEq

theorem kernel_eq_zero_of_dense_integer_box (φ : (ι → ℤ) →+ G)
    (S : Finset (ι → ℤ)) (R : ι → ℕ) (k : ℕ)
    (hS : S ⊆ centeredIntegerBox R) (hinj : Set.InjOn φ (S : Set _))
    (hlarge : (centeredIntegerBox (fun i => 2 * R i)).card < S.card * k)
    (v : ι → ℤ) (hker : φ v = 0) (hshort : ∀ i, (k : ℤ) * |v i| ≤ (R i : ℤ)) :
    v = 0 := by
  by_contra hv
  apply (not_le_of_gt hlarge)
  apply card_mul_le_of_kernel_translates φ S (centeredIntegerBox (fun i => 2 * R i)) k v hv hker hinj
  intro x hx j hj
  apply (mem_centeredIntegerBox _ _).mpr
  intro i
  have hxi := (mem_centeredIntegerBox R x).mp (hS hx) i
  have hjk : (j : ℤ) ≤ k := by exact_mod_cast hj.le
  have hbound : |x i + (j : ℤ) * v i| ≤ 2 * (R i : ℤ) := by
    calc
      _ ≤ |x i| + |(j : ℤ) * v i| := abs_add_le _ _
      _ = |x i| + (j : ℤ) * |v i| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg j)]
      _ ≤ (R i : ℤ) + (k : ℤ) * |v i| :=
        add_le_add hxi (mul_le_mul_of_nonneg_right hjk (abs_nonneg _))
      _ ≤ 2 * (R i : ℤ) := by linarith only [hshort i]
  change |x i + j • v i| ≤ ((2 * R i : ℕ) : ℤ)
  simpa only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] using hbound

theorem injOn_small_integer_box_of_dense_subset (φ : (ι → ℤ) →+ G)
    (S : Finset (ι → ℤ)) (R r : ι → ℕ) (k : ℕ)
    (hS : S ⊆ centeredIntegerBox R) (hinj : Set.InjOn φ (S : Set _))
    (hlarge : (centeredIntegerBox (fun i => 2 * R i)).card < S.card * k)
    (hscale : ∀ i, 2 * k * r i ≤ R i) :
    Set.InjOn φ (centeredIntegerBox r : Set _) := by
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  apply kernel_eq_zero_of_dense_integer_box φ S R k hS hinj hlarge (x - y)
  · rw [map_sub, hxy, sub_self]
  · intro i
    have hx' := (mem_centeredIntegerBox r x).mp hx i
    have hy' := (mem_centeredIntegerBox r y).mp hy i
    have hscale' : 2 * (k : ℤ) * (r i : ℤ) ≤ R i := by exact_mod_cast hscale i
    calc
      (k : ℤ) * |(x - y) i| ≤ (k : ℤ) * (|x i| + |y i|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (Int.natCast_nonneg k)
      _ ≤ (k : ℤ) * ((r i : ℤ) + (r i : ℤ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hx' hy') (Int.natCast_nonneg k)
      _ = 2 * (k : ℤ) * (r i : ℤ) := by ring
      _ ≤ (R i : ℤ) := hscale'

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem integerSites_card_le {K S : Type*} [Fintype K] [Fintype S]
    (site : S → K → ℤ) (hsite : Function.Injective site) (R : ℕ)
    (hbound : ∀ s k, |site s k| ≤ (R : ℤ)) :
    Fintype.card S ≤ (2*R+1)^Fintype.card K := by
  classical
  let f : S → ↥(centeredIntegerBox (fun _ : K => R)) :=
    fun s => ⟨site s, (mem_centeredIntegerBox _ _).mpr (hbound s)⟩
  have hf : Function.Injective f := fun s t h => hsite (congrArg Subtype.val h)
  simpa only [Fintype.card_coe, card_centeredIntegerBox, Finset.prod_const,
    Finset.card_univ] using Fintype.card_le_of_injective f hf

theorem integerSites_card_le_exp {K S : Type*} [Fintype K] [Fintype S]
    (site : S → K → ℤ) (hsite : Function.Injective site) {P : ℝ} (hP : 0 ≤ P)
    (hK : (Fintype.card K : ℝ) ≤ P)
    (hbound : ∀ s k, |(site s k : ℝ)| ≤ Real.exp P) :
    (Fintype.card S : ℝ) ≤ Real.exp (P*(P+5)) := by
  have hcard := integerSites_card_le site hsite ⌈Real.exp P⌉₊ (fun s k => by
    exact_mod_cast (hbound s k).trans (Nat.le_ceil (Real.exp P)))
  have hceil := (Nat.ceil_lt_add_one (Real.exp_pos P).le).le
  have h1 : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have h5 : (5 : ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp (5 : ℝ)]
  have hbase : (2*⌈Real.exp P⌉₊+1 : ℝ) ≤ Real.exp (P+5) := by
    calc
      _ ≤ 5*Real.exp P := by linarith
      _ ≤ Real.exp P*Real.exp 5 := by nlinarith [Real.exp_pos P]
      _ = _ := (Real.exp_add P 5).symm
  calc
    _ ≤ ((2*⌈Real.exp P⌉₊+1 : ℕ) : ℝ)^Fintype.card K := by exact_mod_cast hcard
    _ ≤ (Real.exp (P+5))^Fintype.card K :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by simpa only [Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hbase) _
    _ = Real.exp ((Fintype.card K : ℝ)*(P+5)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK (by linarith))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem injOn_shrunk_integer_box_of_distinct_points
    {r : ℕ} {G : Type*} [AddCommGroup G] (J : Finset G) (hJ : J.Nonempty)
    (R : Fin r → ℕ) (η : (Fin r → ℤ) →+ G) (a : G)
    (hrepr : ∀ h ∈ J, ∃ x : Fin r → ℤ,
      (∀ i, |x i| ≤ (R i : ℤ)) ∧ h = a + η x) :
    let k := (2 ^ r * ∏ i, (2 * R i + 1)) / J.card + 1
    Set.InjOn η (centeredIntegerBox (fun i => R i / (2 * k)) : Set _) := by
  intro k
  classical
  have hall (h : {h // h ∈ J}) : ∃ x : Fin r → ℤ,
      (∀ i, |x i| ≤ (R i : ℤ)) ∧ h.val = a + η x :=
    hrepr h.val h.property
  choose x hx heq using hall
  have hηx : Function.Injective (η ∘ x) := by
    intro h h' hh
    apply Subtype.ext
    rw [heq h, heq h']
    exact congrArg (fun z => a + z) hh
  have hxinj : Function.Injective x := by
    intro h h' hh
    exact hηx (congrArg η hh)
  let S := Finset.univ.image x
  have hS : S ⊆ centeredIntegerBox R := by
    intro z hz
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_centeredIntegerBox R (x h)).mpr (hx h)
  have hScard : S.card = J.card := by
    rw [show S.card = (Finset.univ.image x).card from rfl,
      Finset.card_image_of_injective _ hxinj, Finset.card_univ, Fintype.card_coe]
  have hinj : Set.InjOn η (S : Set _) := by
    intro z hz w hw hzw
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hw
    exact congrArg x (hηx hzw)
  apply injOn_small_integer_box_of_dense_subset η S R (fun i => R i / (2 * k)) k hS hinj
  · apply (card_doubled_centeredIntegerBox_le R).trans_lt
    rw [card_centeredIntegerBox, Fintype.card_fin, hScard]
    exact Nat.lt_mul_div_succ (2 ^ r * ∏ i, (2 * R i + 1)) hJ.card_pos
  · intro i
    exact Nat.mul_div_le (R i) (2 * k)

theorem injOn_shrunk_integer_box_of_distinct_residues
    {r N : ℕ} [NeZero N] (J : Finset (ZMod N)) (hJ : J.Nonempty)
    (R : Fin r → ℕ) (η : (Fin r → ℤ) →+ ℤ) (a : ℤ)
    (hrepr : ∀ h ∈ J, ∃ x : Fin r → ℤ,
      (∀ i, |x i| ≤ (R i : ℤ)) ∧ (h.val : ℤ) = a + η x) :
    let k := (2 ^ r * ∏ i, (2 * R i + 1)) / J.card + 1
    Set.InjOn ((Int.castAddHom (ZMod N)).comp η)
      (centeredIntegerBox (fun i => R i / (2 * k)) : Set _) := by
  apply injOn_shrunk_integer_box_of_distinct_points J hJ R
    ((Int.castAddHom (ZMod N)).comp η) (a : ZMod N)
  intro h hh
  obtain ⟨x, hx, heq⟩ := hrepr h hh
  refine ⟨x, hx, ?_⟩
  change h = (a : ZMod N) + (η x : ZMod N)
  simpa only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] using
    congrArg (fun z : ℤ => (z : ZMod N)) heq

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def naturalScaleIntegerWindow (J : Type*) [Fintype J] (H : ℝ) (N : ℕ) :
    Finset (J → ℤ) := centeredIntegerBox (fun _ : J => ⌈H * (N : ℝ)⌉₊)

theorem mem_naturalScaleIntegerWindow_of_bound {J : Type*} [Fintype J]
    (H : ℝ) (N : ℕ) (z : J → ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ H * N) :
    z ∈ naturalScaleIntegerWindow J H N := by
  apply (mem_centeredIntegerBox _ _).mpr
  intro j
  exact_mod_cast (hz j).trans (Nat.le_ceil (H * (N : ℝ)))

theorem naturalScaleIntegerWindow_card_le (J : Type*) [Fintype J]
    {H : ℝ} (hH : 0 ≤ H) {N : ℕ} (hN : 0 < N) :
    ((naturalScaleIntegerWindow J H N).card : ℝ) ≤
      (2 * H + 3) ^ Fintype.card J * (N : ℝ) ^ Fintype.card J := by
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hH (Nat.cast_nonneg N))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : 2 * (⌈H * (N : ℝ)⌉₊ : ℝ) + 1 ≤ (2 * H + 3) * N := by nlinarith
  have he : ((naturalScaleIntegerWindow J H N).card : ℝ) =
      (2 * (⌈H * (N : ℝ)⌉₊ : ℝ) + 1) ^ Fintype.card J := by
    simp only [naturalScaleIntegerWindow, card_centeredIntegerBox, Finset.prod_const,
      Finset.card_univ, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [he]
  exact (pow_le_pow_left₀ (by positivity) hb _).trans_eq (mul_pow _ _ _)

noncomputable def naturalScaleProductWindow {A : Type*} [Fintype A]
    (J : A → Type*) [∀ a, Fintype (J a)] (H : A → ℝ) (N : A → ℕ) :
    Finset (∀ a, J a → ℤ) :=
  Fintype.piFinset (fun a => naturalScaleIntegerWindow (J a) (H a) (N a))

theorem mem_naturalScaleProductWindow_iff {A : Type*} [Fintype A]
    (J : A → Type*) [∀ a, Fintype (J a)] (H : A → ℝ) (N : A → ℕ)
    (z : ∀ a, J a → ℤ) :
    z ∈ naturalScaleProductWindow J H N ↔ ∀ a, z a ∈ naturalScaleIntegerWindow (J a) (H a) (N a) := by
  simp only [naturalScaleProductWindow, Fintype.mem_piFinset]

theorem naturalScaleProductWindow_card_le {A : Type*} [Fintype A]
    (J : A → Type*) [∀ a, Fintype (J a)] (H : A → ℝ) (N : A → ℕ)
    (hH : ∀ a, 0 ≤ H a) (hN : ∀ a, 0 < N a) :
    ((naturalScaleProductWindow J H N).card : ℝ) ≤
      (∏ a, (2 * H a + 3) ^ Fintype.card (J a)) *
        ∏ a, (N a : ℝ) ^ Fintype.card (J a) := by
  simp only [naturalScaleProductWindow, Fintype.card_piFinset, Nat.cast_prod]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun a _ => naturalScaleIntegerWindow_card_le (J a) (hH a) (hN a))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.MahlerBasis
noncomputable section
namespace OAI

section

namespace Erdos3.IntegerBasisReduction.Mahler

open scoped BigOperators
open Module

abbrev IntegralPoint (n : ℕ) := Fin n → ℤ

def integralEmbed {n : ℕ} (x : IntegralPoint n) : Fin n → ℝ :=
  fun i ↦ (x i : ℝ)

@[simp]
theorem integralEmbed_zero {n : ℕ} :
    integralEmbed (0 : IntegralPoint n) = 0 := by
  ext i
  simp [integralEmbed]

@[simp]
theorem integralEmbed_add {n : ℕ} (x y : IntegralPoint n) :
    integralEmbed (x + y) = integralEmbed x + integralEmbed y := by
  ext i
  simp [integralEmbed]

@[simp]
theorem integralEmbed_zsmul {n : ℕ} (a : ℤ) (x : IntegralPoint n) :
    integralEmbed (a • x) = (a : ℝ) • integralEmbed x := by
  ext i
  simp [integralEmbed]

def AdmitsIndependent {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ))
    (k : ℕ) (r : ℝ) : Prop :=
  ∃ v : Fin k → IntegralPoint n,
    LinearIndependent ℝ (fun j ↦ integralEmbed (v j)) ∧
      ∀ j, p (integralEmbed (v j)) ≤ r

noncomputable def successiveMinimum {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ)) (i : Fin n) : ℝ :=
  sInf {r : ℝ | AdmitsIndependent p (i.val + 1) r}

theorem AdmitsIndependent.mono {n k : ℕ}
    {p : Seminorm ℝ (Fin n → ℝ)} {r R : ℝ}
    (h : AdmitsIndependent p k r) (hrR : r ≤ R) :
    AdmitsIndependent p k R := by
  obtain ⟨v, hvli, hvr⟩ := h
  exact ⟨v, hvli, fun j ↦ (hvr j).trans hrR⟩

theorem AdmitsIndependent.nonneg {n k : ℕ}
    {p : Seminorm ℝ (Fin n → ℝ)} {r : ℝ}
    (hk : 0 < k) (h : AdmitsIndependent p k r) : 0 ≤ r := by
  obtain ⟨v, _hvli, hvr⟩ := h
  exact (apply_nonneg p (integralEmbed (v ⟨0, hk⟩))).trans (hvr ⟨0, hk⟩)

theorem successiveMinimum_nonneg {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ)) (i : Fin n) :
    0 ≤ successiveMinimum p i := by
  rw [successiveMinimum]
  exact Real.sInf_nonneg fun _r hr ↦
    hr.nonneg (Nat.succ_pos i.val)

theorem successiveMinimum_le_of_admits {n : ℕ}
    {p : Seminorm ℝ (Fin n → ℝ)} {i : Fin n} {r : ℝ}
    (h : AdmitsIndependent p (i.val + 1) r) :
    successiveMinimum p i ≤ r := by
  rw [successiveMinimum]
  exact csInf_le
    ⟨0, fun R hR ↦ hR.nonneg (Nat.succ_pos i.val)⟩ h

noncomputable def mahlerFactor {n : ℕ} (i : Fin n) : ℝ :=
  if i.val = 0 then 1 else (i.val + 1 : ℝ) / 2

@[simp]
theorem mahlerFactor_zero {n : ℕ} (i : Fin n) (hi : i.val = 0) :
    mahlerFactor i = 1 := by
  simp [mahlerFactor, hi]

theorem mahlerFactor_of_pos {n : ℕ} (i : Fin n) (hi : 0 < i.val) :
    mahlerFactor i = (i.val + 1 : ℝ) / 2 := by
  simp [mahlerFactor, Nat.ne_of_gt hi]

theorem mahlerFactor_nonneg {n : ℕ} (i : Fin n) :
    0 ≤ mahlerFactor i := by
  by_cases hi : i.val = 0
  · rw [mahlerFactor_zero i hi]
    positivity
  · rw [mahlerFactor_of_pos i (Nat.pos_of_ne_zero hi)]
    positivity

theorem mahlerFactor_le_rank {n : ℕ} (i : Fin n) :
    mahlerFactor i ≤ (n : ℝ) := by
  by_cases hi : i.val = 0
  · rw [mahlerFactor_zero i hi]
    exact_mod_cast (show 1 ≤ n by omega)
  · rw [mahlerFactor_of_pos i (Nat.pos_of_ne_zero hi)]
    have hin : i.val + 1 ≤ n := i.isLt
    have hin' : (i.val + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin
    nlinarith [show (0 : ℝ) ≤ n by positivity]

def IsDefinite {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ)) : Prop :=
  ∀ x, p x = 0 → x = 0

theorem isDefinite_gaugeSeminorm {n : ℕ} {s : Set (Fin n → ℝ)}
    (hs₀ : Balanced ℝ s) (hs₁ : Convex ℝ s) (hs₂ : Absorbent ℝ s)
    (hb : Bornology.IsVonNBounded ℝ s) :
    IsDefinite (gaugeSeminorm hs₀ hs₁ hs₂) := by
  intro x hx
  exact (gauge_eq_zero hs₂ hb).mp hx

def IsMahlerBasis {n : ℕ} (p : Seminorm ℝ (Fin n → ℝ))
    (b : Basis (Fin n) ℤ (IntegralPoint n)) : Prop :=
  ∀ i, p (integralEmbed (b i)) ≤
    mahlerFactor i * successiveMinimum p i

def MahlerBasisStatement : Prop :=
  ∀ (n : ℕ) (p : Seminorm ℝ (Fin n → ℝ)),
    IsDefinite p →
      ∃ b : Basis (Fin n) ℤ (IntegralPoint n), IsMahlerBasis p b

theorem exists_isMahlerBasis_zero (p : Seminorm ℝ (Fin 0 → ℝ)) :
    ∃ b : Basis (Fin 0) ℤ (IntegralPoint 0), IsMahlerBasis p b := by
  refine ⟨Pi.basisFun ℤ (Fin 0), ?_⟩
  intro i
  exact Fin.elim0 i

theorem exists_isMahlerBasis_one (p : Seminorm ℝ (Fin 1 → ℝ)) :
    ∃ b : Basis (Fin 1) ℤ (IntegralPoint 1), IsMahlerBasis p b := by
  let b : Basis (Fin 1) ℤ (IntegralPoint 1) := Pi.basisFun ℤ (Fin 1)
  let u : IntegralPoint 1 := b 0
  have hu_real : integralEmbed u = Pi.basisFun ℝ (Fin 1) 0 := by
    ext j
    fin_cases j
    simp [u, b, integralEmbed]
  have hu_ne : integralEmbed u ≠ 0 := by
    rw [hu_real]
    exact (Pi.basisFun ℝ (Fin 1)).ne_zero 0
  have hadmits :
      AdmitsIndependent p 1 (p (integralEmbed u)) := by
    refine ⟨fun _ ↦ u, ?_, fun _ ↦ le_rfl⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hgj : g 0 = 0 := by
      by_contra hg0
      apply hu_ne
      have hsmul : g 0 • integralEmbed u = 0 := by
        simpa using hg
      exact (smul_eq_zero.mp hsmul).resolve_left hg0
    simpa [Subsingleton.elim j 0] using hgj
  refine ⟨b, ?_⟩
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [mahlerFactor_zero (0 : Fin 1) rfl, one_mul]
  change p (integralEmbed u) ≤ successiveMinimum p 0
  rw [successiveMinimum]
  refine le_csInf ⟨p (integralEmbed u), hadmits⟩ ?_
  intro r hr
  obtain ⟨v, hvli, hvr⟩ := hr
  let z : ℤ := v 0 0
  have hz : z ≠ 0 := by
    intro hz0
    have hv0 : integralEmbed (v 0) = 0 := by
      ext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      change ((v 0 0 : ℤ) : ℝ) = 0
      exact_mod_cast hz0
    exact (hvli.ne_zero 0) hv0
  have hv_eq : integralEmbed (v 0) = (z : ℝ) • integralEmbed u := by
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp [integralEmbed, u, b, z]
  have hzabs_int : (1 : ℤ) ≤ |z| := by
    have : (0 : ℤ) < |z| := abs_pos.mpr hz
    omega
  have hzabs_real : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast hzabs_int
  calc
    p (integralEmbed u) ≤ |(z : ℝ)| * p (integralEmbed u) := by
      nlinarith [apply_nonneg p (integralEmbed u)]
    _ = p ((z : ℝ) • integralEmbed u) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ = p (integralEmbed (v 0)) := by rw [hv_eq]
    _ ≤ r := hvr 0

theorem IsMahlerBasis.first {n : ℕ} {p : Seminorm ℝ (Fin n → ℝ)}
    {b : Basis (Fin n) ℤ (IntegralPoint n)} (hb : IsMahlerBasis p b)
    (i : Fin n) (hi : i.val = 0) :
    p (integralEmbed (b i)) ≤ successiveMinimum p i := by
  simpa [IsMahlerBasis, mahlerFactor, hi] using hb i

theorem IsMahlerBasis.later {n : ℕ} {p : Seminorm ℝ (Fin n → ℝ)}
    {b : Basis (Fin n) ℤ (IntegralPoint n)} (hb : IsMahlerBasis p b)
    (i : Fin n) (hi : 0 < i.val) :
    p (integralEmbed (b i)) ≤
      (i.val + 1 : ℝ) / 2 * successiveMinimum p i := by
  simpa [IsMahlerBasis, mahlerFactor, Nat.ne_of_gt hi] using hb i

theorem IsMahlerBasis.le_rank_mul_successiveMinimum {n : ℕ}
    {p : Seminorm ℝ (Fin n → ℝ)}
    {b : Basis (Fin n) ℤ (IntegralPoint n)} (hb : IsMahlerBasis p b)
    (i : Fin n) :
    p (integralEmbed (b i)) ≤ (n : ℝ) * successiveMinimum p i := by
  exact (hb i).trans <| mul_le_mul_of_nonneg_right
    (mahlerFactor_le_rank i) (successiveMinimum_nonneg p i)

theorem seminorm_sum_le {n : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (p : Seminorm ℝ E) (a : Fin n → ℝ) (e : Fin n → E) :
    p (∑ i, a i • e i) ≤ ∑ i, |a i| * p (e i) := by
  calc
    p (∑ i, a i • e i) ≤ ∑ i, p (a i • e i) :=
      Finset.le_sum_of_subadditive p (by simp)
        (fun x y ↦ map_add_le_add p x y) Finset.univ (fun i ↦ a i • e i)
    _ = ∑ i, |a i| * p (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul_eq_mul]
      exact congrArg (fun t : ℝ ↦ t * p (e i)) (Real.norm_eq_abs (a i))

theorem seminorm_sum_basis_le {n : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (p : Seminorm ℝ E) (a : Fin n → ℝ) (e : Fin n → E)
    (M : ℝ) (hM : ∀ i, |a i| * p (e i) ≤ M) :
    p (∑ i, a i • e i) ≤ (n : ℝ) * M := by
  refine (seminorm_sum_le p a e).trans ?_
  calc
    (∑ i, |a i| * p (e i)) ≤ ∑ _i : Fin n, M :=
      Finset.sum_le_sum fun i _ ↦ hM i
    _ = (n : ℝ) * M := by simp

theorem seminorm_sum_integralBasis_le {n : ℕ}
    (p : Seminorm ℝ (Fin n → ℝ))
    (b : Basis (Fin n) ℤ (IntegralPoint n)) (a : Fin n → ℝ)
    (M : ℝ)
    (hM : ∀ i, |a i| * p (integralEmbed (b i)) ≤ M) :
    p (∑ i, a i • integralEmbed (b i)) ≤ (n : ℝ) * M :=
  seminorm_sum_basis_le p a (fun i ↦ integralEmbed (b i)) M hM

theorem IsMahlerBasis.seminorm_sum_le {n : ℕ}
    {p : Seminorm ℝ (Fin n → ℝ)}
    {b : Basis (Fin n) ℤ (IntegralPoint n)} (hb : IsMahlerBasis p b)
    (a : Fin n → ℝ) :
    p (∑ i, a i • integralEmbed (b i)) ≤
      ∑ i, |a i| *
        (mahlerFactor i * successiveMinimum p i) := by
  refine (Erdos3.IntegerBasisReduction.Mahler.seminorm_sum_le
    p a (fun i ↦ integralEmbed (b i))).trans ?_
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)

end Erdos3.IntegerBasisReduction.Mahler

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.IntegerPeriodicTorusLift
noncomputable section
namespace OAI

section

namespace Erdos3

variable {ι : Type*}

noncomputable def integerPeriodicTorusLift (F : (ι → ℝ) → ℂ) (x : UnitAddTorus ι) : ℂ :=
  F (fun i => (AddCircle.equivIoc 1 0 (x i)).val)

theorem integerPeriodicTorusLift_coe (F : (ι → ℝ) → ℂ)
    (hF : ∀ (x : ι → ℝ) (n : ι → ℤ), F (fun i => x i + (n i : ℝ)) = F x)
    (x : ι → ℝ) : integerPeriodicTorusLift F (fun i => (x i : UnitAddCircle)) = F x := by
  classical
  let y : ι → ℝ := fun i => (AddCircle.equivIoc 1 0 (x i : UnitAddCircle)).val
  have hzero (i : ι) : (((y i - x i : ℝ) : UnitAddCircle)) = 0 := by
    simp [y]
  choose n hn using fun i => (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp (hzero i)
  have hy : y = fun i => x i + (n i : ℝ) := by
    funext i
    have hi : (n i : ℝ) = y i - x i := by simpa only [zsmul_eq_mul, mul_one] using hn i
    linarith
  change F y = F x
  rw [hy, hF]

theorem continuous_integerPeriodicTorusLift (F : (ι → ℝ) → ℂ) (hc : Continuous F)
    (hF : ∀ (x : ι → ℝ) (n : ι → ℤ), F (fun i => x i + (n i : ℝ)) = F x) :
    Continuous (integerPeriodicTorusLift F) := by
  have hq : IsOpenQuotientMap (fun x : ι → ℝ => fun i => (x i : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  apply hq.isQuotientMap.continuous_iff.mpr
  convert hc using 1
  funext x
  exact integerPeriodicTorusLift_coe F hF x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.DenseRealBoxCell
noncomputable section
namespace OAI

section

namespace Erdos3.FreimanModel

open scoped Pointwise

theorem card_image_eq_of_same_fibers {α β γ : Type*} [Nonempty α]
    [DecidableEq β] [DecidableEq γ] (A : Finset α) (f : α → β) (g : α → γ)
    (hrel : ∀ x ∈ A, ∀ y ∈ A, f x = f y ↔ g x = g y) :
    (A.image f).card = (A.image g).card := by
  classical
  let r := Function.invFunOn f (A : Set α)
  have hr {y : β} (hy : y ∈ A.image f) : r y ∈ A ∧ f (r y) = y :=
    Function.invFunOn_pos (Finset.mem_image.mp hy)
  have hinj : Set.InjOn (g ∘ r) (A.image f : Set β) := by
    intro y hy z hz h
    have he := (hrel (r y) (hr hy).1 (r z) (hr hz).1).mpr h
    simpa only [(hr hy).2, (hr hz).2] using he
  have himage : (A.image f).image (g ∘ r) = A.image g := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨r y, (hr hy).1, rfl⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hfx : f x ∈ A.image f := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨f x, hfx,
        (hrel (r (f x)) (hr hfx).1 x hx).mp (hr hfx).2⟩
  rw [← himage, Finset.card_image_of_injOn hinj]

theorem card_difference_image_of_freiman {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]
    (A : Finset G) (f : G → H)
    (hf : IsAddFreimanIso 2 (A : Set G) (A.image f : Set H) f) :
    ((A.image f - A.image f).card : ℕ) = (A - A).card := by
  have hrel : ∀ x ∈ A ×ˢ A, ∀ y ∈ A ×ˢ A,
      x.1 - x.2 = y.1 - y.2 ↔ f x.1 - f x.2 = f y.1 - f y.2 := by
    intro x hx y hy
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
    rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add]
    exact (hf.add_eq_add hx1 hy2 hy1 hx2).symm
  have hcard := card_image_eq_of_same_fibers (A ×ˢ A)
    (fun x => x.1 - x.2) (fun x => f x.1 - f x.2) hrel
  have hout : (A ×ˢ A).image (fun x => f x.1 - f x.2) = A.image f - A.image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
      exact Finset.mem_sub.mpr ⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        f y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩
    · intro hz
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_sub.mp hz
      obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, hyv⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩,
        by change f x - f y = z; rw [hxu, hyv]; exact huv⟩
  simpa only [hout, Finset.image_sub_product] using hcard.symm

theorem exists_nonempty_large_fiber {α β : Type*} [Fintype β] [Nonempty β] [DecidableEq β]
    (A : Finset α) (hA : A.Nonempty) (f : α → β) :
    ∃ b : β, (A.filter fun x => f x = b).Nonempty ∧
      A.card ≤ Fintype.card β * (A.filter fun x => f x = b).card := by
  classical
  let k := Fintype.card β
  have hk : 0 < k := Fintype.card_pos
  let n := (A.card - 1) / k
  have hApos := hA.card_pos
  have hkn : k * n < A.card := by
    have hle : k * n ≤ A.card - 1 := Nat.mul_div_le (A.card - 1) k
    omega
  obtain ⟨b, _, hcard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := A) (t := Finset.univ) (f := f) (fun _ _ => Finset.mem_univ _)
      (by simpa only [Finset.card_univ] using hkn)
  refine ⟨b, Finset.card_pos.mp ((Nat.zero_le n).trans_lt hcard), ?_⟩
  have hceil : A.card - 1 < k * (n + 1) := Nat.lt_mul_div_succ (A.card - 1) hk
  have hmul : k * (n + 1) ≤ k * (A.filter fun x => f x = b).card :=
    Nat.mul_le_mul_left k (by omega)
  change A.card ≤ k * (A.filter fun x => f x = b).card
  omega

end Erdos3.FreimanModel

end

section

namespace Erdos3

noncomputable def realBoxCellCount (C : ℝ) (q : ℕ) : ℕ := ⌊2 * q * C⌋₊ + 1

theorem realBoxCellCount_pos (C : ℝ) (q : ℕ) : 0 < realBoxCellCount C q := by
  unfold realBoxCellCount
  omega

theorem realBoxCellCount_le {C : ℝ} (hC : 0 ≤ C) (q : ℕ) :
    (realBoxCellCount C q : ℝ) ≤ 2 * q * C + 1 := by
  unfold realBoxCellCount
  push_cast
  exact add_le_add (Nat.floor_le (by positivity)) (le_refl 1)

theorem realBoxCell_floor_lt {C : ℝ} (q : ℕ) (y : ℝ) (hy : |y| ≤ C) :
    ⌊(q : ℝ) * (y + C)⌋₊ < realBoxCellCount C q := by
  have hupper : (q : ℝ) * (y + C) ≤ 2 * q * C := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 (Nat.cast_nonneg (α := ℝ) q)
    nlinarith
  exact Nat.lt_succ_of_le (Nat.floor_mono hupper)

noncomputable def realBoxCellCenter (C : ℝ) (q n : ℕ) : ℝ :=
  ((n : ℝ) + 1 / 2) / q - C

theorem realBoxCell_offset {C : ℝ} (q : ℕ) (hq : 0 < q) (y : ℝ) (hy : |y| ≤ C) :
    |y - realBoxCellCenter C q ⌊(q : ℝ) * (y + C)⌋₊| ≤ (1 / 2 : ℝ) / q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnonneg : 0 ≤ (q : ℝ) * (y + C) := by
    exact mul_nonneg hqR.le (by linarith [(abs_le.mp hy).1])
  have hlo := Nat.floor_le hnonneg
  have hhi := Nat.lt_floor_add_one ((q : ℝ) * (y + C))
  have he : (q : ℝ) * (y - realBoxCellCenter C q ⌊(q : ℝ) * (y + C)⌋₊) =
      (q : ℝ) * (y + C) - (⌊(q : ℝ) * (y + C)⌋₊ + (1 / 2 : ℝ)) := by
    unfold realBoxCellCenter
    field_simp
    ring
  apply (le_div_iff₀ hqR).mpr
  calc
    _ = |(q : ℝ) * (y - realBoxCellCenter C q ⌊(q : ℝ) * (y + C)⌋₊)| := by
      rw [abs_mul, abs_of_pos hqR]
      ring
    _ ≤ _ := by rw [he]; apply abs_le.mpr; constructor <;> linarith

theorem exists_dense_real_box_cell {ι α : Type} [Fintype ι]
    (S : Finset α) (hS : S.Nonempty) (y : α → ι → ℝ)
    {C : ℝ} (hbound : ∀ a ∈ S, ∀ i, |y a i| ≤ C)
    (q : ℕ) (hq : 0 < q) :
    ∃ T ⊆ S, T.Nonempty ∧ S.card ≤ realBoxCellCount C q ^ Fintype.card ι * T.card ∧
      ∃ c : ι → ℝ, (∀ i, |c i| ≤ C + (1 / 2 : ℝ) / q) ∧
        ∀ a ∈ T, ∀ i, |y a i - c i| ≤ (1 / 2 : ℝ) / q := by
  classical
  let m := realBoxCellCount C q
  have hm : 0 < m := realBoxCellCount_pos C q
  let : NeZero m := ⟨hm.ne'⟩
  let label (a : α) (i : ι) : Fin m :=
    ⟨⌊(q : ℝ) * (y a i + C)⌋₊ % m, Nat.mod_lt _ hm⟩
  obtain ⟨b, hT, hcard⟩ := FreimanModel.exists_nonempty_large_fiber S hS label
  let T := S.filter (fun a => label a = b)
  let c : ι → ℝ := fun i => realBoxCellCenter C q (b i).val
  have hclose : ∀ a ∈ T, ∀ i, |y a i - c i| ≤ (1 / 2 : ℝ) / q := by
    intro a ha i
    have haS := (Finset.mem_filter.mp ha).1
    have he := congrArg Fin.val (congrFun (Finset.mem_filter.mp ha).2 i)
    change ⌊(q : ℝ) * (y a i + C)⌋₊ % m = (b i).val at he
    rw [Nat.mod_eq_of_lt (realBoxCell_floor_lt q (y a i) (hbound a haS i))] at he
    dsimp only [c]
    rw [← he]
    exact realBoxCell_offset q hq (y a i) (hbound a haS i)
  refine ⟨T, Finset.filter_subset _ _, hT, ?_, c, ?_, hclose⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin] using hcard
  · obtain ⟨a, ha⟩ := hT
    intro i
    calc
      |c i| = |y a i - (y a i - c i)| := by congr 1; ring
      _ ≤ |y a i| + |y a i - c i| := abs_sub _ _
      _ ≤ C + (1 / 2 : ℝ) / q := add_le_add
        (hbound a (Finset.mem_filter.mp ha).1 i) (hclose a ha i)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ScaledLinearResidual
noncomputable section
namespace OAI

section

namespace Erdos3

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

noncomputable def scaledLinearResidual (E : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] V) (q : ℝ) :
    V →ₗ[ℝ] V := q • LinearMap.id - T.comp E

theorem scaledLinearResidual_apply (E : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] V) (q : ℝ) (x : V) :
    scaledLinearResidual E T q x = q • x - T (E x) := rfl

theorem scaledLinearResidual_evaluation (E : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] V) (q : ℝ)
    (hT : ∀ x, E (T (E x)) = q • E x) (x : V) :
    E (scaledLinearResidual E T q x) = 0 := by
  rw [scaledLinearResidual_apply, map_sub, map_smul, hT, sub_self]

theorem scaledLinearResidual_on_kernel (E : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] V) (q : ℝ)
    (x : V) (hx : E x = 0) : scaledLinearResidual E T q x = q • x := by
  rw [scaledLinearResidual_apply, hx, map_zero, sub_zero]

theorem scaledLinearResidual_factor_iff (E : V →ₗ[ℝ] W) (T : W →ₗ[ℝ] V)
    {q : ℝ} (hq : q ≠ 0) (hT : ∀ x, E (T (E x)) = q • E x) (L : V →ₗ[ℝ] ℝ) :
    L.comp (scaledLinearResidual E T q) = 0 ↔ ∃ M : W →ₗ[ℝ] ℝ, L = M.comp E := by
  constructor
  · intro h
    refine ⟨q⁻¹ • L.comp T, ?_⟩
    ext x
    have hx := DFunLike.congr_fun h x
    simp only [LinearMap.comp_apply, scaledLinearResidual_apply, map_sub, map_smul,
      smul_eq_mul, LinearMap.zero_apply, sub_eq_zero] at hx
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← hx, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  · rintro ⟨M, rfl⟩
    ext x
    simp only [LinearMap.comp_apply, scaledLinearResidual_evaluation E T q hT,
      map_zero, LinearMap.zero_apply]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.HaarMixedCenter
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem haar_mixed_center_integral {Ω G : Type*} [MeasurableSpace Ω]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (z : Ω → G) (hz : Measurable z)
    (φ : G → ℝ) (hφ : Measurable φ) {C : ℝ} (hbound : ∀ x, ‖φ x‖ ≤ C) :
    (∫ center, ∫ ω, φ (center + z ω) ∂ν ∂μ) = ∫ x, φ x ∂μ := by
  have hi : Integrable (fun p : G × Ω => φ (p.1 + z p.2)) (μ.prod ν) :=
    Integrable.of_bound (hφ.comp (measurable_fst.add (hz.comp measurable_snd))).aestronglyMeasurable
      C (ae_of_all _ (fun p => hbound _))
  rw [integral_integral_swap hi]
  simp only [integral_add_right_eq_self, integral_const, probReal_univ, one_smul]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ContinuousImageFactor
noncomputable section
namespace OAI

section

namespace Erdos3

open Topology

theorem exists_continuous_image_factor {X Y Z : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    [TopologicalSpace Z] (E : X → Y) (hE : Continuous E) (f : X → Z) (hf : Continuous f)
    (hfactor : ∀ x y, E x = E y → f x = f y) :
    ∃ g : Set.range E → Z, Continuous g ∧ ∀ x, g (Set.rangeFactorization E x) = f x := by
  let e : C(X, Set.range E) := ⟨Set.rangeFactorization E, hE.rangeFactorization⟩
  have hq : IsQuotientMap e :=
    IsQuotientMap.of_surjective_continuous Set.rangeFactorization_surjective hE.rangeFactorization
  have hfac : Function.FactorsThrough (⟨f, hf⟩ : C(X, Z)) e :=
    fun x y hxy => hfactor x y (congrArg Subtype.val hxy)
  let g := hq.lift ⟨f, hf⟩ hfac
  refine ⟨g, g.continuous, ?_⟩
  intro x
  exact DFunLike.congr_fun (hq.lift_comp ⟨f, hf⟩ hfac) x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.DensityIntegralBound
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem density_mul_integrable {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : X → ℝ) (hD : Integrable D μ) (f : X → ℂ)
    (hf : AEStronglyMeasurable f μ) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    Integrable (fun x => (D x : ℂ) * f x) μ :=
  hD.ofReal.mul_bdd hf (ae_of_all μ hbound)

theorem norm_density_integral_le_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : X → ℝ) (hD : Integrable D μ) (hD0 : ∀ x, 0 ≤ D x)
    (hDmass : (∫ x, D x ∂μ) = 1) (f : X → ℂ) (hbound : ∀ x, ‖f x‖ ≤ 1) :
    ‖∫ x, (D x : ℂ) * f x ∂μ‖ ≤ 1 := by
  rw [← hDmass]
  apply norm_integral_le_of_norm_le hD
  apply ae_of_all
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hD0 x)]
  exact mul_le_of_le_one_right (hD0 x) (hbound x)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ProbabilityIntegralApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem probability_integral_approximation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → ℂ)
    (hf : Integrable f μ) (hg : Integrable g μ) {η : ℝ}
    (he : ∀ x, ‖f x - g x‖ ≤ η) :
    ‖(∫ x, f x ∂μ) - ∫ x, g x ∂μ‖ ≤ η := by
  rw [← integral_sub hf hg]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (ae_of_all μ he)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SplitGroupRelative
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G H : Type*} [Group G] [Group H] (q : G →* H) (d : H →* G)

def splitRelativePart (g : G) : G := g * (d (q g))⁻¹

theorem splitRelativePart_factorization (g : G) : splitRelativePart q d g * d (q g) = g := by
  simp [splitRelativePart]

theorem splitRelativePart_projection (hd : ∀ h, q (d h) = h) (g : G) :
    q (splitRelativePart q d g) = 1 := by
  simp only [splitRelativePart, map_mul, map_inv, hd, mul_inv_cancel]

theorem splitRelativePart_mul (g h : G) :
    splitRelativePart q d (g * h) =
      splitRelativePart q d g * (d (q g) * splitRelativePart q d h * (d (q g))⁻¹) := by
  simp only [splitRelativePart, map_mul]
  group

theorem splitRelativePart_same_projection {g h : G} (hproj : q g = q h) :
    splitRelativePart q d g * (splitRelativePart q d h)⁻¹ = g * h⁻¹ := by
  simp only [splitRelativePart, hproj]
  group

theorem splitRelativePart_pair_mem (hd : ∀ h, q (d h) = h) (U : Subgroup G)
    {g h : G} (hg : g ∈ U) (hh : h ∈ U) (hproj : q g = q h) :
    splitRelativePart q d g * (splitRelativePart q d h)⁻¹ ∈ U ⊓ q.ker := by
  constructor
  · rw [splitRelativePart_same_projection q d hproj]
    exact U.mul_mem hg (U.inv_mem hh)
  · change q (splitRelativePart q d g * (splitRelativePart q d h)⁻¹) = 1
    rw [map_mul, map_inv, splitRelativePart_projection q d hd,
      splitRelativePart_projection q d hd, inv_one, mul_one]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SortedPositiveWeights
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_sorted_positive_weights {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 1 ≤ w i) :
    ∃ (e : Equiv.Perm (Fin d)) (a : ℕ), a ≤ d ∧ Monotone (w ∘ e) ∧
      ∀ i, i.val < a ↔ w (e i) = 1 := by
  classical
  let e := Tuple.sort w
  let a := (Finset.univ.filter (fun i => w (e i) ≤ 1)).card
  have hm : Monotone (w ∘ e) := Tuple.monotone_sort w
  refine ⟨e, a, ?_, hm, ?_⟩
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)
  · intro i
    have hi : i.val < a ↔ w (e i) ≤ 1 :=
      Tuple.lt_card_le_iff_apply_le_of_monotone hm
    exact hi.trans ⟨fun h => Nat.le_antisymm h (hw (e i)), fun h => h.le⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CommonKernelRangeEquiv
noncomputable section
namespace OAI

section

namespace Erdos3

variable {K A B C : Type*} [Field K] [AddCommGroup A] [Module K A]
  [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

noncomputable def commonKernelRangeEquiv (f : A →ₗ[K] B) (g : A →ₗ[K] C)
    (h : LinearMap.ker f = LinearMap.ker g) : LinearMap.range f ≃ₗ[K] LinearMap.range g :=
  f.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ h).trans g.quotKerEquivRange)

theorem commonKernelRangeEquiv_apply (f : A →ₗ[K] B) (g : A →ₗ[K] C)
    (h : LinearMap.ker f = LinearMap.ker g) (x : A) :
    (commonKernelRangeEquiv f g h ⟨f x, ⟨x, rfl⟩⟩ : C) = g x := by
  dsimp only [commonKernelRangeEquiv, LinearEquiv.trans_apply]
  rw [f.quotKerEquivRange_symm_apply_image x ⟨x, rfl⟩]
  rfl

noncomputable def commonKernelSubmoduleEquiv (f : A →ₗ[K] B) (g : A →ₗ[K] C)
    (U : Submodule K B) (V : Submodule K C)
    (h : LinearMap.ker f = LinearMap.ker g)
    (hf : LinearMap.range f = U) (hg : LinearMap.range g = V) : U ≃ₗ[K] V :=
  (LinearEquiv.ofEq U (LinearMap.range f) hf.symm).trans
    ((commonKernelRangeEquiv f g h).trans (LinearEquiv.ofEq (LinearMap.range g) V hg))

theorem commonKernelSubmoduleEquiv_apply (f : A →ₗ[K] B) (g : A →ₗ[K] C)
    (U : Submodule K B) (V : Submodule K C)
    (h : LinearMap.ker f = LinearMap.ker g)
    (hf : LinearMap.range f = U) (hg : LinearMap.range g = V)
    (x : A) (hx : f x ∈ U) :
    (commonKernelSubmoduleEquiv f g U V h hf hg ⟨f x, hx⟩ : C) = g x :=
  commonKernelRangeEquiv_apply f g h x

theorem commonKernelSubmoduleEquiv_symm_apply (f : A →ₗ[K] B) (g : A →ₗ[K] C)
    (U : Submodule K B) (V : Submodule K C)
    (h : LinearMap.ker f = LinearMap.ker g)
    (hf : LinearMap.range f = U) (hg : LinearMap.range g = V)
    (x : A) (y : V) (hy : g x = y.val) :
    f x = ((commonKernelSubmoduleEquiv f g U V h hf hg).symm y : B) := by
  have hx : f x ∈ U := hf.le ⟨x, rfl⟩
  have he : commonKernelSubmoduleEquiv f g U V h hf hg ⟨f x, hx⟩ = y :=
    Subtype.ext ((commonKernelSubmoduleEquiv_apply f g U V h hf hg x hx).trans hy)
  have hi := congrArg (commonKernelSubmoduleEquiv f g U V h hf hg).symm he
  rw [LinearEquiv.symm_apply_apply] at hi
  exact congrArg Subtype.val hi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ContinuousOutputBox
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

def continuousOutputBox (I : Type*) (R : ℝ≥0) : Set (I → ℝ) :=
  Set.Icc (fun _ => -(R : ℝ)) (fun _ => (R : ℝ))

noncomputable def continuousOutputBoxMeasure (I : Type*) [Fintype I] (R : ℝ≥0) : Measure (I → ℝ) :=
  volume.restrict (continuousOutputBox I R)

instance continuousOutputBoxMeasure_finite (I : Type*) [Fintype I] (R : ℝ≥0) :
    IsFiniteMeasure (continuousOutputBoxMeasure I R) := by
  apply isFiniteMeasure_restrict.mpr
  rw [continuousOutputBox, Real.volume_Icc_pi]
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

theorem continuousOutputBoxMeasure_le (I : Type*) [Fintype I] (R : ℝ≥0) :
    continuousOutputBoxMeasure I R ≤ volume := Measure.restrict_le_self

theorem continuousOutputBox_mem_iff {I : Type*} [Fintype I] (R : ℝ≥0) (x : I → ℝ) :
    x ∈ continuousOutputBox I R ↔ ‖x‖ ≤ (R : ℝ) := by
  constructor
  · intro hx
    apply (pi_norm_le_iff_of_nonneg R.coe_nonneg).mpr
    intro i
    exact (Real.norm_eq_abs _).trans_le (abs_le.mpr ⟨hx.1 i, hx.2 i⟩)
  · intro hx
    have hi (i) : |x i| ≤ (R : ℝ) :=
      (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x i).trans hx)
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩

theorem continuousOutputBoxMeasure_mass (I : Type*) [Fintype I] (R : ℝ≥0) :
    (continuousOutputBoxMeasure I R).real Set.univ = (2*(R : ℝ))^Fintype.card I := by
  rw [measureReal_def, continuousOutputBoxMeasure, Measure.restrict_apply_univ]
  have horder : (fun _ : I => -(R : ℝ)) ≤ (fun _ => (R : ℝ)) := fun _ => neg_le_self R.coe_nonneg
  simp only [continuousOutputBox, Real.volume_Icc_pi_toReal horder, sub_neg_eq_add,
    ← two_mul, Finset.prod_const, Finset.card_univ]

theorem continuousOutputBoxMeasure_prod {W I : Type*} [MeasurableSpace W] [Fintype I]
    (μ : Measure W) [SFinite μ] (R : ℝ≥0) :
    μ.prod (continuousOutputBoxMeasure I R) =
      (μ.prod volume).restrict (Set.univ ×ˢ continuousOutputBox I R) := by
  simpa only [Measure.restrict_univ, continuousOutputBoxMeasure] using
    (Measure.prod_restrict (μ := μ) (ν := (volume : Measure (I → ℝ))) Set.univ (continuousOutputBox I R))

theorem continuousOutputBoxMeasure_prod_mass {W I : Type*} [MeasurableSpace W] [Fintype I]
    (μ : Measure W) [IsProbabilityMeasure μ] (R : ℝ≥0) :
    (μ.prod (continuousOutputBoxMeasure I R)).real Set.univ = (2*(R : ℝ))^Fintype.card I := by
  simpa only [Set.univ_prod_univ, probReal_univ, one_mul, continuousOutputBoxMeasure_mass] using
    (measureReal_prod_prod (μ := μ) (ν := continuousOutputBoxMeasure I R) Set.univ Set.univ)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.InverseDerivativeBound
noncomputable section
namespace OAI

section

namespace Erdos3

open ContinuousLinearMap

theorem ringInverse_fderiv_norm_le
    {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [HasSummableGeomSeries R] [NormedAlgebra ℝ R]
    (A : E → R) {x : E} (hA : DifferentiableAt ℝ A x) (hu : IsUnit (A x)) (v : E) :
    ‖fderiv ℝ (fun y => Ring.inverse (A y)) x v‖ ≤
      ‖Ring.inverse (A x)‖ ^ 2 * ‖fderiv ℝ A x v‖ := by
  have hnorm : ‖fderiv ℝ (Ring.inverse : R → R) (A x)‖ ≤ ‖Ring.inverse (A x)‖ ^ 2 := by
    rcases hu with ⟨u, heq⟩
    rw [← heq, fderiv_inverse, norm_neg, Ring.inverse_unit]
    exact (opNorm_mulLeftRight_apply_apply_le ℝ R _ _).trans_eq (by ring)
  change ‖fderiv ℝ (Ring.inverse ∘ A) x v‖ ≤ _
  rw [fderiv_comp x (differentiableAt_inverse hu) hA, ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ Ring.inverse (A x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

theorem continuousLinearMap_isUnit_of_isInvertible
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : F →L[ℝ] F} (hA : A.IsInvertible) : IsUnit A := by
  rcases hA with ⟨e, he⟩
  exact ⟨(ContinuousLinearEquiv.unitsEquiv ℝ F).symm e, he⟩

theorem inverseMap_fderiv_norm_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : E → F →L[ℝ] F) {x : E} (hA : DifferentiableAt ℝ A x)
    (hu : (A x).IsInvertible) (v : E) :
    ‖fderiv ℝ (fun y => (A y).inverse) x v‖ ≤
      ‖(A x).inverse‖ ^ 2 * ‖fderiv ℝ A x v‖ := by
  have h := ringInverse_fderiv_norm_le A hA (continuousLinearMap_isUnit_of_isInvertible hu) v
  simpa only [ContinuousLinearMap.ringInverse_eq_inverse] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPerturbationScaleBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def polynomialPerturbationScale (K M Q τ : ℝ) (m : ℕ) : ℝ :=
  min 1 (min (1 / (2 * (1 + K) * (1 + M)))
    (τ ^ 2 / (16 * ((m : ℝ) + 1) ^ 2 * (1 + Q) * (1 + M))))

theorem polynomialPerturbationScale_spec {K M Q τ : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hτ : 0 < τ) (m : ℕ) :
    let t := polynomialPerturbationScale K M Q τ m
    0 < t ∧ t ≤ 1 ∧ K * (t * M) ≤ 1 / 2 ∧ t * M ≤ 1 ∧
      4 * (m : ℝ) * Real.sqrt (Q * (t * (1 + M))) ≤ τ := by
  let t := polynomialPerturbationScale K M Q τ m
  have ht : 0 < t := by dsimp [t, polynomialPerturbationScale]; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htK : t ≤ 1 / (2 * (1 + K) * (1 + M)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have htQ : t ≤ τ ^ 2 / (16 * ((m : ℝ) + 1) ^ 2 * (1 + Q) * (1 + M)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hden : t * (2 * (1 + K) * (1 + M)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp htK
  have h2KM : 2 * K * M ≤ 2 * (1 + K) * (1 + M) := by nlinarith
  have hMden : M ≤ 2 * (1 + K) * (1 + M) := by nlinarith [mul_nonneg hK hM]
  have hsmall : K * (t * M) ≤ 1 / 2 := by
    have hh := (mul_le_mul_of_nonneg_left h2KM ht.le).trans hden
    nlinarith
  have hsecond : t * M ≤ 1 := (mul_le_mul_of_nonneg_left hMden ht.le).trans hden
  refine ⟨ht, ht1, hsmall, hsecond, ?_⟩
  have hdenQ : t * (16 * ((m : ℝ) + 1) ^ 2 * (1 + Q) * (1 + M)) ≤ τ ^ 2 :=
    (le_div_iff₀ (by positivity)).mp htQ
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hm2 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
  have hpoly : 16 * (m : ℝ) ^ 2 * Q * (1 + M) ≤
      16 * ((m : ℝ) + 1) ^ 2 * (1 + Q) * (1 + M) := by
    gcongr
    linarith
  have hb := (mul_le_mul_of_nonneg_left hpoly ht.le).trans hdenQ
  have hroot := Real.sq_sqrt (show 0 ≤ Q * (t * (1 + M)) by positivity)
  have hroot0 := Real.sqrt_nonneg (Q * (t * (1 + M)))
  have hsquare : (4 * (m : ℝ) * Real.sqrt (Q * (t * (1 + M)))) ^ 2 ≤ τ ^ 2 := by
    calc
      _ = t * (16 * (m : ℝ) ^ 2 * Q * (1 + M)) := by
        rw [mul_pow, mul_pow, hroot]
        ring
      _ ≤ _ := hb
  nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℝ) by positivity) hroot0]

end Erdos3

end

section

namespace Erdos3

theorem polynomialPerturbationScale_inv_le {K M Q τ P : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hτ : 0 < τ) (hP : 0 ≤ P)
    (m : ℕ) (hKP : 1 + K ≤ Real.exp P) (hMP : 1 + M ≤ Real.exp P)
    (hQP : 1 + Q ≤ Real.exp P) (hmP : (m : ℝ) + 1 ≤ Real.exp P)
    (hτP : τ⁻¹ ≤ Real.exp P) :
    (polynomialPerturbationScale K M Q τ m)⁻¹ ≤ 16 * Real.exp (6 * P) := by
  let E := 16 * Real.exp (6 * P)
  have hE : 0 < E := by dsimp [E]; positivity
  have hE1 : 1 ≤ E := by
    have he : 1 ≤ Real.exp (6 * P) := Real.one_le_exp_iff.mpr (by positivity)
    dsimp [E]
    linarith
  have hD1 : 2 * (1 + K) * (1 + M) ≤ E := by
    calc
      _ ≤ 2 * Real.exp P * Real.exp P := by gcongr
      _ = 2 * Real.exp (2 * P) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 16 * Real.exp (6 * P) := by
        have he : Real.exp (2 * P) ≤ Real.exp (6 * P) := Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (6 * P)]
  have hD2 : (16 * ((m : ℝ) + 1) ^ 2 * (1 + Q) * (1 + M)) / τ ^ 2 ≤ E := by
    calc
      _ = 16 * ((m : ℝ) + 1) ^ 2 * (1 + Q) * (1 + M) * (τ⁻¹) ^ 2 := by
        rw [div_eq_mul_inv, inv_pow]
      _ ≤ 16 * (Real.exp P) ^ 2 * Real.exp P * Real.exp P * (Real.exp P) ^ 2 := by gcongr
      _ = E := by
        rw [← Real.exp_nat_mul]
        simp only [mul_assoc, ← Real.exp_add]
        dsimp [E]
        congr 2
        ring
  have hsmall : 1 / E ≤ polynomialPerturbationScale K M Q τ m := by
    unfold polynomialPerturbationScale
    refine le_min ?_ (le_min ?_ ?_)
    · exact (div_le_iff₀ hE).mpr (by simpa using hE1)
    · exact one_div_le_one_div_of_le (by positivity) hD1
    · have he := one_div_le_one_div_of_le
        (by positivity : 0 < (16 * ((m : ℝ) + 1) ^ 2 * (1 + Q) * (1 + M)) / τ ^ 2) hD2
      simpa only [one_div_div] using he
  have hi := one_div_le_one_div_of_le (div_pos zero_lt_one hE) hsmall
  simpa only [one_div, inv_inv] using hi

theorem polynomialPerturbationScale_log_inv_le {K M Q τ P : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hQ : 0 ≤ Q) (hτ : 0 < τ) (hP : 0 ≤ P)
    (m : ℕ) (hKP : 1 + K ≤ Real.exp P) (hMP : 1 + M ≤ Real.exp P)
    (hQP : 1 + Q ≤ Real.exp P) (hmP : (m : ℝ) + 1 ≤ Real.exp P)
    (hτP : τ⁻¹ ≤ Real.exp P) :
    Real.log (polynomialPerturbationScale K M Q τ m)⁻¹ ≤ Real.log 16 + 6 * P := by
  have ht := (polynomialPerturbationScale_spec hK hM hQ hτ m).1
  have hi := polynomialPerturbationScale_inv_le hK hM hQ hτ hP m hKP hMP hQP hmP hτP
  have he := Real.log_le_log (inv_pos.mpr ht) hi
  simpa only [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] using he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealRationalMatrixPiNaturality
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem rationalMatrix_piScalarRight_baseChange
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℚ) (x : ℝ ⊗[ℚ] (J → ℚ)) :
    TensorProduct.piScalarRight ℚ ℝ ℝ I (A.mulVecLin.baseChange ℝ x) =
      (Matrix.mulVecLin (fun i j => (A i j : ℝ)))
        (TensorProduct.piScalarRight ℚ ℝ ℝ J x) := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul]
    simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Rat.smul_def]
    funext i
    change ((∑ j, A i j * v j : ℚ) : ℝ) * a =
      ∑ j, (A i j : ℝ) * ((v j : ℝ) * a)
    simp only [Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealDirectionExtension
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ E : Type*} [Fintype σ] [AddCommGroup E] [Module ℚ E] [Module ℝ E]

noncomputable def realDirectionExtension (f : (σ → ℚ) →ₗ[ℚ] E) : (σ → ℝ) →ₗ[ℝ] E := by
  classical
  exact ∑ i, (LinearMap.proj i).smulRight (f (Pi.single i 1))

open scoped Classical in
theorem realDirectionExtension_apply (f : (σ → ℚ) →ₗ[ℚ] E) (h : σ → ℝ) :
    realDirectionExtension f h = ∑ i, h i • f (Pi.single i 1) := by
  classical
  simp only [realDirectionExtension, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply]

theorem realDirectionExtension_rat (f : (σ → ℚ) →ₗ[ℚ] E) (h : σ → ℚ) :
    realDirectionExtension f (fun i => (h i : ℝ)) = f h := by
  classical
  rw [realDirectionExtension_apply]
  have he : h = ∑ i, h i • Pi.single i (1 : ℚ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact ratCast_smul_eq ℝ ℚ (h i) _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.QuotientActionMatrix
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

variable {K V W ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem quotient_basis_representative (e : Basis ι K V) (f : Basis κ K W)
    (q : V →ₗ[K] W) (D : Matrix κ ι K) (S : Matrix ι κ K)
    (hD : LinearMap.toMatrix e f q = D) (hDS : D * S = 1) (y : κ → K) :
    f.equivFun.symm y = q (e.equivFun.symm (S *ᵥ y)) := by
  apply f.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  change y = f.repr (q (e.equivFun.symm (S *ᵥ y)))
  rw [← LinearMap.toMatrix_mulVec_repr e f q, hD]
  change y = D *ᵥ e.equivFun (e.equivFun.symm (S *ᵥ y))
  rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hDS, Matrix.one_mulVec]

theorem quotient_action_matrix (e : Basis ι K V) (f : Basis κ K W)
    (q : V →ₗ[K] W) (A : V →ₗ[K] V) (B : W →ₗ[K] W)
    (hAB : ∀ x, q (A x) = B (q x)) (S : Matrix ι κ K)
    (hS : LinearMap.toMatrix e f q * S = 1) :
    LinearMap.toMatrix f f B = LinearMap.toMatrix e f q * LinearMap.toMatrix e e A * S := by
  let L := Matrix.toLin f e S
  have hqL : q.comp L = LinearMap.id := by
    apply (LinearMap.toMatrix f f).injective
    rw [LinearMap.toMatrix_comp f e f, LinearMap.toMatrix_id]
    change LinearMap.toMatrix e f q * LinearMap.toMatrix f e (Matrix.toLin f e S) = 1
    rw [LinearMap.toMatrix_toLin, hS]
  have he : B = q.comp (A.comp L) := by
    ext x
    change B x = q (A (L x))
    rw [hAB, show q (L x) = x from DFunLike.congr_fun hqL x]
  rw [he, LinearMap.toMatrix_comp f e f, LinearMap.toMatrix_comp f e e]
  change LinearMap.toMatrix e f q *
    (LinearMap.toMatrix e e A * LinearMap.toMatrix f e (Matrix.toLin f e S)) = _
  rw [LinearMap.toMatrix_toLin, Matrix.mul_assoc]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NestedDiracIntegral
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem integral_dirac_first {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (z : Z) (f : Z × X → ℝ) (hf : Measurable f) :
    (∫ p, f p ∂(Measure.dirac z).prod ν) = ∫ x, f (z, x) ∂ν := by
  rw [Measure.dirac_prod]
  exact integral_map measurable_prodMk_left.aemeasurable hf.aestronglyMeasurable

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem integral_dirac_first_nested {Z X Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (z : Z) (f : (Z × X) × Y → ℝ) (hf : Measurable f) :
    (∫ p, f p ∂((Measure.dirac z).prod μ).prod ν) =
      ∫ p : X × Y, f ((z, p.1), p.2) ∂μ.prod ν := by
  have he : ((Measure.dirac z).prod μ).prod ν =
      (μ.prod ν).map (fun p : X × Y => ((z, p.1), p.2)) := by
    calc
      _ = (μ.map (Prod.mk z)).prod (ν.map id) := by
        rw [Measure.dirac_prod, Measure.map_id]
      _ = _ := Measure.map_prod_map μ ν measurable_prodMk_left measurable_id
  rw [he]
  exact integral_map
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd).aemeasurable hf.aestronglyMeasurable

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuotientSubspaceFunctional
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_quotient_functional_preserving_subspace
    {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A]
    (U I : Submodule K V) (η : V →ₗ[K] A) (hη : U ⊓ I ≤ η.ker) :
    ∃ ξ : (V ⧸ I) →ₗ[K] A, ∀ x ∈ U, ξ (I.mkQ x) = η x := by
  let q : U →ₗ[K] V ⧸ I := I.mkQ.comp U.subtype
  let f : U →ₗ[K] A := η.comp U.subtype
  have hk : q.ker ≤ f.ker := by
    intro x hx
    have hxI : x.val ∈ I := (Submodule.Quotient.mk_eq_zero I).mp hx
    exact hη ⟨x.property, hxI⟩
  let fbar := q.ker.liftQ f hk
  let φ : q.range →ₗ[K] A := fbar.comp q.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ξ, hξ⟩ := φ.exists_extend
  refine ⟨ξ, ?_⟩
  intro x hx
  let u : U := ⟨x, hx⟩
  have he := LinearMap.congr_fun hξ (q.rangeRestrict u)
  change ξ (q u) = fbar (q.quotKerEquivRange.symm (q.rangeRestrict u)) at he
  have hq : q.quotKerEquivRange.symm (q.rangeRestrict u) = q.ker.mkQ u :=
    q.quotKerEquivRange_symm_apply_image u _
  rw [hq] at he
  exact he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ConvexEmpiricalApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_le_linear_of_mem_convexHull
    {E : Type*} [AddCommMonoid E] [Module ℝ E] {S : Set E} {z : E}
    (hz : z ∈ convexHull ℝ S) (f : E →ₗ[ℝ] ℝ) :
    ∃ q ∈ S, f q ≤ f z := by
  by_contra h
  push Not at h
  have hsub : S ⊆ {q : E | f z < f q} := fun q hq => h q hq
  have hz' := (convexHull_min hsub (convex_halfSpace_gt f.isLinear (f z))) hz
  exact (lt_irrefl (f z)) hz'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem empirical_step_sq_le (u z q : E) {R : ℝ}
    (hchoice : inner ℝ (u - z) q ≤ inner ℝ (u - z) z) (hq : ‖q‖ ≤ R) :
    ‖u + (q - z)‖ ^ 2 ≤ ‖u‖ ^ 2 + R ^ 2 := by
  have hqsq := pow_le_pow_left₀ (norm_nonneg q) hq 2
  simp only [inner_sub_left, real_inner_self_eq_norm_sq] at hchoice
  rw [← real_inner_comm z q] at hchoice
  rw [norm_add_sq_real, norm_sub_sq_real, inner_sub_right]
  nlinarith only [hchoice, hqsq, sq_nonneg ‖z‖]

theorem exists_convex_empirical_sum {S : Set E} {z : E}
    (hz : z ∈ convexHull ℝ S) {R : ℝ} (hS : ∀ q ∈ S, ‖q‖ ≤ R) (n : ℕ) :
    ∃ q : Fin n → E, (∀ i, q i ∈ S) ∧
      ‖(∑ i, q i) - (n : ℝ) • z‖ ^ 2 ≤ (n : ℝ) * R ^ 2 := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, hsum⟩ := ih
    let u := (∑ i, q i) - (n : ℝ) • z
    obtain ⟨x, hx, hchoice⟩ := exists_le_linear_of_mem_convexHull hz
      (innerSL ℝ (u - z)).toLinearMap
    refine ⟨Fin.cons x q, ?_, ?_⟩
    · exact Fin.forall_fin_succ.mpr ⟨hx, hq⟩
    · have hid : (∑ i : Fin (n + 1), Fin.cons x q i) - ((n + 1 : ℕ) : ℝ) • z =
          u + (x - z) := by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.cast_add,
          Nat.cast_one, add_smul, one_smul]
        dsimp only [u]
        abel
      rw [hid]
      have hstep := empirical_step_sq_le u z x hchoice (hS x hx)
      change ‖u‖ ^ 2 ≤ (n : ℝ) * R ^ 2 at hsum
      push_cast
      nlinarith only [hsum, hstep]

theorem exists_convex_empirical_average {S : Set E} {z : E}
    (hz : z ∈ convexHull ℝ S) {R : ℝ} (hS : ∀ q ∈ S, ‖q‖ ≤ R)
    (n : ℕ) (hn : 0 < n) :
    ∃ q : Fin n → E, (∀ i, q i ∈ S) ∧
      ‖(n : ℝ)⁻¹ • (∑ i, q i) - z‖ ^ 2 ≤ R ^ 2 / n := by
  obtain ⟨q, hq, hsum⟩ := exists_convex_empirical_sum hz hS n
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨q, hq, ?_⟩
  have hid : (n : ℝ)⁻¹ • ((∑ i, q i) - (n : ℝ) • z) =
      (n : ℝ)⁻¹ • (∑ i, q i) - z := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hnR.ne', one_smul]
  rw [← hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnR.le), mul_pow]
  apply (mul_le_mul_of_nonneg_left hsum (sq_nonneg ((n : ℝ)⁻¹))).trans_eq
  field_simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MonotoneRegularPoint
noncomputable section
namespace OAI

section

namespace Erdos3

open Finset
open scoped BigOperators

theorem exists_regular_point_of_monotone
    (f : ℝ → ℝ) (hf : Monotone f)
    (hgrowth : f (5 / 4) - f (1 / 4) < 5) :
    ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ Set.Icc (1 / 4 : ℝ) (5 / 4),
        |f y - f x| ≤ 60 * |y - x| := by
  classical
  by_contra! hregular
  let Bad : Set (ℝ × ℝ) := {p |
    1 / 4 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 5 / 4 ∧
      60 * (p.2 - p.1) < f p.2 - f p.1}
  let center : (ℝ × ℝ) → ℝ := fun p ↦ (p.1 + p.2) / 2
  let radius : (ℝ × ℝ) → ℝ := fun p ↦ (p.2 - p.1) / 2
  have hradius_pos {p : ℝ × ℝ} (hp : p ∈ Bad) : 0 < radius p := by
    dsimp [Bad] at hp
    dsimp [radius]
    linarith
  have hradius_le (p : ℝ × ℝ) (hp : p ∈ Bad) : radius p ≤ 1 / 2 := by
    dsimp [Bad] at hp
    dsimp [radius]
    linarith
  obtain ⟨u, huBad, huDisjoint, huCover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      Bad center radius (1 / 2) hradius_le 5 (by norm_num)
  have hcentralCover : Set.Icc (1 / 2 : ℝ) 1 ⊆
      ⋃ b : ↥u, Metric.ball (center b.1) (6 * radius b.1) := by
    intro x hx
    obtain ⟨y, hybuf, hxy⟩ := hregular x hx
    let p : ℝ × ℝ := (min x y, max x y)
    have hpbuf : p ∈ Bad := by
      dsimp [Bad, p]
      have hxbuf : x ∈ Set.Icc (1 / 4 : ℝ) (5 / 4) := by
        constructor <;> linarith [hx.1, hx.2]
      rcases le_total x y with hle | hle
      · simp only [min_eq_left hle, max_eq_right hle]
        have habs : |f y - f x| = f y - f x :=
          abs_of_nonneg (sub_nonneg.mpr (hf hle))
        have hdist : |y - x| = y - x := abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs, hdist] at hxy
        exact ⟨hxbuf.1, lt_of_not_ge (fun heq ↦ by
          have : y = x := le_antisymm heq hle
          subst y
          norm_num at hxy), hybuf.2, hxy⟩
      · simp only [min_eq_right hle, max_eq_left hle]
        have habs : |f y - f x| = f x - f y := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr (hf hle))
        have hdist : |y - x| = x - y := by
          rw [abs_sub_comm]
          exact abs_of_nonneg (sub_nonneg.mpr hle)
        rw [habs, hdist] at hxy
        exact ⟨hybuf.1, lt_of_not_ge (fun heq ↦ by
          have : x = y := le_antisymm heq hle
          subst y
          norm_num at hxy), hxbuf.2, hxy⟩
    obtain ⟨b, hbu, hsub⟩ := huCover p hpbuf
    have hxp : x ∈ Metric.closedBall (center p) (radius p) := by
      rw [Real.closedBall_eq_Icc]
      dsimp [center, radius, p]
      constructor <;> rcases le_total x y with hle | hle <;>
        simp [hle] <;> linarith
    have hxb : x ∈ Metric.closedBall (center b) (5 * radius b) := hsub hxp
    rw [Metric.mem_closedBall] at hxb
    rw [Set.mem_iUnion]
    refine ⟨⟨b, hbu⟩, ?_⟩
    rw [Metric.mem_ball]
    have hbr : 0 < radius b := hradius_pos (huBad hbu)
    linarith
  obtain ⟨v, hvCover⟩ := isCompact_Icc.elim_finite_subcover
    (fun b : ↥u ↦ Metric.ball (center b.1) (6 * radius b.1))
    (fun _ ↦ Metric.isOpen_ball) hcentralCover
  have hv_nonempty : v.Nonempty := by
    by_contra hv
    rw [Finset.not_nonempty_iff_eq_empty] at hv
    simpa [hv] using hvCover (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 by norm_num)
  have hvolume : (1 / 2 : ℝ) ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
    have hm : MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) ≤
        MeasureTheory.volume (⋃ b ∈ v,
          Metric.ball (center b.1) (6 * radius b.1)) :=
      MeasureTheory.measure_mono hvCover
    have hright : 0 ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
      apply mul_nonneg (by norm_num)
      apply Finset.sum_nonneg
      intro b hb
      have := hradius_pos (huBad b.2)
      dsimp [radius] at this
      linarith
    rw [← ENNReal.ofReal_le_ofReal_iff hright]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) =
        MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) := by
      rw [Real.volume_Icc]
      norm_num
    rw [hhalf]
    calc
      MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) ≤
          MeasureTheory.volume (⋃ b ∈ v,
            Metric.ball (center b.1) (6 * radius b.1)) := hm
      _ ≤ ∑ b ∈ v, MeasureTheory.volume
          (Metric.ball (center b.1) (6 * radius b.1)) :=
        MeasureTheory.measure_biUnion_finset_le v _
      _ = ENNReal.ofReal (6 * ∑ b ∈ v, (b.1.2 - b.1.1)) := by
        simp only [Real.volume_ball]
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1
          simp only [radius]
          calc
            ∑ b ∈ v, 2 * (6 * ((b.1.2 - b.1.1) / 2)) =
                ∑ b ∈ v, 6 * (b.1.2 - b.1.1) := by
              apply Finset.sum_congr rfl
              intro b hb
              ring
            _ = 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
              rw [Finset.mul_sum]
        · intro b hb
          have := hradius_pos (huBad b.2)
          dsimp [radius] at this
          positivity
      _ = ENNReal.ofReal (6 * ∑ b ∈ v, (b.1.2 - b.1.1)) := rfl
  let e : ↥u ↪ (ℝ × ℝ) := ⟨Subtype.val, Subtype.val_injective⟩
  let F : Finset (ℝ × ℝ) := v.map e
  have hball (p : ℝ × ℝ) :
      Metric.closedBall (center p) (radius p) = Set.Icc p.1 p.2 := by
    rw [Real.closedBall_eq_Icc]
    dsimp [center, radius]
    congr <;> ring
  have hF_bounds : ∀ ⦃z⦄, z ∈ F →
      (1 / 4 : ℝ) ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 5 / 4 := by
    intro z hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    have hbad := huBad b.2
    dsimp [Bad] at hbad
    exact ⟨hbad.1, hbad.2.1.le, hbad.2.2.1⟩
  have hF_disjoint : (SetLike.coe F).PairwiseDisjoint
      (fun z ↦ Set.Icc z.1 z.2) := by
    intro z hz w hw hzw
    obtain ⟨bz, hbz, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨bw, hbw, rfl⟩ := Finset.mem_map.mp hw
    have hne : (bz : ℝ × ℝ) ≠ bw := by
      simpa [e] using hzw
    have hd := huDisjoint bz.2 bw.2 hne
    change Disjoint (Metric.closedBall (center bz) (radius bz))
      (Metric.closedBall (center bw) (radius bw)) at hd
    rw [hball, hball] at hd
    simpa [e] using hd
  have hsum_le : ∑ z ∈ F, (f z.2 - f z.1) ≤ f (5 / 4) - f (1 / 4) := by
    have htel := F.sum_intervalGapsWithin_add_sum_eq_sub rfl
      (a := (1 / 4 : ℝ)) (b := (5 / 4 : ℝ)) f
    calc
      ∑ z ∈ F, (f z.2 - f z.1) ≤ _ := by
        rw [le_add_iff_nonneg_left]
        apply Finset.sum_nonneg
        intro i hi
        apply sub_nonneg.mpr
        apply hf
        exact F.intervalGapsWithin_fst_le_snd rfl _ (by norm_num)
          hF_bounds hF_disjoint
      _ = f (5 / 4) - f (1 / 4) := htel
  have hbad_sum : 60 * ∑ b ∈ v, (b.1.2 - b.1.1) <
      ∑ z ∈ F, (f z.2 - f z.1) := by
    rw [Finset.sum_map]
    simp only [e, Function.Embedding.coeFn_mk]
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hv_nonempty
      (fun b hb ↦ (huBad b.2).2.2.2)
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedVectorLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem norm_normalize_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {rho : ℝ} (hrho : 0 < rho) (x y : V) (hx : rho ≤ ‖x‖) (hy : rho ≤ ‖y‖) :
    ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ (2 / rho) * ‖x - y‖ := by
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hrho.trans_le hy)
  have hid : ‖x‖ • (NormedSpace.normalize x - NormedSpace.normalize y) =
      (x - y) + (‖y‖ - ‖x‖) • NormedSpace.normalize y := by
    simp only [smul_sub, sub_smul, NormedSpace.norm_smul_normalize]
    abel
  have hscale : ‖x‖ * ‖NormedSpace.normalize x - NormedSpace.normalize y‖ ≤ 2 * ‖x - y‖ := by
    calc
      _ = ‖‖x‖ • (NormedSpace.normalize x - NormedSpace.normalize y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
      _ = ‖(x - y) + (‖y‖ - ‖x‖) • NormedSpace.normalize y‖ := congrArg norm hid
      _ ≤ ‖x - y‖ + ‖(‖y‖ - ‖x‖) • NormedSpace.normalize y‖ := norm_add_le _ _
      _ = ‖x - y‖ + |‖y‖ - ‖x‖| := by
        rw [norm_smul, NormedSpace.norm_normalize hy0, mul_one, Real.norm_eq_abs]
      _ ≤ 2 * ‖x - y‖ := by
        have h := abs_norm_sub_norm_le x y
        rw [abs_sub_comm] at h
        linarith
  have hsmall := (mul_le_mul_of_nonneg_right hx
    (norm_nonneg (NormedSpace.normalize x - NormedSpace.normalize y))).trans hscale
  calc
    _ ≤ (2 * ‖x - y‖) / rho := (le_div_iff₀ hrho).mpr (by nlinarith [hsmall])
    _ = _ := by ring

theorem lipschitzWith_normalize {X V : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (u : X → V) {rho K : ℝ≥0}
    (hrho : 0 < rho) (hLip : LipschitzWith K u) (hlower : ∀ x, (rho : ℝ) ≤ ‖u x‖) :
    LipschitzWith (2 / rho * K) (fun x => NormedSpace.normalize (u x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  calc
    _ ≤ (2 / (rho : ℝ)) * ‖u x - u y‖ := norm_normalize_sub_le hrho _ _ (hlower x) (hlower y)
    _ ≤ (2 / (rho : ℝ)) * ((K : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hLip.dist_le_mul x y) (by positivity)
    _ = ((2 / rho * K : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexUnitLocalLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem separated_complex_tsum_lipschitz {ι X : Type*} [PseudoMetricSpace X]
    (f : ι → X → ℂ) {K : ℝ≥0} (hf : ∀ i, LipschitzWith K (f i))
    (hsep : ∀ x i j, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    LipschitzWith (2 * K) (fun x => ∑' i, f i x) := by
  have hsingle (x : X) (i : ι) (hi : f i x ≠ 0) : (∑' j, f j x) = f i x := by
    apply tsum_eq_single i
    intro j hji
    by_contra hj
    exact hji (hsep x j i hj hi)
  have hzero (x : X) (hx : ¬∃ i, f i x ≠ 0) : (∑' i, f i x) = 0 := by
    have hz : ∀ i, f i x = 0 := fun i => not_ne_iff.mp (fun hi => hx ⟨i, hi⟩)
    simp only [hz, tsum_zero]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hK : (K : ℝ) * dist x y ≤ (2 * K : ℝ≥0) * dist x y := by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    nlinarith [K.coe_nonneg, dist_nonneg (x := x) (y := y)]
  by_cases hx : ∃ i, f i x ≠ 0
  · obtain ⟨i, hi⟩ := hx
    rw [hsingle x i hi]
    by_cases hy : ∃ j, f j y ≠ 0
    · obtain ⟨j, hj⟩ := hy
      rw [hsingle y j hj]
      by_cases hij : i = j
      · subst j
        exact ((hf i).dist_le_mul x y).trans hK
      · have hiy : f i y = 0 := by
          by_contra h
          exact hij (hsep y i j h hj)
        have hjx : f j x = 0 := by
          by_contra h
          exact hij (hsep x i j hi h)
        have h1 := (hf i).dist_le_mul x y
        have h2 := (hf j).dist_le_mul x y
        rw [hiy] at h1
        rw [hjx] at h2
        have ht := dist_triangle (f i x) 0 (f j y)
        simp only [NNReal.coe_mul, NNReal.coe_ofNat]
        linarith
    · rw [hzero y hy]
      have hiy : f i y = 0 := not_ne_iff.mp (fun h => hy ⟨i, h⟩)
      simpa only [hiy] using ((hf i).dist_le_mul x y).trans hK
  · rw [hzero x hx]
    by_cases hy : ∃ j, f j y ≠ 0
    · obtain ⟨j, hj⟩ := hy
      rw [hsingle y j hj]
      have hjx : f j x = 0 := not_ne_iff.mp (fun h => hx ⟨j, h⟩)
      simpa only [hjx] using ((hf j).dist_le_mul x y).trans hK
    · rw [hzero y hy, dist_self]
      positivity

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem lipschitzWith_of_complex_unit_near {X : Type*} [PseudoMetricSpace X]
    (f : X → ℂ) (C L : ℝ≥0) (hbound : ∀ x, ‖f x‖ ≤ 1)
    (hnear : ∀ x y, (C : ℝ) * dist x y < 1 →
      ‖f x - f y‖ ≤ (L : ℝ) * dist x y) :
    LipschitzWith (max (2 * C) L) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  by_cases hclose : (C : ℝ) * dist x y < 1
  · exact (hnear x y hclose).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_max_right (2 * C) L) dist_nonneg)
  · have hxy : ‖f x - f y‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hbound x, hbound y])
    have hfar : 2 ≤ ((2 * C : ℝ≥0) : ℝ) * dist x y := by
      simp only [NNReal.coe_mul, NNReal.coe_ofNat]
      linarith [le_of_not_gt hclose]
    exact hxy.trans (hfar.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_max_left (2 * C) L) dist_nonneg))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.FiniteNormalizedFrame
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem euclidean_norm_le_card_add_one_mul {I : Type*} [Fintype I]
    (v : EuclideanSpace ℂ I) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖v‖ ≤ (Fintype.card I + 1 : ℝ) * M := by
  have hsq : ‖v‖ ^ 2 ≤ (Fintype.card I : ℝ) * M ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hv i) 2)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  have hcard : (Fintype.card I : ℝ) ≤ (Fintype.card I + 1 : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have hbound := mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
  nlinarith [norm_nonneg v, mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card I + 1) hM]

theorem lipschitzWith_complex_vector {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    (u : I → X → ℂ) {K : ℝ≥0} (hu : ∀ i, LipschitzWith K (u i)) :
    LipschitzWith ((Fintype.card I + 1 : ℝ≥0) * K)
      (fun x => (WithLp.toLp 2 (fun i => u i x) : EuclideanSpace ℂ I)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have h := euclidean_norm_le_card_add_one_mul
    ((WithLp.toLp 2 (fun i => u i x) : EuclideanSpace ℂ I) - WithLp.toLp 2 (fun i => u i y))
    (M := (K : ℝ) * dist x y) (by positivity) (fun i => by
      simpa only [PiLp.sub_apply, PiLp.toLp_apply, dist_eq_norm] using (hu i).dist_le_mul x y)
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, mul_assoc] using h

theorem normalize_complex_unit_smul {I : Type*} [Fintype I]
    (c : ℂ) (hc : ‖c‖ = 1) (v : EuclideanSpace ℂ I) :
    NormedSpace.normalize (c • v) = c • NormedSpace.normalize v := by
  unfold NormedSpace.normalize
  rw [norm_smul, hc, one_mul]
  exact smul_comm _ _ _

theorem exists_normalized_complex_family {I X : Type*} [Fintype I] [PseudoMetricSpace X]
    (u : I → X → ℂ) {rho K : ℝ≥0} (hrho : 0 < rho)
    (hLip : ∀ i, LipschitzWith K (u i)) (hlower : ∀ x, ∃ i, (rho : ℝ) ≤ ‖u i x‖) :
    ∃ v : I → X → ℂ,
      (∀ x, ∑ i, ‖v i x‖ ^ 2 = 1) ∧
      (∀ i x, ‖v i x‖ ≤ 1) ∧
      (∀ i, LipschitzWith (2 / rho * ((Fintype.card I + 1 : ℝ≥0) * K)) (v i)) ∧
      ∀ x y c, ‖c‖ = 1 → (∀ i, u i x = c * u i y) → ∀ i, v i x = c * v i y := by
  let U (x : X) : EuclideanSpace ℂ I := WithLp.toLp 2 (fun i => u i x)
  have hnorm (x : X) : (rho : ℝ) ≤ ‖U x‖ := by
    obtain ⟨i, hi⟩ := hlower x
    exact hi.trans (PiLp.norm_apply_le (U x) i)
  have hne (x : X) : U x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hrho (hnorm x))
  have hone (x : X) : ‖NormedSpace.normalize (U x)‖ = 1 := NormedSpace.norm_normalize (hne x)
  let v (i : I) (x : X) := NormedSpace.normalize (U x) i
  have hvLip := lipschitzWith_normalize U hrho (lipschitzWith_complex_vector u hLip) hnorm
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← EuclideanSpace.norm_sq_eq, hone, one_pow]
  · intro i x
    exact (PiLp.norm_apply_le (NormedSpace.normalize (U x)) i).trans_eq (hone x)
  · intro i
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (PiLp.dist_apply_le (NormedSpace.normalize (U x)) (NormedSpace.normalize (U y)) i).trans
      (hvLip.dist_le_mul x y)
  · intro x y c hc hu i
    have heq : U x = c • U y := by
      ext j
      exact hu j
    change NormedSpace.normalize (U x) i = c * NormedSpace.normalize (U y) i
    rw [heq, normalize_complex_unit_smul c hc]
    rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.VectorApproximationPrecomposition
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem vector_approximation_precision {I : Type*} [Fintype I] {q epsilon : ℝ}
    (a : ℕ) (hq : 0 ≤ q) (hI : (Fintype.card I : ℝ) ≤ Real.exp q)
    (hepsilon : 0 < epsilon) (hscale : 1 / epsilon ≤ Real.exp ((q + 2) ^ a)) :
    0 < epsilon / (Fintype.card I + 1 : ℝ) ∧
      1 / (epsilon / (Fintype.card I + 1 : ℝ)) ≤ Real.exp ((q + 2) ^ (a + 1)) := by
  have hcard : (0 : ℝ) < Fintype.card I + 1 := by positivity
  refine ⟨div_pos hepsilon hcard, ?_⟩
  have hcount : (Fintype.card I + 1 : ℝ) ≤ Real.exp (q + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.one_le_exp hq, Real.add_one_le_exp (1 : ℝ)]
  have hpow : 1 ≤ (q + 2) ^ a := one_le_pow₀ (by linarith)
  have hexponent : q + 1 + (q + 2) ^ a ≤ (q + 2) ^ (a + 1) := by
    rw [pow_succ]
    nlinarith
  calc
    _ = (Fintype.card I + 1 : ℝ) * (1 / epsilon) := by field_simp
    _ ≤ Real.exp (q + 1) * Real.exp ((q + 2) ^ a) :=
      mul_le_mul hcount hscale (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (q + 1 + (q + 2) ^ a) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr hexponent

theorem euclidean_coefficient_norm_le_exp {I : Type*} [Fintype I] {q : ℝ}
    (hq : 0 ≤ q) (hI : (Fintype.card I : ℝ) ≤ Real.exp q)
    (c : EuclideanSpace ℂ I) (hc : ∀ i, ‖c i‖ ≤ 2) :
    ‖c‖ ≤ Real.exp (q + 2) := by
  have h := euclidean_norm_le_card_add_one_mul c (by norm_num : (0 : ℝ) ≤ 2) hc
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_add]
  nlinarith [Real.one_le_exp hq,
    mul_le_mul_of_nonneg_left hfour (Real.exp_nonneg q)]

theorem euclidean_error_le_of_coordinate_errors {I : Type*} [Fintype I]
    (v : EuclideanSpace ℂ I) {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (hv : ∀ i, ‖v i‖ ≤ epsilon / (Fintype.card I + 1 : ℝ)) :
    ‖v‖ ≤ epsilon := by
  have h := euclidean_norm_le_card_add_one_mul v (div_nonneg hepsilon (by positivity)) hv
  have hcard : (Fintype.card I + 1 : ℝ) ≠ 0 := by positivity
  simpa only [mul_div_cancel₀ _ hcard] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem scalar_error_le_of_vector_error {I J S : Type*} [Fintype I] [Fintype J]
    (u : I → S → ℂ) (w : J → S → ℂ) (c : J → EuclideanSpace ℂ I)
    {epsilon : ℝ}
    (herror : ∀ x, ‖(WithLp.toLp 2 (fun k => u k x) : EuclideanSpace ℂ I) -
      ∑ j, w j x • c j‖ ≤ epsilon) (k : I) :
    ∀ x, ‖u k x - ∑ j, w j x * c j k‖ ≤ epsilon := by
  intro x
  have h := (PiLp.norm_apply_le
    ((WithLp.toLp 2 (fun k => u k x) : EuclideanSpace ℂ I) - ∑ j, w j x • c j) k).trans (herror x)
  simpa only [PiLp.sub_apply, PiLp.toLp_apply, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using h

theorem norm_complex_half_le_one {c : ℂ} (hc : ‖c‖ ≤ 2) : ‖c / 2‖ ≤ 1 := by
  have htwo : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  rw [norm_div, htwo]
  linarith only [hc]

theorem sum_double_half_products {J : Type*} [Fintype J] (a b c : J → ℂ) :
    (∑ j : Bool × J, (c j.2 / 2 * a j.2) * b j.2) = ∑ j, (a j * b j) * c j := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem vector_approximation_precompose {I J S X : Type*} [Fintype I] [Fintype J]
    [PseudoMetricSpace X] (f : X → X) (y z : S → X) (w : J → S → ℂ)
    {A : ℝ≥0} (hf : LipschitzWith A f) (heval : ∀ x, f (y x) = z x)
    {p q B B' epsilon : ℝ} (hscale : Real.exp p * (A : ℝ) ≤ Real.exp q) (hB : B ≤ B')
    (happrox : ∀ (u : I → X → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp q →
      (∀ k, LipschitzWith ell (u k)) → (∀ k x, ‖u k x‖ ≤ 1) →
      ∃ c : J → EuclideanSpace ℂ I, (∀ j k, ‖c j k‖ ≤ 2) ∧ (∀ j, ‖c j‖ ≤ B) ∧
        ∀ x, ‖(WithLp.toLp 2 (fun k => u k (y x)) : EuclideanSpace ℂ I) -
          ∑ j, w j x • c j‖ ≤ epsilon) :
    ∀ (u : I → X → ℂ) (ell : ℝ≥0), (ell : ℝ) ≤ Real.exp p →
      (∀ k, LipschitzWith ell (u k)) → (∀ k x, ‖u k x‖ ≤ 1) →
      ∃ c : J → EuclideanSpace ℂ I, (∀ j k, ‖c j k‖ ≤ 2) ∧ (∀ j, ‖c j‖ ≤ B') ∧
        ∀ x, ‖(WithLp.toLp 2 (fun k => u k (z x)) : EuclideanSpace ℂ I) -
          ∑ j, w j x • c j‖ ≤ epsilon := by
  intro u ell hell hu hub
  have hbound : ((ell * A : ℝ≥0) : ℝ) ≤ Real.exp q :=
    (mul_le_mul_of_nonneg_right hell A.coe_nonneg).trans hscale
  obtain ⟨c, hc, hcB, herr⟩ := happrox (fun k x => u k (f x)) (ell * A) hbound
    (fun k => (hu k).comp hf) (fun k x => hub k (f x))
  refine ⟨c, hc, fun j => (hcB j).trans hB, ?_⟩
  intro x
  simpa only [heval x] using herr x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.McShaneEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {X Y : Type*} [Nonempty X] [PseudoMetricSpace Y]
  (φ : X → Y) (L : ℝ≥0)

noncomputable def mcShaneEnvelope (f : X → ℝ) (y : Y) : ℝ :=
  ⨅ x, f x + L * dist y (φ x)

omit [Nonempty X] in
theorem mcShaneEnvelope_bddBelow (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Y) :
    BddBelow (Set.range (fun x => f x + L * dist y (φ x))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact add_nonneg (hf x) (mul_nonneg L.coe_nonneg dist_nonneg)

theorem mcShaneEnvelope_nonneg (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Y) :
    0 ≤ mcShaneEnvelope φ L f y :=
  le_ciInf (fun x => add_nonneg (hf x) (mul_nonneg L.coe_nonneg dist_nonneg))

omit [Nonempty X] in
theorem mcShaneEnvelope_le (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) (y : Y) (x : X) :
    mcShaneEnvelope φ L f y ≤ f x + L * dist y (φ x) :=
  ciInf_le (mcShaneEnvelope_bddBelow φ L f hf y) x

theorem mcShaneEnvelope_lipschitz (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    LipschitzWith L (mcShaneEnvelope φ L f) := by
  apply LipschitzWith.of_le_add_mul
  intro y z
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro x
  rw [sub_le_iff_le_add]
  calc
    mcShaneEnvelope φ L f y ≤ f x + L * dist y (φ x) := mcShaneEnvelope_le φ L f hf y x
    _ ≤ f x + L * dist z (φ x) + L * dist y z := by
      have h := mul_le_mul_of_nonneg_left (dist_triangle y z (φ x)) L.coe_nonneg
      linarith

theorem mcShaneEnvelope_eq (f : X → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hLip : ∀ x z, |f x - f z| ≤ L * dist (φ x) (φ z)) (x : X) :
    mcShaneEnvelope φ L f (φ x) = f x := by
  apply le_antisymm
  · simpa only [dist_self, mul_zero, add_zero] using mcShaneEnvelope_le φ L f hf (φ x) x
  · apply le_ciInf
    intro z
    have h := (le_abs_self (f x - f z)).trans (hLip x z)
    linarith

theorem mcShaneEnvelope_le_add (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) {δ : ℝ}
    (hfg : ∀ x, f x ≤ g x + δ) (y : Y) :
    mcShaneEnvelope φ L f y ≤ mcShaneEnvelope φ L g y + δ := by
  rw [← sub_le_iff_le_add]
  apply le_ciInf
  intro x
  have h := mcShaneEnvelope_le φ L f hf y x
  linarith [hfg x]

theorem mcShaneEnvelope_abs_sub_le (f g : X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) {δ : ℝ}
    (hfg : ∀ x, |f x - g x| ≤ δ) (y : Y) :
    |mcShaneEnvelope φ L f y - mcShaneEnvelope φ L g y| ≤ δ := by
  apply abs_le.mpr
  constructor
  · have h := mcShaneEnvelope_le_add φ L g f hg
      (fun x => by have hx := (abs_le.mp (hfg x)).1; linarith) y
    linarith
  · have h := mcShaneEnvelope_le_add φ L f g hf
      (fun x => by have hx := (abs_le.mp (hfg x)).2; linarith) y
    linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def positiveClip (z : ℂ) : ℂ := (max 0 (min 1 z.re) : ℝ)

theorem positiveClip_unit_interval (z : ℂ) :
    (positiveClip z).im = 0 ∧ 0 ≤ (positiveClip z).re ∧ (positiveClip z).re ≤ 1 := by
  refine ⟨rfl, le_max_left _ _, ?_⟩
  exact max_le (by norm_num) (min_le_left _ _)

theorem positiveClip_eq_self (z : ℂ) (hz : z.im = 0 ∧ 0 ≤ z.re ∧ z.re ≤ 1) :
    positiveClip z = z := by
  apply Complex.ext
  · change max 0 (min 1 z.re) = z.re
    rw [min_eq_right hz.2.2, max_eq_right hz.2.1]
  · exact hz.1.symm

theorem positiveClip_lipschitz : LipschitzWith 1 positiveClip := by
  change LipschitzWith 1 (fun z : ℂ => ((max 0 (min 1 z.re) : ℝ) : ℂ))
  have h : LipschitzWith 1 (fun z : ℂ => max 0 (min 1 z.re)) :=
    ((RCLike.lipschitzWith_re (K := ℂ)).const_min 1).const_max 0
  simpa only [one_mul, Function.comp_def] using Complex.isometry_ofReal.lipschitzWith.comp h

theorem norm_positiveClip_le_one (z : ℂ) : ‖positiveClip z‖ ≤ 1 := by
  change ‖((max 0 (min 1 z.re) : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact (positiveClip_unit_interval z).2.2

theorem norm_positiveClip_sub_le (z c : ℂ)
    (hc : c.im = 0 ∧ 0 ≤ c.re ∧ c.re ≤ 1) :
    ‖positiveClip z - c‖ ≤ ‖z - c‖ := by
  have h := positiveClip_lipschitz.dist_le_mul z c
  simpa only [positiveClip_eq_self c hc, NNReal.coe_one, one_mul, dist_eq_norm] using h

theorem exists_positive_lipschitz_reconstruction {X Y : Type*} [PseudoMetricSpace Y]
    (f : X → ℂ) (hf : ∀ x, (f x).im = 0 ∧ 0 ≤ (f x).re ∧ (f x).re ≤ 1)
    (φ : X → Y) (v : Y → ℂ) {K : ℝ≥0} (hv : LipschitzWith K v)
    (heval : ∀ x, v (φ x) = f x) :
    ∃ u : Y → ℂ, LipschitzWith K u ∧
      (∀ y, (u y).im = 0 ∧ 0 ≤ (u y).re ∧ (u y).re ≤ 1) ∧
      (∀ y, ‖u y‖ ≤ 1) ∧ ∀ x, u (φ x) = f x := by
  refine ⟨fun y => positiveClip (v y), ?_, fun y => positiveClip_unit_interval (v y),
    fun y => norm_positiveClip_le_one (v y), ?_⟩
  · simpa only [one_mul, Function.comp_def] using positiveClip_lipschitz.comp hv
  · intro x
    change positiveClip (v (φ x)) = f x
    rw [heval, positiveClip_eq_self _ (hf x)]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FiniteMomentPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators
open Polynomial

noncomputable def finiteMomentPolynomial {m : ℕ} (v : Fin m → ℂ) : Polynomial ℂ :=
  ∑ j, Polynomial.C (v j) * Polynomial.X ^ j.val

theorem finiteMomentPolynomial_coeff {m : ℕ} (v : Fin m → ℂ) (j : Fin m) :
    (finiteMomentPolynomial v).coeff j.val = v j := by
  classical
  simp only [finiteMomentPolynomial, finsetSum_coeff, coeff_C_mul_X_pow, ← Fin.ext_iff]
  simp

theorem finiteMomentPolynomial_ne_zero {m : ℕ} {v : Fin m → ℂ} (hv : v ≠ 0) :
    finiteMomentPolynomial v ≠ 0 := by
  intro h
  apply hv
  funext j
  have hj := finiteMomentPolynomial_coeff v j
  rw [h, coeff_zero] at hj
  exact hj.symm

theorem finiteMomentPolynomial_natDegree_le {m : ℕ} (v : Fin m → ℂ) :
    (finiteMomentPolynomial v).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt j.isLt)

theorem finiteMomentPolynomial_eval {m : ℕ} (v : Fin m → ℂ) (z : ℂ) :
    (finiteMomentPolynomial v).eval z = ∑ j, v j * z ^ j.val := by
  simp [finiteMomentPolynomial, eval_finsetSum]

noncomputable def momentProduct {m : ℕ} (v : Fin m → Fin m → ℂ)
    (z : Fin (m * m + 1)) : ℂ :=
  ∏ i, ∑ j, v i j * (z.val : ℂ) ^ j.val

theorem momentProduct_ne_zero_some {m : ℕ} (v : Fin m → Fin m → ℂ)
    (hv : ∀ i, v i ≠ 0) : ∃ z, momentProduct v z ≠ 0 := by
  classical
  let P : Polynomial ℂ := ∏ i, finiteMomentPolynomial (v i)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => finiteMomentPolynomial_ne_zero (hv i))
  have hdeg : P.natDegree ≤ m * m := by
    calc
      _ ≤ ∑ i : Fin m, (finiteMomentPolynomial (v i)).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _i : Fin m, m := Finset.sum_le_sum (fun i _ => finiteMomentPolynomial_natDegree_le (v i))
      _ = _ := by simp
  by_contra h
  push Not at h
  apply hP
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun z : Fin (m * m + 1) => (z.val : ℂ))
  · intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  · intro z
    simpa only [P, eval_prod, finiteMomentPolynomial_eval, momentProduct] using h z
  · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hdeg

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteUnitCoordinate
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_large_unit_coordinate {I : Type*} [Fintype I] (v : I → ℂ)
    (hv : ∑ i, ‖v i‖ ^ 2 = 1) :
    ∃ i, 1 / (Fintype.card I + 1 : ℝ) ≤ ‖v i‖ := by
  classical
  have hpos : (0 : ℝ) < Fintype.card I + 1 := by positivity
  by_contra h
  push Not at h
  have hn : ‖v‖ < 1 / (Fintype.card I + 1 : ℝ) :=
    (pi_norm_lt_iff (by positivity)).mpr h
  let V : EuclideanSpace ℂ I := WithLp.toLp 2 v
  have hV : ‖V‖ = 1 := by
    have hs : ‖V‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact hv
    nlinarith [norm_nonneg V]
  have hbound := euclidean_norm_le_card_add_one_mul V (norm_nonneg v)
    (fun i => norm_le_pi_norm v i)
  rw [hV] at hbound
  have hsmall := (lt_div_iff₀ hpos).mp hn
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CoordinatewiseLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem lipschitzWith_of_coordinatewise {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)] {Y : Type*} [PseudoMetricSpace Y]
    (f : (∀ i, X i) → Y) (C : ι → ℝ≥0)
    (h : ∀ i x, LipschitzWith (C i) (fun a => f (Function.update x i a))) :
    LipschitzWith (∑ i, C i) f := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let z (S : Finset ι) : ∀ i, X i := fun i => if i ∈ S then x i else y i
  have hbound (S : Finset ι) : dist (f (z S)) (f y) ≤ ∑ i ∈ S, (C i : ℝ) * dist (x i) (y i) := by
    induction S using Finset.induction_on with
    | empty => simp only [z, Finset.notMem_empty, ite_false, Finset.sum_empty, dist_self, le_refl]
    | @insert i S hi ih =>
      have heq : z (insert i S) = Function.update (z S) i (x i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [z, Finset.mem_insert_self, ite_true, Function.update_self]
        · simp only [z, Finset.mem_insert, hji, false_or, Function.update_of_ne hji]
      have hold : z S = Function.update (z S) i (y i) := by
        funext j
        by_cases hji : j = i
        · subst j
          simp only [z, hi, ite_false, Function.update_self]
        · rw [Function.update_of_ne hji]
      have hstep : dist (f (z (insert i S))) (f (z S)) ≤ (C i : ℝ) * dist (x i) (y i) := by
        calc
          _ = dist (f (Function.update (z S) i (x i))) (f (Function.update (z S) i (y i))) := by
            rw [heq]
            exact congrArg (fun v => dist (f (Function.update (z S) i (x i))) (f v)) hold
          _ ≤ _ := (h i (z S)).dist_le_mul _ _
      have htri : dist (f (z (insert i S))) (f y) ≤
          (C i : ℝ) * dist (x i) (y i) + ∑ j ∈ S, (C j : ℝ) * dist (x j) (y j) :=
        (dist_triangle _ _ _).trans (add_le_add hstep ih)
      simpa only [Finset.sum_insert hi] using htri
  have htotal : dist (f x) (f y) ≤ ∑ i, (C i : ℝ) * dist (x i) (y i) := by
    simpa only [z, Finset.mem_univ, ite_true] using hbound Finset.univ
  calc
    _ ≤ ∑ i, (C i : ℝ) * dist (x i) (y i) := htotal
    _ ≤ ∑ i, (C i : ℝ) * dist x y := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (C i).coe_nonneg)
    _ = ((∑ i, C i : ℝ≥0) : ℝ) * dist x y := by rw [NNReal.coe_sum, Finset.sum_mul]

theorem lipschitzWith_pi_hom_of_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, PseudoMetricSpace (G i)]
    {H : Type*} [Group H] [PseudoMetricSpace H] [IsIsometricSMul Hᵐᵒᵖ H]
    (φ : (∀ i, G i) →* H) (C : ι → ℝ≥0)
    (h : ∀ i, LipschitzWith (C i) (fun a => φ (Pi.mulSingle i a))) :
    LipschitzWith (∑ i, C i) φ := by
  apply lipschitzWith_of_coordinatewise φ C
  intro i x
  apply LipschitzWith.of_dist_le_mul
  intro a b
  have heq (a : G i) : Function.update x i a =
      Pi.mulSingle i a * Function.update x i 1 := by
    funext j
    by_cases hji : j = i
    · subst j
      simp only [Function.update_self, Pi.mul_apply, Pi.mulSingle_eq_same, mul_one]
    · simp only [Function.update_of_ne hji, Pi.mul_apply, Pi.mulSingle_eq_of_ne hji, one_mul]
  rw [heq a, heq b, map_mul, map_mul, dist_mul_right]
  exact (h i).dist_le_mul a b

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CentralLatticeQuotientAction
noncomputable section
namespace OAI

section

namespace Erdos3

variable {G : Type*} [Group G]

theorem central_lattice_smul_eq (Γ : Subgroup G) (z : G) (hz : z ∈ Γ)
    (hcentral : ∀ g, z * g = g * z) (x : G ⧸ Γ) : z • x = x := by
  induction x using Quotient.inductionOn' with
  | h g =>
    change (QuotientGroup.mk (z * g) : G ⧸ Γ) = QuotientGroup.mk g
    rw [hcentral g]
    exact QuotientGroup.mk_mul_of_mem g hz

theorem central_lattice_add_smul_eq (Γ : Subgroup G) (c : ℝ → G)
    (hadd : ∀ s t, c (s + t) = c s * c t) (t a : ℝ)
    (ha : c a ∈ Γ) (hcentral : ∀ g, c a * g = g * c a) (x : G ⧸ Γ) :
    c (t + a) • x = c t • x := by
  rw [hadd, mul_smul, central_lattice_smul_eq Γ (c a) ha hcentral]

theorem central_lattice_int_add_smul_eq (Γ : Subgroup G) (c : ℝ → G)
    (hadd : ∀ s t, c (s + t) = c s * c t)
    (hlattice : ∀ n : ℤ, c (n : ℝ) ∈ Γ)
    (hcentral : ∀ (n : ℤ) g, c (n : ℝ) * g = g * c (n : ℝ))
    (t : ℝ) (n : ℤ) (x : G ⧸ Γ) :
    c (t + n) • x = c t • x :=
  central_lattice_add_smul_eq Γ c hadd t n (hlattice n) (hcentral n) x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SymmetricEvaluationLowerBound
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem continuous_momentProduct (m : ℕ) :
    Continuous (fun v : Fin m → Fin m → ℂ => momentProduct v) := by
  unfold momentProduct
  fun_prop

theorem exists_momentProduct_unit_lower (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin m → Fin m → ℂ,
      (∀ i, ‖v i‖ = 1) → c ≤ ‖momentProduct v‖ := by
  have hcompact : IsCompact {v : Fin m → Fin m → ℂ | ∀ i, ‖v i‖ = 1} := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      isCompact_pi_infinite (fun _i : Fin m => isCompact_sphere (0 : Fin m → ℂ) 1)
  apply hcompact.exists_forall_le' ((continuous_momentProduct m).norm.continuousOn)
  intro v hv
  apply norm_pos_iff.mpr
  obtain ⟨z, hz⟩ := momentProduct_ne_zero_some v (fun i hi => by
    have h := hv i
    simp only [hi, norm_zero, zero_ne_one] at h)
  intro h
  exact hz (congrFun h z)

theorem momentProduct_smul {m : ℕ} (v : Fin m → Fin m → ℂ) (c : Fin m → ℂ) :
    momentProduct (fun i => c i • v i) = (∏ i, c i) • momentProduct v := by
  funext z
  simp only [momentProduct, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, Finset.prod_mul_distrib]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_momentProduct_lower (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin m → Fin m → ℂ,
      (∀ i, v i ≠ 0) → ∃ z, c * ∏ i, ‖v i‖ ≤ ‖momentProduct v z‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_momentProduct_unit_lower m
  refine ⟨c, hc, ?_⟩
  intro v hv
  let w : Fin m → Fin m → ℂ := fun i => (‖v i‖ : ℂ)⁻¹ • v i
  have hn (i) : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr (hv i)
  have hnc (i) : (‖v i‖ : ℂ) ≠ 0 := by exact_mod_cast hn i
  have hw (i) : ‖w i‖ = 1 := by
    simp only [w, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (hn i)
  have hreconstruct : (fun i => (‖v i‖ : ℂ) • w i) = v := by
    funext i
    simp only [w, smul_smul, mul_inv_cancel₀ (hnc i), one_smul]
  have hex : ∃ z, c ≤ ‖momentProduct w z‖ := by
    by_contra h
    push Not at h
    exact not_lt_of_ge (hbound w hw) ((pi_norm_lt_iff hc).mpr h)
  obtain ⟨z, hz⟩ := hex
  refine ⟨z, ?_⟩
  have heq : ‖momentProduct v z‖ = (∏ i, ‖v i‖) * ‖momentProduct w z‖ := by
    have h := congrFun (momentProduct_smul w (fun i => (‖v i‖ : ℂ))) z
    rw [hreconstruct] at h
    rw [h, Pi.smul_apply, norm_smul, norm_prod]
    simp only [Complex.norm_real, norm_norm]
  rw [heq, mul_comm c]
  exact mul_le_mul_of_nonneg_left hz (Finset.prod_nonneg (fun i _ => norm_nonneg (v i)))

noncomputable def momentLowerConstant (m : ℕ) : ℝ :=
  Classical.choose (exists_momentProduct_lower m)

theorem momentLowerConstant_pos (m : ℕ) : 0 < momentLowerConstant m :=
  (Classical.choose_spec (exists_momentProduct_lower m)).1

theorem momentLowerConstant_bound {m : ℕ} (v : Fin m → Fin m → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    ∃ z, momentLowerConstant m * ∏ i, ‖v i‖ ≤ ‖momentProduct v z‖ :=
  (Classical.choose_spec (exists_momentProduct_lower m)).2 v hv

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

abbrev SymmetricEvaluationIndex (m : ℕ) (I : Type*) := (Fin m → I) × Fin (m * m + 1)

noncomputable def symmetricEvaluation {m : ℕ} {I : Type*}
    (v : Fin m → I → ℂ) (k : SymmetricEvaluationIndex m I) : ℂ :=
  momentProduct (fun i j => v i (k.1 j)) k.2

theorem symmetricEvaluation_permute {m : ℕ} {I : Type*}
    (v : Fin m → I → ℂ) (e : Equiv.Perm (Fin m)) :
    symmetricEvaluation (fun i => v (e i)) = symmetricEvaluation v := by
  funext k
  exact Equiv.prod_comp e (fun i => ∑ j, v i (k.1 j) * (k.2.val : ℂ) ^ j.val)

theorem symmetricEvaluation_smul {m : ℕ} {I : Type*}
    (v : Fin m → I → ℂ) (c : Fin m → ℂ) :
    symmetricEvaluation (fun i => c i • v i) = (∏ i, c i) • symmetricEvaluation v := by
  funext k
  exact congrFun (momentProduct_smul (fun i j => v i (k.1 j)) c) k.2

theorem symmetricEvaluation_const_mul {m : ℕ} {I : Type*}
    (v : Fin m → I → ℂ) (c : ℂ) (k : SymmetricEvaluationIndex m I) :
    symmetricEvaluation (fun i j => c * v i j) k = c ^ m * symmetricEvaluation v k := by
  have h := congrFun (symmetricEvaluation_smul v (fun _ => c)) k
  change symmetricEvaluation (fun i => c • v i) k = _
  simpa only [Pi.smul_apply, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem symmetricEvaluationIndex_card (m : ℕ) (I : Type*) [Fintype I] :
    Fintype.card (SymmetricEvaluationIndex m I) = Fintype.card I ^ m * (m * m + 1) := by
  simp only [SymmetricEvaluationIndex, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem symmetricEvaluation_lower {m : ℕ} {I : Type*} [Fintype I]
    (v : Fin m → I → ℂ) (hv : ∀ i, ∑ j, ‖v i j‖ ^ 2 = 1) :
    ∃ k, momentLowerConstant m / (Fintype.card I + 1 : ℝ) ^ m ≤
      ‖symmetricEvaluation v k‖ := by
  classical
  choose a ha using fun i => exists_large_unit_coordinate (v i) (hv i)
  let w : Fin m → Fin m → ℂ := fun i j => v i (a j)
  let δ : ℝ := 1 / (Fintype.card I + 1 : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hw (i) : δ ≤ ‖w i‖ := (ha i).trans (norm_le_pi_norm (w i) i)
  have hw0 (i) : w i ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hw i))
  obtain ⟨z, hz⟩ := momentLowerConstant_bound w hw0
  refine ⟨(a, z), ?_⟩
  have hprod : δ ^ m ≤ ∏ i, ‖w i‖ := by
    have h := Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => hδ.le) (fun i _ => hw i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  calc
    _ = momentLowerConstant m * δ ^ m := by simp [δ, div_eq_mul_inv, inv_pow]
    _ ≤ momentLowerConstant m * ∏ i, ‖w i‖ :=
      mul_le_mul_of_nonneg_left hprod (momentLowerConstant_pos m).le
    _ ≤ ‖symmetricEvaluation v (a, z)‖ := hz

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.OptionProductMetric
noncomputable section
namespace OAI

section

namespace Erdos3

theorem piOptionEquivProd_isometry {ι : Type*} [Fintype ι] {X : Option ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] :
    Isometry (Equiv.piOptionEquivProd : (∀ i, X i) → X none × (∀ i, X (some i))) := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (x none, fun i => x (some i)) (y none, fun i => y (some i)) = dist x y
  rw [Prod.dist_eq]
  apply le_antisymm
  · apply max_le (dist_le_pi_dist x y none)
    exact (dist_pi_le_iff dist_nonneg).mpr (fun i => dist_le_pi_dist x y (some i))
  · apply (dist_pi_le_iff (le_trans dist_nonneg (le_max_left _ _))).mpr
    intro i
    cases i with
    | none => exact le_max_left _ _
    | some i => exact (dist_le_pi_dist (fun i => x (some i)) (fun i => y (some i)) i).trans (le_max_right _ _)

noncomputable def optionPiIsometryEquiv {ι : Type*} [Fintype ι] {X : Option ι → Type*}
    [∀ i, PseudoMetricSpace (X i)] : (∀ i, X i) ≃ᵢ X none × (∀ i, X (some i)) where
  toEquiv := Equiv.piOptionEquivProd
  isometry_toFun := piOptionEquivProd_isometry

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformFamilyMemberNet
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped NNReal

theorem exists_uniform_family_member_net {X Y I : Type*} [Nonempty X]
    (F : X → Y → ℂ) (centers : I → Y → ℂ) {ε : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε) :
    ∃ rep : I → X, ∀ x, ∃ i, ∀ y, ‖F x y - F (rep i) y‖ ≤ 2 * ε := by
  classical
  let occupied (i : I) : Prop := ∃ x, ∀ y, ‖F x y - centers i y‖ ≤ ε
  let rep (i : I) : X := if h : occupied i then h.choose else Classical.choice inferInstance
  have hrep (i : I) (hi : occupied i) : ∀ y, ‖F (rep i) y - centers i y‖ ≤ ε := by
    simp only [rep, dite_eq_left hi]
    exact hi.choose_spec
  refine ⟨rep, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hnet x
  refine ⟨i, fun y => ?_⟩
  calc
    ‖F x y - F (rep i) y‖ ≤ ‖F x y - centers i y‖ + ‖centers i y - F (rep i) y‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε + ε := add_le_add (hi y) (by
      rw [norm_sub_rev]
      exact hrep i ⟨x, hi⟩ y)
    _ = 2 * ε := by ring

theorem exists_uniform_family_member_net_half {X Y I : Type*} [Nonempty X]
    (F : X → Y → ℂ) (centers : I → Y → ℂ) {ε : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε / 2) :
    ∃ rep : I → X, ∀ x, ∃ i, ∀ y, ‖F x y - F (rep i) y‖ ≤ ε := by
  simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using
    exists_uniform_family_member_net F centers hnet

theorem exists_uniform_family_member_net_with_bounds {X Y I : Type*} [Nonempty X]
    [PseudoMetricSpace Y] (F : X → Y → ℂ) (centers : I → Y → ℂ)
    (K : ℝ≥0) {p ε : ℝ} (hK : (K : ℝ) ≤ Real.exp p)
    (hLip : ∀ x, LipschitzWith K (F x))
    (hunit : ∀ x y, (F x y).im = 0 ∧ 0 ≤ (F x y).re ∧ (F x y).re ≤ 1)
    (hnet : ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε) :
    ∃ rep : I → X,
      (K : ℝ) ≤ Real.exp p ∧
      (∀ i, LipschitzWith K (F (rep i))) ∧
      (∀ i y, (F (rep i) y).im = 0 ∧ 0 ≤ (F (rep i) y).re ∧
        (F (rep i) y).re ≤ 1) ∧
      ∀ x, ∃ i, ∀ y, ‖F x y - F (rep i) y‖ ≤ 2 * ε := by
  obtain ⟨rep, hrep⟩ := exists_uniform_family_member_net F centers hnet
  exact ⟨rep, hK, fun i => hLip (rep i), fun i => hunit (rep i), hrep⟩

theorem exists_finite_uniform_family_member_net {X Y : Type*} [Nonempty X]
    (F : X → Y → ℂ) {ε cost : ℝ}
    (hnet : ∃ n : ℕ, (n : ℝ) ≤ Real.exp cost ∧
      ∃ centers : Fin n → Y → ℂ, ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ ε) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp cost ∧
      ∃ rep : Fin n → X, ∀ x, ∃ i, ∀ y, ‖F x y - F (rep i) y‖ ≤ 2 * ε := by
  obtain ⟨n, hn, centers, hcenters⟩ := hnet
  obtain ⟨rep, hrep⟩ := exists_uniform_family_member_net F centers hcenters
  exact ⟨n, hn, rep, hrep⟩

theorem exists_uniform_family_member_nets_exp_log {X Y : Type*} [Nonempty X]
    (F : X → Y → ℂ) (cost : ℝ → ℝ)
    (hnet : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp (cost (Real.log (1 / δ))) ∧
      ∃ centers : Fin n → Y → ℂ, ∀ x, ∃ i, ∀ y, ‖F x y - centers i y‖ ≤ δ) :
    ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp (cost (Real.log (2 / ε))) ∧
      ∃ rep : Fin n → X, ∀ x, ∃ i, ∀ y, ‖F x y - F (rep i) y‖ ≤ ε := by
  intro ε hε
  obtain ⟨n, hn, centers, hcenters⟩ := hnet (ε / 2) (by positivity)
  obtain ⟨rep, hrep⟩ := exists_uniform_family_member_net_half F centers hcenters
  refine ⟨n, ?_, rep, hrep⟩
  have he : 1 / (ε / 2) = 2 / ε := by field_simp
  simpa only [he] using hn

end Erdos3

end

section

namespace Erdos3

theorem uniformFamilyMemberNet_half_log_budget (E : ℕ) {p ε : ℝ}
    (hp : 0 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (p + Real.log (1 / (ε / 2)) + E) ^ E ≤
      (p + Real.log (1 / ε) + (E + 2 : ℕ)) ^ (E + 2) := by
  have hrecip : 1 ≤ 1 / ε := (le_div_iff₀ hε).mpr (by simpa using hε1)
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg hrecip
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hratio : 1 / (ε / 2) = (1 / ε) * 2 := by field_simp
  rw [hratio, Real.log_mul (by positivity) (by norm_num)]
  have hbase : 1 ≤ p + Real.log (1 / ε) + (E + 2 : ℕ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) E]
  apply (pow_le_pow_left₀ (by positivity)
    (show p + (Real.log (1 / ε) + Real.log 2) + (E : ℝ) ≤
      p + Real.log (1 / ε) + (E + 2 : ℕ) by push_cast; linarith) E).trans
  exact pow_le_pow_right₀ hbase (by omega)

theorem exists_uniform_family_member_net_of_polynomial_log
    {O Y : Type*} [Nonempty O] (F : O → Y → ℂ) {p : ℝ} (hp : 0 ≤ p) (E : ℕ)
    (hnet : ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
      (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + E) ^ E) ∧
      ∃ centers : Fin n → Y → ℂ, ∀ o, ∃ i, ∀ y, ‖F o y - centers i y‖ ≤ η)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ n : ℕ, (n : ℝ) ≤ Real.exp
      ((p + Real.log (1 / ε) + (E + 2 : ℕ)) ^ (E + 2)) ∧
      ∃ rep : Fin n → O, ∀ o, ∃ i, ∀ y, ‖F o y - F (rep i) y‖ ≤ ε := by
  obtain ⟨n, hn, centers, hcenters⟩ := hnet (ε / 2) (by positivity) (by linarith)
  obtain ⟨rep, hrep⟩ := exists_uniform_family_member_net_half F centers hcenters
  exact ⟨n, hn.trans (Real.exp_le_exp.mpr
    (uniformFamilyMemberNet_half_log_budget E hp hε hε1)), rep, hrep⟩

theorem exists_uniform_family_member_nets_polynomial_log (E : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {O Y : Type*} [Nonempty O] {p : ℝ}, 0 ≤ p →
      ∀ F : O → Y → ℂ,
      (∀ η : ℝ, 0 < η → η ≤ 1 → ∃ n : ℕ,
        (n : ℝ) ≤ Real.exp ((p + Real.log (1 / η) + E) ^ E) ∧
        ∃ centers : Fin n → Y → ℂ, ∀ o, ∃ i, ∀ y, ‖F o y - centers i y‖ ≤ η) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ n : ℕ,
        (n : ℝ) ≤ Real.exp ((p + Real.log (1 / ε) + C) ^ C) ∧
        ∃ rep : Fin n → O, ∀ o, ∃ i, ∀ y, ‖F o y - F (rep i) y‖ ≤ ε := by
  refine ⟨E + 2, by omega, ?_⟩
  intro O Y inst p hp F hnet ε hε hε1
  exact exists_uniform_family_member_net_of_polynomial_log F hp E hnet ε hε hε1

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ProbabilityIntegralThresholdPoint
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {Λ : Type*} [MeasurableSpace Λ]

theorem probabilityIntegralThresholdPoint (μ : Measure Λ) [IsProbabilityMeasure μ]
    {m : Λ → ℝ} (hm : Integrable m μ) {c : ℝ} (hc : c ≤ ∫ l, m l ∂μ) :
    ∃ l, c ≤ m l := by
  obtain ⟨l, hl⟩ := exists_integral_le hm
  exact ⟨l, hc.trans hl⟩

theorem probabilityIntegralThresholdPoint_notMem_null
    (μ : Measure Λ) [IsProbabilityMeasure μ]
    {m : Λ → ℝ} (hm : Integrable m μ) {c : ℝ} (hc : c ≤ ∫ l, m l ∂μ)
    {Z : Set Λ} (hZ : μ Z = 0) : ∃ l, l ∉ Z ∧ c ≤ m l := by
  obtain ⟨l, hlZ, hl⟩ := exists_notMem_null_integral_le hm hZ
  exact ⟨l, hlZ, hc.trans hl⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.ExpandingGramSpectrum
noncomputable section
namespace OAI

section

namespace Erdos3

open Matrix
open scoped ComplexOrder

theorem one_le_eigenvalues_of_sub_one_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (h : (M - 1).PosSemidef) (i : ι) :
    1 ≤ hM.eigenvalues i := by
  let v := hM.eigenvectorBasis i
  have hv : star (⇑v) ⬝ᵥ ⇑v = (1 : ℝ) := by
    rw [dotProduct_comm]
    change inner ℝ v v = 1
    rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i, one_pow]
  have he : star (⇑v) ⬝ᵥ (M *ᵥ ⇑v) = hM.eigenvalues i := by
    simpa only [RCLike.re_to_real] using (hM.eigenvalues_eq i).symm
  have hp := h.dotProduct_mulVec_nonneg (⇑v)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, he, hv] at hp
  linarith

theorem one_le_det_of_sub_one_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (h : (M - 1).PosSemidef) :
    1 ≤ M.det := by
  rw [hM.det_eq_prod_eigenvalues]
  exact Finset.one_le_prod₀ (fun i _ => one_le_eigenvalues_of_sub_one_posSemidef hM h i)

theorem eigenvalues_le_det_of_sub_one_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (h : (M - 1).PosSemidef) (i : ι) :
    hM.eigenvalues i ≤ M.det := by
  rw [hM.det_eq_prod_eigenvalues]
  have heigen := one_le_eigenvalues_of_sub_one_posSemidef hM h
  have hp := Finset.prod_le_prod_of_subset_of_one_le₀
    (f := hM.eigenvalues) (Finset.subset_univ ({i} : Finset ι))
    (fun j _ => zero_le_one.trans (heigen j)) (fun j _ _ => heigen j)
  simpa only [Finset.prod_singleton, RCLike.ofReal_real_eq_id, id_eq] using hp

theorem det_smul_one_sub_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (h : (M - 1).PosSemidef) :
    (M.det • (1 : Matrix ι ι ℝ) - M).PosSemidef := by
  let U : Matrix ι ι ℝ := hM.eigenvectorUnitary
  have hdiag : (Matrix.diagonal (fun i => M.det - hM.eigenvalues i)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i =>
      sub_nonneg.mpr (eigenvalues_le_det_of_sub_one_posSemidef hM h i))
  have hd : Matrix.diagonal (fun i => M.det - hM.eigenvalues i) =
      M.det • (1 : Matrix ι ι ℝ) - Matrix.diagonal hM.eigenvalues := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hs : M = U * Matrix.diagonal hM.eigenvalues * U.conjTranspose := by
    simpa only [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, Matrix.star_eq_conjTranspose] using
      hM.spectral_theorem
  have hU : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hp := hdiag.mul_mul_conjTranspose_same U
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hU, ← hs] at hp
  exact hp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.EuclideanBallVolumeBound
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory Module

theorem euclidean_closedBall_volume_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (B : ℝ) (hB : 0 ≤ B) :
    volume.real (Metric.closedBall (0 : E) B) ≤ (2 * B) ^ finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  let e : E ≃ᵐ (Fin (finrank ℝ E) → ℝ) :=
    b.repr.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm
  have he : MeasurePreserving e :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _).comp b.measurePreserving_repr
  let C : Set (Fin (finrank ℝ E) → ℝ) := Set.Icc (fun _ => -B) (fun _ => B)
  have hsub : Metric.closedBall (0 : E) B ⊆ e ⁻¹' C := by
    intro x hx
    have hxnorm : ‖x‖ ≤ B := mem_closedBall_zero_iff.mp hx
    have hi : ∀ i, |e x i| ≤ B := by
      intro i
      change |b.repr x i| ≤ B
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (b.repr x) i).trans ((b.repr.norm_map x).le.trans hxnorm)
    exact ⟨fun i => (abs_le.mp (hi i)).1, fun i => (abs_le.mp (hi i)).2⟩
  have hmeas : MeasurableSet C := measurableSet_Icc
  have hfinite : volume C ≠ ⊤ := by
    simp only [C, Real.volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)
  have hvolume : volume.real (e ⁻¹' C) = (2 * B) ^ finrank ℝ E := by
    rw [measureReal_def, he.measure_preimage hmeas.nullMeasurableSet]
    have horder : (fun _ : Fin (finrank ℝ E) => -B) ≤ (fun _ => B) := fun _ => by linarith
    simp only [C, Real.volume_Icc_pi_toReal horder, sub_neg_eq_add, ← two_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hvolume]
  exact measureReal_mono hsub (by rw [he.measure_preimage hmeas.nullMeasurableSet]; exact hfinite)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedMinorCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem row_normalization_entry {K ι : Type*} [Field K] {k : ℕ}
    (H : Matrix ι (Fin k) K) (p : Fin k → ι) (hp : (H.submatrix p id).det ≠ 0)
    (i : ι) (j : Fin k) :
    (H * (H.submatrix p id)⁻¹) i j =
      (H.submatrix (Function.update p j i) id).det / (H.submatrix p id).det := by
  have h := row_minor_update_det H p (H * (H.submatrix p id)⁻¹)
    (Matrix.nonsing_inv_mul_cancel_right (H.submatrix p id) H (isUnit_iff_ne_zero.mpr hp)) i j
  exact (eq_div_iff hp).mpr h.symm

theorem row_normalization_submatrix {K ι : Type*} [Field K] {k : ℕ}
    (H : Matrix ι (Fin k) K) (p : Fin k → ι) (hp : (H.submatrix p id).det ≠ 0) :
    (H * (H.submatrix p id)⁻¹).submatrix p id = 1 := by
  rw [Matrix.submatrix_mul H (H.submatrix p id)⁻¹ p id id Function.bijective_id,
    Matrix.submatrix_id_id]
  exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp)

theorem row_normalization_col_span {K ι : Type*} [Field K] {k : ℕ}
    (H : Matrix ι (Fin k) K) (p : Fin k → ι) (hp : (H.submatrix p id).det ≠ 0) :
    Submodule.span K (Set.range (H * (H.submatrix p id)⁻¹).col) =
      Submodule.span K (Set.range H.col) := by
  let B := H.submatrix p id
  have hsurj : Function.Surjective B⁻¹.mulVecLin := by
    intro x
    refine ⟨B *ᵥ x, ?_⟩
    change B⁻¹ *ᵥ (B *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hp),
      Matrix.one_mulVec]
  rw [← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteBoundedListEnumeration
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_boundedList_option_padding {α : Type*} {M : ℕ}
    (c : Fin M → α) (P : α → Prop)
    (hcover : ∀ x, P x → ∃ i, c i = x) :
    ∀ (N : ℕ) (l : List α), l.length ≤ N → (∀ x ∈ l, P x) →
      ∃ v : Fin N → Option (Fin M),
        (List.ofFn v).filterMap (Option.map c) = l := by
  intro N
  induction N with
  | zero =>
      intro l hlen hP
      have hl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      subst l
      exact ⟨fun i => Fin.elim0 i, by simp⟩
  | succ N ih =>
      intro l hlen hP
      cases l with
      | nil =>
          exact ⟨fun _ => none, by simp [List.ofFn_const]⟩
      | cons x l =>
          obtain ⟨i, hi⟩ := hcover x (hP x (by simp))
          have hlen' : l.length ≤ N := Nat.le_of_succ_le_succ hlen
          obtain ⟨v, hv⟩ := ih l hlen' (fun y hy => hP y (by simp [hy]))
          refine ⟨Fin.cons (some i) v, ?_⟩
          simpa [List.ofFn_succ, hi] using congrArg (List.cons x) hv

end Erdos3

end

section

namespace Erdos3

theorem exists_finite_bounded_list_enumeration {α : Type*} {M : ℕ}
    (c : Fin M → α) (P : α → Prop)
    (hvalid : ∀ i, P (c i)) (hcover : ∀ x, P x → ∃ i, c i = x) (N : ℕ) :
    ∃ n : ℕ, n ≤ (M + 1) ^ N ∧ ∃ candidates : Fin n → List α,
      (∀ j, (candidates j).length ≤ N) ∧
      (∀ j x, x ∈ candidates j → P x) ∧
      ∀ l : List α, l.length ≤ N → (∀ x, x ∈ l → P x) →
        ∃ j, candidates j = l := by
  classical
  let V := Fin N → Option (Fin M)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let decode : V → List α := fun v => (List.ofFn v).filterMap (Option.map c)
  refine ⟨Fintype.card V, ?_, (fun j => decode (e.symm j)), ?_, ?_, ?_⟩
  · simp [V]
  · intro j
    exact (List.length_filterMap_le _ _).trans (by simp)
  · intro j x hx
    obtain ⟨o, _, ho⟩ := List.mem_filterMap.mp hx
    obtain ⟨i, _, hi⟩ := Option.map_eq_some_iff.mp ho
    exact hi ▸ hvalid i
  · intro l hlen hl
    obtain ⟨v, hv⟩ := exists_boundedList_option_padding c P hcover N l hlen hl
    refine ⟨e v, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteEnumerationFilter
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_filtered_finite_enumeration {α : Type*} {n : ℕ}
    (c : Fin n → α) (P : α → Prop) :
    ∃ m : ℕ, m ≤ n ∧ ∃ d : Fin m → α,
      (∀ j, P (d j)) ∧
      (∀ j, ∃ i, c i = d j) ∧
      ∀ x, P x → (∃ i, c i = x) → ∃ j, d j = x := by
  classical
  let I := {i : Fin n // P (c i)}
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fintype.card I, ?_, (fun j => c (e.symm j).val), ?_, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin n => P (c i))
  · intro j
    exact (e.symm j).property
  · intro j
    exact ⟨(e.symm j).val, rfl⟩
  · rintro x hx ⟨i, hi⟩
    have hpi : P (c i) := hi ▸ hx
    refine ⟨e ⟨i, hpi⟩, ?_⟩
    simpa only [Equiv.symm_apply_apply] using hi

theorem exists_filtered_finite_enumeration_range {α : Type*} {n : ℕ}
    (c : Fin n → α) (P : α → Prop) :
    ∃ m : ℕ, m ≤ n ∧ ∃ d : Fin m → α,
      ∀ x, (∃ j, d j = x) ↔ P x ∧ ∃ i, c i = x := by
  obtain ⟨m, hm, d, hd, hsub, hcover⟩ := exists_filtered_finite_enumeration c P
  refine ⟨m, hm, d, ?_⟩
  intro x
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨hd j, hsub j⟩
  · rintro ⟨hx, hi⟩
    exact hcover x hx hi

end Erdos3

end

end OAI
end

