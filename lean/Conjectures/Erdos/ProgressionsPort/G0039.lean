import Conjectures.Erdos.ProgressionsPort.G0034
import Conjectures.Erdos.ProgressionsPort.G0035
import Conjectures.Erdos.ProgressionsPort.G0036

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.ControlledIntegralCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (e : Basis (Fin d) ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def integralOrderedBasisProduct (B : ℕ) (z : Fin d → ℤ) :
    NilpotentLieBCHGroup L s hnil :=
  orderedBasisProduct e hnil (fun j => (B : ℚ) * (z j : ℚ))

theorem integralOrderedBasisProduct_eq_zpowProduct (B : ℕ) (z : Fin d → ℤ) :
    integralOrderedBasisProduct e hnil B z = orderedZpowProduct
      (fun j => (⟨(B : ℚ) • e j⟩ : NilpotentLieBCHGroup L s hnil)) z := by
  unfold integralOrderedBasisProduct orderedBasisProduct orderedBasisTailProduct
    orderedZpowProduct orderedGroupProduct orderedGroupTailProduct
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  apply NilpotentLieBCHGroup.ext
  rw [NilpotentLieBCHGroup.coord_zpow, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
  change ((B : ℚ) * (z j : ℚ)) • e j = ((z j : ℚ) * (B : ℚ)) • e j
  rw [mul_comm (B : ℚ) (z j : ℚ)]

theorem integral_basis_factor_mem (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B) (j : Fin d) (n : ℤ) :
    (⟨((B : ℚ) * (n : ℚ)) • e j⟩ : NilpotentLieBCHGroup L s hnil) ∈ Λ := by
  apply (bchSubgroupCoordinates_repr e Λ _).mp
  rw [hgrid]
  have h := (coordinateGridModule e B).smul_mem n (scaled_basis_mem_coordinateGridModule e B j)
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, mul_comm (n : ℚ) (B : ℚ)] at h
  exact h

theorem integralOrderedBasisProduct_mem (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B) (z : Fin d → ℤ) :
    integralOrderedBasisProduct e hnil B z ∈ Λ := by
  apply list_prod_mem
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact integral_basis_factor_mem e hnil Λ B hgrid j (z j)

namespace IsCentralLieBasis

variable {e} (he : IsCentralLieBasis e)
include he

theorem integralOrderedBasisProduct_injective (B : ℕ) (hB : 0 < B) :
    Function.Injective (integralOrderedBasisProduct e hnil B) := by
  intro z w hzw
  have h := he.orderedBasisProduct_injective hnil hzw
  funext j
  apply Int.cast_injective (α := ℚ)
  exact mul_left_cancel₀ (show (B : ℚ) ≠ 0 by exact_mod_cast hB.ne') (congrFun h j)

theorem exists_integralOrderedBasisProduct
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Λ) :
    ∃ z : Fin d → ℤ, integralOrderedBasisProduct e hnil B z = g := by
  classical
  have hfactor (k i : ℕ) (hik : i + k = d)
      (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Λ) (hgt : g.coord ∈ basisTail e i) :
      ∃ z : Fin d → ℤ,
        orderedBasisTailProduct e hnil i (fun j => (B : ℚ) * (z j : ℚ)) = g := by
    induction k generalizing i g with
    | zero =>
        have hi : i = d := by omega
        subst i
        refine ⟨fun _ => 0, ?_⟩
        rw [orderedBasisTailProduct_terminal e hnil le_rfl]
        apply NilpotentLieBCHGroup.ext
        have hz : g.coord = 0 := by
          simpa only [basisTail_terminal, Submodule.mem_bot] using hgt
        exact hz.symm
    | succ k ih =>
        have hi : i < d := by omega
        let j : Fin d := ⟨i, hi⟩
        have hcoord := (bchSubgroupCoordinates_repr e Λ g).mpr hg
        rw [hgrid] at hcoord
        obtain ⟨v, hv⟩ := hcoord
        have hvj : e.repr g.coord j = (B : ℚ) * (v j : ℚ) := congrFun hv j
        let a : NilpotentLieBCHGroup L s hnil := ⟨((B : ℚ) * (v j : ℚ)) • e j⟩
        have ha : a ∈ Λ := integral_basis_factor_mem e hnil Λ B hgrid j (v j)
        let r := a⁻¹ * g
        have hr : r ∈ Λ := Λ.mul_mem (Λ.inv_mem ha) hg
        have hrt : r.coord ∈ basisTail e (i + 1) := by
          simpa only [hvj] using he.peel_mem_tail hnil j g hgt
        obtain ⟨z, hz⟩ := ih (i + 1) (by omega) r hr hrt
        let u := Function.update z j (v j)
        have huj : u j = v j := by simp [u]
        have hu : orderedBasisTailProduct e hnil (i + 1) (fun l => (B : ℚ) * (u l : ℚ)) =
            orderedBasisTailProduct e hnil (i + 1) (fun l => (B : ℚ) * (z l : ℚ)) := by
          apply orderedBasisTailProduct_congr
          intro l hl
          have hlj : l ≠ j := by
            intro h
            subst l
            change i + 1 ≤ i at hl
            omega
          simp only [u, Function.update_of_ne hlj]
        refine ⟨u, ?_⟩
        change orderedBasisTailProduct e hnil j.val _ = g
        rw [orderedBasisTailProduct_step, huj]
        change a * orderedBasisTailProduct e hnil (i + 1) _ = g
        rw [hu, hz]
        exact mul_inv_cancel_left a g
  exact hfactor d 0 (by omega) g hg (by simp [basisTail_zero])

noncomputable def integralOrderedBasisEquiv
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ) (hB : 0 < B)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B) : (Fin d → ℤ) ≃ Λ :=
  Equiv.ofBijective
    (fun z => ⟨integralOrderedBasisProduct e hnil B z, integralOrderedBasisProduct_mem e hnil Λ B hgrid z⟩)
    ⟨fun _ _ h => he.integralOrderedBasisProduct_injective hnil B hB (congrArg Subtype.val h), by
      intro g
      obtain ⟨z, hz⟩ := he.exists_integralOrderedBasisProduct hnil Λ B hgrid g g.property
      exact ⟨z, Subtype.ext hz⟩⟩

theorem exists_unique_integralOrderedBasisProduct
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ) (hB : 0 < B)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (g : NilpotentLieBCHGroup L s hnil) (hg : g ∈ Λ) :
    ∃! z : Fin d → ℤ, integralOrderedBasisProduct e hnil B z = g := by
  obtain ⟨z, hz⟩ := he.exists_integralOrderedBasisProduct hnil Λ B hgrid g hg
  exact ⟨z, hz, fun w hw => he.integralOrderedBasisProduct_injective hnil B hB (hw.trans hz.symm)⟩

end IsCentralLieBasis
end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d s : ℕ}
  (e : Basis (Fin d) ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def realIntegralOrderedBasisProduct (B : ℕ) (z : Fin d → ℤ) :
    NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) :=
  realOrderedBasisProduct (e.baseChange ℝ) (realification_lowerCentralSeries_eq_bot hnil)
    (fun j => (B : ℝ) * (z j : ℝ))

theorem realification_integralOrderedBasisProduct (B : ℕ) (z : Fin d → ℤ) :
    realificationHom (integralOrderedBasisProduct e hnil B z) =
      realIntegralOrderedBasisProduct e hnil B z := by
  unfold integralOrderedBasisProduct orderedBasisProduct orderedBasisTailProduct
    realIntegralOrderedBasisProduct realOrderedBasisProduct realOrderedBasisTailProduct
  rw [map_list_prod, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j _
  apply NilpotentLieBCHGroup.ext
  change rationalLieInclusion (((B : ℚ) * (z j : ℚ)) • e j) =
    ((B : ℝ) * (z j : ℝ)) • (e.baseChange ℝ) j
  rw [map_smul, Basis.baseChange_apply]
  simp only [rationalLieInclusion_apply, ← Rat.cast_smul_eq_qsmul ℝ,
    Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]

theorem realIntegralOrderedBasisProduct_mem
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B) (z : Fin d → ℤ) :
    realIntegralOrderedBasisProduct e hnil B z ∈ Λ.map realificationHom := by
  exact Subgroup.mem_map.mpr ⟨integralOrderedBasisProduct e hnil B z,
    integralOrderedBasisProduct_mem e hnil Λ B hgrid z,
    realification_integralOrderedBasisProduct e hnil B z⟩

namespace IsCentralLieBasis

variable {e} (he : IsCentralLieBasis e)
include he

theorem realIntegralOrderedBasisProduct_injective (B : ℕ) (hB : 0 < B) :
    Function.Injective (realIntegralOrderedBasisProduct e hnil B) := by
  intro z w h
  apply he.integralOrderedBasisProduct_injective hnil B hB
  apply realificationHom_injective e
  simpa only [realification_integralOrderedBasisProduct] using h

theorem exists_realIntegralOrderedBasisProduct
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (hg : g ∈ Λ.map realificationHom) :
    ∃ z : Fin d → ℤ, realIntegralOrderedBasisProduct e hnil B z = g := by
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨z, hz⟩ := he.exists_integralOrderedBasisProduct hnil Λ B hgrid a ha
  exact ⟨z, (realification_integralOrderedBasisProduct e hnil B z).symm.trans
    (congrArg realificationHom hz)⟩

theorem exists_unique_realIntegralOrderedBasisProduct
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ) (hB : 0 < B)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (hg : g ∈ Λ.map realificationHom) :
    ∃! z : Fin d → ℤ, realIntegralOrderedBasisProduct e hnil B z = g := by
  obtain ⟨z, hz⟩ := he.exists_realIntegralOrderedBasisProduct hnil Λ B hgrid g hg
  exact ⟨z, hz, fun w hw =>
    he.realIntegralOrderedBasisProduct_injective hnil B hB (hw.trans hz.symm)⟩

noncomputable def realIntegralOrderedBasisEquiv
    (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)) (B : ℕ) (hB : 0 < B)
    (hgrid : bchSubgroupCoordinates e Λ = scaledIntegerGrid B) :
    (Fin d → ℤ) ≃ Λ.map realificationHom :=
  Equiv.ofBijective
    (fun z => ⟨realIntegralOrderedBasisProduct e hnil B z,
      realIntegralOrderedBasisProduct_mem e hnil Λ B hgrid z⟩)
    ⟨fun _ _ h => he.realIntegralOrderedBasisProduct_injective hnil B hB
      (congrArg Subtype.val h), by
      intro g
      obtain ⟨z, hz⟩ := he.exists_realIntegralOrderedBasisProduct hnil Λ B hgrid g g.property
      exact ⟨z, Subtype.ext hz⟩⟩

theorem mul_realIntegralOrderedBasisProduct_coordinate (B : ℕ) (z : Fin d → ℤ)
    (a : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil))
    (j : Fin d) :
    (e.baseChange ℝ).repr (a * realIntegralOrderedBasisProduct e hnil B z).coord j =
      (e.baseChange ℝ).repr (a * realOrderedBasisPrefixProduct (e.baseChange ℝ)
        (realification_lowerCentralSeries_eq_bot hnil) j.val
        (fun k => (B : ℝ) * (z k : ℝ))).coord j + (B : ℝ) * (z j : ℝ) :=
  he.real_baseChange.mul_realOrderedBasisProduct_coordinate
    (realification_lowerCentralSeries_eq_bot hnil) a _ j

end IsCentralLieBasis
end Erdos3

end

section

namespace Erdos3

open Module

theorem exists_controlled_integral_coordinates (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (e : Basis (Fin d) ℚ L) (_he : IsCentralLieBasis e)
      (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (p : ℝ),
      0 < l → (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ →
      bchSubgroupCoordinates e Γ ⊆ denominatorGrid l →
      0 ≤ p → (d : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      ∃ (B : ℕ) (Λ : Subgroup (NilpotentLieBCHGroup L s hnil)),
        0 < B ∧ l ∣ B ∧ (B : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        Λ ≤ Γ ∧ (Λ.subgroupOf Γ).FiniteIndex ∧
        bchSubgroupCoordinates e Λ = scaledIntegerGrid B ∧
        ∀ g ∈ Λ, ∃! z : Fin d → ℤ, integralOrderedBasisProduct e hnil B z = g := by
  obtain ⟨C, hC, hgrid⟩ := exists_integral_grid_subgroup_exp s
  obtain ⟨I, _, hindex⟩ := exists_subgroup_index_exp_bound s
  refine ⟨C, hC, ?_⟩
  intro L _ _ d e he hnil Γ l H p hl hc hinner houter hp hd hH hlp
  obtain ⟨B, Λ, hB, hdiv, hbound, hΛ, hcoords⟩ :=
    hgrid e hnil Γ l H p hl hc hinner hp (by simpa only [Fintype.card_fin] using hd) hH hlp
  have hpq : p ≤ (p + C) ^ C := by
    calc
      p ≤ p + C := le_add_of_nonneg_right (Nat.cast_nonneg C)
      _ ≤ (p + C) ^ C := by
        simpa only [pow_one] using pow_le_pow_right₀ (show (1 : ℝ) ≤ p + C by
          have : (2 : ℝ) ≤ C := by exact_mod_cast hC
          linarith) (show 1 ≤ C by omega)
  have hfinite := (hindex e hnil Γ Λ l B H ((p + C) ^ C) hΛ hl hB houter
    (by rw [hcoords]) hc (hp.trans hpq) (by simpa only [Fintype.card_fin] using hd.trans hpq)
    (hH.trans (Real.exp_le_exp.mpr hpq)) (hlp.trans (Real.exp_le_exp.mpr hpq)) hbound).1
  exact ⟨B, Λ, hB, hdiv, hbound, hΛ, hfinite, hcoords,
    he.exists_unique_integralOrderedBasisProduct hnil Λ B hB hcoords⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RealOrderedSlots
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra ℝ L] {d s : ℕ}
  (e : Basis (Fin d) ℝ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)

noncomputable def realOrderedSlots (B : ℝ) (a : NilpotentLieBCHGroup L s hnil) :
    TriangularSlots d where
  center x j := -e.repr (a * realOrderedBasisPrefixProduct e hnil j.val
    (fun k => B * x k)).coord j / B
  lower j x y h := by
    have hp : realOrderedBasisPrefixProduct e hnil j.val (fun k => B * x k) =
        realOrderedBasisPrefixProduct e hnil j.val (fun k => B * y k) := by
      apply realOrderedBasisPrefixProduct_congr
      intro k hk
      rw [h k hk]
    rw [hp]

namespace IsRealCentralLieBasis

variable [IsScalarTower ℚ ℝ L] {e} (he : IsRealCentralLieBasis e)
include he

theorem realOrderedSlots_residual (B : ℝ) (hB : B ≠ 0)
    (a : NilpotentLieBCHGroup L s hnil) (b : Fin d → ℤ) :
    (realOrderedSlots e hnil B a).residual b = fun j =>
      e.repr (a * realOrderedBasisProduct e hnil (fun k => B * (b k : ℝ))).coord j / B := by
  funext j
  dsimp only [TriangularSlots.residual, realOrderedSlots]
  rw [he.mul_realOrderedBasisProduct_coordinate hnil]
  field_simp; ring

theorem smul_realOrderedSlots_residual (B : ℝ) (hB : B ≠ 0)
    (a : NilpotentLieBCHGroup L s hnil) (b : Fin d → ℤ) :
    B • (realOrderedSlots e hnil B a).residual b =
      e.equivFun (a * realOrderedBasisProduct e hnil (fun k => B * (b k : ℝ))).coord := by
  rw [he.realOrderedSlots_residual hnil B hB]
  funext j
  change B * (_ / B) = _
  exact mul_div_cancel₀ _ hB

end IsRealCentralLieBasis
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.GradeProjectionRemainder
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

section Coordinates

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem basisGradeProjection_eq_zero_of_mem_higher (b : Basis ι K V)
    (w : ι → ℕ) (k : ℕ) (x : V)
    (hx : x ∈ Submodule.span K (b '' {i | k + 1 ≤ w i})) :
    basisGradeProjection b w k x = 0 := by
  apply (basisCoordinateProjection_eq_zero_iff b {i | w i = k} x).mpr
  apply Submodule.span_mono (Set.image_mono ?_) hx
  intro i hi
  change w i ≠ k
  change k + 1 ≤ w i at hi
  omega

theorem sub_basisGradeProjection_mem_higher (b : Basis ι K V)
    (w : ι → ℕ) (k : ℕ) (x : V)
    (hx : x ∈ Submodule.span K (b '' {i | k ≤ w i})) :
    x - basisGradeProjection b w k x ∈ Submodule.span K (b '' {i | k + 1 ≤ w i}) := by
  apply (basis_mem_span_image_iff b _ _).mpr
  intro i hi
  change ¬ k + 1 ≤ w i at hi
  rw [map_sub, Finsupp.sub_apply, basisGradeProjection_repr]
  by_cases hki : w i = k
  · simp only [hki, ↓reduceIte, sub_self]
  · rw [ite_eq_right hki, sub_zero]
    exact (basis_mem_span_image_iff b _ x).mp hx i (by
      change ¬ k ≤ w i
      omega)

theorem BasisGradedSubmodule.mem_sup_higher_of_grade (b : Basis ι K V)
    (w : ι → ℕ) (U : Submodule K V) (hU : BasisGradedSubmodule b w U)
    (k : ℕ) (x : V) (hx : x ∈ U ⊔ Submodule.span K (b '' {i | k ≤ w i}))
    (hgrade : basisGradeProjection b w k x ∈ U) :
    x ∈ U ⊔ Submodule.span K (b '' {i | k + 1 ≤ w i}) := by
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  have hgz : basisGradeProjection b w k z ∈ U := by
    have h := U.sub_mem hgrade (hU k u hu)
    simpa only [map_add, add_sub_cancel_left] using h
  refine Submodule.mem_sup.mpr ⟨u + basisGradeProjection b w k z, U.add_mem hu hgz,
    z - basisGradeProjection b w k z, sub_basisGradeProjection_mem_higher b w k z hz, ?_⟩
  abel

end Coordinates

namespace NilpotentLieFiltration

open scoped TensorProduct

variable {ι L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (w : ι → ℕ)
  (hlayers : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i}))

include hlayers in
theorem realGradeProjection_eq_zero_of_mem_next_layer (k : ℕ) (x : ℝ ⊗[ℚ] L)
    (hx : x ∈ F.realification.layer (k + 1)) :
    basisGradeProjection (b.baseChange ℝ) w k x = 0 := by
  apply basisGradeProjection_eq_zero_of_mem_higher
  change x ∈ (F.realLayer (k + 1)).toSubmodule at hx
  rwa [F.realLayer_eq_span_basis b (k + 1) _ (hlayers (k + 1))] at hx

include hlayers in
theorem realGradeProjection_bch_triple (k : ℕ) (a p d : ℝ ⊗[ℚ] L)
    (ha : a ∈ F.realification.layer k) (hd : d ∈ F.realification.layer k) :
    basisGradeProjection (b.baseChange ℝ) w k (lieBCH s (lieBCH s a p) d) =
      basisGradeProjection (b.baseChange ℝ) w k a +
        basisGradeProjection (b.baseChange ℝ) w k p +
        basisGradeProjection (b.baseChange ℝ) w k d := by
  have h := F.realGradeProjection_eq_zero_of_mem_next_layer b w hlayers k _
    (F.realification.bch_triple_sub_sum_mem_next_layer k a p d ha hd)
  simpa only [map_sub, map_add, sub_eq_zero] using h

include hlayers in
theorem realGradeProjection_normalized_splitting (k : ℕ)
    (E P R E₀ R₀ : F.realification.Group)
    (hE : NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) E₀ =
      NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) E)
    (hR : NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) R =
      NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) R₀) :
    basisGradeProjection (b.baseChange ℝ) w k (E₀⁻¹ * (E * P * R) * R₀⁻¹).coord =
      basisGradeProjection (b.baseChange ℝ) w k (E₀⁻¹ * E).coord +
        basisGradeProjection (b.baseChange ℝ) w k P.coord +
        basisGradeProjection (b.baseChange ℝ) w k (R * R₀⁻¹).coord := by
  have h := F.realGradeProjection_eq_zero_of_mem_next_layer b w hlayers k _
    (F.realification.normalized_splitting_sub_sum_mem_next_layer k E P R E₀ R₀ hE hR)
  simpa only [map_sub, map_add, sub_eq_zero] using h

include hlayers in

theorem realGradeProjection_normalized_residual_mem
    (U : Submodule ℝ (ℝ ⊗[ℚ] L))
    (hU : BasisGradedSubmodule (b.baseChange ℝ) w U) (k : ℕ)
    (E P R E₀ R₀ : F.realification.Group) (hP : P.coord ∈ U)
    (hE : NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) E₀ =
      NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) E)
    (hR : NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) R =
      NilpotentLieBCHGroup.quotientHom (F.realification.layerIdeal k) R₀) :
    basisGradeProjection (b.baseChange ℝ) w k (E₀⁻¹ * (E * P * R) * R₀⁻¹).coord -
      basisGradeProjection (b.baseChange ℝ) w k (E₀⁻¹ * E).coord -
      basisGradeProjection (b.baseChange ℝ) w k (R * R₀⁻¹).coord ∈ U := by
  rw [F.realGradeProjection_normalized_splitting b w hlayers k E P R E₀ R₀ hE hR]
  convert hU k P.coord hP using 1
  abel

end NilpotentLieFiltration
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PointwiseSymbolBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem shift_le_power_succ {p : ℝ} (hp : 0 ≤ p) (C : ℕ) :
    p + C ≤ (p + 2) ^ (C + 1) := by
  induction C with
  | zero => simp only [Nat.cast_zero, add_zero, zero_add, pow_one]; linarith
  | succ C ih =>
    have hpow : 1 ≤ (p + 2) ^ (C + 1) := one_le_pow₀ (by linarith)
    calc
      p + (C + 1 : ℕ) ≤ (p + 2) ^ (C + 1) + 1 := by push_cast; linarith
      _ ≤ (p + 2) ^ (C + 1) * (p + 2) := by nlinarith
      _ = (p + 2) ^ (C + 1 + 1) := (pow_succ _ _).symm

theorem shifted_self_power_le_base_power {p : ℝ} (hp : 0 ≤ p) (C : ℕ) :
    (p + C) ^ C ≤ (p + 2) ^ ((C + 1) * C) := by
  calc
    _ ≤ ((p + 2) ^ (C + 1)) ^ C := pow_le_pow_left₀ (by positivity) (shift_le_power_succ hp C) C
    _ = _ := (pow_mul _ _ _).symm

theorem exists_symbol_extension_budget (a c₀ c₁ c₂ c₃ c₄ : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      let q₁ := (p + c₀) ^ c₀ + (p + 2) ^ a + p + 2
      let q₂ := (q₁ + c₁) ^ c₁ + (q₁ + c₂) ^ c₂ + q₁ + 2
      let q₃ := (q₂ + c₃) ^ c₃ + q₂ + 2
      (p + c₀) ^ c₀ + (q₂ + c₃) ^ c₃ + (q₃ + c₄) ^ c₄ ≤ (p + 2) ^ C := by
  let Q₁ : Polynomial ℕ := (Polynomial.X + Polynomial.C c₀) ^ c₀ +
    (Polynomial.X + 2) ^ a + Polynomial.X + 2
  let Q₂ : Polynomial ℕ := (Q₁ + Polynomial.C c₁) ^ c₁ + (Q₁ + Polynomial.C c₂) ^ c₂ + Q₁ + 2
  let Q₃ : Polynomial ℕ := (Q₂ + Polynomial.C c₃) ^ c₃ + Q₂ + 2
  let B : Polynomial ℕ := (Polynomial.X + Polynomial.C c₀) ^ c₀ +
    (Q₂ + Polynomial.C c₃) ^ c₃ + (Q₃ + Polynomial.C c₄) ^ c₄
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget B
  refine ⟨(C + 1) * C, by nlinarith, ?_⟩
  intro p hp
  apply le_trans _ (shifted_self_power_le_base_power hp C)
  simpa [B, Q₁, Q₂, Q₃, Polynomial.eval₂_pow] using hbound p hp

end Erdos3

end

section

namespace Erdos3

theorem symbol_spanning_count_bound (s d m k : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ p) (hm : (m : ℝ) ≤ p) (hk : (k : ℝ) ≤ p) :
    ((d * (s + 1) * (m + 1) ^ s * k : ℕ) : ℝ) ≤ (p + (s + 3)) ^ (s + 3) := by
  have hdim := NilpotentLieFiltration.symbol_dimension_bound_le_power s d m hp hd hm
  have hbase : p + (s + 2 : ℝ) ≤ p + (s + 3 : ℝ) := by linarith
  have hdim' : ((d * (s + 1) * (m + 1) ^ s : ℕ) : ℝ) ≤
      (p + (s + 3)) ^ (s + 2) :=
    hdim.trans (pow_le_pow_left₀ (by positivity) hbase _)
  rw [Nat.cast_mul]
  calc
    _ ≤ (p + (s + 3)) ^ (s + 2) * (p + (s + 3)) :=
      mul_le_mul hdim' (hk.trans (le_add_of_nonneg_right (by positivity))) (by positivity) (by positivity)
    _ = (p + (s + 3)) ^ (s + 3) := (pow_succ (p + (s + 3)) (s + 2)).symm

theorem symbol_spanning_parameter_ge (s : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ (p + (s + 3)) ^ (s + 3) := by
  apply (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ s + 3)).trans
  simpa only [pow_one] using pow_le_pow_right₀
    (by have := Nat.cast_nonneg (α := ℝ) s; linarith : (1 : ℝ) ≤ p + (s + 3))
    (by omega : 1 ≤ s + 3)

theorem symbol_spanning_parameter_power_bound (s k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ((p + (s + 3)) ^ (s + 3) + 2) ^ k ≤
      (p + 2) ^ (((s + 4) * (s + 3) + 2) * k) := by
  apply polynomial_budget_comp hp (by positivity) ((s + 4) * (s + 3)) k _ le_rfl
  simpa only [Nat.cast_add, Nat.cast_ofNat] using shifted_self_power_le_base_power hp (s + 3)

theorem symbol_spanning_shifted_parameter_power_bound (s k : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    ((p + (s + 3)) ^ (s + 3) + k) ^ k ≤
      (p + 2) ^ (((s + 4) * (s + 3) + 2) * ((k + 1) * k)) :=
  (shifted_self_power_le_base_power (by positivity : 0 ≤ (p + (s + 3)) ^ (s + 3)) k).trans
    (symbol_spanning_parameter_power_bound s ((k + 1) * k) hp)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointBooleanStability
noncomputable section
namespace OAI

section

namespace Erdos3

variable {I O : Type*} [Fintype I] [Fintype O]

theorem selectedDerivative_fderiv_eq (U : (I → ℝ) → (O → ℝ))
    (J : (O → ℝ) →L[ℝ] (I → ℝ)) (x : I → ℝ)
    (hU : DifferentiableAt ℝ (fderiv ℝ U) x) :
    fderiv ℝ (selectedDerivative U J) x =
      (operatorPrecompose J).comp (fderiv ℝ (fderiv ℝ U) x) := by
  let L : ((I → ℝ) →L[ℝ] (O → ℝ)) →L[ℝ] ((O → ℝ) →L[ℝ] (O → ℝ)) := operatorPrecompose J
  change fderiv ℝ (L ∘ fderiv ℝ U) x = _
  rw [fderiv_comp x L.differentiableAt hU, L.fderiv]

theorem selectedDerivative_second_error (U V : (I → ℝ) → (O → ℝ))
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (J : (O → ℝ) →L[ℝ] (I → ℝ)) (hJ : ‖J‖ ≤ 1) (x : I → ℝ) :
    ‖fderiv ℝ (selectedDerivative V J) x - fderiv ℝ (selectedDerivative U J) x‖ ≤
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ := by
  have hU' : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hV' : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by norm_num)
  rw [selectedDerivative_fderiv_eq V J x (hV'.differentiable one_ne_zero x),
    selectedDerivative_fderiv_eq U J x (hU'.differentiable one_ne_zero x),
    ← ContinuousLinearMap.comp_sub]
  have hL : ‖operatorPrecompose (Y := O → ℝ) J‖ ≤ 1 := (operatorPrecompose_norm_le J).trans hJ
  calc
    _ ≤ ‖operatorPrecompose J‖ * ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ :=
      mul_le_mul_of_nonneg_right hL
        (norm_nonneg (fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x))
    _ = _ := one_mul _

theorem selectedDerivative_bound_of_second_error (U V : (I → ℝ) → (O → ℝ))
    (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (J : (O → ℝ) →L[ℝ] (I → ℝ)) (hJ : ‖J‖ ≤ 1) (x : I → ℝ)
    {H E : ℝ} (hH : ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ H)
    (hE : ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ ≤ E) :
    ‖fderiv ℝ (selectedDerivative V J) x‖ ≤ H + E := by
  have ht := norm_add_le (fderiv ℝ (selectedDerivative V J) x - fderiv ℝ (selectedDerivative U J) x)
    (fderiv ℝ (selectedDerivative U J) x)
  have he : fderiv ℝ (selectedDerivative V J) x - fderiv ℝ (selectedDerivative U J) x +
      fderiv ℝ (selectedDerivative U J) x = fderiv ℝ (selectedDerivative V J) x := by
    ext y z i
    simp
  rw [he] at ht
  exact ht.trans ((add_le_add ((selectedDerivative_second_error U V hU hV J hJ x).trans hE) hH).trans_eq
    (add_comm E H))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem selected_cutoff_comparison_of_close_derivatives
    {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (μ : Measure (κ → ℝ)) [IsProbabilityMeasure μ]
    (χ w : (κ → ℝ) → ℝ) (hχ : Measurable χ) (hχ01 : ∀ x, χ x ∈ Set.Icc (0 : ℝ) 1)
    (hw : ContDiff ℝ 1 w) (hs : HasCompactSupport w) (hw0 : ∀ x, 0 ≤ w x)
    (hlaw : realDensityMeasure volume w = realDensityMeasure μ χ)
    (U V : (κ → ℝ) → (ι → ℝ)) (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (J : (ι → ℝ) →L[ℝ] (κ → ℝ)) (hJ : ‖J‖ ≤ 1) (K H S : ℝ≥0)
    (hinv : ∀ x ∈ tsupport w, (selectedDerivative U J x).IsInvertible)
    (hK : ∀ x ∈ tsupport w, ‖(selectedDerivative U J x).inverse‖ ≤ K)
    (hsmall : ∀ x ∈ tsupport w, (K : ℝ) * ‖fderiv ℝ V x - fderiv ℝ U x‖ ≤ 1 / 2)
    (hHU : ∀ x ∈ tsupport w, ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ H)
    (hHV : ∀ x ∈ tsupport w, ‖fderiv ℝ (selectedDerivative V J) x‖ ≤ H)
    (hS : (∑ j, ∫ x, |fderiv ℝ w x (Pi.single j 1)|) ≤ S)
    {ε η : ℝ} (hε : 0 < ε) (hmass : 1 - η ≤ ∫ x, w x)
    (hclose : ∀ x, w x ≠ 0 → dist (U x) (V x) ≤ ε)
    (φ : (ι → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ x, ‖φ x‖ ≤ 1) :
    let B := 1 + 2 * (K : ℝ) * S + (Fintype.card κ : ℝ) * ((2 * (K : ℝ)) ^ 2 * H)
    |mappedTest μ U φ - mappedTest μ V φ| ≤
      2 * η + 4 * (Fintype.card ι : ℝ) * Real.sqrt (B * ε) := by
  have hwi : Integrable w := hw.continuous.integrable_of_hasCompactSupport hs
  have hmass1 : (∫ x, |w x|) ≤ 1 := by
    have ht := cutoffMeasure_mass_le_one μ χ hχ hχ01
    rw [← hlaw, realDensityMeasure_real_univ volume w hwi hw0] at ht
    have he (x) : |w x| = w x := abs_of_nonneg (hw0 x)
    simpa only [he] using ht
  have hv (x) (hx : x ∈ tsupport w) :
      (selectedDerivative V J x).IsInvertible ∧ ‖(selectedDerivative V J x).inverse‖ ≤ 2 * K := by
    apply selected_inverse_perturbation U V J x (hinv x hx) K (hK x hx)
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hJ (norm_nonneg _)) K.coe_nonneg)
    simpa only [mul_one] using hsmall x hx
  let B : ℝ≥0 := 1 + (2 * K) * S + (Fintype.card κ : ℝ≥0) * ((2 * K) ^ 2 * H)
  have hB : 0 < (B : ℝ) := by dsimp only [B]; positivity
  have hbudget : ((2 * K : ℝ≥0) : ℝ) * S +
      (Fintype.card κ : ℝ) * (((2 * K : ℝ≥0) : ℝ) ^ 2 * H) ≤ B := by
    simp only [B, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
      NNReal.coe_ofNat, NNReal.coe_one]
    linarith
  have hTU := imageTranslationBound_of_inverse_budget U hU J hJ w hw hs hw0 hmass1
    (2 * K) H S B hinv (fun x hx => (hK x hx).trans (by
      change (K : ℝ) ≤ 2 * K
      linarith [K.coe_nonneg])) hHU hS hbudget
  have hTV := imageTranslationBound_of_inverse_budget V hV J hJ w hw hs hw0 hmass1
    (2 * K) H S B (fun x hx => (hv x hx).1) (fun x hx => (hv x hx).2) hHV hS hbudget
  rw [hlaw] at hTU hTV
  have hc : ∀ᵐ x ∂realDensityMeasure μ χ, dist (U x) (V x) ≤ ε := by
    rw [← hlaw]
    exact ae_realDensityMeasure_of_forall_nonzero volume w hw.continuous.measurable _ hclose
  have ht := cutoff_box_image_comparison_sqrt μ χ hχ hχ01 U V hU.continuous.measurable
    hV.continuous.measurable B hB hTU hTV hε
    (cutoff_loss_of_density_mass μ volume χ w hχ hχ01 hwi hw0 hlaw hmass) hc φ hφ hbound
  simpa only [B, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast,
    NNReal.coe_ofNat, NNReal.coe_one] using ht

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff NNReal

noncomputable def slicedPrincipalComparisonBudget (N m : ℕ) (C A r κ : ℝ) : ℝ :=
  1 + 2 * κ⁻¹ * (2 * (N : ℝ) ^ 2 * A / r) +
    N * ((2 * κ⁻¹) ^ 2 * (N * (N * ((m : ℝ) * ((m : ℝ) * C))) + 1))

theorem slicedPrincipalComparisonBudget_nonneg (N m : ℕ) {C A r κ : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hr : 0 < r) (hκ : 0 < κ) :
    0 ≤ slicedPrincipalComparisonBudget N m C A r κ := by
  unfold slicedPrincipalComparisonBudget
  positivity

theorem jointSlicedPrincipal_unitBox_comparison
    {D : Type*} [Fintype D] {B F : D → Type*}
    [∀ d, Fintype (B d)] [∀ d, Fintype (F d)]
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (F d)]
    (c : ∀ d, B d → ℝ) (lower width : ∀ d, B d × F d → ℝ)
    (b : ∀ d, B d) (i : ∀ d, F d) {m : ℕ}
    (hdegree : ∀ d, Fintype.card (F d) ≤ m)
    (hwidth : ∀ d p, |lower d p| + |width d p| ≤ 1)
    {C a δ r κ ε : ℝ} (hC : 0 ≤ C) (hc : ∀ d, (∑ b, |c d b|) ≤ C)
    (ha : 0 < a) (hδ : 0 < δ) (hr : 0 < r) (hκ : 0 < κ)
    (hprincipal : ∀ d, a ≤ |c d (b d)|)
    (hselectedWidth : ∀ d j, δ ≤ width d (b d, j))
    (hselectedLower : ∀ d j, j ≠ i d → 0 ≤ lower d (b d, j))
    (hminor : ∀ d, κ ≤ a * δ * (δ * r) ^ (Fintype.card (F d) - 1))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (V : ((Σ d, B d × F d) → ℝ) → ((Σ _d : D, Unit) → ℝ))
    (hV : ContDiff ℝ 2 V) (hε : 0 < ε) (hεone : ε ≤ 1) (hsmall : κ⁻¹ * ε ≤ 1 / 2)
    (herr : ∀ x, (∀ p, |x p| ≤ 1) →
      ‖V x - jointSlicedPrincipal c lower width x‖ ≤ ε ∧
      ‖fderiv ℝ V x - fderiv ℝ (jointSlicedPrincipal c lower width) x‖ ≤ ε ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ (jointSlicedPrincipal c lower width)) x‖ ≤ ε)
    (φ : ((Σ _d : D, Unit) → ℝ) → ℝ) (hφ : Measurable φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    let N := Fintype.card (Σ d, B d × F d)
    |mappedTest (unitBoxMeasure (Σ d, B d × F d)) (jointSlicedPrincipal c lower width) φ -
      mappedTest (unitBoxMeasure (Σ d, B d × F d)) V φ| ≤
      8 * N * r + 4 * (Fintype.card D : ℝ) *
        Real.sqrt (slicedPrincipalComparisonBudget N m C A r κ * ε) := by
  classical
  let N := Fintype.card (Σ d, B d × F d)
  let U := jointSlicedPrincipal c lower width
  let J := jointSlicedInjection b i
  let w := unitBoxInteriorCutoff (ι := Σ d, B d × F d) r
  let H₀ : ℝ := N * (N * ((m : ℝ) * ((m : ℝ) * C)))
  let K : ℝ≥0 := ⟨κ⁻¹, inv_nonneg.mpr hκ.le⟩
  let H : ℝ≥0 := ⟨H₀ + 1, by dsimp [H₀]; positivity⟩
  let S : ℝ≥0 := ⟨2 * (N : ℝ) ^ 2 * A / r, by positivity⟩
  have hU : ContDiff ℝ 2 U := (jointSlicedPrincipal_contDiff c lower width).of_le (by norm_num)
  have hJ : ‖J‖ ≤ 1 := jointSlicedInjection_norm_le b i
  have hbox (x) (hx : x ∈ tsupport w) : ∀ p, |x p| ≤ 1 := by
    intro p
    have hp := unitBoxInteriorCutoff_tsupport hr hx p
    rw [abs_of_nonneg (hr.le.trans hp.1)]
    linarith
  have hinv (x) (hx : x ∈ tsupport w) :
      (selectedDerivative U J x).IsInvertible ∧ ‖(selectedDerivative U J x).inverse‖ ≤ K := by
    apply jointSlicedPrincipal_inverse_bound c lower width b i x hκ
    intro d
    apply (hminor d).trans
    apply principalSliceSlope_lower (c d) (lower d) (width d) _ (b d) (i d)
      ha.le hδ.le hr.le (hprincipal d) (hselectedWidth d) (hselectedLower d)
    intro j _
    exact (unitBoxInteriorCutoff_tsupport hr hx ⟨d, b d, j⟩).1
  have hHU₀ (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ H₀ := by
    have hsecond := (jointSlicedPrincipal_c2_bounds c lower width hdegree hwidth hC hc x (hbox x hx)).2.2
    have hUd : DifferentiableAt ℝ (fderiv ℝ U) x :=
      (hU.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiable one_ne_zero x
    rw [selectedDerivative_fderiv_eq U J x hUd]
    have hnonneg : 0 ≤ ‖fderiv ℝ (fderiv ℝ U) x‖ := ContinuousLinearMap.opNorm_nonneg _
    calc
      _ ≤ ‖operatorPrecompose J‖ * ‖fderiv ℝ (fderiv ℝ U) x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * ‖fderiv ℝ (fderiv ℝ U) x‖ :=
        mul_le_mul_of_nonneg_right ((operatorPrecompose_norm_le J).trans hJ) hnonneg
      _ ≤ H₀ := by simpa only [one_mul] using hsecond
  have hHU (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative U J) x‖ ≤ H :=
    (hHU₀ x hx).trans (by change H₀ ≤ H₀ + 1; linarith)
  have hHV (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative V J) x‖ ≤ H :=
    (selectedDerivative_bound_of_second_error U V hU hV J hJ x (hHU₀ x hx)
      (herr x (hbox x hx)).2.2).trans (add_le_add le_rfl hεone)
  have h := selected_cutoff_comparison_of_close_derivatives
    (unitBoxMeasure (Σ d, B d × F d)) w w
    (unitBoxInteriorCutoff_contDiff r).continuous.measurable (unitBoxInteriorCutoff_range r)
    ((unitBoxInteriorCutoff_contDiff r).of_le (by norm_num))
    (unitBoxInteriorCutoff_compact hr) (fun x => (unitBoxInteriorCutoff_range r x).1)
    (unitBoxInteriorCutoff_density hr) U V hU hV J hJ K H S
    (fun x hx => (hinv x hx).1) (fun x hx => (hinv x hx).2)
    (fun x hx => (mul_le_mul_of_nonneg_left (herr x (hbox x hx)).2.1 K.coe_nonneg).trans hsmall)
    hHU hHV (unitBoxInteriorCutoff_derivative_budget A hA hr) hε
    (unitBoxInteriorCutoff_mass hr)
    (fun x hx => by
      rw [dist_comm, dist_eq_norm]
      exact (herr x (hbox x (subset_tsupport w hx))).1) φ hφ hφone
  change |mappedTest (unitBoxMeasure (Σ d, B d × F d)) U φ -
      mappedTest (unitBoxMeasure (Σ d, B d × F d)) V φ| ≤
    2 * (4 * (N : ℝ) * r) + 4 * (Fintype.card (Σ _d : D, Unit) : ℝ) *
      Real.sqrt (slicedPrincipalComparisonBudget N m C A r κ * ε) at h
  have hcard : Fintype.card (Σ _d : D, Unit) = Fintype.card D := by simp
  rw [hcard] at h
  exact h.trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff NNReal

noncomputable def slicedPrincipalBoundaryRadius (N : ℕ) (η : ℝ) : ℝ :=
  min (1 / 4) (η / (16 * ((N : ℝ) + 1)))

theorem slicedPrincipalBoundaryRadius_spec (N : ℕ) {η : ℝ} (hη : 0 < η) :
    let r := slicedPrincipalBoundaryRadius N η
    0 < r ∧ r ≤ 1 / 4 ∧ 8 * N * r ≤ η / 2 := by
  let r := slicedPrincipalBoundaryRadius N η
  have hr : 0 < r := by dsimp [r, slicedPrincipalBoundaryRadius]; positivity
  have hr1 : r ≤ 1 / 4 := min_le_left _ _
  have he : r ≤ η / (16 * ((N : ℝ) + 1)) := min_le_right _ _
  have hh := (le_div_iff₀ (by positivity : 0 < 16 * ((N : ℝ) + 1))).mp he
  refine ⟨hr, hr1, ?_⟩
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

noncomputable def slicedPrincipalC2Tolerance (N O m : ℕ) (C a δ A η : ℝ) : ℝ :=
  let r := slicedPrincipalBoundaryRadius N η
  let κ := a * δ * (δ * r) ^ m
  polynomialPerturbationScale κ⁻¹ 1 (slicedPrincipalComparisonBudget N m C A r κ) (η / 2) O

theorem slicedPrincipalC2Tolerance_spec
    {D : Type*} [Fintype D] {B F : D → Type*}
    [∀ d, Fintype (B d)] [∀ d, Fintype (F d)]
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (F d)]
    {m : ℕ} (hdegree : ∀ d, Fintype.card (F d) ≤ m)
    {C a δ η : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) :
    let t := slicedPrincipalC2Tolerance (Fintype.card (Σ d, B d × F d)) (Fintype.card D) m C a δ A η
    0 < t ∧ t ≤ 1 ∧
    ∀ (c : ∀ d, B d → ℝ) (lower width : ∀ d, B d × F d → ℝ)
      (b : ∀ d, B d) (i : ∀ d, F d),
      (∀ d p, |lower d p| + |width d p| ≤ 1) →
      (∀ d, (∑ b, |c d b|) ≤ C) → (∀ d, a ≤ |c d (b d)|) →
      (∀ d j, δ ≤ width d (b d, j)) →
      (∀ d j, j ≠ i d → 0 ≤ lower d (b d, j)) →
      ∀ V : ((Σ d, B d × F d) → ℝ) → ((Σ _d : D, Unit) → ℝ),
      ContDiff ℝ 2 V →
      (∀ x, (∀ p, |x p| ≤ 1) →
        ‖V x - jointSlicedPrincipal c lower width x‖ ≤ t ∧
        ‖fderiv ℝ V x - fderiv ℝ (jointSlicedPrincipal c lower width) x‖ ≤ t ∧
        ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ (jointSlicedPrincipal c lower width)) x‖ ≤ t) →
      ∀ φ : ((Σ _d : D, Unit) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |mappedTest (unitBoxMeasure (Σ d, B d × F d)) (jointSlicedPrincipal c lower width) φ -
          mappedTest (unitBoxMeasure (Σ d, B d × F d)) V φ| ≤ η := by
  let N := Fintype.card (Σ d, B d × F d)
  let r := slicedPrincipalBoundaryRadius N η
  have hr := slicedPrincipalBoundaryRadius_spec N hη
  let κ := a * δ * (δ * r) ^ m
  have hκ : 0 < κ := mul_pos (mul_pos ha hδ) (pow_pos (mul_pos hδ hr.1) _)
  have hdr : δ * r ≤ 1 := by
    calc
      _ ≤ 1 * 1 := mul_le_mul hδone (hr.2.1.trans (by norm_num)) hr.1.le zero_le_one
      _ = 1 := one_mul _
  let Q := slicedPrincipalComparisonBudget N m C A r κ
  have hQ : 0 ≤ Q := slicedPrincipalComparisonBudget_nonneg N m hC A.coe_nonneg hr.1 hκ
  let t := slicedPrincipalC2Tolerance N (Fintype.card D) m C a δ A η
  have ht := polynomialPerturbationScale_spec (inv_nonneg.mpr hκ.le) zero_le_one hQ
    (half_pos hη) (Fintype.card D)
  change 0 < t ∧ t ≤ 1 ∧ κ⁻¹ * (t * 1) ≤ 1 / 2 ∧ t * 1 ≤ 1 ∧
    4 * (Fintype.card D : ℝ) * Real.sqrt (Q * (t * (1 + 1))) ≤ η / 2 at ht
  refine ⟨ht.1, ht.2.1, ?_⟩
  intro c lower width b i hwidth hc hprincipal hw hlower V hV herr φ hφ hφone
  have hminor (d) : κ ≤ a * δ * (δ * r) ^ (Fintype.card (F d) - 1) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (mul_pos hδ hr.1).le hdr ((Nat.sub_le _ _).trans (hdegree d)))
      (mul_pos ha hδ).le
  have h := jointSlicedPrincipal_unitBox_comparison c lower width b i hdegree hwidth hC hc
    ha hδ hr.1 hκ hprincipal hw hlower hminor A hA V hV ht.1 ht.2.1
    (by simpa only [mul_one] using ht.2.2.1) herr φ hφ hφone
  have hsqrt : 4 * (Fintype.card D : ℝ) * Real.sqrt (Q * t) ≤ η / 2 := by
    apply le_trans _ ht.2.2.2.2
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (by nlinarith [ht.1] : t ≤ t * (1 + 1)) hQ
  exact h.trans (by change 8 * (N : ℝ) * r + 4 * (Fintype.card D : ℝ) * Real.sqrt (Q * t) ≤ η; linarith [hr.2.2])

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {B F : Type*} [Fintype B] [Fintype F]

theorem principalSliceValue_abs_le (c : B → ℝ) (lower width : B × F → ℝ)
    (hwidth : ∀ p, |lower p| + |width p| ≤ 1)
    (x : B × F → ℝ) (hx : ∀ p, |x p| ≤ 1) :
    |principalSliceValue c lower width x| ≤ ∑ b, |c b| := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  rw [abs_mul, Finset.abs_prod]
  have hp : (∏ i : F, |lower (b,i) + width (b,i) * x (b,i)|) ≤ 1 := by
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (hx _))).trans (hwidth _)
  exact mul_le_of_le_one_right (abs_nonneg _) hp

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointBoolean_good_weight_comparison {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (A T : ℝ≥0)
    (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) (K H : ℝ≥0)
    (hK : ∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) 1 (κ d) ≤ K)
    (hH : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H)
    (V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ)) (hV : ContDiff ℝ 2 V)
    (hsmall : ∀ x ∈ tsupport (jointBooleanGoodWeight c sets block v sel ψ r κ),
      (K : ℝ) * ‖fderiv ℝ V x - fderiv ℝ (jointBooleanSampler h c sets) x‖ ≤ 1 / 2)
    (hHV : ∀ x ∈ tsupport (jointBooleanGoodWeight c sets block v sel ψ r κ),
      ‖fderiv ℝ (selectedDerivative V (jointBooleanInjection block v sel)) x‖ ≤ H)
    {ε η : ℝ} (hε : 0 < ε)
    (hmass : 1 - η ≤ ∫ x, jointBooleanGoodWeight c sets block v sel ψ r κ x)
    (hclose : ∀ x, jointBooleanGoodWeight c sets block v sel ψ r κ x ≠ 0 →
      dist (jointBooleanSampler h c sets x) (V x) ≤ ε)
    (φ : ((Σ d, O d) → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
    let Q := 1 + 2 * (K : ℝ) * S +
      (Fintype.card (JointBlockParameter B h α) : ℝ) * ((2 * (K : ℝ)) ^ 2 * H)
    |(∫ x, φ (jointBooleanSampler h c sets x) ∂jointBooleanSource h) -
      ∫ x, φ (V x) ∂jointBooleanSource h| ≤
      2 * η + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * ε) := by
  let S : ℝ≥0 := ⟨jointBooleanWeightBudget (O := O) (α := α) h C A T r κ,
    jointBooleanWeightBudget_nonneg h C hC A T r (fun d i => (hr d i).le) κ (fun d => (hκ d).le)⟩
  have hs := jointBooleanGoodWeight_spec c sets block v sel ψ hψ hrange hzero r hr κ hκ
  have hi (x) (hx : x ∈ tsupport (jointBooleanGoodWeight c sets block v sel ψ r κ)) :=
    jointBoolean_selected_inverse_bound c sets block v sel hcard x C (fun _ => 1) κ hC
      (fun _ => zero_le_one) hκ hc (hs.2.2.2.2 x hx).1 (hs.2.2.2.2 x hx).2 K.coe_nonneg hK
  apply selected_cutoff_comparison_of_close_derivatives (jointBooleanSource h)
    (jointBooleanCutoff c sets block v sel ψ r κ) (jointBooleanGoodWeight c sets block v sel ψ r κ)
    (jointBooleanCutoff_contDiff c sets block v sel ψ hψ r κ).continuous.measurable
    (jointBooleanCutoff_range c sets block v sel ψ hrange r κ) hs.1 hs.2.1 hs.2.2.1
    (jointBooleanGoodWeight_measure c sets block v sel ψ hψ hrange hzero r hr κ hκ)
    (jointBooleanSampler h c sets) V ((jointBooleanSampler_contDiff h c sets).of_le (by norm_num)) hV
    (jointBooleanInjection block v sel) (jointBooleanInjection_norm_le block hblock v sel) K H S
    (fun x hx => (hi x hx).1) (fun x hx => (hi x hx).2) hsmall _ hHV _ hε hmass hclose φ hφ hbound
  · intro x hx
    exact jointBoolean_selected_derivative_bound c sets block v sel hcard x C (fun _ => 1) hC
      (fun _ => le_rfl) hc (hs.2.2.2.2 x hx).1 H.coe_nonneg hH
  · exact jointBooleanGoodWeight_derivative_budget c sets block v sel hcard C hC hc
      ψ hψ hrange hzero A T hLip hTransition r hr κ hκ

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem jointBoolean_c2_comparison
    {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)] {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (A T : ℝ≥0)
    (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) (K H : ℝ≥0)
    (hK : ∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) 1 (κ d) ≤ K)
    (hH : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H)
    (V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ)) (hV : ContDiff ℝ 2 V)
    {M t : ℝ} (hM : 0 ≤ M) (ht : 0 < t)
    (herr : ∀ x, (∀ i, |x i| ≤ 1) →
      ‖V x - jointBooleanSampler h c sets x‖ ≤ t * M ∧
      ‖fderiv ℝ V x - fderiv ℝ (jointBooleanSampler h c sets) x‖ ≤ t * M ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ (jointBooleanSampler h c sets)) x‖ ≤ t * M)
    (hsmall : (K : ℝ) * (t * M) ≤ 1 / 2) (hsecond : t * M ≤ 1)
    {η : ℝ} (hmass : 1 - η ≤ ∫ x, jointBooleanGoodWeight c sets block v sel ψ r κ x)
    (φ : ((Σ d, O d) → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
    let Q := 1 + 2 * (K : ℝ) * S +
      (Fintype.card (JointBlockParameter B h α) : ℝ) * ((2 * (K : ℝ)) ^ 2 * ((H : ℝ) + 1))
    |(∫ x, φ (jointBooleanSampler h c sets x) ∂jointBooleanSource h) -
      ∫ x, φ (V x) ∂jointBooleanSource h| ≤
      2 * η + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := by
  let U := jointBooleanSampler h c sets
  let w := jointBooleanGoodWeight c sets block v sel ψ r κ
  let J := jointBooleanInjection block v sel
  have hU : ContDiff ℝ 2 U := (jointBooleanSampler_contDiff h c sets).of_le (by norm_num)
  have hw := jointBooleanGoodWeight_spec c sets block v sel ψ hψ hrange hzero r hr κ hκ
  have he (x) (hx : x ∈ tsupport w) := herr x (hw.2.2.2.2 x hx).1
  have hsmall' (x) (hx : x ∈ tsupport w) : (K : ℝ) * ‖fderiv ℝ V x - fderiv ℝ U x‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (he x hx).2.1 K.coe_nonneg).trans hsmall
  have hHV (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative V J) x‖ ≤ (H + 1 : ℝ≥0) := by
    have hHU := jointBoolean_selected_derivative_bound c sets block v sel hcard x C (fun _ => 1)
      hC (fun _ => le_rfl) hc (hw.2.2.2.2 x hx).1 H.coe_nonneg hH
    have hd := selectedDerivative_bound_of_second_error U V hU hV J
      (jointBooleanInjection_norm_le block hblock v sel) x hHU (he x hx).2.2
    exact hd.trans (add_le_add le_rfl hsecond)
  have hclose (x) (hx : w x ≠ 0) : dist (U x) (V x) ≤ t * (1 + M) := by
    rw [dist_comm, dist_eq_norm]
    exact (he x (subset_closure hx)).1.trans (by nlinarith)
  have heps : 0 < t * (1 + M) := mul_pos ht (by linarith)
  have hcap (d : D) : productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ (H + 1 : ℝ≥0) :=
    (hH d).trans (by simp)
  have hout := jointBoolean_good_weight_comparison c sets block hblock v sel hcard C hC hc
    ψ hψ hrange hzero A T hLip hTransition r hr κ hκ K (H + 1) hK hcap
    V hV hsmall' hHV heps hmass hclose φ hφ hbound
  simpa only [NNReal.coe_add, NNReal.coe_one] using hout

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem exists_joint_boolean_stability
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (hsets : ∀ d, Function.Injective (sets d)) (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (block d o)|) (hcup : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition) :
    ∃ sel : ∀ d, O d → Option α, ∀ η : D → ℝ, (∀ d, 0 < η d) →
      let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
      let r := fun d (_ : B d × Fin (h d)) =>
        scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
      let v := fun d => (⟨0, hh d⟩ : Fin (h d))
      let w := jointBooleanGoodWeight c sets block v sel ψ r κ
      let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
      ∀ K H : ℝ≥0,
      (∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
        (h d) (C d) 1 (κ d) ≤ K) →
      (∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
        (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H) →
      ∀ V : (JointBlockParameter B h α → ℝ) → ((Σ d, O d) → ℝ), ContDiff ℝ 2 V →
      (∀ x ∈ tsupport w, (K : ℝ) * ‖fderiv ℝ V x - fderiv ℝ (jointBooleanSampler h c sets) x‖ ≤ 1 / 2) →
      (∀ x ∈ tsupport w, ‖fderiv ℝ (selectedDerivative V (jointBooleanInjection block v sel)) x‖ ≤ H) →
      ∀ ε : ℝ, 0 < ε → (∀ x, w x ≠ 0 → dist (jointBooleanSampler h c sets x) (V x) ≤ ε) →
      ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        let Q := 1 + 2 * (K : ℝ) * S +
          (Fintype.card (JointBlockParameter B h α) : ℝ) * ((2 * (K : ℝ)) ^ 2 * H)
        |(∫ x, φ (jointBooleanSampler h c sets x) ∂jointBooleanSource h) -
          ∫ x, φ (V x) ∂jointBooleanSource h| ≤
          2 * (∑ d, η d) + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * ε) := by
  obtain ⟨sel, hsel⟩ := exists_joint_boolean_good_region c sets hsets h hh hcard block hblock
    c₀ hc₀ hclow ψ hψ hrange hzero hone
  refine ⟨sel, ?_⟩
  intro η hη
  dsimp only
  intro K H hK hH V hV hsmall hHV ε hε hclose φ hφ hbound
  obtain ⟨hκ, _, _, _, hm, _, _⟩ := hsel η hη
  exact jointBoolean_good_weight_comparison c sets block hblock (fun d => ⟨0, hh d⟩) sel hcard
    C hC hcup ψ hψ hrange hzero A T hLip hTransition
    _ (fun d _ => scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d)))
    _ (fun d => (hκ d).1) K H hK hH V hV hsmall hHV hε hm hclose φ hφ hbound

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SlicedPolynomialPerturbation
noncomputable section
namespace OAI

section

namespace Erdos3

theorem parameterPolynomialMap_mass_c2_bounds
    {Z I O : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O]
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) {d : ℕ}
    (hd : ∀ o i, (p o).degreeOf i ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ o, realPolynomialMass (p o) ≤ C) {t : ℝ} (ht : |t| ≤ 1)
    (z : Z → ℝ) (hz : ∀ i, |z i| ≤ 1) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let M := polynomialMassC2Budget (Fintype.card (PolynomialParameter Z I)) d C
    ‖parameterPolynomialMap p t z x‖ ≤ M ∧
      ‖fderiv ℝ (parameterPolynomialMap p t z) x‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (parameterPolynomialMap p t z)) x‖ ≤ M := by
  have hb := polynomialVectorMap_mass_c2_bounds p hd hC hmass
    (polynomialParameterPoint t z x) (polynomialParameterPoint_unit_box ht hz hx)
  have hdom := polynomialMassC2Budget_dominates (Fintype.card (PolynomialParameter Z I)) d hC
  have he : parameterPolynomialMap p t z =
      fun y => polynomialVectorMap p (polynomialParameterPoint t z 0 + polynomialParameterInjection Z I y) :=
    funext (fun y => congrArg (polynomialVectorMap p) (polynomialParameterPoint_affine t z y))
  refine ⟨hb.1.trans hdom.1, ?_, ?_⟩
  · rw [he]
    apply affineSlice_fderiv_norm_le _ _ _ x
      ((polynomialVectorMap_contDiff p).differentiable (by norm_num) _)
      (polynomialParameterInjection_norm_le Z I)
    rw [← polynomialParameterPoint_affine]
    exact hb.2.1.trans hdom.2.1
  · rw [he]
    apply affineSlice_second_fderiv_norm_le _ ((polynomialVectorMap_contDiff p).of_le (by norm_num))
      _ _ x (polynomialParameterInjection_norm_le Z I)
    rw [← polynomialParameterPoint_affine]
    exact hb.2.2.trans hdom.2.2

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators ContDiff

theorem realPolynomialMass_divMonomial_le {I : Type*}
    (p : MvPolynomial I ℝ) (s : I →₀ ℕ) :
    realPolynomialMass (p.divMonomial s) ≤ realPolynomialMass p := by
  classical
  unfold realPolynomialMass
  simp only [MvPolynomial.coeff_divMonomial]
  apply Finset.sum_le_sum_of_injOn (fun m => s + m)
  · exact (add_right_injective s).injOn
  · intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact MvPolynomial.mem_support_iff.mpr (by
      simpa only [MvPolynomial.coeff_divMonomial] using MvPolynomial.mem_support_iff.mp hm)
  · intro m hm
    exact le_rfl
  · intro m hm hnot
    exact abs_nonneg _

theorem parameterPolynomialMap_mass_difference
    {Z I O : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O]
    (p : O → MvPolynomial (PolynomialParameter Z I) ℝ) {d : ℕ}
    (hd : ∀ o i, (p o).degreeOf i ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (hmass : ∀ o, realPolynomialMass (p o) ≤ C) {t : ℝ} (ht : |t| ≤ 1)
    (z : Z → ℝ) (hz : ∀ i, |z i| ≤ 1) (x : I → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let M := polynomialMassC2Budget (Fintype.card (PolynomialParameter Z I)) d C
    ‖parameterPolynomialMap p t z x - parameterPolynomialMap p 0 z x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (parameterPolynomialMap p t z) x -
        fderiv ℝ (parameterPolynomialMap p 0 z) x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (fderiv ℝ (parameterPolynomialMap p t z)) x -
        fderiv ℝ (fderiv ℝ (parameterPolynomialMap p 0 z)) x‖ ≤ |t| * M := by
  let q := fun o => (p o).divMonomial (Finsupp.single none 1)
  have hq := parameterPolynomialMap_mass_c2_bounds q
    (fun o i => mvPolynomial_div_single_degreeOf_le (p o) none i (hd o i)) hC
    (fun o => (realPolynomialMass_divMonomial_le (p o) _).trans (hmass o)) ht z hz x hx
  exact factoredDifference_c2_bounds _ _ _ t
    ((parameterPolynomialMap_contDiff p t z).of_le (by norm_num))
    ((parameterPolynomialMap_contDiff p 0 z).of_le (by norm_num))
    ((parameterPolynomialMap_contDiff q t z).of_le (by norm_num))
    (parameterPolynomialMap_sub_zero p t z) x hq.1 hq.2.1 hq.2.2

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators ContDiff NNReal

noncomputable def slicedPolynomialScale (N O Z m d : ℕ) (C M a δ A η : ℝ) : ℝ :=
  slicedPrincipalC2Tolerance N O m C a δ A η / (1 + polynomialMassC2Budget Z d M)

theorem slicedPolynomialScale_spec
    {D : Type*} [Fintype D] {B F : D → Type*}
    [∀ d, Fintype (B d)] [∀ d, Fintype (F d)]
    [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (F d)]
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    {m d : ℕ} (hdegree : ∀ j, Fintype.card (F j) ≤ m)
    {C M a δ η : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : 0 < a) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) :
    let t := slicedPolynomialScale (Fintype.card (Σ j, B j × F j)) (Fintype.card D)
      (Fintype.card (PolynomialParameter Z ((Σ j, B j × F j)))) m d C M a δ A η
    0 < t ∧ t ≤ 1 ∧
    ∀ (c : ∀ j, B j → ℝ) (lower width : ∀ j, B j × F j → ℝ)
      (b : ∀ j, B j) (i : ∀ j, F j),
      (∀ j p, |lower j p| + |width j p| ≤ 1) →
      (∀ j, (∑ b, |c j b|) ≤ C) → (∀ j, a ≤ |c j (b j)|) →
      (∀ j l, δ ≤ width j (b j, l)) →
      (∀ j l, l ≠ i j → 0 ≤ lower j (b j, l)) →
      ∀ p : (Σ _j : D, Unit) → MvPolynomial (PolynomialParameter Z ((Σ j, B j × F j))) ℝ,
      (∀ o v, (p o).degreeOf v ≤ d) → (∀ o, realPolynomialMass (p o) ≤ M) →
      ∀ (z : Z → ℝ), (∀ v, |z v| ≤ 1) →
      (parameterPolynomialMap p 0 z = jointSlicedPrincipal c lower width) →
      ∀ s : ℝ, |s| ≤ t →
      ∀ φ : ((Σ _j : D, Unit) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |mappedTest (unitBoxMeasure (Σ j, B j × F j)) (jointSlicedPrincipal c lower width) φ -
          mappedTest (unitBoxMeasure (Σ j, B j × F j)) (parameterPolynomialMap p s z) φ| ≤ η := by
  classical
  let N := Fintype.card (Σ j, B j × F j)
  let L := polynomialMassC2Budget (Fintype.card (PolynomialParameter Z (Σ j, B j × F j))) d M
  have hL : 0 ≤ L := polynomialMassC2Budget_nonneg _ _ hM
  let ε := slicedPrincipalC2Tolerance N (Fintype.card D) m C a δ A η
  have hε := slicedPrincipalC2Tolerance_spec (B := B) (F := F) hdegree hC ha hδ hδone hη A hA
  have ht : 0 < ε / (1 + L) := div_pos hε.1 (by linarith)
  have htε : ε / (1 + L) ≤ ε := (div_le_self hε.1.le (by linarith))
  refine ⟨ht, htε.trans hε.2.1, ?_⟩
  intro c lower width b i hwidth hc hprincipal hw hlower p hp hmass z hz hzero s hs φ hφ hφone
  have hs1 : |s| ≤ 1 := hs.trans (htε.trans hε.2.1)
  have hsε : |s| * L ≤ ε := by
    have hh := (le_div_iff₀ (by linarith : 0 < 1 + L)).mp hs
    nlinarith [abs_nonneg s]
  apply hε.2.2 c lower width b i hwidth hc hprincipal hw hlower
    (parameterPolynomialMap p s z) ((parameterPolynomialMap_contDiff p s z).of_le (by norm_num))
    _ φ hφ hφone
  intro x hx
  have herr := parameterPolynomialMap_mass_difference p hp hM hmass hs1 z hz x hx
  rw [hzero] at herr
  exact ⟨herr.1.trans hsε, herr.2.1.trans hsε, herr.2.2.trans hsε⟩

theorem jointSlicedPrincipal_polynomial_tail_comparison
    {D : Type*} [Fintype D] {B F : D → Type*}
    [∀ j, Fintype (B j)] [∀ j, Fintype (F j)]
    [∀ j, DecidableEq (B j)] [∀ j, DecidableEq (F j)]
    (c : ∀ j, B j → ℝ) (lower width : ∀ j, B j × F j → ℝ)
    (b : ∀ j, B j) (i : ∀ j, F j)
    {m d : ℕ} (hdegree : ∀ j, Fintype.card (F j) ≤ m)
    {C M a δ η : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (ha : 0 < a) (hδ : 0 < δ) (hδone : δ ≤ 1) (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (hwidth : ∀ j p, |lower j p| + |width j p| ≤ 1)
    (hc : ∀ j, (∑ b, |c j b|) ≤ C) (hprincipal : ∀ j, a ≤ |c j (b j)|)
    (hw : ∀ j l, δ ≤ width j (b j, l))
    (hlower : ∀ j l, l ≠ i j → 0 ≤ lower j (b j, l))
    (q : (Σ _j : D, Unit) → MvPolynomial (Σ j, B j × F j) ℝ)
    (hqdegree : ∀ o v, (q o).degreeOf v ≤ d) (hqmass : ∀ o, realPolynomialMass (q o) ≤ M)
    (t : ℝ)
    (ht : |t| * polynomialMassC2Budget (Fintype.card (Σ j, B j × F j)) d M ≤
      slicedPrincipalC2Tolerance (Fintype.card (Σ j, B j × F j)) (Fintype.card D) m C a δ A η)
    (shift : (Σ _j : D, Unit) → ℝ)
    (φ : ((Σ _j : D, Unit) → ℝ) → ℝ) (hφ : Measurable φ) (hφone : ∀ y, ‖φ y‖ ≤ 1) :
    |mappedTest (unitBoxMeasure (Σ j, B j × F j))
        (fun x => shift + jointSlicedPrincipal c lower width x) φ -
      mappedTest (unitBoxMeasure (Σ j, B j × F j))
        (fun x => shift + jointSlicedPrincipal c lower width x + t • polynomialVectorMap q x) φ| ≤ η := by
  classical
  let U := jointSlicedPrincipal c lower width
  let V := fun x => U x + t • polynomialVectorMap q x
  have hU : ContDiff ℝ 2 U := (jointSlicedPrincipal_contDiff c lower width).of_le (by norm_num)
  have hq : ContDiff ℝ 2 (polynomialVectorMap q) := (polynomialVectorMap_contDiff q).of_le (by norm_num)
  have hV : ContDiff ℝ 2 V := hU.add (hq.const_smul t)
  have hε := slicedPrincipalC2Tolerance_spec (B := B) (F := F) hdegree hC ha hδ hδone hη A hA
  have herr := hε.2.2 c lower width b i hwidth hc hprincipal hw hlower V hV
  have hclose : ∀ x, (∀ p, |x p| ≤ 1) →
      ‖V x - U x‖ ≤ slicedPrincipalC2Tolerance (Fintype.card (Σ j, B j × F j)) (Fintype.card D) m C a δ A η ∧
      ‖fderiv ℝ V x - fderiv ℝ U x‖ ≤ slicedPrincipalC2Tolerance (Fintype.card (Σ j, B j × F j)) (Fintype.card D) m C a δ A η ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ ≤ slicedPrincipalC2Tolerance (Fintype.card (Σ j, B j × F j)) (Fintype.card D) m C a δ A η := by
    intro x hx
    have hb := polynomialVectorMap_mass_c2_bounds q hqdegree hM hqmass x hx
    have hdom := polynomialMassC2Budget_dominates (Fintype.card (Σ j, B j × F j)) d hM
    have he := factoredDifference_c2_bounds V U (polynomialVectorMap q) t hV hU hq
      (fun x => add_sub_cancel_left (U x) _) x (hb.1.trans hdom.1)
      (hb.2.1.trans hdom.2.1) (hb.2.2.trans hdom.2.2)
    exact ⟨he.1.trans ht, he.2.1.trans ht, he.2.2.trans ht⟩
  have he := herr hclose (fun y => φ (shift + y)) (hφ.comp (measurable_const.add measurable_id))
    (fun y => hφone (shift + y))
  simpa only [mappedTest, V, U, add_assoc] using he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.TopSubspaceAdaptedBasis
noncomputable section
namespace OAI

section

namespace Erdos3.NilpotentLieFiltration

open Module

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] [Fintype ι] {s : ℕ}

def topSubspaceIdeal (F : NilpotentLieFiltration L s) (K : Submodule ℚ L)
    (hK : K ≤ F.layer s) : LieIdeal ℚ L :=
  { K with
    lie_mem := by
      intro x y hy
      rw [← lie_skew, F.top_layer_central (hK hy) x, neg_zero]
      exact K.zero_mem }

theorem exists_bounded_adapted_basis_with_top_subspace
    (F : NilpotentLieFiltration L s) (hs : 1 ≤ s) (e : Basis ι ℚ L)
    {η : Fin (s + 1) → Type*}
    (v : ∀ i, η i → F.layer (i.val + 1))
    (hspan : ∀ i, Submodule.span ℚ (Set.range (v i)) = ⊤)
    (K : Submodule ℚ L) (hK : K ≤ F.layer s) {κ : Type*} (vK : κ → K)
    (hspanK : Submodule.span ℚ (Set.range vK) = ⊤) {H : ℕ}
    (hv : ∀ i j k, RationalHeightLE (e.repr (v i j : L) k) H)
    (hvK : ∀ j k, RationalHeightLE (e.repr (vK j : L) k) H) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (w : Fin (finrank ℚ L) → ℕ)
      (S : Set (Fin (finrank ℚ L))),
      Monotone w ∧ IsCentralLieBasis b ∧
      (∀ j k, RationalHeightLE (e.repr (b j) k) H) ∧
      (∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ w i})) ∧
      K = Submodule.span ℚ (b '' S) := by
  classical
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  let bounded : Set L := {x | ∀ k, RationalHeightLE (e.repr x k) H}
  let flag : Fin (s + 1) → Submodule ℚ L := fun i => if i.val < s then F.layer (i.val + 1) else K
  have hflag : Antitone flag := by
    intro i j hij
    have hij' : i.val ≤ j.val := hij
    dsimp only [flag]
    split_ifs with hi hj
    · exact F.antitone (Nat.add_le_add_right hij 1)
    · omega
    · exact hK.trans (F.antitone (by omega))
    · exact le_rfl
  have hbounded (i : Fin (s + 1)) :
      Submodule.span ℚ (bounded ∩ (flag i : Set L)) = flag i := by
    dsimp only [flag]
    split_ifs with hi
    · exact span_inter_eq_of_spanning_family _ (v i) (hspan i) bounded (hv i)
    · exact span_inter_eq_of_spanning_family K vK hspanK bounded hvK
  have hzero : flag 0 = ⊤ := by
    simpa only [flag, Fin.val_zero, show 0 < s by omega, ite_true, Nat.zero_add] using F.one_eq_top
  have htotal : Submodule.span ℚ bounded = ⊤ := by
    apply top_unique
    rw [← hzero, ← hbounded 0]
    exact Submodule.span_mono Set.inter_subset_left
  obtain ⟨b, u, hu, hub, hbb, hbf⟩ :=
    exists_sorted_flag_basis_from_spanning_set flag hflag bounded htotal hbounded
  let w := fun i => min s (u i)
  have hw : Monotone w := fun i j hij => min_le_min le_rfl (hu hij)
  have hlayers (i : Fin (s + 1)) :
      F.layer (i.val + 1) = Submodule.span ℚ (b '' {j | i.val < w j}) := by
    by_cases hi : i.val < s
    · have h := hbf i
      simp only [flag, hi, ite_true] at h
      simpa only [w, lt_min_iff, hi, true_and] using h
    · have his : i.val = s := by omega
      rw [his, F.terminal]
      have hempty : {j | s < w j} = (∅ : Set (Fin (finrank ℚ L))) := by
        ext j
        simp [w]
      rw [hempty, Set.image_empty, Submodule.span_empty]
  have hlayer := F.layer_eq_span_of_weighted_flag b w (fun j =>
    (min_le_left s (u j)).trans (Nat.le_succ s)) hlayers
  refine ⟨b, w, {i | s < u i}, hw,
    centralLieBasis_of_sorted_filtration F b w hw hlayer, hbb, hlayer, ?_⟩
  simpa only [flag, lt_self_iff_false, ite_false] using hbf ⟨s, Nat.lt_succ_self s⟩

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RandomCoefficientMassComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem product_image_comparison_of_ae_fiber_bounds
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Z) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F G : Z × X → Y) (hF : Measurable F) (hG : Measurable G)
    {ε : ℝ} (hε : ∀ᵐ z ∂μ, ∀ f : Y → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      |(∫ x, f (F (z, x)) ∂ν) - ∫ x, f (G (z, x)) ∂ν| ≤ ε)
    (φ : Z × Y → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    |(∫ p, φ (p.1, F p) ∂μ.prod ν) - ∫ p, φ (p.1, G p) ∂μ.prod ν| ≤ ε := by
  have hf : Integrable (fun p : Z × X => φ (p.1, F p)) (μ.prod ν) :=
    mappedTest_integrable _ _ (measurable_fst.prodMk hF) φ hφ hbound
  have hg : Integrable (fun p : Z × X => φ (p.1, G p)) (μ.prod ν) :=
    mappedTest_integrable _ _ (measurable_fst.prodMk hG) φ hφ hbound
  have hb : ∀ᵐ z ∂μ, ‖(∫ x, φ (z, F (z, x)) ∂ν) - ∫ x, φ (z, G (z, x)) ∂ν‖ ≤ ε := by
    filter_upwards [hε] with z hz
    rw [Real.norm_eq_abs]
    exact hz (fun y => φ (z, y)) (hφ.comp (measurable_const.prodMk measurable_id))
      (fun y => hbound (z, y))
  rw [integral_prod _ hf, integral_prod _ hg, ← integral_sub hf.integral_prod_left hg.integral_prod_left]
  have ht := norm_integral_le_of_norm_le (integrable_const ε (μ := μ))
    hb
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using ht

theorem product_image_comparison_of_fiber_bounds
    {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Z) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F G : Z × X → Y) (hF : Measurable F) (hG : Measurable G)
    {ε : ℝ} (hε : ∀ z, ∀ f : Y → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      |(∫ x, f (F (z, x)) ∂ν) - ∫ x, f (G (z, x)) ∂ν| ≤ ε)
    (φ : Z × Y → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    |(∫ p, φ (p.1, F p) ∂μ.prod ν) - ∫ p, φ (p.1, G p) ∂μ.prod ν| ≤ ε :=
  product_image_comparison_of_ae_fiber_bounds μ ν F G hF hG (Filter.Eventually.of_forall hε) φ hφ hbound

theorem postprocessed_image_comparison_of_ae_fiber_bounds
    {Z X Y W : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    (μ : Measure Z) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F G : Z × X → Y) (hF : Measurable F) (hG : Measurable G)
    {ε : ℝ} (hε : ∀ᵐ z ∂μ, ∀ f : Y → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      |(∫ x, f (F (z, x)) ∂ν) - ∫ x, f (G (z, x)) ∂ν| ≤ ε)
    (H : Z × Y → W) (hH : Measurable H)
    (φ : W → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    |(∫ p, φ (H (p.1, F p)) ∂μ.prod ν) - ∫ p, φ (H (p.1, G p)) ∂μ.prod ν| ≤ ε :=
  product_image_comparison_of_ae_fiber_bounds μ ν F G hF hG hε
    (fun p => φ (H p)) (hφ.comp hH) (fun p => hbound (H p))

theorem retained_image_comparison_of_fiber_bounds
    {Z X Y W : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace W]
    (μ : Measure Z) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (F G : Z × X → Y) (hF : Measurable F) (hG : Measurable G)
    (grid : Z → W) (hgrid : Measurable grid)
    {ε : ℝ} (hε : ∀ z, ∀ f : Y → ℝ, Measurable f → (∀ y, ‖f y‖ ≤ 1) →
      |(∫ x, f (F (z, x)) ∂ν) - ∫ x, f (G (z, x)) ∂ν| ≤ ε)
    (φ : W × Y → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    |(∫ p, φ (grid p.1, F p) ∂μ.prod ν) - ∫ p, φ (grid p.1, G p) ∂μ.prod ν| ≤ ε :=
  product_image_comparison_of_fiber_bounds μ ν F G hF hG hε
    (fun p => φ (grid p.1, p.2)) (hφ.comp ((hgrid.comp measurable_fst).prodMk measurable_snd))
    (fun p => hbound (grid p.1, p.2))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem coefficientArraySampler_mass_c2_error
    {D K Z α : Type*} [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    [Fintype α] [DecidableEq α] {B O T : D → Type*}
    [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)]
    (h : D → ℕ) (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (terms : ∀ d, Finset (T d)) (weight : ∀ d, T d → ℝ) (exponent : ∀ d, T d → K →₀ ℕ)
    (coefficientIndex : ∀ d, T d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {H : ℕ} (hdegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ H)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ W)
    (t : ℝ) (z : Z → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (x : JointBlockParameter B h α → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    let V := coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t z
    let U := jointBooleanSampler h c sets
    let M := polynomialMassC2Budget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
      (H + 1) (booleanJetMassBudget (Fintype.card α) H W)
    ‖V x - U x‖ ≤ |t| * M ∧
      ‖fderiv ℝ V x - fderiv ℝ U x‖ ≤ |t| * M ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ ≤ |t| * M := by
  let r := jointCoefficientTail h sets terms weight exponent coefficientIndex inputIndex
  have hrdeg : ∀ o i, (r o).degreeOf i ≤ H + 1 := fun o i =>
    (MvPolynomial.degreeOf_le_totalDegree _ _).trans
      (jointCoefficientTail_degree h sets terms weight exponent coefficientIndex inputIndex hdegree o)
  have hrmass : ∀ o, realPolynomialMass (r o) ≤ booleanJetMassBudget (Fintype.card α) H W :=
    jointCoefficientTail_mass h sets terms weight exponent coefficientIndex inputIndex hdegree hw
  have hb := parameterPolynomialMap_mass_c2_bounds r hrdeg (booleanJetMassBudget_nonneg _ _ hW)
    hrmass (t := 0) (by norm_num) z hz x hx
  have hV : coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t z =
      parameterPolynomialMap (jointBooleanPerturbedPolynomial h c sets r) t z := by
    exact coefficientArraySampler_polynomial h c sets terms weight exponent coefficientIndex inputIndex t z
  apply factoredDifference_c2_bounds _ _ (parameterPolynomialMap r 0 z) t
    (by rw [hV]; exact (parameterPolynomialMap_contDiff _ _ _).of_le (by norm_num))
    ((jointBooleanSampler_contDiff h c sets).of_le (by norm_num))
    ((parameterPolynomialMap_contDiff r 0 z).of_le (by norm_num)) _ x hb.1 hb.2.1 hb.2.2
  intro y
  funext o
  change jointBooleanSampler h c sets y o + t * normalizedCoefficientTailValue _ _ _ _ _ z y _ -
    jointBooleanSampler h c sets y o = t * MvPolynomial.eval (polynomialParameterPoint 0 z y) (r o)
  simp only [r, jointCoefficientTail, normalizedCoefficientTail_eval, add_sub_cancel_left]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem coefficient_array_mass_comparison
    {D K Z α : Type*} [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (block d o)|) (hcup : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ} (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Wsum : ℝ} (hWsum : 0 ≤ Wsum) (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) :
    ∀ η : D → ℝ, (∀ d, 0 < η d) →
      let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
      let r := fun d (_ : B d × Fin (h d)) => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
      let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
      let M := polynomialMassC2Budget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
        (degree + 1) (booleanJetMassBudget (Fintype.card α) degree Wsum)
      ∀ Kinv Hderiv : ℝ≥0,
      (∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 (κ d) ≤ Kinv) →
      (∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
        (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ Hderiv) →
      ∀ t : ℝ, 0 < t → (Kinv : ℝ) * (t * M) ≤ 1 / 2 → t * M ≤ 1 →
      ∀ z : Z → ℝ, (∀ j, |z j| ≤ 1) →
      ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        let Q := 1 + 2 * (Kinv : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
          ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
        |(∫ x, φ (jointBooleanSampler h c sets x) ∂jointBooleanSource h) -
          ∫ x, φ (coefficientArraySampler h c sets terms weight exponent
            coefficientIndex inputIndex t z x) ∂jointBooleanSource h| ≤
          2 * (∑ d, η d) + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := by
  obtain ⟨sel, hsel⟩ := exists_joint_boolean_good_region c sets hsets h hh hcard block hblock
    c₀ hc₀ hclow ψ hψ hrange hzero hone
  intro η hη
  dsimp only
  intro Kinv Hderiv hK hH t ht hsmall hsecond z hz φ hφ hbound
  obtain ⟨hκ, _, _, _, hmass, _, _⟩ := hsel η hη
  apply jointBoolean_c2_comparison c sets block hblock (fun d => ⟨0, hh d⟩) sel hcard C hC hcup
    ψ hψ hrange hzero A T hLip hTransition _
    (fun d _ => scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d)))
    _ (fun d => (hκ d).1) Kinv Hderiv hK hH
    (coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t z)
    (by rw [coefficientArraySampler_polynomial]; exact (parameterPolynomialMap_contDiff _ _ _).of_le (by norm_num))
    (polynomialMassC2Budget_nonneg _ _ (booleanJetMassBudget_nonneg _ _ hWsum)) ht
    ?_ hsmall hsecond hmass φ hφ hbound
  intro x hx
  have he := coefficientArraySampler_mass_c2_error h c sets terms weight exponent coefficientIndex inputIndex
    htaildegree hWsum hwsum t z hz x hx
  simpa only [abs_of_pos ht] using he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem random_coefficient_array_mass_comparison
    {Ω D K Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ}
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Wsum : ℝ} (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) :
    ∀ η : D → ℝ, (∀ d, 0 < η d) →
      let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
      let r := fun d (_ : B d × Fin (h d)) =>
        scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
      let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
      let M := polynomialMassC2Budget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
        (degree + 1) (booleanJetMassBudget (Fintype.card α) degree Wsum)
      ∀ Kinv Hderiv : ℝ≥0,
      (∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
        (h d) (C d) 1 (κ d) ≤ Kinv) →
      (∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
        (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ Hderiv) →
      ∀ t : ℝ, 0 < t → (Kinv : ℝ) * (t * M) ≤ 1 / 2 → t * M ≤ 1 →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        let Q := 1 + 2 * (Kinv : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
          ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
        |(∫ p, φ (P (p.1, jointBooleanSampler h (c p.1) sets p.2)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, coefficientArraySampler h (c p.1) sets terms weight exponent
            coefficientIndex inputIndex t (z p.1) p.2)) ∂μ.prod (jointBooleanSource h)| ≤
          2 * (∑ d, η d) + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := by
  intro η hη
  dsimp only
  intro Kinv Hderiv hK hH t ht hsmall hsecond μ hμ hbox hclow hcup P hP φ hφ hbound
  let : IsProbabilityMeasure μ := hμ
  have hU : Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      jointBooleanSampler h (c p.1) sets p.2) :=
    jointBooleanSampler_measurable_frozen h sets c hc
  have hV : Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      coefficientArraySampler h (c p.1) sets terms weight exponent coefficientIndex inputIndex t
        (z p.1) p.2) :=
    coefficientArraySampler_measurable_frozen h sets terms weight exponent coefficientIndex inputIndex t c hc z hz
  apply postprocessed_image_comparison_of_ae_fiber_bounds μ (jointBooleanSource h) _ _ hU hV ?_ P hP φ hφ hbound
  filter_upwards [hbox, hclow, hcup] with a ha hlowa hupa
  intro f hf hfb
  exact coefficient_array_mass_comparison (c a) sets hsets h hh hcard block hblock c₀ C hc₀ hC
    hlowa hupa ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent coefficientIndex
    inputIndex htaildegree hWsum hwsum η hη Kinv Hderiv hK hH t ht
    hsmall hsecond (z a) ha f hf hfb

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ConstantJetPostprocessing
noncomputable section
namespace OAI

section

namespace Erdos3

theorem booleanConstantJet_measurable_comp {Ω D α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {O : D → Type*} (sets : ∀ d, O d → Finset α)
    (constant : Ω → D → ℝ) (hc : ∀ d, Measurable (fun a => constant a d)) :
    Measurable (fun a => booleanConstantJet sets (constant a)) := by
  apply Measurable.of_eval
  intro o
  by_cases hs : sets o.1 o.2 = ∅
  · simpa only [booleanConstantJet, hs, ite_true] using hc o.1
  · simpa only [booleanConstantJet, hs, ite_false] using
      (measurable_const : Measurable (fun _ : Ω => (0 : ℝ)))

theorem constantJet_postprocess_measurable {Ω D α Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype D] [DecidableEq α]
    {O : D → Type*} [∀ d, Fintype (O d)] (sets : ∀ d, O d → Finset α)
    (constant : Ω → D → ℝ) (hc : ∀ d, Measurable (fun a => constant a d))
    (P : Ω × ((Σ d, O d) → ℝ) → Y) (hP : Measurable P) :
    Measurable (fun p : Ω × ((Σ d, O d) → ℝ) =>
      P (p.1, booleanConstantJet sets (constant p.1) + p.2)) :=
  hP.comp (measurable_fst.prodMk
    (((booleanConstantJet_measurable_comp sets constant hc).comp measurable_fst).add measurable_snd))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.JointBooleanPolynomialComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

variable {D α Z : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
  [Fintype Z] [DecidableEq Z]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
  [∀ d, DecidableEq (B d)] [∀ d, DecidableEq (O d)]

theorem jointBoolean_polynomial_comparison {h : D → ℕ}
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (v : ∀ d, Fin (h d)) (sel : ∀ d, O d → Option α) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (C : D → ℝ) (hC : ∀ d, 0 ≤ C d) (hc : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (A T : ℝ≥0)
    (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (r : ∀ d, B d × Fin (h d) → ℝ) (hr : ∀ d i, 0 < r d i)
    (κ : D → ℝ) (hκ : ∀ d, 0 < κ d) (K H : ℝ≥0)
    (hK : ∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
      (h d) (C d) 1 (κ d) ≤ K)
    (hH : ∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ H)
    (p : (Σ d, O d) → MvPolynomial (PolynomialParameter Z (JointBlockParameter B h α)) ℝ)
    {degree : ℕ} (hpdeg : ∀ o i, (p o).degreeOf i ≤ degree)
    {Cp : ℝ} (hCp : 0 ≤ Cp) (hpcoeff : ∀ o m, |(p o).coeff m| ≤ Cp)
    (z : Z → ℝ) (hz : ∀ i, |z i| ≤ 1)
    (hpzero : parameterPolynomialMap p 0 z = jointBooleanSampler h c sets)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hsmall : (K : ℝ) * (t * polynomialC2BoxBudget
      (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α))) degree Cp) ≤ 1 / 2)
    (hsecond : t * polynomialC2BoxBudget
      (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α))) degree Cp ≤ 1)
    {η : ℝ} (hmass : 1 - η ≤ ∫ x, jointBooleanGoodWeight c sets block v sel ψ r κ x)
    (φ : ((Σ d, O d) → ℝ) → ℝ) (hφ : Measurable φ) (hbound : ∀ y, ‖φ y‖ ≤ 1) :
    let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α))) degree Cp
    let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
    let Q := 1 + 2 * (K : ℝ) * S +
      (Fintype.card (JointBlockParameter B h α) : ℝ) * ((2 * (K : ℝ)) ^ 2 * ((H : ℝ) + 1))
    |(∫ x, φ (jointBooleanSampler h c sets x) ∂jointBooleanSource h) -
      ∫ x, φ (parameterPolynomialMap p t z x) ∂jointBooleanSource h| ≤
      2 * η + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := by
  let U := jointBooleanSampler h c sets
  let V := parameterPolynomialMap p t z
  let w := jointBooleanGoodWeight c sets block v sel ψ r κ
  let J := jointBooleanInjection block v sel
  let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α))) degree Cp
  have hM : 0 ≤ M := polynomialC2BoxBudget_nonneg _ _ hCp
  have hU : ContDiff ℝ 2 U := (jointBooleanSampler_contDiff h c sets).of_le (by norm_num)
  have hV : ContDiff ℝ 2 V := (parameterPolynomialMap_contDiff p t z).of_le (by norm_num)
  have hw := jointBooleanGoodWeight_spec c sets block v sel ψ hψ hrange hzero r hr κ hκ
  have herr (x) (hx : x ∈ tsupport w) :
      ‖V x - U x‖ ≤ t * M ∧ ‖fderiv ℝ V x - fderiv ℝ U x‖ ≤ t * M ∧
      ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ U) x‖ ≤ t * M := by
    have he := parameterPolynomialMap_uniform_c2_error p hpdeg hCp hpcoeff
      (show |t| ≤ 1 by rwa [abs_of_pos ht]) z hz x (hw.2.2.2.2 x hx).1
    rw [hpzero, abs_of_pos ht] at he
    exact he
  have hsmall' (x) (hx : x ∈ tsupport w) : (K : ℝ) * ‖fderiv ℝ V x - fderiv ℝ U x‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (herr x hx).2.1 K.coe_nonneg).trans hsmall
  have hHV (x) (hx : x ∈ tsupport w) : ‖fderiv ℝ (selectedDerivative V J) x‖ ≤ (H + 1 : ℝ≥0) := by
    have hHU := jointBoolean_selected_derivative_bound c sets block v sel hcard x C (fun _ => 1)
      hC (fun _ => le_rfl) hc (hw.2.2.2.2 x hx).1 H.coe_nonneg hH
    have he := selectedDerivative_bound_of_second_error U V hU hV J
      (jointBooleanInjection_norm_le block hblock v sel) x hHU (herr x hx).2.2
    exact he.trans (add_le_add le_rfl hsecond)
  have hclose (x) (hx : w x ≠ 0) : dist (U x) (V x) ≤ t * (1 + M) := by
    rw [dist_comm, dist_eq_norm]
    exact (herr x (subset_closure hx)).1.trans (by nlinarith)
  have heps : 0 < t * (1 + M) := mul_pos ht (by linarith)
  have hcap (d : D) : productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
      (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ (H + 1 : ℝ≥0) :=
    (hH d).trans (by simp)
  have he := jointBoolean_good_weight_comparison c sets block hblock v sel hcard C hC hc
    ψ hψ hrange hzero A T hLip hTransition r hr κ hκ K (H + 1) hK hcap
    V hV hsmall' hHV heps hmass hclose φ hφ hbound
  simpa only [NNReal.coe_add, NNReal.coe_one] using he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RawSourceLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {Ω D G Z α : Type*} [Fintype α] [DecidableEq α]
  {B O L : D → Type*} [∀ d, Fintype (B d)]

noncomputable def canonicalRawOutput (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : Ω → SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (t : ℝ) (z : Ω → Z → ℝ) (p : Ω × (JointBlockParameter B h α → ℝ)) : (Σ d, O d) → ℝ :=
  canonicalScaledProductArrayJet h (c p.1) sets terms weight exponent coefficientIndex extra
    (Q p.1) (scale p.1) (constant p.1) t (z p.1) p.2

theorem canonicalRawOutput_eq (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : Ω → SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ a k, scale a k ≠ 0) (t : ℝ) (z : Ω → Z → ℝ) :
    canonicalRawOutput h c sets terms weight exponent coefficientIndex extra Q scale constant t z =
      fun p => booleanConstantJet sets (constant p.1) + coefficientArraySampler h (c p.1) sets terms
        weight exponent coefficientIndex (canonicalTupleInput extra) t (z p.1) p.2 := by
  funext p
  exact canonicalScaledProductArrayJet_eq h (c p.1) sets terms weight exponent coefficientIndex extra
    (Q p.1) (scale p.1) (constant p.1) (hQ p.1) (hscale p.1) t (z p.1) p.2

theorem canonicalRawOutput_joint_map [MeasurableSpace Ω]
    (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : Ω → SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ a k, scale a k ≠ 0) (t : ℝ) (z : Ω → Z → ℝ)
    (μ : Measure (Ω × (JointBlockParameter B h α → ℝ))) :
    μ.map (fun p => (p.1, canonicalRawOutput h c sets terms weight exponent coefficientIndex extra
      Q scale constant t z p)) =
      μ.map (fun p => (p.1, booleanConstantJet sets (constant p.1) +
        coefficientArraySampler h (c p.1) sets terms weight exponent coefficientIndex
          (canonicalTupleInput extra) t (z p.1) p.2)) := by
  rw [canonicalRawOutput_eq h c sets terms weight exponent coefficientIndex extra Q scale constant hQ hscale]

theorem canonicalRawOutput_measurable [MeasurableSpace Ω] [Fintype D] [Fintype Z]
    (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : Ω → SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ a k, scale a k ≠ 0)
    (hconstant : ∀ d, Measurable (fun a => constant a d))
    (t : ℝ) (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j)) :
    Measurable (canonicalRawOutput h c sets terms weight exponent coefficientIndex extra Q scale constant t z) := by
  rw [canonicalRawOutput_eq h c sets terms weight exponent coefficientIndex extra Q scale constant hQ hscale]
  exact ((booleanConstantJet_measurable_comp sets constant hconstant).comp measurable_fst).add
    (coefficientArraySampler_measurable_frozen h sets terms weight exponent coefficientIndex
      (canonicalTupleInput extra) t c hc z hz)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

variable {Ω D G Z α : Type*} [Fintype α] [DecidableEq α]
  {B O L : D → Type*} [∀ d, Fintype (B d)]

noncomputable def rawSourceOutput (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (t : ℝ) (z : Ω → Z → ℝ) (p : Ω × (JointBlockParameter B h α → ℝ)) : (Σ d, O d) → ℝ :=
  rawCanonicalJet h (c p.1) sets terms weight exponent coefficientIndex extra
    (Q p.1) scale (constant p.1) t (z p.1) p.2

theorem rawSourceOutput_rescale (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (t : ℝ) (z : Ω → Z → ℝ) (p : Ω × (JointBlockParameter B h α → ℝ)) :
    rawSourceOutput h c sets terms weight exponent coefficientIndex extra Q scale constant t z
      (p.1, jointCubeScale h (fun i => scale (.inr i)) p.2) =
      canonicalRawOutput h c sets terms weight exponent coefficientIndex extra Q (fun _ => scale)
        constant t z p :=
  rawCanonicalJet_rescale h (c p.1) sets terms weight exponent coefficientIndex extra
    (Q p.1) scale (constant p.1) t (z p.1) p.2

theorem rawSourceOutput_measurable [MeasurableSpace Ω] [Fintype D] [Fintype Z]
    (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ k, scale k ≠ 0)
    (hconstant : ∀ d, Measurable (fun a => constant a d))
    (t : ℝ) (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j)) :
    Measurable (rawSourceOutput h c sets terms weight exponent coefficientIndex extra Q scale constant t z) := by
  let e := jointCubeScaleHomeomorph (α := α) h (fun i => scale (.inr i)) (fun i => hscale (.inr i))
  have he : rawSourceOutput h c sets terms weight exponent coefficientIndex extra Q scale constant t z =
      canonicalRawOutput h c sets terms weight exponent coefficientIndex extra Q (fun _ => scale)
        constant t z ∘ Prod.map id e.symm := by
    funext p
    rcases p with ⟨a, x⟩
    have hx := rawSourceOutput_rescale h c sets terms weight exponent coefficientIndex extra
      Q scale constant t z (a, e.symm x)
    change rawSourceOutput h c sets terms weight exponent coefficientIndex extra Q scale constant t z
      (a, e (e.symm x)) = _ at hx
    simpa only [e.apply_symm_apply, Function.comp_apply, Prod.map_apply, id_eq] using hx
  rw [he]
  exact (canonicalRawOutput_measurable h c hc sets terms weight exponent coefficientIndex extra
    Q (fun _ => scale) constant hQ (fun _ k => hscale k) hconstant t z hz).comp
      (measurable_id.prodMap e.symm.continuous.measurable)

theorem rawSourceOutput_integral [MeasurableSpace Ω] [Fintype D]
    (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ)
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (hscale : ∀ i, 0 < scale (.inr i)) (t : ℝ) (z : Ω → Z → ℝ)
    (μ : Measure Ω) [SFinite μ] (F : Ω × ((Σ d, O d) → ℝ) → ℝ) :
    (∫ p, F (p.1, rawSourceOutput h c sets terms weight exponent coefficientIndex extra
      Q scale constant t z p) ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))) =
      ∫ p, F (p.1, canonicalRawOutput h c sets terms weight exponent coefficientIndex extra
        Q (fun _ => scale) constant t z p) ∂μ.prod (jointBooleanSource h) := by
  rw [scaledJointCubeSource_prod_integral h _ hscale]
  simp only [rawSourceOutput_rescale]

theorem rawSourceOutput_joint_law [MeasurableSpace Ω] [Fintype D] [Fintype Z]
    (h : D → ℕ) (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (sets : ∀ d, O d → Finset α) (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ)
    (hQ : ∀ a d, Q a d ≠ 0) (hscale : ∀ k, 0 < scale k)
    (hconstant : ∀ d, Measurable (fun a => constant a d))
    (t : ℝ) (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (μ : Measure Ω) [SFinite μ] :
    (μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))).map
      (fun p => (p.1, rawSourceOutput h c sets terms weight exponent coefficientIndex extra
        Q scale constant t z p)) =
      (μ.prod (jointBooleanSource h)).map
        (fun p => (p.1, canonicalRawOutput h c sets terms weight exponent coefficientIndex extra
          Q (fun _ => scale) constant t z p)) := by
  have hr := rawSourceOutput_measurable h c hc sets terms weight exponent coefficientIndex extra
    Q scale constant hQ (fun k => (hscale k).ne') hconstant t z hz
  rw [scaledJointCubeSource_prod h _ (fun i => hscale (.inr i)),
    Measure.map_map (measurable_fst.prodMk hr)
      (measurable_id.prodMap (jointCubeScale_measurable h _))]
  congr 1
  funext p
  exact Prod.ext rfl (rawSourceOutput_rescale h c sets terms weight exponent coefficientIndex extra
    Q scale constant t z p)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.StrideSelectedResidueBadProduct
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem badPrimeModulusEvent_probability {Ω : Type*} [Fintype Ω]
    (w : FiniteProbabilityWeights Ω) (S : Finset ℕ) (A : ℕ → ℕ) (Qs : ℕ)
    (bad : ℕ → ℕ → Ω → Prop) {η : ℝ} (hη : 0 ≤ η)
    (hjoint : ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
      (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p) →
      w.eventProbability (fun x => ∀ p ∈ T, bad p (a p) x) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 + η)
    {d : ℕ} (hd : 0 < d) :
    w.eventProbability (badPrimeModulusEvent S A Qs bad d) ≤ 1 / (d : ℝ) ^ 10 + η := by
  by_cases hvalid : ∀ p ∈ d.primeFactors, p ∈ S ∧ 0 < d.factorization p ∧
      d.factorization p ≤ A p ∧ Qs ≤ p ^ d.factorization p
  · have h := hjoint d.primeFactors (fun p hp => (hvalid p hp).1) d.factorization
      (fun p hp => (hvalid p hp).2)
    rw [← Nat.prod_primeFactors_pow_factorization hd.ne'] at h
    exact (w.eventProbability_mono _ _ (fun _ hx => hx.2)).trans h
  · rw [w.eventProbability_false _ (fun _ hx => hvalid hx.1)]
    positivity

theorem badPrimeModulusEvent_probability_bounded {Ω : Type*} [Fintype Ω]
    (w : FiniteProbabilityWeights Ω) (S : Finset ℕ) (A : ℕ → ℕ) (Qs B : ℕ)
    (bad : ℕ → ℕ → Ω → Prop) {η : ℝ} (hη : 0 ≤ η)
    (hjoint : ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
      (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p) →
      (∏ p ∈ T, p ^ a p) ≤ B →
      w.eventProbability (fun x => ∀ p ∈ T, bad p (a p) x) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 + η)
    {d : ℕ} (hd : 0 < d) (hdB : d ≤ B) :
    w.eventProbability (badPrimeModulusEvent S A Qs bad d) ≤ 1 / (d : ℝ) ^ 10 + η := by
  by_cases hvalid : ∀ p ∈ d.primeFactors, p ∈ S ∧ 0 < d.factorization p ∧
      d.factorization p ≤ A p ∧ Qs ≤ p ^ d.factorization p
  · have hprod := Nat.prod_primeFactors_pow_factorization hd.ne'
    have h := hjoint d.primeFactors (fun p hp => (hvalid p hp).1) d.factorization
      (fun p hp => (hvalid p hp).2) (hprod ▸ hdB)
    rw [← hprod] at h
    exact (w.eventProbability_mono _ _ (fun _ hx => hx.2)).trans h
  · rw [w.eventProbability_false _ (fun _ hx => hvalid hx.1)]
    positivity

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem independent_badPrime_joint_probability
    (S : Finset ℕ) {Ω : S → Type*} [∀ p, Fintype (Ω p)]
    (w : ∀ p, FiniteProbabilityWeights (Ω p))
    (localBad : ∀ p, ℕ → Ω p → Prop)
    (bad : ℕ → ℕ → (∀ p, Ω p) → Prop)
    (hlocal : ∀ (p : S) a x, bad p a x ↔ localBad p a (x p))
    (T : Finset ℕ) (hTS : T ⊆ S) (a : ℕ → ℕ)
    (hprob : ∀ (p : S), p.val ∈ T →
      (w p).eventProbability (localBad p (a p)) ≤ 1 / ((p.val ^ a p : ℕ) : ℝ) ^ 10) :
    (FiniteProbabilityWeights.pi w).eventProbability
      (fun x => ∀ p ∈ T, bad p (a p) x) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 := by
  classical
  have hprod := FiniteProbabilityWeights.eventProbability_pi w
    (fun p y => p.val ∈ T → localBad p (a p) y)
  have hmono := (FiniteProbabilityWeights.pi w).eventProbability_mono
    (fun x => ∀ p ∈ T, bad p (a p) x)
    (fun x => ∀ p : S, p.val ∈ T → localBad p (a p) (x p))
    (fun x hx p hp => (hlocal p (a p) x).mp (hx p hp))
  rw [hprod] at hmono
  calc
    _ ≤ ∏ p : S, (w p).eventProbability
        (fun y => p.val ∈ T → localBad p (a p) y) := hmono
    _ ≤ ∏ p : S, if p.val ∈ T then 1 / ((p.val ^ a p : ℕ) : ℝ) ^ 10 else 1 := by
      apply Finset.prod_le_prod₀
      · intro p _
        exact (w p).eventProbability_nonneg _
      · intro p _
        by_cases hp : p.val ∈ T
        · simpa only [hp, true_implies, ite_true] using hprob p hp
        · simp only [hp, false_implies, ite_false, FiniteProbabilityWeights.eventProbability,
            ite_true, FiniteProbabilityWeights.mean_const, le_refl]
    _ = ∏ p ∈ S, if p ∈ T then 1 / ((p ^ a p : ℕ) : ℝ) ^ 10 else 1 :=
      Finset.prod_coe_sort S (fun p => if p ∈ T then 1 / ((p ^ a p : ℕ) : ℝ) ^ 10 else 1)
    _ = ∏ p ∈ T, 1 / ((p ^ a p : ℕ) : ℝ) ^ 10 := by
      rw [← Finset.prod_subset hTS (fun p _ hp => ite_eq_right hp)]
      exact Finset.prod_congr rfl (fun p hp => ite_eq_left hp)
    _ = _ := by
      simp only [one_div, ← Finset.prod_inv_distrib, ← Finset.prod_pow, Nat.cast_prod]

theorem independent_badPrimeModulusEvent_probability
    (S : Finset ℕ) {Ω : S → Type*} [∀ p, Fintype (Ω p)]
    (w : ∀ p, FiniteProbabilityWeights (Ω p))
    (localBad : ∀ p, ℕ → Ω p → Prop)
    (bad : ℕ → ℕ → (∀ p, Ω p) → Prop)
    (hlocal : ∀ (p : S) a x, bad p a x ↔ localBad p a (x p))
    (A : ℕ → ℕ) (Qs : ℕ)
    (hprob : ∀ (p : S) a, 0 < a → a ≤ A p → Qs ≤ p.val ^ a →
      (w p).eventProbability (localBad p a) ≤ 1 / ((p.val ^ a : ℕ) : ℝ) ^ 10)
    {d : ℕ} (hd : 0 < d) :
    (FiniteProbabilityWeights.pi w).eventProbability
      (badPrimeModulusEvent S A Qs bad d) ≤ 1 / (d : ℝ) ^ 10 := by
  have h := badPrimeModulusEvent_probability (FiniteProbabilityWeights.pi w) S A Qs bad
    (η := 0) le_rfl (fun T hTS a ha => ?_) hd
  · simpa only [add_zero] using h
  · simpa only [add_zero] using independent_badPrime_joint_probability S w localBad bad hlocal T hTS a
      (fun p hp => hprob p (a p) (ha p hp).1 (ha p hp).2.1 (ha p hp).2.2)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem largestBadPrimeProduct_probability {Ω : Type*} [Fintype Ω]
    (w : FiniteProbabilityWeights Ω) (S : Finset ℕ) (A : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) {Qs Q R : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs) (hQ : 1 ≤ Q) (hR : 0 < R)
    (hdepth : ∀ p ∈ S, p ^ A p ≤ Q) {η : ℝ} (hη : 0 ≤ η)
    (hjoint : ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
      (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p) →
      w.eventProbability (fun x => ∀ p ∈ T, bad p (a p) x) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 + η) :
    w.eventProbability (fun x => smallPrimePowerCorrection Qs * R <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  let f := fun x p => if Qs ≤ p ^ largestTestedBadDepth A bad p x then
    p ^ largestTestedBadDepth A bad p x else 1
  let E := badPrimeModulusEvent S A Qs bad
  have hfactor (x p) (hp : p ∈ S) : f x p ≤ Q := by
    dsimp only [f]
    split_ifs
    · exact (Nat.pow_le_pow_right (hprime p hp).pos (largestTestedBadDepth_le A bad p x)).trans
        (hdepth p hp)
    · exact hQ
  have hsingle (x p) (hp : p ∈ S) (_hlarge : R < f x p) : E (f x p) x := by
    simpa only [Finset.prod_singleton] using
      largestBadPrime_subproduct_modulus_event S {p} A bad x hQs hprime
        (Finset.singleton_subset_iff.mpr hp)
  have hcomposite (x T) (hTS : T ⊆ S) (_hlo : R < ∏ p ∈ T, f x p)
      (_hhi : (∏ p ∈ T, f x p) ≤ R ^ 2) : E (∏ p ∈ T, f x p) x :=
    largestBadPrime_subproduct_modulus_event S T A bad x hQs hprime hTS
  have hprob (d : ℕ) (hd : R < d) : w.eventProbability (E d) ≤ 1 / (d : ℝ) ^ 10 + η :=
    badPrimeModulusEvent_probability w S A Qs bad hη hjoint (hR.trans hd)
  have hwitness := finite_product_witness_probability w S f E E hR hfactor hsingle hcomposite hη
    (fun _ hd => hprob _ (Finset.mem_Ioc.mp hd).1)
    (fun _ hd => hprob _ (Finset.mem_Ioc.mp hd).1)
  apply (w.eventProbability_mono _ _ ?_).trans hwitness
  intro x hx
  have hcorrection := prime_power_small_correction S (fun p => largestTestedBadDepth A bad p x) hprime hQs
  change R < ∏ p ∈ S, f x p
  by_contra h
  have hle : (∏ p ∈ S, f x p) ≤ R := Nat.le_of_not_gt h
  have hupper := hcorrection.trans (Nat.mul_le_mul_left (smallPrimePowerCorrection Qs) hle)
  exact (Nat.not_lt_of_ge hupper) hx

theorem largestBadPrimeProduct_probability_exact {Ω : Type*} [Fintype Ω]
    (w : FiniteProbabilityWeights Ω) (S : Finset ℕ) (A : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) {Qs Q R : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs) (hQ : 1 ≤ Q) (hR : 0 < R)
    (hdepth : ∀ p ∈ S, p ^ A p ≤ Q)
    (hjoint : ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
      (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p) →
      w.eventProbability (fun x => ∀ p ∈ T, bad p (a p) x) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10) :
    w.eventProbability (fun x => smallPrimePowerCorrection Qs * R <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x) ≤ 2 / (9 * (R : ℝ) ^ 9) := by
  simpa only [add_zero, mul_zero] using
    largestBadPrimeProduct_probability w S A bad hprime hQs hQ hR hdepth
      (η := 0) le_rfl (by intro T hT a ha; simpa only [add_zero] using hjoint T hT a ha)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

def primeArrayBad (S : Finset ℕ) {Ω : S → Type*}
    (localBad : ∀ p, ℕ → Ω p → Prop) (p a : ℕ) (x : ∀ p, Ω p) : Prop :=
  ∃ hp : p ∈ S, localBad ⟨p, hp⟩ a (x ⟨p, hp⟩)

theorem primeArrayBad_iff (S : Finset ℕ) {Ω : S → Type*}
    (localBad : ∀ p, ℕ → Ω p → Prop) (p : S) (a : ℕ) (x : ∀ p, Ω p) :
    primeArrayBad S localBad p a x ↔ localBad p a (x p) := by
  constructor
  · rintro ⟨hp, hbad⟩
    exact hbad
  · intro hbad
    exact ⟨p.property, hbad⟩

theorem independent_largestBadPrimeProduct_probability
    (S : Finset ℕ) {Ω : S → Type*} [∀ p, Fintype (Ω p)]
    (w : ∀ p, FiniteProbabilityWeights (Ω p))
    (localBad : ∀ p, ℕ → Ω p → Prop) (A : ℕ → ℕ) {Qs Q R : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs) (hQ : 1 ≤ Q) (hR : 0 < R)
    (hdepth : ∀ p ∈ S, p ^ A p ≤ Q)
    (hprob : ∀ (p : S) a, 0 < a → a ≤ A p → Qs ≤ p.val ^ a →
      (w p).eventProbability (localBad p a) ≤ 1 / ((p.val ^ a : ℕ) : ℝ) ^ 10) :
    (FiniteProbabilityWeights.pi w).eventProbability (fun x => smallPrimePowerCorrection Qs * R <
      ∏ p ∈ S, p ^ largestTestedBadDepth A (primeArrayBad S localBad) p x) ≤
        2 / (9 * (R : ℝ) ^ 9) := by
  apply largestBadPrimeProduct_probability_exact (FiniteProbabilityWeights.pi w) S A
    (primeArrayBad S localBad) hprime hQs hQ hR hdepth
  intro T hTS a ha
  exact independent_badPrime_joint_probability S w localBad (primeArrayBad S localBad)
    (primeArrayBad_iff S localBad) T hTS a
    (fun p hp => hprob p (a p) (ha p hp).1 (ha p hp).2.1 (ha p hp).2.2)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem largestBadPrimeProduct_probability_bounded {Ω : Type*} [Fintype Ω]
    (w : FiniteProbabilityWeights Ω) (S : Finset ℕ) (A : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) {Qs Q R : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs) (hQ : 1 ≤ Q) (hR : 0 < R)
    (hdepth : ∀ p ∈ S, p ^ A p ≤ Q) {η : ℝ} (hη : 0 ≤ η)
    (hjoint : ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
      (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p) →
      (∏ p ∈ T, p ^ a p) ≤ max Q (R ^ 2) →
      w.eventProbability (fun x => ∀ p ∈ T, bad p (a p) x) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 + η) :
    w.eventProbability (fun x => smallPrimePowerCorrection Qs * R <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  let f := fun x p => if Qs ≤ p ^ largestTestedBadDepth A bad p x then
    p ^ largestTestedBadDepth A bad p x else 1
  let E := badPrimeModulusEvent S A Qs bad
  have hfactor (x p) (hp : p ∈ S) : f x p ≤ Q := by
    dsimp only [f]
    split_ifs
    · exact (Nat.pow_le_pow_right (hprime p hp).pos (largestTestedBadDepth_le A bad p x)).trans
        (hdepth p hp)
    · exact hQ
  have hsingle (x p) (hp : p ∈ S) (_hlarge : R < f x p) : E (f x p) x := by
    simpa only [Finset.prod_singleton] using
      largestBadPrime_subproduct_modulus_event S {p} A bad x hQs hprime
        (Finset.singleton_subset_iff.mpr hp)
  have hcomposite (x T) (hTS : T ⊆ S) (_hlo : R < ∏ p ∈ T, f x p)
      (_hhi : (∏ p ∈ T, f x p) ≤ R ^ 2) : E (∏ p ∈ T, f x p) x :=
    largestBadPrime_subproduct_modulus_event S T A bad x hQs hprime hTS
  have hprob (d : ℕ) (hd : R < d) (hdB : d ≤ max Q (R ^ 2)) : w.eventProbability (E d) ≤ 1 / (d : ℝ) ^ 10 + η :=
    badPrimeModulusEvent_probability_bounded w S A Qs (max Q (R ^ 2)) bad hη hjoint (hR.trans hd) hdB
  have hwitness := finite_product_witness_probability w S f E E hR hfactor hsingle hcomposite hη
    (fun _ hd => hprob _ (Finset.mem_Ioc.mp hd).1
      ((Finset.mem_Ioc.mp hd).2.trans (le_max_left _ _)))
    (fun _ hd => hprob _ (Finset.mem_Ioc.mp hd).1
      ((Finset.mem_Ioc.mp hd).2.trans (le_max_right _ _)))
  apply (w.eventProbability_mono _ _ ?_).trans hwitness
  intro x hx
  have hcorrection := prime_power_small_correction S (fun p => largestTestedBadDepth A bad p x) hprime hQs
  change R < ∏ p ∈ S, f x p
  by_contra h
  have hle : (∏ p ∈ S, f x p) ≤ R := Nat.le_of_not_gt h
  have hupper := hcorrection.trans (Nat.mul_le_mul_left (smallPrimePowerCorrection Qs) hle)
  exact (Nat.not_lt_of_ge hupper) hx

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_early_badPrime_radius {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ∀ Q : ℕ, 1 ≤ Q →
      0 < δ / (2 * ((Q : ℝ) + (R : ℝ) ^ 2)) ∧
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) *
        (δ / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))) ≤ δ := by
  obtain ⟨R, hR⟩ := exists_nat_gt (max 1 (4 / (9 * δ)))
  have hR1 : (1 : ℝ) < R := (le_max_left _ _).trans_lt hR
  have hR0 : (0 : ℝ) < R := lt_trans zero_lt_one hR1
  have hRp : (R : ℝ) ≤ (R : ℝ) ^ 9 := by
    calc
      _ = (R : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hR1.le (by omega)
  have hbound : 4 ≤ 9 * δ * (R : ℝ) := by
    have hb := (le_max_right _ _).trans_lt hR
    have hh := (div_lt_iff₀ (by positivity : 0 < 9 * δ)).mp hb
    nlinarith
  have htail : 2 / (9 * (R : ℝ) ^ 9) ≤ δ / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 9 * (R : ℝ) ^ 9)).mpr
    have := mul_le_mul_of_nonneg_left hRp (by positivity : 0 ≤ 9 * δ)
    nlinarith
  refine ⟨R, by exact_mod_cast hR0, ?_⟩
  intro Q hQ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hden : 0 < (Q : ℝ) + (R : ℝ) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  have heq : ((Q : ℝ) + (R : ℝ) ^ 2) *
      (δ / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))) = δ / 2 := by
    field_simp
  rw [heq]
  linarith

theorem exists_early_badPrimeProduct_cutoff (Qs : ℕ) (hQs : 2 ≤ Qs)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (Ω : Type*) [Fintype Ω]
      (w : FiniteProbabilityWeights Ω) (S : Finset ℕ) (A : ℕ → ℕ)
      (bad : ℕ → ℕ → Ω → Prop) (Q : ℕ),
      (∀ p ∈ S, p.Prime) → 1 ≤ Q → (∀ p ∈ S, p ^ A p ≤ Q) →
      (∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
        (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p) →
        (∏ p ∈ T, p ^ a p) ≤ max Q (R ^ 2) →
        w.eventProbability (fun x => ∀ p ∈ T, bad p (a p) x) ≤
          1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 +
            δ / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))) →
      w.eventProbability (fun x => smallPrimePowerCorrection Qs * R <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x) ≤ δ := by
  obtain ⟨R, hR, hbound⟩ := exists_early_badPrime_radius hδ
  refine ⟨R, hR, ?_⟩
  intro Ω _ w S A bad Q hprime hQ hdepth hjoint
  exact (largestBadPrimeProduct_probability_bounded w S A bad hprime hQs hQ hR hdepth
    (hbound Q hQ).1.le hjoint).trans (hbound Q hQ).2

end Erdos3

end

section

namespace Erdos3

noncomputable def quantitativeBadPrimeRadius (E : ℝ) : ℕ := ⌈4 * Real.exp E⌉₊ + 1

theorem quantitativeBadPrimeRadius_bounds {E : ℝ} (hE : 0 ≤ E) :
    0 < quantitativeBadPrimeRadius E ∧
      (quantitativeBadPrimeRadius E : ℝ) ≤ Real.exp (E + 3) ∧
      2 / (9 * (quantitativeBadPrimeRadius E : ℝ) ^ 9) ≤ Real.exp (-E) / 2 := by
  let R := quantitativeBadPrimeRadius E
  have hR : 0 < R := Nat.succ_pos _
  have hexp : 1 ≤ Real.exp E := Real.one_le_exp hE
  have hlo : 4 * Real.exp E ≤ (R : ℝ) := by
    have hc := Nat.le_ceil (4 * Real.exp E)
    dsimp [R, quantitativeBadPrimeRadius]
    push_cast
    linarith
  have hhi : (R : ℝ) ≤ 4 * Real.exp E + 2 := by
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Real.exp E)
    dsimp [R, quantitativeBadPrimeRadius]
    push_cast
    linarith
  have hexp3 : (6 : ℝ) ≤ Real.exp 3 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h2 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    have h3 : (8 : ℝ) ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by nlinarith
    have he : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [he]
    linarith
  have hbudget : (R : ℝ) ≤ Real.exp (E + 3) := by
    rw [Real.exp_add]
    have := mul_le_mul_of_nonneg_left hexp3 (Real.exp_pos E).le
    nlinarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRp : (R : ℝ) ≤ (R : ℝ) ^ 9 := by
    calc
      _ = (R : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hR1 (by omega)
  have hprod : 4 ≤ Real.exp (-E) * (R : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (-E)).le
    have he : Real.exp (-E) * Real.exp E = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have htail : 2 / (9 * (R : ℝ) ^ 9) ≤ Real.exp (-E) / 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 9 * (R : ℝ) ^ 9)).mpr
    have hh := mul_le_mul_of_nonneg_left hRp (Real.exp_pos (-E)).le
    nlinarith
  exact ⟨hR, hbudget, htail⟩

theorem quantitativeBadPrimeRadius_error {E : ℝ} (hE : 0 ≤ E) (Q : ℕ) (hQ : 1 ≤ Q) :
    let R := quantitativeBadPrimeRadius E
    0 < Real.exp (-E) / (2 * ((Q : ℝ) + (R : ℝ) ^ 2)) ∧
    2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) *
      (Real.exp (-E) / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))) ≤ Real.exp (-E) := by
  dsimp only
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hden : 0 < (Q : ℝ) + (quantitativeBadPrimeRadius E : ℝ) ^ 2 := by positivity
  refine ⟨by positivity, ?_⟩
  have heq : ((Q : ℝ) + (quantitativeBadPrimeRadius E : ℝ) ^ 2) *
      (Real.exp (-E) / (2 * ((Q : ℝ) + (quantitativeBadPrimeRadius E : ℝ) ^ 2))) =
      Real.exp (-E) / 2 := by field_simp
  rw [heq]
  linarith [(quantitativeBadPrimeRadius_bounds hE).2.2]

theorem quantitativeBadPrimeRadius_witness_budget {E V : ℝ}
    (hE : 0 ≤ E) (hV : 0 ≤ V) (Q : ℕ) (hQ : (Q : ℝ) ≤ Real.exp V) :
    let R := quantitativeBadPrimeRadius E
    (max Q (R ^ 2) : ℕ) ≤ Real.exp (V + 2 * E + 6) ∧
    1 / (Real.exp (-E) / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))) ≤
      Real.exp (V + 3 * E + 8) := by
  dsimp only
  let R := quantitativeBadPrimeRadius E
  have hR := (quantitativeBadPrimeRadius_bounds hE).2.1
  have hR2 : (R : ℝ) ^ 2 ≤ Real.exp (2 * E + 6) := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ R) hR 2
    have he : (Real.exp (E + 3)) ^ 2 = Real.exp (2 * E + 6) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    exact hh.trans_eq he
  have hQbig : (Q : ℝ) ≤ Real.exp (V + 2 * E + 6) :=
    hQ.trans (Real.exp_le_exp.mpr (by linarith))
  have hRbig : (R : ℝ) ^ 2 ≤ Real.exp (V + 2 * E + 6) :=
    hR2.trans (Real.exp_le_exp.mpr (by linarith))
  constructor
  · rw [Nat.cast_max, Nat.cast_pow]
    exact max_le hQbig hRbig
  · have hne : Real.exp (-E) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hrec : 1 / (Real.exp (-E) / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))) =
        2 * ((Q : ℝ) + (R : ℝ) ^ 2) * Real.exp E := by
      rw [one_div_div, Real.exp_neg, div_inv_eq_mul]
    rw [hrec]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      rw [he]
      nlinarith
    calc
      _ ≤ 4 * Real.exp (V + 2 * E + 6) * Real.exp E := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos E).le
        linarith
      _ ≤ Real.exp 2 * Real.exp (V + 2 * E + 6) * Real.exp E := by
        gcongr
      _ = Real.exp (V + 3 * E + 8) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

end Erdos3

end

section

namespace Erdos3

open scoped Classical

noncomputable def selectedResidueTiltedFiniteLaw {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) :
    FiniteProbabilityWeights (rectangularWeightIndices 0 V 1) :=
  (selectedResidueFiniteLaw modulus G V hV hZ).reweightPositive (fun x => D x.val)
    (fun x => hD0 x.val) (by rw [selectedResidueFiniteLaw_densityMass]; exact hD)

theorem selectedResidueTiltedFiniteLaw_mean {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) (f : (K × I → ℤ) → ℝ) :
    (selectedResidueTiltedFiniteLaw modulus G V hV hZ D hD0 hD).mean (fun x => f x.val) =
      ∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal * f x := by
  rw [selectedResidueTiltedFiniteLaw, FiniteProbabilityWeights.reweightPositive_mean,
    selectedResidueFiniteLaw_densityMass,
    selectedResidueFiniteLaw_mean modulus G V hV hZ (fun x => D x * f x),
    selectedResidueDensityPMF_mean]

theorem selectedResidue_fiber_excess_le {K I Y : Type*} [Fintype K] [Fintype I] [Fintype Y]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D) (F : (K × I → ℤ) → Y)
    {C ε : ℝ}
    (he : ∀ S : Finset Y,
      (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal * (if F x ∈ S then 1 else 0)) ≤
        C * (∑' x, (selectedResidueSmoothPMF modulus G V hV hZ x).toReal * (if F x ∈ S then 1 else 0)) + ε) :
    ((selectedResidueFiniteLaw modulus G V hV hZ).fiberLaw (fun x => F x.val)).excessMass
      ((selectedResidueTiltedFiniteLaw modulus G V hV hZ D hD0 hD).fiberLaw (fun x => F x.val)) C ≤ ε := by
  apply FiniteProbabilityWeights.excessMass_le_of_mass_le
  intro S
  rw [FiniteProbabilityWeights.fiberLaw_mass_indicator, FiniteProbabilityWeights.fiberLaw_mass_indicator,
    selectedResidueTiltedFiniteLaw_mean modulus G V hV hZ D hD0 hD (fun x => if F x ∈ S then 1 else 0),
    selectedResidueFiniteLaw_mean modulus G V hV hZ (fun x => if F x ∈ S then 1 else 0)]
  exact he S

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)

theorem selectedResidueTiltedFiniteLaw_event (E : (K × I → ℤ) → Prop) :
    (selectedResidueTiltedFiniteLaw modulus G V hV hZ D hD0 hD).eventProbability
      (fun x => E x.val) =
      ∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
        (if E x then 1 else 0) := by
  exact selectedResidueTiltedFiniteLaw_mean modulus G V hV hZ D hD0 hD
    (fun x => if E x then 1 else 0)

theorem selectedResidueDensityPMF_badPrimeProduct_probability
    (S : Finset ℕ) (A : ℕ → ℕ) (bad : ℕ → ℕ → (K × I → ℤ) → Prop)
    {Qs Q R : ℕ} (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs)
    (hQ : 1 ≤ Q) (hR : 0 < R) (hdepth : ∀ p ∈ S, p ^ A p ≤ Q)
    {η : ℝ} (hη : 0 ≤ η)
    (hjoint : ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
      (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p) →
      (∏ p ∈ T, p ^ a p) ≤ max Q (R ^ 2) →
      (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
        (if ∀ p ∈ T, bad p (a p) x then 1 else 0)) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 + η) :
    (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
      (if smallPrimePowerCorrection Qs * R <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x then 1 else 0)) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  have h := largestBadPrimeProduct_probability_bounded
    (selectedResidueTiltedFiniteLaw modulus G V hV hZ D hD0 hD) S A
    (fun p a x => bad p a x.val) hprime hQs hQ hR hdepth hη
    (fun T hT a ha hbound => by
      rw [selectedResidueTiltedFiniteLaw_event modulus G V hV hZ D hD0 hD
        (fun x => ∀ p ∈ T, bad p (a p) x)]
      convert hjoint T hT a ha hbound using 1
      apply tsum_congr
      intro x
      by_cases hx : ∀ p ∈ T, bad p (a p) x <;> simp [hx])
  change (selectedResidueTiltedFiniteLaw modulus G V hV hZ D hD0 hD).eventProbability
    (fun x => smallPrimePowerCorrection Qs * R <
      ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x.val) ≤ _ at h
  rw [selectedResidueTiltedFiniteLaw_event modulus G V hV hZ D hD0 hD
    (fun x => smallPrimePowerCorrection Qs * R <
      ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x)] at h
  convert h using 1
  apply tsum_congr
  intro x
  by_cases hx : smallPrimePowerCorrection Qs * R <
    ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x <;> simp [hx]

theorem exists_early_selectedResidueDensityPMF_badPrimeProduct_cutoff
    (Qs : ℕ) (hQs : 2 ≤ Qs) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (K I : Type*) [Fintype K] [Fintype I]
      (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
      (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
      (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
      (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
      (hD : 0 < selectedResidueDensityMass modulus G V D)
      (S : Finset ℕ) (A : ℕ → ℕ) (bad : ℕ → ℕ → (K × I → ℤ) → Prop) (Q : ℕ),
      (∀ p ∈ S, p.Prime) → 1 ≤ Q → (∀ p ∈ S, p ^ A p ≤ Q) →
      (∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
        (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p) →
        (∏ p ∈ T, p ^ a p) ≤ max Q (R ^ 2) →
        (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
          (if ∀ p ∈ T, bad p (a p) x then 1 else 0)) ≤
          1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 +
            δ / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))) →
      (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
        (if smallPrimePowerCorrection Qs * R <
          ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x then 1 else 0)) ≤ δ := by
  obtain ⟨R, hR, hbound⟩ := exists_early_badPrime_radius hδ
  refine ⟨R, hR, ?_⟩
  intro K I _ _ modulus G V hV hZ D hD0 hD S A bad Q hprime hQ hdepth hjoint
  exact (selectedResidueDensityPMF_badPrimeProduct_probability modulus G V hV hZ D hD0 hD
    S A bad hprime hQs hQ hR hdepth (hbound Q hQ).1.le hjoint).trans (hbound Q hQ).2

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

def prescribedDeepBad {Ω : Type*} (b : ℕ → ℕ)
    (bad : ℕ → ℕ → Ω → Prop) (p a : ℕ) (x : Ω) : Prop := b p < a ∧ bad p a x

theorem largestTestedBadDepth_le_prescribed_max {Ω : Type*}
    (A b : ℕ → ℕ) (bad : ℕ → ℕ → Ω → Prop) (p : ℕ) (x : Ω) :
    largestTestedBadDepth A bad p x ≤
      max (b p) (largestTestedBadDepth A (prescribedDeepBad b bad) p x) := by
  apply Finset.sup_le
  intro a ha
  obtain ⟨ha, hbad⟩ := Finset.mem_filter.mp ha
  by_cases h : b p < a
  · exact (Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨ha, h, hbad⟩)).trans
      (le_max_right _ _)
  · exact (Nat.le_of_not_gt h).trans (le_max_left _ _)

theorem largestBadPrimeProduct_le_prescribed {Ω : Type*}
    (S : Finset ℕ) (A b : ℕ → ℕ) (bad : ℕ → ℕ → Ω → Prop)
    (hprime : ∀ p ∈ S, p.Prime) (x : Ω) :
    (∏ p ∈ S, p ^ largestTestedBadDepth A bad p x) ≤
      (∏ p ∈ S, p ^ b p) *
        ∏ p ∈ S, p ^ largestTestedBadDepth A (prescribedDeepBad b bad) p x := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  rw [← pow_add]
  exact Nat.pow_le_pow_right (hprime p hp).pos
    ((largestTestedBadDepth_le_prescribed_max A b bad p x).trans (by omega))

theorem selectedResidueDensityPMF_prescribed_badPrimeProduct
    {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (S : Finset ℕ) (A b : ℕ → ℕ) (bad : ℕ → ℕ → (K × I → ℤ) → Prop)
    {Qs Q R : ℕ} (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs)
    (hQ : 1 ≤ Q) (hR : 0 < R) (hdepth : ∀ p ∈ S, p ^ A p ≤ Q)
    {η : ℝ} (hη : 0 ≤ η)
    (hjoint : ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
      (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p ∧ b p < a p) →
      (∏ p ∈ T, p ^ a p) ≤ max Q (R ^ 2) →
      (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
        (if ∀ p ∈ T, bad p (a p) x then 1 else 0)) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 + η) :
    (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
      (if (∏ p ∈ S, p ^ b p) * (smallPrimePowerCorrection Qs * R) <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x then 1 else 0)) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  let w := selectedResidueTiltedFiniteLaw modulus G V hV hZ D hD0 hD
  have ht := selectedResidueDensityPMF_badPrimeProduct_probability modulus G V hV hZ D hD0 hD
    S A (prescribedDeepBad b bad) hprime hQs hQ hR hdepth hη
    (fun T hT a ha hbound => by
      by_cases hb : ∀ p ∈ T, b p < a p
      · have hh := hjoint T hT a (fun p hp => ⟨(ha p hp).1, (ha p hp).2.1,
          (ha p hp).2.2, hb p hp⟩) hbound
        convert hh using 1
        apply tsum_congr
        intro x
        have he : (∀ p ∈ T, prescribedDeepBad b bad p (a p) x) ↔
            ∀ p ∈ T, bad p (a p) x := by
          simp only [prescribedDeepBad]
          exact ⟨fun h p hp => (h p hp).2, fun h p hp => ⟨hb p hp, h p hp⟩⟩
        simp only [he]
      · have he (x : K × I → ℤ) : ¬ ∀ p ∈ T, prescribedDeepBad b bad p (a p) x :=
          fun h => hb (fun p hp => (h p hp).1)
        simp only [he, ite_false, mul_zero, tsum_zero]
        positivity)
  have hmono := w.eventProbability_mono
    (fun x => (∏ p ∈ S, p ^ b p) * (smallPrimePowerCorrection Qs * R) <
      ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x.val)
    (fun x => smallPrimePowerCorrection Qs * R <
      ∏ p ∈ S, p ^ largestTestedBadDepth A (prescribedDeepBad b bad) p x.val)
    (fun x hx => by
      by_contra h
      have hh := Nat.mul_le_mul_left (∏ p ∈ S, p ^ b p) (Nat.le_of_not_gt h)
      exact (not_lt_of_ge ((largestBadPrimeProduct_le_prescribed S A b bad hprime x.val).trans hh)) hx)
  dsimp only [w] at hmono
  rw [selectedResidueTiltedFiniteLaw_event modulus G V hV hZ D hD0 hD
    (fun x => (∏ p ∈ S, p ^ b p) * (smallPrimePowerCorrection Qs * R) <
      ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x),
    selectedResidueTiltedFiniteLaw_event modulus G V hV hZ D hD0 hD
    (fun x => smallPrimePowerCorrection Qs * R <
      ∏ p ∈ S, p ^ largestTestedBadDepth A (prescribedDeepBad b bad) p x)] at hmono
  refine le_trans ?_ ht
  convert hmono using 1 <;> first | rfl | (apply tsum_congr; intro x; split_ifs <;> rfl)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem selected_factorization_product_dvd (S : Finset ℕ) (n : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  have he : (∏ p ∈ S ∩ n.factorization.support, p ^ n.factorization p) =
      ∏ p ∈ S, p ^ n.factorization p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnot
    have hzero : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      exact fun hs => hnot (Finset.mem_inter.mpr ⟨hp, hs⟩)
    simp [hzero]
  rw [← he]
  exact (Finset.prod_dvd_prod_of_subset (S ∩ n.factorization.support)
    n.factorization.support (fun p => p ^ n.factorization p) Finset.inter_subset_right).trans
      (dvd_of_eq (Nat.prod_factorization_pow_eq_self hn))

theorem selected_double_factorization_product_dvd (S : Finset ℕ) (n : ℕ) :
    (∏ p ∈ S, p ^ (2 * n.factorization p)) ∣ n ^ 2 := by
  simp_rw [Nat.mul_comm 2, pow_mul]
  rw [Finset.prod_pow]
  exact pow_dvd_pow_of_dvd (selected_factorization_product_dvd S n) 2

theorem selected_double_factorization_product_le (S : Finset ℕ) {n : ℕ}
    (hn : 0 < n) :
    (∏ p ∈ S, p ^ (2 * n.factorization p)) ≤ n ^ 2 :=
  Nat.le_of_dvd (pow_pos hn 2) (selected_double_factorization_product_dvd S n)

theorem largestBadPrimeProduct_le_stride_sq {Ω : Type*}
    (S : Finset ℕ) (A : ℕ → ℕ) (bad : ℕ → ℕ → Ω → Prop)
    (hprime : ∀ p ∈ S, p.Prime) {stride : ℕ} (hstride : 0 < stride) (x : Ω) :
    (∏ p ∈ S, p ^ largestTestedBadDepth A bad p x) ≤
      stride ^ 2 * ∏ p ∈ S, p ^ largestTestedBadDepth A
        (prescribedDeepBad (fun p => 2 * stride.factorization p) bad) p x := by
  exact (largestBadPrimeProduct_le_prescribed S A
    (fun p => 2 * stride.factorization p) bad hprime x).trans
      (Nat.mul_le_mul_right _ (selected_double_factorization_product_le S hstride))

theorem crtPolynomialCharge_le_of_deep_bad_product {Ω : Type*}
    (S : Finset ℕ) (A e : ℕ → ℕ) (bad : ℕ → ℕ → Ω → Prop)
    (hprime : ∀ p ∈ S, p.Prime) {stride : ℕ} (hstride : 0 < stride)
    (x : Ω) (s : ℕ) {C : ℝ} (hC : 0 ≤ C) {R : ℕ}
    (hdeep : (∏ p ∈ S, p ^ largestTestedBadDepth A
      (prescribedDeepBad (fun p => 2 * stride.factorization p) bad) p x) ≤ R) :
    crtPolynomialCharge (fun p : S => p.val)
      (fun p => largestTestedBadDepth A bad p.val x) (fun p => e p.val) s C ≤
      (((stride ^ 2 * R) * ∏ p : S, p.val ^ e p.val : ℕ) : ℝ) ^
        (modularRankDecayExponent s C * modularRankChargeFactor s) := by
  apply crtPolynomialCharge_le_of_bad_product _ _ _ s hC
  rw [← Finset.prod_subtype S (fun _ => Iff.rfl)
    (fun p : ℕ => p ^ largestTestedBadDepth A bad p x)]
  exact (largestBadPrimeProduct_le_stride_sq S A bad hprime hstride x).trans
      (Nat.mul_le_mul_left (stride ^ 2) hdeep)

theorem column_stride_factorization_le_product {X : Type*} [Fintype X]
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x) (x : X) (p : ℕ) :
    (stride x).factorization p ≤ (∏ x, stride x).factorization p := by
  have hprod : (∏ x, stride x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun x _ => (hstride x).ne')
  exact (Nat.factorization_le_iff_dvd (hstride x).ne' hprod).mpr
    (Finset.dvd_prod_of_mem stride (Finset.mem_univ x)) p

theorem column_stride_depth_lt_of_product_stride {X : Type*} [Fintype X]
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x) {p a : ℕ}
    (ha : 2 * (∏ x, stride x).factorization p < a) (x : X) :
    2 * (stride x).factorization p < a :=
  (Nat.mul_le_mul_left 2 (column_stride_factorization_le_product stride hstride x p)).trans_lt ha

theorem column_stride_depth_le_of_product_stride {X : Type*} [Fintype X]
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x) {p a : ℕ}
    (ha : 2 * (∏ x, stride x).factorization p < a) (x : X) :
    2 * (stride x).factorization p ≤ a :=
  (column_stride_depth_lt_of_product_stride stride hstride ha x).le

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem selectedResidueDensityPMF_stride_badPrimeProduct
    {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (S : Finset ℕ) (A : ℕ → ℕ) (bad : ℕ → ℕ → (K × I → ℤ) → Prop)
    {stride Qs Q R : ℕ} (hstride : 0 < stride)
    (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs)
    (hQ : 1 ≤ Q) (hR : 0 < R) (hdepth : ∀ p ∈ S, p ^ A p ≤ Q)
    {η : ℝ} (hη : 0 ≤ η)
    (hjoint : ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
      (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p ∧
        2 * stride.factorization p < a p) →
      (∏ p ∈ T, p ^ a p) ≤ max Q (R ^ 2) →
      (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
        (if ∀ p ∈ T, bad p (a p) x then 1 else 0)) ≤
        1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 + η) :
    (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
      (if stride ^ 2 * (smallPrimePowerCorrection Qs * R) <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x then 1 else 0)) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  have hprescribed := selectedResidueDensityPMF_prescribed_badPrimeProduct
    modulus G V hV hZ D hD0 hD S A (fun p => 2 * stride.factorization p) bad
    hprime hQs hQ hR hdepth hη hjoint
  let w := selectedResidueTiltedFiniteLaw modulus G V hV hZ D hD0 hD
  have hmono := w.eventProbability_mono
    (fun x => stride ^ 2 * (smallPrimePowerCorrection Qs * R) <
      ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x.val)
    (fun x => (∏ p ∈ S, p ^ (2 * stride.factorization p)) *
      (smallPrimePowerCorrection Qs * R) <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x.val)
    (fun _ hx => (Nat.mul_le_mul_right _
      (selected_double_factorization_product_le S hstride)).trans_lt hx)
  dsimp only [w] at hmono
  rw [selectedResidueTiltedFiniteLaw_event modulus G V hV hZ D hD0 hD
    (fun x => stride ^ 2 * (smallPrimePowerCorrection Qs * R) <
      ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x),
    selectedResidueTiltedFiniteLaw_event modulus G V hV hZ D hD0 hD
    (fun x => (∏ p ∈ S, p ^ (2 * stride.factorization p)) *
      (smallPrimePowerCorrection Qs * R) <
        ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x)] at hmono
  refine le_trans ?_ hprescribed
  convert hmono using 1 <;> first | rfl | (apply tsum_congr; intro x; split_ifs <;> rfl)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RawSourceTolerance
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem coefficient_array_joint_comparison
    {D K Z α Y : Type*} [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    [Fintype α] [DecidableEq α] [MeasurableSpace Y]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (block d o)|) (hcup : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hcsum : ∀ d, (∑ b, |c d b|) ≤ Csum) (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) :
    ∀ η : D → ℝ, (∀ d, 0 < η d) →
      let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
      let r := fun d (_ : B d × Fin (h d)) =>
        scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
      let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
      let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
        (degree + 2) (booleanJetMassBudget (Fintype.card α) degree Csum +
          booleanJetMassBudget (Fintype.card α) degree Wsum)
      ∀ Kinv Hderiv : ℝ≥0,
      (∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
        (h d) (C d) 1 (κ d) ≤ Kinv) →
      (∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
        (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ Hderiv) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → (Kinv : ℝ) * (t * M) ≤ 1 / 2 → t * M ≤ 1 →
      ∀ μ : Measure (Z → ℝ), IsProbabilityMeasure μ → (∀ᵐ z ∂μ, ∀ j, |z j| ≤ 1) →
      ∀ P : (Z → ℝ) × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        let Q := 1 + 2 * (Kinv : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
          ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
        |(∫ p, φ (P (p.1, jointBooleanSampler h c sets p.2)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, coefficientArraySampler h c sets terms weight exponent
            coefficientIndex inputIndex t p.1 p.2)) ∂μ.prod (jointBooleanSource h)| ≤
          2 * (∑ d, η d) + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := by
  obtain ⟨sel, hsel⟩ := exists_joint_boolean_good_region c sets hsets h hh hcard block hblock
    c₀ hc₀ hclow ψ hψ hrange hzero hone
  intro η hη
  dsimp only
  intro Kinv Hderiv hK hH t ht ht1 hsmall hsecond μ hμ hbox P hP φ hφ hbound
  let : IsProbabilityMeasure μ := hμ
  obtain ⟨hκ, _, _, _, hmass, _, _⟩ := hsel η hη
  let tail := jointCoefficientTail h sets terms weight exponent coefficientIndex inputIndex
  let p := jointBooleanPerturbedPolynomial h c sets tail
  have hb := coefficientArraySampler_polynomial_bounds h c sets terms weight exponent
    coefficientIndex inputIndex hdegree htaildegree hcsum hwsum
  have hCp : 0 ≤ booleanJetMassBudget (Fintype.card α) degree Csum +
      booleanJetMassBudget (Fintype.card α) degree Wsum :=
    add_nonneg (booleanJetMassBudget_nonneg _ _ hCsum) (booleanJetMassBudget_nonneg _ _ hWsum)
  have hV : Measurable (fun y : (Z → ℝ) × (JointBlockParameter B h α → ℝ) =>
      coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t y.1 y.2) := by
    simp_rw [coefficientArraySampler_polynomial]
    exact (parameterPolynomialMap_joint_continuous _ _).measurable
  apply postprocessed_image_comparison_of_ae_fiber_bounds μ (jointBooleanSource h)
    (fun y => jointBooleanSampler h c sets y.2)
    (fun y => coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t y.1 y.2)
    ((jointBooleanSampler_contDiff h c sets).continuous.measurable.comp measurable_snd)
    hV ?_ P hP φ hφ hbound
  filter_upwards [hbox] with z hz
  intro f hf hfb
  rw [coefficientArraySampler_polynomial]
  exact jointBoolean_polynomial_comparison c sets block hblock (fun d => ⟨0, hh d⟩) sel hcard
    C hC hcup ψ hψ hrange hzero A T hLip hTransition
    _ (fun d _ => scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d)))
    _ (fun d => (hκ d).1) Kinv Hderiv hK hH p hb.1 hCp hb.2 z hz
    (jointBooleanPerturbedPolynomial_zero h c sets tail z) ht ht1 hsmall hsecond hmass f hf hfb

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem coefficient_array_fiber_comparison
    {D K Z α : Type*} [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z]
    [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : ∀ d, B d → ℝ) (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hclow : ∀ d o, c₀ d ≤ |c d (block d o)|) (hcup : ∀ d o, |c d (block d o)| ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hcsum : ∀ d, (∑ b, |c d b|) ≤ Csum) (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) :
    ∀ η : D → ℝ, (∀ d, 0 < η d) →
      let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
      let r := fun d (_ : B d × Fin (h d)) =>
        scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
      let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
      let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
        (degree + 2) (booleanJetMassBudget (Fintype.card α) degree Csum +
          booleanJetMassBudget (Fintype.card α) degree Wsum)
      ∀ Kinv Hderiv : ℝ≥0,
      (∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
        (h d) (C d) 1 (κ d) ≤ Kinv) →
      (∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
        (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ Hderiv) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → (Kinv : ℝ) * (t * M) ≤ 1 / 2 → t * M ≤ 1 →
      ∀ z : Z → ℝ, (∀ j, |z j| ≤ 1) →
      ∀ φ : ((Σ d, O d) → ℝ) → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        let Q := 1 + 2 * (Kinv : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
          ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
        |(∫ x, φ (jointBooleanSampler h c sets x) ∂jointBooleanSource h) -
          ∫ x, φ (coefficientArraySampler h c sets terms weight exponent
            coefficientIndex inputIndex t z x) ∂jointBooleanSource h| ≤
          2 * (∑ d, η d) + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := by
  intro η hη
  dsimp only
  intro Kinv Hderiv hK hH t ht ht1 hsmall hsecond z hz φ hφ hbound
  have hbox : ∀ᵐ y ∂Measure.dirac z, ∀ j, |y j| ≤ 1 := by
    simpa only [ae_dirac_eq, Filter.eventually_pure] using hz
  have he := coefficient_array_joint_comparison c sets hsets h hh hcard block hblock c₀ C hc₀ hC
    hclow hcup ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent coefficientIndex
    inputIndex hdegree htaildegree hCsum hWsum hcsum hwsum η hη Kinv Hderiv hK hH t ht ht1
    hsmall hsecond (Measure.dirac z) (by infer_instance) hbox Prod.snd measurable_snd φ hφ hbound
  have hU : Measurable (fun y : (Z → ℝ) × (JointBlockParameter B h α → ℝ) =>
      jointBooleanSampler h c sets y.2) :=
    (jointBooleanSampler_contDiff h c sets).continuous.measurable.comp measurable_snd
  have hV : Measurable (fun y : (Z → ℝ) × (JointBlockParameter B h α → ℝ) =>
      coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t y.1 y.2) := by
    simp_rw [coefficientArraySampler_polynomial]
    exact (parameterPolynomialMap_joint_continuous _ _).measurable
  have hIU := integral_dirac_first (jointBooleanSource h) z
    (fun y => φ (jointBooleanSampler h c sets y.2)) (hφ.comp hU)
  have hIV := integral_dirac_first (jointBooleanSource h) z
    (fun y => φ (coefficientArraySampler h c sets terms weight exponent coefficientIndex inputIndex t y.1 y.2))
    (hφ.comp hV)
  dsimp only at he
  rw [hIU, hIV] at he
  exact he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem random_coefficient_array_joint_comparison
    {Ω D K Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum) :
    ∀ η : D → ℝ, (∀ d, 0 < η d) →
      let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
      let r := fun d (_ : B d × Fin (h d)) =>
        scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
      let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
      let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
        (degree + 2) (booleanJetMassBudget (Fintype.card α) degree Csum +
          booleanJetMassBudget (Fintype.card α) degree Wsum)
      ∀ Kinv Hderiv : ℝ≥0,
      (∀ d, productMinorInverseBound (Fintype.card (O d)) (Fintype.card α)
        (h d) (C d) 1 (κ d) ≤ Kinv) →
      (∀ d, productMinorDerivativeBound (Fintype.card (BlockParameter (B d) (Fin (h d)) α))
        (Fintype.card (O d)) (Fintype.card α) (h d) (C d) 1 ≤ Hderiv) →
      ∀ t : ℝ, 0 < t → t ≤ 1 → (Kinv : ℝ) * (t * M) ≤ 1 / 2 → t * M ≤ 1 →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      (∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ Csum) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        let Q := 1 + 2 * (Kinv : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
          ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
        |(∫ p, φ (P (p.1, jointBooleanSampler h (c p.1) sets p.2)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, coefficientArraySampler h (c p.1) sets terms weight exponent
            coefficientIndex inputIndex t (z p.1) p.2)) ∂μ.prod (jointBooleanSource h)| ≤
          2 * (∑ d, η d) + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := by
  intro η hη
  dsimp only
  intro Kinv Hderiv hK hH t ht ht1 hsmall hsecond μ hμ hbox hclow hcup hcsum P hP φ hφ hbound
  let : IsProbabilityMeasure μ := hμ
  have hU : Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      jointBooleanSampler h (c p.1) sets p.2) :=
    jointBooleanSampler_measurable_frozen h sets c hc
  have hV : Measurable (fun p : Ω × (JointBlockParameter B h α → ℝ) =>
      coefficientArraySampler h (c p.1) sets terms weight exponent coefficientIndex inputIndex t
        (z p.1) p.2) :=
    coefficientArraySampler_measurable_frozen h sets terms weight exponent coefficientIndex inputIndex t c hc z hz
  apply postprocessed_image_comparison_of_ae_fiber_bounds μ (jointBooleanSource h) _ _ hU hV ?_ P hP φ hφ hbound
  filter_upwards [hbox, hclow, hcup, hcsum] with a ha hlowa hupa hsuma
  intro f hf hfb
  exact coefficient_array_fiber_comparison (c a) sets hsets h hh hcard block hblock c₀ C hc₀ hC
    hlowa hupa ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent coefficientIndex
    inputIndex hdegree htaildegree hCsum hWsum hsuma hwsum η hη Kinv Hderiv hK hH t ht ht1
    hsmall hsecond (z a) ha f hf hfb

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def booleanRegularizationRadius {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (c₀ C : D → ℝ) (A T : ℝ≥0) (ε : ℝ) : ℝ :=
  regularizationRadius
    (jointBooleanRegularizationBudget (B := B) (O := O) (α := α) h c₀ C A T
      (fun _ => ε/(4*((Fintype.card D : ℝ)+1)))) ε

noncomputable def booleanToleranceMinor {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {O : D → Type*} [∀ d, Fintype (O d)]
    (h : D → ℕ) (c₀ : D → ℝ) (ε : ℝ) (d : D) : ℝ :=
  canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) ((ε/4)/((Fintype.card D : ℝ)+1))

noncomputable def booleanToleranceBoundary {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) (ε : ℝ) (d : D)
    (_ : B d × Fin (h d)) : ℝ :=
  scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (((ε/4)/((Fintype.card D : ℝ)+1))/2)

noncomputable def booleanToleranceC2 {D α : Type*} [Fintype D] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) (Csum Wsum : ℝ) : ℝ :=
  polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
    (degree+2) (booleanJetMassBudget (Fintype.card α) degree Csum+
      booleanJetMassBudget (Fintype.card α) degree Wsum)

noncomputable def booleanToleranceDivergence {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (c₀ C : D → ℝ) (A T : ℝ≥0) (ε : ℝ) : ℝ :=
  let κ := booleanToleranceMinor (O := O) (α := α) h c₀ ε
  let K := jointBooleanInverseBudget (O := O) (α := α) h C κ
  let H := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  let S := jointBooleanWeightBudget (O := O) (α := α) h C A T
    (booleanToleranceBoundary (B := B) (α := α) h ε) κ
  1+2*(K : ℝ)*S+(Fintype.card (JointBlockParameter B h α) : ℝ)*((2*(K : ℝ))^2*((H : ℝ)+1))

noncomputable def booleanPerturbationScale {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (Z : Type*) [Fintype Z] (h : D → ℕ) (c₀ C : D → ℝ) (A T : ℝ≥0)
    (degree : ℕ) (Csum Wsum ε : ℝ) : ℝ :=
  polynomialPerturbationScale
    (jointBooleanInverseBudget (O := O) (α := α) h C (booleanToleranceMinor (O := O) (α := α) h c₀ ε))
    (booleanToleranceC2 (B := B) (α := α) Z h degree Csum Wsum)
    (booleanToleranceDivergence (B := B) (O := O) (α := α) h c₀ C A T ε)
    (ε/2) (Fintype.card (Σ d, O d))

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem booleanToleranceMinor_pos {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {O : D → Type*} [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d)
    {ε : ℝ} (hε : 0 < ε) (d : D) :
    0 < booleanToleranceMinor (O := O) (α := α) h c₀ ε d :=
  canonicalCubeMinorThreshold_pos Unit (O d) α (hh d) (hc₀ d) (by positivity)

theorem booleanToleranceBoundary_pos {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B : D → Type*} [∀ d, Fintype (B d)] (h : D → ℕ) {ε : ℝ} (hε : 0 < ε)
    (d : D) (i : B d × Fin (h d)) :
    0 < booleanToleranceBoundary (B := B) (α := α) h ε d i :=
  scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (by positivity)

theorem booleanToleranceC2_nonneg {D α : Type*} [Fintype D] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum) :
    0 ≤ booleanToleranceC2 (B := B) (α := α) Z h degree Csum Wsum :=
  polynomialC2BoxBudget_nonneg _ _
    (add_nonneg (booleanJetMassBudget_nonneg _ _ hCsum) (booleanJetMassBudget_nonneg _ _ hWsum))

theorem booleanToleranceDivergence_nonneg {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (A T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    0 ≤ booleanToleranceDivergence (B := B) (O := O) (α := α) h c₀ C A T ε := by
  have hS := jointBooleanWeightBudget_nonneg (O := O) (α := α) h C hC A T
    (booleanToleranceBoundary (B := B) (α := α) h ε)
    (fun d i => (booleanToleranceBoundary_pos h hε d i).le)
    (booleanToleranceMinor (O := O) (α := α) h c₀ ε)
    (fun d => (booleanToleranceMinor_pos h hh c₀ hc₀ hε d).le)
  dsimp only [booleanToleranceDivergence]
  positivity

theorem booleanRegularizationRadius_inverse_le_exp {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) (c₀ C : D → ℝ) (A T : ℝ≥0) {ε P : ℝ}
    (hε : 0 < ε) (hP : 0 ≤ P)
    (hL : (jointBooleanRegularizationBudget (B := B) (O := O) (α := α) h c₀ C A T
      (fun _ => ε/(4*((Fintype.card D : ℝ)+1))) : ℝ) ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    (booleanRegularizationRadius (B := B) (O := O) (α := α) h c₀ C A T ε)⁻¹ ≤ Real.exp (2*P+2) :=
  regularizationRadius_inverse_le_exp (by positivity) hε hP hL hεP

theorem booleanPerturbationScale_inverse_le_exp {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (Z : Type*) [Fintype Z] (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (A T : ℝ≥0) (degree : ℕ)
    {Csum Wsum ε P : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum) (hε : 0 < ε) (hP : 0 ≤ P)
    (hm : (Fintype.card (Σ d, O d) : ℝ) ≤ Real.exp P)
    (hK : (jointBooleanInverseBudget (O := O) (α := α) h C
      (booleanToleranceMinor (O := O) (α := α) h c₀ ε) : ℝ) ≤ Real.exp P)
    (hM : booleanToleranceC2 (B := B) (α := α) Z h degree Csum Wsum ≤ Real.exp P)
    (hQ : booleanToleranceDivergence (B := B) (O := O) (α := α) h c₀ C A T ε ≤ Real.exp P)
    (hεP : (ε/2)⁻¹ ≤ Real.exp P) :
    (booleanPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Csum Wsum ε)⁻¹ ≤
      Real.exp (6*P+8) :=
  polynomialPerturbationScale_inverse_le_exp (by positivity)
    (booleanToleranceC2_nonneg Z h degree hCsum hWsum)
    (booleanToleranceDivergence_nonneg h hh c₀ C hc₀ hC A T hε)
    (half_pos hε) hP _ hm hK hM hQ hεP

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem exists_random_coefficient_array_tolerance_with_scale
    {Ω D K Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = booleanPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Csum Wsum ε ∧
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      (∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ Csum) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, jointBooleanSampler h (c p.1) sets p.2)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, coefficientArraySampler h (c p.1) sets terms weight exponent
            coefficientIndex inputIndex t (z p.1) p.2)) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  let η : D → ℝ := fun _ => (ε / 4) / ((Fintype.card D : ℝ) + 1)
  have hη (d : D) : 0 < η d := by dsimp [η]; positivity
  have hsum : (∑ d, η d) ≤ ε / 4 := by
    simp only [η, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  let κ := fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)
  have hκ (d : D) : 0 < κ d := canonicalCubeMinorThreshold_pos Unit (O d) α (hh d) (hc₀ d) (hη d)
  let r := fun d (_ : B d × Fin (h d)) =>
    scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d / 2)
  have hr (d : D) (i : B d × Fin (h d)) : 0 < r d i :=
    scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d))
  let Kinv := jointBooleanInverseBudget (O := O) (α := α) h C κ
  let Hderiv := jointBooleanDerivativeBudget (B := B) (O := O) (α := α) h C
  let S := jointBooleanWeightBudget (O := O) (α := α) h C A T r κ
  have hS : 0 ≤ S := jointBooleanWeightBudget_nonneg h C hC A T r (fun d i => (hr d i).le)
    κ (fun d => (hκ d).le)
  let M := polynomialC2BoxBudget (Fintype.card (PolynomialParameter Z (JointBlockParameter B h α)))
    (degree + 2) (booleanJetMassBudget (Fintype.card α) degree Csum +
      booleanJetMassBudget (Fintype.card α) degree Wsum)
  have hM : 0 ≤ M := polynomialC2BoxBudget_nonneg _ _
    (add_nonneg (booleanJetMassBudget_nonneg _ _ hCsum) (booleanJetMassBudget_nonneg _ _ hWsum))
  let Q := 1 + 2 * (Kinv : ℝ) * S + (Fintype.card (JointBlockParameter B h α) : ℝ) *
    ((2 * (Kinv : ℝ)) ^ 2 * ((Hderiv : ℝ) + 1))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let t := polynomialPerturbationScale Kinv M Q (ε / 2) (Fintype.card (Σ d, O d))
  have ht := polynomialPerturbationScale_spec Kinv.coe_nonneg hM hQ (half_pos hε) (Fintype.card (Σ d, O d))
  refine ⟨t, ht.1, ht.2.1, rfl, ?_⟩
  intro μ hμ hbox hclow hcup hcsum P hP φ hφ hbound
  have he := random_coefficient_array_joint_comparison c hc z hz sets hsets h hh hcard block hblock
    c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent coefficientIndex
    inputIndex hdegree htaildegree hCsum hWsum hwsum η hη Kinv Hderiv
    (jointBooleanInverseBudget_le h C κ) (jointBooleanDerivativeBudget_le h C)
    t ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 μ hμ hbox hclow hcup hcsum P hP φ hφ hbound
  calc
    _ ≤ 2 * (∑ d, η d) + 4 * (Fintype.card (Σ d, O d) : ℝ) * Real.sqrt (Q * (t * (1 + M))) := he
    _ ≤ ε / 2 + ε / 2 := add_le_add (by linarith) ht.2.2.2.2
    _ = ε := by ring

theorem exists_random_coefficient_array_tolerance
    {Ω D K Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      (∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ Csum) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, jointBooleanSampler h (c p.1) sets p.2)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, coefficientArraySampler h (c p.1) sets terms weight exponent
            coefficientIndex inputIndex t (z p.1) p.2)) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  obtain ⟨t, hpos, hone, _, herr⟩ := exists_random_coefficient_array_tolerance_with_scale (Y := Y) c hc z hz sets hsets h hh hcard block hblock c₀ C hc₀ hC
    ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent coefficientIndex inputIndex
    hdegree htaildegree hCsum hWsum hwsum hε
  exact ⟨t, hpos, hone, herr⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal ContDiff BigOperators

theorem exists_uniform_boolean_regularization_with_radius {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (sets : ∀ d, O d → Finset α)
    (hsets : ∀ d, Function.Injective (sets d)) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      (δ : ℝ) = booleanRegularizationRadius (B := B) (O := O) (α := α) h c₀ C A T ε ∧
      ∀ c : ∀ d, B d → ℝ, (∀ d o, c₀ d ≤ |c d (block d o)|) →
      (∀ d o, |c d (block d o)| ≤ C d) →
      ∀ b : (Σ d, O d) → ℝ, ∀ φ : ((Σ d, O d) → ℝ) → ℝ,
      Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      |(∫ x, regularizedImageDensity (jointBooleanSource h)
          (fun a => b+jointBooleanSampler h c sets a) δ x*φ x) -
        mappedTest (jointBooleanSource h) (fun a => b+jointBooleanSampler h c sets a) φ| ≤ ε := by
  let η : D → ℝ := fun _ => ε/(4*((Fintype.card D : ℝ)+1))
  have hη : ∀ d, 0 < η d := fun _ => div_pos hε (by positivity)
  have hsmall : 2*(∑ d, η d) ≤ ε/2 := by
    have hn : (0 : ℝ) ≤ Fintype.card D := Nat.cast_nonneg _
    have hv : 0 ≤ ε/(4*((Fintype.card D : ℝ)+1)) := (div_pos hε (by positivity)).le
    have he : ((Fintype.card D : ℝ)+1)*(ε/(4*((Fintype.card D : ℝ)+1))) = ε/4 := by
      field_simp
    have hm := mul_le_mul_of_nonneg_right (show (Fintype.card D : ℝ) ≤ (Fintype.card D : ℝ)+1 by linarith) hv
    rw [he] at hm
    simpa only [η, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      (show 2*((Fintype.card D : ℝ)*(ε/(4*((Fintype.card D : ℝ)+1)))) ≤ ε/2 by linarith)
  let L := jointBooleanRegularizationBudget (B := B) (O := O) (α := α) h c₀ C A T η
  have hp : 0 < min (1 : ℝ) (ε/(2*(1+(L : ℝ)))) := lt_min zero_lt_one (div_pos hε (by positivity))
  let δ : ℝ≥0 := ⟨min 1 (ε/(2*(1+(L : ℝ)))), hp.le⟩
  have hδ : 0 < δ := hp
  have hδ1 : δ ≤ 1 := by
    change min (1 : ℝ) (ε/(2*(1+(L : ℝ)))) ≤ 1
    exact min_le_left _ _
  have hnoise : (L : ℝ)*δ ≤ ε/2 := by
    have hd : (δ : ℝ) ≤ ε/(2*(1+(L : ℝ))) := min_le_right _ _
    have hs := (le_div_iff₀ (show 0 < 2*(1+(L : ℝ)) by positivity)).mp hd
    nlinarith [δ.coe_nonneg]
  refine ⟨δ, hδ, hδ1, rfl, ?_⟩
  intro c hclow hcup b φ hφ hbound
  apply regularizedImageDensity_translate_error (jointBooleanSource h) (jointBooleanSampler h c sets)
    (jointBooleanSampler_contDiff h c sets).continuous.measurable δ hδ _ b φ hφ hbound
  intro f hf hb
  have he := jointBoolean_regularization_choice_error h hh sets hsets hcard block hblock c₀ C hc₀ hC
    c hclow hcup ψ hψ hrange hzero hone A T hLip hTransition η hη δ hδ f hf hb
  exact he.trans (by change 2*(∑ d, η d)+(L : ℝ)*δ ≤ ε; linarith)

theorem exists_uniform_boolean_regularization {D α : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (sets : ∀ d, O d → Finset α)
    (hsets : ∀ d, Function.Injective (sets d)) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧
      ∀ c : ∀ d, B d → ℝ, (∀ d o, c₀ d ≤ |c d (block d o)|) →
      (∀ d o, |c d (block d o)| ≤ C d) →
      ∀ b : (Σ d, O d) → ℝ, ∀ φ : ((Σ d, O d) → ℝ) → ℝ,
      Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
      |(∫ x, regularizedImageDensity (jointBooleanSource h)
          (fun a => b+jointBooleanSampler h c sets a) δ x*φ x) -
        mappedTest (jointBooleanSource h) (fun a => b+jointBooleanSampler h c sets a) φ| ≤ ε := by
  obtain ⟨δ, hpos, hone, _, herr⟩ := exists_uniform_boolean_regularization_with_radius h hh sets hsets hcard block hblock
    c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition hε
  exact ⟨δ, hpos, hone, herr⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem exists_canonical_raw_sampler_tolerance_with_scale
    {Ω D G Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = booleanPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Csum Wsum ε ∧
      ∀ (Q : Ω → D → ℝ) (scale : Ω → SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ),
      (∀ a d, Q a d ≠ 0) → (∀ a k, scale a k ≠ 0) →
      (∀ d, Measurable (fun a => constant a d)) →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      (∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ Csum) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, canonicalRawOutput h c sets terms weight exponent coefficientIndex extra
              Q scale constant 0 z p)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, canonicalRawOutput h c sets terms weight exponent coefficientIndex extra
              Q scale constant t z p)) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  obtain ⟨t, ht, ht1, heq, hcomp⟩ := exists_random_coefficient_array_tolerance_with_scale (Y := Y) c hc z hz sets hsets h hh hcard
    block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent
    coefficientIndex (canonicalTupleInput extra) hdegree htaildegree hCsum hWsum hwsum hε
  refine ⟨t, ht, ht1, heq, ?_⟩
  intro Q scale constant hQ hscale hconstant μ hμ hbox hclow hcup hcsum P hP φ hφ hbound
  let P' : Ω × ((Σ d, O d) → ℝ) → Y :=
    fun p => P (p.1, booleanConstantJet sets (constant p.1) + p.2)
  have hP' : Measurable P' := constantJet_postprocess_measurable sets constant hconstant P hP
  have he := hcomp μ hμ hbox hclow hcup hcsum P' hP' φ hφ hbound
  rw [canonicalRawOutput_eq h c sets terms weight exponent coefficientIndex extra Q scale constant hQ hscale 0,
    canonicalRawOutput_eq h c sets terms weight exponent coefficientIndex extra Q scale constant hQ hscale t]
  simpa only [coefficientArraySampler_zero, P'] using he

theorem exists_canonical_raw_sampler_tolerance
    {Ω D G Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ (Q : Ω → D → ℝ) (scale : Ω → SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ),
      (∀ a d, Q a d ≠ 0) → (∀ a k, scale a k ≠ 0) →
      (∀ d, Measurable (fun a => constant a d)) →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      (∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ Csum) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, canonicalRawOutput h c sets terms weight exponent coefficientIndex extra
              Q scale constant 0 z p)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, canonicalRawOutput h c sets terms weight exponent coefficientIndex extra
              Q scale constant t z p)) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  obtain ⟨t, hpos, hone, _, herr⟩ := exists_canonical_raw_sampler_tolerance_with_scale (Y := Y) c hc z hz sets hsets h hh hcard block hblock c₀ C hc₀ hC
    ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent coefficientIndex extra
    hdegree htaildegree hCsum hWsum hwsum hε
  exact ⟨t, hpos, hone, herr⟩

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem exists_random_coefficient_smaller_tolerance_with_scale
    {Ω D K Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ) (exponent : ∀ d, L d → K →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z)
    (inputIndex : K → Option α → Z ⊕ JointBlockParameter B h α)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = booleanPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Csum Wsum ε ∧
      ∀ s : ℝ, |s| ≤ t →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      (∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ Csum) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, jointBooleanSampler h (c p.1) sets p.2)) ∂μ.prod (jointBooleanSource h)) -
          ∫ p, φ (P (p.1, coefficientArraySampler h (c p.1) sets terms weight exponent
            coefficientIndex inputIndex s (z p.1) p.2)) ∂μ.prod (jointBooleanSource h)| ≤ ε := by
  obtain ⟨t, ht, ht1, hteq, _⟩ := exists_random_coefficient_array_tolerance_with_scale
    (Y := Y) c hc z hz sets hsets h hh hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone
    A T hLip hTransition terms weight exponent coefficientIndex inputIndex hdegree htaildegree
    hCsum hWsum hwsum hε
  refine ⟨t, ht, ht1, hteq, ?_⟩
  intro s hs
  have hratio : |s / t| ≤ 1 := by
    rw [abs_div, abs_of_pos ht]
    exact (div_le_one ht).mpr hs
  have hw : ∀ d, (∑ n ∈ terms d, |(s / t) * weight d n|) ≤ Wsum :=
    fun d => coefficientTailWeightSum_scale_le (terms d) (weight d) hratio (hwsum d)
  obtain ⟨t', _, _, ht'eq, hcomp⟩ := exists_random_coefficient_array_tolerance_with_scale
    (Y := Y) c hc z hz sets hsets h hh hcard block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone
    A T hLip hTransition terms (fun d n => (s / t) * weight d n) exponent coefficientIndex inputIndex
    hdegree htaildegree hCsum hWsum hw hε
  have hsame : t' = t := ht'eq.trans hteq.symm
  subst t'
  rw [← hteq] at hcomp
  have hcancel : t * (s / t) = s := by field_simp
  intro μ hμ hbox hclow hcup hcsum P hP φ hφ hbound
  simpa only [coefficientArraySampler_scale_weight, hcancel] using
    hcomp μ hμ hbox hclow hcup hcsum P hP φ hφ hbound

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped ContDiff NNReal BigOperators

theorem exists_raw_source_tolerance_with_scale
    {Ω D G Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      t = booleanPerturbationScale (B := B) (O := O) (α := α) Z h c₀ C A T degree Csum Wsum ε ∧
      ∀ (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ),
      (∀ a d, Q a d ≠ 0) → (∀ k, 0 < scale k) →
      (∀ d, Measurable (fun a => constant a d)) →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      (∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ Csum) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, rawSourceOutput h c sets terms weight exponent coefficientIndex extra
              Q scale constant 0 z p))
              ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))) -
          ∫ p, φ (P (p.1, rawSourceOutput h c sets terms weight exponent coefficientIndex extra
              Q scale constant t z p))
              ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))| ≤ ε := by
  obtain ⟨t, ht, ht1, heq, hcomp⟩ := exists_canonical_raw_sampler_tolerance_with_scale (Y := Y) c hc z hz sets hsets h hh hcard
    block hblock c₀ C hc₀ hC ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent
    coefficientIndex extra hdegree htaildegree hCsum hWsum hwsum hε
  refine ⟨t, ht, ht1, heq, ?_⟩
  intro Q scale constant hQ hscale hconstant μ hμ hbox hclow hcup hcsum P hP φ hφ hbound
  let : IsProbabilityMeasure μ := hμ
  rw [rawSourceOutput_integral h c sets terms weight exponent coefficientIndex extra Q scale constant
      (fun i => hscale (.inr i)) 0 z μ (fun p => φ (P p)),
    rawSourceOutput_integral h c sets terms weight exponent coefficientIndex extra Q scale constant
      (fun i => hscale (.inr i)) t z μ (fun p => φ (P p))]
  exact hcomp Q (fun _ => scale) constant hQ (fun _ k => (hscale k).ne') hconstant
    μ hμ hbox hclow hcup hcsum P hP φ hφ hbound

theorem exists_raw_source_tolerance
    {Ω D G Z α Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [Fintype D] [DecidableEq D] [Fintype Z] [DecidableEq Z] [Fintype α] [DecidableEq α]
    {B O L : D → Type*} [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    [∀ d, Fintype (O d)] [∀ d, DecidableEq (O d)] [∀ d, Nonempty (O d)]
    (c : Ω → ∀ d, B d → ℝ) (hc : ∀ d b, Measurable (fun a => c a d b))
    (z : Ω → Z → ℝ) (hz : ∀ j, Measurable (fun a => z a j))
    (sets : ∀ d, O d → Finset α) (hsets : ∀ d, Function.Injective (sets d))
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (hcard : ∀ d o, (sets d o).card ≤ h d)
    (block : ∀ d, O d → B d) (hblock : ∀ d, Function.Injective (block d))
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hrange : ∀ t, ψ t ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∀ t, |t| ≤ 1 → ψ t = 0) (hone : ∀ t, 2 ≤ |t| → ψ t = 1)
    (A T : ℝ≥0) (hLip : LipschitzWith A ψ) (hTransition : LipschitzWith T Real.smoothTransition)
    (terms : ∀ d, Finset (L d)) (weight : ∀ d, L d → ℝ)
    (exponent : ∀ d, L d → SamplerTupleIndex G B h →₀ ℕ)
    (coefficientIndex : ∀ d, L d → Z) (extra : G → Option α → Z)
    {degree : ℕ} (hdegree : ∀ d, h d ≤ degree)
    (htaildegree : ∀ d n, n ∈ terms d → (exponent d n).sum (fun _ e => e) ≤ degree)
    {Csum Wsum : ℝ} (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum)
    (hwsum : ∀ d, (∑ n ∈ terms d, |weight d n|) ≤ Wsum)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      ∀ (Q : Ω → D → ℝ) (scale : SamplerTupleIndex G B h → ℝ) (constant : Ω → D → ℝ),
      (∀ a d, Q a d ≠ 0) → (∀ k, 0 < scale k) →
      (∀ d, Measurable (fun a => constant a d)) →
      ∀ μ : Measure Ω, IsProbabilityMeasure μ →
      (∀ᵐ a ∂μ, ∀ j, |z a j| ≤ 1) →
      (∀ᵐ a ∂μ, ∀ d o, c₀ d ≤ |c a d (block d o)|) →
      (∀ᵐ a ∂μ, ∀ d o, |c a d (block d o)| ≤ C d) →
      (∀ᵐ a ∂μ, ∀ d, (∑ b, |c a d b|) ≤ Csum) →
      ∀ P : Ω × ((Σ d, O d) → ℝ) → Y, Measurable P →
      ∀ φ : Y → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
        |(∫ p, φ (P (p.1, rawSourceOutput h c sets terms weight exponent coefficientIndex extra
              Q scale constant 0 z p))
              ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))) -
          ∫ p, φ (P (p.1, rawSourceOutput h c sets terms weight exponent coefficientIndex extra
              Q scale constant t z p))
              ∂μ.prod (scaledJointCubeSource h (fun i => scale (.inr i)))| ≤ ε := by
  obtain ⟨t, hpos, hone, _, herr⟩ := exists_raw_source_tolerance_with_scale (Y := Y) c hc z hz sets hsets h hh hcard block hblock c₀ C hc₀ hC
    ψ hψ hrange hzero hone A T hLip hTransition terms weight exponent coefficientIndex extra
    hdegree htaildegree hCsum hWsum hwsum hε
  exact ⟨t, hpos, hone, herr⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.BooleanPolynomialLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

def booleanJetMassLog (q h : ℕ) (P : ℝ) : ℝ := q+P+(h : ℝ)*q

noncomputable def booleanToleranceC2Log {D α : Type*} [Fintype D] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) (P : ℝ) : ℝ :=
  3*Fintype.card (PolynomialParameter Z (JointBlockParameter B h α))*(degree+2 : ℕ)+
    (2*booleanJetMassLog (Fintype.card α) degree P+1)

theorem booleanJetMassBudget_le_exp (q h : ℕ) {W P : ℝ}
    (hW : 0 ≤ W) (hWP : W ≤ Real.exp P) :
    booleanJetMassBudget q h W ≤ Real.exp (booleanJetMassLog q h P) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hq : (q : ℝ)+1 ≤ Real.exp q := Real.add_one_le_exp _
  unfold booleanJetMassBudget
  calc
    _ ≤ (Real.exp 1)^q*(Real.exp P*(Real.exp q)^h) := by gcongr
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold booleanJetMassLog; ring

theorem booleanToleranceC2Log_nonneg {D α : Type*} [Fintype D] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ booleanToleranceC2Log (B := B) (α := α) Z h degree P := by
  unfold booleanToleranceC2Log booleanJetMassLog
  positivity

theorem booleanToleranceC2_le_exp {D α : Type*} [Fintype D] [Fintype α]
    {B : D → Type*} [∀ d, Fintype (B d)] (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) {Csum Wsum P : ℝ}
    (hC : 0 ≤ Csum) (hW : 0 ≤ Wsum) (hP : 0 ≤ P)
    (hCP : Csum ≤ Real.exp P) (hWP : Wsum ≤ Real.exp P) :
    booleanToleranceC2 (B := B) (α := α) Z h degree Csum Wsum ≤
      Real.exp (booleanToleranceC2Log (B := B) (α := α) Z h degree P) := by
  have hb : 0 ≤ booleanJetMassLog (Fintype.card α) degree P := by unfold booleanJetMassLog; positivity
  have hs := add_le_exp_add_one hb hb (booleanJetMassBudget_le_exp _ _ hC hCP) (booleanJetMassBudget_le_exp _ _ hW hWP)
  have hs' : booleanJetMassBudget (Fintype.card α) degree Csum+booleanJetMassBudget (Fintype.card α) degree Wsum ≤
      Real.exp (2*booleanJetMassLog (Fintype.card α) degree P+1) := by
    have he : booleanJetMassLog (Fintype.card α) degree P+
        booleanJetMassLog (Fintype.card α) degree P+1 =
        2*booleanJetMassLog (Fintype.card α) degree P+1 := by ring
    simpa only [he] using hs
  exact polynomialC2BoxBudget_le_exp _ _
    (add_nonneg (booleanJetMassBudget_nonneg _ _ hC) (booleanJetMassBudget_nonneg _ _ hW)) hs'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SubmoduleQuotientCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

open Module
open scoped Matrix

variable {ι κ V : Type*} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ]
  (b : Basis ι ℚ V) (U : Submodule ℚ V) (D : Matrix κ ι ℚ)
  (hker : LinearMap.ker D.mulVecLin = U.map b.equivFun.toLinearMap)
  (hsurj : Function.Surjective D.mulVec)

noncomputable def submoduleQuotientCoordinateEquiv : (V ⧸ U) ≃ₗ[ℚ] (κ → ℚ) :=
  (Submodule.Quotient.equiv U (U.map b.equivFun.toLinearMap) b.equivFun rfl).trans
    (rationalQuotientEquiv D _ hker hsurj)

omit [Fintype κ] in
theorem submoduleQuotientCoordinateEquiv_mk (x : V) :
    submoduleQuotientCoordinateEquiv b U D hker hsurj (U.mkQ x) = D *ᵥ b.equivFun x :=
  rationalQuotientEquiv_apply_mk D _ hker hsurj _

noncomputable def submoduleQuotientCoordinateBasis : Basis κ ℚ (V ⧸ U) :=
  Basis.ofEquivFun (submoduleQuotientCoordinateEquiv b U D hker hsurj)

theorem submoduleQuotientCoordinateBasis_matrix [DecidableEq ι] [DecidableEq κ] :
    LinearMap.toMatrix b (submoduleQuotientCoordinateBasis b U D hker hsurj) U.mkQ = D := by
  classical
  ext i j
  rw [LinearMap.toMatrix_apply, submoduleQuotientCoordinateBasis, Basis.ofEquivFun_repr_apply]
  change (submoduleQuotientCoordinateEquiv b U D hker hsurj (U.mkQ (b j))) i = _
  rw [submoduleQuotientCoordinateEquiv_mk]
  simp [Basis.equivFun_self, Matrix.mulVec, dotProduct]

theorem submoduleQuotientCoordinateEquiv_symm [DecidableEq κ]
    (S : Matrix ι κ ℚ) (hS : D * S = 1) (y : κ → ℚ) :
    (submoduleQuotientCoordinateEquiv b U D hker hsurj).symm y = U.mkQ (b.equivFun.symm (S *ᵥ y)) := by
  apply (submoduleQuotientCoordinateEquiv b U D hker hsurj).injective
  rw [LinearEquiv.apply_symm_apply, submoduleQuotientCoordinateEquiv_mk,
    LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.JetOutputRadiusLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem polynomialBoxLip_le_exp (n d : ℕ) (C : ℝ≥0) {p : ℝ} (hC : (C : ℝ) ≤ Real.exp p) :
    (polynomialBoxLip n d C : ℝ) ≤ Real.exp (3*(n : ℝ)*d+p) := by
  have h := (polynomialC2BoxBudget_dominates n d C.coe_nonneg).2.1
  have h' : (polynomialBoxLip n d C : ℝ) ≤ polynomialC2BoxBudget n d C := h
  exact h'.trans (polynomialC2BoxBudget_le_exp n d C.coe_nonneg hC)

theorem normalizedJetMass_le_exp (α : Type*) [Fintype α] (d : ℕ) :
    (normalizedJetMass α d : ℝ) ≤ Real.exp ((Fintype.card α : ℝ)*(d+1)) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    convert Real.add_one_le_exp (1 : ℝ) using 1
    norm_num
  have hbase := Real.add_one_le_exp (Fintype.card α : ℝ)
  change (2 : ℝ)^Fintype.card α * ((Fintype.card α : ℝ)+1)^d ≤ _
  calc
    _ ≤ (Real.exp 1)^Fintype.card α * (Real.exp (Fintype.card α : ℝ))^d :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) htwo _) (pow_le_pow_left₀ (by positivity) hbase _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

theorem normalizedJetColumnLip_le_exp (α : Type*) [Fintype α] (n p d : ℕ) :
    (n : ℝ) * polynomialBoxLip p d (normalizedJetMass α d) ≤
      Real.exp (n + 3*(p : ℝ)*d + (Fintype.card α : ℝ)*(d+1)) := by
  have hn : (n : ℝ) ≤ Real.exp (n : ℝ) := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  calc
    _ ≤ Real.exp (n : ℝ) * Real.exp (3*(p : ℝ)*d + (Fintype.card α : ℝ)*(d+1)) :=
      mul_le_mul hn (polynomialBoxLip_le_exp p d _ (normalizedJetMass_le_exp α d))
        (NNReal.coe_nonneg _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, add_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

def jetOutputRadiusLog (q n d : ℕ) (P : ℝ) : ℝ := 4*P+n+q+(d : ℝ)*q+2

theorem jetOutputRadiusLog_nonneg (q n d : ℕ) {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ jetOutputRadiusLog q n d P := by unfold jetOutputRadiusLog; positivity

theorem normalizedJetOutputRadius_le_exp {I J : Type*} [Fintype I] [Fintype J]
    (α N : Type*) [Fintype α] [Fintype N]
    (A : (I → ℝ) ≃L[ℝ] (I → ℝ)) (F : (J → ℝ) →L[ℝ] (I → ℝ))
    (degree : ℕ) (R S : ℝ≥0) {P : ℝ} (hP : 0 ≤ P)
    (hA : ‖A.toContinuousLinearMap‖ ≤ Real.exp P) (hF : ‖F‖ ≤ Real.exp P)
    (hR : (R : ℝ) ≤ Real.exp P) (hS : (S : ℝ) ≤ Real.exp P) :
    (normalizedJetOutputRadius α N A F degree R S : ℝ) ≤
      Real.exp (jetOutputRadiusLog (Fintype.card α) (Fintype.card N) degree P) := by
  have hAF := add_le_exp_add_one hP hP hA hF
  have hlinear : (‖A.toContinuousLinearMap‖+‖F‖)*(R : ℝ) ≤ Real.exp (3*P+1) := by
    calc
      _ ≤ Real.exp (P+P+1)*Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hmass : (normalizedJetMass α degree : ℝ) ≤
      Real.exp (Fintype.card α+(degree : ℝ)*Fintype.card α) := by
    have he : (Fintype.card α : ℝ)*(degree+1) = Fintype.card α+(degree : ℝ)*Fintype.card α := by ring
    simpa only [he] using normalizedJetMass_le_exp α degree
  have hn : (Fintype.card N : ℝ) ≤ Real.exp (Fintype.card N : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card N : ℝ)]
  have htail : (Fintype.card N : ℝ)*(normalizedJetMass α degree : ℝ)*(S : ℝ) ≤
      Real.exp (Fintype.card N+Fintype.card α+(degree : ℝ)*Fintype.card α+P) := by
    calc
      _ ≤ Real.exp (Fintype.card N : ℝ)*Real.exp (Fintype.card α+(degree : ℝ)*Fintype.card α)*Real.exp P := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hs := add_le_exp_add_one (show 0 ≤ 3*P+1 by positivity)
    (show 0 ≤ (Fintype.card N : ℝ)+Fintype.card α+(degree : ℝ)*Fintype.card α+P by positivity) hlinear htail
  change (‖A.toContinuousLinearMap‖+‖F‖)*(R : ℝ)+
    (Fintype.card N : ℝ)*(normalizedJetMass α degree : ℝ)*(S : ℝ) ≤ _
  apply hs.trans_eq
  congr 1
  unfold jetOutputRadiusLog
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RealifiedCentralBasisAction
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieBCHGroup
open scoped TensorProduct

variable {ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
  {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

variable (e : Basis ι ℚ L) (b : Basis κ ℚ L)
  (Γ : Subgroup (NilpotentLieBCHGroup L s hnil))
  (l : ℕ) (hl : 0 < l) (houter : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l)
  (N : ℕ) (hinner : scaledIntegerGrid N ⊆ bchSubgroupCoordinates b Γ)

noncomputable def realifiedCentralBasisAction (j : κ) (hj : ∀ w : L, ⁅b j, w⁆ = 0) :
    letI := realificationQuotientMetricSpace e Γ l hl houter
    CircleFourier.IsometricCircleAction
      (NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map realificationHom) :=
  centralBCHCircleAction (e.baseChange ℝ) (Γ.map realificationHom)
    (realification_subgroup_closed_discrete e Γ l hl houter).1
    ((N : ℝ) • (b.baseChange ℝ) j) (scaled_real_basis_central b j hj N)
    (scaled_real_basis_mem_realification b Γ N hinner j)

theorem realifiedCentralBasisAction_act_coe (j : κ) (hj : ∀ w : L, ⁅b j, w⁆ = 0)
    (r : ℝ) (x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
      (realification_lowerCentralSeries_eq_bot hnil) ⧸ Γ.map realificationHom) :
    letI := realificationQuotientMetricSpace e Γ l hl houter
    (realifiedCentralBasisAction e b Γ l hl houter N hinner j hj).act (r : CircleFourier.Circle) x =
      realBCHLine (hnil := realification_lowerCentralSeries_eq_bot hnil)
        ((N : ℝ) • (b.baseChange ℝ) j) r • x := by
  let := realificationQuotientMetricSpace e Γ l hl houter
  exact centralBCHCircleAction_act_coe _ _ _ _ _ _ r x

theorem realifiedCentralBasisAction_displacement (j : κ) (hj : ∀ w : L, ⁅b j, w⁆ = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, |(e.repr (b j) i : ℝ)| ≤ B)
    (t : CircleFourier.Circle) (x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s
      (realification_lowerCentralSeries_eq_bot hnil) ⧸ Γ.map realificationHom) :
    letI := realificationQuotientMetricSpace e Γ l hl houter
    dist ((realifiedCentralBasisAction e b Γ l hl houter N hinner j hj).act t x) x ≤
      ((Fintype.card ι : ℝ) + 1) * ((N : ℝ) * B) * ‖t‖ := by
  let := realificationQuotientMetricSpace e Γ l hl houter
  apply (centralBCHCircleAction_displacement _ _ _ _ _ _ t x).trans
  exact mul_le_mul_of_nonneg_right (scaled_real_basis_coordinate_bound e b N j hB hb) (norm_nonneg t)

theorem realifiedCentralBasisAction_commutes (i j : κ)
    (hi : ∀ w : L, ⁅b i, w⁆ = 0) (hj : ∀ w : L, ⁅b j, w⁆ = 0) :
    letI := realificationQuotientMetricSpace e Γ l hl houter
    (realifiedCentralBasisAction e b Γ l hl houter N hinner i hi).Commutes
      (realifiedCentralBasisAction e b Γ l hl houter N hinner j hj) := by
  let := realificationQuotientMetricSpace e Γ l hl houter
  exact centralBCHCircleAction_commutes _ _ _ _ _ _ _ _ _

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BlockQuotientRows
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem exists_block_quotient_rows {ι δ : Type*} [Fintype ι]
    (c : ι → δ) (Q : Matrix ι ι ℚ) (hblock : ∀ i j, c i ≠ c j → Q i j = 0)
    {H : ℕ} (hH : 1 ≤ H) (hQ : ∀ i j, RationalHeightLE (Q i j) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ ∃ rows : Fin r → ι, Function.Injective rows ∧
      Function.Surjective (Q.submatrix rows id).mulVec ∧
      LinearMap.ker (Q.submatrix rows id).mulVecLin = LinearMap.ker Q.mulVecLin ∧
      ∃ S : Matrix ι (Fin r) ℚ, Q.submatrix rows id * S = 1 ∧
        (∀ i j, c i ≠ c (rows j) → S i j = 0) ∧
        ∀ i j, RationalHeightLE (S i j) (rationalKernelHeight r H) := by
  classical
  obtain ⟨r, hr, rows, hinj, hsurj, hker⟩ := exists_independent_defining_rows Q
  let D := Q.submatrix rows id
  have hD : ∀ i j, c (rows i) ≠ c j → D i j = 0 := fun i j h => hblock (rows i) j h
  obtain ⟨S, hS, hSb, hSH⟩ := exists_bounded_block_image_section (fun i => c (rows i)) c D hD hH
    (fun i j => hQ (rows i) j)
  have hDS : D * S = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    change (D * S) *ᵥ (D *ᵥ x) = 1 *ᵥ (D *ᵥ x)
    rw [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]
  exact ⟨r, hr, rows, hinj, hsurj, hker, S, hDS, hSb, by simpa only [Fintype.card_fin] using hSH⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineAuxiliaryVariables
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def affineCoefficientAllowance (c w : ℝ) : ℝ := 1+|c|+|w|

noncomputable def normalizedAffineParameter (c w r : ℝ) : ℝ :=
  (c+w*r)/affineCoefficientAllowance c w

theorem affineCoefficientAllowance_pos (c w : ℝ) : 0 < affineCoefficientAllowance c w := by
  unfold affineCoefficientAllowance
  positivity

theorem normalizedAffineParameter_identity (c w r : ℝ) :
    affineCoefficientAllowance c w*normalizedAffineParameter c w r = c+w*r := by
  unfold normalizedAffineParameter
  field_simp [(affineCoefficientAllowance_pos c w).ne']

theorem normalizedAffineParameter_abs_le (c w r : ℝ) (hr : |r| ≤ 1) :
    |normalizedAffineParameter c w r| ≤ 1 := by
  rw [normalizedAffineParameter, abs_div, abs_of_pos (affineCoefficientAllowance_pos c w)]
  apply (div_le_one (affineCoefficientAllowance_pos c w)).mpr
  calc
    |c+w*r| ≤ |c|+|w*r| := abs_add_le _ _
    _ = |c|+|w| * |r| := by rw [abs_mul]
    _ ≤ |c|+|w| := by nlinarith [abs_nonneg w]
    _ ≤ affineCoefficientAllowance c w := by unfold affineCoefficientAllowance; linarith

theorem affineParameter_abs_upper (c w r : ℝ) (hr : |r| ≤ 1) : |c+w*r| ≤ |c|+|w| := by
  calc
    _ ≤ |c|+|w*r| := abs_add_le _ _
    _ = |c|+|w| * |r| := by rw [abs_mul]
    _ ≤ _ := by nlinarith [abs_nonneg w]

theorem affineParameter_abs_lower (c w r : ℝ) (hr : |r| ≤ 1) : |c|-|w| ≤ |c+w*r| := by
  have h := abs_add_le (c+w*r) (-(w*r))
  have hb : |w*r| ≤ |w| := by rw [abs_mul]; nlinarith [abs_nonneg w]
  simp only [add_neg_cancel_right, abs_neg] at h
  linarith

end Erdos3

end

section

namespace Erdos3

abbrev AffineAuxiliaryIndex (Z : Type*) {D : Type*} (C : D → Type*) := Z ⊕ (Σ d, C d)

noncomputable def affineAuxiliaryVariables {Z D : Type*} {C : D → Type*}
    (c w : ∀ d, C d → ℝ) (z : Z → ℝ) (r : ∀ d, C d → ℝ) : AffineAuxiliaryIndex Z C → ℝ :=
  Sum.elim z (fun j => normalizedAffineParameter (c j.1 j.2) (w j.1 j.2) (r j.1 j.2))

def affineAuxiliaryCoefficient {Z D : Type*} {C : D → Type*} (d : D) (j : C d) :
    AffineAuxiliaryIndex Z C := Sum.inr ⟨d, j⟩

def affineAuxiliaryExtra {Z D G α : Type*} {C : D → Type*}
    (extra : G → Option α → Z) (g : G) (a : Option α) : AffineAuxiliaryIndex Z C :=
  Sum.inl (extra g a)

theorem affineAuxiliaryVariables_coefficient {Z D : Type*} {C : D → Type*}
    (c w : ∀ d, C d → ℝ) (z : Z → ℝ) (r : ∀ d, C d → ℝ) (d : D) (j : C d) :
    affineCoefficientAllowance (c d j) (w d j) *
      affineAuxiliaryVariables c w z r (affineAuxiliaryCoefficient d j) = c d j+w d j*r d j :=
  normalizedAffineParameter_identity _ _ _

theorem affineAuxiliaryVariables_abs_le {Z D : Type*} {C : D → Type*}
    (c w : ∀ d, C d → ℝ) (z : Z → ℝ) (r : ∀ d, C d → ℝ)
    (hz : ∀ a, |z a| ≤ 1) (hr : ∀ d j, |r d j| ≤ 1) :
    ∀ a, |affineAuxiliaryVariables c w z r a| ≤ 1 := by
  intro a
  cases a with
  | inl a => exact hz a
  | inr j => exact normalizedAffineParameter_abs_le _ _ _ (hr j.1 j.2)

theorem affineAuxiliaryVariables_measurable {Ω Z D : Type*} [MeasurableSpace Ω] {C : D → Type*}
    (c w : ∀ d, C d → ℝ) (z : Ω → Z → ℝ) (r : Ω → ∀ d, C d → ℝ)
    (hz : ∀ a, Measurable (fun ω => z ω a)) (hr : ∀ d j, Measurable (fun ω => r ω d j)) :
    ∀ a, Measurable (fun ω => affineAuxiliaryVariables c w (z ω) (r ω) a) := by
  intro a
  cases a with
  | inl a => exact hz a
  | inr j =>
    change Measurable (fun ω => (c j.1 j.2+w j.1 j.2*r ω j.1 j.2)/affineCoefficientAllowance (c j.1 j.2) (w j.1 j.2))
    fun_prop

theorem normalizedCubeTuple_affineAuxiliary {Z D G α : Type*} [Fintype α] [DecidableEq α]
    {B C : D → Type*} (h : D → ℕ) (extra : G → Option α → Z)
    (c w : ∀ d, C d → ℝ) (z : Z → ℝ) (r : ∀ d, C d → ℝ)
    (x : JointBlockParameter B h α → ℝ) (t : Finset α) (k : SamplerTupleIndex G B h) :
    normalizedCubeTuple (canonicalTupleInput (affineAuxiliaryExtra (C := C) extra))
      (affineAuxiliaryVariables c w z r) x t k = normalizedCubeTuple (canonicalTupleInput extra) z x t k := by
  cases k <;> rfl

theorem rawCanonicalCubeTuple_affineAuxiliary {Z D G α : Type*} [Fintype α] [DecidableEq α]
    {B C : D → Type*} (h : D → ℕ) (extra : G → Option α → Z) (T : SamplerTupleIndex G B h → ℝ)
    (c w : ∀ d, C d → ℝ) (z : Z → ℝ) (r : ∀ d, C d → ℝ) (x : JointBlockParameter B h α → ℝ) :
    rawCanonicalCubeTuple (affineAuxiliaryExtra (C := C) extra) T (affineAuxiliaryVariables c w z r) x =
      rawCanonicalCubeTuple extra T z x := by
  funext t k
  cases k <;> rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NonprincipalDilation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def nonprincipalCoefficientSlots {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) : Finset C := by
  classical
  exact Finset.univ.filter (fun j => e j ∈ fixedNonprincipalExponents (monomialExponentSet e) principal)

theorem mem_nonprincipalCoefficientSlots {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (j : C) :
    j ∈ nonprincipalCoefficientSlots e principal ↔
      e j ∈ fixedNonprincipalExponents (monomialExponentSet e) principal := by
  classical
  simp only [nonprincipalCoefficientSlots, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_monomialExponentSet {C K : Type*} [Fintype C]
    (e : C → K →₀ ℕ) (m : K →₀ ℕ) :
    m ∈ monomialExponentSet e ↔ ∃ j, e j = m := by
  classical
  simp only [monomialExponentSet, Finset.mem_image, Finset.mem_univ, true_and]

theorem mem_fixedNonprincipalExponents {B K : Type*} [Fintype B]
    (S : Finset (K →₀ ℕ)) (principal : B → K →₀ ℕ) (m : K →₀ ℕ) :
    m ∈ fixedNonprincipalExponents S principal ↔
      m ∈ S ∧ m ≠ 0 ∧ ∀ b, principal b ≠ m := by
  classical
  simp [fixedNonprincipalExponents]

theorem nonprincipalCoefficientSlots_image {C B K : Type*} [Fintype C] [Fintype B] [DecidableEq (K →₀ ℕ)]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) :
    (nonprincipalCoefficientSlots e principal).image e =
      fixedNonprincipalExponents (monomialExponentSet e) principal := by
  classical
  ext m
  constructor
  · intro hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact (mem_nonprincipalCoefficientSlots e principal j).mp hj
  · intro hm
    have hs : m ∈ monomialExponentSet e :=
      ((mem_fixedNonprincipalExponents _ principal m).mp hm).1
    obtain ⟨j, rfl⟩ := (mem_monomialExponentSet e m).mp hs
    have hj := (mem_nonprincipalCoefficientSlots e principal j).mpr hm
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩

theorem nonprincipalCoefficientSlots_sum {C B K R : Type*} [Fintype C] [Fintype B] [AddCommMonoid R]
    (e : C → K →₀ ℕ) (he : Function.Injective e) (principal : B → K →₀ ℕ) (f : (K →₀ ℕ) → R) :
    (∑ j ∈ nonprincipalCoefficientSlots e principal, f (e j)) =
      ∑ m ∈ fixedNonprincipalExponents (monomialExponentSet e) principal, f m := by
  classical
  rw [← nonprincipalCoefficientSlots_image e principal, Finset.sum_image (fun _ _ _ _ h => he h)]

theorem nonprincipalCoefficientSlots_not_principal {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (j : C) (b : B) (hj : e j = principal b) :
    j ∉ nonprincipalCoefficientSlots e principal := by
  classical
  intro hm
  have hn := ((mem_fixedNonprincipalExponents _ principal (e j)).mp
    ((mem_nonprincipalCoefficientSlots e principal j).mp hm)).2.2
  exact hn b hj.symm

theorem nonprincipalCoefficientSlots_not_zero {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (j : C) (hj : e j = 0) :
    j ∉ nonprincipalCoefficientSlots e principal := by
  classical
  intro hm
  have hn := ((mem_fixedNonprincipalExponents _ principal (e j)).mp
    ((mem_nonprincipalCoefficientSlots e principal j).mp hm)).2.1
  exact hn hj

theorem nonprincipalCoefficientSlots_degree {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) {degree : ℕ}
    (he : ∀ j, (e j).sum (fun _ n => n) ≤ degree) :
    ∀ j ∈ nonprincipalCoefficientSlots e principal, (e j).sum (fun _ n => n) ≤ degree :=
  fun j _ => he j

end Erdos3

end

section

namespace Erdos3

noncomputable def nonprincipalDilation {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (t : ℝ) (j : C) : ℝ := by
  classical
  exact if j ∈ nonprincipalCoefficientSlots e principal then t else 1

theorem nonprincipalDilation_principal {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (t : ℝ) (j : C) (b : B)
    (hj : e j = principal b) : nonprincipalDilation e principal t j = 1 := by
  classical
  simp only [nonprincipalDilation, nonprincipalCoefficientSlots_not_principal e principal j b hj, ite_false]

theorem nonprincipalDilation_zero {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (t : ℝ) (j : C)
    (hj : e j = 0) : nonprincipalDilation e principal t j = 1 := by
  classical
  simp only [nonprincipalDilation, nonprincipalCoefficientSlots_not_zero e principal j hj, ite_false]

theorem nonprincipalDilation_mem {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (t : ℝ) (j : C)
    (hj : j ∈ nonprincipalCoefficientSlots e principal) : nonprincipalDilation e principal t j = t := by
  classical
  simp only [nonprincipalDilation, hj, ite_true]

theorem nonprincipalDilation_pos {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) {t : ℝ} (ht : 0 < t) (j : C) :
    0 < nonprincipalDilation e principal t j := by
  classical
  unfold nonprincipalDilation
  split_ifs <;> positivity

theorem nonprincipalDilation_le_one {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) {t : ℝ} (ht : t ≤ 1) (j : C) :
    nonprincipalDilation e principal t j ≤ 1 := by
  classical
  unfold nonprincipalDilation
  split_ifs <;> linarith

theorem nonprincipalDilation_lower {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) {t : ℝ} (ht : t ≤ 1) (j : C) :
    t ≤ nonprincipalDilation e principal t j := by
  classical
  unfold nonprincipalDilation
  split_ifs <;> linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BooleanAxisLogEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def booleanAxisWeightCost (B O α : Type*) [Fintype B] [Fintype O]
    [Fintype α] [DecidableEq α] (h : ℕ) (C : ℝ) (A T : ℝ≥0) (c₀ η : ℝ) : ℝ :=
  (∑ _i : B × Fin h, ((2*2^Fintype.card α : ℕ) : ℝ)*((Fintype.card α : ℝ)+1)^2*T/
    scalarCubeProductBoundaryRadius (B × Fin h) α (η/2))+
  (Fintype.card (BlockParameter B (Fin h) α) : ℝ)*
    ((A : ℝ)/canonicalCubeMinorThreshold Unit O α h c₀ η*
      productMinorDeterminantDerivativeBound (Fintype.card (BlockParameter B (Fin h) α))
        (Fintype.card O) (Fintype.card α) h C 1)

theorem booleanAxisWeightLog_nonneg (B O α : Type*) [Fintype B] [Fintype O] [Fintype α]
    (h : ℕ) {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) : 0 ≤ booleanAxisWeightLog B O α h P E := by
  have hk := canonicalBooleanMinorLog_nonneg O α h hP hE
  unfold booleanAxisWeightLog scalarCubeDerivativeLog scalarCubeBoundaryLog
    productMinorDeterminantLog productMinorPartialLog productMinorEntryLog
  positivity

theorem booleanAxisWeightCost_le_exp (B O α : Type*) [Fintype B] [Fintype O] [Nonempty O]
    [Fintype α] [DecidableEq α] (h : ℕ) (hh : 0 < h) {C c₀ η P E : ℝ}
    (hC : 0 ≤ C) (hc₀ : 0 < c₀) (hη : 0 < η) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hCP : C ≤ Real.exp P) (hcP : c₀⁻¹ ≤ Real.exp P) (hηE : η⁻¹ ≤ Real.exp E)
    (A T : ℝ≥0) (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P) :
    booleanAxisWeightCost B O α h C A T c₀ η ≤ Real.exp (booleanAxisWeightLog B O α h P E) := by
  let n := Fintype.card (BlockParameter B (Fin h) α)
  let k := Fintype.card (B × Fin h)
  let b := scalarCubeDerivativeLog (Fintype.card α) P+2*k+E+1
  let m := (n : ℝ)+P+canonicalBooleanMinorLog O α h P E+
    productMinorDeterminantLog n (Fintype.card O) (Fintype.card α) h P
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hhη : (η/2)⁻¹ ≤ Real.exp (E+1) := by
    calc
      _ = 2*η⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ Real.exp 1*Real.exp E := by gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  have hk : (k : ℝ)+1 ≤ Real.exp k := Real.add_one_le_exp _
  have hd := scalarCubeProductDerivativeConstant_le_exp α T hTP
  have hd0 : 0 ≤ scalarCubeProductDerivativeConstant α T := by
    unfold scalarCubeProductDerivativeConstant
    have := (scalarCubeBoundaryConstant_pos α).le
    positivity
  have hb : (∑ _i : B × Fin h, ((2*2^Fintype.card α : ℕ) : ℝ)*((Fintype.card α : ℝ)+1)^2*T/
      scalarCubeProductBoundaryRadius (B × Fin h) α (η/2)) ≤ Real.exp b := by
    apply (scalarCubeProductBoundaryRadius_derivative (B × Fin h) α T (half_pos hη)).trans
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp (scalarCubeDerivativeLog (Fintype.card α) P)*(Real.exp k)^2*Real.exp (E+1) := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [b]; ring
  have hκ : (canonicalCubeMinorThreshold Unit O α h c₀ η)⁻¹ ≤
      Real.exp (canonicalBooleanMinorLog O α h P E) := by
    simpa [canonicalBooleanMinorLog] using
      canonicalCubeMinorThreshold_inverse_le_exp Unit O α h hh hc₀ hη hP hE hcP hηE
  have hκ0 := canonicalCubeMinorThreshold_pos Unit O α hh hc₀ hη
  have hdet := productMinorDeterminantDerivativeBound_le_exp n (Fintype.card O) (Fintype.card α) h hC hP hCP
  have hdet0 := productMinorDeterminantDerivativeBound_nonneg n (Fintype.card O) (Fintype.card α) h hC zero_le_one
  have hn : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  have hm : (n : ℝ)*((A : ℝ)/canonicalCubeMinorThreshold Unit O α h c₀ η*
      productMinorDeterminantDerivativeBound n (Fintype.card O) (Fintype.card α) h C 1) ≤ Real.exp m := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ Real.exp n*(Real.exp P*Real.exp (canonicalBooleanMinorLog O α h P E)*
          Real.exp (productMinorDeterminantLog n (Fintype.card O) (Fintype.card α) h P)) := by gcongr
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [m]; ring
  have hb0 : 0 ≤ b := by dsimp [b, scalarCubeDerivativeLog, scalarCubeBoundaryLog]; positivity
  have hm0 : 0 ≤ m := by
    have := canonicalBooleanMinorLog_nonneg O α h hP hE
    dsimp [m, productMinorDeterminantLog, productMinorPartialLog, productMinorEntryLog]
    positivity
  exact add_le_exp_add_one hb0 hm0 hb hm

theorem jointBooleanWeightLog_nonneg {D α : Type*} [Fintype D] [Fintype α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]
    (h : D → ℕ) {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ jointBooleanWeightLog (B := B) (O := O) (α := α) h P E :=
  add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun d _ => booleanAxisWeightLog_nonneg (B d) (O d) α (h d) hP hE))

theorem jointBooleanWeightBudget_canonical_le_exp {D α : Type*}
    [Fintype D] [Fintype α] [DecidableEq α]
    {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)] [∀ d, Nonempty (O d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (c₀ C η : D → ℝ)
    (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d) (hη : ∀ d, 0 < η d)
    {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hηE : ∀ d, (η d)⁻¹ ≤ Real.exp E) (A T : ℝ≥0)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P) :
    jointBooleanWeightBudget (B := B) (O := O) (α := α) h C A T
      (fun d _ => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d/2))
      (fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d)) ≤
      Real.exp (jointBooleanWeightLog (B := B) (O := O) (α := α) h P E) := by
  change (∑ d, booleanAxisWeightCost (B d) (O d) α (h d) (C d) A T (c₀ d) (η d)) ≤
    Real.exp ((Fintype.card D : ℝ)+∑ d, booleanAxisWeightLog (B d) (O d) α (h d) P E)
  exact sum_le_exp_card_add_sum
    (fun d => booleanAxisWeightCost (B d) (O d) α (h d) (C d) A T (c₀ d) (η d))
    (fun d => booleanAxisWeightLog (B d) (O d) α (h d) P E)
    (fun d => booleanAxisWeightLog_nonneg (B d) (O d) α (h d) hP hE)
    (fun d => booleanAxisWeightCost_le_exp (B d) (O d) α (h d) (hh d)
      (hC d) (hc₀ d) (hη d) hP hE (hCP d) (hcP d) (hηE d) A T hAP hTP)

end Erdos3

end

section

namespace Erdos3

def booleanMinorLogEnvelope {A : Type*} [Semiring A] (d : ℕ) (t : A) : A :=
  (d : A) * d + d * t + 2 + d * d *
    (d * d * (d + 1 : A) ^ 2 + 3 * d + (d + 1) + d * (8 + (d + 1)) + 1 + t + 2)

def booleanInverseLogEnvelope {A : Type*} [Semiring A] (d : ℕ) (t : A) : A :=
  d + (d : A) ^ 2 + d * (t + d + d * d) + booleanMinorLogEnvelope d t

def booleanDerivativeLogEnvelope {A : Type*} [Semiring A] (d : ℕ) (t : A) : A :=
  t * d * (d + 1) + d + (t + 2 * d + (d : A) * d)

def booleanWeightLogEnvelope {A : Type*} [Semiring A] (d : ℕ) (t : A) : A :=
  (t + 3 * d + 1 + ((d + 1 : A) ^ 2 + 2 * d + 2) + 2 * (t * d) + t + 1) +
    (t * d * (d + 1) + t + booleanMinorLogEnvelope d t +
      (t * d * (d + 1) + (d : A) ^ 2 + d + (t + 2 * d + d * d) +
        d * (t + d + d * d + 1))) + 1

theorem booleanAxisLogEnvelopes_nonneg (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ booleanMinorLogEnvelope d t ∧ 0 ≤ booleanInverseLogEnvelope d t ∧
      0 ≤ booleanDerivativeLogEnvelope d t ∧ 0 ≤ booleanWeightLogEnvelope d t := by
  dsimp only [booleanMinorLogEnvelope, booleanInverseLogEnvelope,
    booleanDerivativeLogEnvelope, booleanWeightLogEnvelope]
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

theorem canonicalBooleanMinorLog_le_envelope (O α : Type*) [Fintype O] [Fintype α]
    (d h : ℕ) (hO : Fintype.card O ≤ d) (hα : Fintype.card α ≤ d) (hh : h ≤ d)
    (hN : cubeMinorVariableCount O α h ≤ d) (hdegree : cubeMinorDegree O h ≤ d)
    {P E t : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hPt : P ≤ t) (hEt : E ≤ t) :
    canonicalBooleanMinorLog O α h P E ≤ booleanMinorLogEnvelope d t := by
  have ht := hP.trans hPt
  have hOr : (Fintype.card O : ℝ) ≤ d := Nat.cast_le.mpr hO
  have hαr : (Fintype.card α : ℝ) ≤ d := Nat.cast_le.mpr hα
  have hhr : (h : ℝ) ≤ d := Nat.cast_le.mpr hh
  have hNr : (cubeMinorVariableCount O α h : ℝ) ≤ d := Nat.cast_le.mpr hN
  have hdr : (cubeMinorDegree O h : ℝ) ≤ d := Nat.cast_le.mpr hdegree
  simp only [canonicalBooleanMinorLog, cubeMinorThresholdLog, cubeMinorScaleLog,
    cubeMinorConstantLog, booleanMinorLogEnvelope, Nat.cast_mul, Nat.cast_one]
  gcongr

theorem booleanAxisLogs_le_envelopes (B O α : Type*) [Fintype B] [Fintype O] [Fintype α]
    (d h : ℕ) (hO : Fintype.card O ≤ d) (hα : Fintype.card α ≤ d) (hh : h ≤ d)
    (hN : cubeMinorVariableCount O α h ≤ d) (hdegree : cubeMinorDegree O h ≤ d)
    {P E t : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) (hPt : P ≤ t) (hEt : E ≤ t)
    (hB : (Fintype.card B : ℝ) ≤ t) :
    productMinorInverseLog (Fintype.card O) (Fintype.card α) h P
        (canonicalBooleanMinorLog O α h P E) ≤ booleanInverseLogEnvelope d t ∧
      productMinorDerivativeLog (Fintype.card (BlockParameter B (Fin h) α))
        (Fintype.card O) (Fintype.card α) h P ≤ booleanDerivativeLogEnvelope d t ∧
      booleanAxisWeightLog B O α h P E ≤ booleanWeightLogEnvelope d t := by
  have ht := hP.trans hPt
  have hOr : (Fintype.card O : ℝ) ≤ d := Nat.cast_le.mpr hO
  have hαr : (Fintype.card α : ℝ) ≤ d := Nat.cast_le.mpr hα
  have hhr : (h : ℝ) ≤ d := Nat.cast_le.mpr hh
  have hsub : ((Fintype.card O - 1 : ℕ) : ℝ) ≤ d := Nat.cast_le.mpr ((Nat.sub_le _ _).trans hO)
  have hminor := canonicalBooleanMinorLog_le_envelope O α d h hO hα hh hN hdegree hP hE hPt hEt
  have hprod : (Fintype.card (B × Fin h) : ℝ) ≤ t * d := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using
      mul_le_mul hB hhr (Nat.cast_nonneg h) ht
  have hblock : (Fintype.card (BlockParameter B (Fin h) α) : ℝ) ≤ t * d * (d + 1) := by
    simp only [BlockParameter, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ t * ((d : ℝ) * (d + 1)) := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [productMinorInverseLog, productMinorEntryLog, booleanInverseLogEnvelope]
    gcongr
  · dsimp only [productMinorDerivativeLog, productMinorPartialLog, booleanDerivativeLogEnvelope]
    gcongr
  · dsimp only [booleanAxisWeightLog, scalarCubeDerivativeLog, scalarCubeBoundaryLog,
      productMinorDeterminantLog, productMinorPartialLog, productMinorEntryLog, booleanWeightLogEnvelope]
    gcongr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SmallAffinePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem monomialArrayPolynomial_indexed_split {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (he : Function.Injective e)
    (principal : B → K →₀ ℕ) (hp : Function.Injective principal) (hp0 : ∀ b, principal b ≠ 0)
    (index : B → C) (hindex : ∀ b, e (index b) = principal b) (a : C → ℝ) :
    monomialArrayPolynomial e a = MvPolynomial.C ((monomialArrayPolynomial e a).coeff 0) +
      (∑ b, MvPolynomial.monomial (principal b) (a (index b))) +
      ∑ j ∈ nonprincipalCoefficientSlots e principal, MvPolynomial.monomial (e j) (a j) := by
  classical
  have hS : (monomialArrayPolynomial e a).support ⊆ monomialExponentSet e := by
    intro m hm
    obtain ⟨j, rfl⟩ := monomialArrayPolynomial_support_subset e a hm
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hs := polynomial_coefficient_split_principal_on (monomialArrayPolynomial e a)
    (monomialExponentSet e) hS principal hp hp0
  rw [← nonprincipalCoefficientSlots_sum e he principal] at hs
  have hc (b) : (monomialArrayPolynomial e a).coeff (principal b) = a (index b) := by
    rw [← hindex b]
    exact monomialArrayPolynomial_coeff e he a (index b)
  simpa only [hc, monomialArrayPolynomial_coeff e he] using hs

theorem nonprincipalDilation_constant_coeff {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (principal : B → K →₀ ℕ) (t : ℝ) (a : C → ℝ) :
    (monomialArrayPolynomial e (fun j => nonprincipalDilation e principal t j*a j)).coeff 0 =
      (monomialArrayPolynomial e a).coeff 0 := by
  classical
  simp only [monomialArrayPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : e j = 0
  · simp only [hj, ite_true, nonprincipalDilation_zero e principal t j hj, one_mul]
  · simp only [hj, ite_false]

theorem monomialArrayPolynomial_dilated_split {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (he : Function.Injective e)
    (principal : B → K →₀ ℕ) (hp : Function.Injective principal) (hp0 : ∀ b, principal b ≠ 0)
    (index : B → C) (hindex : ∀ b, e (index b) = principal b) (t : ℝ) (a : C → ℝ) :
    monomialArrayPolynomial e (fun j => nonprincipalDilation e principal t j*a j) =
      MvPolynomial.C ((monomialArrayPolynomial e a).coeff 0) +
      (∑ b, MvPolynomial.monomial (principal b) (a (index b))) +
      ∑ j ∈ nonprincipalCoefficientSlots e principal, MvPolynomial.monomial (e j) (t*a j) := by
  have hs := monomialArrayPolynomial_indexed_split e he principal hp hp0 index hindex
    (fun j => nonprincipalDilation e principal t j*a j)
  rw [nonprincipalDilation_constant_coeff] at hs
  have hpv (b) : nonprincipalDilation e principal t (index b)*a (index b) = a (index b) := by
    rw [nonprincipalDilation_principal e principal t (index b) b (hindex b), one_mul]
  simp_rw [hpv] at hs
  rw [hs]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [nonprincipalDilation_mem e principal t j hj]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem monomialArrayPolynomial_affine_dilated_split {C B K : Type*} [Fintype C] [Fintype B]
    (e : C → K →₀ ℕ) (he : Function.Injective e)
    (principal : B → K →₀ ℕ) (hp : Function.Injective principal) (hp0 : ∀ b, principal b ≠ 0)
    (index : B → C) (hindex : ∀ b, e (index b) = principal b) (t : ℝ) (c w r : C → ℝ) :
    monomialArrayPolynomial e (fun j => nonprincipalDilation e principal t j*c j +
      (nonprincipalDilation e principal t j*w j)*r j) =
      MvPolynomial.C ((monomialArrayPolynomial e (fun j => c j+w j*r j)).coeff 0) +
      (∑ b, MvPolynomial.monomial (principal b) (c (index b)+w (index b)*r (index b))) +
      ∑ j ∈ nonprincipalCoefficientSlots e principal, MvPolynomial.monomial (e j) (t*(c j+w j*r j)) := by
  have ha : (fun j => nonprincipalDilation e principal t j*c j +
      (nonprincipalDilation e principal t j*w j)*r j) =
      (fun j => nonprincipalDilation e principal t j*(c j+w j*r j)) := by
    funext j
    ring
  rw [ha]
  exact monomialArrayPolynomial_dilated_split e he principal hp hp0 index hindex t _

theorem rawProductArrayPolynomial_affine_auxiliary {D G Z : Type*}
    {B C : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (C d)]
    (h : D → ℕ) (hh : ∀ d, 0 < h d) (e : ∀ d, C d → SamplerTupleIndex G B h →₀ ℕ)
    (he : ∀ d, Function.Injective (e d)) (index : ∀ d, B d → C d)
    (hindex : ∀ d b, e d (index d b) = canonicalPrincipalExponent h d b)
    (t : ℝ) (c w r : ∀ d, C d → ℝ) (z : Z → ℝ) (d : D) :
    rawProductArrayPolynomial h
      (fun d => nonprincipalCoefficientSlots (e d) (canonicalPrincipalExponent h d)) e
      (fun d b v => .inr ⟨d, b, v⟩)
      (fun d b => c d (index d b)+w d (index d b)*r d (index d b))
      (fun d j => t * (affineCoefficientAllowance (c d j) (w d j) *
        affineAuxiliaryVariables c w z r (affineAuxiliaryCoefficient d j)))
      (fun d => (monomialArrayPolynomial (e d) (fun j => c d j+w d j*r d j)).coeff 0) d =
      monomialArrayPolynomial (e d) (fun j =>
        nonprincipalDilation (e d) (canonicalPrincipalExponent h d) t j*c d j +
          (nonprincipalDilation (e d) (canonicalPrincipalExponent h d) t j*w d j)*r d j) := by
  have hs := monomialArrayPolynomial_affine_dilated_split (e d) (he d)
    (canonicalPrincipalExponent h d) (canonicalPrincipalExponent_injective h d (hh d))
    (canonicalPrincipalExponent_ne_zero h d (hh d)) (index d) (hindex d) t (c d) (w d) (r d)
  simpa only [rawProductArrayPolynomial, canonicalPrincipalExponent, productBlockExponent_monomial,
    affineAuxiliaryVariables_coefficient] using hs.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.BooleanInputLogBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

variable {D α : Type*} [Fintype D] [Fintype α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def jointBooleanTranslationLog (h : D → ℕ) (P E : ℝ) : ℝ :=
  Fintype.card (Σ d, O d)+Fintype.card (JointBlockParameter B h α)+
    3*jointBooleanInverseLog (O := O) (α := α) h P E+
    jointBooleanDerivativeLog (B := B) (O := O) (α := α) h P+
    jointBooleanWeightLog (B := B) (O := O) (α := α) h P E+1

noncomputable def jointBooleanPerturbationLog (h : D → ℕ) (P E : ℝ) : ℝ :=
  Fintype.card (JointBlockParameter B h α)+
    3*jointBooleanInverseLog (O := O) (α := α) h P E+
    jointBooleanDerivativeLog (B := B) (O := O) (α := α) h P+
    jointBooleanWeightLog (B := B) (O := O) (α := α) h P E+6

theorem jointBooleanTranslationLog_nonneg (h : D → ℕ) {P E : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ jointBooleanTranslationLog (B := B) (O := O) (α := α) h P E := by
  have := jointBooleanInverseLog_nonneg (O := O) (α := α) h hP hE
  have := jointBooleanDerivativeLog_nonneg (B := B) (O := O) (α := α) h hP
  have := jointBooleanWeightLog_nonneg (B := B) (O := O) (α := α) h hP hE
  unfold jointBooleanTranslationLog
  positivity

theorem jointBooleanPerturbationLog_nonneg (h : D → ℕ) {P E : ℝ}
    (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E := by
  have := jointBooleanInverseLog_nonneg (O := O) (α := α) h hP hE
  have := jointBooleanDerivativeLog_nonneg (B := B) (O := O) (α := α) h hP
  have := jointBooleanWeightLog_nonneg (B := B) (O := O) (α := α) h hP hE
  unfold jointBooleanPerturbationLog
  positivity

variable [DecidableEq α] [∀ d, Nonempty (O d)]

theorem jointBooleanRegularizationBudget_le_exp (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C η : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (hη : ∀ d, 0 < η d) {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hηE : ∀ d, (η d)⁻¹ ≤ Real.exp E) (A T : ℝ≥0)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P) :
    (jointBooleanRegularizationBudget (B := B) (O := O) (α := α) h c₀ C A T η : ℝ) ≤
      Real.exp (jointBooleanTranslationLog (B := B) (O := O) (α := α) h P E) := by
  have hK := jointBooleanInverseBudget_canonical_le_exp (O := O) (α := α)
    h hh c₀ C η hc₀ hC hη hP hE hcP hCP hηE
  have hH := jointBooleanDerivativeBudget_le_exp (B := B) (O := O) (α := α) h C hC hP hCP
  have hS := jointBooleanWeightBudget_canonical_le_exp (B := B) (O := O) (α := α)
    h hh c₀ C η hc₀ hC hη hP hE hcP hCP hηE A T hAP hTP
  have hS0 := jointBooleanWeightBudget_nonneg (B := B) (O := O) (α := α) h C hC A T
    (fun d _ => scalarCubeProductBoundaryRadius (B d × Fin (h d)) α (η d/2))
    (fun d _ => (scalarCubeProductBoundaryRadius_pos (B d × Fin (h d)) α (half_pos (hη d))).le)
    (fun d => canonicalCubeMinorThreshold Unit (O d) α (h d) (c₀ d) (η d))
    (fun d => (canonicalCubeMinorThreshold_pos Unit (O d) α (hh d) (hc₀ d) (hη d)).le)
  unfold jointBooleanRegularizationBudget jointBooleanTranslationBudget
  apply coe_toNNReal_le_exp
  exact translationDivergence_le_exp _ _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hS0
    (jointBooleanInverseLog_nonneg (O := O) (α := α) h hP hE)
    (jointBooleanDerivativeLog_nonneg (B := B) (O := O) (α := α) h hP)
    (jointBooleanWeightLog_nonneg (B := B) (O := O) (α := α) h hP hE) hK hH hS

theorem booleanToleranceDivergence_le_exp (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    {ε P E : ℝ} (hε : 0 < ε) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hηE : ((ε/4)/((Fintype.card D : ℝ)+1))⁻¹ ≤ Real.exp E) (A T : ℝ≥0)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P) :
    booleanToleranceDivergence (B := B) (O := O) (α := α) h c₀ C A T ε ≤
      Real.exp (jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E) := by
  let η : D → ℝ := fun _ => (ε/4)/((Fintype.card D : ℝ)+1)
  have hη : ∀ d, 0 < η d := by intro d; dsimp [η]; positivity
  have hK := jointBooleanInverseBudget_canonical_le_exp (O := O) (α := α)
    h hh c₀ C η hc₀ hC hη hP hE hcP hCP (fun _ => hηE)
  have hH := jointBooleanDerivativeBudget_le_exp (B := B) (O := O) (α := α) h C hC hP hCP
  have hS := jointBooleanWeightBudget_canonical_le_exp (B := B) (O := O) (α := α)
    h hh c₀ C η hc₀ hC hη hP hE hcP hCP (fun _ => hηE) A T hAP hTP
  have hS0 := jointBooleanWeightBudget_nonneg (B := B) (O := O) (α := α) h C hC A T
    (booleanToleranceBoundary (B := B) (α := α) h ε)
    (fun d i => (booleanToleranceBoundary_pos h hε d i).le)
    (booleanToleranceMinor (O := O) (α := α) h c₀ ε)
    (fun d => (booleanToleranceMinor_pos h hh c₀ hc₀ hε d).le)
  exact perturbationDivergence_le_exp _ (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) hS0
    (jointBooleanInverseLog_nonneg (O := O) (α := α) h hP hE)
    (jointBooleanDerivativeLog_nonneg (B := B) (O := O) (α := α) h hP)
    (jointBooleanWeightLog_nonneg (B := B) (O := O) (α := α) h hP hE) hK hH hS

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem dividedAccuracy_inverse_le_exp (d : ℕ) {ε E : ℝ}
    (hε : 0 < ε) (hεE : ε⁻¹ ≤ Real.exp E) :
    (ε/(8*((d : ℝ)+1)))⁻¹ ≤ Real.exp (E+d+3) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    calc
      _ = (2 : ℝ)^3 := by norm_num
      _ ≤ (Real.exp 1)^3 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hd : (d : ℝ)+1 ≤ Real.exp d := Real.add_one_le_exp _
  rw [inv_div, div_eq_mul_inv]
  calc
    _ ≤ (Real.exp 3*Real.exp d)*Real.exp E := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

variable {D α : Type*} [Fintype D] [Fintype α]
  {B O : D → Type*} [∀ d, Fintype (B d)] [∀ d, Fintype (O d)]

noncomputable def affineComparisonInputLog (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) (P E : ℝ) : ℝ :=
  let E' := E+Fintype.card D+3
  jointBooleanTranslationLog (B := B) (O := O) (α := α) h P E'+
    jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E'+
    booleanToleranceC2Log (B := B) (α := α) Z h degree P+
    jointBooleanInverseLog (O := O) (α := α) h P E'+Fintype.card (Σ d, O d)+E+3

theorem affineComparisonInputLog_nonneg (Z : Type*) [Fintype Z]
    (h : D → ℕ) (degree : ℕ) {P E : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E) :
    0 ≤ affineComparisonInputLog (B := B) (O := O) (α := α) Z h degree P E := by
  have hE' : 0 ≤ E+Fintype.card D+3 := by positivity
  have := jointBooleanTranslationLog_nonneg (B := B) (O := O) (α := α) h hP hE'
  have := jointBooleanPerturbationLog_nonneg (B := B) (O := O) (α := α) h hP hE'
  have := booleanToleranceC2Log_nonneg (B := B) (α := α) Z h degree hP
  have := jointBooleanInverseLog_nonneg (O := O) (α := α) h hP hE'
  unfold affineComparisonInputLog
  positivity

theorem affineComparisonInputLog_bounds [DecidableEq α] [∀ d, Nonempty (O d)]
    (Z : Type*) [Fintype Z] (h : D → ℕ) (hh : ∀ d, 0 < h d)
    (c₀ C : D → ℝ) (hc₀ : ∀ d, 0 < c₀ d) (hC : ∀ d, 0 ≤ C d)
    (A T : ℝ≥0) (degree : ℕ) {Csum Wsum ε P E : ℝ}
    (hCsum : 0 ≤ Csum) (hWsum : 0 ≤ Wsum) (hε : 0 < ε) (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hcP : ∀ d, (c₀ d)⁻¹ ≤ Real.exp P) (hCP : ∀ d, C d ≤ Real.exp P)
    (hAP : (A : ℝ) ≤ Real.exp P) (hTP : (T : ℝ) ≤ Real.exp P)
    (hCsumP : Csum ≤ Real.exp P) (hWsumP : Wsum ≤ Real.exp P) (hεE : ε⁻¹ ≤ Real.exp E) :
    let P' := affineComparisonInputLog (B := B) (O := O) (α := α) Z h degree P E
    (jointBooleanRegularizationBudget (B := B) (O := O) (α := α) h c₀ C A T
      (fun _ => (ε/2)/(4*((Fintype.card D : ℝ)+1))) : ℝ) ≤ Real.exp P' ∧
    (Fintype.card (Σ d, O d) : ℝ) ≤ Real.exp P' ∧
    (jointBooleanInverseBudget (O := O) (α := α) h C
      (booleanToleranceMinor (O := O) (α := α) h c₀ (ε/2)) : ℝ) ≤ Real.exp P' ∧
    booleanToleranceC2 (B := B) (α := α) Z h degree Csum Wsum ≤ Real.exp P' ∧
    booleanToleranceDivergence (B := B) (O := O) (α := α) h c₀ C A T (ε/2) ≤ Real.exp P' ∧
    (ε/4)⁻¹ ≤ Real.exp P' := by
  let E' := E+Fintype.card D+3
  have hE' : 0 ≤ E' := by dsimp [E']; positivity
  have hL0 := jointBooleanTranslationLog_nonneg (B := B) (O := O) (α := α) h hP hE'
  have hQ0 := jointBooleanPerturbationLog_nonneg (B := B) (O := O) (α := α) h hP hE'
  have hM0 := booleanToleranceC2Log_nonneg (B := B) (α := α) Z h degree hP
  have hK0 := jointBooleanInverseLog_nonneg (O := O) (α := α) h hP hE'
  have hη : 0 < (ε/2)/(4*((Fintype.card D : ℝ)+1)) := by positivity
  have hηE : ((ε/2)/(4*((Fintype.card D : ℝ)+1)))⁻¹ ≤ Real.exp E' := by
    have heq : (ε/2)/(4*((Fintype.card D : ℝ)+1)) = ε/(8*((Fintype.card D : ℝ)+1)) := by
      simp only [div_mul_eq_div_div]; ring
    rw [heq]
    exact dividedAccuracy_inverse_le_exp _ hε hεE
  have hsplit : (ε/2)/4/((Fintype.card D : ℝ)+1) = (ε/2)/(4*((Fintype.card D : ℝ)+1)) := by
    rw [div_mul_eq_div_div]
  have htailE : ((ε/2)/4/((Fintype.card D : ℝ)+1))⁻¹ ≤ Real.exp E' := by rwa [hsplit]
  have hL := jointBooleanRegularizationBudget_le_exp (B := B) (O := O) (α := α)
    h hh c₀ C (fun _ => (ε/2)/(4*((Fintype.card D : ℝ)+1))) hc₀ hC (fun _ => hη)
    hP hE' hcP hCP (fun _ => hηE) A T hAP hTP
  have hK := jointBooleanInverseBudget_canonical_le_exp (O := O) (α := α)
    h hh c₀ C (fun _ => (ε/2)/4/((Fintype.card D : ℝ)+1)) hc₀ hC
    (fun _ => by rw [hsplit]; exact hη) hP hE' hcP hCP (fun _ => htailE)
  have hM := booleanToleranceC2_le_exp (B := B) (α := α) Z h degree hCsum hWsum hP hCsumP hWsumP
  have hQ := booleanToleranceDivergence_le_exp (B := B) (O := O) (α := α)
    h hh c₀ C hc₀ hC (half_pos hε) hP hE' hcP hCP htailE A T hAP hTP
  have hm : (Fintype.card (Σ d, O d) : ℝ) ≤ Real.exp (Fintype.card (Σ d, O d) : ℝ) := by
    linarith [Real.add_one_le_exp (Fintype.card (Σ d, O d) : ℝ)]
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ = (2 : ℝ)^2 := by norm_num
      _ ≤ (Real.exp 1)^2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have ha : (ε/4)⁻¹ ≤ Real.exp (E+2) := by
    rw [inv_div, div_eq_mul_inv]
    calc
      _ ≤ Real.exp 2*Real.exp E := by gcongr
      _ = _ := by rw [← Real.exp_add, add_comm]
  dsimp only
  refine ⟨hL.trans ?_, hm.trans ?_, hK.trans ?_, hM.trans ?_, hQ.trans ?_, ha.trans ?_⟩ <;>
    apply Real.exp_le_exp.mpr <;> unfold affineComparisonInputLog <;> change _ ≤
      jointBooleanTranslationLog (B := B) (O := O) (α := α) h P E'+
        jointBooleanPerturbationLog (B := B) (O := O) (α := α) h P E'+
        booleanToleranceC2Log (B := B) (α := α) Z h degree P+
        jointBooleanInverseLog (O := O) (α := α) h P E'+Fintype.card (Σ d, O d)+E+3 <;>
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Σ d, O d))]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PatchKernelGridBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def patchKernelGridRadius (N : ℕ) : ℝ≥0 := 1 / (2 * N)

theorem patchKernelGridRadius_pos {N : ℕ} (hN : 0 < N) : 0 < patchKernelGridRadius N := by
  have : (0 : ℝ≥0) < N := by exact_mod_cast hN
  unfold patchKernelGridRadius
  positivity

theorem patchKernelGridRadius_small {N : ℕ} (hN : 8 ≤ N) :
    2 * (patchKernelGridRadius N : ℝ) ≤ 1 / 8 := by
  have hNr : (8 : ℝ) ≤ N := by exact_mod_cast hN
  simp only [patchKernelGridRadius, NNReal.coe_div, NNReal.coe_mul,
    NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_natCast]
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
  field_simp
  linarith

noncomputable def gridPatchKernel (d N : ℕ) (hN : 8 ≤ N)
    (i : Fin d → Fin (N + 1)) : PatchKernel d where
  value x := regularizedTentPartition (uniformBoxGrid (1 / 4) N)
    (patchKernelGridRadius N) i (x + uniformBoxGrid (1 / 4) N i)
  nonneg x := (regularizedTentPartition_range _ (patchKernelGridRadius_pos (N := N) (by omega)) _ _).1
  le_one x := (regularizedTentPartition_range _ (patchKernelGridRadius_pos (N := N) (by omega)) _ _).2
  support x hx j := by
    have hnear : dist (x + uniformBoxGrid (1 / 4) N i) (uniformBoxGrid (1 / 4) N i) <
        2 * (patchKernelGridRadius N : ℝ) := by
      by_contra! hfar
      exact hx (regularizedTentPartition_zero _ _ _ _ hfar)
    have hj := dist_le_pi_dist (x + uniformBoxGrid (1 / 4) N i) (uniformBoxGrid (1 / 4) N i) j
    simp only [Real.dist_eq, Pi.add_apply, add_sub_cancel_right] at hj
    exact (hj.trans hnear.le).trans ((patchKernelGridRadius_small hN).trans (by norm_num))
  lip := (2 * ((N + 1) ^ d : ℕ) + 1) / patchKernelGridRadius N
  lipschitz := by
    have h := (regularizedTentPartition_lipschitz (uniformBoxGrid (ι := Fin d) (1 / 4) N)
      (patchKernelGridRadius_pos (N := N) (by omega)) i).comp
      (isometry_add_right (uniformBoxGrid (1 / 4) N i)).lipschitzWith
    simpa only [Fintype.card_fun, Fintype.card_fin, mul_one, Function.comp_def] using h

theorem gridPatchKernel_translate (d N : ℕ) (hN : 8 ≤ N)
    (i : Fin d → Fin (N + 1)) (x : Fin d → ℝ) :
    (gridPatchKernel d N hN i).value (x - uniformBoxGrid (1 / 4) N i) =
      regularizedTentPartition (uniformBoxGrid (1 / 4) N) (patchKernelGridRadius N) i x := by
  simp only [gridPatchKernel, sub_add_cancel]

theorem gridPatchKernel_original_support {d N : ℕ} (hN : 8 ≤ N)
    (i : Fin d → Fin (N + 1)) (x : Fin d → ℝ)
    (hx : regularizedTentPartition (uniformBoxGrid (1 / 4) N) (patchKernelGridRadius N) i x ≠ 0)
    (j : Fin d) : |x j| ≤ 3 / 8 := by
  have hnear : dist x (uniformBoxGrid (1 / 4) N i) < 2 * (patchKernelGridRadius N : ℝ) := by
    by_contra! hfar
    exact hx (regularizedTentPartition_zero _ _ _ _ hfar)
  have hcoord := dist_le_pi_dist x (uniformBoxGrid (1 / 4) N i) j
  rw [Real.dist_eq] at hcoord
  have hcenter := uniformBoxGrid_mem (by norm_num : (0 : ℝ) ≤ 1 / 4) (by omega : 0 < N) i j
  have htriangle : |x j| ≤ |x j - uniformBoxGrid (1 / 4) N i j| +
      |uniformBoxGrid (1 / 4) N i j| := by
    simpa only [sub_add_cancel] using
      abs_add_le (x j - uniformBoxGrid (1 / 4) N i j) (uniformBoxGrid (1 / 4) N i j)
  linarith [patchKernelGridRadius_small hN]

theorem PatchKernel.grid_approx {d N : ℕ} (Φ : PatchKernel d) (hN : 8 ≤ N) (x : Fin d → ℝ) :
    |Φ.value x - ∑ i : Fin d → Fin (N + 1),
      Φ.value (uniformBoxGrid (1 / 4) N i) *
        regularizedTentPartition (uniformBoxGrid (1 / 4) N) (patchKernelGridRadius N) i x| ≤
      2 * Φ.lip * (patchKernelGridRadius N : ℝ) := by
  have hcover (y : Fin d → ℝ) (hy : Φ.value y ≠ 0) :=
    exists_uniformBoxGrid_approx (by norm_num : (0 : ℝ) < 1 / 4) (by omega : 0 < N) y (Φ.support y hy)
  have hr : (patchKernelGridRadius N : ℝ) = 2 * (1 / 4 : ℝ) / N := by
    simp only [patchKernelGridRadius, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_natCast]
    ring
  have h := regularizedTentPartition_approx (uniformBoxGrid (1 / 4) N)
    (show 0 < (patchKernelGridRadius N : ℝ) from patchKernelGridRadius_pos (N := N) (by omega))
    Φ.value Φ.lipschitz (fun y hy => by rw [hr]; exact hcover y hy) x
  simpa only [mul_comm] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_positive_combination_term {I : Type*} [Fintype I] [Nonempty I]
    (c a : I → ℝ) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) (hsum : δ ≤ ∑ i, c i * a i) :
    ∃ i, δ / Fintype.card I ≤ a i := by
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hmean : δ / Fintype.card I ≤ 𝔼 i, c i * a i := by
    rw [Fintype.expect_eq_sum_div_card]
    exact div_le_div_of_nonneg_right hsum hn.le
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty hmean
  have ha : 0 ≤ a i := by
    by_contra! hneg
    have hmul := mul_nonpos_of_nonneg_of_nonpos (hc i).1 hneg.le
    linarith [div_pos hδ hn]
  exact ⟨i, hi.trans (mul_le_of_le_one_left ha (hc i).2)⟩

namespace PolynomialPatch

variable {X : Type*} {s d N : ℕ}

noncomputable def gridKernelReplacement (A : PolynomialPatch X s d) (hN : 8 ≤ N)
    (i : Fin d → Fin (N + 1)) : PolynomialPatch X s d :=
  A.shiftedKernel (uniformBoxGrid (1 / 4) N i) (gridPatchKernel d N hN i)

theorem gridKernelReplacement_value (A : PolynomialPatch X s d) (hN : 8 ≤ N)
    (i : Fin d → Fin (N + 1)) (x : X → ℝ) :
    (A.gridKernelReplacement hN i).value x = ∑' z,
      regularizedTentPartition (uniformBoxGrid (1 / 4) N) (patchKernelGridRadius N) i
        ((A.form.slots x).residual z) := by
  simp only [gridKernelReplacement, shiftedKernel_value, gridPatchKernel_translate]

theorem gridKernelReplacement_approx (A : PolynomialPatch X s d) (hN : 8 ≤ N)
    (x : X → ℝ) :
    |A.value x - ∑ i : Fin d → Fin (N + 1),
      A.kernel.value (uniformBoxGrid (1 / 4) N i) * (A.gridKernelReplacement hN i).value x| ≤
      2 * A.kernel.lip * (patchKernelGridRadius N : ℝ) := by
  have h := (A.form.slots x).tsum_approx_finite_family A.kernel.value
    (regularizedTentPartition (uniformBoxGrid (1 / 4) N) (patchKernelGridRadius N))
    (fun i => A.kernel.value (uniformBoxGrid (1 / 4) N i))
    (R := 3 / 8) (by norm_num) (by positivity)
    (fun y hy j => (A.kernel.support y hy j).trans (by norm_num))
    (fun i y hy j => gridPatchKernel_original_support hN i y hy j)
    (A.kernel.grid_approx hN)
  simp_rw [gridKernelReplacement_value]
  exact h

theorem gridKernelReplacement_score (A : PolynomialPatch X s d) (hN : 8 ≤ N)
    {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
    (point : Ω → X → ℝ) (score : Ω → ℝ) (hscore : ∀ x, |score x| ≤ 1) :
    p.mean (fun x => score x * A.value (point x)) - 2 * A.kernel.lip * (patchKernelGridRadius N : ℝ) ≤
      ∑ i : Fin d → Fin (N + 1), A.kernel.value (uniformBoxGrid (1 / 4) N i) *
        p.mean (fun x => score x * (A.gridKernelReplacement hN i).value (point x)) := by
  let c := fun i : Fin d → Fin (N + 1) => A.kernel.value (uniformBoxGrid (1 / 4) N i)
  let g := fun x => ∑ i : Fin d → Fin (N + 1), c i * (A.gridKernelReplacement hN i).value (point x)
  have hpoint (x) : score x * A.value (point x) ≤ score x * g x +
      2 * A.kernel.lip * (patchKernelGridRadius N : ℝ) := by
    have hbound : |score x * (A.value (point x) - g x)| ≤
        2 * A.kernel.lip * (patchKernelGridRadius N : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hscore x) (abs_nonneg _)).trans
        (by simpa only [one_mul, g, c] using A.gridKernelReplacement_approx hN (point x))
    linarith [le_abs_self (score x * (A.value (point x) - g x))]
  have hmean := p.mean_mono hpoint
  rw [p.mean_add, p.mean_const] at hmean
  have hidentity : p.mean (fun x => score x * g x) =
      ∑ i, c i * p.mean (fun x => score x * (A.gridKernelReplacement hN i).value (point x)) := by
    dsimp only [g]
    simp_rw [Finset.mul_sum]
    rw [p.mean_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← p.mean_const_mul]
    congr 1
    funext x
    ring
  rw [hidentity] at hmean
  exact (sub_le_iff_le_add).mpr hmean

theorem exists_gridKernelReplacement_score (A : PolynomialPatch X s d) (hN : 8 ≤ N)
    {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
    (point : Ω → X → ℝ) (score : Ω → ℝ) (hscore : ∀ x, |score x| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hpositive : δ ≤ p.mean (fun x => score x * A.value (point x)))
    (hmesh : 2 * A.kernel.lip * (patchKernelGridRadius N : ℝ) ≤ δ / 2) :
    ∃ i : Fin d → Fin (N + 1), δ / (2 * ((N + 1 : ℕ) : ℝ) ^ d) ≤
      p.mean (fun x => score x * (A.gridKernelReplacement hN i).value (point x)) := by
  have h := A.gridKernelReplacement_score hN p point score hscore
  have hs : δ / 2 ≤ ∑ i : Fin d → Fin (N + 1),
      A.kernel.value (uniformBoxGrid (1 / 4) N i) *
        p.mean (fun x => score x * (A.gridKernelReplacement hN i).value (point x)) := by linarith
  obtain ⟨i, hi⟩ := exists_positive_combination_term _ _
    (fun i => ⟨A.kernel.nonneg _, A.kernel.le_one _⟩) (by positivity : 0 < δ / 2) hs
  refine ⟨i, ?_⟩
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, div_div] using hi

end PolynomialPatch
end Erdos3

end

section

namespace Erdos3

open scoped NNReal

theorem exists_patch_kernel_mesh (d : ℕ) {L p : ℝ} (hp : 0 ≤ p) (hL : 0 ≤ L)
    (hd : (d : ℝ) ≤ p) (hLp : L ≤ Real.exp p) :
    ∃ N : ℕ, 8 ≤ N ∧ ((N + 1 : ℕ) : ℝ) ≤ Real.exp (2 * p + 10) ∧
      2 * L * (patchKernelGridRadius N : ℝ) ≤ Real.exp (-p) / 2 ∧
      (((N + 1) ^ d : ℕ) : ℝ) ≤ Real.exp ((p + 1) * (2 * p + 11)) ∧
      (((2 * ((N + 1) ^ d : ℕ) + 1) / patchKernelGridRadius N : ℝ≥0) : ℝ) ≤
        Real.exp (2 * ((p + 1) * (2 * p + 11)) + 2) := by
  let b := 2 * p + 8
  let N := ⌈Real.exp b⌉₊
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hNlo : Real.exp b ≤ (N : ℝ) := Nat.le_ceil _
  have h8 : (8 : ℝ) ≤ N := by
    have hexp : (8 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    exact (hexp.trans (Real.exp_le_exp.mpr (by dsimp only [b]; linarith))).trans hNlo
  have hN : 8 ≤ N := by exact_mod_cast h8
  have hNhi : ((N + 1 : ℕ) : ℝ) ≤ Real.exp (b + 2) := by
    have hc := (Nat.ceil_lt_add_one (Real.exp_nonneg b)).le
    have h1 := Real.one_le_exp hb
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    rw [Real.exp_add]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left h3 (Real.exp_nonneg b)
    dsimp only [N] at *
    linarith
  have hbound : ((N + 1 : ℕ) : ℝ) ≤ Real.exp (2 * p + 10) := by
    convert hNhi using 1; dsimp only [b]; congr 1; ring
  have herr : L / N ≤ Real.exp (-p - 8) := by
    calc
      L / N ≤ L / Real.exp b := div_le_div_of_nonneg_left hL (Real.exp_pos b) hNlo
      _ ≤ Real.exp p / Real.exp b := div_le_div_of_nonneg_right hLp (Real.exp_nonneg b)
      _ = Real.exp (-p - 8) := by
        rw [← Real.exp_sub]
        congr 1
        dsimp only [b]
        ring
  have h8exp : (2 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
  have hinv : Real.exp (-8 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h8exp
  have haccuracy : 2 * L * (patchKernelGridRadius N : ℝ) ≤ Real.exp (-p) / 2 := by
    have heq : 2 * L * (patchKernelGridRadius N : ℝ) = L / N := by
      simp only [patchKernelGridRadius, NNReal.coe_div, NNReal.coe_mul,
        NNReal.coe_one, NNReal.coe_ofNat, NNReal.coe_natCast]
      ring
    rw [heq]
    apply herr.trans
    rw [sub_eq_add_neg, Real.exp_add]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg (-p))
  let q := (p + 1) * (2 * p + 11)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq2 : 2 * p + 11 ≤ q := by dsimp only [q]; nlinarith
  have hcount : (((N + 1) ^ d : ℕ) : ℝ) ≤ Real.exp q := by
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (by positivity) hbound d).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 2 * p + 10)
    dsimp only [q]
    nlinarith
  have hradius : 1 / (patchKernelGridRadius N : ℝ) ≤ Real.exp q := by
    have heq : 1 / (patchKernelGridRadius N : ℝ) = 2 * (N : ℝ) := by
      simp [patchKernelGridRadius]
    rw [heq]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc
      _ ≤ 2 * ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ Real.exp 1 * Real.exp (2 * p + 10) := mul_le_mul h2 hbound (by positivity) (Real.exp_nonneg _)
      _ = Real.exp (2 * p + 11) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr hq2
  exact ⟨N, hN, hbound, haccuracy, hcount,
    metricPartition_constant_le_exp ((N + 1) ^ d) (patchKernelGridRadius N) hq hcount hradius⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.RepresentativeWindowTransport
noncomputable section
namespace OAI

section

namespace Erdos3.RepresentativeWindow

open MvPolynomial
open scoped BigOperators

theorem patch_weighted_value {σ : Type*} {N : ℕ} [NeZero N]
    (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (P : MvPolynomial σ ℝ) (hP : P ∈ weightedSupportLE (fun _ => 1) 1)
    (t : σ → ℝ) (a : ℤ) (he : aeval t P = (a : ℝ) / N) (F : ℤ → ℝ) :
    (∑' b : Fin 1 → ℤ, (w.patch s hs P hP).kernel.value
      (((w.patch s hs P hP).form.slots t).residual b) * F (a - (N : ℤ) * b 0)) =
      w.value (((a : ZMod N).val : ℝ) / N) * F ((a : ZMod N).val) := by
  have hterm (b : Fin 1 → ℤ) :
      (w.patch s hs P hP).kernel.value (((w.patch s hs P hP).form.slots t).residual b) *
        F (a - (N : ℤ) * b 0) =
      (w.patch s hs P hP).kernel.value (((w.patch s hs P hP).form.slots t).residual b) *
        F ((a : ZMod N).val) := by
    by_cases hb : (w.patch s hs P hP).kernel.value
        (((w.patch s hs P hP).form.slots t).residual b) = 0
    · simp only [hb, zero_mul]
    · rw [w.patch_contributing_lift s hs P hP t b hb, he, integer_sub_floor_eq_zmod_val]
  simp_rw [hterm]
  rw [tsum_mul_right]
  change (w.patch s hs P hP).value t * F ((a : ZMod N).val) = _
  rw [w.patch_value s hs P hP t, he, integer_fraction_eq_zmod_val]

variable {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
  [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))

noncomputable def crtPatch (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s) :
    PolynomialPatch J s 1 :=
  w.patch s hs (crtRepresentativePolynomial N hN) (crtRepresentativePolynomial_degree N hN)

theorem crtPatch_value (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s) (u : J → ℤ) :
    (w.crtPatch N hN s hs).value (fun j => (u j : ℝ)) =
      w.value ((((ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j)))).val : ℝ) /
        (∏ j, N j : ℕ)) := by
  rw [crtPatch, w.patch_value, crtRepresentativePolynomial_eval,
    integer_fraction_eq_zmod_val, crtIntegerRepresentative_cast]

theorem crtPatch_value_residues [∀ j, NeZero (N j)] (w : RepresentativeWindow)
    (s : ℕ) (hs : 1 ≤ s) (u : (j : J) → ZMod (N j)) :
    (w.crtPatch N hN s hs).value (fun j => ((u j).val : ℝ)) =
      w.value ((((ZMod.prodEquivPi N hN).symm u).val : ℝ) / (∏ j, N j : ℕ)) := by
  have h := w.crtPatch_value N hN s hs (fun j => ((u j).val : ℤ))
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h

theorem crtPatch_weighted_value (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s)
    (u : J → ℤ) (F : ℤ → ℝ) :
    (∑' b : Fin 1 → ℤ, (w.crtPatch N hN s hs).kernel.value
      (((w.crtPatch N hN s hs).form.slots (fun j => (u j : ℝ))).residual b) *
        F (crtIntegerRepresentative N hN u - (∏ j, N j : ℕ) * b 0)) =
      w.value ((((ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j)))).val : ℝ) /
        (∏ j, N j : ℕ)) *
      F (((ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j)))).val) := by
  have h := w.patch_weighted_value s hs (crtRepresentativePolynomial N hN)
    (crtRepresentativePolynomial_degree N hN) (fun j => (u j : ℝ))
    (crtIntegerRepresentative N hN u) (crtRepresentativePolynomial_eval N hN u) F
  simpa only [crtIntegerRepresentative_cast, crtPatch] using h

omit [NeZero (∏ j, N j)] in
@[simp] theorem crtPatch_lip (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s) :
    (w.crtPatch N hN s hs).kernel.lip = w.lip := rfl

end Erdos3.RepresentativeWindow

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CRTPolynomialPatchComposition
noncomputable section
namespace OAI

section

namespace Erdos3.PolynomialPatch

variable {σ : Type*} {s D E : ℕ}

def liftInterleaving (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E) :
    SlotInterleaving D E :=
  SlotInterleaving.sorted A.weight B.weight A.weight_mono B.weight_mono

theorem liftInterleaving_before (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
    (j : Fin D) (i : Fin E) (h : A.weight j ≤ B.weight i) :
    (A.liftInterleaving B).left j < (A.liftInterleaving B).right i :=
  SlotInterleaving.sorted_left_lt_right _ _ _ _ j i h

noncomputable def insertLifts (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E) :
    PolynomialPatch σ s (D + E) :=
  let I := A.liftInterleaving B
  { weight := I.fill A.weight B.weight
    weight_pos := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_pos i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_pos i)
    weight_le := I.cases (fun i => by simpa only [SlotInterleaving.fill_left] using A.weight_le i)
      (fun i => by simpa only [SlotInterleaving.fill_right] using B.weight_le i)
    weight_mono := SlotInterleaving.sorted_weight_mono _ _ _ _
    form := A.form.insertLifts B.form I
    kernel := A.kernel.product B.kernel I }

@[simp] theorem insertLifts_lip (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E) :
    (A.insertLifts B).kernel.lip = A.kernel.lip + B.kernel.lip := rfl

theorem insertLifts_term (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
    (t : σ → ℝ) (z : Fin (D + E) → ℤ) :
    (A.insertLifts B).kernel.value (((A.insertLifts B).form.slots t).residual z) =
      A.kernel.value ((A.form.slots t).residual (fun j => z ((A.liftInterleaving B).left j))) *
      B.kernel.value ((B.form.slots (Sum.elim t
        (fun j => (z ((A.liftInterleaving B).left j) : ℝ)))).residual
          (fun j => z ((A.liftInterleaving B).right j))) := by
  let I := A.liftInterleaving B
  change A.kernel.value (fun i => ((A.form.insertLifts B.form I).slots t).residual z (I.left i)) *
    B.kernel.value (fun i => ((A.form.insertLifts B.form I).slots t).residual z (I.right i)) = _
  simp only [PolynomialSlots.insertLifts_residual_left,
    PolynomialSlots.insertLifts_residual_right A.form B.form I (A.liftInterleaving_before B)]
  rfl

theorem insertLifts_contributing_lift (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
    (t : σ → ℝ) (b : Fin D → ℤ)
    (hb : ∀ i, |(A.form.slots t).residual b i| ≤ 1 / 3)
    {z : Fin (D + E) → ℤ}
    (hz : (A.insertLifts B).kernel.value (((A.insertLifts B).form.slots t).residual z) ≠ 0) :
    (fun j => z ((A.liftInterleaving B).left j)) = b := by
  rw [insertLifts_term] at hz
  exact (A.form.slots t).integer_unique (by norm_num)
    (A.kernel.support _ (mul_ne_zero_iff.mp hz).1) hb

theorem insertLifts_value_at_lift (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
    (t : σ → ℝ) (b : Fin D → ℤ)
    (hb : ∀ i, |(A.form.slots t).residual b i| ≤ 1 / 3) :
    (A.insertLifts B).value t = A.kernel.value ((A.form.slots t).residual b) *
      B.value (Sum.elim t (fun j => (b j : ℝ))) :=
  (A.form.slots t).factorized_patchValue_at_lift
    (fun b => B.form.slots (Sum.elim t (fun j => (b j : ℝ))))
    ((A.insertLifts B).form.slots t) A.kernel B.kernel (A.insertLifts B).kernel
    (A.liftInterleaving B) (A.insertLifts_term B t) b hb

theorem insertLifts_value (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
    (t : σ → ℝ) :
    (A.insertLifts B).value t = ∑' b : Fin D → ℤ,
      A.kernel.value ((A.form.slots t).residual b) *
        B.value (Sum.elim t (fun j => (b j : ℝ))) :=
  (A.form.slots t).factorized_patchValue
    (fun b => B.form.slots (Sum.elim t (fun j => (b j : ℝ))))
    ((A.insertLifts B).form.slots t) A.kernel B.kernel (A.insertLifts B).kernel
    (A.liftInterleaving B) (A.insertLifts_term B t)

end Erdos3.PolynomialPatch

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
  [NeZero (∏ j, N j)] (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))

noncomputable def crtLiftPolynomial : MvPolynomial (J ⊕ Fin 1) ℝ :=
  (∑ j, (crtIntegerCoefficient N hN j : ℝ) • X (Sum.inl j)) -
    ((∏ j, N j : ℕ) : ℝ) • X (Sum.inr 0)

omit [NeZero (∏ j, N j)] in
theorem crtLiftPolynomial_degree :
    crtLiftPolynomial N hN ∈
      weightedSupportLE (Sum.elim (fun _ : J => 1) (fun _ : Fin 1 => 1)) 1 := by
  apply (weightedSupportLE _ _).sub_mem
  · apply Submodule.sum_mem
    intro j _
    apply (weightedSupportLE _ _).smul_mem
    exact weightedSupportLE_X _ (Sum.inl j)
  · exact (weightedSupportLE _ _).smul_mem _ (weightedSupportLE_X _ (Sum.inr 0))

omit [NeZero (∏ j, N j)] in
theorem crtLiftPolynomial_eval (u : J → ℤ) (b : Fin 1 → ℤ) :
    aeval (Sum.elim (fun j => (u j : ℝ)) (fun i => (b i : ℝ))) (crtLiftPolynomial N hN) =
      ((crtIntegerRepresentative N hN u - (∏ j, N j : ℕ) * b 0 : ℤ) : ℝ) := by
  simp only [crtLiftPolynomial, map_sub, map_sum, map_smul, aeval_X,
    Sum.elim_inl, Sum.elim_inr, smul_eq_mul, crtIntegerRepresentative,
    Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

namespace RepresentativeWindow

variable (w : RepresentativeWindow) (s : ℕ) (hs : 1 ≤ s) {d : ℕ}

noncomputable def composeCRTPatch (P : PolynomialPatch Unit s d) : PolynomialPatch J s (1 + d) :=
  (w.crtPatch N hN s hs).insertLifts
    (P.weightedParameters.reparam
      (q := Sum.elim (fun _ : J => 1) (w.crtPatch N hN s hs).weight)
      (fun _ : Unit => crtLiftPolynomial N hN)
      (by
        intro _
        change crtLiftPolynomial N hN ∈
          weightedSupportLE (Sum.elim (fun _ : J => 1) (fun _ : Fin 1 => 1)) 1
        exact crtLiftPolynomial_degree N hN))

omit [NeZero (∏ j, N j)] in
@[simp] theorem composeCRTPatch_lip (P : PolynomialPatch Unit s d) :
    (w.composeCRTPatch N hN s hs P).kernel.lip = w.lip + P.kernel.lip := rfl

theorem composeCRTPatch_value (P : PolynomialPatch Unit s d) (u : J → ℤ) :
    (w.composeCRTPatch N hN s hs P).value (fun j => (u j : ℝ)) =
      w.value ((((ZMod.prodEquivPi N hN).symm (fun j => (u j : ZMod (N j)))).val : ℝ) /
        (∏ j, N j : ℕ)) *
      P.value (fun _ => (((ZMod.prodEquivPi N hN).symm
        (fun j => (u j : ZMod (N j)))).val : ℝ)) := by
  rw [composeCRTPatch, PolynomialPatch.insertLifts_value]
  simpa only [WeightedParameterPatch.reparam_value, PolynomialPatch.weightedParameters_value,
    crtLiftPolynomial_eval, Int.cast_natCast] using
    w.crtPatch_weighted_value N hN s hs u (fun n => P.value (fun _ => (n : ℝ)))

theorem composeCRTPatch_value_residues [∀ j, NeZero (N j)]
    (P : PolynomialPatch Unit s d) (u : (j : J) → ZMod (N j)) :
    (w.composeCRTPatch N hN s hs P).value (fun j => ((u j).val : ℝ)) =
      w.value ((((ZMod.prodEquivPi N hN).symm u).val : ℝ) / (∏ j, N j : ℕ)) *
      P.value (fun _ => (((ZMod.prodEquivPi N hN).symm u).val : ℝ)) := by
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    w.composeCRTPatch_value N hN s hs P (fun j => ((u j).val : ℤ))

omit [NeZero (∏ j, N j)] in

theorem composeCRTPatch_cost (P : PolynomialPatch Unit s d) {p q : ℝ}
    (hP : (d : ℝ) + Real.log (2 + (P.kernel.lip : ℝ)) ≤ p)
    (hw : Real.log (2 + (w.lip : ℝ)) ≤ q) :
    ((1 + d : ℕ) : ℝ) +
      Real.log (2 + ((w.composeCRTPatch N hN s hs P).kernel.lip : ℝ)) ≤ p + q + 1 := by
  have hp0 := P.kernel.lip.coe_nonneg
  have hw0 := w.lip.coe_nonneg
  have hlog : Real.log (2 + ((w.lip : ℝ) + P.kernel.lip)) ≤
      Real.log (2 + (w.lip : ℝ)) + Real.log (2 + (P.kernel.lip : ℝ)) := by
    calc
      _ ≤ Real.log ((2 + (w.lip : ℝ)) * (2 + (P.kernel.lip : ℝ))) := by
        apply Real.log_le_log (by positivity)
        nlinarith [mul_nonneg hw0 hp0]
      _ = _ := Real.log_mul (by positivity) (by positivity)
  rw [composeCRTPatch_lip, NNReal.coe_add, Nat.cast_add, Nat.cast_one]
  linarith

end RepresentativeWindow
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineLiftInsertion
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial

variable {σ ρ : Type*} {D E s : ℕ}

noncomputable def affineLiftSubstitution (c : ρ → ℝ) (M : ρ → Fin D → ℝ) :
    σ ⊕ ρ → MvPolynomial (σ ⊕ Fin D) ℝ :=
  Sum.elim (fun a => X (Sum.inl a))
    (fun a => C (c a) + ∑ j, M a j • X (Sum.inr j))

theorem affineLiftSubstitution_degree {p : ρ → ℕ} {w : Fin D → ℕ}
    (c : ρ → ℝ) (M : ρ → Fin D → ℝ)
    (hM : ∀ a j, M a j ≠ 0 → w j ≤ p a) (a : σ ⊕ ρ) :
    affineLiftSubstitution c M a ∈ weightedSupportLE (Sum.elim (fun _ : σ => 1) w)
      (Sum.elim (fun _ : σ => 1) p a) := by
  classical
  cases a with
  | inl a => exact weightedSupportLE_X _ (Sum.inl a)
  | inr a =>
    apply (weightedSupportLE _ _).add_mem (weightedSupportLE_C _ _ _)
    apply (weightedSupportLE _ _).sum_mem
    intro j _
    by_cases hj : M a j = 0
    · simp only [hj, zero_smul]
      exact (weightedSupportLE _ _).zero_mem
    · exact weightedSupportLE_mono (hM a j hj)
        ((weightedSupportLE _ _).smul_mem (M a j)
          (weightedSupportLE_X (Sum.elim (fun _ : σ => 1) w) (Sum.inr j)))

theorem affineLiftSubstitution_eval (c : ρ → ℝ) (M : ρ → Fin D → ℝ)
    (t : σ → ℝ) (x : Fin D → ℝ) (a : σ ⊕ ρ) :
    aeval (Sum.elim t x) (affineLiftSubstitution c M a) =
      Sum.elim t (fun a => c a + ∑ j, M a j * x j) a := by
  cases a <;> simp [affineLiftSubstitution]

namespace PolynomialPatch

noncomputable def insertAffineLifts {p : ρ → ℕ} (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ ρ) (Sum.elim (fun _ => 1) p) s E)
    (c : ρ → ℝ) (M : ρ → Fin D → ℝ)
    (hM : ∀ a j, M a j ≠ 0 → A.weight j ≤ p a) : PolynomialPatch σ s (D + E) :=
  A.insertLifts (B.reparam (affineLiftSubstitution c M) (affineLiftSubstitution_degree c M hM))

@[simp] theorem insertAffineLifts_lip {p : ρ → ℕ} (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ ρ) (Sum.elim (fun _ => 1) p) s E)
    (c : ρ → ℝ) (M : ρ → Fin D → ℝ)
    (hM : ∀ a j, M a j ≠ 0 → A.weight j ≤ p a) :
    (A.insertAffineLifts B c M hM).kernel.lip = A.kernel.lip + B.kernel.lip := rfl

theorem insertAffineLifts_value_at_lift {p : ρ → ℕ} (A : PolynomialPatch σ s D)
    (B : WeightedParameterPatch (σ ⊕ ρ) (Sum.elim (fun _ => 1) p) s E)
    (c : ρ → ℝ) (M : ρ → Fin D → ℝ)
    (hM : ∀ a j, M a j ≠ 0 → A.weight j ≤ p a)
    (t : σ → ℝ) (b : Fin D → ℤ)
    (hb : ∀ i, |(A.form.slots t).residual b i| ≤ 1 / 3) :
    (A.insertAffineLifts B c M hM).value t =
      A.kernel.value ((A.form.slots t).residual b) *
        B.value (Sum.elim t (fun a => c a + ∑ j, M a j * (b j : ℝ))) := by
  unfold insertAffineLifts
  rw [insertLifts_value_at_lift _ _ t b hb, WeightedParameterPatch.reparam_value]
  simp only [affineLiftSubstitution_eval]

theorem exists_affine_lift_insertion {p : ρ → ℕ} (w : Fin D → ℕ)
    (hw : ∀ i, 1 ≤ w i) (hws : ∀ i, w i ≤ s) (hmono : Monotone w)
    (P : Fin D → MvPolynomial σ ℝ)
    (hP : ∀ i, P i ∈ weightedSupportLE (fun _ : σ => 1) (w i)) (Φ : PatchKernel D)
    (B : WeightedParameterPatch (σ ⊕ ρ) (Sum.elim (fun _ => 1) p) s E)
    (c : ρ → ℝ) (M : ρ → Fin D → ℝ) (hM : ∀ a j, M a j ≠ 0 → w j ≤ p a) :
    ∃ Q : PolynomialPatch σ s (D + E), Q.kernel.lip = Φ.lip + B.kernel.lip ∧
      ∀ (t : σ → ℝ) (b : Fin D → ℤ),
        (∀ i, |(b i : ℝ) - aeval t (P i)| ≤ 1 / 3) →
        Q.value t = Φ.value (fun i => (b i : ℝ) - aeval t (P i)) *
          B.value (Sum.elim t (fun a => c a + ∑ j, M a j * (b j : ℝ))) := by
  let A := ofCoordinates w hw hws hmono P hP Φ
  refine ⟨A.insertAffineLifts B c M hM, rfl, ?_⟩
  intro t b hb
  have hres : (A.form.slots t).residual b = fun i => (b i : ℝ) - aeval t (P i) :=
    ofCoordinates_residual w hw hws hmono P hP Φ t b
  rw [insertAffineLifts_value_at_lift A B c M hM t b (by simpa only [hres] using hb), hres]
  rfl

end PolynomialPatch
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexTestScaling
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem complexTest_bound_of_unit {V : Type*} (s : Finset V)
    (E : (V → ℂ) → ℂ) (hscale : ∀ z ψ, E (fun v => z * ψ v) = z * E ψ)
    {ε : ℝ} (he : ∀ ψ, (∀ v ∈ s, ‖ψ v‖ ≤ 1) → ‖E ψ‖ ≤ ε)
    {M : ℝ} (hM : 0 < M) (φ : V → ℂ) (hφ : ∀ v ∈ s, ‖φ v‖ ≤ M) :
    ‖E φ‖ ≤ M * ε := by
  let ψ := fun v => φ v / (M : ℂ)
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hψ : ∀ v ∈ s, ‖ψ v‖ ≤ 1 := by
    intro v hv
    dsimp [ψ]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le]
    exact (div_le_one hM).mpr (hφ v hv)
  have hback : (fun v => (M : ℂ) * ψ v) = φ := by
    funext v
    dsimp [ψ]
    field_simp
  rw [← hback, hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM.le]
  exact mul_le_mul_of_nonneg_left (he ψ hψ) hM.le

theorem finiteMean_density_test_smul {X V : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (s : Finset V) (c : X → V → ℝ)
    (z : ℂ) (φ : V → ℂ) :
    p.complexMean (fun x => ∑ v ∈ s, (c x v : ℂ) * (z * φ v)) =
      z * p.complexMean (fun x => ∑ v ∈ s, (c x v : ℂ) * φ v) := by
  rw [← p.complexMean_mul_left]
  congr 1
  funext x
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem gridDensityTest_smul {J : Type*} [Fintype J]
    (f : (J → ℝ) → ℝ) (a S : J → ℝ) (s : Finset (J → ℤ))
    (mask : (J → ℤ) → ℝ) (z : ℂ) (φ : (J → ℤ) → ℂ) :
    gridDensityTest f a S s mask (fun v => z * φ v) = z * gridDensityTest f a S s mask φ := by
  unfold gridDensityTest
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem finiteMean_density_test_bound {X V : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (s : Finset V) (c : X → V → ℝ)
    (T : (V → ℂ) → ℂ) (hT : ∀ z ψ, T (fun v => z * ψ v) = z * T ψ)
    {ε : ℝ} (he : ∀ ψ, (∀ v ∈ s, ‖ψ v‖ ≤ 1) →
      ‖p.complexMean (fun x => ∑ v ∈ s, (c x v : ℂ) * ψ v) - T ψ‖ ≤ ε)
    {M : ℝ} (hM : 0 < M) (φ : V → ℂ) (hφ : ∀ v ∈ s, ‖φ v‖ ≤ M) :
    ‖p.complexMean (fun x => ∑ v ∈ s, (c x v : ℂ) * φ v) - T φ‖ ≤ M * ε := by
  apply complexTest_bound_of_unit s _ _ he hM φ hφ
  intro z ψ
  rw [finiteMean_density_test_smul, hT, mul_sub]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CRTWindowScore
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

variable {J : Type*} [Fintype J] [DecidableEq J] (N : J → ℕ)
  [∀ j, NeZero (N j)] [NeZero (∏ j, N j)]
  (hN : Pairwise (fun i j => Nat.Coprime (N i) (N j)))

theorem crt_representative_patch_score (s : ℕ) (hs : 1 ≤ s)
    (f : ZMod (∏ j, N j) → ℝ) (w : RepresentativeWindow) :
    (𝔼 u : (j : J) → ZMod (N j),
      f ((ZMod.prodEquivPi N hN).symm u) *
        (w.crtPatch N hN s hs).value (fun j => ((u j).val : ℝ))) =
      𝔼 x, f x * w.value ((x.val : ℝ) / (∏ j, N j : ℕ)) := by
  apply Fintype.expect_equiv (ZMod.prodEquivPi N hN).symm.toEquiv
  intro u
  rw [w.crtPatch_value_residues N hN s hs]
  rfl

theorem exists_scored_crt_representative_patch (s : ℕ) (hs : 1 ≤ s)
    (f : ZMod (∏ j, N j) → ℝ) {M sigma : ℝ} (hM : 0 < M) (hsigma : 0 < sigma)
    (hf : ∀ x, |f x| ≤ M) (hscore : sigma ≤ 𝔼 x, f x)
    (hsize : 1 / ((∏ j, N j : ℕ) : ℝ) ≤ sigma / (100 * M)) :
    ∃ w : RepresentativeWindow,
      (w.lip : ℝ) = 100 * M / sigma + representativeWindowPartitionLip ∧
      3 * sigma / (4 * representativeWindowCount) ≤
        𝔼 u : (j : J) → ZMod (N j),
          f ((ZMod.prodEquivPi N hN).symm u) *
            (w.crtPatch N hN s hs).value (fun j => ((u j).val : ℝ)) := by
  let eta : ℝ≥0 := ⟨sigma / (100 * M), by positivity⟩
  have heta : 0 < eta := by change 0 < sigma / (100 * M); positivity
  obtain ⟨i, hi⟩ := exists_localizedRepresentativeWindow_score f hM hsigma hf hscore
    eta heta le_rfl hsize
  let w := localizedRepresentativeWindow eta heta i
  refine ⟨w, ?_, ?_⟩
  · change (sigma / (100 * M))⁻¹ + (representativeWindowPartitionLip : ℝ) = _
    rw [inv_div]
  · rw [crt_representative_patch_score N hN s hs]
    exact hi

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.SmoothBadPrimeProduct
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

noncomputable def coefficientCRTEquiv {L J : Type*} [Fintype L]
    (q : L → ℕ) (hq : Pairwise (fun l k => (q l).Coprime (q k))) :
    (J → ZMod (∏ l, q l)) ≃+ (∀ l, J → ZMod (q l)) where
  toFun x l j := ZMod.prodEquivPi q hq (x j) l
  invFun y j := (ZMod.prodEquivPi q hq).symm (fun l => y l j)
  left_inv x := by funext j; exact (ZMod.prodEquivPi q hq).symm_apply_apply (x j)
  right_inv y := by
    funext l j
    exact congrFun ((ZMod.prodEquivPi q hq).apply_symm_apply (fun l => y l j)) l
  map_add' x y := by
    funext l j
    exact congrFun (map_add (ZMod.prodEquivPi q hq) (x j) (y j)) l

theorem coefficientCRTEquiv_apply {L J : Type*} [Fintype L]
    (q : L → ℕ) (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (x : J → ZMod (∏ l, q l)) (l : L) (j : J) :
    coefficientCRTEquiv q hq x l j =
      ZMod.castHom (Finset.dvd_prod_of_mem q (Finset.mem_univ l)) (ZMod (q l)) (x j) :=
  ZMod.prodEquivPi_apply q hq (x j) l

theorem coefficientCRTEquiv_intCast {L J : Type*} [Fintype L]
    (q : L → ℕ) (hq : Pairwise (fun l k => (q l).Coprime (q k))) (z : J → ℤ) :
    coefficientCRTEquiv q hq (fun j => (z j : ZMod (∏ l, q l))) =
      (fun l j => (z j : ZMod (q l))) := by
  funext l j
  rw [coefficientCRTEquiv_apply, map_intCast]

private theorem uniform_map_equiv {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (e : X ≃ Y) :
    (PMF.uniformOnFinite X).map e = PMF.uniformOnFinite Y := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [pmf_map_injective_at _ _ e.injective]
  simp only [PMF.uniformOnFinite_apply, Fintype.card_congr e]

theorem dependentProductPMF_uniform {L : Type*} [Fintype L] {X : L → Type*}
    [∀ l, Fintype (X l)] [∀ l, Nonempty (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] :
    dependentProductPMF (fun l => PMF.uniformOnFinite (X l)) =
      PMF.uniformOnFinite (∀ l, X l) := by
  ext x
  simp only [dependentProductPMF_apply, PMF.uniformOnFinite_apply,
    Fintype.card_pi, Nat.cast_prod]
  exact (ENNReal.prod_inv_distrib (fun _ _ _ _ _ => Or.inr (by simp))).symm

theorem uniform_coefficientCRT_map {L J : Type*} [Fintype L] [Fintype J]
    (q : L → ℕ) [∀ l, NeZero (q l)] [NeZero (∏ l, q l)]
    (hq : Pairwise (fun l k => (q l).Coprime (q k))) :
    (PMF.uniformOnFinite (J → ZMod (∏ l, q l))).map (coefficientCRTEquiv q hq) =
      dependentProductPMF (fun l => PMF.uniformOnFinite (J → ZMod (q l))) := by
  rw [dependentProductPMF_uniform]
  exact uniform_map_equiv (coefficientCRTEquiv q hq).toEquiv

theorem selectedPrimePower_coprime (S : Finset ℕ) (a : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    Pairwise (fun p q : S => (p.val ^ a p).Coprime (q.val ^ a q)) := by
  intro p q hpq
  exact Nat.coprime_pow_primes _ _ (hprime p p.property) (hprime q q.property)
    (fun h => hpq (Subtype.ext h))

theorem selectedPrimePower_nonzero (S : Finset ℕ) (a : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∀ p : S, p.val ^ a p ≠ 0) ∧ (∏ p : S, p.val ^ a p) ≠ 0 := by
  have hp (p : S) : p.val ^ a p ≠ 0 := pow_ne_zero _ (hprime p p.property).ne_zero
  exact ⟨hp, Finset.prod_ne_zero_iff.mpr (fun p _ => hp p)⟩

theorem uniform_selectedPrimePowerCRT_map (S : Finset ℕ) (a : ℕ → ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (J : Type*) [Fintype J] :
    let : ∀ p : S, NeZero (p.val ^ a p) := fun p =>
      ⟨(selectedPrimePower_nonzero S a hprime).1 p⟩
    let : NeZero (∏ p : S, p.val ^ a p) := ⟨(selectedPrimePower_nonzero S a hprime).2⟩
    (PMF.uniformOnFinite (J → ZMod (∏ p : S, p.val ^ a p))).map
        (coefficientCRTEquiv (fun p : S => p.val ^ a p) (selectedPrimePower_coprime S a hprime)) =
      dependentProductPMF (fun p : S => PMF.uniformOnFinite (J → ZMod (p.val ^ a p))) := by
  let : ∀ p : S, NeZero (p.val ^ a p) := fun p =>
    ⟨(selectedPrimePower_nonzero S a hprime).1 p⟩
  let : NeZero (∏ p : S, p.val ^ a p) := ⟨(selectedPrimePower_nonzero S a hprime).2⟩
  exact uniform_coefficientCRT_map _ _

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem shiftedSmoothCoefficientPMF_residue_apply (a S : ℝ) (hS : 0 < S)
    (hZ : 0 < shiftedSmoothSampleSum a S) (M : ℕ) [NeZero M] (r : ZMod M) :
    ((shiftedSmoothCoefficientPMF a S hS hZ).map (fun k : ℤ => (k : ZMod M)) r).toReal =
      shiftedSmoothSampleSum ((a - r.val) / M) (S / M) / shiftedSmoothSampleSum a S := by
  have hM : (M : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hinj : Function.Injective (fun k : ℤ => (r.val : ℤ) + M * k) := by
    intro j k h
    exact mul_left_cancel₀ hM (add_left_cancel h)
  rw [pmf_map_toReal_indicator]
  have he := hinj.tsum_eq (f := fun z : ℤ =>
      (shiftedSmoothCoefficientPMF a S hS hZ z).toReal *
        (if (z : ZMod M) = r then 1 else 0)) (by
    intro z hz
    have hz' : (z : ZMod M) = r := by
      by_contra hn
      simp only [Function.mem_support, hn, ite_false, mul_zero, ne_eq, not_true_eq_false] at hz
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_iff M z r).mp hz'
    exact ⟨k, hk.symm⟩)
  rw [← he]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, add_zero, ZMod.natCast_zmod_val, ite_true, mul_one,
    shiftedSmoothCoefficientPMF_apply]
  rw [tsum_div_const]
  congr 1
  unfold shiftedSmoothSampleSum
  apply tsum_congr
  intro k
  congr 1
  field_simp
  ring

theorem shiftedSmoothSampleSum_sub_width_abs_le (a : ℝ) {S : ℝ} (hS : 1 ≤ S) :
    |shiftedSmoothSampleSum a S - S| ≤ 4 * (probabilityProfileLipschitz : ℝ) := by
  have hS0 : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have he := shiftedSmoothSampleSum_error a hS
  have he' : |shiftedSmoothSampleSum a S - S| / S ≤
      4 * (probabilityProfileLipschitz : ℝ) / S := by
    calc
      _ = |(shiftedSmoothSampleSum a S - S) / S| := by rw [abs_div, abs_of_pos hS0]
      _ = |shiftedSmoothSampleSum a S / S - 1| := by rw [sub_div, div_self hS0.ne']
      _ ≤ _ := he
  exact (div_le_div_iff_of_pos_right hS0).mp he'

theorem shiftedSmoothCoefficientPMF_residue_error (a S : ℝ) (hS : 0 < S)
    (hZ : 0 < shiftedSmoothSampleSum a S) (M : ℕ) [NeZero M]
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S) (r : ZMod M) :
    |((shiftedSmoothCoefficientPMF a S hS hZ).map (fun k : ℤ => (k : ZMod M)) r).toReal -
      1 / (M : ℝ)| ≤ 16 * (probabilityProfileLipschitz : ℝ) / S := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hM : (0 : ℝ) < M := lt_of_lt_of_le zero_lt_one hM1
  have hL1 : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  have hL : (0 : ℝ) ≤ probabilityProfileLipschitz := NNReal.coe_nonneg _
  have hbase : 8 * (probabilityProfileLipschitz : ℝ) ≤ S := by
    have := mul_le_mul_of_nonneg_left hM1 (show 0 ≤ 8 * (probabilityProfileLipschitz : ℝ) by positivity)
    nlinarith only [this, hlarge]
  have hSM : 1 ≤ S / M := by
    apply (le_div_iff₀ hM).mpr
    nlinarith only [hlarge, mul_le_mul_of_nonneg_right hL1 hM.le]
  have hmain := shiftedSmoothSampleSum_sub_width_abs_le a (show 1 ≤ S by linarith)
  have hprog := shiftedSmoothSampleSum_sub_width_abs_le ((a - r.val) / M) hSM
  have hmainDiv : |S / M - shiftedSmoothSampleSum a S / M| ≤
      4 * (probabilityProfileLipschitz : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hM, abs_sub_comm]
    exact (div_le_iff₀ hM).mpr (hmain.trans (by nlinarith only [mul_le_mul_of_nonneg_left hM1 (show 0 ≤ 4 * (probabilityProfileLipschitz : ℝ) by positivity)]))
  have hnum : |shiftedSmoothSampleSum ((a - r.val) / M) (S / M) -
      shiftedSmoothSampleSum a S / M| ≤ 8 * (probabilityProfileLipschitz : ℝ) := by
    have h := abs_sub_le (shiftedSmoothSampleSum ((a - r.val) / M) (S / M))
      (S / M) (shiftedSmoothSampleSum a S / M)
    linarith
  rw [shiftedSmoothCoefficientPMF_residue_apply]
  have heq : shiftedSmoothSampleSum ((a - r.val) / M) (S / M) / shiftedSmoothSampleSum a S -
      1 / (M : ℝ) =
      (shiftedSmoothSampleSum ((a - r.val) / M) (S / M) - shiftedSmoothSampleSum a S / M) /
        shiftedSmoothSampleSum a S := by field_simp
  rw [heq, abs_div, abs_of_pos hZ]
  apply (div_le_iff₀ hZ).mpr
  apply hnum.trans
  have hlo := (shiftedSmoothSampleSum_bounds a hbase).1
  calc
    _ = (16 * (probabilityProfileLipschitz : ℝ) / S) * (S / 2) := by field_simp; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

theorem shiftedSmoothCoefficientPMF_residue_l1 (a S : ℝ) (hS : 0 < S)
    (hZ : 0 < shiftedSmoothSampleSum a S) (M : ℕ) [NeZero M]
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S) :
    (∑ r : ZMod M,
      |((shiftedSmoothCoefficientPMF a S hS hZ).map (fun k : ℤ => (k : ZMod M)) r).toReal -
        1 / (M : ℝ)|) ≤ 16 * (probabilityProfileLipschitz : ℝ) * M / S := by
  calc
    _ ≤ ∑ _r : ZMod M, 16 * (probabilityProfileLipschitz : ℝ) / S :=
      Finset.sum_le_sum (fun r _ => shiftedSmoothCoefficientPMF_residue_error a S hS hZ M hlarge r)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical
open FiniteProbabilityWeights

noncomputable def smoothCoefficientResidueWeights (a S : ℝ) (hS : 0 < S)
    (hZ : 0 < shiftedSmoothSampleSum a S) (M : ℕ) [NeZero M] :
    FiniteProbabilityWeights (ZMod M) :=
  ofPMF ((shiftedSmoothCoefficientPMF a S hS hZ).map (fun k : ℤ => (k : ZMod M)))

theorem smoothCoefficientProduct_residue_event_error {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : ∀ j, 0 < shiftedSmoothSampleSum (a j) (S j))
    (M : ℕ) [NeZero M]
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j)
    (E : (J → ZMod M) → Prop) :
    |(pi (fun j => smoothCoefficientResidueWeights (a j) (S j) (hS j) (hZ j) M)).eventProbability E -
      (uniform (J → ZMod M)).eventProbability E| ≤
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  have h := abs_eventProbability_pi_sub_le_sum
    (fun j => smoothCoefficientResidueWeights (a j) (S j) (hS j) (hZ j) M)
    (fun _ : J => uniform (ZMod M)) E
  have hu : (pi (fun _ : J => uniform (ZMod M))).eventProbability E =
      (uniform (J → ZMod M)).eventProbability E := by
    unfold eventProbability mean
    apply Finset.sum_congr rfl
    intro x _
    rw [pi_uniform_weight]
  rw [hu] at h
  apply h.trans
  apply Finset.sum_le_sum
  intro j _
  simpa only [smoothCoefficientResidueWeights, ofPMF_weight, uniform, ZMod.card, one_div] using
    shiftedSmoothCoefficientPMF_residue_l1 (a j) (S j) (hS j) (hZ j) M (hlarge j)

theorem smoothCoefficientProduct_residue_event_error_of_width {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : ∀ j, 0 < shiftedSmoothSampleSum (a j) (S j))
    {B W η : ℝ} (hB : 0 ≤ B) (hW : 0 < W)
    (hwidth : ∀ j, W ≤ S j)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) * B ≤ W)
    (herror : (Fintype.card J : ℝ) * (16 * (probabilityProfileLipschitz : ℝ) * B / W) ≤ η)
    (M : ℕ) [NeZero M] (hM : (M : ℝ) ≤ B)
    (E : (J → ZMod M) → Prop) :
    |(pi (fun j => smoothCoefficientResidueWeights (a j) (S j) (hS j) (hZ j) M)).eventProbability E -
      (uniform (J → ZMod M)).eventProbability E| ≤ η := by
  have hscale (j) : 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j :=
    ((mul_le_mul_of_nonneg_left hM (by positivity)).trans hlarge).trans (hwidth j)
  apply (smoothCoefficientProduct_residue_event_error a S hS hZ M hscale E).trans
  calc
    _ ≤ ∑ _j : J, 16 * (probabilityProfileLipschitz : ℝ) * B / W := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hM (by positivity))
        hW (hwidth j)
    _ ≤ η := by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using herror

theorem shiftedSmoothProductPMF_residue_weight {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (M : ℕ) [NeZero M]
    (r : J → ZMod M) :
    (ofPMF ((shiftedSmoothProductPMF a S hS hZ).map
      (fun x j => (x j : ZMod M)))).weight r =
    (pi (fun j => smoothCoefficientResidueWeights (a j) (S j) (hS j)
      (shiftedSmoothProductMass_coordinate_pos a S hS hZ j) M)).weight r := by
  rw [ofPMF_weight, shiftedSmoothProductPMF_eq_independent]
  change ((dependentProductPMF _).map _ r).toReal = _
  rw [dependentProductPMF_map, dependentProductPMF_apply, ENNReal.toReal_prod]
  rfl

theorem shiftedSmoothProductPMF_residue_event_error {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (M : ℕ) [NeZero M]
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j)
    (E : (J → ZMod M) → Prop) :
    |(ofPMF ((shiftedSmoothProductPMF a S hS hZ).map
      (fun x j => (x j : ZMod M)))).eventProbability E -
      (uniform (J → ZMod M)).eventProbability E| ≤
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  have h := smoothCoefficientProduct_residue_event_error a S hS
    (shiftedSmoothProductMass_coordinate_pos a S hS hZ) M hlarge E
  simpa only [eventProbability, mean, shiftedSmoothProductPMF_residue_weight] using h

theorem shiftedSmoothProductPMF_residue_l1 {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (M : ℕ) [NeZero M]
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j) :
    (∑ r, |(ofPMF ((shiftedSmoothProductPMF a S hS hZ).map
      (fun x j => (x j : ZMod M)))).weight r -
      (uniform (J → ZMod M)).weight r|) ≤
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  let hz := shiftedSmoothProductMass_coordinate_pos a S hS hZ
  have h := pi_weight_l1_le_sum
    (fun j => smoothCoefficientResidueWeights (a j) (S j) (hS j) (hz j) M)
    (fun _ : J => uniform (ZMod M))
  simp only [pi_uniform_weight] at h
  simp only [shiftedSmoothProductPMF_residue_weight]
  apply h.trans
  apply Finset.sum_le_sum
  intro j _
  simpa only [smoothCoefficientResidueWeights, ofPMF_weight, uniform, ZMod.card, one_div] using
    shiftedSmoothCoefficientPMF_residue_l1 (a j) (S j) (hS j) (hz j) M (hlarge j)

theorem shiftedSmoothProductPMF_residue_complexMean_error {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (M : ℕ) [NeZero M]
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j)
    (f : (J → ZMod M) → ℂ) (hf : ∀ r, ‖f r‖ ≤ 1) :
    ‖(ofPMF ((shiftedSmoothProductPMF a S hS hZ).map
      (fun x j => (x j : ZMod M)))).complexMean f -
      (uniform (J → ZMod M)).complexMean f‖ ≤
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j :=
  (norm_complexMean_sub_le_weight_l1 _ _ f hf).trans
    (shiftedSmoothProductPMF_residue_l1 a S hS hZ M hlarge)

theorem shiftedSmoothProductPMF_residue_transfer {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (M : ℕ) [NeZero M]
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j)
    (w : FiniteProbabilityWeights (J → ZMod M)) (E : (J → ZMod M) → Prop)
    {ε K : ℝ}
    (hcompare : w.eventProbability E ≤
      (ofPMF ((shiftedSmoothProductPMF a S hS hZ).map
        (fun x j => (x j : ZMod M)))).eventProbability E + ε)
    (huniform : (uniform (J → ZMod M)).eventProbability E ≤ K) :
    w.eventProbability E ≤ K + ε +
      ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  have h := (abs_le.mp (shiftedSmoothProductPMF_residue_event_error a S hS hZ M hlarge E)).2
  linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical
open FiniteProbabilityWeights

theorem shiftedSmoothProductFiniteWeights_residue_complexMean_error
    {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (M : ℕ) [NeZero M]
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j)
    (f : (J → ZMod M) → ℂ) (hf : ∀ r, ‖f r‖ ≤ 1) :
    ‖(shiftedSmoothProductFiniteWeights a S hS hZ).complexMean
        (fun x => f (fun j => (x.val j : ZMod M))) -
      (uniform (J → ZMod M)).complexMean f‖ ≤
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  rw [shiftedSmoothProductFiniteWeights_map_complexMean a S hS hZ
    (fun x j => (x j : ZMod M)) f]
  exact shiftedSmoothProductPMF_residue_complexMean_error a S hS hZ M hlarge f hf

theorem shiftedSmoothProductFiniteWeights_residue_event_error
    {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S) (M : ℕ) [NeZero M]
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j)
    (E : (J → ZMod M) → Prop) :
    |(shiftedSmoothProductFiniteWeights a S hS hZ).eventProbability
        (fun x => E (fun j => (x.val j : ZMod M))) -
      (uniform (J → ZMod M)).eventProbability E| ≤
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j := by
  rw [shiftedSmoothProductFiniteWeights_map_event a S hS hZ
    (fun x j => (x j : ZMod M)) E]
  exact shiftedSmoothProductPMF_residue_event_error a S hS hZ M hlarge E

private theorem residue_error_sum_le_of_width {J : Type*} [Fintype J]
    (S : J → ℝ) {B W η : ℝ} (hB : 0 ≤ B) (hW : 0 < W)
    (hwidth : ∀ j, W ≤ S j)
    (herror : (Fintype.card J : ℝ) *
      (16 * (probabilityProfileLipschitz : ℝ) * B / W) ≤ η)
    (M : ℕ) (hM : (M : ℝ) ≤ B) :
    (∑ j, 16 * (probabilityProfileLipschitz : ℝ) * M / S j) ≤ η := by
  calc
    _ ≤ ∑ _j : J, 16 * (probabilityProfileLipschitz : ℝ) * B / W := by
      apply Finset.sum_le_sum
      intro j _
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hM (by positivity))
        hW (hwidth j)
    _ ≤ η := by simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using herror

theorem shiftedSmoothProductFiniteWeights_residue_complexMean_error_of_width
    {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S)
    {B W η : ℝ} (hB : 0 ≤ B) (hW : 0 < W)
    (hwidth : ∀ j, W ≤ S j)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) * B ≤ W)
    (herror : (Fintype.card J : ℝ) *
      (16 * (probabilityProfileLipschitz : ℝ) * B / W) ≤ η)
    (M : ℕ) [NeZero M] (hM : (M : ℝ) ≤ B)
    (f : (J → ZMod M) → ℂ) (hf : ∀ r, ‖f r‖ ≤ 1) :
    ‖(shiftedSmoothProductFiniteWeights a S hS hZ).complexMean
        (fun x => f (fun j => (x.val j : ZMod M))) -
      (uniform (J → ZMod M)).complexMean f‖ ≤ η := by
  have hscale (j) : 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j :=
    ((mul_le_mul_of_nonneg_left hM (by positivity)).trans hlarge).trans (hwidth j)
  exact (shiftedSmoothProductFiniteWeights_residue_complexMean_error a S hS hZ M hscale f hf).trans
    (residue_error_sum_le_of_width S hB hW hwidth herror M hM)

theorem shiftedSmoothProductFiniteWeights_residue_event_error_of_width
    {J : Type*} [Fintype J]
    (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (hZ : 0 < shiftedSmoothProductMass a S)
    {B W η : ℝ} (hB : 0 ≤ B) (hW : 0 < W)
    (hwidth : ∀ j, W ≤ S j)
    (hlarge : 8 * (probabilityProfileLipschitz : ℝ) * B ≤ W)
    (herror : (Fintype.card J : ℝ) *
      (16 * (probabilityProfileLipschitz : ℝ) * B / W) ≤ η)
    (M : ℕ) [NeZero M] (hM : (M : ℝ) ≤ B)
    (E : (J → ZMod M) → Prop) :
    |(shiftedSmoothProductFiniteWeights a S hS hZ).eventProbability
        (fun x => E (fun j => (x.val j : ZMod M))) -
      (uniform (J → ZMod M)).eventProbability E| ≤ η := by
  have hscale (j) : 8 * (probabilityProfileLipschitz : ℝ) * M ≤ S j :=
    ((mul_le_mul_of_nonneg_left hM (by positivity)).trans hlarge).trans (hwidth j)
  exact (shiftedSmoothProductFiniteWeights_residue_event_error a S hS hZ M hscale E).trans
    (residue_error_sum_le_of_width S hB hW hwidth herror M hM)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical
open FiniteProbabilityWeights

theorem uniform_coefficientCRT_event {L J : Type*} [Fintype L] [Fintype J]
    (q : L → ℕ) [∀ l, NeZero (q l)] [NeZero (∏ l, q l)]
    (hq : Pairwise (fun l k => (q l).Coprime (q k)))
    (E : ∀ l, (J → ZMod (q l)) → Prop) :
    (uniform (J → ZMod (∏ l, q l))).eventProbability
        (fun y => ∀ l, E l (coefficientCRTEquiv q hq y l)) =
      ∏ l, (uniform (J → ZMod (q l))).eventProbability (E l) := by
  have h := uniform_mean_surjective_hom (coefficientCRTEquiv q hq).toAddMonoidHom
    (coefficientCRTEquiv q hq).surjective
    (fun y => @ite ℝ (∀ l, E l (y l)) (Classical.propDecidable _) 1 0)
  have hevent : (uniform (J → ZMod (∏ l, q l))).eventProbability
      (fun y => ∀ l, E l (coefficientCRTEquiv q hq y l)) =
      (uniform (∀ l, J → ZMod (q l))).eventProbability (fun y => ∀ l, E l (y l)) := by
    simp only [eventProbability, AddEquiv.coe_toAddMonoidHom] at h ⊢
    convert h using 1
    unfold mean
    apply Finset.sum_congr rfl
    intro x _
    congr 1
  rw [hevent]
  have hpi : (uniform (∀ l, J → ZMod (q l))).eventProbability (fun y => ∀ l, E l (y l)) =
      (pi (fun l => uniform (J → ZMod (q l)))).eventProbability (fun y => ∀ l, E l (y l)) := by
    unfold eventProbability mean
    apply Finset.sum_congr rfl
    intro y _
    rw [pi_uniform_weight]
  rw [hpi, eventProbability_pi]

theorem shiftedSmoothProductFiniteWeights_primePower_event
    {J : Type*} [Fintype J] (center width : J → ℝ)
    (hwidth : ∀ j, 0 < width j) (hZ : 0 < shiftedSmoothProductMass center width)
    (S : Finset ℕ) (a : ℕ → ℕ) (hprime : ∀ p ∈ S, Nat.Prime p)
    [∀ p : S, NeZero (p.val ^ a p)]
    (E : ∀ p : S, (J → ZMod (p.val ^ a p)) → Prop)
    (hprob : ∀ p : S, (uniform (J → ZMod (p.val ^ a p))).eventProbability (E p) ≤
      1 / ((p.val ^ a p : ℕ) : ℝ) ^ 10)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (∏ p : S, p.val ^ a p) ≤ width j) :
    (shiftedSmoothProductFiniteWeights center width hwidth hZ).eventProbability
        (fun x => ∀ p : S, E p (fun j => (x.val j : ZMod (p.val ^ a p)))) ≤
      1 / ((∏ p : S, p.val ^ a p : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (∏ p : S, p.val ^ a p) / width j := by
  let : NeZero (∏ p : S, p.val ^ a p) := ⟨(selectedPrimePower_nonzero S a hprime).2⟩
  let q : S → ℕ := fun p => p.val ^ a p
  let hq := selectedPrimePower_coprime S a hprime
  let F : (J → ZMod (∏ p : S, q p)) → Prop :=
    fun y => ∀ p : S, E p (coefficientCRTEquiv q hq y p)
  have htransfer := shiftedSmoothProductPMF_residue_event_error
    center width hwidth hZ (∏ p : S, q p) hlarge F
  have hactual := shiftedSmoothProductFiniteWeights_map_event center width hwidth hZ
    (fun x j => (x j : ZMod (∏ p : S, q p))) F
  have hF (x : J → ℤ) : F (fun j => (x j : ZMod (∏ p : S, q p))) =
      (∀ p : S, E p (fun j => (x j : ZMod (p.val ^ a p)))) := by
    simp only [F, coefficientCRTEquiv_intCast, q]
  simp only [hF] at hactual
  rw [← hactual] at htransfer
  have huniform : (uniform (J → ZMod (∏ p : S, q p))).eventProbability F ≤
      1 / ((∏ p : S, p.val ^ a p : ℕ) : ℝ) ^ 10 := by
    rw [uniform_coefficientCRT_event q hq E]
    calc
      _ ≤ ∏ p : S, 1 / ((p.val ^ a p : ℕ) : ℝ) ^ 10 :=
    Finset.prod_le_prod₀ (fun p _ => (uniform _).eventProbability_nonneg (E p)) (fun p _ => hprob p)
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

def smoothResiduePrimeBad {J : Type*} (P : Finset ℕ)
    (E : ∀ p : P, ∀ a : ℕ, (J → ZMod (p.val ^ a)) → Prop)
    (p a : ℕ) (x : J → ℤ) : Prop :=
  ∃ hp : p ∈ P, E ⟨p, hp⟩ a (fun j => (x j : ZMod (p ^ a)))

theorem smoothResidue_badPrimeProduct_probability {J : Type*} [Fintype J]
    (center width : J → ℝ) (hwidth : ∀ j, 0 < width j)
    (hZ : 0 < shiftedSmoothProductMass center width)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (E : ∀ p : P, ∀ a : ℕ, (J → ZMod (p.val ^ a)) → Prop)
    {Qs Q R : ℕ} (hprime : ∀ p ∈ P, p.Prime)
    (hQs : 2 ≤ Qs) (hQ : 1 ≤ Q) (hR : 0 < R)
    (hdepth : ∀ p ∈ P, p ^ A p ≤ Q)
    (hprob : ∀ (p : P) a, 0 < a → a ≤ A p → Qs ≤ p.val ^ a →
      (uniform (J → ZMod (p.val ^ a))).eventProbability (E p a) ≤
        1 / ((p.val ^ a : ℕ) : ℝ) ^ 10)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (max Q (R ^ 2) : ℕ) ≤ width j)
    {η : ℝ} (hη : 0 ≤ η)
    (herror : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
      (max Q (R ^ 2) : ℕ) / width j) ≤ η) :
    (shiftedSmoothProductFiniteWeights center width hwidth hZ).eventProbability
      (fun x => smallPrimePowerCorrection Qs * R <
        ∏ p ∈ P, p ^ largestTestedBadDepth A
          (fun p a x => smoothResiduePrimeBad P E p a x.val) p x) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  apply largestBadPrimeProduct_probability_bounded _ P A _ hprime hQs hQ hR hdepth hη
  intro T hTP a ha hd
  let (p : T) : NeZero (p.val ^ a p) := ⟨pow_ne_zero _ (hprime p (hTP p.property)).ne_zero⟩
  let F (p : T) := E ⟨p.val, hTP p.property⟩ (a p)
  have hprod : (∏ p : T, p.val ^ a p) = ∏ p ∈ T, p ^ a p :=
    Finset.prod_coe_sort T (fun p => p ^ a p)
  have hd' : (∏ p : T, p.val ^ a p) ≤ max Q (R ^ 2) := by
    rw [hprod]
    exact hd
  have hs (j) : 8 * (probabilityProfileLipschitz : ℝ) * (∏ p : T, p.val ^ a p) ≤ width j :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hd') (by positivity)).trans (hlarge j)
  have h := shiftedSmoothProductFiniteWeights_primePower_event center width hwidth hZ T a
    (fun p hp => hprime p (hTP hp)) F
    (fun p => hprob ⟨p.val, hTP p.property⟩ (a p) (ha p p.property).1
      (ha p p.property).2.1 (ha p p.property).2.2) hs
  have hevents : (fun x : rectangularWeightIndices center width 1 =>
      ∀ p ∈ T, smoothResiduePrimeBad P E p (a p) x.val) =
      (fun x => ∀ p : T, F p (fun j => (x.val j : ZMod (p.val ^ a p)))) := by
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

theorem exists_early_smoothResidue_badPrimeProduct_cutoff (Qs : ℕ) (hQs : 2 ≤ Qs)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (J : Type*) [Fintype J]
      (center width : J → ℝ) (hwidth : ∀ j, 0 < width j)
      (hZ : 0 < shiftedSmoothProductMass center width)
      (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
      (E : ∀ p : P, ∀ a : ℕ, (J → ZMod (p.val ^ a)) → Prop) (Q : ℕ),
      (∀ p ∈ P, p.Prime) → 1 ≤ Q → (∀ p ∈ P, p ^ A p ≤ Q) →
      (∀ (p : P) a, 0 < a → a ≤ A p → Qs ≤ p.val ^ a →
        (uniform (J → ZMod (p.val ^ a))).eventProbability (E p a) ≤
          1 / ((p.val ^ a : ℕ) : ℝ) ^ 10) →
      (∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (max Q (R ^ 2) : ℕ) ≤ width j) →
      (∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (max Q (R ^ 2) : ℕ) / width j) ≤
        δ / (2 * ((Q : ℝ) + (R : ℝ) ^ 2)) →
      (shiftedSmoothProductFiniteWeights center width hwidth hZ).eventProbability
        (fun x => smallPrimePowerCorrection Qs * R <
          ∏ p ∈ P, p ^ largestTestedBadDepth A
            (fun p a x => smoothResiduePrimeBad P E p a x.val) p x) ≤ δ := by
  obtain ⟨R, hR, hradius⟩ := exists_early_badPrime_radius hδ
  refine ⟨R, hR, ?_⟩
  intro J _ center width hwidth hZ P A _ E Q hprime hQ hdepth hprob hlarge herror
  exact (smoothResidue_badPrimeProduct_probability center width hwidth hZ P A E hprime hQs hQ hR
    hdepth hprob hlarge (hradius Q hQ).1.le herror).trans (hradius Q hQ).2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ProductTupleSupport
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : I → Type*} [∀ i, Fintype (X i)]

theorem productTuplePoint_weight_ne_zero (μ : ∀ i, FiniteProbabilityWeights (X i))
    (a : J → I) (ha : Function.Injective a) (v : ∀ j, X (a j)) (base : ∀ i, X i)
    (hb : (FiniteProbabilityWeights.pi μ).weight base ≠ 0)
    (hv : (FiniteProbabilityWeights.pi (fun j => μ (a j))).weight v ≠ 0) :
    (FiniteProbabilityWeights.pi μ).weight (productTuplePoint a ha v base) ≠ 0 := by
  change (∏ i, (μ i).weight (base i)) ≠ 0 at hb
  change (∏ j, (μ (a j)).weight (v j)) ≠ 0 at hv
  change (∏ i, (μ i).weight (productTuplePoint a ha v base i)) ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  by_cases hi : i ∈ Finset.univ.image a
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    rw [productTuplePoint_apply]
    exact Finset.prod_ne_zero_iff.mp hv j (Finset.mem_univ j)
  · have he : productTuplePoint a ha v base i = base i := by
      simp only [productTuplePoint, productSubtypePoint, hi, dite_false]
    rw [he]
    exact Finset.prod_ne_zero_iff.mp hb i (Finset.mem_univ i)

theorem exists_positive_productTuplePoint (μ : ∀ i, FiniteProbabilityWeights (X i))
    (a : J → I) (ha : Function.Injective a) (v : ∀ j, X (a j))
    (hv : (FiniteProbabilityWeights.pi (fun j => μ (a j))).weight v ≠ 0) :
    ∃ x : ∀ i, X i, (FiniteProbabilityWeights.pi μ).weight x ≠ 0 ∧ ∀ j, x (a j) = v j := by
  obtain ⟨base, hb⟩ := (FiniteProbabilityWeights.pi μ).exists_weight_ne_zero
  exact ⟨productTuplePoint a ha v base, productTuplePoint_weight_ne_zero μ a ha v base hb hv,
    productTuplePoint_apply a ha v base⟩

end Erdos3

end

end OAI
end

