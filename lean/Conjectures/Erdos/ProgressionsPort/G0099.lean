import Conjectures.Erdos.ProgressionsPort.G0047
import Conjectures.Erdos.ProgressionsPort.G0095
import Conjectures.Erdos.ProgressionsPort.G0096

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Estimates.MixedCoveredSiteExtraction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {I J Q : Fin m → Type*} {n : Fin m → ℕ}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (d : ℕ)

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))

theorem mixedCoveredBooleanSiteValue_point_norm
    (z : MixedCoveredJetSource I jets Q n d) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hz : ∀ j r, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d z j r).1‖ ≤ c j)
    (s : Finset α) (j : Fin m) :
    ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (mixedCoveredBooleanSiteValue d z s) j ()).1‖ ≤
      (Fintype.card (jets j) : ℝ) * c j := by
  calc
    _ = ‖∑ r : jets j, boundedBooleanReconstructionMatrix α (j.val + 1) s r •
        normalizedLatticePoint (euclideanSubspace (U j)) (b j) (mixedCoveredJetCoordinates U o d z j r).1‖ :=
      congrArg norm (mixedCoveredJetIntegerImage_point U o b d
        (fun j (_ : Unit) => boundedBooleanReconstructionMatrix α (j.val + 1) s) z j ())
    _ ≤ ∑ r : jets j, ‖boundedBooleanReconstructionMatrix α (j.val + 1) s r •
      normalizedLatticePoint (euclideanSubspace (U j)) (b j) (mixedCoveredJetCoordinates U o d z j r).1‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _r : jets j, c j := by
      apply Finset.sum_le_sum
      intro r _
      by_cases h : r.val ⊆ s
      · simpa only [boundedBooleanReconstructionMatrix, ite_eq_left h, one_zsmul] using hz j r
      · simpa only [boundedBooleanReconstructionMatrix, ite_eq_right h, zero_zsmul, norm_zero] using hc j
    _ = _ := by simp

theorem mixedCoveredBooleanSiteValue_mem_quarter
    (z : MixedCoveredJetSource I jets Q n d) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hz : ∀ j r, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d z j r).1‖ ≤ c j)
    (hbudget : ∀ j, (Fintype.card (jets j) : ℝ) * c j ≤ 1 / 4) (s : Finset α) :
    mixedCoveredBooleanSiteValue d z s ∈ mixedCoveredJetRegion (E := Q) U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
  intro j _ t _
  refine ⟨?_, Set.mem_univ _⟩
  intro i
  cases t
  have h := (mixedCoveredBooleanSiteValue_point_norm U o b d z c hc hz s j).trans (hbudget j)
  have hi : |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (mixedCoveredBooleanSiteValue d z s) j ()).1 i| ≤
      ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (mixedCoveredJetCoordinates U o d (mixedCoveredBooleanSiteValue d z s) j ()).1‖ := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_apply_le (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (mixedCoveredJetCoordinates U o d (mixedCoveredBooleanSiteValue d z s) j ()).1) i
  exact hi.trans h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {I J E : Fin m → Type*} {n : Fin m → ℕ}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable (rowSets : Fin m → Finset (Finset α))
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ) (d : ℕ)

local notation "O" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})

omit [Fintype α] in
theorem mixedCoveredRowsSiteValue_point_norm
    (z : MixedCoveredJetSource I O E n d) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hz : ∀ j t, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d z j t).1‖ ≤ c j)
    (s : Finset α) (j : Fin m) :
    ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (mixedCoveredRowsSiteValue rowSets d z s) j ()).1‖ ≤
      (rowSets j).card * c j := by
  calc
    _ = ‖∑ t : O j, rowRestrictedSiteMatrix (rowSets j) s t •
        normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (mixedCoveredJetCoordinates U o d z j t).1‖ :=
      congrArg norm (mixedCoveredJetIntegerImage_point U o b d
        (fun j (_ : Unit) => rowRestrictedSiteMatrix (rowSets j) s) z j ())
    _ ≤ ∑ t : O j, ‖rowRestrictedSiteMatrix (rowSets j) s t •
        normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (mixedCoveredJetCoordinates U o d z j t).1‖ := norm_sum_le _ _
    _ ≤ ∑ _t : O j, c j := by
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : t.val ⊆ s
      · simpa only [rowRestrictedSiteMatrix, booleanReconstructionMatrix,
          ite_eq_left ht, one_zsmul] using hz j t
      · simpa only [rowRestrictedSiteMatrix, booleanReconstructionMatrix,
          ite_eq_right ht, zero_zsmul, norm_zero] using hc j
    _ = _ := by simp

omit [Fintype α] in
theorem mixedCoveredRowsSiteValue_mem_quarter
    (z : MixedCoveredJetSource I O E n d) (c : Fin m → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hz : ∀ j t, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d z j t).1‖ ≤ c j)
    (hbudget : ∀ j, (rowSets j).card * c j ≤ 1 / 4) (s : Finset α) :
    mixedCoveredRowsSiteValue rowSets d z s ∈ mixedCoveredJetRegion (E := E) U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
  intro j _ t _
  refine ⟨?_, Set.mem_univ _⟩
  intro i
  cases t
  have hn := (mixedCoveredRowsSiteValue_point_norm rowSets U o b d z c hc hz s j).trans (hbudget j)
  have hi : |normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (mixedCoveredRowsSiteValue rowSets d z s) j ()).1 i| ≤
      ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (mixedCoveredRowsSiteValue rowSets d z s) j ()).1‖ := by
    simpa only [Real.norm_eq_abs] using
    PiLp.norm_apply_le (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (mixedCoveredRowsSiteValue rowSets d z s) j ()).1) i
  exact hi.trans hn

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set
open scoped BigOperators Classical

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {I J E : Fin m → Type*} {n : Fin m → ℕ}
variable (rowSets : Fin m → Finset (Finset α)) (d : ℕ)

local notation "rowTypes" => (fun j : Fin m => {t : Finset α // t ∈ rowSets j})
local notation "single" => (fun _ : Fin m => Unit)

noncomputable def mixedCoveredSiteArray
    (w : Finset α → MixedCoveredJetSource I single E n d) :
    MixedCoveredJetSource I (fun _ => Finset α) E n d :=
  (fun j => (fun i s => ((w s).1 j).1 i (), fun i s => ((w s).1 j).2 i ()),
    fun j s i => (w s).2 j () i)

noncomputable def mixedCoveredRowsOfSites
    (w : Finset α → MixedCoveredJetSource I single E n d) :
    MixedCoveredJetSource I rowTypes E n d :=
  mixedCoveredJetIntegerImage d (fun j => booleanJetExtractionMatrix (Subtype.val : rowTypes j → Finset α))
    (mixedCoveredSiteArray d w)

variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [NeZero d]

local notation "chart" => mixedCoveredJetChart U o b hb bW d
local notation "region" => mixedCoveredJetRegion (E := E) U o b d
  (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))

theorem mixedCoveredRowsOfSites_chart
    (z : MixedCoveredJetSource I rowTypes E n d)
    (w : Finset α → MixedCoveredJetSource I single E n d)
    (hw : ∀ s, chart (w s) = coveredRowsSiteValue rowSets U (chart z) s) :
    chart (mixedCoveredRowsOfSites rowSets d w) = chart z := by
  funext j t
  rw [mixedCoveredRowsOfSites, mixedCoveredJetIntegerImage_chart]
  change (∑ s : Finset α, booleanJetExtractionMatrix Subtype.val t s • chart (w s) j ()) = _
  simp only [hw, coveredRowsSiteValue]
  exact rowRestrictedReconstruction_zsmul_inverse (rowSets j) (chart z j) t

omit [∀ j, Fintype (E j)] [NeZero d] in
theorem mixedCoveredRowsOfSites_point_bound
    (w : Finset α → MixedCoveredJetSource I single E n d) (c : Fin m → ℝ)
    (_hc : ∀ j, 0 ≤ c j)
    (hw : ∀ s j, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (w s) j ()).1‖ ≤ c j)
    (j : Fin m) (t : rowTypes j) :
    ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (mixedCoveredRowsOfSites rowSets d w) j t).1‖ ≤
      Fintype.card (Finset α) * c j := by
  rw [mixedCoveredRowsOfSites, mixedCoveredJetIntegerImage_point]
  calc
    _ ≤ ∑ s : Finset α, ‖booleanJetExtractionMatrix Subtype.val t s •
        normalizedLatticePoint (euclideanSubspace (U j)) (b j)
          (mixedCoveredJetCoordinates U o d (w s) j ()).1‖ := norm_sum_le _ _
    _ ≤ ∑ _s : Finset α, c j := by
      apply Finset.sum_le_sum
      intro s _
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (booleanJetExtractionMatrix_abs_le_one Subtype.val t s)
        (hw s j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = _ := by simp

include hb bW in
theorem mixedCoveredRowsOfSites_recover
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region)
    (w : Finset α → MixedCoveredJetSource I single E n d)
    (hw : ∀ s, chart (w s) = coveredRowsSiteValue rowSets U (chart z) s)
    (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hpoint : ∀ s j, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (w s) j ()).1‖ ≤ c j)
    (hbudget : ∀ j, Fintype.card (Finset α) * c j ≤ 1 / 4) :
    mixedCoveredRowsOfSites rowSets d w = z := by
  have hregion : mixedCoveredRowsOfSites rowSets d w ∈ region := by
    intro j _ t _
    refine ⟨?_, Set.mem_univ _⟩
    intro i
    have hn := (mixedCoveredRowsOfSites_point_bound rowSets d U o b w c hc hpoint j t).trans (hbudget j)
    exact (PiLp.norm_apply_le (normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (mixedCoveredRowsOfSites rowSets d w) j t).1) i).trans hn
  exact (mixedCoveredJetChart_injOn U o b hb bW d
    (fun j (_ : rowTypes j) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hregion hz
      (mixedCoveredRowsOfSites_chart rowSets d U o b hb bW z w hw)

theorem mixedCoveredRowsOfSites_reconstructed_quarter
    (z : MixedCoveredJetSource I rowTypes E n d) (hz : z ∈ region)
    (w : Finset α → MixedCoveredJetSource I single E n d)
    (hw : ∀ s, chart (w s) = coveredRowsSiteValue rowSets U (chart z) s)
    (c : Fin m → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hpoint : ∀ s j, ‖normalizedLatticePoint (euclideanSubspace (U j)) (b j)
      (mixedCoveredJetCoordinates U o d (w s) j ()).1‖ ≤ c j)
    (hbudget : ∀ j, ((rowSets j).card + 1 : ℝ) * (Fintype.card (Finset α) * c j) ≤ 1 / 4)
    (s : Finset α) :
    mixedCoveredRowsSiteValue rowSets d z s ∈ mixedCoveredJetRegion (E := E) U o b d
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j)) := by
  have hnonneg (j : Fin m) : 0 ≤ (Fintype.card (Finset α) : ℝ) * c j :=
    mul_nonneg (Nat.cast_nonneg _) (hc j)
  have hrow (j : Fin m) : (Fintype.card (Finset α) : ℝ) * c j ≤ 1 / 4 := by
    have h := hbudget j
    have hn := hnonneg j
    nlinarith [Nat.cast_nonneg (α := ℝ) (rowSets j).card]
  have he := mixedCoveredRowsOfSites_recover rowSets d U o b hb bW z hz w hw c hc hpoint hrow
  apply mixedCoveredRowsSiteValue_mem_quarter rowSets U o b d z
    (fun j => Fintype.card (Finset α) * c j) hnonneg
  · intro j t
    rw [← he]
    exact mixedCoveredRowsOfSites_point_bound rowSets d U o b w c hc hpoint j t
  · intro j
    have h := hbudget j
    have hn := hnonneg j
    nlinarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteRowChartRadiusBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def finiteRowChartRadius (rows dim : ℕ) (C T : ℝ) : ℝ :=
  1 / (4 * ((rows : ℝ) + 1) * (C + 1) * ((dim : ℝ) + 1) * (T + 1))

theorem finiteRowChartRadius_pos (rows dim : ℕ) {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) :
    0 < finiteRowChartRadius rows dim C T := by
  unfold finiteRowChartRadius
  positivity

theorem finiteRowChartRadius_budget (rows dim : ℕ) {C T R : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hsmall : R ≤ finiteRowChartRadius rows dim C T) :
    (rows : ℝ) * (C * (((dim : ℝ) + 1) * (T * R))) ≤ 1 / 4 := by
  have hd : 0 < 4 * ((rows : ℝ) + 1) * (C + 1) * ((dim : ℝ) + 1) * (T + 1) := by positivity
  have hr := (le_div_iff₀ hd).mp hsmall
  have hb : (rows : ℝ) * C * ((dim : ℝ) + 1) * T ≤
      ((rows : ℝ) + 1) * (C + 1) * ((dim : ℝ) + 1) * (T + 1) := by gcongr <;> linarith
  have hm := mul_le_mul_of_nonneg_right hb hR
  nlinarith only [hr, hm]

end Erdos3

end

section

namespace Erdos3

theorem finiteRowChartRadius_inv_le_exp (rows dim : ℕ) {C T P : ℝ}
    (hC : 0 ≤ C) (hT : 0 ≤ T) (hP : 0 ≤ P)
    (hr : (rows : ℝ) ≤ Real.exp P) (hd : (dim : ℝ) ≤ Real.exp P)
    (hCP : C ≤ Real.exp P) (hTP : T ≤ Real.exp P) :
    (finiteRowChartRadius rows dim C T)⁻¹ ≤ Real.exp (4 * P + 6) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hunit : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hP
  have hadd {a : ℝ} (ha : a ≤ Real.exp P) : a + 1 ≤ Real.exp (P + 1) := by
    calc
      _ ≤ 2 * Real.exp P := by linarith
      _ ≤ Real.exp P * Real.exp 1 := by nlinarith [Real.exp_pos P]
      _ = _ := (Real.exp_add _ _).symm
  have hfour : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) htwo 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  simp only [finiteRowChartRadius, one_div, inv_inv]
  calc
    _ ≤ Real.exp 2 * Real.exp (P + 1) * Real.exp (P + 1) * Real.exp (P + 1) * Real.exp (P + 1) := by
      gcongr
      · exact hadd hr
      · exact hadd hCP
      · exact hadd hd
      · exact hadd hTP
    _ = _ := by simp only [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PhysicalSiteProjection
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

variable {X : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j e, coefficients (p j) e ∈ U j)

noncomputable def physicalEuclideanSitePoint (w : X → ℝ) (j : Fin m) : euclideanSubspace (U j) :=
  (euclideanSubspaceArrayEquiv (U j)).symm
    (fun _ : Unit => eval w (restrictCoefficients (U j) (p j) (hm j)))

omit [∀ j, Fintype (J j)] in
theorem physicalEuclideanSitePoint_apply (w : X → ℝ) (j : Fin m) (i : J j) :
    (physicalEuclideanSitePoint U p hm w j).val i = eval w (p j) i := by
  change (eval w (restrictCoefficients (U j) (p j) (hm j))).val i = _
  rw [eval_restrictCoefficients]

theorem physicalSingleSiteValue_eq_mk (d : ℕ) (w : X → ℝ) (j : Fin m) :
    physicalSingleSiteValue U d p hm w j () =
      QuotientAddGroup.mk ((d : ℝ)⁻¹ • physicalEuclideanSitePoint U p hm w j) := by
  apply (euclideanSubspaceTorusEquiv (U j)).injective
  change euclideanSubspaceTorusEquiv (U j)
    ((euclideanSubspaceTorusEquiv (U j)).symm _) =
      euclideanSubspaceTorusEquiv (U j) (QuotientAddGroup.mk' _
        ((d : ℝ)⁻¹ • physicalEuclideanSitePoint U p hm w j))
  rw [AddEquiv.apply_symm_apply, euclideanSubspaceTorusEquiv_mk]
  congr 1

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 555000 in
theorem physicalSingleSiteValue_projection (d : ℕ) [NeZero d] (w : X → ℝ) (j : Fin m) :
    quotientIntegerCover
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup d
      (physicalSingleSiteValue U d p hm w j ()) =
        QuotientAddGroup.mk (physicalEuclideanSitePoint U p hm w j) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  apply (euclideanSubspaceTorusEquiv (U j)).injective
  change euclideanSubspaceTorusEquiv (U j)
    (d • (euclideanSubspaceTorusEquiv (U j)).symm
      (QuotientAddGroup.mk' (subspaceArrayIntegerLattice Unit (U j))
        (fun _ => (d : ℝ)⁻¹ • eval w (restrictCoefficients (U j) (p j) (hm j))))) = _
  rw [map_nsmul, AddEquiv.apply_symm_apply]
  change quotientIntegerCover (subspaceArrayIntegerLattice Unit (U j)) d
      (QuotientAddGroup.mk' _ ((d : ℝ)⁻¹ •
        (fun _ : Unit => eval w (restrictCoefficients (U j) (p j) (hm j))))) =
      euclideanSubspaceTorusEquiv (U j) (QuotientAddGroup.mk' _ (physicalEuclideanSitePoint U p hm w j))
  rw [euclideanSubspaceTorusEquiv_mk, quotientIntegerCover_mk, smul_smul, mul_inv_cancel₀ hd, one_smul]
  congr 1

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.NormalizedTwistSpatialPartition
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist
open scoped NNReal

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def frozenTorus
    (W : NormalizedPolynomialTwist X Y periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) (y : Y → UnitAddCircle) : ℂ :=
  W.mask residue * W.smooth (center, y)

theorem norm_frozenTorus_le
    (W : NormalizedPolynomialTwist X Y periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) (y : Y → UnitAddCircle) :
    ‖W.frozenTorus residue center y‖ ≤ 1 := by
  rw [frozenTorus, norm_mul]
  exact (mul_le_mul (W.mask_bound _) (W.smooth_bound _) (norm_nonneg _) zero_le_one).trans_eq
    (mul_one 1)

theorem frozenTorus_lipschitz
    (W : NormalizedPolynomialTwist X Y periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ) :
    LipschitzWith L (W.frozenTorus residue center) := by
  apply LipschitzWith.of_dist_le_mul
  intro y z
  have h := W.smooth_lipschitz.dist_le_mul (center, y) (center, z)
  simp only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] at h
  calc
    _ = ‖W.mask residue‖ * dist (W.smooth (center, y)) (W.smooth (center, z)) := by
      simp only [frozenTorus, dist_eq_norm, ← mul_sub, norm_mul]
    _ ≤ 1 * ((L : ℝ) * dist y z) :=
      mul_le_mul (W.mask_bound _) h dist_nonneg zero_le_one
    _ = _ := one_mul _

theorem frozenTorus_spatial_error
    (W : NormalizedPolynomialTwist X Y periodCap coverCap L)
    (residue : X → ZMod W.modulus) (x center : X → ℝ) (y : Y → UnitAddCircle) :
    ‖W.mask residue * W.smooth (x, y) - W.frozenTorus residue center y‖ ≤
      (L : ℝ) * dist x center := by
  have h := W.smooth_lipschitz.dist_le_mul (x, y) (center, y)
  simp only [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)] at h
  calc
    _ = ‖W.mask residue‖ * dist (W.smooth (x, y)) (W.smooth (center, y)) := by
      simp only [frozenTorus, dist_eq_norm, ← mul_sub, norm_mul]
    _ ≤ 1 * ((L : ℝ) * dist x center) :=
      mul_le_mul (W.mask_bound _) h dist_nonneg zero_le_one
    _ = _ := one_mul _

variable {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

noncomputable def frozenSpatialEval
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (center : X → ℝ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) : ℂ :=
  W.frozenTorus (fun i => (u i : ZMod W.modulus)) center
    (physicalGridFactorInput W.cover p (fun i => (u i : ℝ)))

theorem eval_sub_frozenSpatialEval
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (center : X → ℝ) (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    ‖W.eval N p u - W.frozenSpatialEval center p u‖ ≤
      (L : ℝ) * dist (fun i => (u i : ℝ) / N i) center :=
  W.frozenTorus_spatial_error _ _ _ _

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Classical NNReal

noncomputable def normalizedVertexRadius {X : Type*} [Fintype X] {q : ℕ}
    (N : X → ℕ) (V : Option (Fin q) × X → ℝ) (s : Finset (Fin q)) : ℝ :=
  ‖fun x => (V (none, x) + ∑ a ∈ s, V (some a, x)) / N x‖

theorem normalizedVertexRadius_nonneg {X : Type*} [Fintype X] {q : ℕ}
    (N : X → ℕ) (V : Option (Fin q) × X → ℝ) (s : Finset (Fin q)) :
    0 ≤ normalizedVertexRadius N V s := norm_nonneg _

theorem normalized_physicalVertex_norm_le {X : Type*} [Fintype X] {q : ℕ}
    (N : X → ℕ) (V : Option (Fin q) × X → ℝ) (s : Finset (Fin q))
    {z : Option (Fin q) × X → ℤ} (hz : z ∈ rectangularWeightIndices 0 V 1) :
    ‖fun x => (physicalCubeVertexValue (standardPhysicalCubeOutput z) s x : ℝ) / N x‖ ≤
      normalizedVertexRadius N V s := by
  apply (pi_norm_le_iff_of_nonneg (normalizedVertexRadius_nonneg N V s)).mpr
  intro x
  have hcoord (k : Option (Fin q)) : |(z (k, x) : ℝ)| ≤ V (k, x) :=
    rectangularWeightIndices_zero_bound V hz (k, x)
  have hvertex : |(physicalCubeVertexValue (standardPhysicalCubeOutput z) s x : ℝ)| ≤
      V (none, x) + ∑ a ∈ s, V (some a, x) := by
    simp only [physicalCubeVertexValue, standardPhysicalCubeOutput, Sum.elim_inl,
      Sum.elim_inr, Int.cast_add, Int.cast_sum]
    exact (abs_add_le _ _).trans (add_le_add (hcoord none)
      ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun a _ => hcoord (some a)))))
  calc
    _ = |(physicalCubeVertexValue (standardPhysicalCubeOutput z) s x : ℝ)| / N x := by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg (N x) : (0 : ℝ) ≤ N x)]
    _ ≤ (V (none, x) + ∑ a ∈ s, V (some a, x)) / N x :=
      div_le_div_of_nonneg_right hvertex (Nat.cast_nonneg _)
    _ ≤ |(V (none, x) + ∑ a ∈ s, V (some a, x)) / N x| := le_abs_self _
    _ ≤ normalizedVertexRadius N V s := by
      simpa only [Real.norm_eq_abs, normalizedVertexRadius] using
        norm_le_pi_norm (fun x => (V (none, x) + ∑ a ∈ s, V (some a, x)) / (N x : ℝ)) x

namespace NormalizedPolynomialTwist

variable {X : Type*} [Fintype X] {m q : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem selected_eval_sub_frozenSpatialEval
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (center : X → ℝ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (modulus : X → ℕ) (cells : Finset (ColumnResiduePattern (Option (Fin q)) X modulus))
    (s : Finset (Fin q)) (V : Option (Fin q) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells V z) :
    ‖(∑' z : Option (Fin q) × X → ℤ,
      ((selectedResidueSmoothPMF modulus cells V hV hZ z).toReal : ℂ) *
        W.eval N poly (physicalCubeVertexValue (standardPhysicalCubeOutput z) s)) -
      ∑' z : Option (Fin q) × X → ℤ,
        ((selectedResidueSmoothPMF modulus cells V hV hZ z).toReal : ℂ) *
          W.frozenSpatialEval center poly (physicalCubeVertexValue (standardPhysicalCubeOutput z) s)‖ ≤
      (L : ℝ) * (normalizedVertexRadius N V s + ‖center‖) := by
  have h := selectedResidueSmoothPMF_approximation modulus cells V hV hZ (fun _ => 1)
    (fun z => W.eval N poly (physicalCubeVertexValue (standardPhysicalCubeOutput z) s))
    (fun z => W.frozenSpatialEval center poly (physicalCubeVertexValue (standardPhysicalCubeOutput z) s))
    (mul_nonneg L.coe_nonneg (add_nonneg (normalizedVertexRadius_nonneg N V s) (norm_nonneg center)))
    (fun _ _ => by simp) ?_
  · simpa only [one_mul] using h
  intro z hz
  apply (W.eval_sub_frozenSpatialEval N center poly _).trans
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans
    (add_le_add (normalized_physicalVertex_norm_le N V s hz) le_rfl)

theorem selected_eval_sub_frozenSpatialEval_zero
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (modulus : X → ℕ) (cells : Finset (ColumnResiduePattern (Option (Fin q)) X modulus))
    (s : Finset (Fin q)) (V : Option (Fin q) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells V z) :
    ‖(∑' z : Option (Fin q) × X → ℤ,
      ((selectedResidueSmoothPMF modulus cells V hV hZ z).toReal : ℂ) *
        W.eval N poly (physicalCubeVertexValue (standardPhysicalCubeOutput z) s)) -
      ∑' z : Option (Fin q) × X → ℤ,
        ((selectedResidueSmoothPMF modulus cells V hV hZ z).toReal : ℂ) *
          W.frozenSpatialEval 0 poly (physicalCubeVertexValue (standardPhysicalCubeOutput z) s)‖ ≤
      (L : ℝ) * normalizedVertexRadius N V s := by
  simpa only [norm_zero, add_zero] using
    W.selected_eval_sub_frozenSpatialEval N 0 poly modulus cells s V hV hZ

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist
open scoped NNReal BigOperators Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def spatialPartitionLaw {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (x : X → ℝ) (hx : ∀ i, |x i| ≤ b) :
    FiniteProbabilityWeights (X → Fin (intervalSiteCount b r)) where
  weight k := ∏ i, intervalSiteWeight b r (k i) (x i)
  nonneg _ := Finset.prod_nonneg (fun i _ => (intervalSiteWeight_range b hr _ _).1)
  total := by
    rw [← Fintype.prod_sum (fun i (k : Fin (intervalSiteCount b r)) =>
      intervalSiteWeight b r k (x i))]
    simp only [intervalSiteWeight_sum hb hr _ (hx _), Finset.prod_const_one]

theorem spatialPartitionLaw_near {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (x : X → ℝ) (hx : ∀ i, |x i| ≤ b) (k : X → Fin (intervalSiteCount b r))
    (hk : (spatialPartitionLaw hb hr x hx).weight k ≠ 0) :
    dist x (fun i => intervalSiteCenter b r (k i)) ≤ 2 * r := by
  apply (dist_pi_le_iff (by positivity : 0 ≤ 2 * r)).mpr
  intro i
  have hi : intervalSiteWeight b r (k i) (x i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hk i (Finset.mem_univ i)
  exact (intervalSiteWeight_near b r (k i) (x i)
    (lt_of_le_of_ne (intervalSiteWeight_range b hr _ _).1 (Ne.symm hi))).le

theorem spatialPartition_error
    (W : NormalizedPolynomialTwist X Y periodCap coverCap L)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (residue : X → ZMod W.modulus) (x : X → ℝ) (hx : ∀ i, |x i| ≤ b)
    (y : Y → UnitAddCircle) :
    ‖W.mask residue * W.smooth (x, y) -
      ∑ k : X → Fin (intervalSiteCount b r), vectorIntervalSiteWeight b r k x *
        W.frozenTorus residue (fun i => intervalSiteCenter b r (k i)) y‖ ≤
      2 * (L : ℝ) * r := by
  let law := spatialPartitionLaw hb hr x hx
  have he := law.norm_complexMean_sub_le
    (fun _ => W.mask residue * W.smooth (x, y))
    (fun k => W.frozenTorus residue (fun i => intervalSiteCenter b r (k i)) y)
    (fun _ => 2 * (L : ℝ) * r) (fun k hk =>
      (W.frozenTorus_spatial_error residue x _ y).trans
        ((mul_le_mul_of_nonneg_left (spatialPartitionLaw_near hb hr x hx k hk) L.coe_nonneg).trans_eq
          (by ring)))
  rw [law.complexMean_const, law.mean_const] at he
  simpa only [FiniteProbabilityWeights.complexMean, law, spatialPartitionLaw,
    Complex.ofReal_prod, vectorIntervalSiteWeight] using he

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ContainedProgressionJetSourceLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hsize : ∀ j, (Fintype.card α + 1) * q ≤ H j)

local notation "weights" => principalResidueWeights B h H hH q hq r hsize
local notation "law" => containedProgressionResidueLaw B h L H step c hL hH hsubset q hq r hsize

private theorem finiteWeights_pi_curried_marginal
    {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Fintype K]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)]
    (p : ∀ i, FiniteProbabilityWeights (X i)) (e : J × K → I) (he : Function.Injective e)
    (q : ∀ j k, PMF (X (e (j, k)))) (hq : ∀ j k, (p (e (j, k))).toPMF = q j k) :
    (FiniteProbabilityWeights.pi p).toPMF.map (fun y j k => y (e (j, k))) =
      dependentProductPMF (fun j => dependentProductPMF (q j)) := by
  have hp : (FiniteProbabilityWeights.pi p).toPMF =
      dependentProductPMF (fun i => (p i).toPMF) := FiniteProbabilityWeights.toPMF_pi p
  have hm := congrArg (fun r : PMF (∀ i, X i) =>
    r.map (fun y j k => y (e (j, k)))) hp
  have h₁ := congrArg (fun r => r.map (fun y j k => y (j, k)))
    (dependentProductPMF_marginal (fun i => (p i).toPMF) e he)
  rw [PMF.map_comp] at h₁
  have h₂ := dependentProductPMF_curry (fun j k => (p (e (j, k))).toPMF)
  have h₃ : (fun j k => (p (e (j, k))).toPMF) = q := funext (fun j => funext (hq j))
  have h₄ := congrArg (fun r : ∀ j k, PMF (X (e (j, k))) =>
    dependentProductPMF (fun j => dependentProductPMF (r j))) h₃
  exact hm.trans (h₁.trans (h₂.trans h₄))

omit L step c hL hsubset in
theorem principalResidueWeights_axis_marginal (a : D) :
    (weights).toPMF.map (fun y (b : B a) (v : Fin (h a)) => y ⟨a,b,v⟩) =
      dependentProductPMF (fun b => dependentProductPMF (fun v =>
        (principalSupportedAxisSources B h H hH q hq r a (fun b v => hsize ⟨a,b,v⟩) b v).source.toPMF)) := by
  exact finiteWeights_pi_curried_marginal
    (fun j => scalarCubeResidueWeights α (H j) q (hH j) (fun _ => q) (r j)
      (fun _ => hq) (fun _ => le_rfl) (hsize j))
    (fun t : B a × Fin (h a) => (⟨a,t⟩ : PrincipalTupleIndex B h))
    (by intro x y hxy; simpa using hxy)
    (fun b v => (principalSupportedAxisSources B h H hH q hq r a
      (fun b v => hsize ⟨a,b,v⟩) b v).source.toPMF)
    (fun b v => (normalizedUniformCubeSource_toPMF α (H ⟨a,b,v⟩) q (hH _) (fun _ => q)
      (r ⟨a,b,v⟩) (fun _ => hq) (fun _ => le_rfl) (hsize _)).symm)

theorem containedProgressionResidueLaw_axis_integer_law (a : D) :
    (law).toPMF.map (fun y (b : B a) (v : Fin (h a)) i => (y ⟨a,b,v⟩ i : ℤ)) =
      dependentProductPMF (fun b => (dependentProductPMF (fun v =>
        (principalSupportedAxisSources B h H hH q hq r a (fun b v => hsize ⟨a,b,v⟩) b v).source.toPMF)).map
          (fun y v i => (if i = none then c ⟨a,b,v⟩ else 0) + (step ⟨a,b,v⟩ : ℤ) * (y v i : ℤ))) := by
  have hp := congrArg (fun p => p.map (fun y (b : B a) (v : Fin (h a)) i =>
      (if i = none then c ⟨a,b,v⟩ else 0) + (step ⟨a,b,v⟩ : ℤ) * (y b v i : ℤ)))
    (principalResidueWeights_axis_marginal B h H hH q hq r hsize a)
  rw [PMF.map_comp] at hp
  have hm := dependentProductPMF_map
    (fun b => dependentProductPMF (fun v =>
      (principalSupportedAxisSources B h H hH q hq r a (fun b v => hsize ⟨a,b,v⟩) b v).source.toPMF))
    (fun b y v i => (if i = none then c ⟨a,b,v⟩ else 0) + (step ⟨a,b,v⟩ : ℤ) * (y v i : ℤ))
  refine Eq.trans ?_ (hp.trans hm)
  rw [containedProgressionResidueLaw, FiniteProbabilityWeights.toPMF_fiberLaw, PMF.map_comp]
  apply FiniteProbabilityWeights.toPMF_map_congr_on_support
  intro y hy
  funext b v i
  exact containedProgressionCubeMap_value α (L ⟨a,b,v⟩) (H ⟨a,b,v⟩) (step ⟨a,b,v⟩)
    (c ⟨a,b,v⟩) (hL _) (hsubset _) (y ⟨a,b,v⟩)
    (principalResidueWeights_cube_support B h H hH q hq r hsize y hy _) i

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {D α : Type*} [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
variable (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (c : PrincipalTupleIndex B h → ℤ)
variable (hL : ∀ j, 0 < L j) (hH : ∀ j, 0 < H j)
variable (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
  Finset.Ico (0 : ℤ) (L j : ℤ))
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B h → Option α → ZMod q)
variable (hsize : ∀ j, (Fintype.card α + 1) * q ≤ H j)

local notation "weights" => principalResidueWeights B h H hH q hq r hsize
local notation "law" => containedProgressionResidueLaw B h L H step c hL hH hsubset q hq r hsize

theorem containedProgressionResidueLaw_jet_sum_law (a : D)
    (coeff : B a → NormalizedScalarCubeSource Empty)
    (rows : Finset (Finset α)) (offset : B a → ℤ) (shift : rows → ℤ) :
    let sources := principalSupportedAxisSources B h H hH q hq r a (fun b v => hsize ⟨a,b,v⟩)
    let lower := fun (b : B a) (v : Fin (h a)) (i : Option α) => if i = none then c ⟨a,b,v⟩ else 0
    let strides := fun (b : B a) (v : Fin (h a)) (_ : Option α) => step ⟨a,b,v⟩
    (weightedModerateIntegerProductSource coeff sources).toPMF.map
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows offset shift) =
      (dependentProductPMF (fun b => (coeff b).source.toPMF.map (fun z => (z none : ℤ)))).bind
        (fun z => (law).toPMF.map (fun y => shift + ∑ b, fun t : rows =>
          (offset b + z b) * integerBooleanBlockJet (fun v i => (y ⟨a,b,v⟩ i : ℤ)) t)) := by
  intro sources lower strides
  refine (weightedAffineModerateProductSource_affine_law coeff sources lower strides rows offset shift).trans ?_
  have hp := congrArg (fun p : PMF (B a → Fin (h a) → Option α → ℤ) =>
    (dependentProductPMF (fun b => (coeff b).source.toPMF.map (fun z => (z none : ℤ)))).bind
      (fun z => p.map (fun y => shift + ∑ b, fun t : rows =>
        (offset b + z b) * integerBooleanBlockJet (y b) t)))
    (containedProgressionResidueLaw_axis_integer_law B h L H step c hL hH hsubset q hq r hsize a).symm
  simp only [PMF.map_comp, Function.comp_def] at hp
  convert hp using 1
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedSupportedSlicedResidueGrid
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal

theorem positiveAffineModerate_grid_approximation_on_cover
    {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (hs : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hv : ∀ b j i, 0 < v b j i)
    (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (hpositive : ∀ b z, (c b).source.weight z ≠ 0 → ((c b).length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hlen : ∀ b j, L ≤ (s b j).length)
    (K M t : ℕ) [NeZero M]
    (hscale : ∀ b, (M : ℝ) / (((c b).length : ℝ) * ∏ j, ((s b j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : positiveModerateSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t) :
    let F := positiveModerateSpectrumCover J M n U V L
      (positiveModerateRetainedBias n J.card t U V W ε);
      (F.card : ℝ) ≤ positiveModerateSpectrumCardBudget n J.card t U V W ε ∧
      ∀ shift z : J → ℤ,
        ‖(integerGridDensity (weightedModerateIntegerProductSource c s)
            (weightedAffineModerateIntegerJetSum c s u v J (fun _ => 0) shift) K M z : ℂ) -
          weightedAffineModerateGridApproximation c s u v K M J (fun _ => 0) shift z F‖ ≤
            ((K : ℝ) / M) ^ J.card * ε := by
  intro F
  obtain ⟨hζ, hζ1, hacc⟩ := positiveModerateRetainedBias_spec n J.card t (V := V) hU hW hε hε1
  have htail := weightedPositiveAffineModerate_uniform_spectrum_tail c s A hA hU hc hs
    (fun b j i => (u b j i : ℝ)) v hv hstride hpositive hV hW hL hζ hζ1 hε.le hlen
    (Nat.pos_of_ne_zero (NeZero.ne M)) hscale J hJ hB hsize hacc
  refine ⟨?_, fun shift z => ?_⟩
  · simpa only [Fintype.card_coe] using
      positiveModerateSpectrumCover_card_budget J M n t hU hV hW hL hε hε1
        (by simpa only [Fintype.card_coe] using hsize)
  · exact weightedAffineModerateGridDensity_error_of_tail c s u v K M J (fun _ => 0) F
      (by simpa only [Int.cast_zero] using htail) shift z

theorem positiveAffineModerate_grid_approximation
    {B I : Type*} [Fintype B] [DecidableEq B] [Fintype I] [DecidableEq I] {n : ℕ}
    (c : B → NormalizedScalarCubeSource Empty)
    (s : B → Fin (n + 1) → NormalizedScalarCubeSource I)
    (u : B → Fin (n + 1) → Option I → ℤ) (v : B → Fin (n + 1) → Option I → ℕ)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U V W L ε : ℝ}
    (hU : 1 ≤ U) (hc : ∀ b, ScalarCubePrimitiveBudget (c b) A U)
    (hs : ∀ b j, ScalarCubePrimitiveBudget (s b j) A U)
    (hv : ∀ b j i, 0 < v b j i)
    (hstride : ∀ b j i, ((v b j i * (s b j).modulus i : ℕ) : ℝ) ≤ U)
    (hpositive : ∀ b z, (c b).source.weight z ≠ 0 → ((c b).length : ℝ) / 4 ≤ (z none : ℝ))
    (hV : 0 ≤ V) (hW : 0 ≤ W) (hL : 0 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hlen : ∀ b j, L ≤ (s b j).length)
    (K M t : ℕ) [NeZero M]
    (hscale : ∀ b, (M : ℝ) / (((c b).length : ℝ) * ∏ j, ((s b j).length : ℝ)) ≤ V)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hB : positiveModerateSpectrumBlockCount n J.card t ≤ Fintype.card B)
    (hsize : (M : ℝ) ^ J.card ≤ W * L ^ t) :
    ∃ F : Finset (J → Fin M),
      (F.card : ℝ) ≤ positiveModerateSpectrumCardBudget n J.card t U V W ε ∧
      ∀ shift z : J → ℤ,
        ‖(integerGridDensity (weightedModerateIntegerProductSource c s)
            (weightedAffineModerateIntegerJetSum c s u v J (fun _ => 0) shift) K M z : ℂ) -
          weightedAffineModerateGridApproximation c s u v K M J (fun _ => 0) shift z F‖ ≤
            ((K : ℝ) / M) ^ J.card * ε := by
  let ζ := positiveModerateRetainedBias n J.card t U V W ε
  let F := positiveModerateSpectrumCover J M n U V L ζ
  obtain ⟨hζ, hζ1, hacc⟩ := positiveModerateRetainedBias_spec n J.card t (V := V) hU hW hε hε1
  have htail := weightedPositiveAffineModerate_uniform_spectrum_tail c s A hA hU hc hs
    (fun b j i => (u b j i : ℝ)) v hv hstride hpositive hV hW hL hζ hζ1 hε.le hlen
    (Nat.pos_of_ne_zero (NeZero.ne M)) hscale J hJ hB hsize hacc
  refine ⟨F, ?_, fun shift z => ?_⟩
  · simpa only [Fintype.card_coe] using
      positiveModerateSpectrumCover_card_budget J M n t hU hV hW hL hε hε1
        (by simpa only [Fintype.card_coe] using hsize)
  · exact weightedAffineModerateGridDensity_error_of_tail c s u v K M J (fun _ => 0) F
      (by simpa only [Int.cast_zero] using htail) shift z

end Erdos3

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
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hsize : ∀ t, (Fintype.card α + 1) * q ≤ H t)
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedProgressionResidueLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q hq r hsize

noncomputable def allocatedSlicedResidueJetPMF
    (rows : Finset (Finset α)) (shift : rows → ℤ) : PMF (rows → ℤ) :=
  (dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
    allocatedLayerIntegerPMFs B U basis hR hσ S j i
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))).bind
    (fun coeff => (conditioned).toPMF.map (fun y =>
      shift + ∑ b, fun t : rows => coeff b *
        integerBooleanBlockJet (fun v k => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ k : ℤ)) t))

theorem allocatedSlicedResidueJetPMF_source
    (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (shift : rows → ℤ) :
    let sources := principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
      ⟨j, Sum.inr i⟩ (fun b v => hsize ⟨⟨j,Sum.inr i⟩,b,v⟩)
    let coeff := fun _ : B ⟨j,Sum.inr i⟩ => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
    let lower := fun (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) (a : Option α) =>
      if a = none then c ⟨⟨j,Sum.inr i⟩,b,v⟩ else 0
    let strides := fun (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) (_ : Option α) =>
      step ⟨⟨j,Sum.inr i⟩,b,v⟩
    (weightedModerateIntegerProductSource coeff sources).toPMF.map
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift) =
      allocatedSlicedResidueJetPMF B U basis hR hσ S q hq r H step c hH hsubset hsize j i rows shift := by
  intro sources coeff lower strides
  have hp := containedProgressionResidueLaw_jet_sum_law B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S)
    hH hsubset q hq r hsize ⟨j,Sum.inr i⟩ coeff rows (fun _ => 0) shift
  dsimp only at hp
  have hc := congrArg (fun p : B ⟨j,Sum.inr i⟩ → PMF ℤ => dependentProductPMF p)
    (funext (fun b => allocatedPrincipalNormalizedSource_law B U basis hR hσ S j i hactive b))
  rw [hc] at hp
  simp only [zero_add] at hp
  convert hp using 1 <;> rfl

theorem allocatedSlicedResidueJetPMF_constant_mixture
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value) :
    (conditioned).toPMF.bind (fun y =>
      integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)) =
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none)).bind
        (fun z => allocatedSlicedResidueJetPMF B U basis hR hσ S q hq r H step c hH hsubset hsize j i rows
          (fun t => booleanCoefficient (fun _ : Finset α => z) t)) := by
  let p := (conditioned).toPMF
  let a := dependentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
    allocatedLayerIntegerPMFs B U basis hR hσ S j i
      (principalCoefficientSlot (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b))
  let constLaw := allocatedLayerIntegerPMFs B U basis hR hσ S j i
    (principalCoefficientChoice (G := G) (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none)
  let f (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
      (z : ℤ) (coeff : B ⟨j, Sum.inr i⟩ → ℤ) : rows → ℤ :=
    (fun t : rows => booleanCoefficient (fun _ : Finset α => z) t) +
      ∑ b, fun t : rows => coeff b * integerBooleanBlockJet
        (fun v k => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ k : ℤ)) t
  have hpoint y : integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
        (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i) =
      constLaw.bind (fun z => a.map (f y z)) := by
    rw [allocatedPhysicalGridJetPMF_principal B U basis hR hσ S j i hgrid,
      independentProductPMF_option, PMF.map_bind]
    simp only [PMF.map_comp]
    apply congrArg (fun k : ℤ → PMF (rows → ℤ) => constLaw.bind k)
    funext z
    apply congrArg (fun g : (B ⟨j, Sum.inr i⟩ → ℤ) → rows → ℤ => a.map g)
    funext coeff t
    simp only [Function.comp_apply, f, Pi.add_apply, Finset.sum_apply,
      Option.elim_none, Option.elim_some]
  simp_rw [hpoint]
  change p.bind (fun y => constLaw.bind (fun z => a.map (f y z))) =
    constLaw.bind (fun z => a.bind (fun coeff => p.map (fun y => f y z coeff)))
  refine (PMF.bind_comm p constLaw (fun y z => a.map (f y z))).trans ?_
  apply congrArg (fun k : ℤ → PMF (rows → ℤ) => constLaw.bind k)
  funext z
  exact PMF.bind_comm p a (fun y coeff => PMF.pure (f y z coeff))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hsize : ∀ t, (Fintype.card α + 1) * q ≤ H t)
variable (j : Fin m) (i : Fin (n j))

noncomputable def allocatedSlicedGridDensity (M : ℕ) (rows : Finset (Finset α))
    (shift z : rows → ℤ) : ℝ :=
  (basisAxisScale (basis j) i : ℝ) ^ rows.card *
    (((allocatedSlicedResidueJetPMF B U basis hR hσ S q hq r H step c hH hsubset hsize j i rows shift).map
      (integerGridResidue M)) (integerGridResidue M z)).toReal

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)

local notation "coeff" => (fun _ : B (Sigma.mk j (Sum.inr i)) =>
  allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) (fun b v => hsize (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

theorem allocatedSlicedGridDensity_approximation
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {C ε : ℝ} {M : ℕ} [NeZero M] (hC : 0 ≤ C)
    (hMK : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := (C / (2 * gamma)) / δ ^ (j.val + 1)
    let t := (layerTailDegree m + 1) * rows.card
    let W := C ^ rows.card / δ ^ t
    ∃ F : Finset (rows → Fin M),
      (F.card : ℝ) ≤ positiveModerateSpectrumCardBudget j.val rows.card t P V W ε ∧
      ∀ shift z : rows → ℤ,
        ‖(allocatedSlicedGridDensity B U basis hR hσ S q hq r H step c hH hsubset hsize j i M rows shift z : ℂ) -
          weightedAffineModerateGridApproximation coeff sources lower strides
            (basisAxisScale (basis j) i) M rows (fun _ => 0) shift z F‖ ≤
          ((basisAxisScale (basis j) i : ℝ) / M) ^ rows.card * ε := by
  intro V t W
  have hc := (allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP
  have hs (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) :=
    (principalSupportedAxisSources_primitive B (layerSamplerDegree I n) H hH q hq r
      ⟨j,Sum.inr i⟩ (fun b v => hsize ⟨⟨j,Sum.inr i⟩,b,v⟩) b v A).mono hsP
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hscale (b : B ⟨j,Sum.inr i⟩) :
      (M : ℝ) / (((coeff b).length : ℝ) * ∏ v, (((sources) b v).length : ℝ)) ≤ V := by
    exact dense_slice_product_ratio (fun v => (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) hδ
      (Nat.cast_pos.mpr S.positive) (Nat.cast_pos.mpr (coeff b).length_pos) (Nat.cast_nonneg M)
      (hlength b) (allocatedPrincipalNormalizedSource_grid_ratio B U basis hR S j i hactive hC hMK)
  have hcard : (M : ℝ) ^ rows.card ≤ W * (δ * S.value) ^ t :=
    dense_slice_grid_cardinality rows.card t hδ
      (allocatedGrid_modulus_cardinality B U basis S j i hgrid hC hMK rows.card)
  obtain ⟨F, hF, he⟩ := positiveAffineModerate_grid_approximation coeff sources lower strides A hA
    hc.one_le (fun _ => hc) hs (fun b v _ => hstep b v) (fun b v _ => hstride b v)
    (fun _ z hz => allocatedPrincipalNormalizedSource_positive_support B U basis hR S j i hactive z hz)
    hV hW (mul_pos hδ (Nat.cast_pos.mpr S.positive)).le hε hε1 hlength
    (basisAxisScale (basis j) i) M t hscale rows hrows hB hcard
  refine ⟨F,hF,fun shift z => ?_⟩
  have hlaw := allocatedSlicedResidueJetPMF_source B U basis hR hσ S q hq r H step c hH hsubset hsize
    j i hactive rows shift
  have hd := integerGridDensity_eq_of_pmf_image (weightedModerateIntegerProductSource coeff sources)
    (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift)
    _ hlaw (basisAxisScale (basis j) i) M z
  have hd' : integerGridDensity (weightedModerateIntegerProductSource coeff sources)
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift)
      (basisAxisScale (basis j) i) M z =
        allocatedSlicedGridDensity B U basis hR hσ S q hq r H step c hH hsubset hsize j i M rows shift z := by
    simpa only [allocatedSlicedGridDensity, Fintype.card_coe] using hd
  rw [← hd']
  exact he shift z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

noncomputable def allocatedSupportedSlicedGridDensity (M : ℕ) (rows : Finset (Finset α))
    (shift z : rows → ℤ) : ℝ :=
  (basisAxisScale (basis j) i : ℝ) ^ rows.card *
    (((allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows shift).map
      (integerGridResidue M)) (integerGridResidue M z)).toReal

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "coeff" => (fun _ : B (Sigma.mk j (Sum.inr i)) =>
  allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

theorem allocatedSupportedSlicedGridDensity_approximation_on_cover
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {C ε : ℝ} {M : ℕ} [NeZero M] (hC : 0 ≤ C)
    (hMK : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := (C / (2 * gamma)) / δ ^ (j.val + 1)
    let t := (layerTailDegree m + 1) * rows.card
    let W := C ^ rows.card / δ ^ t
    let F := positiveModerateSpectrumCover rows M j.val P V (δ * S.value)
      (positiveModerateRetainedBias j.val rows.card t P V W ε);
      (F.card : ℝ) ≤ positiveModerateSpectrumCardBudget j.val rows.card t P V W ε ∧
      ∀ shift z : rows → ℤ,
        ‖(allocatedSupportedSlicedGridDensity B U basis hR hσ S q r H step c hH hsubset hcell j i M rows shift z : ℂ) -
          weightedAffineModerateGridApproximation coeff sources lower strides
            (basisAxisScale (basis j) i) M rows (fun _ => 0) shift z F‖ ≤
          ((basisAxisScale (basis j) i : ℝ) / M) ^ rows.card * ε := by
  intro V t W F
  have hc := (allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP
  have hs (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) :=
    (principalSupportedAxisSources_primitive B (layerSamplerDegree I n) H hH q hq r
      ⟨j,Sum.inr i⟩ hsize b v A).mono hsP
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hscale (b : B ⟨j,Sum.inr i⟩) :
      (M : ℝ) / (((coeff b).length : ℝ) * ∏ v, (((sources) b v).length : ℝ)) ≤ V := by
    exact dense_slice_product_ratio (fun v => (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) hδ
      (Nat.cast_pos.mpr S.positive) (Nat.cast_pos.mpr (coeff b).length_pos) (Nat.cast_nonneg M)
      (hlength b) (allocatedPrincipalNormalizedSource_grid_ratio B U basis hR S j i hactive hC hMK)
  have hcard : (M : ℝ) ^ rows.card ≤ W * (δ * S.value) ^ t :=
    dense_slice_grid_cardinality rows.card t hδ
      (allocatedGrid_modulus_cardinality B U basis S j i hgrid hC hMK rows.card)
  obtain ⟨hF, he⟩ := positiveAffineModerate_grid_approximation_on_cover coeff sources lower strides A hA
    hc.one_le (fun _ => hc) hs (fun b v _ => hstep b v) (fun b v _ => hstride b v)
    (fun _ z hz => allocatedPrincipalNormalizedSource_positive_support B U basis hR S j i hactive z hz)
    hV hW (mul_pos hδ (Nat.cast_pos.mpr S.positive)).le hε hε1 hlength
    (basisAxisScale (basis j) i) M t hscale rows hrows hB hcard
  refine ⟨hF,fun shift z => ?_⟩
  have hlaw := allocatedSupportedSlicedResidueJetPMF_source B U basis hR hσ S q hq r H step c hH hsubset hcell
    j i hactive hsize rows shift
  have hd := integerGridDensity_eq_of_pmf_image (weightedModerateIntegerProductSource coeff sources)
    (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift)
    _ hlaw (basisAxisScale (basis j) i) M z
  have hd' : integerGridDensity (weightedModerateIntegerProductSource coeff sources)
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift)
      (basisAxisScale (basis j) i) M z =
        allocatedSupportedSlicedGridDensity B U basis hR hσ S q r H step c hH hsubset hcell j i M rows shift z := by
    simpa only [allocatedSupportedSlicedGridDensity, Fintype.card_coe] using hd
  rw [← hd']
  exact he shift z

theorem allocatedSupportedSlicedGridDensity_approximation
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {C ε : ℝ} {M : ℕ} [NeZero M] (hC : 0 ≤ C)
    (hMK : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := (C / (2 * gamma)) / δ ^ (j.val + 1)
    let t := (layerTailDegree m + 1) * rows.card
    let W := C ^ rows.card / δ ^ t
    ∃ F : Finset (rows → Fin M),
      (F.card : ℝ) ≤ positiveModerateSpectrumCardBudget j.val rows.card t P V W ε ∧
      ∀ shift z : rows → ℤ,
        ‖(allocatedSupportedSlicedGridDensity B U basis hR hσ S q r H step c hH hsubset hcell j i M rows shift z : ℂ) -
          weightedAffineModerateGridApproximation coeff sources lower strides
            (basisAxisScale (basis j) i) M rows (fun _ => 0) shift z F‖ ≤
          ((basisAxisScale (basis j) i : ℝ) / M) ^ rows.card * ε := by
  intro V t W
  have hc := (allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP
  have hs (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) :=
    (principalSupportedAxisSources_primitive B (layerSamplerDegree I n) H hH q hq r
      ⟨j,Sum.inr i⟩ hsize b v A).mono hsP
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hscale (b : B ⟨j,Sum.inr i⟩) :
      (M : ℝ) / (((coeff b).length : ℝ) * ∏ v, (((sources) b v).length : ℝ)) ≤ V := by
    exact dense_slice_product_ratio (fun v => (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) hδ
      (Nat.cast_pos.mpr S.positive) (Nat.cast_pos.mpr (coeff b).length_pos) (Nat.cast_nonneg M)
      (hlength b) (allocatedPrincipalNormalizedSource_grid_ratio B U basis hR S j i hactive hC hMK)
  have hcard : (M : ℝ) ^ rows.card ≤ W * (δ * S.value) ^ t :=
    dense_slice_grid_cardinality rows.card t hδ
      (allocatedGrid_modulus_cardinality B U basis S j i hgrid hC hMK rows.card)
  obtain ⟨F, hF, he⟩ := positiveAffineModerate_grid_approximation coeff sources lower strides A hA
    hc.one_le (fun _ => hc) hs (fun b v _ => hstep b v) (fun b v _ => hstride b v)
    (fun _ z hz => allocatedPrincipalNormalizedSource_positive_support B U basis hR S j i hactive z hz)
    hV hW (mul_pos hδ (Nat.cast_pos.mpr S.positive)).le hε hε1 hlength
    (basisAxisScale (basis j) i) M t hscale rows hrows hB hcard
  refine ⟨F,hF,fun shift z => ?_⟩
  have hlaw := allocatedSupportedSlicedResidueJetPMF_source B U basis hR hσ S q hq r H step c hH hsubset hcell
    j i hactive hsize rows shift
  have hd := integerGridDensity_eq_of_pmf_image (weightedModerateIntegerProductSource coeff sources)
    (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift)
    _ hlaw (basisAxisScale (basis j) i) M z
  have hd' : integerGridDensity (weightedModerateIntegerProductSource coeff sources)
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift)
      (basisAxisScale (basis j) i) M z =
        allocatedSupportedSlicedGridDensity B U basis hR hσ S q r H step c hH hsubset hcell j i M rows shift z := by
    simpa only [allocatedSupportedSlicedGridDensity, Fintype.card_coe] using hd
  rw [← hd']
  exact he shift z

omit [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)] in
theorem allocatedSupportedSlicedGridDensity_absolute_cap
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {C : ℝ} {M : ℕ} [NeZero M] (hC : 0 ≤ C)
    (hMK : (M : ℝ) ≤ C * basisAxisScale (basis j) i)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    :
    let V := (C / (2 * gamma)) / δ ^ (j.val + 1)
    let t := (layerTailDegree m + 1) * rows.card
    let W := C ^ rows.card / δ ^ t
    (∑ k, ‖∏ b, weightedAffineModerateGridCoefficient (coeff b) (sources b)
      (fun v a => (lower b v a : ℝ)) (strides b) 0 M rows k‖) ≤
        positiveModerateSpectrumCardBudget j.val rows.card t P V W 1 + 1 := by
  intro V t W
  have hc := (allocatedPrincipalNormalizedSource_primitive B U basis hR S j i hactive A).mono hcP
  have hs (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) :=
    (principalSupportedAxisSources_primitive B (layerSamplerDegree I n) H hH q hq r
      ⟨j,Sum.inr i⟩ hsize b v A).mono hsP
  have hgamma : 0 < gamma := principalProfileSize_pos (hR j) _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hscale (b : B ⟨j,Sum.inr i⟩) :
      (M : ℝ) / (((coeff b).length : ℝ) * ∏ v, (((sources) b v).length : ℝ)) ≤ V := by
    exact dense_slice_product_ratio (fun v => (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) hδ
      (Nat.cast_pos.mpr S.positive) (Nat.cast_pos.mpr (coeff b).length_pos) (Nat.cast_nonneg M)
      (hlength b) (allocatedPrincipalNormalizedSource_grid_ratio B U basis hR S j i hactive hC hMK)
  have hcard : (M : ℝ) ^ rows.card ≤ W * (δ * S.value) ^ t :=
    dense_slice_grid_cardinality rows.card t hδ
      (allocatedGrid_modulus_cardinality B U basis S j i hgrid hC hMK rows.card)
  exact weightedPositiveAffineModerateSpectrum_absolute_cap coeff sources A hA hc.one_le
    (fun _ => hc) hs (fun b v a => (lower b v a : ℝ)) strides
    (fun b v _ => hstep b v) (fun b v _ => hstride b v)
    (fun _ z hz => allocatedPrincipalNormalizedSource_positive_support B U basis hR S j i hactive z hz)
    hV hW (mul_pos hδ (Nat.cast_pos.mpr S.positive)).le hlength
    (Nat.pos_of_ne_zero (NeZero.ne M)) hscale rows hrows hB hcard

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedSupportedSlicedInactiveSpectrum
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))

theorem allocatedSupportedSlicedInactiveGridDensity_approximation
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {C ε : ℝ} {M : ℕ} [NeZero M] (hC : 0 ≤ C) (hMK : (M : ℝ) ≤ C * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := C * cost / δ ^ degree
    let t := degree * rows.card
    let W := (C * cost) ^ rows.card / δ ^ t
    let ζ := uniformBlockRetainedBias j.val rows.card t P V W ε
    let F := uniformBlockSpectrumCover rows M j.val P V (δ * side) ζ
    (F.card : ℝ) ≤ uniformSpectrumSizeConstant j.val rows.card t P V W /
      ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * t) ∧
    (∑ k, ‖∏ b, affineWeightedCubeGridCoefficient (sources b)
      (fun v a => (lower b v a : ℝ)) (strides b) M rows k‖) ≤
        uniformSpectrumAbsoluteCap j.val rows.card t P V W ∧
    ∀ shift z : rows → ℤ,
      ‖(allocatedSupportedSlicedGridDensity B U basis hR hσ S q r H step c hH hsubset hcell j i M rows shift z : ℂ) -
        integerGridApproximation (weightedCubeIntegerSource sources)
          (affineWeightedCubeIntegerSum sources lower strides rows shift) height M F z‖ ≤
          ((height : ℝ) / M) ^ rows.card * ε := by
  intro V t W ζ F
  have hside : 0 < side := inactiveSideLength_pos (Nat.zero_lt_succ _) (inactiveDenominator_pos _)
  have hbase : (height : ℝ) ≤ cost * (side : ℝ) ^ degree := by
    exact_mod_cast (inactiveSideLength_lower_power (Nat.zero_lt_succ _) (inactiveDenominator_pos _) hlarge).le
  have hbound : (M : ℝ) ≤ (C * cost) * (side : ℝ) ^ degree :=
    hMK.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbase hC)
  have hratio : (M : ℝ) / (1 * (side : ℝ) ^ degree) ≤ C * cost := by
    rw [one_mul]
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hside) _)).mpr hbound
  have hscale (b : B ⟨j,Sum.inr i⟩) : (M : ℝ) / ∏ v, (((sources) b v).length : ℝ) ≤ V := by
    change (M : ℝ) / ∏ v : Fin degree, (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ) ≤ C * cost / δ ^ degree
    simpa only [one_mul, layerSamplerDegree] using dense_slice_product_ratio (n := j.val + 1)
      (fun v => (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ)) hδ (Nat.cast_pos.mpr hside)
      zero_lt_one (Nat.cast_nonneg M) (hlength b) hratio
  have hcard : (M : ℝ) ^ rows.card ≤ W * (δ * side) ^ t := by
    apply dense_slice_grid_cardinality rows.card t hδ
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg M) hbound rows.card
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hL : 0 ≤ δ * side := mul_nonneg hδ.le (Nat.cast_nonneg _)
  have hs (b : B ⟨j,Sum.inr i⟩) (v : Fin degree) :=
    (principalSupportedAxisSources_primitive B (layerSamplerDegree I n) H hH q hq r
      ⟨j,Sum.inr i⟩ hsize b v A).mono hsP
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using uniformBlockSpectrumCover_polynomial_card rows M j.val t
      hP hV hW hL hε hε1 (by simpa only [Fintype.card_coe] using hcard)
  · exact (affine_weightedCube_uniform_spectrum sources (fun b v a => (lower b v a : ℝ)) strides
      A hA hP hV hW hL hε hs hlength (fun b v _ => hstep b v) (fun b v _ => hstride b v)
      M t (Nat.pos_of_ne_zero (NeZero.ne M)) rows hrows hB hcard hscale).2
  · intro shift z
    have he := affine_weightedCube_grid_density sources lower strides A hA hP hV hW hL hε hs hlength
      (fun b v _ => hstep b v) (fun b v _ => hstride b v) height M t rows hrows hB hcard hscale shift z
    have hlaw := allocatedSupportedSlicedInactiveResidueJetPMF_source B U basis hR hσ S q hq r H step c
      hH hsubset hcell j i hsmall hlarge hsize rows shift
    have hd := integerGridDensity_eq_of_pmf_image (weightedCubeIntegerSource sources)
      (affineWeightedCubeIntegerSum sources lower strides rows shift) _ hlaw height M z
    have hd' : integerGridDensity (weightedCubeIntegerSource sources)
        (affineWeightedCubeIntegerSum sources lower strides rows shift) height M z =
        allocatedSupportedSlicedGridDensity B U basis hR hσ S q r H step c hH hsubset hcell j i M rows shift z := by
      simpa only [allocatedSupportedSlicedGridDensity, Fintype.card_coe] using hd
    rw [← hd']
    exact he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedSlicedPoint
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "coeff" => (fun _ : B (Sigma.mk j (Sum.inr i)) =>
  allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

local notation "radius" => blockJetScaleBound (Fintype.card α) (Fin.val j + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "height" => basisAxisScale (basis j) i
local notation "torus" => blockTorusFactor (Fintype.card α) (Fin.val j + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)

omit [∀ layer, DecidableEq (I layer)] in
include hsubset in
theorem allocatedSupportedSlicedSource_support
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (shift : rows → ℤ)
    (x : ∀ b, IntegerScalarCubeBox Empty (coeff b).length ×
      (∀ v, IntegerScalarCubeBox α ((sources) b v).length))
    (hx : (weightedModerateIntegerProductSource coeff sources).weight x ≠ 0) (t : rows) :
    |(weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift x t : ℝ) - shift t| ≤
      radius * height := by
  have hcoord (b : B ⟨j,Sum.inr i⟩) (v : Fin (j.val + 1)) (a : Option α) :
      |affineIntegerCubeCoordinates (lower b v) (strides b v) (fun a => ((x b).2 v a : ℤ)) a| ≤ S.value := by
    have hb : (weightedModerateIntegerSource (coeff b) (sources b)).weight (x b) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hx) b (Finset.mem_univ b)
    have hprod : (∏ v, ((sources) b v).source.weight ((x b).2 v)) ≠ 0 :=
      (mul_ne_zero_iff.mp hb).2
    have hv : ((sources) b v).source.weight ((x b).2 v) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hprod) v (Finset.mem_univ v)
    have he := allocatedPrincipalSides_active B U basis S j i hactive b v
    have hbound := containedProgressionCoordinate_bound (c ⟨⟨j,Sum.inr i⟩,b,v⟩)
      (hsubset ⟨⟨j,Sum.inr i⟩,b,v⟩) ((x b).2 v) (((sources) b v).source_cube _ hv) a
    rw [he] at hbound
    exact hbound
  have hgamma := principalProfileSize_pos (hR j)
    (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
  exact weightedAffineModerateIntegerJetSum_box_bound coeff sources lower strides S.value rows hrows
    (by positivity) (Nat.cast_nonneg _) (fun _ =>
      (allocatedPrincipalNormalizedSource_scale_bounds B U basis hR S j i hactive).2) shift x hcoord t

theorem allocatedSupportedSlicedPointApproximation_error
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := ((torus : ℝ) / (2 * gamma)) / δ ^ (j.val + 1)
    let t := (layerTailDegree m + 1) * rows.card
    let W := (torus : ℝ) ^ rows.card / δ ^ t
    let F := positiveModerateSpectrumCover rows M j.val P V (δ * S.value)
      (positiveModerateRetainedBias j.val rows.card t P V W ε);
      (F.card : ℝ) ≤ positiveModerateSpectrumCardBudget j.val rows.card t P V W ε ∧
      ∀ shift z : rows → ℤ,
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows shift z).toReal : ℝ) : ℂ) -
          (normalizedSupportPlateau radius (fun t => ((z t : ℝ) - shift t) / height) : ℂ) *
            weightedAffineModerateGridApproximation coeff sources lower strides height M rows
              (fun _ => 0) shift z F‖ ≤ ε := by
  intro V t W F
  have hMK : (M : ℝ) ≤ (torus : ℝ) * height := by simp only [hM, Nat.cast_mul, le_refl]
  obtain ⟨hF, he⟩ := allocatedSupportedSlicedGridDensity_approximation_on_cover
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hactive hsize
    hgrid hδ hlength hstep A hA P hcP hsP hstride (Nat.cast_nonneg torus) hMK rows hrows hB hε hε1
  refine ⟨hF, fun shift z => ?_⟩
  have hlaw := allocatedSupportedSlicedResidueJetPMF_source B U basis hR hσ S q hq r H step c
    hH hsubset hcell j i hactive hsize rows shift
  have hd := integerGridDensity_eq_of_pmf_image (weightedModerateIntegerProductSource coeff sources)
    (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift)
    _ hlaw height M z
  have hd' : integerGridDensity (weightedModerateIntegerProductSource coeff sources)
      (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift) height M z =
      allocatedSupportedSlicedGridDensity B U basis hR hσ S q r H step c hH hsubset hcell j i M rows shift z := by
    simpa only [allocatedSupportedSlicedGridDensity, Fintype.card_coe] using hd
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
  have he' := (he shift z).trans (mul_le_of_le_one_left hε.le hscale)
  rw [← hd'] at he'
  have hgamma := principalProfileSize_pos (hR j)
    (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))
  have hp := integerGridDensity_plateau_transfer (weightedModerateIntegerProductSource coeff sources)
    (weightedAffineModerateIntegerJetSum coeff sources lower strides rows (fun _ => 0) shift)
    shift z (blockJetScaleBound_nonneg _ _ _ (by positivity)) (basisAxisScale_pos (basis j) i) hM
    (fun x hx t => allocatedSupportedSlicedSource_support B U basis hR S q hq r H step c hH hsubset
      j i hactive hsize rows hrows shift x hx t) _ hε.le he'
  simpa only [hlaw, Fintype.card_coe] using hp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedSupportedSlicedInactiveFixedCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))

local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

include hsubset in
theorem allocatedSupportedSlicedInactiveSource_support
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree) (shift : rows → ℤ)
    (x : ∀ b v, IntegerScalarCubeBox α ((sources) b v).length)
    (hx : (weightedCubeIntegerSource sources).weight x ≠ 0) (t : rows) :
    |(affineWeightedCubeIntegerSum sources lower strides rows shift x t : ℝ) - shift t| ≤ radius * height := by
  let _ : ∀ index, DecidableEq (I index) := inferInstance
  have hcoord (b : B ⟨j,Sum.inr i⟩) (v : Fin degree) (a : Option α) :
      |affineIntegerCubeCoordinates (lower b v) (strides b v) (fun a => (x b v a : ℤ)) a| ≤ side := by
    have hb : (FiniteProbabilityWeights.pi (fun v => ((sources) b v).source)).weight (x b) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp hx) b (Finset.mem_univ b)
    have hprod : (∏ v, ((sources) b v).source.weight (x b v)) ≠ 0 := hb
    have hv := (Finset.prod_ne_zero_iff.mp hprod) v (Finset.mem_univ v)
    have he : allocatedPrincipalSides B U basis S ⟨⟨j,Sum.inr i⟩,b,v⟩ = side := by
      rw [layerIntegerPrincipalSlots_card]
      change integerAxisSideLength degree height S.value
        (principalProfileSize (R j) (Fintype.card (B ⟨j,Sum.inr i⟩))) = _
      simp only [integerAxisSideLength, Nat.not_lt.mpr hsmall, ite_false]
    have hbnd := containedProgressionCoordinate_bound (c ⟨⟨j,Sum.inr i⟩,b,v⟩)
      (hsubset ⟨⟨j,Sum.inr i⟩,b,v⟩) (x b v) (((sources) b v).source_cube _ hv) a
    rw [he] at hbnd
    exact hbnd
  have hvol : (side : ℝ) ^ degree ≤ 1 * (height : ℝ) := by
    rw [one_mul]
    exact_mod_cast (inactiveSideLength_power (Nat.zero_lt_succ _) hlarge).trans (Nat.div_le_self _ _)
  exact affineWeightedCubeIntegerSum_box_bound sources lower strides side rows hrows
    zero_le_one (Nat.cast_nonneg _) hvol shift x hcoord t

theorem allocatedSupportedSlicedInactivePointApproximation_error
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let t := degree * rows.card
    let W := ((torus : ℝ) * cost) ^ rows.card / δ ^ t
    let ζ := uniformBlockRetainedBias j.val rows.card t P V W ε
    let F := uniformBlockSpectrumCover rows M j.val P V (δ * side) ζ
    (F.card : ℝ) ≤ uniformSpectrumSizeConstant j.val rows.card t P V W /
      ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * t) ∧
    (∑ k, ‖∏ b, affineWeightedCubeGridCoefficient (sources b)
      (fun v a => (lower b v a : ℝ)) (strides b) M rows k‖) ≤
        uniformSpectrumAbsoluteCap j.val rows.card t P V W ∧
    ∀ shift z : rows → ℤ,
      ‖(((height : ℝ) ^ rows.card *
        (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows shift z).toReal : ℝ) : ℂ) -
        (normalizedSupportPlateau radius (fun t => ((z t : ℝ) - shift t) / height) : ℂ) *
        integerGridApproximation (weightedCubeIntegerSource sources)
          (affineWeightedCubeIntegerSum sources lower strides rows shift) height M F z‖ ≤
          ε := by
  intro V t W ζ F
  have hMK : (M : ℝ) ≤ (torus : ℝ) * height := by simp only [hM, Nat.cast_mul, le_refl]
  obtain ⟨hF, hcap, he⟩ := allocatedSupportedSlicedInactiveGridDensity_approximation B U basis hR hσ S q hq r H step c
    hH hsubset hcell j i hsize hsmall hlarge hδ hlength hstep A hA P hP hsP hstride
    (Nat.cast_nonneg torus) hMK rows hrows hB hε hε1
  refine ⟨hF, hcap, fun shift z => ?_⟩
  have hlaw := allocatedSupportedSlicedInactiveResidueJetPMF_source B U basis hR hσ S q hq r H step c
    hH hsubset hcell j i hsmall hlarge hsize rows shift
  have hd := integerGridDensity_eq_of_pmf_image (weightedCubeIntegerSource sources)
    (affineWeightedCubeIntegerSum sources lower strides rows shift) _ hlaw height M z
  have hd' : integerGridDensity (weightedCubeIntegerSource sources)
      (affineWeightedCubeIntegerSum sources lower strides rows shift) height M z =
      allocatedSupportedSlicedGridDensity B U basis hR hσ S q r H step c hH hsubset hcell j i M rows shift z := by
    simpa only [allocatedSupportedSlicedGridDensity, Fintype.card_coe] using hd
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
  have he' := (he shift z).trans (mul_le_of_le_one_left hε.le hscale)
  rw [← hd'] at he'
  have hp := integerGridDensity_plateau_transfer (weightedCubeIntegerSource sources)
    (affineWeightedCubeIntegerSum sources lower strides rows shift) shift z
    (blockJetScaleBound_nonneg _ _ _ zero_le_one) (basisAxisScale_pos (basis j) i) hM
    (fun x hx t => allocatedSupportedSlicedInactiveSource_support B U basis S q hq r H step c hH hsubset
      j i hsize hsmall hlarge rows hrows shift x hx t) _ hε.le he'
  simpa only [hlaw, Fintype.card_coe] using hp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))

local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

include hq hsize in

theorem allocatedSupportedSlicedInactiveResidueJetPMF_norm_le
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (shift z : rows → ℤ) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let t := degree * rows.card
    let W := ((torus : ℝ) * cost) ^ rows.card / δ ^ t
    ‖(((height : ℝ) ^ rows.card *
      (allocatedSupportedSlicedResidueJetPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows shift z).toReal : ℝ) : ℂ)‖ ≤
      uniformSpectrumAbsoluteCap j.val rows.card t P V W := by
  intro V t W
  let M := torus * height
  have hM : 0 < M := Nat.mul_pos (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
  let _ : NeZero M := ⟨hM.ne'⟩
  have hMK : (M : ℝ) ≤ (torus : ℝ) * height := by simp only [M, Nat.cast_mul, le_refl]
  have hKM : height ≤ M := Nat.le_mul_of_pos_left _ (blockTorusFactor_pos _ _ _ _)
  obtain ⟨_,hcap,_⟩ := allocatedSupportedSlicedInactiveGridDensity_approximation B U basis hR hσ S q hq r H step c
    hH hsubset hcell j i hsize hsmall hlarge hδ hlength hstep A hA P hP hsP hstride
    (Nat.cast_nonneg torus) hMK rows hrows hB zero_lt_one le_rfl
  have hcap0 : 0 ≤ uniformSpectrumAbsoluteCap j.val rows.card t P V W :=
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one (Nat.cast_pos.mpr hM)).mpr (Nat.cast_le.mpr hKM))
  have hp := integerPointDensity_norm_le_fourier_sum (weightedCubeIntegerSource sources)
    (affineWeightedCubeIntegerSum sources lower strides rows shift) height M z
  rw [allocatedSupportedSlicedInactiveResidueJetPMF_source B U basis hR hσ S q hq r H step c hH hsubset hcell
    j i hsmall hlarge hsize rows shift] at hp
  have heq (k : rows → Fin M) := affineWeightedCubeIntegerSum_coefficient
    sources lower strides M rows shift k
  simp_rw [heq, norm_mul, rectangularGridCharacter_norm, one_mul] at hp
  simp only [Fintype.card_coe] at hp
  exact hp.trans ((mul_le_mul_of_nonneg_left hcap (by positivity)).trans
    (mul_le_of_le_one_left hcap0 hscale))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedSupportedSlicedInactiveGridSite
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "coeff" => (fun _ : B (Sigma.mk j (Sum.inr i)) =>
  allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

local notation "radius" => blockJetScaleBound (Fintype.card α) (Fin.val j + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "height" => basisAxisScale (basis j) i
local notation "torus" => blockTorusFactor (Fintype.card α) (Fin.val j + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

noncomputable def allocatedSupportedSlicedPhysicalGridPMF
    (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value) : PMF (rows → ℤ) :=
  (conditioned).toPMF.bind (fun y =>
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1)
      (fun t : rows => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i))

noncomputable def allocatedSupportedSlicedPhysicalGridApproximation
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (F : Finset (rows → Fin M)) (z : rows → ℤ) : ℂ :=
  ∫ zeta, weightedAffineModeratePlateauApproximation coeff sources lower strides (fun _ => 0)
    height radius rows (fun t => booleanCoefficient (fun _ : Finset α => zeta) t) z F
    ∂(constantLaw).toMeasure

theorem allocatedSupportedSlicedPhysicalGridApproximation_error
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := ((torus : ℝ) / (2 * gamma)) / δ ^ (j.val + 1)
    let t := (layerTailDegree m + 1) * rows.card
    let W := (torus : ℝ) ^ rows.card / δ ^ t
    let F := positiveModerateSpectrumCover rows M j.val P V (δ * S.value)
      (positiveModerateRetainedBias j.val rows.card t P V W ε);
    (F.card : ℝ) ≤ positiveModerateSpectrumCardBudget j.val rows.card t P V W ε ∧
    ∀ (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ),
      ‖(((height : ℝ) ^ rows.card *
        (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x z).toReal : ℝ) : ℂ) -
        allocatedSupportedSlicedPhysicalGridApproximation B U basis hR hσ S q hq r H step c hH j i
          hactive hsize M rows F z‖ ≤ ε := by
  intro V t W F
  obtain ⟨hF, he⟩ := allocatedSupportedSlicedPointApproximation_error B U basis hR hσ S q hq r H step c
    hH hsubset hcell j i hactive hsize hgrid hδ hlength hstep A hA P hcP hsP hstride hM rows hrows hB hε hε1
  refine ⟨hF, fun x z => ?_⟩
  unfold allocatedSupportedSlicedPhysicalGridPMF allocatedSupportedSlicedPhysicalGridApproximation
  rw [allocatedSupportedSlicedResidueJetPMF_constant_mixture B U basis hR hσ S q r H step c
    hH hsubset hcell j i hgrid rows x]
  apply pmf_bind_point_approximation_error _ _ z _ (pow_nonneg (Nat.cast_nonneg _) _)
  intro zeta
  exact he (fun t => booleanCoefficient (fun _ : Finset α => zeta) t) z

theorem allocatedSupportedSlicedPhysicalGridPMF_scaled_support
    (hσ1 : σ j ≤ 1) (rows : Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)
    (z : rows → ℤ)
    (hmass : allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x z ≠ 0)
    (t : rows) : |(z t : ℝ) / height| ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) * R j := by
  by_contra hbad
  apply hmass
  unfold allocatedSupportedSlicedPhysicalGridPMF
  apply pmf_bind_zero_of_support
  intro y _
  by_contra hmass'
  have hreal := (ENNReal.toReal_pos hmass' (PMF.apply_ne_top _ _)).ne'
  have hT : ∀ k, 0 < layerSamplerBox B U basis S k :=
    fun k => zero_lt_one.trans_le (layerSamplerBox_one_le B U basis S k)
  have hroot (k) : |(allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y k : ℝ) /
      layerSamplerBox B U basis S k| ≤ 1 := by
    simpa only [allocatedPhysicalRootAllowance_zero] using
      allocatedPhysicalCube_root_normalized B U basis S x y (fun _ => 0) k
  apply hbad
  exact integerMatrixImagePMF_scaled_support_bound _ _
    (fun e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) =>
      monomialScale (layerSamplerBox B U basis S) e.val)
    (fun e => monomialScale_pos _ hT e.val) (by positivity)
    (boundedCoefficientJetMatrix_scaled_entry_bound _ _ _ hT hroot
      (allocatedPhysicalCube_directions_normalized B U basis S x y) _ (fun t : rows => (t : Finset α)))
    (fun e z hz => allocatedLayerIntegerCoefficient_scaled_bound B U basis hR hσ S j hσ1 i e z hz)
    z hreal t

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uα

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) degree
local notation "radius" => (Fintype.card Slots : ℝ) *
  ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ degree) * R j

theorem allocatedSupportedSlicedPhysicalGridPMF_base_independent
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) (x x' : G → IntegerScalarCubeBox α S.value) :
    allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x =
      allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x' := by
  unfold allocatedSupportedSlicedPhysicalGridPMF
  rw [allocatedSupportedSlicedResidueJetPMF_constant_mixture B U basis hR hσ S q r H step c hH hsubset hcell j i hgrid rows x,
    allocatedSupportedSlicedResidueJetPMF_constant_mixture B U basis hR hσ S q r H step c hH hsubset hcell j i hgrid rows x']

theorem exists_allocatedSupportedSliced_bounded_grid_site_expansion
    (hσ1 : σ j ≤ 1) (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (rows : Finset (Finset α)) {Kmax : ℕ} (hKmax : height ≤ Kmax)
    {ε P : ℝ} (hε : 0 < ε) (hP : 0 ≤ P)
    (hHP : rows.card * radius + 1 / 4 ≤ Real.exp P)
    (hcap : (Kmax : ℝ) ^ rows.card ≤ Real.exp P)
    (hLip : ((rows.card * (2 * (Kmax : ℝ≥0) ^ 2) * (Kmax : ℝ≥0) ^ rows.card) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P)
    (hεP : ε⁻¹ ≤ Real.exp P) :
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds (Real.exp (Fintype.card (Finset α) * (4 * P + 8))) 1
        (Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P))
        (⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ + 4) (rows.card * radius + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ ε := by
  let x₀ : G → IntegerScalarCubeBox α S.value := fun _ _ =>
    ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
  let p := allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x₀
  have hrad : 0 ≤ radius := by
    have := (hR j).le
    positivity
  have hk : (0 : ℝ) < height := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  have hs : ∀ y : Finset α → ℤ, (∀ t ∉ rows, booleanCoefficient y t = 0) →
      p (fun t => booleanCoefficient y t) ≠ 0 → ∀ u, |(y u : ℝ) / height| ≤ rows.card * radius := by
    intro y hy hm u
    apply integer_boolean_sites_bound y rows hy hrad hk _ u
    intro t ht
    have hb := allocatedSupportedSlicedPhysicalGridPMF_scaled_support B U basis hR hσ S q r H step c hH hsubset hcell j i hσ1 rows x₀
      (fun t => booleanCoefficient y t) hm ⟨t, ht⟩
    rw [abs_div, abs_of_pos hk] at hb
    exact (div_le_iff₀ hk).mp hb
  obtain ⟨e, he, herr⟩ := exists_bounded_grid_site_expansion rows p
    (basisAxisScale_pos (basis j) i) hKmax (mul_nonneg (Nat.cast_nonneg _) hrad)
    hs hε hP hHP hcap hLip hεP
  refine ⟨e, he, ?_⟩
  intro x y hy
  rw [allocatedSupportedSlicedPhysicalGridPMF_base_independent B U basis hR hσ S q r H step c hH hsubset hcell j i hgrid rows x x₀]
  exact herr y hy

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uα

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)
variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "coeff" => (fun _ : B (Sigma.mk j (Sum.inr i)) =>
  allocatedPrincipalNormalizedSource B U basis hR S j i hactive)
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin (Fin.val j + 1)) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

local notation "radius" => blockJetScaleBound (Fintype.card α) (Fin.val j + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)
local notation "height" => basisAxisScale (basis j) i
local notation "torus" => blockTorusFactor (Fintype.card α) (Fin.val j + 1)
  (Fintype.card (B (Sigma.mk j (Sum.inr i)))) (4 * gamma)

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell
local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hq hactive hsize in
theorem exists_allocatedSupportedSliced_grid_site_expansion
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * S.value ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ)
    (hcP : scalarCubePrimitiveEnvelope Empty A 16 (128 * probabilityProfileLipschitz) 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ j.val + 1)
    (hB : positiveModerateSpectrumBlockCount j.val rows.card
      ((layerTailDegree m + 1) * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1) :
    let V := ((torus : ℝ) / (2 * gamma)) / δ ^ (j.val + 1)
    let t := (layerTailDegree m + 1) * rows.card
    let W := (torus : ℝ) ^ rows.card / δ ^ t
    let ζ := positiveModerateRetainedBias j.val rows.card t P V W ε
    let freq := Real.toNNReal (positiveRetainedFrequencyBound j.val rows.card P V ζ)
    let cap := positiveModerateSpectrumCardBudget j.val rows.card t P V W 1 + 1
    let R0 := (rows.card : ℝ) *
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) * R j)
    ∀ {η Q : ℝ}, 0 < η → 0 ≤ Q → R0 + 1 / 4 ≤ Real.exp Q →
      (η / (cap + 1))⁻¹ ≤ Real.exp Q →
      ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
        (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q →
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        (positiveModerateSpectrumCardBudget j.val rows.card t P V W ε *
          Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
        (positiveRetainedDenominatorBound j.val rows.card t P V W ζ)
        (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (R0 + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ ε + η := by
  intro V t W ζ freq cap R0 η Q hη hQ hRQ hηQ hLQ
  let F := positiveModerateSpectrumCover rows M j.val P V (δ * S.value) ζ
  have hMK : (M : ℝ) ≤ (torus : ℝ) * height := by simp only [hM, Nat.cast_mul, le_refl]
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
  have hL : 0 ≤ δ * S.value := mul_nonneg hδ.le (Nat.cast_nonneg _)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcard : (M : ℝ) ^ rows.card ≤ W * (δ * S.value) ^ t :=
    dense_slice_grid_cardinality rows.card t hδ
      (allocatedGrid_modulus_cardinality B U basis S j i hgrid (Nat.cast_nonneg torus) hMK rows.card)
  have hKM : height ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left _ (blockTorusFactor_pos _ _ _ _)
  obtain ⟨D, a, ω, hD, hmodes⟩ := positiveModerateSpectrumCover_modes (J := rows)
    (basisAxisScale_pos (basis j) i) hKM j.val t hL hW
    (by simpa only [Fintype.card_coe] using hcard) (U := P) (V := V) (ζ := ζ)
  let : ∀ k, NeZero (D k) := fun k => ⟨(hD k).ne'⟩
  have hcap := allocatedSupportedSlicedGridDensity_absolute_cap B U basis hR S q hq r H step c hH
    j i hactive hsize hgrid hδ hlength hstep A hA P hcP hsP hstride (Nat.cast_nonneg torus) hMK rows hrows hB
  have hRj : 0 ≤ R j := (hR j).le
  have hR0 : 0 ≤ R0 := by dsimp [R0]; positivity
  obtain ⟨N, hN, hcount, β, f, hβ, hf, hLf, he⟩ := exists_weighted_affine_plateau_site_approximation
    coeff sources lower strides (fun _ => 0) constantLaw (basisAxisScale_pos (basis j) i) radius rows F D a ω
    (fun k hk => (hmodes k hk).2.2)
    (fun zeta t => booleanCoefficient (fun _ : Finset α => zeta) t) hscale
    (by simpa only [Int.cast_zero] using hcap) freq
    (fun k hk t => (by simpa only [Fintype.card_coe] using (hmodes k hk).2.1 t :
      |ω k t| ≤ positiveRetainedFrequencyBound j.val rows.card P V ζ).trans (Real.le_coe_toNNReal _))
    (R := R0 + 1 / 4) (by positivity) hη hQ hRQ hηQ hLQ
  obtain ⟨hF, hpoint⟩ := allocatedSupportedSlicedPhysicalGridApproximation_error B U basis hR hσ S q hq r H step c
    hH hsubset hcell j i hactive hsize hgrid hδ hlength hstep A hA P hcP hsP hstride hM rows hrows hB hε hε1
  let g (k : PlateauSiteIndex α F N) (u : Finset α) (v : ZMod (D k.1)) (z : ℝ) : ℂ :=
    scalarSupportPlateau R0 z * f k u v z
  let e : ScalarSiteExpansion.{uα,uα} (Finset α) :=
    { Term := PlateauSiteIndex α F N
      period := fun k => D k.1
      coefficient := β
      factor := g }
  refine ⟨e, ⟨?_, (fun k => hD k.1), ?_, hβ, ?_, ?_, ?_⟩, ?_⟩
  · exact hcount.trans (mul_le_mul_of_nonneg_right hF (Real.exp_nonneg _))
  · intro k
    simpa only [Fintype.card_coe] using (hmodes k.1 k.1.property).1
  · intro k u v z
    change ‖scalarSupportPlateau R0 z * f k u v z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (scalarSupportPlateau_norm _ _) (hf k u v z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro k u v
    exact scalarSupportPlateau_mul_lipschitz R0 (f k u v) (hLf k u v) (hf k u v)
  · intro k u v z hz
    change scalarSupportPlateau R0 z * f k u v z = 0
    rw [scalarSupportPlateau_zero hz, zero_mul]
  · intro x y hy
    have hkeep :
        (((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) ≠ 0 →
        ∀ u, scalarSupportPlateau R0 ((y u : ℝ) / height) = 1 := by
      intro htarget u
      have hmass : allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
          (fun t => booleanCoefficient y t) ≠ 0 := by
        intro hz
        apply htarget
        simp only [hz, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
      apply scalarSupportPlateau_one hR0
      apply integer_boolean_sites_bound y rows hy (by positivity) (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
      intro t ht
      have hb := allocatedSupportedSlicedPhysicalGridPMF_scaled_support B U basis hR hσ S q r H step c hH hsubset hcell
        j i hσ1 rows x (fun t => booleanCoefficient y t) hmass ⟨t, ht⟩
      have hk : (0 : ℝ) < height := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
      rw [abs_div, abs_of_pos hk] at hb
      exact (div_le_iff₀ hk).mp hb
    exact finite_site_cutoff_error _ β
      (fun k u => f k u (y u : ZMod (D k.1)) ((y u : ℝ) / height))
      (fun u => scalarSupportPlateau R0 ((y u : ℝ) / height))
      (by positivity) (fun u => scalarSupportPlateau_norm _ _) hkeep
      (fun hcut => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (hpoint x (fun t => booleanCoefficient y t))
          (he y (fun u => (scalarSupportPlateau_support _ _ (hcut u)).le))))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))

local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

noncomputable def allocatedSupportedSlicedInactivePhysicalGridApproximation
    (M : ℕ) [NeZero M] (rows : Finset (Finset α)) (F : Finset (rows → Fin M)) (z : rows → ℤ) : ℂ :=
  ∫ zeta, affineCubePlateauApproximation sources lower strides height radius rows
    (fun t => booleanCoefficient (fun _ : Finset α => zeta) t) z F ∂(constantLaw).toMeasure

theorem allocatedSupportedSlicedInactivePhysicalGridApproximation_error
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let t := degree * rows.card
    let W := ((torus : ℝ) * cost) ^ rows.card / δ ^ t
    let ζ := uniformBlockRetainedBias j.val rows.card t P V W ε
    let F := uniformBlockSpectrumCover rows M j.val P V (δ * side) ζ
    (F.card : ℝ) ≤ uniformSpectrumSizeConstant j.val rows.card t P V W /
      ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * t) ∧
    (∑ k, ‖∏ b, affineWeightedCubeGridCoefficient (sources b)
      (fun v a => (lower b v a : ℝ)) (strides b) M rows k‖) ≤
        uniformSpectrumAbsoluteCap j.val rows.card t P V W ∧
    ∀ (x : G → IntegerScalarCubeBox α S.value) (z : rows → ℤ),
      ‖(((height : ℝ) ^ rows.card *
        (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x z).toReal : ℝ) : ℂ) -
        allocatedSupportedSlicedInactivePhysicalGridApproximation B U basis hR hσ S q hq r H step c hH j i hsize
          M rows F z‖ ≤ ε := by
  intro V t W ζ F
  obtain ⟨hF, hcap, he⟩ := allocatedSupportedSlicedInactivePointApproximation_error B U basis hR hσ S q hq r H step c
    hH hsubset hcell j i hsize hsmall hlarge hδ hlength hstep A hA P hP hsP hstride hM rows hrows hB hε hε1
  refine ⟨hF, hcap, fun x z => ?_⟩
  unfold allocatedSupportedSlicedPhysicalGridPMF allocatedSupportedSlicedInactivePhysicalGridApproximation
  rw [allocatedSupportedSlicedResidueJetPMF_constant_mixture B U basis hR hσ S q r H step c
    hH hsubset hcell j i hgrid rows x]
  apply pmf_bind_point_approximation_error _ _ z _ (pow_nonneg (Nat.cast_nonneg _) _)
  intro zeta
  exact he (fun t => booleanCoefficient (fun _ : Finset α => zeta) t) z

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uα

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
variable (j : Fin m) (i : Fin (n j))

local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable (hsize : ∀ b v, (Fintype.card α + 1) * q ≤ H ⟨⟨j,Sum.inr i⟩,b,v⟩)

local notation "height" => basisAxisScale (basis j) i
local notation "degree" => Fin.val j + 1
local notation "denom" => inactiveDenominator
  (principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i)))
local notation "side" => inactiveSideLength degree height denom
local notation "cost" => (denom : ℝ) * 2 ^ degree
local notation "sources" => principalSupportedAxisSources B (layerSamplerDegree I n) H hH q hq r
  (Sigma.mk j (Sum.inr i)) hsize
local notation "lower" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (a : Option α) =>
  ite (a = none) (c (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v))) 0)
local notation "strides" => (fun (b : B (Sigma.mk j (Sum.inr i))) (v : Fin degree) (_ : Option α) =>
  step (Sigma.mk (Sigma.mk j (Sum.inr i)) (Prod.mk b v)))

local notation "radius" => blockJetScaleBound (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1
local notation "torus" => blockTorusFactor (Fintype.card α) degree (Fintype.card (B (Sigma.mk j (Sum.inr i)))) 1

local notation "constantLaw" => allocatedLayerIntegerPMFs B U basis hR hσ S j i
  (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) none)

include hq hsize in
theorem exists_allocatedSupportedSliced_inactive_grid_site_expansion
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hsmall : height ≤ S.value ^ degree) (hlarge : 2 * denom ≤ height)
    {δ : ℝ} (hδ : 0 < δ)
    (hlength : ∀ b v, δ * side ≤ (H ⟨⟨j,Sum.inr i⟩,b,v⟩ : ℝ))
    (hstep : ∀ b v, 0 < step ⟨⟨j,Sum.inr i⟩,b,v⟩)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) (P : ℝ) (hP : 1 ≤ P)
    (hsP : scalarCubePrimitiveEnvelope α A 1 0 q ≤ P)
    (hstride : ∀ b v, ((step ⟨⟨j,Sum.inr i⟩,b,v⟩ * q : ℕ) : ℝ) ≤ P)
    {ε : ℝ} {M : ℕ} [NeZero M] (hM : M = torus * height)
    (rows : Finset (Finset α)) (hrows : ∀ t ∈ rows, t.card ≤ degree)
    (hB : uniformSpectrumBlockCount j.val rows.card (degree * rows.card) ≤ Fintype.card (B ⟨j, Sum.inr i⟩))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hσ1 : σ j ≤ 1) :
    let V := (torus : ℝ) * cost / δ ^ degree
    let t := degree * rows.card
    let W := ((torus : ℝ) * cost) ^ rows.card / δ ^ t
    let ζ := uniformBlockRetainedBias j.val rows.card t P V W ε
    let freq := Real.toNNReal (uniformScaledRetainedFrequencyBound j.val rows.card P V ζ)
    let cap := uniformSpectrumAbsoluteCap j.val rows.card t P V W
    let R0 := (rows.card : ℝ) *
      ((Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
        ((2 : ℝ) ^ Fintype.card α * ((Fintype.card α : ℝ) + 1) ^ (j.val + 1)) * R j)
    ∀ {η Q : ℝ}, 0 < η → 0 ≤ Q → R0 + 1 / 4 ≤ Real.exp Q →
      (η / (cap + 1))⁻¹ ≤ Real.exp Q →
      ((CircleFourier.characterLipConstant * (rows.card * freq) + 4) *
        (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp Q →
    ∃ e : ScalarSiteExpansion.{uα,uα} (Finset α),
      e.Bounds
        ((uniformSpectrumSizeConstant j.val rows.card t P V W /
          ε ^ max (majorArcSpectrumExponent j.val rows.card) (majorArcLengthExponent j.val * t)) *
          Real.exp (Fintype.card (Finset α) * (4 * Q + 8)))
        (uniformScaledRetainedDenominatorBound j.val rows.card t P V W ζ)
        (cap * Real.exp (Fintype.card (Finset α) * (4 * Q + 8) + Q))
        (⟨Real.exp (1 + 6 * Q + 12), Real.exp_nonneg _⟩ + 4) (R0 + 1 / 4) ∧
      ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
        (∀ t ∉ rows, booleanCoefficient y t = 0) →
        ‖(((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) - e.integerEval height y‖ ≤ ε + η := by
  intro V t W ζ freq cap R0 η Q hη hQ hRQ hηQ hLQ
  let F := uniformBlockSpectrumCover rows M j.val P V (δ * side) ζ
  have hMK : (M : ℝ) ≤ (torus : ℝ) * height := by simp only [hM, Nat.cast_mul, le_refl]
  have hscale : ((height : ℝ) / M) ^ rows.card ≤ 1 := by
    rw [hM, Nat.cast_mul]
    exact grid_scale_factor_le_one _ _ _ (blockTorusFactor_pos _ _ _ _) (basisAxisScale_pos (basis j) i)
  have hside : 0 < side := inactiveSideLength_pos (Nat.zero_lt_succ _) (inactiveDenominator_pos _)
  have hbase : (height : ℝ) ≤ cost * (side : ℝ) ^ degree := by
    exact_mod_cast (inactiveSideLength_lower_power (Nat.zero_lt_succ _) (inactiveDenominator_pos _) hlarge).le
  have hbound : (M : ℝ) ≤ ((torus : ℝ) * cost) * (side : ℝ) ^ degree :=
    hMK.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg torus))
  have hL : 0 ≤ δ * side := mul_nonneg hδ.le (Nat.cast_nonneg _)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hcard : (M : ℝ) ^ rows.card ≤ W * (δ * side) ^ t := by
    apply dense_slice_grid_cardinality rows.card t hδ
    simpa only [mul_pow, ← pow_mul] using pow_le_pow_left₀ (Nat.cast_nonneg M) hbound rows.card
  have hKM : height ≤ M := by
    rw [hM]
    exact Nat.le_mul_of_pos_left _ (blockTorusFactor_pos _ _ _ _)
  obtain ⟨D, a, ω, hD, hmodes⟩ := uniformBlockSpectrumCover_modes (J := rows)
    (basisAxisScale_pos (basis j) i) hKM j.val t hL hW
    (by simpa only [Fintype.card_coe] using hcard) (U := P) (V := V) (ζ := ζ)
  let : ∀ k, NeZero (D k) := fun k => ⟨(hD k).ne'⟩
  obtain ⟨hF, hcap, hpoint⟩ := allocatedSupportedSlicedInactivePhysicalGridApproximation_error
    B U basis hR hσ S q hq r H step c hH hsubset hcell j i hsize hgrid hsmall hlarge
    hδ hlength hstep A hA P hP hsP hstride hM rows hrows hB hε hε1
  have hRj : 0 ≤ R j := (hR j).le
  have hR0 : 0 ≤ R0 := by dsimp [R0]; positivity
  obtain ⟨N, hN, hcount, β, f, hβ, hf, hLf, he⟩ := exists_affineCube_plateau_site_approximation
    sources lower strides constantLaw (basisAxisScale_pos (basis j) i) radius rows F D a ω
    (fun k hk => (hmodes k hk).2.2)
    (fun zeta t => booleanCoefficient (fun _ : Finset α => zeta) t) hscale
    hcap freq
    (fun k hk t => (by simpa only [Fintype.card_coe] using (hmodes k hk).2.1 t :
      |ω k t| ≤ uniformScaledRetainedFrequencyBound j.val rows.card P V ζ).trans (Real.le_coe_toNNReal _))
    (R := R0 + 1 / 4) (by positivity) hη hQ hRQ hηQ hLQ
  let g (k : PlateauSiteIndex α F N) (u : Finset α) (v : ZMod (D k.1)) (z : ℝ) : ℂ :=
    scalarSupportPlateau R0 z * f k u v z
  let e : ScalarSiteExpansion.{uα,uα} (Finset α) :=
    { Term := PlateauSiteIndex α F N
      period := fun k => D k.1
      coefficient := β
      factor := g }
  refine ⟨e, ⟨?_, (fun k => hD k.1), ?_, hβ, ?_, ?_, ?_⟩, ?_⟩
  · exact hcount.trans (mul_le_mul_of_nonneg_right hF (Real.exp_nonneg _))
  · intro k
    simpa only [Fintype.card_coe] using (hmodes k.1 k.1.property).1
  · intro k u v z
    change ‖scalarSupportPlateau R0 z * f k u v z‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (scalarSupportPlateau_norm _ _) (hf k u v z)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · intro k u v
    exact scalarSupportPlateau_mul_lipschitz R0 (f k u v) (hLf k u v) (hf k u v)
  · intro k u v z hz
    change scalarSupportPlateau R0 z * f k u v z = 0
    rw [scalarSupportPlateau_zero hz, zero_mul]
  · intro x y hy
    have hkeep :
        (((height : ℝ) ^ rows.card *
          (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
            (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) ≠ 0 →
        ∀ u, scalarSupportPlateau R0 ((y u : ℝ) / height) = 1 := by
      intro htarget u
      have hmass : allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell j i rows x
          (fun t => booleanCoefficient y t) ≠ 0 := by
        intro hz
        apply htarget
        simp only [hz, ENNReal.toReal_zero, mul_zero, Complex.ofReal_zero]
      apply scalarSupportPlateau_one hR0
      apply integer_boolean_sites_bound y rows hy (by positivity) (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i))
      intro t ht
      have hb := allocatedSupportedSlicedPhysicalGridPMF_scaled_support B U basis hR hσ S q r H step c hH hsubset hcell
        j i hσ1 rows x (fun t => booleanCoefficient y t) hmass ⟨t, ht⟩
      have hk : (0 : ℝ) < height := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
      rw [abs_div, abs_of_pos hk] at hb
      exact (div_le_iff₀ hk).mp hb
    exact finite_site_cutoff_error _ β
      (fun k u => f k u (y u : ZMod (D k.1)) ((y u : ℝ) / height))
      (fun u => scalarSupportPlateau R0 ((y u : ℝ) / height))
      (by positivity) (fun u => scalarSupportPlateau_norm _ _) hkeep
      (fun hcut => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (hpoint x (fun t => booleanCoefficient y t))
          (he y (fun u => (scalarSupportPlateau_support _ _ (hcut u)).le))))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedWindowProbability
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Classical

open scoped ENNReal in
noncomputable def gridWindowUniform {X : Type*} (W : Finset X) (hW : W.Nonempty) : PMF X :=
  PMF.ofFinset ((W : Set X).indicator (fun _ => (W.card : ℝ≥0∞)⁻¹)) W (by
    rw [Finset.sum_congr rfl (g := fun _ : X => (W.card : ℝ≥0∞)⁻¹)
      (fun _ hx => Set.indicator_of_mem hx _), Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Finset.card_ne_zero.mpr hW)
      (ENNReal.natCast_ne_top _)) (fun _ hx => Set.indicator_of_notMem hx _)

theorem finset_indicator_eq_card_mul_uniform {X : Type*} (W : Finset X)
    (hW : W.Nonempty) (z : X) :
    (W : Set X).indicator (fun _ => (1 : ℝ)) z =
      (W.card : ℝ) * (gridWindowUniform W hW z).toReal := by
  rw [gridWindowUniform, PMF.ofFinset_apply]
  by_cases hz : z ∈ W
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
    have hc : (W.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hW)
    simp [ENNReal.toReal_inv, hc]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
    simp

end Erdos3

namespace Erdos3.VectorPolynomial

open MeasureTheory Module
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (O : Fin m → Type*) [∀ j, Fintype (O j)]

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)

noncomputable def allocatedGridWindowPMF
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (hW : ∀ a, selected a → (W a).Nonempty) (a : {a // grid a}) :
    PMF (CoefficientJetAxisRow O a.val) :=
  if h : selected a then gridWindowUniform (W a) (hW a h) else p a

omit [∀ j, Fintype (O j)] in
theorem allocatedGridWindowFactor_eq_probability
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (hW : ∀ a, selected a → (W a).Nonempty)
    (a : {a // grid a}) (z : CoefficientJetAxisRow O a.val) :
    allocatedGridWindowFactor B U b S O selected W p a z =
      (if selected a then ((W a).card : ℝ) else 1) *
        (allocatedGridWindowPMF B U b S O selected W p hW a z).toReal := by
  by_cases hs : selected a
  · simp only [allocatedGridWindowFactor, allocatedGridWindowPMF, hs, ↓reduceDIte, ↓reduceIte]
    exact finset_indicator_eq_card_mul_uniform (W a) (hW a hs) z
  · simp only [allocatedGridWindowFactor, allocatedGridWindowPMF, hs, ↓reduceDIte, ↓reduceIte, one_mul]

omit [∀ j, Fintype (O j)] in
theorem allocatedGridWindowWeight_eq_probability
    (selected : {a // grid a} → Prop) [DecidablePred selected]
    (W : ∀ a : {a // grid a}, Finset (CoefficientJetAxisRow O a.val))
    (p : ∀ a : {a // grid a}, PMF (CoefficientJetAxisRow O a.val))
    (hW : ∀ a, selected a → (W a).Nonempty)
    (z : AllocatedFrozenJetRows B U b S O) :
    allocatedGridWindowWeight B U b S O selected W p z =
      (∏ a : {a // grid a}, if selected a then ((W a).card : ℝ) else 1) *
        allocatedProbabilityGridDensity B U b S
          (allocatedGridWindowPMF B U b S O selected W p hW) z := by
  simp only [allocatedGridWindowWeight,
    allocatedGridWindowFactor_eq_probability B U b S O selected W p hW,
    Finset.prod_mul_distrib, allocatedProbabilityGridDensity]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedSupportedSlicedGridMarginal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (rows : A → Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)

noncomputable def allocatedSupportedSlicedPhysicalJointPMF : PMF (∀ a, rows a → ℤ) :=
  (conditioned).toPMF.bind (fun y => dependentProductPMF (fun a =>
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) ((selected a).1.val + 1)
      (fun t : rows a => (t : Finset α)))
      (allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2)))

variable (hselected : Function.Injective selected)
variable (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value
  ⟨(selected a).1, Sum.inr (selected a).2⟩)

include hselected hgrid in
theorem allocatedSupportedSlicedPhysicalGrid_joint_law :
    allocatedSupportedSlicedPhysicalJointPMF B U basis hR hσ S q r H step c hH hsubset hcell selected rows x =
      dependentProductPMF (fun a => allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell
        (selected a).1 (selected a).2 (rows a) x) := by
  let e (a : A) : LayerSamplerAxis I n := ⟨(selected a).1, Sum.inr (selected a).2⟩
  have he : Function.Injective e := by
    have hi : Function.Injective (fun z : (Σ j : Fin m, Fin (n j)) =>
        (⟨z.1, Sum.inr z.2⟩ : LayerSamplerAxis I n)) := by
      rintro ⟨j, i⟩ ⟨k, l⟩ h
      have hj : j = k := congrArg Sigma.fst h
      subst k
      have hsum : (Sum.inr i : I j ⊕ Fin (n j)) = Sum.inr l :=
        eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hl : i = l := Sum.inr.inj hsum
      subst l
      rfl
    exact hi.comp hselected
  let k (a : A) (y : ∀ b : B (e a), ∀ v : Fin (layerSamplerDegree I n (e a)),
      IntegerScalarCubeBox α (allocatedPrincipalSides B U basis S ⟨e a, b, v⟩)) : PMF (rows a → ℤ) :=
    (independentProductPMF (fun c : Option (B (e a)) =>
      allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2
        (principalCoefficientChoice (G := G) (layerSamplerDegree I n) (e a) c))).map
      (fun c t => booleanCoefficient (fun _ : Finset α => c none) t +
        ∑ b, c (some b) * integerBooleanBlockJet (fun v i => (y b v i : ℤ)) t)
  have hpoint (a : A) (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α
      (allocatedPrincipalSides B U basis S)) :
      integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
        (allocatedPhysicalCubeDirections B U basis S x y) ((selected a).1.val + 1)
        (fun t : rows a => (t : Finset α)))
        (allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2) =
      k a (fun b v => y ⟨e a, b, v⟩) := by
    exact allocatedPhysicalGridJetPMF_principal B U basis hR hσ S (selected a).1 (selected a).2
      (hgrid a) x y (fun t : rows a => (t : Finset α))
  unfold allocatedSupportedSlicedPhysicalJointPMF allocatedSupportedSlicedPhysicalGridPMF
  simp_rw [hpoint]
  exact containedSupportedProgressionLaw_selected_kernels B (layerSamplerDegree I n)
    (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell e he k

include hselected hgrid in
theorem allocatedSupportedSlicedPhysicalGrid_joint_mass (z : ∀ a, rows a → ℤ) :
    (allocatedSupportedSlicedPhysicalJointPMF B U basis hR hσ S q r H step c hH hsubset hcell selected rows x z).toReal =
      ∏ a, (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell
        (selected a).1 (selected a).2 (rows a) x (z a)).toReal := by
  rw [allocatedSupportedSlicedPhysicalGrid_joint_law B U basis hR hσ S q r H step c hH hsubset hcell selected rows x
    hselected hgrid, dependentProductPMF_apply, ENNReal.toReal_prod]

include hselected hgrid in
theorem allocatedSupportedSlicedPhysicalGrid_joint_scaled_mass (z : ∀ a, rows a → ℤ) :
    (∏ a, (basisAxisScale (basis (selected a).1) (selected a).2 : ℝ) ^ (rows a).card) *
      (allocatedSupportedSlicedPhysicalJointPMF B U basis hR hσ S q r H step c hH hsubset hcell selected rows x z).toReal =
      ∏ a, (basisAxisScale (basis (selected a).1) (selected a).2 : ℝ) ^ (rows a).card *
        (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell
          (selected a).1 (selected a).2 (rows a) x (z a)).toReal := by
  rw [allocatedSupportedSlicedPhysicalGrid_joint_mass B U basis hR hσ S q r H step c hH hsubset hcell selected rows x
    hselected hgrid, Finset.prod_mul_distrib]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

universe uα

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type uα} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j)) (rows : A → Finset (Finset α))

theorem allocatedSupportedSlicedJointGrid_site_approximation
    (hselected : Function.Injective selected)
    (hgrid : ∀ a, allocatedGridAxis (I := I) U basis S.value ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (scale : A → ℕ) (e : A → ScalarSiteExpansion.{uα,uα} (Finset α))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hcap : ∀ a (x : G → IntegerScalarCubeBox α S.value) z,
      ‖((((scale a : ℝ) ^ (rows a).card) *
        (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell (selected a).1 (selected a).2
          (rows a) x z).toReal : ℝ) : ℂ)‖ ≤ C)
    (he : ∀ a (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → ℤ),
      (∀ t ∉ rows a, booleanCoefficient y t = 0) →
      ‖((((scale a : ℝ) ^ (rows a).card) *
        (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell (selected a).1 (selected a).2
          (rows a) x (fun t => booleanCoefficient y t)).toReal : ℝ) : ℂ) -
        (e a).integerEval (scale a) y‖ ≤ uniformProductAccuracy (Fintype.card A) C δ) :
    ∀ (x : G → IntegerScalarCubeBox α S.value) (y : Finset α → A → ℤ),
      (∀ a t, t ∉ rows a → booleanCoefficient (fun s => y s a) t = 0) →
      ‖((((∏ a, (scale a : ℝ) ^ (rows a).card)) *
        (allocatedSupportedSlicedPhysicalJointPMF B U basis hR hσ S q r H step c hH hsubset hcell selected rows x
          (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) -
        siteFamilyEval e y (fun s a => (y s a : ℝ) / scale a)‖ ≤ δ := by
  intro x y hy
  let g (a : A) : ℂ := ((scale a : ℝ) ^ (rows a).card *
    (allocatedSupportedSlicedPhysicalGridPMF B U basis hR hσ S q r H step c hH hsubset hcell (selected a).1 (selected a).2
      (rows a) x (fun t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ)
  have hprod := siteFamily_approximation e y (fun s a => (y s a : ℝ) / scale a) g
    (Fintype.card A) le_rfl hC hδ (fun a => hcap a x _) (fun a => he a x _ (hy a))
  have heq : ((((∏ a, (scale a : ℝ) ^ (rows a).card)) *
      (allocatedSupportedSlicedPhysicalJointPMF B U basis hR hσ S q r H step c hH hsubset hcell selected rows x
        (fun a t => booleanCoefficient (fun s => y s a) t)).toReal : ℝ) : ℂ) = ∏ a, g a := by
    rw [allocatedSupportedSlicedPhysicalGrid_joint_mass B U basis hR hσ S q r H step c hH hsubset hcell
      selected rows x hselected hgrid _, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
  rw [heq]
  exact hprod

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (q : ℕ) (hq : 0 < q) (r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod q)
variable (H step : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH : ∀ t, 0 < H t)
variable (hsubset : ∀ t, integerProgressionSupport (c t) (step t : ℤ) (H t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H hH).mass
  (Finset.univ.filter (fun y => principalResidueLabel q y = r)))
local notation "conditioned" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell

variable {A : Type*} [Fintype A]
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (rows : A → Finset (Finset α)) (x : G → IntegerScalarCubeBox α S.value)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "gridLaw" => containedSupportedProgressionAxisLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S) hH hsubset q r hcell grid

omit [∀ index, DecidableEq (I index)] [∀ axis, DecidableEq (B axis)] in
theorem allocatedPhysicalGridJetPMF_restrict_join (j : Fin m) (i : Fin (n j))
    (hgrid : grid ⟨j, Sum.inr i⟩)
    (row : Finset (Finset α))
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)) :
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1) (fun t : row => (t : Finset α)))
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i) =
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid (principalAxisRestrict grid y) v₀))
      (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid (principalAxisRestrict grid y) v₀))
      (j.val + 1) (fun t : row => (t : Finset α))) (allocatedLayerIntegerPMFs B U basis hR hσ S j i) := by
  rw [allocatedPhysicalGridJetPMF_principal B U basis hR hσ S j i hgrid x y,
    allocatedPhysicalGridJetPMF_principal B U basis hR hσ S j i hgrid x (principalAxisJoin grid (principalAxisRestrict grid y) v₀)]
  congr 1
  funext c t
  simp only [principalAxisJoin, principalAxisRestrict, hgrid, ↓reduceDIte]

theorem allocatedSupportedSlicedPhysicalJointPMF_grid_marginal
    (hgrid : ∀ a, grid ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)) :
    allocatedSupportedSlicedPhysicalJointPMF B U basis hR hσ S q r H step c hH hsubset hcell selected rows x =
      (gridLaw).toPMF.bind (fun u => dependentProductPMF (fun a =>
        integerMatrixImagePMF (boundedCoefficientJetMatrix
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v₀))
          (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v₀)) ((selected a).1.val + 1)
          (fun t : rows a => (t : Finset α)))
          (allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2))) := by
  let k (u : PrincipalAxisTuples (α := α) grid (allocatedPrincipalSides B U basis S)) : PMF (∀ a, rows a → ℤ) :=
    dependentProductPMF (fun a => integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v₀))
      (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v₀)) ((selected a).1.val + 1)
      (fun t : rows a => (t : Finset α)))
      (allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2))
  have hm := congrArg (fun p => p.bind k)
    (containedSupportedProgressionLaw_axis_marginal B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) H step c (allocatedPrincipalSides_pos B U basis S)
      hH hsubset q r hcell grid)
  rw [PMF.bind_map] at hm
  refine Eq.trans ?_ hm
  apply congrArg (conditioned).toPMF.bind
  funext y
  apply congrArg dependentProductPMF
  funext a
  exact allocatedPhysicalGridJetPMF_restrict_join B U basis hR hσ S x (selected a).1 (selected a).2
    (hgrid a) (rows a) y v₀

theorem allocatedSupportedSlicedPhysicalJointPMF_grid_mean
    (hgrid : ∀ a, grid ⟨(selected a).1, Sum.inr (selected a).2⟩)
    (v₀ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) (allocatedPrincipalSides B U basis S))
    (z : ∀ a, rows a → ℤ) :
    (allocatedSupportedSlicedPhysicalJointPMF B U basis hR hσ S q r H step c hH hsubset hcell selected rows x z).toReal =
      (gridLaw).mean (fun u => ∏ a,
        (integerMatrixImagePMF (boundedCoefficientJetMatrix
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v₀))
          (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v₀)) ((selected a).1.val + 1)
          (fun t : rows a => (t : Finset α)))
          (allocatedLayerIntegerPMFs B U basis hR hσ S (selected a).1 (selected a).2) (z a)).toReal) := by
  rw [allocatedSupportedSlicedPhysicalJointPMF_grid_marginal B U basis hR hσ S q r H step c hH hsubset hcell
    selected rows x hgrid v₀, FiniteProbabilityWeights.toPMF_bind_toReal]
  apply congrArg (gridLaw).mean
  funext u
  rw [dependentProductPMF_apply, ENNReal.toReal_prod]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalRowChartMatching
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open Module Submodule VectorPolynomial
open scoped Classical

variable {X : Type*} {m dim : ℕ} {I J E : Fin m → Type*} {n : Fin m → ℕ}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin dim) (Fin.val j + 1))
local notation "O" => (fun j : Fin m => {t : Finset (Fin dim) // t ∈ rowSets j})

theorem physicalRowChart_base_matching
    (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
    (hm : ∀ j e, coefficients (p j) e ∈ U j)
    (v : X → (Unit ⊕ Fin dim) → ℤ) (z : MixedCoveredJetSource I O E n d)
    (hz : mixedCoveredJetChart U o b hb bW d z =
      physicalCubeRowSample U d (fun _ => Subtype.val) p hm v)
    (s : Finset (Fin dim)) (j : Fin m) :
    (QuotientAddGroup.mk (physicalEuclideanSitePoint U p hm
      (fun x => (physicalCubeVertexValue v s x : ℝ)) j) : euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup) =
        normalizedLatticeQuotient (euclideanSubspace (U j)) (b j) (hb j)
          (mixedCoveredJetCoordinates U o d (mixedCoveredRowsSiteValue rowSets d z s) j ()).1 := by
  have hs : mixedCoveredJetChart U o b hb bW d (mixedCoveredRowsSiteValue rowSets d z s) =
      physicalSingleSiteValue U d p hm (fun x => (physicalCubeVertexValue v s x : ℝ)) := by
    rw [mixedCoveredRowsSiteValue_chart, hz]
    exact coveredRowsSiteValue_physical U d p hm hp v s
  have h := congrArg (fun y : EuclideanJetLayers U (fun _ => Unit) =>
    quotientIntegerCover
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup d
      (y j ())) hs
  rw [physicalSingleSiteValue_projection] at h
  change quotientIntegerCover _ d (normalizedCoveredChart (euclideanSubspace (U j))
    (b j) (hb j) (bW j) d (mixedCoveredJetCoordinates U o d
      (mixedCoveredRowsSiteValue rowSets d z s) j ())) = _ at h
  rw [normalizedCoveredChart_projection] at h
  exact h.symm

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedNativeFamilyMonotone
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ Ω : Type*} {w : σ → ℕ} {degree : ℕ} {p q : ℝ}
  {sample : Ω → σ → ℤ} {f : Ω → ℂ}

attribute [local instance] NativeSampleModel.lie NativeSampleModel.algebra
  NativeSampleModel.topology NativeSampleModel.topologicalAdd
  NativeSampleModel.continuousSMul NativeSampleModel.hausdorff

noncomputable def NativeSampleModel.mono (F : NativeSampleModel w degree p sample f)
    (hpq : p ≤ q) : NativeSampleModel w degree q sample f where
  L := F.L
  dim := F.dim
  model := F.model
  test := F.test
  norm := F.norm
  complexity := F.complexity.mono hpq
  eval := F.eval

theorem twistedNativeSampleFunctions_mono_of_twist
    {I I' : Type*} (twist : I → Ω → ℂ) (twist' : I' → Ω → ℂ)
    (hpq : p ≤ q) (lift : I → I') (hlift : ∀ i x, twist' (lift i) x = twist i x) :
    twistedNativeSampleFunctions w degree p sample twist ⊆
      twistedNativeSampleFunctions w degree q sample twist' := by
  rintro f (rfl | ⟨i, g, ⟨G⟩, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨lift i, g, ⟨G.mono hpq⟩, by simp only [hlift]⟩

namespace VectorPolynomial
open scoped NNReal

theorem normalizedNativeSampleFunctions_mono
    {X : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (w : X → ℕ) (degree : ℕ) (sample : Ω → X → ℤ)
    {p q : ℝ} (hpq : p ≤ q) :
    twistedNativeSampleFunctions w degree p sample
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) (Real.exp p) (Real.exp p)
        ⟨Real.exp p, Real.exp_nonneg _⟩) t => W.eval N poly (sample t)) ⊆
    twistedNativeSampleFunctions w degree q sample
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) (Real.exp q) (Real.exp q)
        ⟨Real.exp q, Real.exp_nonneg _⟩) t => W.eval N poly (sample t)) := by
  apply twistedNativeSampleFunctions_mono_of_twist _ _ hpq
    (fun W => W.mono (Real.exp_le_exp.mpr hpq) (Real.exp_le_exp.mpr hpq)
      (show (⟨Real.exp p, Real.exp_nonneg _⟩ : ℝ≥0) ≤ ⟨Real.exp q, Real.exp_nonneg _⟩ from
        Real.exp_le_exp.mpr hpq))
  intro W t
  rfl

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedTwistNativeMembership
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped NNReal

namespace NormalizedPolynomialTwist

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {periodCap coverCap : ℝ} {L : ℝ≥0}

noncomputable def conjugate (W : NormalizedPolynomialTwist X Y periodCap coverCap L) :
    NormalizedPolynomialTwist X Y periodCap coverCap L :=
  { W with
    mask := fun z => star (W.mask z)
    mask_bound := fun z => by simpa only [norm_star] using W.mask_bound z
    smooth := fun z => star (W.smooth z)
    smooth_bound := fun z => by simpa only [norm_star] using W.smooth_bound z
    smooth_lipschitz := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [dist_eq_norm, ← star_sub, norm_star] using W.smooth_lipschitz.dist_le_mul x y }

@[simp] theorem conjugate_eval {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℤ) :
    W.conjugate.eval N poly u = star (W.eval N poly u) := by
  simp only [eval, conjugate, star_mul, mul_comm]
  rfl

end NormalizedPolynomialTwist

theorem normalizedTwist_eval_mem_twistedNativeSampleFunctions
    {X Ω : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (degree : ℕ) {budget : ℝ} (hbudget : 2 ≤ budget) :
    (fun t => W.eval N poly (sample t)) ∈ twistedNativeSampleFunctions w degree budget sample
      (fun (V : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L) t =>
        V.eval N poly (sample t)) := by
  refine Or.inr ⟨W.conjugate, fun _ => 1, ⟨NativeSampleModel.constOne hbudget⟩, ?_⟩
  funext t
  simp only [NormalizedPolynomialTwist.conjugate_eval, star_star, mul_one]

theorem normalizedTwist_star_eval_mem_twistedNativeSampleFunctions
    {X Ω : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    {periodCap coverCap : ℝ} {L : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (sample : Ω → X → ℤ) (w : X → ℕ) (degree : ℕ) {budget : ℝ} (hbudget : 2 ≤ budget) :
    (fun t => star (W.eval N poly (sample t))) ∈ twistedNativeSampleFunctions w degree budget sample
      (fun (V : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L) t =>
        V.eval N poly (sample t)) := by
  refine Or.inr ⟨W, fun _ => 1, ⟨NativeSampleModel.constOne hbudget⟩, ?_⟩
  funext t
  exact (mul_one _).symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AveragedNormalizedTwistForecastJointModel
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {Ω : Type*} [Fintype Ω]

theorem forecastAugmented_envelope_tail_le
    (p q : FiniteProbabilityWeights Ω) (hp : ∀ x, 0 < p.weight x)
    {K F C ε : ℝ} (hK : 0 ≤ K) (hF : 0 ≤ F) (hC : 1 ≤ C)
    (hexcess : p.excessMass q C ≤ ε) :
    p.mean (fun x => if x ∈ Finset.univ.filter
      (fun y => p.relativeDensity q y ≤ 2 * C)
      then 0 else K * p.relativeDensity q x + F) ≤ 2 * (K + F) * ε := by
  let G := Finset.univ.filter (fun x => p.relativeDensity q x ≤ 2 * C)
  have htail : p.mean (fun x => if x ∈ G then 0 else p.relativeDensity q x) ≤ 2 * ε := by
    rw [p.relativeDensity_tail_mass q hp]
    exact mass_above_double_cap_le_of_excess p q hexcess
  have hpoint (x : Ω) :
      (if x ∈ G then 0 else K * p.relativeDensity q x + F) ≤
        (K + F) * (if x ∈ G then 0 else p.relativeDensity q x) := by
    by_cases hx : x ∈ G
    · simp only [hx, ↓reduceIte, mul_zero, le_refl]
    · have hbad : 2 * C < p.relativeDensity q x := by
        simpa only [G, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hx
      simp only [hx, ↓reduceIte]
      have hFscale := mul_le_mul_of_nonneg_left (show 1 ≤ p.relativeDensity q x by linarith) hF
      nlinarith
  calc
    _ ≤ p.mean (fun x => (K + F) * (if x ∈ G then 0 else p.relativeDensity q x)) :=
      p.mean_mono hpoint
    _ = (K + F) * p.mean (fun x => if x ∈ G then 0 else p.relativeDensity q x) := by
      unfold mean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ ≤ (K + F) * (2 * ε) := mul_le_mul_of_nonneg_left htail (add_nonneg hK hF)
    _ = 2 * (K + F) * ε := by ring

theorem forecastAugmented_envelope_le_on_good
    (p q : FiniteProbabilityWeights Ω) {K F C : ℝ} (hK : 0 ≤ K)
    (x : Ω) (hx : x ∈ Finset.univ.filter (fun y => p.relativeDensity q y ≤ 2 * C)) :
    K * p.relativeDensity q x + F ≤ 2 * K * C + F := by
  have h := mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hx).2 hK
  nlinarith

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators Classical

noncomputable def forecastCorrelationLinearMap {X : Type*} [Fintype X]
    (r : FiniteProbabilityWeights X) (forecast : X → ℂ) : (X → ℂ) →ₗ[ℂ] ℂ where
  toFun g := r.correlation g forecast
  map_add' g h := by
    simp [FiniteProbabilityWeights.correlation, Pi.add_apply, add_mul, mul_add,
      Finset.sum_add_distrib]
  map_smul' a g := by
    simp only [FiniteProbabilityWeights.correlation, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring

noncomputable def forecastSingleSeminorm {X : Type*} [Fintype X]
    (r : FiniteProbabilityWeights X) (forecast : X → ℂ) : Seminorm ℂ (X → ℂ) :=
  (normSeminorm ℂ ℂ).comp (forecastCorrelationLinearMap r forecast)

theorem forecastSingleSeminorm_le {X : Type*} [Fintype X]
    (r : FiniteProbabilityWeights X) (forecast g : X → ℂ) {cap : ℝ}
    (hcap : ∀ x, ‖forecast x‖ ≤ cap) :
    forecastSingleSeminorm r forecast g ≤ cap * r.mean (fun x => ‖g x‖) := by
  change ‖r.correlation g forecast‖ ≤ _
  unfold FiniteProbabilityWeights.correlation FiniteProbabilityWeights.mean
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (r.nonneg x)]
  calc
    r.weight x * (‖g x‖ * ‖forecast x‖) ≤ r.weight x * (‖g x‖ * cap) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcap x) (norm_nonneg _))
        (r.nonneg x)
    _ = cap * (r.weight x * ‖g x‖) := by ring

noncomputable def forecastFamilySeminorm {X F : Type*} [Fintype X]
    (r : FiniteProbabilityWeights X) (forecast : F → X → ℂ) : Seminorm ℂ (X → ℂ) :=
  ⨆ f, forecastSingleSeminorm r (forecast f)

theorem forecastFamilySeminorm_bddAbove {X F : Type*} [Fintype X]
    (r : FiniteProbabilityWeights X) (forecast : F → X → ℂ) {cap : ℝ}
    (hcap : ∀ f x, ‖forecast f x‖ ≤ cap) :
    BddAbove (Set.range (fun f => forecastSingleSeminorm r (forecast f))) := by
  apply Seminorm.bddAbove_range_iff.mpr
  intro g
  refine ⟨cap * r.mean (fun x => ‖g x‖), ?_⟩
  rintro _ ⟨f, rfl⟩
  exact forecastSingleSeminorm_le r (forecast f) g (hcap f)

theorem forecastFamilySeminorm_apply {X F : Type*} [Fintype X]
    (r : FiniteProbabilityWeights X) (forecast : F → X → ℂ) {cap : ℝ}
    (hcap : ∀ f x, ‖forecast f x‖ ≤ cap) (g : X → ℂ) :
    forecastFamilySeminorm r forecast g = ⨆ f, ‖r.correlation g (forecast f)‖ := by
  rw [forecastFamilySeminorm, Seminorm.iSup_apply
    (forecastFamilySeminorm_bddAbove r forecast hcap)]
  rfl

theorem forecastFamilySeminorm_le {X F : Type*} [Fintype X] [Nonempty F]
    (r : FiniteProbabilityWeights X) (forecast : F → X → ℂ) {cap : ℝ}
    (hcap : ∀ f x, ‖forecast f x‖ ≤ cap) (g : X → ℂ) :
    forecastFamilySeminorm r forecast g ≤ cap * r.mean (fun x => ‖g x‖) := by
  rw [forecastFamilySeminorm_apply r forecast hcap]
  exact ciSup_le (fun f => forecastSingleSeminorm_le r (forecast f) g (hcap f))

theorem forecast_correlation_le_family {X F : Type*} [Fintype X]
    (r : FiniteProbabilityWeights X) (forecast : F → X → ℂ) {cap : ℝ}
    (hcap : ∀ f x, ‖forecast f x‖ ≤ cap) (g : X → ℂ) (f : F) :
    ‖r.correlation g (forecast f)‖ ≤ forecastFamilySeminorm r forecast g := by
  rw [forecastFamilySeminorm_apply r forecast hcap]
  have hb : BddAbove (Set.range (fun i => ‖r.correlation g (forecast i)‖)) := by
    refine ⟨cap * r.mean (fun x => ‖g x‖), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact forecastSingleSeminorm_le r (forecast i) g (hcap i)
  exact le_ciSup hb f

theorem exists_forecast_augmented_model
    {Ω T X F : Type*} [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    [Nonempty F] {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (μ : FiniteProbabilityWeights Ω) (physical : Ω → T → X)
    (slices : ∀ z, J z → Finset T) (tests : ∀ z, J z → T → ℂ)
    (r : FiniteProbabilityWeights X) (hr : ∀ x, 0 < r.weight x)
    (forecast : F → X → ℂ) {atoms : Set (X → ℂ)}
    (hbal : Balanced ℂ atoms) (hatoms : atoms.Nonempty)
    (hatom : ∀ Q ∈ atoms, ∀ x, ‖Q x‖ ≤ 1)
    {K C forecastCap B beta tau ε : ℝ}
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap)
    (hB : 0 < B) (hbeta : 0 < beta) (htau : 0 < tau)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f x, ‖forecast f x‖ ≤ forecastCap)
    (hlocal : ∀ g : X → ℂ, (∀ x, ‖g x‖ ≤ 1) →
      (tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau) ≤
        sampledSliceSeminorm μ physical slices tests g →
      ∃ Q ∈ atoms, beta ≤ ‖r.correlation g Q‖)
    (hglobal : ∀ g : X → ℂ, (∀ x, ‖g x‖ ≤ 1) → ∀ f,
      ((tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau)) / 2 ≤
        ‖r.correlation g (forecast f)‖ →
      ∃ Q ∈ atoms, beta ≤ ‖r.correlation g Q‖)
    (hexcess : r.excessMass (μ.siteLaw physical) C ≤ ε)
    (input : X → ℂ) (hinput : ∀ x, ‖input x‖ ≤ B) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (X → ℂ)) (c : Fin n → ℝ) (err : X → ℂ),
      (∀ i, Q i ∈ atoms) ∧ input = (∑ i, c i • Q i) + err ∧
      (∑ i, |c i|) ≤ 2 / beta ∧
      sampledSliceSeminorm μ physical slices tests err ≤
        2 * tau + 2 * (B + 2 / beta) * (K + forecastCap) * ε ∧
      (∀ f, ‖r.correlation err (forecast f)‖ ≤
        2 * tau + 2 * (B + 2 / beta) * (K + forecastCap) * ε) ∧
      (n : ℝ) ≤ 1 + 4 * (2 * K * C + forecastCap) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  let q := μ.siteLaw physical
  let density := fun x => K * r.relativeDensity q x + forecastCap
  let good := Finset.univ.filter (fun x => r.relativeDensity q x ≤ 2 * C)
  let seminorm := sampledSliceSeminorm μ physical slices tests ⊔
    forecastFamilySeminorm r forecast
  let cap := max 1 ((2 * K * C + forecastCap) / tau)
  have hcap : 1 ≤ cap := le_max_left _ _
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have henvelope (g : X → ℂ) :
      seminorm g ≤ 1 * r.mean (fun x => density x * ‖g x‖) := by
    have hmean : r.mean (fun x => density x * ‖g x‖) =
        K * q.mean (fun x => ‖g x‖) + forecastCap * r.mean (fun x => ‖g x‖) := by
      simp only [density, add_mul, r.mean_add, mul_assoc, r.mean_const_mul,
        r.mean_relativeDensity q hr]
    rw [one_mul, hmean]
    apply max_le
    · exact (sampledSliceSeminorm_le_siteLaw μ physical slices tests hsize htests g).trans
        (le_add_of_nonneg_right (mul_nonneg hforecastCap (r.mean_nonneg (fun _ => norm_nonneg _))))
    · exact (forecastFamilySeminorm_le r forecast hforecast g).trans
        (le_add_of_nonneg_left (mul_nonneg hK (q.mean_nonneg (fun _ => norm_nonneg _))))
  have hunit (g : X → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1)
      (hlarge : (tau / B ^ 2) / cap ≤ seminorm g) :
      ∃ Q ∈ atoms, beta ≤ ‖r.correlation g Q‖ := by
    rcases le_max_iff.mp hlarge with hl | hf
    · exact hlocal g hg hl
    · have hpos : 0 < (tau / B ^ 2) / cap := by
        apply div_pos (div_pos htau (sq_pos_of_pos hB))
        exact lt_of_lt_of_le zero_lt_one hcap
      have hex : ∃ f, ((tau / B ^ 2) / cap) / 2 ≤ ‖r.correlation g (forecast f)‖ := by
        by_contra! hnot
        have hu := forecastFamilySeminorm_apply r forecast hforecast g
        have hle : forecastFamilySeminorm r forecast g ≤ ((tau / B ^ 2) / cap) / 2 := by
          rw [hu]
          exact ciSup_le (fun f => (hnot f).le)
        exact (not_le_of_gt (half_lt_self hpos)) (hf.trans hle)
      obtain ⟨f, hf⟩ := hex
      exact hglobal g hg f hf
  have hdetector (g : X → ℂ)
      (hg : ∀ x, ‖g x‖ ≤ 1 * (2 * K * C + forecastCap) / tau)
      (hlarge : tau / B ^ 2 ≤ seminorm g) :
      ∃ Q ∈ atoms, beta ≤ ‖r.correlation g Q‖ := by
    have hbounded (x : X) : ‖g x‖ ≤ (2 * K * C + forecastCap) / tau := by
      simpa only [one_mul] using hg x
    obtain ⟨Q, hQ, hc⟩ := detector_of_unit_detector r seminorm atoms
      (lt_of_lt_of_le zero_lt_one hcap) hunit g
      (fun x => (hbounded x).trans (le_max_right _ _)) hlarge
    refine ⟨Q, hQ, le_trans ?_ hc⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcap hbeta.le
  obtain ⟨n, hn, Q, c, err, hQ, heq, hc, he, hnterms⟩ :=
    exists_model_with_tail_error r good seminorm density hbal hatoms hatom
      zero_le_one (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hC0) hforecastCap)
      hB hbeta htau
      (fun x => add_nonneg (mul_nonneg hK (r.relativeDensity_nonneg q x)) hforecastCap)
      (fun x hx => r.forecastAugmented_envelope_le_on_good q hK x hx)
      henvelope hdetector input hinput
  have htail := r.forecastAugmented_envelope_tail_le q hr hK hforecastCap hC hexcess
  have herr : seminorm err ≤ 2 * tau + 2 * (B + 2 / beta) * (K + forecastCap) * ε := by
    have hmul := mul_le_mul_of_nonneg_left htail
      (show 0 ≤ B + 2 / beta by positivity)
    dsimp only [density, good] at he
    simp only [one_mul] at he
    nlinarith only [he, hmul]
  refine ⟨n, hn, Q, c, err, hQ, heq, hc, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans herr
  · intro f
    exact (forecast_correlation_le_family r forecast hforecast err f).trans
      ((le_max_right _ _).trans herr)
  · simpa only [one_mul] using hnterms

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem forecast_detector_of_atom_approximation
    {X Term : Type*} [Fintype X] [Fintype Term]
    (r : FiniteProbabilityWeights X) (forecast g : X → ℂ)
    (coefficient : Term → ℂ) (atom : Term → X → ℂ)
    {atoms : Set (X → ℂ)} {α M beta : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hatom : ∀ i, atom i ∈ atoms)
    (happrox : ∀ x, ‖forecast x - ∑ i, coefficient i * atom i x‖ ≤ α / 8)
    (hmass : (∑ i, ‖coefficient i‖) ≤ M)
    (hbeta : beta ≤ α / (8 * (M + 1)))
    (hlarge : α / 2 ≤ ‖r.correlation g forecast‖) :
    ∃ Q ∈ atoms, beta ≤ ‖r.correlation g Q‖ := by
  have hconj (x : X) :
      ‖star (forecast x) - ∑ i, star (coefficient i) * star (atom i x)‖ ≤
        (α / 2) / (2 * ((1 : ℝ) + 1)) := by
    have h := happrox x
    rw [← norm_star] at h
    simpa only [star_sub, star_sum, star_mul, mul_comm (star (atom _ _)), div_div, mul_assoc,
      show (2 : ℝ) * (2 * (1 + 1)) = 8 by norm_num] using h
  have hmass' : (∑ i, ‖star (coefficient i)‖) ≤ M := by
    simpa only [norm_star] using hmass
  obtain ⟨i, hi⟩ := exists_forecast_detecting_atom r (fun x => star (forecast x)) g
    (fun i => star (coefficient i)) (fun i x => star (atom i x))
    (half_pos hα) zero_le_one hM hg hconj hmass' hlarge
  change (α / 2) / (4 * (M + 1)) ≤ ‖r.correlation g (atom i)‖ at hi
  refine ⟨atom i, hatom i, hbeta.trans ?_⟩
  simpa only [div_div, show (2 : ℝ) * (4 * (M + 1)) = 8 * (M + 1) by ring] using hi

theorem exists_forecast_augmented_model_of_expansions
    {Ω T X F : Type*} [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    [Nonempty F] {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (μ : FiniteProbabilityWeights Ω) (physical : Ω → T → X)
    (slices : ∀ z, J z → Finset T) (tests : ∀ z, J z → T → ℂ)
    (r : FiniteProbabilityWeights X) (hr : ∀ x, 0 < r.weight x)
    (forecast : F → X → ℂ) {atoms : Set (X → ℂ)}
    (hbal : Balanced ℂ atoms) (hatoms : atoms.Nonempty)
    (hatom : ∀ Q ∈ atoms, ∀ x, ‖Q x‖ ≤ 1)
    {K C forecastCap B beta tau ε M : ℝ}
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap)
    (hB : 0 < B) (hbeta : 0 < beta) (htau : 0 < tau)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f x, ‖forecast f x‖ ≤ forecastCap)
    (hlocal : ∀ g : X → ℂ, (∀ x, ‖g x‖ ≤ 1) →
      (tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau) ≤
        sampledSliceSeminorm μ physical slices tests g →
      ∃ Q ∈ atoms, beta ≤ ‖r.correlation g Q‖)
    (Term : F → Type*) [∀ f, Fintype (Term f)]
    (coefficient : ∀ f, Term f → ℂ) (atom : ∀ f, Term f → X → ℂ)
    (hexpansionAtoms : ∀ f i, atom f i ∈ atoms)
    (hM : 0 ≤ M) (hmass : ∀ f, (∑ i, ‖coefficient f i‖) ≤ M)
    (happrox : ∀ f x, ‖forecast f x - ∑ i, coefficient f i * atom f i x‖ ≤
      ((tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau)) / 8)
    (hforecastGain : beta ≤
      ((tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau)) / (8 * (M + 1)))
    (hexcess : r.excessMass (μ.siteLaw physical) C ≤ ε)
    (input : X → ℂ) (hinput : ∀ x, ‖input x‖ ≤ B) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (X → ℂ)) (c : Fin n → ℝ) (err : X → ℂ),
      (∀ i, Q i ∈ atoms) ∧ input = (∑ i, c i • Q i) + err ∧
      (∑ i, |c i|) ≤ 2 / beta ∧
      sampledSliceSeminorm μ physical slices tests err ≤
        2 * tau + 2 * (B + 2 / beta) * (K + forecastCap) * ε ∧
      (∀ f, ‖r.correlation err (forecast f)‖ ≤
        2 * tau + 2 * (B + 2 / beta) * (K + forecastCap) * ε) ∧
      (n : ℝ) ≤ 1 + 4 * (2 * K * C + forecastCap) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  have hα : 0 < (tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau) :=
    div_pos (div_pos htau (sq_pos_of_pos hB))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  apply exists_forecast_augmented_model μ physical slices tests r hr forecast
    hbal hatoms hatom hK hC hforecastCap hB hbeta htau hsize htests hforecast hlocal
    (fun g hg f hlarge => forecast_detector_of_atom_approximation r (forecast f) g
      (coefficient f) (atom f) hα hM hg (hexpansionAtoms f) (happrox f) (hmass f)
      hforecastGain hlarge) hexcess input hinput

theorem exists_forecast_augmented_native_model_of_expansions
    {Ω T X F σ I : Type*} [Fintype Ω] [Fintype T] [Nonempty T] [Fintype X]
    [Nonempty F] {J : Ω → Type*} [∀ z, Nonempty (J z)]
    (μ : FiniteProbabilityWeights Ω) (physical : Ω → T → X)
    (slices : ∀ z, J z → Finset T) (tests : ∀ z, J z → T → ℂ)
    (r : FiniteProbabilityWeights X) (hr : ∀ x, 0 < r.weight x)
    (forecast : F → X → ℂ)
    (w : σ → ℕ) (degree : ℕ) (complexity : ℝ) (sample : X → σ → ℤ)
    (twist : I → X → ℂ) (htwist : ∀ i x, ‖twist i x‖ ≤ 1)
    {K C forecastCap B beta tau ε M : ℝ}
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap)
    (hB : 0 < B) (hbeta : 0 < beta) (htau : 0 < tau)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f x, ‖forecast f x‖ ≤ forecastCap)
    (hlocal : ∀ g : X → ℂ, (∀ x, ‖g x‖ ≤ 1) →
      (tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau) ≤
        sampledSliceSeminorm μ physical slices tests g →
      ∃ Q ∈ twistedNativeSampleFunctions w degree complexity sample twist, beta ≤ ‖r.correlation g Q‖)
    (Term : F → Type*) [∀ f, Fintype (Term f)]
    (coefficient : ∀ f, Term f → ℂ) (atom : ∀ f, Term f → X → ℂ)
    (hexpansionAtoms : ∀ f i, atom f i ∈ twistedNativeSampleFunctions w degree complexity sample twist)
    (hM : 0 ≤ M) (hmass : ∀ f, (∑ i, ‖coefficient f i‖) ≤ M)
    (happrox : ∀ f x, ‖forecast f x - ∑ i, coefficient f i * atom f i x‖ ≤
      ((tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau)) / 8)
    (hforecastGain : beta ≤
      ((tau / B ^ 2) / max 1 ((2 * K * C + forecastCap) / tau)) / (8 * (M + 1)))
    (hexcess : r.excessMass (μ.siteLaw physical) C ≤ ε)
    (input : X → ℂ) (hinput : ∀ x, ‖input x‖ ≤ B) :
    ∃ (n : ℕ) (_ : 0 < n) (Q : Fin n → (X → ℂ)) (c : Fin n → ℝ) (err : X → ℂ),
      (∀ i, Q i ∈ twistedNativeSampleFunctions w degree complexity sample twist) ∧ input = (∑ i, c i • Q i) + err ∧
      (∑ i, |c i|) ≤ 2 / beta ∧
      sampledSliceSeminorm μ physical slices tests err ≤
        2 * tau + 2 * (B + 2 / beta) * (K + forecastCap) * ε ∧
      (∀ f, ‖r.correlation err (forecast f)‖ ≤
        2 * tau + 2 * (B + 2 / beta) * (K + forecastCap) * ε) ∧
      (n : ℝ) ≤ 1 + 4 * (2 * K * C + forecastCap) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  exact exists_forecast_augmented_model_of_expansions μ physical slices tests r hr forecast
    (twistedNativeSampleFunctions_balanced twist)
    ⟨0, twistedNativeSampleFunctions_zero twist⟩
    (fun Q hQ x => twistedNativeSampleFunctions_norm twist htwist hQ x)
    hK hC hforecastCap hB hbeta htau hsize htests hforecast hlocal
    Term coefficient atom hexpansionAtoms hM hmass happrox hforecastGain hexcess input hinput

end Erdos3

end

section

namespace Erdos3

noncomputable def forecastAugmentedUnitThreshold (u p K C Fcap : ℝ) : ℝ :=
  (Real.exp (-(u + 3)) / Real.exp p ^ 2) /
    max 1 ((2 * K * C + Fcap) / Real.exp (-(u + 3)))

theorem forecastAugmentedUnitThreshold_bounds {u p K C Fcap : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hFp : Fcap ≤ Real.exp p) :
    0 < forecastAugmentedUnitThreshold u p K C Fcap ∧
      forecastAugmentedUnitThreshold u p K C Fcap ≤ 1 ∧
      Real.exp (-(2 * u + 4 * p + 8)) ≤ forecastAugmentedUnitThreshold u p K C Fcap := by
  let τ := Real.exp (-(u + 3))
  let D := max 1 ((2 * K * C + Fcap) / τ)
  have hτ : 0 < τ := Real.exp_pos _
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hep : 1 ≤ Real.exp p := Real.one_le_exp hp
  have hnum : τ / Real.exp p ^ 2 ≤ 1 :=
    (div_le_iff₀ (sq_pos_of_pos (Real.exp_pos p))).mpr (by nlinarith)
  have hKC : K * C ≤ Real.exp p * Real.exp p := mul_le_mul hKp hCp hC (Real.exp_nonneg p)
  have hbound : D ≤ 3 * Real.exp (2 * p + u + 3) := by
    apply max_le
    · have he := Real.one_le_exp (show 0 ≤ 2 * p + u + 3 by positivity)
      linarith
    · calc
        _ ≤ (3 * (Real.exp p * Real.exp p)) / τ := by
          apply div_le_div_of_nonneg_right _ hτ.le
          nlinarith
        _ = 3 * Real.exp (2 * p + u + 3) := by
          dsimp only [τ]
          rw [show 2 * p + u + 3 = p + p + (u + 3) by ring]
          simp only [Real.exp_add, Real.exp_neg, div_eq_mul_inv, inv_inv]
          ring
  refine ⟨div_pos (div_pos hτ (sq_pos_of_pos (Real.exp_pos p))) hD,
    (div_le_iff₀ hD).mpr (by nlinarith [le_max_left 1 ((2 * K * C + Fcap) / τ)]), ?_⟩
  change _ ≤ (τ / Real.exp p ^ 2) / D
  calc
    _ ≤ Real.exp (-(2 * u + 4 * p + 6)) / 3 := by
      rw [show -(2 * u + 4 * p + 8) = -(2 * u + 4 * p + 6) - 2 by ring, Real.exp_sub]
      exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num)
        (by linarith [Real.add_one_le_exp (2 : ℝ)])
    _ = (τ / Real.exp p ^ 2) / (3 * Real.exp (2 * p + u + 3)) := by
      dsimp only [τ]
      rw [show -(2 * u + 4 * p + 6) = -(u + 3) - (p + p) - (2 * p + u + 3) by ring,
        Real.exp_sub, Real.exp_sub, Real.exp_add]
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hD hbound

theorem forecastAugmentedUnitThreshold_source_precision {u p K C Fcap : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p) (hFp : Fcap ≤ Real.exp p) :
    Real.exp (-(2 * (u + 1) + 4 * p + 7)) ≤
      forecastAugmentedUnitThreshold u p K C Fcap :=
  (Real.exp_le_exp.mpr (by linarith)).trans
    (forecastAugmentedUnitThreshold_bounds hu hp hK hC hKp hCp hFp).2.2

theorem forecastAugmentedUnitThreshold_half_source_precision {u p K C Fcap : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p) (hFp : Fcap ≤ Real.exp p) :
    Real.exp (-(2 * (u + 1) + 4 * p + 7)) ≤
      forecastAugmentedUnitThreshold u p K C Fcap / 2 := by
  calc
    _ = Real.exp (-(2 * u + 4 * p + 8)) / Real.exp 1 := by
      rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-(2 * u + 4 * p + 8)) / 2 :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num)
        (by linarith [Real.add_one_le_exp (1 : ℝ)])
    _ ≤ _ := div_le_div_of_nonneg_right
      (forecastAugmentedUnitThreshold_bounds hu hp hK hC hKp hCp hFp).2.2 (by norm_num)

theorem forecastAugmentedUnitThreshold_atom_gain {u p q K C Fcap M : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p) (hFp : Fcap ≤ Real.exp p)
    (hM : 0 ≤ M) (hMq : M ≤ Real.exp q) :
    Real.exp (-(2 * u + 4 * p + q + 20)) ≤
      forecastAugmentedUnitThreshold u p K C Fcap / (8 * (M + 1)) := by
  have hα := (forecastAugmentedUnitThreshold_bounds hu hp hK hC hKp hCp hFp).2.2
  have hden : 8 * (M + 1) ≤ Real.exp (q + 12) := by
    rw [Real.exp_add]
    have heq := Real.one_le_exp hq
    have he12 : (16 : ℝ) ≤ Real.exp 12 := by
      have h6 := Real.add_one_le_exp (6 : ℝ)
      have h12 : Real.exp (12 : ℝ) = Real.exp 6 * Real.exp 6 := by
        rw [← Real.exp_add]; norm_num
      rw [h12]
      nlinarith
    nlinarith [Real.exp_pos q]
  calc
    _ = Real.exp (-(2 * u + 4 * p + 8)) / Real.exp (q + 12) := by
      rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-(2 * u + 4 * p + 8)) / (8 * (M + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hden
    _ ≤ _ := div_le_div_of_nonneg_right hα (by positivity)

end Erdos3

end

section

namespace Erdos3

theorem forecastAugmented_model_error {u p Q P K Fcap cap tau ε : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hF : 0 ≤ Fcap) (hcap : 0 ≤ cap)
    (hKp : K ≤ Real.exp p) (hFp : Fcap ≤ Real.exp p) (hcapP : cap ≤ Real.exp p)
    (htau : tau ≤ Real.exp (-(u + 3)))
    (hP : u + 2 * p + Q + 32 ≤ P)
    (hε : ε ≤ 6 * positiveProjectionAccuracy P) :
    2 * tau + 2 * (cap + 2 / Real.exp (-Q)) * (K + Fcap) * ε ≤ Real.exp (-u) := by
  have hKP : K + Fcap ≤ Real.exp (p + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos p]
  have hcapP' : cap ≤ Real.exp (p + 1) :=
    hcapP.trans (Real.exp_le_exp.mpr (by linarith))
  have h := allocated_native_approximation_error hu (show 0 ≤ p + 1 by linarith) hQ
    (add_nonneg hK hF) hcap hKP hcapP' htau (by linarith : u + 2 * (p + 1) + Q + 30 ≤ P) hε
  convert h using 1
  ring

theorem forecastAugmented_model_size {u p Q K C Fcap : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hQ : 0 ≤ Q)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hF : 0 ≤ Fcap)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p) (hFp : Fcap ≤ Real.exp p) :
    2 / Real.exp (-Q) ≤ Real.exp (Q + 2) ∧
      1 + 4 * (2 * K * C + Fcap) ^ 2 /
        (Real.exp (-Q) ^ 2 * Real.exp (-(u + 3)) ^ 2) ≤
        Real.exp (2 * Q + 2 * u + 4 * p + 34) := by
  have hKP : K + Fcap ≤ Real.exp (p + 1) := by
    rw [Real.exp_add]
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos p]
  have hCp' : C ≤ Real.exp (p + 1) := hCp.trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨hcoeff, hterms⟩ := allocatedModel_size_bounds hu (show 0 ≤ p + 1 by linarith)
    hQ (add_nonneg hK hF) (by linarith : 0 ≤ C) hKP hCp'
  refine ⟨hcoeff, ?_⟩
  have hL : 2 * K * C + Fcap ≤ (K + Fcap) * (2 * C) := by nlinarith
  have hL0 : 0 ≤ 2 * K * C + Fcap := by positivity
  calc
    _ ≤ 1 + 4 * ((K + Fcap) * (2 * C)) ^ 2 /
        (Real.exp (-Q) ^ 2 * Real.exp (-(u + 3)) ^ 2) := by gcongr
    _ ≤ Real.exp (2 * Q + 2 * u + 4 * (p + 1) + 30) := hterms
    _ = _ := by congr 1; ring

end Erdos3

end

section

namespace Erdos3

theorem forecastAugmented_separate_source_precision {u p pSource K C Fcap : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hSource : 0 ≤ pSource)
    (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hFp : Fcap ≤ Real.exp p) :
    0 ≤ u + 2 * p + 1 ∧
      Real.exp (-(2 * (u + 2 * p + 1) + 4 * pSource + 7)) ≤
        forecastAugmentedUnitThreshold u p K C Fcap / 2 := by
  refine ⟨by positivity, ?_⟩
  apply (Real.exp_le_exp.mpr
    (show -(2 * (u + 2 * p + 1) + 4 * pSource + 7) ≤
      -(2 * (u + 1) + 4 * p + 7) by linarith)).trans
  exact forecastAugmentedUnitThreshold_half_source_precision hu hp hK hC hKp hCp hFp

theorem forecastAugmented_approximation_precision {u p K C Fcap : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hFp : Fcap ≤ Real.exp p) :
    Real.exp (-(2 * u + 4 * p + 12)) ≤
      forecastAugmentedUnitThreshold u p K C Fcap / 8 := by
  have h8 : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 := Real.add_one_le_exp (2 : ℝ)
    have he : Real.exp (4 : ℝ) = Real.exp 2 * Real.exp 2 := by
      rw [← Real.exp_add]; norm_num
    rw [he]
    nlinarith
  calc
    _ = Real.exp (-(2 * u + 4 * p + 8)) / Real.exp 4 := by
      rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-(2 * u + 4 * p + 8)) / 8 :=
      div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) h8
    _ ≤ _ := div_le_div_of_nonneg_right
      (forecastAugmentedUnitThreshold_bounds hu hp hK hC hKp hCp hFp).2.2
      (by norm_num)

theorem forecastAugmented_model_parameters {u p q sourceGain : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsource : 0 ≤ sourceGain) :
    let Q := max sourceGain (2 * u + 4 * p + q + 20)
    let Ptail := u + 2 * p + Q + 32
    0 ≤ Q ∧ 0 ≤ Ptail ∧ sourceGain ≤ Q ∧
      2 * u + 4 * p + q + 20 ≤ Q ∧
      Real.exp (-Q) ≤ Real.exp (-sourceGain) ∧
      u + 2 * p + Q + 32 ≤ Ptail := by
  dsimp only
  have hQ : 0 ≤ max sourceGain (2 * u + 4 * p + q + 20) :=
    hsource.trans (le_max_left _ _)
  exact ⟨hQ, by positivity, le_max_left _ _, le_max_right _ _,
    Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _)), le_rfl⟩

theorem forecastAugmented_model_parameters_bound {u p q sourceGain B : ℝ}
    (hB : 0 ≤ B) (hu : u ≤ B) (hp : p ≤ B) (hq : q ≤ B)
    (hsource : sourceGain ≤ B) :
    let Q := max sourceGain (2 * u + 4 * p + q + 20)
    2 * u + 4 * p + 12 ≤ 6 * B + 12 ∧
      Q ≤ 7 * B + 20 ∧
      u + 2 * p + Q + 32 ≤ 10 * B + 52 ∧
      Q + 2 ≤ 7 * B + 22 ∧
      2 * Q + 2 * u + 4 * p + 34 ≤ 20 * B + 74 := by
  dsimp only
  have hQ : max sourceGain (2 * u + 4 * p + q + 20) ≤ 7 * B + 20 :=
    max_le (by linarith) (by linarith)
  exact ⟨by linarith, hQ, by linarith, by linarith, by linarith⟩

end Erdos3

end

section

namespace Erdos3

theorem fixedCenterForecast_source_threshold
    {u p sourceU sourceModel : ℝ}
    (hsource : u + 2 * p + 1 ≤ sourceU) (hmodel : 0 ≤ sourceModel) :
    Real.exp (-(2 * sourceU + 4 * sourceModel + 7)) ≤
      Real.exp (-(2 * u + 4 * p + 8)) / 2 := by
  calc
    _ ≤ Real.exp (-(2 * u + 4 * p + 9)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (-(2 * u + 4 * p + 8)) / Real.exp 1 := by
      rw [← Real.exp_sub]
      congr 1
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num)
      (by linarith [Real.add_one_le_exp (1 : ℝ)])

theorem fixedCenterForecast_source_threshold_half_le_one
    {u p : ℝ} (hu : 0 ≤ u) (hp : 0 ≤ p) :
    Real.exp (-(2 * u + 4 * p + 8)) / 2 ≤ 1 := by
  have h := Real.exp_le_one_iff.mpr (show -(2 * u + 4 * p + 8) ≤ 0 by linarith)
  linarith

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem exists_normalizedTwist_forecast_approximation
    {Ω T X Forecast : Type*} [Nonempty Forecast] [Fintype Ω] [Fintype T] [Nonempty T]
    [Fintype X] [DecidableEq X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) [∀ i, NeZero (N i)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    {periodCap coverCap : ℝ} {lip : ℝ≥0}
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (μ : FiniteProbabilityWeights Ω)
    (physical : Ω → T → integerBox N)
    (site : Ω → T → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset T)
    (tests : ∀ z, Tests z → T → ℂ)
    (w : X → ℕ) (degree : ℕ) (complexity : ℝ)
    (forecast : Forecast → integerBox N → ℂ)
    {K C forecastCap cap beta tau εtail M : ℝ}
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap) (hcap : 0 < cap)
    (hbeta : 0 < beta) (htau : 0 < tau)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f u, ‖forecast f u‖ ≤ forecastCap)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ u, ‖signal u‖ ≤ 1) →
      (∀ u, u ∉ integerBox N → signal u = 0) →
      (tau / cap ^ 2) / max 1 ((2 * K * C + forecastCap) / tau) ≤
        sampledSliceSeminorm μ site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel w degree complexity
          (fun u : integerBox N => u.val) G) ∧
        beta ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun u => signal u.val)
          (fun u => star (W.eval N poly u.val) * G u)‖)
    (Term : Forecast → Type*) [∀ f, Fintype (Term f)]
    (coefficient : ∀ f, Term f → ℂ) (atom : ∀ f, Term f → integerBox N → ℂ)
    (hexpansionAtoms : ∀ f i, atom f i ∈ twistedNativeSampleFunctions w degree complexity
      (fun u : integerBox N => u.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (u : integerBox N) => W.eval N poly u.val))
    (hM : 0 ≤ M) (hmass : ∀ f, (∑ i, ‖coefficient f i‖) ≤ M)
    (happrox : ∀ f u, ‖forecast f u - ∑ i, coefficient f i * atom f i u‖ ≤
      ((tau / cap ^ 2) / max 1 ((2 * K * C + forecastCap) / tau)) / 8)
    (hforecastGain : beta ≤
      ((tau / cap ^ 2) / max 1 ((2 * K * C + forecastCap) / tau)) / (8 * (M + 1)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N)
      (integerBox_nonempty N)).excessMass (μ.siteLaw physical) C ≤ εtail)
    (input : integerBox N → ℂ) (hinput : ∀ u, ‖input u‖ ≤ cap) :
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (Q : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, Q i ∈ twistedNativeSampleFunctions w degree complexity
        (fun u : integerBox N => u.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
          (u : integerBox N) => W.eval N poly u.val)) ∧
      input = (∑ i, coeff i • Q i) + err ∧
      (∑ i, |coeff i|) ≤ 2 / beta ∧
      sampledSliceSeminorm μ physical slices tests err ≤
        2 * tau + 2 * (cap + 2 / beta) * (K + forecastCap) * εtail ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
        (integerBox_nonempty N)).correlation err (forecast f)‖ ≤
        2 * tau + 2 * (cap + 2 / beta) * (K + forecastCap) * εtail) ∧
      (nterms : ℝ) ≤ 1 + 4 * (2 * K * C + forecastCap) ^ 2 / (beta ^ 2 * tau ^ 2) := by
  let : Nonempty (integerBox N) := (integerBox_nonempty N).to_subtype
  have htwist (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
      (u : integerBox N) : ‖W.eval N poly u.val‖ ≤ 1 := W.norm_eval_le N poly u.val
  have hdetector (g : integerBox N → ℂ) (hg : ∀ u, ‖g u‖ ≤ 1)
      (hlarge : (tau / cap ^ 2) / max 1 ((2 * K * C + forecastCap) / tau) ≤
        sampledSliceSeminorm μ physical slices tests g) :
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel w degree complexity
          (fun u : integerBox N => u.val) G) ∧
        beta ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation g
          (fun u => star (W.eval N poly u.val) * G u)‖ := by
    let ext := finiteSiteExtension (Subtype.val : integerBox N → X → ℤ) g
    let signal := zeroExtendFinset (integerBox N) ext
    have hsignal (u) : ‖signal u‖ ≤ 1 :=
      zeroExtendFinset_norm_le_one (integerBox N) ext
        (fun u _ => finiteSiteExtension_norm_le _ g hg u) u
    have hzero (u) (hu : u ∉ integerBox N) : signal u = 0 := by
      simp only [signal, zeroExtendFinset, ite_eq_right hu]
    have hvalue (u : integerBox N) : signal u.val = g u := by
      simpa only [signal, zeroExtendFinset, ite_eq_left u.property, ext] using
        finiteSiteExtension_apply Subtype.val Subtype.val_injective g u
    have hseminorm := sampledSliceSeminorm_congr_values μ site physical slices tests
      hsize htests signal g (fun z t => by rw [← hphysical z t]; exact hvalue _)
    obtain ⟨W, G, hG, hc⟩ := hdetect signal hsignal hzero
      (hseminorm.symm ▸ hlarge)
    exact ⟨W, G, hG, by simpa only [hvalue] using hc⟩
  have hr (u : integerBox N) : 0 <
      (FiniteProbabilityWeights.uniformFinset (integerBox N)
        (integerBox_nonempty N)).weight u := by
    change 0 < (Fintype.card (integerBox N) : ℝ)⁻¹
    positivity
  apply exists_forecast_augmented_native_model_of_expansions μ physical slices tests
    (FiniteProbabilityWeights.uniformFinset (integerBox N) (integerBox_nonempty N)) hr forecast
    w degree complexity (fun u : integerBox N => u.val)
    (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
      (u : integerBox N) => W.eval N poly u.val)
    htwist hK hC hforecastCap hcap hbeta htau hsize htests hforecast ?_
    Term coefficient atom hexpansionAtoms hM hmass happrox hforecastGain hexcess input hinput
  intro g hg hlarge
  obtain ⟨W, G, hG, hc⟩ := hdetector g hg hlarge
  exact ⟨_, Or.inr ⟨W, G, hG, rfl⟩, hc⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal

theorem exists_normalizedTwist_forecast_model
    {Ω T X Forecast : Type*} [Nonempty Forecast] [Fintype Ω] [Fintype T] [Nonempty T]
    [Fintype X] [DecidableEq X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) [∀ i, NeZero (N i)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    {periodCap coverCap : ℝ} {lip : ℝ≥0}
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (μ : FiniteProbabilityWeights Ω)
    (physical : Ω → T → integerBox N)
    (site : Ω → T → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset T)
    (tests : ∀ z, Tests z → T → ℂ)
    (w : X → ℕ) (degree : ℕ) (complexity : ℝ)
    (forecast : Forecast → integerBox N → ℂ)
    {u p Q P q K C forecastCap εtail M : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hQ : 0 ≤ Q) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hforecastCapP : forecastCap ≤ Real.exp p)
    (hQlarge : 2 * u + 4 * p + q + 20 ≤ Q)
    (hP : u + 2 * p + Q + 32 ≤ P)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f u, ‖forecast f u‖ ≤ forecastCap)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ u, ‖signal u‖ ≤ 1) →
      (∀ u, u ∉ integerBox N → signal u = 0) →
      forecastAugmentedUnitThreshold u p K C forecastCap ≤
        sampledSliceSeminorm μ site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel w degree complexity
          (fun u : integerBox N => u.val) G) ∧
        Real.exp (-Q) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun u => signal u.val)
          (fun u => star (W.eval N poly u.val) * G u)‖)
    (Term : Forecast → Type*) [∀ f, Fintype (Term f)]
    (coefficient : ∀ f, Term f → ℂ) (atom : ∀ f, Term f → integerBox N → ℂ)
    (hexpansionAtoms : ∀ f i, atom f i ∈ twistedNativeSampleFunctions w degree complexity
      (fun u : integerBox N => u.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (u : integerBox N) => W.eval N poly u.val))
    (hM : 0 ≤ M) (hMq : M ≤ Real.exp q) (hmass : ∀ f, (∑ i, ‖coefficient f i‖) ≤ M)
    (happrox : ∀ f v, ‖forecast f v - ∑ i, coefficient f i * atom f i v‖ ≤
      (forecastAugmentedUnitThreshold u p K C forecastCap) / 8)
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N)
      (integerBox_nonempty N)).excessMass (μ.siteLaw physical) C ≤ εtail)
    (htail : εtail ≤ 6 * positiveProjectionAccuracy P)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions w degree complexity
        (fun u : integerBox N => u.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
          (u : integerBox N) => W.eval N poly u.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Q + 2) ∧
      sampledSliceSeminorm μ physical slices tests err ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
        (integerBox_nonempty N)).correlation err (forecast f)‖ ≤
        Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Q + 2 * u + 4 * p + 34) := by
  have hgain : Real.exp (-Q) ≤
      forecastAugmentedUnitThreshold u p K C forecastCap / (8 * (M + 1)) :=
    (Real.exp_le_exp.mpr (neg_le_neg hQlarge)).trans
      (forecastAugmentedUnitThreshold_atom_gain hu hp hq hK (zero_le_one.trans hC)
        hKp hCp hforecastCapP hM hMq)
  obtain ⟨nterms, hn, models, coeff, err, hmodels, heq, hcoeff, herr, hforecasts, hterms⟩ :=
    exists_normalizedTwist_forecast_approximation N poly μ physical site hphysical slices tests
      w degree complexity forecast hK hC hforecastCap (Real.exp_pos p)
      (Real.exp_pos (-Q)) (Real.exp_pos (-(u + 3))) hsize htests hforecast
      hdetect Term coefficient atom hexpansionAtoms hM hmass happrox hgain hexcess input hinput
  have herror := forecastAugmented_model_error hu hp hQ hK hforecastCap (Real.exp_nonneg p)
    hKp hforecastCapP le_rfl (le_refl (Real.exp (-(u + 3)))) hP htail
  have hbudget := forecastAugmented_model_size hu hp hQ hK hC hforecastCap
    hKp hCp hforecastCapP
  exact ⟨nterms, hn, models, coeff, err, hmodels, heq, hcoeff.trans hbudget.1,
    herr.trans herror, fun f => (hforecasts f).trans herror, hterms.trans hbudget.2⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_averaged_normalizedTwist_forecast_joint_model
    {Center Ω T X Forecast : Type*} [MeasurableSpace Center] [Nonempty Forecast] [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype T] [Nonempty T]
    [Fintype X] [DecidableEq X]
    {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (N : X → ℕ) [∀ i, NeZero (N i)]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    {periodCap coverCap : ℝ} {lip : ℝ≥0}
    {Tests : Ω → Type*} [∀ z, Nonempty (Tests z)]
    (μ : Measure Center) [IsProbabilityMeasure μ]
    (law : Center → FiniteProbabilityWeights Ω)
    (hweight : ∀ z, Measurable (fun center => (law center).weight z))
    (physical : Ω → T → integerBox N)
    (site : Ω → T → X → ℤ)
    (hphysical : ∀ z t, (physical z t).val = site z t)
    (slices : ∀ z, Tests z → Finset T)
    (tests : ∀ z, Tests z → T → ℂ)
    (w : X → ℕ) (degree : ℕ) (complexity : ℝ)
    (forecast : Forecast → integerBox N → ℂ)
    {u p Q P q K C forecastCap εtail M : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hQ : 0 ≤ Q) (hq : 0 ≤ q)
    (hK : 0 ≤ K) (hC : 1 ≤ C) (hforecastCap : 0 ≤ forecastCap)
    (hKp : K ≤ Real.exp p) (hCp : C ≤ Real.exp p)
    (hforecastCapP : forecastCap ≤ Real.exp p)
    (hQlarge : 2 * u + 4 * p + q + 20 ≤ Q)
    (hP : u + 2 * p + Q + 32 ≤ P)
    (hslices : ∀ z j, (slices z j).Nonempty)
    (hsize : ∀ z j, (Fintype.card T : ℝ) / (slices z j).card ≤ K)
    (htests : ∀ z j t, ‖tests z j t‖ ≤ 1)
    (hforecast : ∀ f u, ‖forecast f u‖ ≤ forecastCap)
    (hdetect : ∀ signal : (X → ℤ) → ℂ,
      (∀ u, ‖signal u‖ ≤ 1) →
      (∀ u, u ∉ integerBox N → signal u = 0) →
      forecastAugmentedUnitThreshold u p K C forecastCap ≤
        sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) site slices tests signal →
      ∃ (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (G : integerBox N → ℂ),
        Nonempty (NativeSampleModel w degree complexity
          (fun u : integerBox N => u.val) G) ∧
        Real.exp (-Q) ≤ ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
          (integerBox_nonempty N)).correlation (fun u => signal u.val)
          (fun u => star (W.eval N poly u.val) * G u)‖)
    (Term : Forecast → Type*) [∀ f, Fintype (Term f)]
    (coefficient : ∀ f, Term f → ℂ) (atom : ∀ f, Term f → integerBox N → ℂ)
    (hexpansionAtoms : ∀ f i, atom f i ∈ twistedNativeSampleFunctions w degree complexity
      (fun u : integerBox N => u.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
        (u : integerBox N) => W.eval N poly u.val))
    (hM : 0 ≤ M) (hMq : M ≤ Real.exp q) (hmass : ∀ f, (∑ i, ‖coefficient f i‖) ≤ M)
    (happrox : ∀ f v, ‖forecast f v - ∑ i, coefficient f i * atom f i v‖ ≤
      (forecastAugmentedUnitThreshold u p K C forecastCap) / 8)
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N)
      (integerBox_nonempty N)).excessMass ((centeredFiniteMarginal μ law hweight).siteLaw physical) C ≤ εtail)
    (htail : εtail ≤ 6 * positiveProjectionAccuracy P)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions w degree complexity
        (fun u : integerBox N => u.val)
        (fun (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap lip)
          (u : integerBox N) => W.eval N poly u.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Q + 2) ∧
      sampledSliceSeminorm (centeredFiniteMarginal μ law hweight) physical slices tests err ≤
        Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N)
        (integerBox_nonempty N)).correlation err (forecast f)‖ ≤
        Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Q + 2 * u + 4 * p + 34) ∧
      ∀ errLocal : Center × Ω → ℂ, Measurable errLocal →
        (∀ center z, ∃ j, errLocal (center, z) =
          𝔼 t ∈ slices z j, err (physical z t) * tests z j t) →
        Integrable errLocal (centeredFiniteProbabilityMeasure μ law) ∧
          (∫ y, ‖errLocal y‖ ∂centeredFiniteProbabilityMeasure μ law) ≤ Real.exp (-u) := by
  obtain ⟨nterms, hn, models, coeff, err, hmodels, heq, hcoeff, herr, hforecasts, hterms⟩ :=
    exists_normalizedTwist_forecast_model N poly (centeredFiniteMarginal μ law hweight)
      physical site hphysical slices tests w degree complexity forecast hu hp hQ hq
      hK hC hforecastCap hKp hCp hforecastCapP hQlarge hP hsize htests hforecast
      hdetect Term coefficient atom hexpansionAtoms hM hMq hmass happrox hexcess htail input hinput
  refine ⟨nterms, hn, models, coeff, err, hmodels, heq, hcoeff, herr, hforecasts, hterms, ?_⟩
  intro errLocal hmeas hselected
  obtain ⟨hintegrable, hbound⟩ := integral_selected_slice_residual_le μ law hweight
    physical slices tests hslices hsize htests err errLocal hmeas hselected
  exact ⟨hintegrable, hbound.trans herr⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ActualResidueSpatialFreezing
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_correlated_residue_progression_box {I : Type*} [Fintype I]
    [DecidableEq I] (N : I → ℕ) (q : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hq : 0 < q) (hqexp : (q : ℝ) ≤ Real.exp p)
    (hN : ∀ i, Real.exp (3 * p + 16) ≤ (N i : ℝ)) (f : (I → ℕ) → ℂ) :
    ∃ start length : I → ℕ,
      (∀ i, 0 < length i) ∧
      (∀ i, (N i : ℝ) * Real.exp (-(3 * p + 16)) ≤ length i) ∧
      (∀ i (j : Fin (length i)), start i + q * j.val < N i) ∧
      (∀ i (j : Fin (length i)), (start i + q * j.val) % q = start i % q) ∧
      (∀ i (j : Fin (length i)),
        |((start i + q * j.val : ℕ) : ℝ) / N i - (start i : ℝ) / N i| ≤
          Real.exp (-(2 * p)) / 4) ∧
      (∀ i (j k : Fin (length i)),
        |((start i + q * j.val : ℕ) : ℝ) / N i -
          ((start i + q * k.val : ℕ) : ℝ) / N i| ≤ Real.exp (-(2 * p)) / 4) ∧
      ‖𝔼 x : (∀ i, Fin (N i)), f (fun i => (x i).val)‖ ≤
        ‖𝔼 j : (∀ i, Fin (length i)), f (fun i => start i + q * (j i).val)‖ := by
  classical
  let H : I → ℕ := fun i => exponentialProgressionScale (N i) q p
  have hscale (i : I) := exponentialProgressionScale_bounds (N i) q p hp hq hqexp (hN i)
  let P : ∀ i, FiniteProgressionPartition (N i) := fun i =>
    FiniteProgressionPartition.comparableResidueProgressions (N i) q (H i) hq
      (hscale i).1 (hscale i).2.1
  have hstep (i : I) (a : (P i).Label) : (P i).step a = q :=
    FiniteProgressionPartition.comparableResidueProgressions_step _ _ _ _ _ _ _
  have hlength (i : I) (a : (P i).Label) :
      H i ≤ (P i).length a ∧ (P i).length a < 2 * H i :=
    FiniteProgressionPartition.comparableResidueProgressions_length_bounds _ _ _ _ _ _ _
  have hNpos (i : I) : 0 < N i := by
    have : (0 : ℝ) < N i := (Real.exp_pos _).trans_le (hN i)
    exact_mod_cast this
  obtain ⟨a, hpositive, hmean⟩ :=
    BoxProgressionPartition.exists_positive_box_norm_mean_le P hNpos f
  refine ⟨fun i => (P i).start (a i), fun i => (P i).length (a i), hpositive,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hscale i).2.2.1.trans (by exact_mod_cast (hlength i (a i)).1)
  · intro i j
    simpa only [hstep] using (P i).point_lt (a i) j.isLt
  · intro i j
    exact Nat.add_mul_mod_self_left _ _ _
  · intro i j
    simpa only [FiniteProgressionPartition.point_val, hstep] using
      (P i).normalized_point_sub_start_le_of_bound (a i) (hstep i (a i))
        (hlength i (a i)).2 (hNpos i) (hscale i).2.2.2 j
  · intro i j k
    simpa only [FiniteProgressionPartition.point_val, hstep] using
      (P i).normalized_point_sub_point_le_of_bound (a i) (hstep i (a i))
        (hlength i (a i)).2 (hNpos i) (hscale i).2.2.2 j k
  · simpa only [hstep] using hmean

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_correlated_integer_residue_box {I : Type*} [Fintype I]
    [DecidableEq I] (N : I → ℕ) (q : ℕ) (p : ℝ)
    (hp : 0 ≤ p) (hq : 0 < q) (hqexp : (q : ℝ) ≤ Real.exp p)
    (hN : ∀ i, Real.exp (3 * p + 16) ≤ (N i : ℝ)) (f : (I → ℤ) → ℂ) :
    ∃ start length : I → ℕ,
      (∀ i, 0 < length i) ∧
      (∀ i, (N i : ℝ) * Real.exp (-(3 * p + 16)) ≤ length i) ∧
      (∀ i, (N i : ℝ) ≤ Real.exp (3 * p + 16) * q * length i) ∧
      (∀ v ∈ integerBox length,
        (fun i => (start i : ℤ) + (q : ℤ) * v i) ∈ integerBox N) ∧
      (∀ v ∈ integerBox length, ∀ i,
        ((start i : ℤ) + (q : ℤ) * v i) % q = (start i : ℤ) % q) ∧
      (∀ v ∈ integerBox length, ∀ i,
        |((start i : ℝ) + (q : ℝ) * v i) / N i - (start i : ℝ) / N i| ≤
          Real.exp (-(2 * p)) / 4) ∧
      (∀ v ∈ integerBox length, ∀ w ∈ integerBox length, ∀ i,
        |((start i : ℝ) + (q : ℝ) * v i) / N i -
          ((start i : ℝ) + (q : ℝ) * w i) / N i| ≤ Real.exp (-(2 * p)) / 4) ∧
      ‖𝔼 u ∈ integerBox N, f u‖ ≤
        ‖𝔼 v ∈ integerBox length, f (fun i => (start i : ℤ) + (q : ℤ) * v i)‖ := by
  obtain ⟨start, length, hpos, hlength, hinside, _, hdiam, hpair, hmean⟩ :=
    exists_correlated_residue_progression_box N q p hp hq hqexp hN
      (fun u => f (fun i => (u i : ℤ)))
  have hrepr (v : I → ℤ) (hv : v ∈ integerBox length) :
      ∃ j : ∀ i, Fin (length i), ∀ i, ((j i).val : ℤ) = v i := by
    have hb := (mem_integerBox length v).mp hv
    refine ⟨fun i => ⟨(v i).toNat, by have := hb i; omega⟩, ?_⟩
    exact fun i => Int.toNat_of_nonneg (hb i).1
  refine ⟨start, length, hpos, hlength, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hbase : (N i : ℝ) ≤ (length i : ℝ) * Real.exp (3 * p + 16) := by
      apply (div_le_iff₀ (Real.exp_pos _)).mp
      simpa only [Real.exp_neg, div_eq_mul_inv] using hlength i
    have hqone : (1 : ℝ) ≤ q := by exact_mod_cast hq
    calc
      (N i : ℝ) ≤ Real.exp (3 * p + 16) * length i := by simpa only [mul_comm] using hbase
      _ ≤ Real.exp (3 * p + 16) * q * length i := by
        gcongr
        exact le_mul_of_one_le_right (Real.exp_pos _).le hqone
  · intro v hv
    obtain ⟨j, hj⟩ := hrepr v hv
    rw [mem_integerBox]
    intro i
    rw [← hj i]
    constructor
    · positivity
    · exact_mod_cast hinside i (j i)
  · intro v _ i
    exact Int.add_mul_emod_self_left _ _ _
  · intro v hv i
    obtain ⟨j, hj⟩ := hrepr v hv
    have hjR : ((j i).val : ℝ) = v i := by exact_mod_cast hj i
    simpa only [Nat.cast_add, Nat.cast_mul, hjR] using hdiam i (j i)
  · intro v hv w hw i
    obtain ⟨j, hj⟩ := hrepr v hv
    obtain ⟨k, hk⟩ := hrepr w hw
    have hjR : ((j i).val : ℝ) = v i := by exact_mod_cast hj i
    have hkR : ((k i).val : ℝ) = w i := by exact_mod_cast hk i
    simpa only [Nat.cast_add, Nat.cast_mul, hjR, hkR] using hpair i (j i) (k i)
  · rw [integerBox_expect_eq_fin, integerBox_expect_eq_fin]
    simpa only [Nat.cast_add, Nat.cast_mul] using hmean

end Erdos3

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open scoped NNReal BigOperators

variable {X : Type*} [Fintype X] {m : ℕ} {J : Fin m → Type*}
  [∀ j, Fintype (J j)] {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem eval_affine_sub_frozenTorus
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (r v : X → ℤ) (p : ℝ) (hL : (L : ℝ) ≤ Real.exp p)
    (hspatial : ∀ i,
      |((r i + W.modulus * v i : ℤ) : ℝ) / N i - (r i : ℝ) / N i| ≤
        Real.exp (-(2 * p)) / 4) :
    ‖W.eval N poly (fun i => r i + W.modulus * v i) -
      W.frozenTorus (fun i => (r i : ZMod W.modulus))
        (fun i => (r i : ℝ) / N i)
        (physicalGridFactorInput W.cover poly
          (fun i => ((r i + W.modulus * v i : ℤ) : ℝ)))‖ ≤
      Real.exp (-p) / 4 := by
  have hresidue : (fun i => ((r i + W.modulus * v i : ℤ) : ZMod W.modulus)) =
      (fun i => (r i : ZMod W.modulus)) := by
    funext i
    simp
  have hdist : dist
      (fun i => ((r i + W.modulus * v i : ℤ) : ℝ) / N i)
      (fun i => (r i : ℝ) / N i) ≤ Real.exp (-(2 * p)) / 4 :=
    (dist_pi_le_iff (by positivity)).mpr (fun i => by
      simpa only [Real.dist_eq] using hspatial i)
  have herr := W.eval_sub_frozenSpatialEval N (fun i => (r i : ℝ) / N i) poly
    (fun i => r i + W.modulus * v i)
  simp only [frozenSpatialEval, hresidue] at herr
  refine herr.trans ?_
  calc
    (L : ℝ) * dist _ _ ≤ Real.exp p * (Real.exp (-(2 * p)) / 4) :=
      mul_le_mul hL hdist dist_nonneg (Real.exp_nonneg _)
    _ = Real.exp (-p) / 4 := by rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.NormalizedTwistLocalizedFourierSelection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem torus_integer_character_real_phase {J : Type*} [Fintype J]
    (a : J → ℤ) (x : J → ℝ) :
    (∏ j, CircleFourier.character (a j • (x j : UnitAddCircle))) =
      (Real.fourierChar (∑ j, (a j : ℝ) * x j) : ℂ) := by
  rw [← CircleFourier.character_fintype_sum]
  have he : (∑ j, a j • (x j : UnitAddCircle)) =
      ((∑ j, (a j : ℝ) * x j : ℝ) : UnitAddCircle) := by
    simp only [← AddCircle.coe_zsmul, zsmul_eq_mul]
    exact (map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun j => (a j : ℝ) * x j) Finset.univ).symm
  rw [he, CircleFourier.character_coe_exp, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

namespace VectorPolynomial

open MvPolynomial

variable {X : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

noncomputable def normalizedTwistFrequencyPolynomial (cover : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) :
    MvPolynomial X ℝ :=
  C (1 / (cover : ℝ)) * ∑ j, integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j)

theorem normalizedTwistFrequencyPolynomial_eval (cover : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℝ) :
    MvPolynomial.eval u (normalizedTwistFrequencyPolynomial cover a poly) =
      ∑ i : Σ j, J j, (a i : ℝ) * (eval u (poly i.1) i.2 / cover) := by
  simp only [normalizedTwistFrequencyPolynomial, map_mul, eval_C, map_sum,
    integerRowPolynomial_eval, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem normalizedTwistFrequencyPolynomial_degree (cover : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) :
    (normalizedTwistFrequencyPolynomial cover a poly).totalDegree ≤ m := by
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro j _
  exact (integerRowPolynomial_totalDegree_le _ (hpoly j)).trans (by omega)

theorem physicalGrid_character_eq_polynomial_phase (cover : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℝ) :
    (∏ i, CircleFourier.character (a i • physicalGridFactorInput cover poly u i)) =
      (Real.fourierChar (MvPolynomial.eval u
        (normalizedTwistFrequencyPolynomial cover a poly)) : ℂ) := by
  rw [normalizedTwistFrequencyPolynomial_eval]
  exact torus_integer_character_real_phase a _

namespace NormalizedPolynomialTwist

variable [Fintype X] {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem exists_frozen_ambient_fourier
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (residue : X → ZMod W.modulus) (center : X → ℝ)
    {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p)
    (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hL : (L : ℝ) ≤ Real.exp p) (hδp : δ⁻¹ ≤ Real.exp p) :
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → (Σ j, J j) → ℤ) (coeff : F → ℂ),
      (Fintype.card F : ℝ) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      (∀ a j, |(frequency a j : ℝ)| ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
      (∑ a, ‖coeff a‖) ≤ Real.exp (2 * p * (2 * p + 2) ^ 4) ∧
      ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℝ),
        ‖W.frozenTorus residue center (physicalGridFactorInput W.cover poly u) -
          ∑ a, coeff a * (Real.fourierChar (MvPolynomial.eval u
            (normalizedTwistFrequencyPolynomial W.cover (frequency a) poly)) : ℂ)‖ ≤ δ := by
  obtain ⟨F, inst, freq, coeff, hcard, hfreq, hmass, herr⟩ :=
    exists_ambient_torus_fourier_approximation (W.frozenTorus residue center) L 1
      (W.frozenTorus_lipschitz residue center) (W.norm_frozenTorus_le residue center)
      hδ hp hdim hL hδp
  let := inst
  refine ⟨F, inst, freq, coeff, hcard, hfreq, ?_, ?_⟩
  · simpa only [NNReal.coe_one, mul_one] using hmass
  · intro poly u
    simpa only [physicalGrid_character_eq_polynomial_phase] using
      herr (physicalGridFactorInput W.cover poly u)

end NormalizedPolynomialTwist
end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open scoped BigOperators NNReal

variable {X Ω : Type*} [Fintype X] [Fintype Ω]
  {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
  {periodCap coverCap : ℝ} {L : ℝ≥0}

theorem norm_correlation_star_eq_product (μ : FiniteProbabilityWeights Ω)
    (signal test : Ω → ℂ) :
    ‖μ.correlation (fun x => star (signal x)) test‖ =
      ‖μ.complexMean (fun x => signal x * test x)‖ := by
  have he : μ.correlation (fun x => star (signal x)) test =
      star (μ.complexMean (fun x => signal x * test x)) := by
    unfold FiniteProbabilityWeights.correlation FiniteProbabilityWeights.complexMean
    rw [star_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [he, norm_star]

theorem exists_correlating_frequency
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (μ : FiniteProbabilityWeights Ω) (u : Ω → X → ℤ)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (signal : Ω → ℂ) (residue : X → ZMod W.modulus) (center : X → ℝ)
    (radius ε δ p : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hp : 0 ≤ p)
    (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hL : (L : ℝ) ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p)
    (hcell : ∀ x, 0 < μ.weight x →
      (fun i => (u x i : ZMod W.modulus)) = residue ∧
        dist (fun i => (u x i : ℝ) / N i) center ≤ radius)
    (hsignal : ∀ x, 0 < μ.weight x → ‖signal x‖ ≤ 1)
    (herror : (L : ℝ) * radius + ε ≤ δ / 2)
    (hcorr : δ ≤ ‖μ.correlation signal (fun x => W.eval N poly (u x))‖) :
    ∃ a : (Σ j, J j) → ℤ,
      (∀ j, |(a j : ℝ)| ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
      δ / (2 * Real.exp (2 * p * (2 * p + 2) ^ 4)) ≤
        ‖μ.correlation signal (fun x =>
          (Real.fourierChar (MvPolynomial.eval (fun i => (u x i : ℝ))
            (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ))‖ := by
  classical
  obtain ⟨F, inst, freq, coeff, _hcard, hfreq, hmass, herr⟩ :=
    W.exists_frozen_ambient_fourier residue center hε hp hdim hL hεp
  let := inst
  let atom : F → Ω → ℂ := fun a x =>
    Real.fourierChar (MvPolynomial.eval (fun i => (u x i : ℝ))
      (normalizedTwistFrequencyPolynomial W.cover (freq a) poly))
  let approx : Ω → ℂ := fun x => ∑ a, coeff a * atom a x
  have happrox (x : Ω) (hx : μ.weight x ≠ 0) :
      ‖W.eval N poly (u x) - approx x‖ ≤ (L : ℝ) * radius + ε := by
    have hxpos := lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx)
    obtain ⟨hres, hdist⟩ := hcell x hxpos
    have hfreeze : W.frozenSpatialEval center poly (u x) =
        W.frozenTorus residue center
          (physicalGridFactorInput W.cover poly (fun i => (u x i : ℝ))) := by
      simp only [frozenSpatialEval, hres]
    have he := herr poly (fun i => (u x i : ℝ))
    calc
      _ ≤ ‖W.eval N poly (u x) - W.frozenSpatialEval center poly (u x)‖ +
          ‖W.frozenSpatialEval center poly (u x) - approx x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (L : ℝ) * radius + ε := add_le_add
        ((W.eval_sub_frozenSpatialEval N center poly (u x)).trans
          (mul_le_mul_of_nonneg_left hdist L.coe_nonneg))
        (by rw [hfreeze]; exact he)
  have hmean : ‖μ.correlation signal (fun x => W.eval N poly (u x)) -
      μ.correlation signal approx‖ ≤ (L : ℝ) * radius + ε := by
    rw [μ.correlation_eq_complexMean, μ.correlation_eq_complexMean]
    apply (μ.norm_complexMean_sub_le _ _ (fun _ => (L : ℝ) * radius + ε) ?_).trans_eq
      (μ.mean_const _)
    intro x hx
    rw [← mul_sub, ← star_sub, norm_mul, norm_star]
    calc
      _ ≤ 1 * ‖W.eval N poly (u x) - approx x‖ :=
        mul_le_mul_of_nonneg_right
          (hsignal x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx))) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact happrox x hx
  have hexpand : μ.correlation signal approx =
      ∑ a, star (coeff a) * μ.correlation signal (atom a) := by
    simp only [FiniteProbabilityWeights.correlation_eq_complexMean, approx, star_sum, star_mul]
    simpa only [mul_comm] using μ.complexMean_weighted_expansion signal
      (fun a => star (coeff a)) (fun a x => star (atom a x))
  have hlarge : δ / 2 ≤ ‖∑ a, star (coeff a) * μ.correlation signal (atom a)‖ := by
    have htriangle := norm_le_norm_add_norm_sub (μ.correlation signal approx)
      (μ.correlation signal (fun x => W.eval N poly (u x)))
    rw [norm_sub_rev] at htriangle
    rw [← hexpand]
    linarith
  obtain ⟨a, ha⟩ := exists_large_weighted_term (fun a => star (coeff a))
    (fun a => μ.correlation signal (atom a)) (by positivity : 0 < δ / 2)
    (Real.exp_pos _) (by simpa only [norm_star] using hmass) hlarge
  refine ⟨freq a, hfreq a, ?_⟩
  simpa only [div_div, atom] using ha

theorem exists_correlating_frequency_product
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
    (μ : FiniteProbabilityWeights Ω) (u : Ω → X → ℤ)
    (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (signal : Ω → ℂ) (residue : X → ZMod W.modulus) (center : X → ℝ)
    (radius ε δ p : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hp : 0 ≤ p)
    (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ p)
    (hL : (L : ℝ) ≤ Real.exp p) (hεp : ε⁻¹ ≤ Real.exp p)
    (hcell : ∀ x, 0 < μ.weight x →
      (fun i => (u x i : ZMod W.modulus)) = residue ∧
        dist (fun i => (u x i : ℝ) / N i) center ≤ radius)
    (hsignal : ∀ x, 0 < μ.weight x → ‖signal x‖ ≤ 1)
    (herror : (L : ℝ) * radius + ε ≤ δ / 2)
    (hcorr : δ ≤ ‖μ.complexMean (fun x => W.eval N poly (u x) * signal x)‖) :
    ∃ a : (Σ j, J j) → ℤ,
      (∀ j, |(a j : ℝ)| ≤ Real.exp ((2 * p + 2) ^ 4)) ∧
      δ / (2 * Real.exp (2 * p * (2 * p + 2) ^ 4)) ≤
        ‖μ.complexMean (fun x =>
          (Real.fourierChar (MvPolynomial.eval (fun i => (u x i : ℝ))
            (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) * signal x)‖ := by
  obtain ⟨a, ha, hc⟩ := W.exists_correlating_frequency μ u N poly
    (fun x => star (signal x)) residue center radius ε δ p hε hδ hp hdim hL hεp hcell
    (fun x hx => by simpa only [norm_star] using hsignal x hx) herror (by
      rw [norm_correlation_star_eq_product]
      simpa only [mul_comm] using hcorr)
  refine ⟨a, ha, ?_⟩
  rw [norm_correlation_star_eq_product] at hc
  simpa only [mul_comm] using hc

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3.VectorPolynomial

open MvPolynomial
open scoped BigOperators

variable {X : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem integerRowPolynomial_constant_of_annihilates {I K : Type*} [Fintype K]
    (W : Submodule ℝ (K → ℝ)) (a : K → ℤ) (p : VectorPolynomial I ℝ (K → ℝ))
    (hp : ∀ α, α ≠ 0 → coefficients p α ∈ W)
    (ha : W ≤ LinearMap.ker (integerRowLinear a)) :
    integerRowPolynomial a p = C ((integerRowPolynomial a p).coeff 0) := by
  classical
  ext α
  by_cases hα : α = 0
  · subst α
    simp
  · have hz : integerRowLinear a (coefficients p α) = 0 := ha (hp α hα)
    rw [integerRowPolynomial_coeff, ← integerRowLinear_apply, hz, coeff_C]
    simp only [Ne.symm hα, ite_false]

noncomputable def taggedScalarLowPolynomial (d : ℕ) (F : Fin m → MvPolynomial X ℝ) :
    MvPolynomial X ℝ := ∑ j, if j.val + 1 ≤ d then F j else 0

noncomputable def taggedScalarHighConstant (d : ℕ) (F : Fin m → MvPolynomial X ℝ) : ℝ :=
  ∑ j, if d < j.val + 1 then (F j).coeff 0 else 0

theorem taggedScalar_sum_eq_low_add_constant (d : ℕ) (F : Fin m → MvPolynomial X ℝ)
    (hhigh : ∀ j, d < j.val + 1 → F j = C ((F j).coeff 0)) :
    (∑ j, F j) = taggedScalarLowPolynomial d F + C (taggedScalarHighConstant d F) := by
  classical
  unfold taggedScalarLowPolynomial taggedScalarHighConstant
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val + 1 ≤ d
  · simp only [hj, Nat.not_lt.mpr hj, ite_true, ite_false, map_zero, add_zero]
  · have hj' : d < j.val + 1 := Nat.lt_of_not_ge hj
    simp only [hj, hj', ite_false, ite_true, zero_add]
    exact hhigh j hj'

theorem taggedScalarLowPolynomial_degree (d : ℕ) (F : Fin m → MvPolynomial X ℝ)
    (hdegree : ∀ j, (F j).totalDegree ≤ j.val + 1) :
    (taggedScalarLowPolynomial d F).totalDegree ≤ d := by
  classical
  apply totalDegree_finsetSum_le
  intro j _
  split_ifs with hj
  · exact (hdegree j).trans hj
  · simp only [totalDegree_zero, Nat.zero_le]

theorem taggedScalar_sum_degree (h : Fin m) (F : Fin m → MvPolynomial X ℝ)
    (hdegree : ∀ j, (F j).totalDegree ≤ j.val + 1)
    (hhigh : ∀ j, h < j → F j = C ((F j).coeff 0)) :
    (∑ j, F j).totalDegree ≤ h.val + 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  by_cases hj : j ≤ h
  · exact (hdegree j).trans (Nat.add_le_add_right hj 1)
  · rw [hhigh j (lt_of_not_ge hj), totalDegree_C]
    omega

theorem taggedScalar_sum_top (h : Fin m) (F : Fin m → MvPolynomial X ℝ)
    (hdegree : ∀ j, (F j).totalDegree ≤ j.val + 1)
    (hhigh : ∀ j, h < j → F j = C ((F j).coeff 0)) :
    homogeneousComponent (h.val + 1) (∑ j, F j) =
      homogeneousComponent (h.val + 1) (F h) := by
  classical
  rw [map_sum]
  apply Finset.sum_eq_single h
  · intro j _ hj
    apply homogeneousComponent_eq_zero
    by_cases hjh : j < h
    · exact (hdegree j).trans_lt (Nat.add_lt_add_right hjh 1)
    · have hlt : h < j := lt_of_le_of_ne (le_of_not_gt hjh) (Ne.symm hj)
      rw [hhigh j hlt, totalDegree_C]
      omega
  · simp

theorem highest_nonannihilating_tag (d : ℕ)
    (W : ∀ j, Submodule ℝ (J j → ℝ)) (a : (Σ j, J j) → ℤ) :
    (∀ j : Fin m, d < j.val + 1 →
      W j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩))) ∨
    ∃ h : Fin m, d < h.val + 1 ∧
      (∃ w ∈ W h, integerRowLinear (fun i => a ⟨h, i⟩) w ≠ 0) ∧
      ∀ j : Fin m, h < j → W j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩)) := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (fun j => d < j.val + 1 ∧
    ¬ W j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩)))
  by_cases hs : S.Nonempty
  · let h := S.max' hs
    have hh : h ∈ S := Finset.max'_mem S hs
    have hh' := (Finset.mem_filter.mp hh).2
    refine Or.inr ⟨h, hh'.1, ?_, ?_⟩
    · by_contra! hn
      apply hh'.2
      intro w hw
      exact hn w hw
    · intro j hj
      by_contra hn
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hh'.1.trans (Nat.add_lt_add_right hj 1), hn⟩⟩
      exact (not_le_of_gt hj) (Finset.le_max' S j hjS)
  · refine Or.inl ?_
    intro j hj
    by_contra hn
    exact hs ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hn⟩⟩

def truncateTaggedFrequency (d : ℕ) (a : (Σ j, J j) → ℤ) : (Σ j, J j) → ℤ :=
  fun i => if i.1.val + 1 ≤ d then a i else 0

theorem integerRowPolynomial_truncateTaggedFrequency (d : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (j : Fin m) :
    integerRowPolynomial (fun i => truncateTaggedFrequency d a ⟨j, i⟩) (poly j) =
      if j.val + 1 ≤ d then integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j) else 0 := by
  classical
  by_cases hj : j.val + 1 ≤ d
  · simp only [truncateTaggedFrequency, hj, ite_true]
  · simp only [truncateTaggedFrequency, hj, ite_false]
    ext α
    simp only [integerRowPolynomial_coeff, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem normalizedTwistFrequencyPolynomial_truncate (cover d : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) :
    normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly =
      C (1 / (cover : ℝ)) * taggedScalarLowPolynomial d
        (fun j => integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j)) := by
  simp only [normalizedTwistFrequencyPolynomial, integerRowPolynomial_truncateTaggedFrequency,
    taggedScalarLowPolynomial]

noncomputable def normalizedTwistHighFrequencyConstant (cover d : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) : ℝ :=
  (1 / (cover : ℝ)) * taggedScalarHighConstant d
    (fun j => integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j))

theorem normalizedTwistFrequencyPolynomial_low_degree (cover d : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) :
    (normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly).totalDegree ≤ d := by
  rw [normalizedTwistFrequencyPolynomial_truncate]
  apply (totalDegree_mul _ _).trans
  simp only [totalDegree_C, zero_add]
  exact taggedScalarLowPolynomial_degree d _
    (fun j => integerRowPolynomial_totalDegree_le _ (hpoly j))

theorem normalizedTwistFrequencyPolynomial_low_add_constant (cover d : ℕ)
    (W : ∀ j, Submodule ℝ (J j → ℝ)) (a : (Σ j, J j) → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ W j)
    (hann : ∀ j, d < j.val + 1 →
      W j ≤ LinearMap.ker (integerRowLinear (fun i => a ⟨j, i⟩))) :
    normalizedTwistFrequencyPolynomial cover a poly =
      normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly +
        C (normalizedTwistHighFrequencyConstant cover d a poly) := by
  rw [normalizedTwistFrequencyPolynomial_truncate]
  unfold normalizedTwistFrequencyPolynomial normalizedTwistHighFrequencyConstant
  rw [taggedScalar_sum_eq_low_add_constant d _ (fun j hj =>
    integerRowPolynomial_constant_of_annihilates (W j) _ _ (hcoeff j) (hann j hj)),
    mul_add, ← map_mul]

theorem normalizedTwistFrequencyPolynomial_highest_layer (cover d : ℕ)
    (W : ∀ j, Submodule ℝ (J j → ℝ)) (a : (Σ j, J j) → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ W j) :
    (normalizedTwistFrequencyPolynomial cover a poly =
        normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly +
          C (normalizedTwistHighFrequencyConstant cover d a poly) ∧
      (normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly).totalDegree ≤ d) ∨
    ∃ h : Fin m, d < h.val + 1 ∧
      (∃ w ∈ W h, integerRowLinear (fun i => a ⟨h, i⟩) w ≠ 0) ∧
      (∀ j : Fin m, h < j →
        integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j) =
          C ((integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j)).coeff 0)) ∧
      (normalizedTwistFrequencyPolynomial cover a poly).totalDegree ≤ h.val + 1 ∧
      homogeneousComponent (h.val + 1) (normalizedTwistFrequencyPolynomial cover a poly) =
        C (1 / (cover : ℝ)) * homogeneousComponent (h.val + 1)
          (integerRowPolynomial (fun i => a ⟨h, i⟩) (poly h)) := by
  rcases highest_nonannihilating_tag d W a with hann | ⟨h, hd, hw, hhigher⟩
  · exact Or.inl ⟨normalizedTwistFrequencyPolynomial_low_add_constant cover d W a poly hcoeff hann,
      normalizedTwistFrequencyPolynomial_low_degree cover d a poly hpoly⟩
  · have hhigh (j : Fin m) (hj : h < j) :
        integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j) =
          C ((integerRowPolynomial (fun i => a ⟨j, i⟩) (poly j)).coeff 0) :=
      integerRowPolynomial_constant_of_annihilates (W j) _ _ (hcoeff j) (hhigher j hj)
    have hdegree (j : Fin m) := integerRowPolynomial_totalDegree_le
      (fun i => a ⟨j, i⟩) (hpoly j)
    refine Or.inr ⟨h, hd, hw, hhigh, ?_, ?_⟩
    · apply (totalDegree_mul _ _).trans
      simp only [totalDegree_C, zero_add]
      exact taggedScalar_sum_degree h _ hdegree hhigh
    · rw [normalizedTwistFrequencyPolynomial, homogeneousComponent_C_mul,
        taggedScalar_sum_top h _ hdegree hhigh]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open scoped NNReal

theorem exists_correlating_frequency_early :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X Ω : Type*} [Fintype X] [Fintype Ω]
      {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
      {periodCap coverCap : ℝ} {L : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
      (μ : FiniteProbabilityWeights Ω) (u : Ω → X → ℤ)
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (signal : Ω → ℂ) (residue : X → ZMod W.modulus) (center : X → ℝ)
      (p : ℝ), 0 ≤ p → (Fintype.card (Σ j, J j) : ℝ) ≤ p →
      (L : ℝ) ≤ Real.exp p →
      (∀ x, 0 < μ.weight x →
        (fun i => (u x i : ZMod W.modulus)) = residue ∧
          dist (fun i => (u x i : ℝ) / N i) center ≤ Real.exp (-2 * p) / 4) →
      (∀ x, 0 < μ.weight x → ‖signal x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖μ.correlation signal (fun x => W.eval N poly (u x))‖ →
      ∃ a : (Σ j, J j) → ℤ,
        (∀ j, |(a j : ℝ)| ≤ Real.exp ((p + C) ^ C)) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖μ.correlation signal (fun x =>
          (Real.fourierChar (MvPolynomial.eval (fun i => (u x i : ℝ))
            (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ))‖ := by
  let Q : Polynomial ℕ := Polynomial.X + 4 +
    (2 * (Polynomial.X + 4) + 1) * (2 * (Polynomial.X + 4) + 2) ^ 4
  obtain ⟨C, hC, hQ⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro X Ω _ _ m J _ periodCap coverCap L W μ u N poly signal residue center p hp hdim hL
    hcell hsignal hcorr
  let q := p + 4
  let A := 2 * q * (2 * q + 2) ^ 4
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hfour : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hε : 0 < Real.exp (-p) / 4 := by positivity
  have hεp : (Real.exp (-p) / 4)⁻¹ ≤ Real.exp q := by
    rw [inv_div, Real.exp_neg, div_inv_eq_mul]
    change 4 * Real.exp p ≤ Real.exp (p + 4)
    rw [Real.exp_add]
    nlinarith [Real.exp_pos p]
  have herr : (L : ℝ) * (Real.exp (-2 * p) / 4) + Real.exp (-p) / 4 ≤
      Real.exp (-p) / 2 := by
    calc
      _ ≤ Real.exp p * (Real.exp (-2 * p) / 4) + Real.exp (-p) / 4 := by
        gcongr
      _ = _ := by
        have he : Real.exp p * Real.exp (-2 * p) = Real.exp (-p) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [← mul_div_assoc, he]
        ring
  obtain ⟨a, ha, hscore⟩ := W.exists_correlating_frequency μ u N poly signal residue center
    (Real.exp (-2 * p) / 4) (Real.exp (-p) / 4) (Real.exp (-p)) q hε (Real.exp_pos _)
    hq (hdim.trans hpq) (hL.trans (Real.exp_le_exp.mpr hpq)) hεp hcell hsignal herr hcorr
  have hbudget : p + 4 + (2 * q + 1) * (2 * q + 2) ^ 4 ≤ (p + C) ^ C := by
    simpa [Q, q, Polynomial.eval₂_pow] using hQ p hp
  have hfreq : (2 * q + 2) ^ 4 ≤ (p + C) ^ C := by
    apply le_trans _ hbudget
    nlinarith [pow_nonneg (show 0 ≤ 2 * q + 2 by linarith) 4]
  have hcost : p + A + 4 ≤ (p + C) ^ C := by
    dsimp [A]
    nlinarith [pow_nonneg (show 0 ≤ 2 * q + 2 by linarith) 4]
  refine ⟨a, fun j => (ha j).trans (Real.exp_le_exp.mpr hfreq), ?_⟩
  apply le_trans (Real.exp_le_exp.mpr (neg_le_neg hcost))
  apply le_trans ?_ hscore
  change Real.exp (-(p + A + 4)) ≤ Real.exp (-p) / (2 * Real.exp A)
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.exp A)).mpr
  have he : Real.exp (-(p + A + 4)) * (2 * Real.exp A) =
      2 * Real.exp (-p) / Real.exp 4 := by
    rw [mul_comm (2 : ℝ), ← mul_assoc, ← Real.exp_add]
    have hx : -(p + A + 4) + A = -p - 4 := by ring
    rw [hx, Real.exp_sub]
    ring
  rw [he]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  nlinarith [Real.exp_pos (-p)]

theorem exists_correlating_frequency_product_early :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X Ω : Type*} [Fintype X] [Fintype Ω]
      {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
      {periodCap coverCap : ℝ} {L : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
      (μ : FiniteProbabilityWeights Ω) (u : Ω → X → ℤ)
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (signal : Ω → ℂ) (residue : X → ZMod W.modulus) (center : X → ℝ)
      (p : ℝ), 0 ≤ p → (Fintype.card (Σ j, J j) : ℝ) ≤ p →
      (L : ℝ) ≤ Real.exp p →
      (∀ x, 0 < μ.weight x →
        (fun i => (u x i : ZMod W.modulus)) = residue ∧
          dist (fun i => (u x i : ℝ) / N i) center ≤ Real.exp (-2 * p) / 4) →
      (∀ x, 0 < μ.weight x → ‖signal x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖μ.complexMean (fun x => W.eval N poly (u x) * signal x)‖ →
      ∃ a : (Σ j, J j) → ℤ,
        (∀ j, |(a j : ℝ)| ≤ Real.exp ((p + C) ^ C)) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖μ.complexMean (fun x =>
          (Real.fourierChar (MvPolynomial.eval (fun i => (u x i : ℝ))
            (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) * signal x)‖ := by
  obtain ⟨C, hC, h⟩ := exists_correlating_frequency_early
  refine ⟨C, hC, ?_⟩
  intro X Ω _ _ m J _ periodCap coverCap L W μ u N poly signal residue center p hp hdim hL
    hcell hsignal hcorr
  obtain ⟨a, ha, hc⟩ := h W μ u N poly (fun x => star (signal x)) residue center p hp
    hdim hL hcell (fun x hx => by simpa only [norm_star] using hsignal x hx) (by
      rw [norm_correlation_star_eq_product]
      simpa only [mul_comm] using hcorr)
  refine ⟨a, ha, ?_⟩
  rw [norm_correlation_star_eq_product] at hc
  simpa only [mul_comm] using hc

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

section

namespace Erdos3

namespace VectorPolynomial

open MvPolynomial

variable {X : Type*} {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]

theorem normalizedTwistFrequencyPolynomial_top_not_approximation
    (cover : ℕ) (hcover : 0 < cover) (h : Fin m)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (W : Submodule ℝ (J h → ℝ)) (T : X → ℝ) (R S : ℝ)
    (hT : ∀ i, 0 < T i) (hcost : (cover : ℝ) * S ≤ R)
    (hrank : HasLayerSamplingRank (h.val + 1) T R W (poly h))
    (ha : ∀ i, |(a ⟨h, i⟩ : ℝ)| ≤ R)
    (hw : ∃ w ∈ W, integerRowLinear (fun i => a ⟨h, i⟩) w ≠ 0)
    (htop : homogeneousComponent (h.val + 1)
        (normalizedTwistFrequencyPolynomial cover a poly) =
      C (1 / (cover : ℝ)) * homogeneousComponent (h.val + 1)
        (integerRowPolynomial (fun i => a ⟨h, i⟩) (poly h))) :
    ¬ PolynomialRationalApproximation T S (homogeneousComponent (h.val + 1)
      (normalizedTwistFrequencyPolynomial cover a poly)) := by
  intro happ
  obtain ⟨w, hw, hwa⟩ := hw
  have hwan : ∑ i, (a ⟨h, i⟩ : ℝ) * w i ≠ 0 := by
    simpa only [integerRowLinear_apply] using hwa
  apply hrank (fun i => a ⟨h, i⟩) ha ⟨⟨w, hw⟩, hwan⟩
  have hscaled := (happ.nat_smul cover hcover).mono hcost hT
  rw [htop] at hscaled
  have hcancel (P : MvPolynomial X ℝ) :
      (cover : ℝ) • (C (1 / (cover : ℝ)) * P) = P := by
    rw [smul_eq_C_mul, ← mul_assoc, ← map_mul]
    rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hcover.ne'), map_one, one_mul]
  rwa [hcancel] at hscaled

theorem normalizedTwistFrequencyPolynomial_rank_dichotomy
    (cover : ℕ) (hcover : 0 < cover) (d : ℕ)
    (W : ∀ j, Submodule ℝ (J j → ℝ))
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (T : X → ℝ) (R S : ℝ) (hT : ∀ i, 0 < T i)
    (hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ W j)
    (hrank : ∀ j, d < j.val + 1 → HasLayerSamplingRank (j.val + 1) T R (W j) (poly j))
    (ha : ∀ i, |(a i : ℝ)| ≤ R) (hcost : (cover : ℝ) * S ≤ R) :
    (normalizedTwistFrequencyPolynomial cover a poly =
        normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly +
          C (normalizedTwistHighFrequencyConstant cover d a poly) ∧
      (normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly).totalDegree ≤ d) ∨
    ∃ h : Fin m, d < h.val + 1 ∧
      (normalizedTwistFrequencyPolynomial cover a poly).totalDegree ≤ h.val + 1 ∧
      ¬ PolynomialRationalApproximation T S (homogeneousComponent (h.val + 1)
        (normalizedTwistFrequencyPolynomial cover a poly)) := by
  rcases normalizedTwistFrequencyPolynomial_highest_layer cover d W a poly hpoly hcoeff with
    hlow | ⟨h, hd, hw, _, hdegree, htop⟩
  · exact Or.inl hlow
  · exact Or.inr ⟨h, hd, hdegree,
      normalizedTwistFrequencyPolynomial_top_not_approximation cover hcover h a poly (W h)
        T R S hT hcost (hrank h hd) (fun i => ha ⟨h, i⟩) hw htop⟩

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial.NormalizedPolynomialTwist

open scoped NNReal BigOperators

theorem exists_localized_correlating_frequency :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {X : Type*} [Fintype X] [DecidableEq X]
      {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
      {periodCap coverCap : ℝ} {L : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)
      (N : X → ℕ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (signal : (X → ℤ) → ℂ) (p : ℝ),
      0 ≤ p → (Fintype.card (Σ j, J j) : ℝ) ≤ p →
      (W.modulus : ℝ) ≤ Real.exp p → (L : ℝ) ≤ Real.exp p →
      (∀ i, Real.exp (3 * p + 16) ≤ (N i : ℝ)) →
      (∀ u ∈ integerBox N, ‖signal u‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ integerBox N, W.eval N poly u * signal u‖ →
      ∃ (start length : X → ℕ) (a : (Σ j, J j) → ℤ),
        (∀ i, 0 < length i) ∧
        (∀ i, (N i : ℝ) * Real.exp (-(3 * p + 16)) ≤ length i) ∧
        (∀ i, (N i : ℝ) ≤ Real.exp (3 * p + 16) * W.modulus * length i) ∧
        (∀ v ∈ integerBox length,
          (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i) ∈ integerBox N) ∧
        (∀ j, |(a j : ℝ)| ≤ Real.exp ((p + C) ^ C)) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 v ∈ integerBox length,
          (Real.fourierChar (MvPolynomial.eval
            (fun i => (start i : ℝ) + (W.modulus : ℝ) * v i)
            (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) *
          signal (fun i => (start i : ℤ) + (W.modulus : ℤ) * v i)‖ := by
  obtain ⟨C, hC, hfourier⟩ := exists_correlating_frequency_product_early
  refine ⟨C, hC, ?_⟩
  intro X _ _ m J _ periodCap coverCap L W N poly signal p hp hdim hmod hL hN hsignal hcorr
  obtain ⟨start, length, hpos, hlength, hcomparison, hinside, _, hspatial, _, hselected⟩ :=
    exists_correlated_integer_residue_box N W.modulus p hp W.modulus_pos hmod hN
      (fun u => W.eval N poly u * signal u)
  have hnonempty : (integerBox length).Nonempty := by
    refine ⟨0, (mem_integerBox length 0).mpr ?_⟩
    intro i
    simp only [Pi.zero_apply]
    exact ⟨le_rfl, by exact_mod_cast hpos i⟩
  let μ := FiniteProbabilityWeights.uniformFinset (integerBox length) hnonempty
  let u : ↥(integerBox length) → X → ℤ :=
    fun v i => (start i : ℤ) + (W.modulus : ℤ) * v.val i
  have hcell (v : ↥(integerBox length)) (_ : 0 < μ.weight v) :
      (fun i => (u v i : ZMod W.modulus)) = (fun i => (start i : ZMod W.modulus)) ∧
        dist (fun i => (u v i : ℝ) / N i) (fun i => (start i : ℝ) / N i) ≤
          Real.exp (-2 * p) / 4 := by
    constructor
    · funext i
      simp [u]
    · apply (dist_pi_le_iff (by positivity)).mpr
      intro i
      simpa only [u, Real.dist_eq, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        neg_mul] using hspatial v.val v.property i
  have hselected' : Real.exp (-p) ≤ ‖μ.complexMean
      (fun v => W.eval N poly (u v) * signal (u v))‖ := by
    dsimp only [μ, u]
    rw [FiniteProbabilityWeights.uniformFinset_complexMean _ _
      (fun v : X → ℤ => W.eval N poly (fun i => (start i : ℤ) + W.modulus * v i) *
        signal (fun i => (start i : ℤ) + W.modulus * v i))]
    exact hcorr.trans hselected
  obtain ⟨a, ha, hc⟩ := hfourier W μ u N poly (fun v => signal (u v))
    (fun i => (start i : ZMod W.modulus)) (fun i => (start i : ℝ) / N i) p hp hdim hL
    hcell (fun v _ => hsignal _ (hinside v.val v.property)) hselected'
  refine ⟨start, length, a, hpos, hlength, hcomparison, hinside, ha, ?_⟩
  dsimp only [μ, u] at hc
  rw [FiniteProbabilityWeights.uniformFinset_complexMean _ _
    (fun v : X → ℤ => (Real.fourierChar (MvPolynomial.eval
      (fun i => (((start i : ℤ) + W.modulus * v i : ℤ) : ℝ))
      (normalizedTwistFrequencyPolynomial W.cover a poly)) : ℂ) *
      signal (fun i => (start i : ℤ) + W.modulus * v i))] at hc
  simpa only [u, Int.cast_add, Int.cast_mul, Int.cast_natCast] using hc

end Erdos3.VectorPolynomial.NormalizedPolynomialTwist

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.LowTaggedPolynomialCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MvPolynomial
open scoped BigOperators

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]

abbrev LowTaggedIndex (d : ℕ) := {i : Σ j, J j // i.1.val + 1 ≤ d}

noncomputable def lowTaggedIndex (d : ℕ) (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    Σ j, J j := ((Fintype.equivFin (LowTaggedIndex J d)).symm i).val

theorem lowTaggedIndex_property (d : ℕ) (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    (lowTaggedIndex J d i).1.val + 1 ≤ d :=
  ((Fintype.equivFin (LowTaggedIndex J d)).symm i).property

noncomputable def lowTaggedWeight (d : ℕ) : Fin (Fintype.card (LowTaggedIndex J d)) → ℕ :=
  fun i => (lowTaggedIndex J d i).1.val + 1

theorem lowTaggedWeight_pos (d : ℕ) (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    0 < lowTaggedWeight J d i := Nat.succ_pos _

theorem lowTaggedWeight_le (d : ℕ) (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    lowTaggedWeight J d i ≤ d := lowTaggedIndex_property J d i

theorem lowTaggedIndex_card_le (d : ℕ) :
    Fintype.card (LowTaggedIndex J d) ≤ Fintype.card (Σ j, J j) :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective

theorem lowTagged_sum (d : ℕ) {V : Type*} [AddCommMonoid V] (f : (Σ j, J j) → V) :
    (∑ i : Σ j, J j, if i.1.val + 1 ≤ d then f i else 0) =
      ∑ i : Fin (Fintype.card (LowTaggedIndex J d)), f (lowTaggedIndex J d i) := by
  classical
  calc
    _ = ∑ i : LowTaggedIndex J d, f i.val := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (by simp) f
    _ = _ := Fintype.sum_equiv (Fintype.equivFin (LowTaggedIndex J d)) _ _
      (fun i => by simp only [lowTaggedIndex, Equiv.symm_apply_apply])

variable {X : Type*}

noncomputable def lowTaggedPolynomial (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (i : Fin (Fintype.card (LowTaggedIndex J d))) : MvPolynomial X ℝ :=
  coordinate (LinearMap.proj (lowTaggedIndex J d i).2 :
    (J (lowTaggedIndex J d i).1 → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom
    (poly (lowTaggedIndex J d i).1)

theorem lowTaggedPolynomial_coeff (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (i : Fin (Fintype.card (LowTaggedIndex J d))) (α : X →₀ ℕ) :
    (lowTaggedPolynomial J d poly i).coeff α =
      coefficients (poly (lowTaggedIndex J d i).1) α (lowTaggedIndex J d i).2 := by
  rw [lowTaggedPolynomial, coeff_coordinate]
  rfl

theorem lowTaggedPolynomial_eval (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (i : Fin (Fintype.card (LowTaggedIndex J d))) (u : X → ℝ) :
    MvPolynomial.eval u (lowTaggedPolynomial J d poly i) =
      eval u (poly (lowTaggedIndex J d i).1) (lowTaggedIndex J d i).2 := by
  rw [lowTaggedPolynomial, ← coordinate_eval₂]
  have he : eval₂ u (poly (lowTaggedIndex J d i).1) =
      eval u (poly (lowTaggedIndex J d i).1) := by
    simpa using (eval₂_algebraMap (S := ℝ) u (poly (lowTaggedIndex J d i).1))
  rw [he]
  rfl

theorem lowTaggedPolynomial_degree (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    (lowTaggedPolynomial J d poly i).totalDegree ≤ lowTaggedWeight J d i := by
  have hw : (lowTaggedPolynomial J d poly i).weightedTotalDegree (1 : X → ℕ) ≤
      lowTaggedWeight J d i := by
    apply (scalar_weightedDegree_le_iff _ _ _).mpr
    intro α hα
    rw [lowTaggedPolynomial_coeff, hpoly _ α hα]
    rfl
  simpa only [MvPolynomial.weightedTotalDegree_one] using hw

noncomputable def lowTaggedFrequency (d : ℕ) (a : (Σ j, J j) → ℤ) :
    Fin (Fintype.card (LowTaggedIndex J d)) → ℤ :=
  fun i => a (lowTaggedIndex J d i)

theorem lowTaggedFrequency_bound (d : ℕ) (a : (Σ j, J j) → ℤ) (B : ℝ)
    (ha : ∀ i, |(a i : ℝ)| ≤ B) :
    ∀ i, |(lowTaggedFrequency J d a i : ℝ)| ≤ B := fun i => ha (lowTaggedIndex J d i)

theorem normalizedTwistFrequencyPolynomial_low_eval (cover d : ℕ)
    (a : (Σ j, J j) → ℤ) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (u : X → ℝ) :
    MvPolynomial.eval u
        (normalizedTwistFrequencyPolynomial cover (truncateTaggedFrequency d a) poly) =
      (∑ i : Fin (Fintype.card (LowTaggedIndex J d)),
        (lowTaggedFrequency J d a i : ℝ) *
          MvPolynomial.eval u (lowTaggedPolynomial J d poly i)) / (cover : ℝ) := by
  classical
  rw [normalizedTwistFrequencyPolynomial_eval]
  calc
    _ = (∑ i : Σ j, J j, if i.1.val + 1 ≤ d then
        (a i : ℝ) * eval u (poly i.1) i.2 else 0) / (cover : ℝ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i.1.val + 1 ≤ d <;>
        simp only [truncateTaggedFrequency, hi, ite_true, ite_false,
          Int.cast_zero, zero_mul, zero_div, mul_div_assoc]
    _ = _ := by
      rw [lowTagged_sum]
      simp only [lowTaggedFrequency, lowTaggedPolynomial_eval]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LowTaggedCoordinateRestriction
noncomputable section
namespace OAI

section

namespace Erdos3
open Module
open scoped BigOperators

variable {B R : Type*} [Fintype B] [Field R]

theorem pi_basisGradeProjection_apply (w : B → ℕ) (h : ℕ) (x : B → R) (i : B) :
    basisGradeProjection (Pi.basisFun R B) w h x i = if w i = h then x i else 0 := by
  simpa only [Pi.basisFun_repr] using
    basisGradeProjection_repr (Pi.basisFun R B) w h x i

theorem sum_positive_coordinate_grades
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (x : B → R) :
    (∑ h : Fin d, basisGradeProjection (Pi.basisFun R B) w (h.val + 1) x) = x := by
  classical
  funext i
  rw [Finset.sum_apply]
  simp_rw [pi_basisGradeProjection_apply]
  let hi : Fin d := ⟨w i - 1, by have := hw i; have := hwd i; omega⟩
  have he (h : Fin d) : w i = h.val + 1 ↔ h = hi := by
    dsimp only [hi]
    have := hw i
    constructor
    · intro hh
      apply Fin.ext
      change h.val = w i - 1
      omega
    · intro hh
      subst h
      change w i = (w i - 1) + 1
      omega
  simp_rw [he]
  simp

noncomputable def coordinateWeightLayer (w : B → ℕ) (K : Submodule R (B → R))
    (h : ℕ) : Submodule R (B → R) :=
  K.map (basisGradeProjection (Pi.basisFun R B) w h)

theorem coordinateWeightLayer_le (w : B → ℕ) (K : Submodule R (B → R))
    (hK : BasisGradedSubmodule (Pi.basisFun R B) w K) (h : ℕ) :
    coordinateWeightLayer w K h ≤ K := by
  rintro y ⟨x, hx, rfl⟩
  exact hK h x hx

theorem iSup_coordinateWeightLayer_eq
    (w : B → ℕ) (d : ℕ) (hw : ∀ i, 0 < w i) (hwd : ∀ i, w i ≤ d)
    (K : Submodule R (B → R)) (hK : BasisGradedSubmodule (Pi.basisFun R B) w K) :
    (⨆ h : Fin d, coordinateWeightLayer w K (h.val + 1)) = K := by
  apply le_antisymm
  · exact iSup_le fun h => coordinateWeightLayer_le w K hK (h.val + 1)
  · intro x hx
    rw [← sum_positive_coordinate_grades w d hw hwd x]
    apply Submodule.sum_mem
    intro h _
    exact (le_iSup (fun h : Fin d => coordinateWeightLayer w K (h.val + 1)) h)
      ⟨x, hx, rfl⟩

theorem coordinateWeightLayer_span {J : Type*}
    (w : B → ℕ) (g : J → B → R) (h : ℕ) :
    coordinateWeightLayer w (Submodule.span R (Set.range g)) h =
      Submodule.span R (Set.range (fun j i => if w i = h then g j i else 0)) := by
  rw [coordinateWeightLayer, Submodule.map_span, ← Set.range_comp]
  apply congrArg (Submodule.span R)
  congr 1
  funext j i
  exact pi_basisGradeProjection_apply w h (g j) i

theorem le_coordinateWeightLayer_of_supported
    (w : B → ℕ) (K W : Submodule R (B → R)) (h : ℕ) (hWK : W ≤ K)
    (hsupport : ∀ x ∈ W, ∀ i, w i ≠ h → x i = 0) :
    W ≤ coordinateWeightLayer w K h := by
  intro x hx
  refine ⟨x, hWK hx, ?_⟩
  funext i
  rw [pi_basisGradeProjection_apply]
  by_cases hi : w i = h
  · simp only [ite_eq_left hi]
  · simp only [ite_eq_right hi, hsupport x hx i hi]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]

noncomputable def lowTaggedSlot (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d)
    (k : J j) : Fin (Fintype.card (LowTaggedIndex J d)) :=
  Fintype.equivFin (LowTaggedIndex J d) ⟨⟨j, k⟩, hj⟩

@[simp] theorem lowTaggedIndex_slot (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d)
    (k : J j) : lowTaggedIndex J d (lowTaggedSlot J d j hj k) = ⟨j, k⟩ := by
  simp [lowTaggedIndex, lowTaggedSlot]

theorem lowTaggedSlot_injective (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d) :
    Function.Injective (lowTaggedSlot J d j hj) := by
  intro k l h
  have he := congrArg (lowTaggedIndex J d) h
  simpa using he

theorem lowTaggedSlot_eq_of_tag (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d)
    (i : Fin (Fintype.card (LowTaggedIndex J d)))
    (hi : (lowTaggedIndex J d i).1 = j) :
    ∃ k : J j, lowTaggedSlot J d j hj k = i := by
  let q := (Fintype.equivFin (LowTaggedIndex J d)).symm i
  have hq : q.val.1 = j := hi
  have hqi : Fintype.equivFin (LowTaggedIndex J d) q = i :=
    (Fintype.equivFin (LowTaggedIndex J d)).apply_symm_apply i
  obtain ⟨⟨j', k⟩, h⟩ := q
  dsimp at hq
  subst j'
  exact ⟨k, hqi⟩

noncomputable def lowTaggedEmbedding (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d) :
    (J j → ℝ) →ₗ[ℝ] (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) := by
  classical
  exact ∑ k : J j,
    (LinearMap.single ℝ (fun _ : Fin (Fintype.card (LowTaggedIndex J d)) => ℝ)
      (lowTaggedSlot J d j hj k)).comp (LinearMap.proj k)

theorem lowTaggedEmbedding_apply (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d)
    (v : J j → ℝ) (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    lowTaggedEmbedding J d j hj v i =
      ∑ k : J j, (Pi.single (lowTaggedSlot J d j hj k) (v k) :
        Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) i := by
  classical
  simp [lowTaggedEmbedding, LinearMap.sum_apply, Finset.sum_apply]

@[simp] theorem lowTaggedEmbedding_apply_slot (d : ℕ) (j : Fin m)
    (hj : j.val + 1 ≤ d) (v : J j → ℝ) (k : J j) :
    lowTaggedEmbedding J d j hj v (lowTaggedSlot J d j hj k) = v k := by
  classical
  rw [lowTaggedEmbedding_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    exact Pi.single_eq_of_ne (fun he => hl
      ((lowTaggedSlot_injective J d j hj) he.symm)) _
  · simp

theorem lowTaggedEmbedding_injective (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d) :
    Function.Injective (lowTaggedEmbedding J d j hj) := by
  intro v w h
  funext k
  have hk := congrFun h (lowTaggedSlot J d j hj k)
  simpa only [lowTaggedEmbedding_apply_slot] using hk

theorem lowTaggedEmbedding_apply_of_ne (d : ℕ) (j : Fin m)
    (hj : j.val + 1 ≤ d) (v : J j → ℝ)
    (i : Fin (Fintype.card (LowTaggedIndex J d)))
    (hi : (lowTaggedIndex J d i).1 ≠ j) :
    lowTaggedEmbedding J d j hj v i = 0 := by
  classical
  rw [lowTaggedEmbedding_apply]
  apply Finset.sum_eq_zero
  intro k _
  apply Pi.single_eq_of_ne
  intro he
  apply hi
  rw [he, lowTaggedIndex_slot]

theorem lowTaggedEmbedding_pairing (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d)
    (a : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) (v : J j → ℝ) :
    (∑ i, a i * lowTaggedEmbedding J d j hj v i) =
      ∑ k : J j, a (lowTaggedSlot J d j hj k) * v k := by
  classical
  simp only [lowTaggedEmbedding, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.single_apply, LinearMap.proj_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp [Pi.single_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]

noncomputable def lowTaggedRestriction (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d) :
    (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) →ₗ[ℝ] (J j → ℝ) :=
  LinearMap.pi fun k => LinearMap.proj (lowTaggedSlot J d j hj k)

@[simp] theorem lowTaggedRestriction_apply (d : ℕ) (j : Fin m)
    (hj : j.val + 1 ≤ d) (z : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (k : J j) :
    lowTaggedRestriction J d j hj z k = z (lowTaggedSlot J d j hj k) := rfl

@[simp] theorem lowTaggedRestriction_embedding (d : ℕ) (j : Fin m)
    (hj : j.val + 1 ≤ d) (v : J j → ℝ) :
    lowTaggedRestriction J d j hj (lowTaggedEmbedding J d j hj v) = v := by
  funext k
  exact lowTaggedEmbedding_apply_slot J d j hj v k

theorem lowTaggedEmbedding_restriction (d : ℕ) (j : Fin m)
    (hj : j.val + 1 ≤ d) (z : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) :
    lowTaggedEmbedding J d j hj (lowTaggedRestriction J d j hj z) =
      basisGradeProjection (Pi.basisFun ℝ _) (lowTaggedWeight J d) (j.val + 1) z := by
  classical
  funext i
  rw [pi_basisGradeProjection_apply]
  by_cases hi : (lowTaggedIndex J d i).1 = j
  · obtain ⟨k, rfl⟩ := lowTaggedSlot_eq_of_tag J d j hj i hi
    simp [lowTaggedWeight]
  · have hw : lowTaggedWeight J d i ≠ j.val + 1 := by
      intro hw
      apply hi
      apply Fin.ext
      exact Nat.add_right_cancel hw
    rw [lowTaggedEmbedding_apply_of_ne J d j hj _ i hi, ite_eq_right hw]

theorem lowTagged_comap_eq_map (d : ℕ) (j : Fin m) (hj : j.val + 1 ≤ d)
    (K : Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℝ _) (lowTaggedWeight J d) K) :
    K.comap (lowTaggedEmbedding J d j hj) = K.map (lowTaggedRestriction J d j hj) := by
  apply le_antisymm
  · intro v hv
    exact ⟨lowTaggedEmbedding J d j hj v, hv,
      lowTaggedRestriction_embedding J d j hj v⟩
  · rintro v ⟨z, hz, rfl⟩
    change lowTaggedEmbedding J d j hj (lowTaggedRestriction J d j hj z) ∈ K
    rw [lowTaggedEmbedding_restriction]
    exact hK (j.val + 1) z hz

theorem lowTagged_comap_span_eq {A : Type*} (d : ℕ) (j : Fin m)
    (hj : j.val + 1 ≤ d)
    (g : A → Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (hg : BasisGradedSubmodule (Pi.basisFun ℝ _) (lowTaggedWeight J d)
      (Submodule.span ℝ (Set.range g))) :
    (Submodule.span ℝ (Set.range g)).comap (lowTaggedEmbedding J d j hj) =
      Submodule.span ℝ (Set.range (fun a k => g a (lowTaggedSlot J d j hj k))) := by
  rw [lowTagged_comap_eq_map J d j hj _ hg, Submodule.map_span, ← Set.range_comp]
  rfl

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.LowTaggedSamplingRank
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MvPolynomial
open scoped BigOperators

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]

noncomputable def lowTaggedRetained (d : ℕ)
    (W : ∀ j, Submodule ℝ (J j → ℝ)) (h : Fin d) :
    Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) :=
  if hm : h.val < m then
    (W ⟨h.val, hm⟩).map (lowTaggedEmbedding J d ⟨h.val, hm⟩ (by exact Nat.succ_le_of_lt h.isLt))
  else ⊥

variable {X : Type*}

noncomputable def lowTaggedTopPolynomial (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) :
    VectorPolynomial X ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) :=
  ofCoordinates (R := ℝ) (Pi.basisFun ℝ _)
    (fun i => homogeneousComponent (lowTaggedWeight J d i) (lowTaggedPolynomial J d poly i))

theorem lowTaggedTopPolynomial_coeff_apply (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (α : X →₀ ℕ) (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    coefficients (lowTaggedTopPolynomial J d poly) α i =
      if α.degree = lowTaggedWeight J d i then
        coefficients (poly (lowTaggedIndex J d i).1) α (lowTaggedIndex J d i).2 else 0 := by
  rw [lowTaggedTopPolynomial, coefficients_ofCoordinates_pi_apply,
    coeff_homogeneousComponent, lowTaggedPolynomial_coeff]

theorem lowTaggedTopPolynomial_coeff_of_degree (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (j : Fin m) (hj : j.val + 1 ≤ d) (α : X →₀ ℕ)
    (hα : α.degree = j.val + 1) :
    coefficients (lowTaggedTopPolynomial J d poly) α =
      lowTaggedEmbedding J d j hj (coefficients (poly j) α) := by
  classical
  funext i
  rw [lowTaggedTopPolynomial_coeff_apply]
  by_cases hi : (lowTaggedIndex J d i).1 = j
  · obtain ⟨k, hk⟩ := lowTaggedSlot_eq_of_tag J d j hj i hi
    subst i
    rw [lowTaggedEmbedding_apply_slot]
    simp only [lowTaggedWeight, lowTaggedIndex_slot, hα, ite_true]
    rw [lowTaggedIndex_slot]
  · rw [lowTaggedEmbedding_apply_of_ne J d j hj _ i hi]
    have hne : α.degree ≠ lowTaggedWeight J d i := by
      intro he
      apply hi
      apply Fin.ext
      unfold lowTaggedWeight at he
      omega
    simp only [hne, ite_false]

theorem lowTaggedTopPolynomial_row_layer (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (j : Fin m) (hj : j.val + 1 ≤ d)
    (a : Fin (Fintype.card (LowTaggedIndex J d)) → ℤ) :
    homogeneousComponent (j.val + 1)
        (integerRowPolynomial a (lowTaggedTopPolynomial J d poly)) =
      homogeneousComponent (j.val + 1)
        (integerRowPolynomial (fun k => a (lowTaggedSlot J d j hj k)) (poly j)) := by
  classical
  ext α
  simp only [coeff_homogeneousComponent]
  split
  · rename_i hα
    rw [integerRowPolynomial_coeff, integerRowPolynomial_coeff,
      lowTaggedTopPolynomial_coeff_of_degree J d poly j hj α hα]
    exact lowTaggedEmbedding_pairing J d j hj (fun i => (a i : ℝ)) _
  · rfl

theorem lowTaggedTopPolynomial_hasLayerSamplingRank (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (W : ∀ j, Submodule ℝ (J j → ℝ)) (T : X → ℝ) (R : ℝ)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) T R (W j) (poly j))
    (h : Fin d) :
    HasLayerSamplingRank (h.val + 1) T R (lowTaggedRetained J d W h)
      (lowTaggedTopPolynomial J d poly) := by
  classical
  intro a ha hw
  by_cases hm : h.val < m
  · let j : Fin m := ⟨h.val, hm⟩
    have hj : j.val + 1 ≤ d := by dsimp [j]; omega
    obtain ⟨w, hw⟩ := hw
    have hwmem : w.val ∈ (W j).map (lowTaggedEmbedding J d j hj) := by
      simpa only [lowTaggedRetained, dite_eq_left hm] using w.property
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp hwmem
    have hpair : ∃ v : W j,
        (∑ k, (a (lowTaggedSlot J d j hj k) : ℝ) * v.val k) ≠ 0 := by
      refine ⟨⟨v, hv⟩, ?_⟩
      change (∑ k, (a (lowTaggedSlot J d j hj k) : ℝ) * v k) ≠ 0
      rw [← lowTaggedEmbedding_pairing J d j hj (fun i => (a i : ℝ)) v, he]
      exact hw
    have hn := hrank j (fun k => a (lowTaggedSlot J d j hj k))
      (fun k => ha _) hpair
    rw [lowTaggedTopPolynomial_row_layer J d poly j hj]
    exact hn
  · obtain ⟨w, hw⟩ := hw
    have hwzero : w.val = 0 := by
      have := w.property
      simpa only [lowTaggedRetained, dite_eq_right hm, Submodule.mem_bot] using this
    simp only [hwzero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ne_eq,
      not_true_eq_false] at hw

theorem lowTaggedTopPolynomial_coeff_mem_iSup (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (W : ∀ j, Submodule ℝ (J j → ℝ))
    (hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ W j)
    (α : X →₀ ℕ) :
    coefficients (lowTaggedTopPolynomial J d poly) α ∈
      ⨆ h : Fin d, lowTaggedRetained J d W h := by
  classical
  by_cases hs : ∃ i, α.degree = lowTaggedWeight J d i
  · obtain ⟨i, hi⟩ := hs
    let j := (lowTaggedIndex J d i).1
    have hj : j.val + 1 ≤ d := lowTaggedIndex_property J d i
    let h : Fin d := ⟨j.val, by omega⟩
    have hα : α.degree = j.val + 1 := hi
    have hα0 : α ≠ 0 := by
      intro he
      subst α
      simp at hα
    apply Submodule.mem_iSup_of_mem h
    rw [lowTaggedTopPolynomial_coeff_of_degree J d poly j hj α hα]
    have heq : lowTaggedRetained J d W h =
        (W j).map (lowTaggedEmbedding J d j hj) := by
      simp only [lowTaggedRetained, h, dite_eq_left j.isLt]
    rw [heq]
    exact Submodule.mem_map.mpr ⟨_, hcoeff j α hα0, rfl⟩
  · have hz : coefficients (lowTaggedTopPolynomial J d poly) α = 0 := by
      funext i
      rw [lowTaggedTopPolynomial_coeff_apply]
      simp only [show α.degree ≠ lowTaggedWeight J d i from fun he => hs ⟨i, he⟩,
        ite_false, Pi.zero_apply]
    rw [hz]
    exact Submodule.zero_mem _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.LowTaggedCoordinateProjection
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]

noncomputable def lowTaggedCoordinates (d : ℕ) (x : ∀ j, J j → ℝ) :
    Fin (Fintype.card (LowTaggedIndex J d)) → ℝ :=
  fun i => x (lowTaggedIndex J d i).1 (lowTaggedIndex J d i).2

@[simp] theorem lowTaggedCoordinates_apply_slot (d : ℕ) (x : ∀ j, J j → ℝ)
    (j : Fin m) (hj : j.val + 1 ≤ d) (k : J j) :
    lowTaggedCoordinates J d x (lowTaggedSlot J d j hj k) = x j k := by
  unfold lowTaggedCoordinates
  rw [lowTaggedIndex_slot]

theorem lowTaggedCoordinates_projection (d : ℕ) (x : ∀ j, J j → ℝ)
    (j : Fin m) (hj : j.val + 1 ≤ d) :
    basisGradeProjection (Pi.basisFun ℝ _) (lowTaggedWeight J d) (j.val + 1)
        (lowTaggedCoordinates J d x) =
      lowTaggedEmbedding J d j hj (x j) := by
  classical
  funext i
  rw [pi_basisGradeProjection_apply]
  by_cases hi : (lowTaggedIndex J d i).1 = j
  · obtain ⟨k, hk⟩ := lowTaggedSlot_eq_of_tag J d j hj i hi
    subst i
    simp [lowTaggedWeight]
  · have hweight : lowTaggedWeight J d i ≠ j.val + 1 := by
      intro he
      apply hi
      apply Fin.ext
      unfold lowTaggedWeight at he
      omega
    rw [ite_eq_right hweight, lowTaggedEmbedding_apply_of_ne J d j hj _ i hi]

theorem lowTaggedCoordinates_projection_eq_zero (d : ℕ) (x : ∀ j, J j → ℝ)
    (h : ℕ) (hm : m ≤ h) :
    basisGradeProjection (Pi.basisFun ℝ _) (lowTaggedWeight J d) (h + 1)
      (lowTaggedCoordinates J d x) = 0 := by
  classical
  funext i
  rw [pi_basisGradeProjection_apply]
  have hweight : lowTaggedWeight J d i ≠ h + 1 := by
    have hi := (lowTaggedIndex J d i).1.isLt
    unfold lowTaggedWeight
    omega
  simp only [hweight, ite_false, Pi.zero_apply]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LowTaggedGradedSpace
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)]

noncomputable def lowTaggedSubspaceFamily (d : ℕ)
    (K : Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ))
    (j : Fin m) : Submodule ℝ (J j → ℝ) :=
  if hj : j.val + 1 ≤ d then K.comap (lowTaggedEmbedding J d j hj) else ⊤

theorem mem_lowTaggedSubspaceFamily_iff (d : ℕ)
    (K : Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ))
    (j : Fin m) (hj : j.val + 1 ≤ d) (x : J j → ℝ) :
    x ∈ lowTaggedSubspaceFamily J d K j ↔ lowTaggedEmbedding J d j hj x ∈ K := by
  simp only [lowTaggedSubspaceFamily, dite_eq_left hj, Submodule.mem_comap]

theorem lowTaggedSubspaceFamily_of_high (d : ℕ)
    (K : Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ))
    (j : Fin m) (hj : d < j.val + 1) : lowTaggedSubspaceFamily J d K j = ⊤ := by
  simp only [lowTaggedSubspaceFamily, dite_eq_right (not_le_of_gt hj)]

theorem le_lowTaggedSubspaceFamily (d : ℕ)
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (K : Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ))
    (hUK : ∀ h : Fin d, lowTaggedRetained J d U h ≤ K) (j : Fin m) :
    U j ≤ lowTaggedSubspaceFamily J d K j := by
  intro x hx
  by_cases hj : j.val + 1 ≤ d
  · rw [mem_lowTaggedSubspaceFamily_iff J d K j hj]
    let h : Fin d := ⟨j.val, by omega⟩
    apply hUK h
    have heq : lowTaggedRetained J d U h =
        (U j).map (lowTaggedEmbedding J d j hj) := by
      simp only [lowTaggedRetained, h, dite_eq_left j.isLt]
    rw [heq]
    exact Submodule.mem_map.mpr ⟨x, hx, rfl⟩
  · simp only [lowTaggedSubspaceFamily, dite_eq_right hj, Submodule.mem_top]

theorem lowTaggedCoordinates_mem_iff (d : ℕ)
    (K : Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℝ _) (lowTaggedWeight J d) K)
    (x : ∀ j, J j → ℝ) :
    lowTaggedCoordinates J d x ∈ K ↔ ∀ j, x j ∈ lowTaggedSubspaceFamily J d K j := by
  constructor
  · intro hx j
    by_cases hj : j.val + 1 ≤ d
    · rw [mem_lowTaggedSubspaceFamily_iff J d K j hj]
      rw [← lowTaggedCoordinates_projection J d x j hj]
      exact hK (j.val + 1) _ hx
    · simp only [lowTaggedSubspaceFamily, dite_eq_right hj, Submodule.mem_top]
  · intro hx
    rw [← sum_positive_coordinate_grades (lowTaggedWeight J d) d
      (lowTaggedWeight_pos J d) (lowTaggedWeight_le J d) (lowTaggedCoordinates J d x)]
    apply Submodule.sum_mem
    intro h _
    by_cases hm : h.val < m
    · let j : Fin m := ⟨h.val, hm⟩
      have hj : j.val + 1 ≤ d := by exact Nat.succ_le_of_lt h.isLt
      have hjmem := (mem_lowTaggedSubspaceFamily_iff J d K j hj (x j)).mp (hx j)
      rw [lowTaggedCoordinates_projection J d x j hj]
      exact hjmem
    · rw [lowTaggedCoordinates_projection_eq_zero J d x h.val (Nat.le_of_not_gt hm)]
      exact K.zero_mem

theorem lowTaggedCoordinates_mem_iff_low (d : ℕ)
    (K : Submodule ℝ (Fin (Fintype.card (LowTaggedIndex J d)) → ℝ))
    (hK : BasisGradedSubmodule (Pi.basisFun ℝ _) (lowTaggedWeight J d) K)
    (x : ∀ j, J j → ℝ) :
    lowTaggedCoordinates J d x ∈ K ↔
      ∀ j, j.val + 1 ≤ d → x j ∈ lowTaggedSubspaceFamily J d K j := by
  rw [lowTaggedCoordinates_mem_iff J d K hK x]
  constructor
  · exact fun hx j _ => hx j
  · intro hx j
    by_cases hj : j.val + 1 ≤ d
    · exact hx j hj
    · simp only [lowTaggedSubspaceFamily, dite_eq_right hj, Submodule.mem_top]

theorem lowTaggedSubspaceFamily_span {A : Type*} (d : ℕ)
    (g : A → Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (hg : BasisGradedSubmodule (Pi.basisFun ℝ _) (lowTaggedWeight J d)
      (Submodule.span ℝ (Set.range g)))
    (j : Fin m) (hj : j.val + 1 ≤ d) :
    lowTaggedSubspaceFamily J d (Submodule.span ℝ (Set.range g)) j =
      Submodule.span ℝ (Set.range (fun a k => g a (lowTaggedSlot J d j hj k))) := by
  rw [lowTaggedSubspaceFamily, dite_eq_left hj]
  exact lowTagged_comap_span_eq J d j hj g hg

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedProgressionDensityIdentity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped Classical

variable {K : Type*} [Fintype K] {m : ℕ} {J I B : Fin m → Type*}
variable [∀ j, Fintype (J j)] [∀ j, Fintype (I j)] [∀ j, Fintype (B j)] {n : Fin m → ℕ}
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (B j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

variable [CompactSpace (CoefficientTorus (K := K) U)]
variable [MeasurableSpace (CoefficientTorus (K := K) U)] [BorelSpace (CoefficientTorus (K := K) U)]

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (μ : Measure (CoefficientTorus (K := K) U)) [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
  [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] in
def CoefficientDeckDensityLaw
    (source : Measure (CoefficientSamplerArrays (K := K) I n))
    (density : CoefficientTorus (K := K) U → ℝ) (d : ℕ) [NeZero d] : Prop :=
    (source.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure).map
      (fun x : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d =>
        canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) x.1 x.2) =
      realDensityMeasure μ (fun y => density (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d y))

include ν in
theorem canonicalCoefficientDeckSample_law_of_eq
    (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
    (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)
    (hw : ∀ j i e, 0 < w j i e)
    (hs : ∀ j e x, mixedCoefficientDensity (fun i => c j i e) (fun i => w j i e)
      (fun i => p j i e) x ≠ 0 → normalizedLatticePoint (euclideanSubspace (U j)) (b j)
        (orthonormalMixedChart (o j) x) ∈ standardLatticeSmallBox (J j))
    (source : Measure (CoefficientSamplerArrays (K := K) I n))
    (density : CoefficientTorus (K := K) U → ℝ)
    (hsource : source = Measure.pi (fun j => mixedScalarArrayLaw (c j) (w j) (p j)))
    (hdensity : density = canonicalCoefficientDensity U b hb o c w p)
    (d : ℕ) [NeZero d] :
    CoefficientDeckDensityLaw U bW b hb o μ source density d := by
  subst source density
  exact canonicalCoefficientDeckSample_law U bW b hb o μ ν c w p hw hs d

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
  [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] in
theorem CoefficientDeckDensityLaw.test_integral
    (source : Measure (CoefficientSamplerArrays (K := K) I n))
    (density : CoefficientTorus (K := K) U → ℝ) (d : ℕ) [NeZero d]
    (hlaw : CoefficientDeckDensityLaw U bW b hb o μ source density d)
    (φ : CoefficientTorus (K := K) U → ℂ) (hφ : Measurable φ) :
    (∫ p : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d,
      φ (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)
      ∂source.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure) =
      ∫ z, φ z ∂realDensityMeasure μ (fun z => density (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d z)) := by
  have h := (integral_map (μ := source.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure)
    (canonicalCoefficientDeckSample_measurable U bW b hb o d).aemeasurable hφ.aestronglyMeasurable).symm
  exact h.trans (congrArg (fun ν => ∫ z, φ z ∂ν) hlaw)

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
  [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] in
theorem CoefficientDeckDensityLaw.mapped_test_integral
    (source : Measure (CoefficientSamplerArrays (K := K) I n))
    (density : CoefficientTorus (K := K) U → ℝ) (d : ℕ) [NeZero d]
    (hlaw : CoefficientDeckDensityLaw U bW b hb o μ source density d)
    {Y : Type*} [MeasurableSpace Y] (ξ : Measure Y)
    (T : CoefficientTorus (K := K) U → Y) (hT : Measurable T)
    (g : Y → ℝ) (hgm : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (hglaw : (realDensityMeasure μ (fun z => density
      (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d z))).map T = realDensityMeasure ξ g)
    (φ : Y → ℂ) (hφ : Measurable φ) :
    (∫ p : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d,
      φ (T (canonicalCoefficientDeckSample U bW b hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2))
      ∂source.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure) =
      ∫ z, (g z : ℂ) * φ z ∂ξ := by
  have hfirst := hlaw.test_integral U bW b hb o μ source density d (φ ∘ T) (hφ.comp hT)
  have hsecond := (integral_map
    (μ := realDensityMeasure μ (fun z => density (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d z)))
    hT.aemeasurable hφ.aestronglyMeasurable).symm
  rw [hglaw] at hsecond
  exact hfirst.trans (hsecond.trans (realDensityMeasure_integral_complex ξ g hgm hg0 φ))

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
  [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] in
theorem CoefficientDeckDensityLaw.mean_mapped_test_integral
    (source : Measure (CoefficientSamplerArrays (K := K) I n)) [IsProbabilityMeasure source]
    (density : CoefficientTorus (K := K) U → ℝ) (d : ℕ) [NeZero d]
    (hlaw : CoefficientDeckDensityLaw U bW b hb o μ source density d)
    {Y V : Type*} [MeasurableSpace Y] [Fintype V] (ξ : Measure Y) (law : FiniteProbabilityWeights V)
    (T : V → CoefficientTorus (K := K) U → Y) (hT : ∀ v, Measurable (T v))
    (g : V → Y → ℝ) (hgm : ∀ v, Measurable (g v)) (hg0 : ∀ v y, 0 ≤ g v y)
    (hgi : ∀ v, Integrable (g v) ξ)
    (hglaw : ∀ v, (realDensityMeasure μ (fun z => density
      (quotientIntegerCover (coefficientIntegerLattice (K := K) U) d z))).map (T v) = realDensityMeasure ξ (g v))
    (φ : Y → ℂ) (hφ : Measurable φ) (hφb : ∀ y, ‖φ y‖ ≤ 1) :
    (∫ p : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d,
      law.complexMean (fun v => φ (T v (canonicalCoefficientDeckSample U bW b hb o d
        (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)))
      ∂source.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure) =
      ∫ z, (law.mean (fun v => g v z) : ℂ) * φ z ∂ξ := by
  have hi (v) : Integrable (fun p : CoefficientSamplerArrays (K := K) I n × CoefficientDeckResidues (K := K) B d =>
      φ (T v (canonicalCoefficientDeckSample U bW b hb o d
        (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)))
      (source.prod (PMF.uniformOnFinite (CoefficientDeckResidues (K := K) B d)).toMeasure) :=
    Integrable.of_bound ((hφ.comp (hT v)).comp
      (canonicalCoefficientDeckSample_measurable U bW b hb o d)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall (fun p => hφb _))
  refine (law.complexMean_integral _ _ hi).symm.trans ?_
  have he (v) := CoefficientDeckDensityLaw.mapped_test_integral U bW b hb o μ source density d hlaw ξ
    (T v) (hT v) (g v) (hgm v) (hg0 v) (hglaw v) φ hφ
  exact (congrArg (fun f => law.complexMean f) (funext he)).trans
    (law.mean_density_test_integral ξ g hgi φ hφ hφb)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "cover" => quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d

include ν in
theorem allocatedCoefficientDeckSample_density_law
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ C j * ‖z‖)
    (hsmall : ∀ j, C j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4) :
    CoefficientDeckDensityLaw U bW basis hb o μ source density d := by
  exact canonicalCoefficientDeckSample_law_of_eq U bW basis hb o μ ν
    (allocatedLayerCenters B U basis S) (allocatedLayerWidths B U basis S)
    (allocatedLayerIntegerPMFs B U basis hR hσ S)
    (allocatedLayerWidths_pos B U basis hR hσ S)
    (allocatedLayerColumns_chart B U basis hR hσ S o hσ1 C hC hchart hsmall)
    source density rfl rfl d

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (x : G → IntegerScalarCubeBox α S.value)
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]
variable (F : AllocatedFrozenCoefficients B U basis S × EuclideanJetLayers U O → ℂ)

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)
local notation "actual" => (∫ p, FiniteProbabilityWeights.complexMean wholeLaw (fun y =>
  F (Prod.fst ((allocatedCoefficientSplit B U basis S) (Prod.fst p)),
    euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) rows
      (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) (Prod.fst p) (Prod.snd p))))
  ∂(Measure.prod source (PMF.toMeasure deck)))

noncomputable def allocatedProgressionCoveredExpectation : ℂ := actual

omit [DecidableEq G] [∀ index, DecidableEq (B index)]
  [∀ index, DecidableEq (O index)] in
theorem allocatedProgressionCoveredIntegrand_integrable
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
    (hF : Measurable F) (hFbound : ∀ p, ‖F p‖ ≤ 1) :
    Integrable (fun p : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n ×
      CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d =>
      F (((allocatedCoefficientSplit B U basis S) p.1).1,
        euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) rows
          (canonicalCoefficientDeckSample U bW basis hb o d (Nat.pos_of_ne_zero (NeZero.ne d)) p.1 p.2)))
      ((source).prod (deck).toMeasure) := by
  let : IsProbabilityMeasure source := allocatedCoefficientSource_probability B U basis hR hσ S
  apply Integrable.of_bound (C := 1)
  · exact (hF.comp
      ((((allocatedCoefficientSplit B U basis S).measurable.comp measurable_fst).fst).prodMk
        (canonicalCoefficientDeckSample_jet_measurable U o (wholeRoot y) (wholeDirs y)
          rows basis hb bW d))).aestronglyMeasurable
  · exact ae_of_all _ (fun p => hFbound _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (x : G → IntegerScalarCubeBox α S.value)
local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
variable (Q : Fin m → Type*) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
variable (H₀ step₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ)
variable (c₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ) (hH₀ : ∀ t, 0 < H₀ t)
variable (hsubset₀ : ∀ t, integerProgressionSupport (c₀ t) (step₀ t : ℤ) (H₀ t) ⊆
  Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U basis S t : ℤ))
variable (modulus : ℕ) (r₀ : PrincipalTupleIndex B (layerSamplerDegree I n) → Option α → ZMod modulus)
variable (hcell : 0 < (principalTupleWeights (α := α) B (layerSamplerDegree I n) H₀ hH₀).mass
  (Finset.univ.filter (fun y => principalResidueLabel modulus y = r₀)))
local notation "wholeLaw" => containedSupportedProgressionLaw B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) H₀ step₀ c₀ (allocatedPrincipalSides_pos B U basis S) hH₀ hsubset₀ modulus r₀ hcell
local notation "wholeRoot" y => allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y
local notation "wholeDirs" y => allocatedPhysicalCubeDirections B U basis S x y
local notation "deck" => PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) Q d)

variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "ξ" => Measure.pi (fun j => Measure.pi (fun _ : O j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S
local notation "cover" => quotientIntegerCover (coefficientIntegerLattice (K := LayerSamplerVariables G I n B) U) d

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
  [DecidableEq G] [∀ index, DecidableEq (B index)] [∀ index, DecidableEq (O index)]
  [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)] in
private theorem allocatedPhysicalCubeJet_measurable
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S)) :
    Measurable (euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) rows) :=
  (euclideanCoefficientJetMap_continuous U (wholeRoot y) (wholeDirs y) rows).measurable

omit [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
  [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ] [∀ j, (ν j).IsAddLeftInvariant]
  [∀ j, IsProbabilityMeasure (ν j)] [DecidableEq G]
  [∀ index, DecidableEq (O index)] in
theorem allocatedProgressionCoveredExpectation_density
    (hdeck : CoefficientDeckDensityLaw U bW basis hb o μ source density d)
    (g : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S) →
      EuclideanJetLayers U O → ℝ)
    (hgm : ∀ y, Measurable (g y)) (hg0 : ∀ y z, 0 ≤ g y z)
    (hgi : ∀ y, Integrable (g y) ξ)
    (hglaw : ∀ y, (realDensityMeasure μ (fun z => density (cover z))).map
      (euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) rows) = realDensityMeasure ξ (g y))
    (φ : EuclideanJetLayers U O → ℂ) (hφ : Measurable φ) (hbφ : ∀ z, ‖φ z‖ ≤ 1) :
    allocatedProgressionCoveredExpectation B U basis hR hσ S rows x Q hb o bW d
      (fun p => φ p.2) H₀ step₀ c₀ hH₀ hsubset₀ modulus r₀ hcell =
      ∫ z, ((wholeLaw).mean (fun y => g y z) : ℂ) * φ z ∂ξ := by
  let : IsProbabilityMeasure source := allocatedCoefficientSource_probability B U basis hR hσ S
  rw [allocatedProgressionCoveredExpectation]
  have ht := CoefficientDeckDensityLaw.mean_mapped_test_integral U bW basis hb o μ source density d hdeck ξ wholeLaw
    (fun y => euclideanCoefficientJetMap U (wholeRoot y) (wholeDirs y) rows)
    (allocatedPhysicalCubeJet_measurable B U basis S rows x)
    g hgm hg0 hgi hglaw φ hφ hbφ
  refine Eq.trans ?_ ht
  dsimp only
  congr! (transparency := .reducible) 5

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CoefficientJointAmbientKernelChart
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators NNReal

variable {K : Type*} [Fintype K] {m : ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))

omit [Fintype K] in
theorem coefficientAmbientTorus_canonicalSample (x : CoefficientSamplerArrays (K := K) I n) :
    coefficientAmbientTorus U (canonicalCoefficientSample U b hb o x) =
      fun a => (coefficientSamplerAmbientPoint U b o x a : UnitAddCircle) := by
  funext a
  rcases a with ⟨⟨j, e⟩, i⟩
  have he : coefficientCoordinateTorus U (canonicalCoefficientSample U b hb o x) ⟨j, e⟩ =
      euclideanSubspaceTorusEquiv (U j)
        (mixedArrayQuotient (euclideanSubspace (U j)) (b j) (hb j) (o j) (x j) e) := by
    apply (euclideanSubspaceTorusEquiv (U j)).symm.injective
    rw [← euclideanCoefficientEquiv_apply, canonicalCoefficientSample,
      AddEquiv.apply_symm_apply, AddEquiv.symm_apply_apply]
  change subspaceAmbientTorus (U j)
    (coefficientCoordinateTorus U (canonicalCoefficientSample U b hb o x) ⟨j, e⟩) i = _
  rw [he]
  exact euclideanAmbientTorus_normalized (U j) (b j) (hb j)
    (orthonormalMixedChart (o j)
      (mixedArrayRegroup (I j) (Fin (n j)) (BoundedCoefficientExponent K (j.val + 1)) (x j) e)) i

variable (c w : ∀ j : Fin m, I j → BoundedCoefficientExponent K (j.val + 1) → ℝ)
variable (f : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → ℝ → ℝ)
variable (p : ∀ j : Fin m, Fin (n j) → BoundedCoefficientExponent K (j.val + 1) → PMF ℤ)

theorem coefficientJointAmbientKernel_chart
    (hf : ∀ j i d (k : ℤ), f j i d ((k : ℝ) / basisAxisScale (b j) i) =
      basisAxisScale (b j) i * (p j i d k).toReal)
    (hs : ∀ j d x, mixedCoefficientDensity (fun i => c j i d) (fun i => w j i d)
      (fun i => p j i d) x ≠ 0 → ∀ a,
        |normalizedLatticePoint (euclideanSubspace (U j)) (b j) (orthonormalMixedChart (o j) x) a| ≤ 1/4)
    (x : CoefficientSamplerArrays (K := K) I n)
    (hx : ∀ a, |coefficientSamplerAmbientPoint U b o x a| < 1/2) :
    coefficientJointAmbientKernel U b o c w f (coefficientSamplerAmbientPoint U b o x) =
      canonicalCoefficientDensity U b hb o c w p (canonicalCoefficientSample U b hb o x) := by
  rw [← coefficientJointAmbientKernel_canonical U b o c w f hb p hf hs,
    coefficientAmbientTorus_canonicalSample]
  exact (smallBoxTorusKernel_local _ (coefficientJointAmbientKernel_support U b o c w f) _ hx).symm

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LowTaggedRationalLiftRewrite
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)] {X : Type*}

theorem normalizedTwistFrequencyPolynomial_low_rationalLiftCharacterTwist
    (M d : ℕ) (hM : 0 < M) (a : (Σ j, J j) → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (u : X → ℝ)
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (β : Fin (Fintype.card (LowTaggedIndex J d)) → ℤ) :
    (Real.fourierChar (MvPolynomial.eval u
      (normalizedTwistFrequencyPolynomial M (truncateTaggedFrequency d a) poly)) : ℂ) =
      rationalLiftCharacterTwist M (lowTaggedFrequency J d a) c
        (fun i => MvPolynomial.eval u (lowTaggedPolynomial J d poly i) - c i - (β i : ℝ))
        (fun i => (β i : ZMod M)) := by
  rw [normalizedTwistFrequencyPolynomial_low_eval J]
  symm
  simpa only [sub_add_cancel] using
    rationalLiftCharacterTwist_residual M hM (lowTaggedFrequency J d a) c
      (fun i => MvPolynomial.eval u (lowTaggedPolynomial J d poly i) - c i) β

theorem normalizedTwistFrequencyPolynomial_low_rationalLiftCharacterTwist_affine
    (M d : ℕ) (hM : 0 < M) (a : (Σ j, J j) → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (start : X → ℤ) (q : ℤ) (v : X → ℤ)
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (β : Fin (Fintype.card (LowTaggedIndex J d)) → ℤ) :
    (Real.fourierChar (MvPolynomial.eval (fun x => ((start x + q * v x : ℤ) : ℝ))
      (normalizedTwistFrequencyPolynomial M (truncateTaggedFrequency d a) poly)) : ℂ) =
      rationalLiftCharacterTwist M (lowTaggedFrequency J d a) c
        (fun i => MvPolynomial.eval (fun x => ((start x + q * v x : ℤ) : ℝ))
          (lowTaggedPolynomial J d poly i) - c i - (β i : ℝ))
        (fun i => (β i : ZMod M)) :=
  normalizedTwistFrequencyPolynomial_low_rationalLiftCharacterTwist J M d hM a poly
    (fun x => ((start x + q * v x : ℤ) : ℝ)) c β

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.LowTaggedAffineCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MvPolynomial
open scoped BigOperators

variable {m : ℕ} (J : Fin m → Type*) [∀ j, Fintype (J j)] {X : Type*}

theorem lowTaggedPolynomial_residueAffine (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (q : ℕ) (r : X → ℤ)
    (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    lowTaggedPolynomial J d (fun j => residueAffine q r (poly j)) i =
      residueAffinePolynomial q r (lowTaggedPolynomial J d poly i) := by
  apply MvPolynomial.funext
  intro x
  rw [lowTaggedPolynomial_eval, eval_residueAffine,
    residueAffinePolynomial_eval_real, lowTaggedPolynomial_eval]

theorem lowTaggedPolynomial_centered_residueAffine_homogeneousComponent (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (q : ℕ) (r : X → ℤ)
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ)
    (i : Fin (Fintype.card (LowTaggedIndex J d))) :
    homogeneousComponent (lowTaggedWeight J d i)
        (residueAffinePolynomial q r (lowTaggedPolynomial J d poly i - C (c i))) =
      homogeneousComponent (lowTaggedWeight J d i)
        (lowTaggedPolynomial J d (fun j => residueAffine q r (poly j)) i) := by
  rw [lowTaggedPolynomial_residueAffine]
  have hc : homogeneousComponent (lowTaggedWeight J d i) (C (c i) : MvPolynomial X ℝ) = 0 := by
    apply homogeneousComponent_eq_zero
    simpa using lowTaggedWeight_pos J d i
  simp only [residueAffinePolynomial, map_sub, eval₂Hom_C, hc, sub_zero]

theorem lowTaggedTopPolynomial_centered_residueAffine (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) (q : ℕ) (r : X → ℤ)
    (c : Fin (Fintype.card (LowTaggedIndex J d)) → ℝ) :
    ofCoordinates (R := ℝ) (Pi.basisFun ℝ _)
        (fun i => homogeneousComponent (lowTaggedWeight J d i)
          (residueAffinePolynomial q r (lowTaggedPolynomial J d poly i - C (c i)))) =
      lowTaggedTopPolynomial J d (fun j => residueAffine q r (poly j)) := by
  unfold lowTaggedTopPolynomial
  congr 1
  funext i
  exact lowTaggedPolynomial_centered_residueAffine_homogeneousComponent J d poly q r c i

theorem lowTaggedTopPolynomial_residueAffine_coeff_mem_iSup (d : ℕ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (W : ∀ j, Submodule ℝ (J j → ℝ))
    (hcoeff : ∀ j α, α ≠ 0 → coefficients (poly j) α ∈ W j)
    (q : ℕ) (r : X → ℤ) (α : X →₀ ℕ) :
    coefficients (lowTaggedTopPolynomial J d (fun j => residueAffine q r (poly j))) α ∈
      ⨆ h : Fin d, lowTaggedRetained J d W h :=
  lowTaggedTopPolynomial_coeff_mem_iSup J d (fun j => residueAffine q r (poly j)) W
    (fun j β hβ => coefficients_residueAffine_nonzero_mem (W j) q r (poly j)
      (hcoeff j) β hβ) α

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AmbientBooleanReconstruction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))

local notation "jets" => (fun j : Fin m => BoundedBooleanJet α ((j : ℕ) + 1))

set_option synthInstance.maxHeartbeats 125000 in
set_option maxHeartbeats 560000 in
theorem coveredJetAmbientTorus_booleanSite (d : ℕ) (y : EuclideanJetLayers U jets)
    (s : Finset α) (j : Fin m) (i : J j) :
    coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s) ⟨j, (), i⟩ =
      ∑ r : jets j, boundedBooleanReconstructionMatrix α (j.val + 1) s r •
        coveredJetAmbientTorus U d y ⟨j, r, i⟩ := by
  change subspaceAmbientTorus (U j) (euclideanSubspaceTorusEquiv (U j)
    (quotientIntegerCover (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j))).toAddSubgroup d
      (∑ r : jets j, boundedBooleanReconstructionMatrix α (j.val + 1) s r • y j r))) i = _
  simp only [map_sum, map_zsmul, Finset.sum_apply, Pi.smul_apply]
  rfl

theorem coveredJetAmbientTorus_booleanInverse (d : ℕ) (y : EuclideanJetLayers U jets)
    (j : Fin m) (r : jets j) (i : J j) :
    (∑ s : Finset α, booleanJetExtractionMatrix Subtype.val r s •
      coveredJetAmbientTorus U d (coveredBooleanSiteValue U y s) ⟨j, (), i⟩) =
      coveredJetAmbientTorus U d y ⟨j, r, i⟩ := by
  simp_rw [coveredJetAmbientTorus_booleanSite]
  exact boundedBooleanReconstruction_zsmul_inverse (j.val + 1)
    (fun t => coveredJetAmbientTorus U d y ⟨j, t, i⟩) r

end Erdos3.VectorPolynomial

end

end OAI
end

