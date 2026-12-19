import Conjectures.Erdos.ProgressionsPort.G0079
import Conjectures.Erdos.ProgressionsPort.G0080
import Conjectures.Erdos.ProgressionsPort.G0081

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.SelectedResidueRefinementMean
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {K X : Type*} [Fintype K] [Fintype X]

noncomputable def selectedResidueCellWeight (modulus : X → ℕ)
    (T : Finset (ColumnResiduePattern K X modulus)) (V : K × X → ℝ) (r : T) : ℝ :=
  (∑' z, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V z) /
    (∑' z, selectedResidueSmoothWeight modulus T V z)

theorem selectedResidueCellWeight_nonneg (modulus : X → ℕ)
    (T : Finset (ColumnResiduePattern K X modulus)) (V : K × X → ℝ) (r : T) :
    0 ≤ selectedResidueCellWeight modulus T V r := by
  apply div_nonneg
  · apply tsum_nonneg
    intro z
    unfold residueSmoothWeight
    split
    · exact (smoothProductProfile_range (K × X) _).1
    · exact le_rfl
  · exact tsum_nonneg (selectedResidueSmoothWeight_nonneg modulus T V)

theorem selectedResidueCellWeight_sum (modulus : X → ℕ)
    (T : Finset (ColumnResiduePattern K X modulus)) (V : K × X → ℝ)
    (hV : ∀ z, 0 < V z) (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z) :
    (∑ r : T, selectedResidueCellWeight modulus T V r) = 1 := by
  simp only [selectedResidueCellWeight, ← Finset.sum_div]
  rw [← selectedResidueSmoothWeight_mass modulus T V hV, div_self hZ.ne']

theorem selectedResidueSmoothPMF_bounded_mixture (modulus : X → ℕ)
    (hmodulus : ∀ x, 0 < modulus x) (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V)) (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) * φ z) =
      ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∑' z, ((residueSmoothPMF (boundedColumnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal : ℂ) * φ z := by
  have hm (r : T) := residueSmoothMass_congr _ _ modulus hmodulus V hV
    (boundedColumnResidueRepresentative_congr modulus r.val)
  have ho (r : T) : 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V) := by rw [hm r]; exact hc r
  rw [selectedResidueSmoothPMF_mixture modulus hmodulus T V hV hZ ho]
  apply Finset.sum_congr rfl
  intro r _
  rw [residueSmoothPMF_congr _ _ modulus hmodulus V hV
    (boundedColumnResidueRepresentative_congr modulus r.val) (ho r) (hc r)]
  rfl

theorem selectedResidue_bounded_mixture_error (modulus : X → ℕ)
    (hmodulus : ∀ x, 0 < modulus x) (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V)) (φ : (K × X → ℤ) → ℂ)
    (target : T → ℂ) (ε : T → ℝ)
    (he : ∀ r : T, ‖(∑' z, ((residueSmoothPMF (boundedColumnResidueRepresentative modulus r.val)
      modulus hmodulus V hV (hc r) z).toReal : ℂ) * φ z) - target r‖ ≤ ε r) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) * φ z) -
      ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) * target r‖ ≤
      ∑ r : T, selectedResidueCellWeight modulus T V r * ε r := by
  rw [selectedResidueSmoothPMF_bounded_mixture modulus hmodulus T V hV hZ hc φ,
    ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro r _
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (selectedResidueCellWeight_nonneg modulus T V r)]
  exact mul_le_mul_of_nonneg_left (he r) (selectedResidueCellWeight_nonneg modulus T V r)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem residueProfile_center_ratio {K X : Type*}
    (r : K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z) (z : K × X) :
    |residueProfileCenter r q z| / residueProfileWidth q V z = |(r z : ℝ)| / V z := by
  have hq0 : (0 : ℝ) < q z.2 := by exact_mod_cast hq z.2
  simp only [residueProfileCenter, residueProfileWidth, abs_div, abs_neg, abs_of_pos hq0]
  field_simp [hq0.ne', (hV z).ne']

theorem residueSmoothIndexPMF_recenter_test {K X : Type*} [Fintype K] [Fintype X]
    (r : K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hc : 0 < shiftedSmoothProductMass (residueProfileCenter r q) (residueProfileWidth q V))
    (hlarge : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    (φ : (K × X → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ z, ‖φ z‖ ≤ B) :
    ‖(∑' z, ((residueSmoothIndexPMF r q hq V hV hc z).toReal : ℂ) * φ z) -
      ∑' z, ((smoothProductPMF (residueProfileWidth q V)
        (residueProfileWidth_pos q V hq hV) z).toReal : ℂ) * φ z‖ ≤
      B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ z, |(r z : ℝ)| / V z) := by
  have h := shiftedSmoothProductPMF_recenter_test (residueProfileCenter r q)
    (residueProfileWidth q V) (residueProfileWidth_pos q V hq hV) hc hlarge φ hB hφ
  simpa only [residueSmoothIndexPMF, residueProfile_center_ratio r q hq V hV] using h

theorem residueSmoothPMF_recenter_test {K X : Type*} [Fintype K] [Fintype X]
    (r : K × X → ℤ) (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hc : 0 < shiftedSmoothProductMass (residueProfileCenter r q) (residueProfileWidth q V))
    (hlarge : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    (φ : (K × X → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ z, ‖φ z‖ ≤ B) :
    ‖(∑' z, ((residueSmoothPMF r q hq V hV hc z).toReal : ℂ) * φ z) -
      ∑' z, ((smoothProductPMF (residueProfileWidth q V)
        (residueProfileWidth_pos q V hq hV) z).toReal : ℂ) * φ (residueLatticeArray r q z)‖ ≤
      B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ z, |(r z : ℝ)| / V z) := by
  rw [residueSmoothPMF_expectation]
  exact residueSmoothIndexPMF_recenter_test r q hq V hV hc hlarge
    (fun z => φ (residueLatticeArray r q z)) hB (fun z => hφ _)

theorem boundedResidueSmoothPMF_recenter_test {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (r : ColumnResiduePattern K X q)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hc : 0 < shiftedSmoothProductMass (residueProfileCenter (boundedColumnResidueRepresentative q r) q)
      (residueProfileWidth q V))
    (hlarge : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    (φ : (K × X → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ z, ‖φ z‖ ≤ B) :
    ‖(∑' z, ((residueSmoothPMF (boundedColumnResidueRepresentative q r) q hq V hV hc z).toReal : ℂ) * φ z) -
      ∑' z, ((smoothProductPMF (residueProfileWidth q V)
        (residueProfileWidth_pos q V hq hV) z).toReal : ℂ) *
          φ (residueLatticeArray (boundedColumnResidueRepresentative q r) q z)‖ ≤
      B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ z : K × X, (q z.2 : ℝ) / V z) := by
  apply (residueSmoothPMF_recenter_test (boundedColumnResidueRepresentative q r) q hq V hV hc
    hlarge φ hB hφ).trans
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro z _
  have hr := boundedColumnResidueRepresentative_bounds q hq r z
  have hr0 : (0 : ℝ) ≤ boundedColumnResidueRepresentative q r z := by exact_mod_cast hr.1
  apply div_le_div_of_nonneg_right _ (hV z).le
  rw [abs_of_nonneg hr0]
  exact_mod_cast hr.2.le

theorem selectedResidueSmoothPMF_recenter_test {K X : Type*} [Fintype K] [Fintype X]
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (T : Finset (ColumnResiduePattern K X q))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hlarge : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    (φ : (K × X → ℤ) → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ z, ‖φ z‖ ≤ B) :
    ‖(∑' z, ((selectedResidueSmoothPMF q T V hV hZ z).toReal : ℂ) * φ z) -
      ∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑' z, ((smoothProductPMF (residueProfileWidth q V)
          (residueProfileWidth_pos q V hq hV) z).toReal : ℂ) *
            φ (residueLatticeArray (boundedColumnResidueRepresentative q r.val) q z)‖ ≤
      B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ z : K × X, (q z.2 : ℝ) / V z) := by
  have hc (r : T) := shiftedSmoothProductMass_pos_of_large
    (residueProfileCenter (boundedColumnResidueRepresentative q r.val) q) (residueProfileWidth q V) hlarge
  have h := selectedResidue_bounded_mixture_error q hq T V hV hZ hc φ _
    (fun _ => B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ z : K × X, (q z.2 : ℝ) / V z))
    (fun r => boundedResidueSmoothPMF_recenter_test q hq r.val V hV (hc r) hlarge φ hB hφ)
  simpa only [← Finset.sum_mul, selectedResidueCellWeight_sum q T V hV hZ, one_mul] using h

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {K X Y : Type*} [Fintype K] [Fintype X]

theorem selectedResidueSmoothPMF_bind_toReal_mixture
    (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (T : Finset (ColumnResiduePattern K X q))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative q r.val) q)
      (residueProfileWidth q V))
    (F : (K × X → ℤ) → PMF Y) (y : Y) :
    (((selectedResidueSmoothPMF q T V hV hZ).bind F) y).toReal =
      ∑ r : T, selectedResidueCellWeight q T V r *
        (((residueSmoothPMF (boundedColumnResidueRepresentative q r.val)
          q hq V hV (hc r)).bind F) y).toReal := by
  apply Complex.ofReal_injective
  simp only [pmf_bind_toReal, Complex.ofReal_tsum, Complex.ofReal_sum, Complex.ofReal_mul]
  exact selectedResidueSmoothPMF_bounded_mixture q hq T V hV hZ hc
    (fun z => ((F z y).toReal : ℂ))

theorem selectedResidueSmoothPMF_bind_le_of_cells
    (q : X → ℕ) (hq : ∀ x, 0 < q x)
    (T : Finset (ColumnResiduePattern K X q))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative q r.val) q)
      (residueProfileWidth q V))
    (F : (K × X → ℤ) → PMF Y) (y : Y) (δ : ℝ)
    (hbound : ∀ r : T, (((residueSmoothPMF (boundedColumnResidueRepresentative q r.val)
      q hq V hV (hc r)).bind F) y).toReal ≤ δ) :
    (((selectedResidueSmoothPMF q T V hV hZ).bind F) y).toReal ≤ δ := by
  rw [selectedResidueSmoothPMF_bind_toReal_mixture q hq T V hV hZ hc F y]
  calc
    _ ≤ ∑ r : T, selectedResidueCellWeight q T V r * δ :=
      Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hbound r)
        (selectedResidueCellWeight_nonneg q T V r))
    _ = δ := by rw [← Finset.sum_mul, selectedResidueCellWeight_sum q T V hV hZ, one_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

variable {K X : Type*} [Fintype K] [Fintype X]

theorem selectedResidueDensityMass_bounded_mixture
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V)) (D : (K × X → ℤ) → ℝ) :
    selectedResidueDensityMass modulus T V D =
      ∑ r : T, selectedResidueCellWeight modulus T V r *
        ∑' z, (residueSmoothPMF (boundedColumnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal * D z := by
  apply Complex.ofReal_injective
  rw [selectedResidueDensityMass_complex modulus T V hV hZ D]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_tsum]
  exact selectedResidueSmoothPMF_bounded_mixture modulus hmodulus T V hV hZ hc
    (fun z => (D z : ℂ))

theorem selectedResidueDensityNumerator_bounded_mixture
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V))
    (D : (K × X → ℤ) → ℝ) (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
      ((D z : ℂ) * φ z)) =
      ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∑' z, ((residueSmoothPMF (boundedColumnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal : ℂ) * ((D z : ℂ) * φ z) :=
  selectedResidueSmoothPMF_bounded_mixture modulus hmodulus T V hV hZ hc
    (fun z => (D z : ℂ) * φ z)

theorem selectedResidueDensityPMF_bounded_mixture_ratio
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V))
    (D : (K × X → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T V D)
    (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((selectedResidueDensityPMF modulus T V hV hZ D hD0 hD z).toReal : ℂ) * φ z) =
      (∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∑' z, ((residueSmoothPMF (boundedColumnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal : ℂ) * ((D z : ℂ) * φ z)) /
      ((∑ r : T, selectedResidueCellWeight modulus T V r *
        ∑' z, (residueSmoothPMF (boundedColumnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal * D z : ℝ) : ℂ) := by
  rw [selectedResidueDensityPMF_complexMean,
    selectedResidueDensityNumerator_bounded_mixture modulus hmodulus T V hV hZ hc,
    selectedResidueDensityMass_bounded_mixture modulus hmodulus T V hV hZ hc]

theorem selectedResidueSmoothWeight_singleton
    (modulus : X → ℕ) (r : ColumnResiduePattern K X modulus)
    (V : K × X → ℝ) (z : K × X → ℤ) :
    selectedResidueSmoothWeight modulus {r} V z =
      residueSmoothWeight (columnResidueRepresentative modulus r) modulus V z := by
  simp only [selectedResidueSmoothWeight, Finset.mem_singleton, residueSmoothWeight_eq_pattern]

theorem selectedResidueSmoothWeight_mass_pos_of_singletons
    (modulus : X → ℕ) (T : Finset (ColumnResiduePattern K X modulus))
    (hT : T.Nonempty) (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hcellZ : ∀ r : T, 0 < ∑' z, selectedResidueSmoothWeight modulus {r.val} V z) :
    0 < ∑' z, selectedResidueSmoothWeight modulus T V z := by
  apply selectedResidueSmoothWeight_mass_pos modulus T hT V hV
  intro r
  simpa only [selectedResidueSmoothWeight_singleton] using hcellZ r

theorem selectedResidueSmoothPMF_singleton_mixture
    (modulus : X → ℕ) (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hcellZ : ∀ r : T, 0 < ∑' z, selectedResidueSmoothWeight modulus {r.val} V z)
    (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) * φ z) =
      ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∑' z, ((selectedResidueSmoothPMF modulus {r.val} V hV (hcellZ r) z).toReal : ℂ) * φ z := by
  have hcell (r : T) :
      0 < ∑' z, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V z := by
    simpa only [selectedResidueSmoothWeight_singleton] using hcellZ r
  have ht := selectedResidueSmoothWeight_mass modulus T V hV
  have htotal : 0 < ∑ r : T, ∑' z,
      residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V z := by
    rwa [← ht]
  simp only [selectedResidueSmoothPMF_toReal]
  simp only [selectedResidueSmoothWeight_singleton, selectedResidueCellWeight]
  simp only [ht]
  simp only [selectedResidueSmoothWeight_eq_sum]
  exact finite_supported_normalized_mixture _ (rectangularWeightIndices 0 V 1)
    (fun r => residueSmoothWeight_zero_off _ modulus V hV) hcell htotal φ

theorem selectedResidueDensityMass_singleton_mixture
    (modulus : X → ℕ) (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hcellZ : ∀ r : T, 0 < ∑' z, selectedResidueSmoothWeight modulus {r.val} V z)
    (D : (K × X → ℤ) → ℝ) :
    selectedResidueDensityMass modulus T V D =
      ∑ r : T, selectedResidueCellWeight modulus T V r *
        selectedResidueDensityMass modulus {r.val} V D := by
  apply Complex.ofReal_injective
  rw [selectedResidueDensityMass_complex modulus T V hV hZ D]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [selectedResidueDensityMass_complex modulus _ V hV (hcellZ _) D]
  exact selectedResidueSmoothPMF_singleton_mixture modulus T V hV hZ hcellZ
    (fun z => (D z : ℂ))

theorem selectedResidueDensityNumerator_singleton_mixture
    (modulus : X → ℕ) (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hcellZ : ∀ r : T, 0 < ∑' z, selectedResidueSmoothWeight modulus {r.val} V z)
    (D : (K × X → ℤ) → ℝ) (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
      ((D z : ℂ) * φ z)) =
      ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∑' z, ((selectedResidueSmoothPMF modulus {r.val} V hV (hcellZ r) z).toReal : ℂ) *
          ((D z : ℂ) * φ z) :=
  selectedResidueSmoothPMF_singleton_mixture modulus T V hV hZ hcellZ
    (fun z => (D z : ℂ) * φ z)

theorem selectedResidueDensityPMF_singleton_mixture_ratio
    (modulus : X → ℕ) (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hcellZ : ∀ r : T, 0 < ∑' z, selectedResidueSmoothWeight modulus {r.val} V z)
    (D : (K × X → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T V D)
    (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((selectedResidueDensityPMF modulus T V hV hZ D hD0 hD z).toReal : ℂ) * φ z) =
      (∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∑' z, ((selectedResidueSmoothPMF modulus {r.val} V hV (hcellZ r) z).toReal : ℂ) *
          ((D z : ℂ) * φ z)) /
      ((∑ r : T, selectedResidueCellWeight modulus T V r *
        selectedResidueDensityMass modulus {r.val} V D : ℝ) : ℂ) := by
  rw [selectedResidueDensityPMF_complexMean,
    selectedResidueDensityNumerator_singleton_mixture modulus T V hV hZ hcellZ,
    selectedResidueDensityMass_singleton_mixture modulus T V hV hZ hcellZ]

theorem selectedResidueDensityPMF_singleton_mixture_error
    (modulus : X → ℕ) (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hcellZ : ∀ r : T, 0 < ∑' z, selectedResidueSmoothWeight modulus {r.val} V z)
    (D : (K × X → ℤ) → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hD : 0 < selectedResidueDensityMass modulus T V D)
    (φ : (K × X → ℤ) → ℂ) (target : T → ℂ) {E γ : ℝ}
    (hγ : γ ≤ 1 / 2)
    (hraw : ∀ r : T,
      ‖(∑' z, ((selectedResidueSmoothPMF modulus {r.val} V hV (hcellZ r) z).toReal : ℂ) *
        ((D z : ℂ) * φ z)) - target r‖ ≤ E)
    (hmass : ∀ r : T, |selectedResidueDensityMass modulus {r.val} V D - 1| ≤ γ)
    (htarget : ∀ r : T, ‖target r‖ ≤ 1) :
    ‖(∑' z, ((selectedResidueDensityPMF modulus T V hV hZ D hD0 hD z).toReal : ℂ) * φ z) -
      ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) * target r‖ ≤ 2 * E + 2 * γ := by
  have hweights := selectedResidueCellWeight_sum modulus T V hV hZ
  have hnonneg := selectedResidueCellWeight_nonneg modulus T V
  have hmass_global : |selectedResidueDensityMass modulus T V D - 1| ≤ γ := by
    have heq : selectedResidueDensityMass modulus T V D - 1 =
        ∑ r : T, selectedResidueCellWeight modulus T V r *
          (selectedResidueDensityMass modulus {r.val} V D - 1) := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hweights]
      rw [selectedResidueDensityMass_singleton_mixture modulus T V hV hZ hcellZ]
    rw [heq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ r : T, selectedResidueCellWeight modulus T V r * γ := by
        apply Finset.sum_le_sum
        intro r _
        rw [abs_mul, abs_of_nonneg (hnonneg r)]
        exact mul_le_mul_of_nonneg_left (hmass r) (hnonneg r)
      _ = γ := by rw [← Finset.sum_mul, hweights, one_mul]
  have hlower : 1 / 2 ≤ selectedResidueDensityMass modulus T V D := by
    have := (abs_le.mp hmass_global).1
    linarith
  have hraw_global :
      ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
        ((D z : ℂ) * φ z)) -
        ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) * target r‖ ≤ E := by
    rw [selectedResidueDensityNumerator_singleton_mixture modulus T V hV hZ hcellZ,
      ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ r : T, selectedResidueCellWeight modulus T V r * E := by
        apply Finset.sum_le_sum
        intro r _
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg r)]
        exact mul_le_mul_of_nonneg_left (hraw r) (hnonneg r)
      _ = E := by rw [← Finset.sum_mul, hweights, one_mul]
  have htarget_global :
      ‖∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) * target r‖ ≤ 1 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ r : T, selectedResidueCellWeight modulus T V r * 1 := by
        apply Finset.sum_le_sum
        intro r _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnonneg r)]
        exact mul_le_mul_of_nonneg_left (htarget r) (hnonneg r)
      _ = 1 := by simpa only [mul_one] using hweights
  simpa only [mul_one] using selectedResidueDensityPMF_error modulus T V hV hZ D hD0 hD φ
    hlower hraw_global hmass_global htarget_global

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem selectedResidueSmoothPMF_singleton_residue_mean
    {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (r : ColumnResiduePattern K I modulus)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus {r} V z)
    (F : ColumnResiduePattern K I modulus → ℂ) :
    (∑' z, ((selectedResidueSmoothPMF modulus {r} V hV hZ z).toReal : ℂ) *
      F (columnResiduePattern modulus z)) = F r := by
  have hp : (∑' z, (selectedResidueSmoothPMF modulus {r} V hV hZ z).toReal) = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun z => PMF.apply_ne_top _ z), PMF.tsum_coe,
      ENNReal.toReal_one]
  calc
    _ = ∑' z, ((selectedResidueSmoothPMF modulus {r} V hV hZ z).toReal : ℂ) * F r := by
      apply tsum_congr
      intro z
      by_cases hz : columnResiduePattern modulus z = r
      · rw [hz]
      · simp only [selectedResidueSmoothPMF_toReal, selectedResidueSmoothWeight,
          Finset.mem_singleton, hz, ite_false, zero_div, Complex.ofReal_zero, zero_mul]
    _ = (∑' z, ((selectedResidueSmoothPMF modulus {r} V hV hZ z).toReal : ℂ)) * F r :=
      tsum_mul_right
    _ = F r := by rw [← Complex.ofReal_tsum, hp, Complex.ofReal_one, one_mul]

theorem selectedResidueRefinement_weighted_mean
    {K I : Type*} [Fintype K] [Fintype I]
    (modulus refined : I → ℕ) [∀ i, NeZero (refined i)]
    (hdiv : ∀ i, modulus i ∣ refined i) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus G V z)
    (hcellZ : ∀ r : selectedResidueRefinement modulus refined hdiv G,
      0 < ∑' z, selectedResidueSmoothWeight refined {r.val} V z)
    (F : ColumnResiduePattern K I refined → ℂ) :
    (∑ r : selectedResidueRefinement modulus refined hdiv G,
      (selectedResidueCellWeight refined (selectedResidueRefinement modulus refined hdiv G) V r : ℂ) *
        F r.val) =
      ∑' z, ((selectedResidueSmoothPMF modulus G V hV hZ z).toReal : ℂ) *
        F (columnResiduePattern refined z) := by
  have hZref : 0 < ∑' z, selectedResidueSmoothWeight refined
      (selectedResidueRefinement modulus refined hdiv G) V z := by
    rw [selectedResidueSmoothMass_refinement]
    exact hZ
  have h := selectedResidueSmoothPMF_singleton_mixture refined
    (selectedResidueRefinement modulus refined hdiv G) V hV hZref hcellZ
    (fun z => F (columnResiduePattern refined z))
  rw [selectedResidueSmoothPMF_refinement modulus refined hdiv G V hV hZ hZref] at h
  simp only [selectedResidueSmoothPMF_singleton_residue_mean] at h
  exact h.symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.PhysicalResidueOffsetShift
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

def physicalCubeResidueCoordinates {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (z : Option K × X → ℤ) :
    X → (Unit ⊕ α) → ℤ :=
  fun x i => physicalCubeRootDifferences root D base residue x i +
    (modulus x : ℤ) * physicalCubeRootDifferences root D 0 z x i

theorem physicalCubeRootDifferences_residue {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (z : Option K × X → ℤ) :
    physicalCubeRootDifferences root D base (residueLatticeArray residue modulus z) =
      physicalCubeResidueCoordinates root D base residue modulus z := by
  funext x i
  have hoff : physicalCubeOffset (0 : X → ℤ) x i = 0 := by cases i <;> rfl
  simp only [physicalCubeResidueCoordinates, physicalCubeRootDifferences,
    residueLatticeArray, hoff, zero_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def physicalCubeResidueLaw {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) : PMF (X → (Unit ⊕ α) → ℤ) :=
  (residueSmoothIndexPMF residue modulus hmodulus V hV hZ).map
    (physicalCubeResidueCoordinates root D base residue modulus)

theorem physicalCubeResidueLaw_eq_map {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) :
    (residueSmoothPMF residue modulus hmodulus V hV hZ).map
        (physicalCubeRootDifferences root D base) =
      physicalCubeResidueLaw root D base residue modulus hmodulus V hV hZ := by
  rw [residueSmoothPMF, PMF.map_comp]
  congr 1
  funext z
  exact physicalCubeRootDifferences_residue root D base residue modulus z

theorem physicalCubeResidueLaw_expectation {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) :
    (∑' z, ((residueSmoothPMF residue modulus hmodulus V hV hZ z).toReal : ℂ) *
      φ (physicalCubeRootDifferences root D base z)) =
      ∑' z, ((residueSmoothIndexPMF residue modulus hmodulus V hV hZ z).toReal : ℂ) *
        φ (physicalCubeResidueCoordinates root D base residue modulus z) := by
  rw [residueSmoothPMF_expectation]
  simp_rw [physicalCubeRootDifferences_residue]

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MeasureTheory
open scoped BigOperators Matrix

def physicalCubeIndexCoordinates {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (z : Option K × X → ℤ) : X → (Unit ⊕ α) → ℤ :=
  fun x => physicalCubeCoefficient root D *ᵥ (fun k => z (k, x))

def physicalResidueReconstruct {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ)
    (v : X → (Unit ⊕ α) → ℤ) : X → (Unit ⊕ α) → ℤ :=
  fun x i => physicalCubeRootDifferences root D base residue x i + (modulus x : ℤ) * v x i

theorem physicalCubeResidueCoordinates_index {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (z : Option K × X → ℤ) :
    physicalCubeResidueCoordinates root D base residue modulus z =
      physicalResidueReconstruct root D base residue modulus (physicalCubeIndexCoordinates root D z) := by
  funext x i
  have hzero : physicalCubeOffset (0 : X → ℤ) x i = 0 := by cases i <;> rfl
  simp only [physicalCubeResidueCoordinates, physicalResidueReconstruct,
    physicalCubeIndexCoordinates, physicalCubeRootDifferences, hzero, zero_add,
    Matrix.mulVec, dotProduct]

theorem physicalResidue_index_test_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V))
    (proxy : (X → (Unit ⊕ α) → ℤ) → ℝ) (hg : Integrable proxy Measure.count)
    {ε B : ℝ} (hB : 0 ≤ B)
    (he : (∫ v, |(((residueSmoothIndexPMF residue modulus hmodulus V hV hZ).map
      (physicalCubeIndexCoordinates root D)) v).toReal - proxy v| ∂Measure.count) ≤ ε)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) (hφ : ∀ v, ‖φ v‖ ≤ B) :
    ‖(∑' z, ((residueSmoothPMF residue modulus hmodulus V hV hZ z).toReal : ℂ) *
      φ (physicalCubeRootDifferences root D base z)) -
      ∫ v, (proxy v : ℂ) * φ (physicalResidueReconstruct root D base residue modulus v)
        ∂Measure.count‖ ≤ B * ε := by
  rw [physicalCubeResidueLaw_expectation]
  simp_rw [physicalCubeResidueCoordinates_index]
  exact pmf_image_count_test_error (residueSmoothIndexPMF residue modulus hmodulus V hV hZ)
    (physicalCubeIndexCoordinates root D) proxy hg hB he
    (fun v => φ (physicalResidueReconstruct root D base residue modulus v)) (fun v => hφ _)

theorem selectedResidue_physical_index_test_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (T : Finset (ColumnResiduePattern (Option K) X modulus))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V))
    (proxy : T → (X → (Unit ⊕ α) → ℤ) → ℝ) (hg : ∀ r, Integrable (proxy r) Measure.count)
    (ε : T → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (he : ∀ r : T, (∫ v, |(((residueSmoothIndexPMF
      (boundedColumnResidueRepresentative modulus r.val) modulus hmodulus V hV (hc r)).map
      (physicalCubeIndexCoordinates root D)) v).toReal - proxy r v| ∂Measure.count) ≤ ε r)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) (hφ : ∀ v, ‖φ v‖ ≤ B) :
    ‖(∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) *
      φ (physicalCubeRootDifferences root D base z)) -
      ∑ r : T, (selectedResidueCellWeight modulus T V r : ℂ) *
        ∫ v, (proxy r v : ℂ) * φ (physicalResidueReconstruct root D base
          (boundedColumnResidueRepresentative modulus r.val) modulus v) ∂Measure.count‖ ≤
      B * ∑ r : T, selectedResidueCellWeight modulus T V r * ε r := by
  have h := selectedResidue_bounded_mixture_error modulus hmodulus T V hV hZ hc
    (fun z => φ (physicalCubeRootDifferences root D base z))
    (fun r => ∫ v, (proxy r v : ℂ) * φ (physicalResidueReconstruct root D base
      (boundedColumnResidueRepresentative modulus r.val) modulus v) ∂Measure.count)
    (fun r => B * ε r) (fun r => physicalResidue_index_test_error root D base _ modulus hmodulus
      V hV (hc r) (proxy r) (hg r) hB (he r) φ hφ)
  convert h using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Matrix

def physicalResidueCoordinateMap {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (x : X)
    (z : Option K → ℤ) (i : Unit ⊕ α) : ℤ :=
  physicalCubeRootDifferences root D base residue x i +
    (modulus x : ℤ) * (physicalCubeCoefficient root D *ᵥ z) i

theorem physicalCubeResidueCoordinates_grouped {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) :
    physicalCubeResidueCoordinates root D base residue modulus =
      (fun z x => physicalResidueCoordinateMap root D base residue modulus x (z x)) ∘
        spatialCoordinateArrayEquiv (Option K) X := by
  funext z x i
  unfold physicalCubeResidueCoordinates physicalResidueCoordinateMap
  congr 1
  have hzero : physicalCubeOffset (0 : X → ℤ) x i = 0 := by cases i <;> rfl
  simp only [physicalCubeRootDifferences, hzero, zero_add, Matrix.mulVec, dotProduct,
    spatialCoordinateArrayEquiv, Equiv.coe_fn_mk]

noncomputable def physicalResidueCoordinateLaw {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (x : X) : PMF ((Unit ⊕ α) → ℤ) :=
  (shiftedSmoothProductPMF
    (fun k => residueProfileCenter residue modulus (k, x))
    (fun k => residueProfileWidth modulus V (k, x))
    (fun k => residueProfileWidth_pos modulus V hmodulus hV (k, x))
    (shiftedSmoothProductMass_slice_pos _ _ (residueProfileWidth_pos modulus V hmodulus hV) hZ x)).map
      (physicalResidueCoordinateMap root D base residue modulus x)

theorem physicalCubeResidueLaw_product {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) :
    physicalCubeResidueLaw root D base residue modulus hmodulus V hV hZ =
      dependentProductPMF (physicalResidueCoordinateLaw root D base residue modulus hmodulus V hV hZ) := by
  unfold physicalCubeResidueLaw residueSmoothIndexPMF
  rw [physicalCubeResidueCoordinates_grouped, ← PMF.map_comp,
    shiftedSmoothProductPMF_grouped,
    dependentProductPMF_map]
  rfl

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem physicalSelectedResidue_recenter_test {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (T : Finset (ColumnResiduePattern (Option K) X q))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    (hlarge : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {B Z : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ v, ‖φ v‖ ≤ B) (hZ : 0 < Z) :
    ‖(∑' z, ((selectedResidueSmoothPMF q T V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root D base z)) / (Z : ℂ) -
      (∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑' z, ((smoothProductPMF (residueProfileWidth q V)
          (residueProfileWidth_pos q V hq hV) z).toReal : ℂ) *
            φ (physicalCubeResidueCoordinates root D base (boundedColumnResidueRepresentative q r.val) q z)) /
          (Z : ℂ)‖ ≤
      (B * (24 * (probabilityProfileLipschitz : ℝ) * ∑ z : Option K × X, (q z.2 : ℝ) / V z)) / Z := by
  have h := selectedResidueSmoothPMF_recenter_test q hq T V hV hmass hlarge
    (fun z => φ (physicalCubeRootDifferences root D base z)) hB (fun z => hφ _)
  simp_rw [physicalCubeRootDifferences_residue] at h
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
  exact div_le_div_of_nonneg_right h hZ.le

theorem trimmedSpatial_residue_width_lower {K X : Type*} {W τ ρ : ℝ}
    (hW : 0 ≤ W) (hρ : 0 ≤ ρ) (N q : X → ℕ) (hq : ∀ x, 0 < q x)
    (hsize : ∀ x, 8 * (1 + W) * (q x : ℝ) * ρ ≤ τ * (N x : ℝ))
    (z : Option K × X) :
    ρ ≤ residueProfileWidth q (trimmedSpatialWidths W τ N) z := by
  have h := trimmedSpatial_scale_lower hW hρ N q z.2 (hq z.2) (hsize z.2)
  have he := congrFun (trimmedSpatial_residue_scale (K := K) W τ N q z.2) z.1
  rw [he]
  cases z.1
  · exact h.1
  · exact h.2

theorem physicalSelectedResidue_trimmed_recenter {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (q N : X → ℕ) (hq : ∀ x, 0 < q x) (hN : ∀ x, 0 < N x)
    (T : Finset (ColumnResiduePattern (Option K) X q))
    {W τ ρ : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ)
    (hρ : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (hsize : ∀ x, 8 * (1 + W) * (q x : ℝ) * ρ ≤ τ * (N x : ℝ))
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q T (trimmedSpatialWidths W τ N) z)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {B Z : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ v, ‖φ v‖ ≤ B) (hZ : 0 < Z) :
    let V := trimmedSpatialWidths (K := K) W τ N
    let hV := trimmedSpatialWidths_pos (K := K) hW hτ N hN
    ‖(∑' z, ((selectedResidueSmoothPMF q T V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root D base z)) / (Z : ℂ) -
      (∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑' z, ((smoothProductPMF (residueProfileWidth q V)
          (residueProfileWidth_pos q V hq hV) z).toReal : ℂ) *
            φ (physicalCubeResidueCoordinates root D base (boundedColumnResidueRepresentative q r.val) q z)) /
          (Z : ℂ)‖ ≤
      (B * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option K × X) / ρ)) / Z := by
  intro V hV
  have hρ0 : 0 < ρ := by linarith [probabilityProfileLipschitz_one_le]
  have hw (z : Option K × X) : ρ ≤ residueProfileWidth q V z :=
    trimmedSpatial_residue_width_lower hW hρ0.le N q hq hsize z
  have hratio (z : Option K × X) : (q z.2 : ℝ) / V z ≤ 1 / ρ := by
    have hq0 : (0 : ℝ) < q z.2 := by exact_mod_cast hq z.2
    have h := (le_div_iff₀ hq0).mp (hw z)
    apply (div_le_div_iff₀ (hV z) hρ0).mpr
    linarith
  have hsum : (∑ z : Option K × X, (q z.2 : ℝ) / V z) ≤ Fintype.card (Option K × X) / ρ := by
    apply (Finset.sum_le_sum (fun z _ => hratio z)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  apply (physicalSelectedResidue_recenter_test root D base q hq T V hV hmass
    (fun z => hρ.trans (hw z)) φ hB hφ hZ).trans
  apply div_le_div_of_nonneg_right _ hZ.le
  apply mul_le_mul_of_nonneg_left _ hB
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 24 * (probabilityProfileLipschitz : ℝ) by positivity)

noncomputable def physicalRecenteringScale (K X : Type*) [Fintype K] [Fintype X]
    (B ε : ℝ) : ℝ :=
  8 * (probabilityProfileLipschitz : ℝ) +
    2 * (B * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option K × X))) / ε

theorem physicalSelectedResidue_prescribed_recenter {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (q N : X → ℕ) (hq : ∀ x, 0 < q x) (hN : ∀ x, 0 < N x)
    (T : Finset (ColumnResiduePattern (Option K) X q)) (hT : T.Nonempty)
    {W τ B ε : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hB : 0 ≤ B) (hε : 0 < ε)
    (hsize : ∀ x, 8 * (1 + W) * (q x : ℝ) * physicalRecenteringScale K X B ε ≤ τ * (N x : ℝ)) :
    let V := trimmedSpatialWidths (K := K) W τ N
    let hV := trimmedSpatialWidths_pos (K := K) hW hτ N hN
    ∃ hmass : 0 < ∑' z, selectedResidueSmoothWeight q T V z,
    ∀ (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) (_hφ : ∀ v, ‖φ v‖ ≤ B)
      {Z : ℝ} (_hZ : 0 < Z) (_hZi : Z⁻¹ ≤ 2),
    ‖(∑' z, ((selectedResidueSmoothPMF q T V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root D base z)) / (Z : ℂ) -
      (∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑' z, ((smoothProductPMF (residueProfileWidth q V)
          (residueProfileWidth_pos q V hq hV) z).toReal : ℂ) *
            φ (physicalCubeResidueCoordinates root D base (boundedColumnResidueRepresentative q r.val) q z)) /
          (Z : ℂ)‖ ≤ ε := by
  intro V hV
  let C := B * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option K × X))
  let ρ := physicalRecenteringScale K X B ε
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hρ8 : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ := by
    dsimp only [ρ, physicalRecenteringScale]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (by norm_num) hC) hε.le)
  have hρ0 : 0 < ρ := by linarith [probabilityProfileLipschitz_one_le]
  have hw (z : Option K × X) : 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z :=
    hρ8.trans (trimmedSpatial_residue_width_lower hW hρ0.le N q hq hsize z)
  have hc (r : T) : 0 < ∑' z, residueSmoothWeight (columnResidueRepresentative q r.val) q V z := by
    rw [← residueSmoothWeight_mass _ q hq V hV]
    exact shiftedSmoothProductMass_pos_of_large _ _ hw
  have hmass := selectedResidueSmoothWeight_mass_pos q T hT V hV hc
  refine ⟨hmass, ?_⟩
  intro φ hφ Z hZ hZi
  apply (physicalSelectedResidue_trimmed_recenter root D base q N hq hN T hW hτ hρ8 hsize
    hmass φ hB hφ hZ).trans
  have hpart : 2 * C / ε ≤ ρ := by
    dsimp only [ρ, physicalRecenteringScale, C]
    exact le_add_of_nonneg_left (by positivity)
  have hbudget : 2 * C / ρ ≤ ε := by
    apply (div_le_iff₀ hρ0).mpr
    simpa only [mul_comm ρ ε] using (div_le_iff₀ hε).mp hpart
  calc
    _ = (C / ρ) * Z⁻¹ := by dsimp only [C]; ring
    _ ≤ (C / ρ) * 2 := mul_le_mul_of_nonneg_left hZi (div_nonneg hC hρ0.le)
    _ = 2 * C / ρ := by ring
    _ ≤ ε := hbudget

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

def physicalResidueReconstruction {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (v : X → (Unit ⊕ α) → ℤ) :
    X → (Unit ⊕ α) → ℤ :=
  fun d i => physicalCubeRootDifferences root D base residue d i + (q d : ℤ) * v d i

theorem physicalResidueReconstruction_centered {K X α : Type*} [Fintype K]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ) (z : Option K × X → ℤ) :
    physicalResidueReconstruction root D base residue q (centeredPhysicalCubeMap root D z) =
      physicalCubeResidueCoordinates root D base residue q z := by
  rw [centeredPhysicalCubeMap_eq]
  rfl

theorem smoothPhysicalResidue_finite_expectation {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ)
    (Q : Option K × X → ℝ) (hQ : ∀ z, 0 < Q z)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) :
    (∑' z, ((smoothProductPMF Q hQ z).toReal : ℂ) *
      φ (physicalCubeResidueCoordinates root D base residue q z)) =
    ∑ v ∈ centeredPhysicalCubeWindow root D Q,
      (((smoothProductPMF Q hQ).map (centeredPhysicalCubeMap root D) v).toReal : ℂ) *
        φ (physicalResidueReconstruction root D base residue q v) := by
  classical
  have h := pmf_image_finite_expectation (smoothProductPMF Q hQ)
    (rectangularWeightIndices 0 Q 1) (smoothProductPMF_toReal_zero_off Q hQ)
    (centeredPhysicalCubeMap root D) (centeredPhysicalCubeWindow root D Q)
    (centeredPhysicalCubeMap_mem_window root D Q)
    (fun v => φ (physicalResidueReconstruction root D base residue q v))
  simpa only [physicalResidueReconstruction_centered] using h

theorem smoothPhysicalResidue_site_error {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (residue : Option K × X → ℤ) (q : X → ℕ)
    (Q : Option K × X → ℝ) (hQ : ∀ z, 0 < Q z)
    (ψ φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {A E : ℝ} (hA : 0 < A)
    (he : ∀ v ∈ centeredPhysicalCubeWindow root D Q,
      ‖((A * (((smoothProductPMF Q hQ).map (centeredPhysicalCubeMap root D)) v).toReal : ℝ) : ℂ) -
        ψ v‖ ≤ E) :
    ‖(∑' z, ((smoothProductPMF Q hQ z).toReal : ℂ) *
        φ (physicalCubeResidueCoordinates root D base residue q z)) -
      ∑ v ∈ centeredPhysicalCubeWindow root D Q,
        (ψ v / (A : ℂ)) * φ (physicalResidueReconstruction root D base residue q v)‖ ≤
      (E / A) * ∑ v ∈ centeredPhysicalCubeWindow root D Q,
        ‖φ (physicalResidueReconstruction root D base residue q v)‖ := by
  classical
  have h := pmf_image_finite_test_error (smoothProductPMF Q hQ)
    (rectangularWeightIndices 0 Q 1) (smoothProductPMF_toReal_zero_off Q hQ)
    (centeredPhysicalCubeMap root D) (centeredPhysicalCubeWindow root D Q)
    (centeredPhysicalCubeMap_mem_window root D Q) ψ
    (fun v => φ (physicalResidueReconstruction root D base residue q v)) hA he
  simpa only [physicalResidueReconstruction_centered] using h

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem physicalSelectedResidue_width_recenter {K X α : Type*} [Fintype K] [Fintype X]
    (root : K → ℤ) (D : Matrix α K ℤ) (base : X → ℤ)
    (q : X → ℕ) (hq : ∀ x, 0 < q x) (T : Finset (ColumnResiduePattern (Option K) X q))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hmass : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
    {ρ : ℝ} (hρ : 8 * (probabilityProfileLipschitz : ℝ) ≤ ρ)
    (hwidth : ∀ z, ρ ≤ residueProfileWidth q V z)
    (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) {B Z : ℝ}
    (hB : 0 ≤ B) (hφ : ∀ v, ‖φ v‖ ≤ B) (hZ : 0 < Z) :
    ‖(∑' z, ((selectedResidueSmoothPMF q T V hV hmass z).toReal : ℂ) *
        φ (physicalCubeRootDifferences root D base z)) / (Z : ℂ) -
      (∑ r : T, (selectedResidueCellWeight q T V r : ℂ) *
        ∑' z, ((smoothProductPMF (residueProfileWidth q V)
          (residueProfileWidth_pos q V hq hV) z).toReal : ℂ) *
            φ (physicalCubeResidueCoordinates root D base (boundedColumnResidueRepresentative q r.val) q z)) /
          (Z : ℂ)‖ ≤
      (B * (24 * (probabilityProfileLipschitz : ℝ) * Fintype.card (Option K × X) / ρ)) / Z := by
  have hρ0 : 0 < ρ := by linarith [probabilityProfileLipschitz_one_le]
  have hratio (z : Option K × X) : (q z.2 : ℝ) / V z ≤ 1 / ρ := by
    have hq0 : (0 : ℝ) < q z.2 := by exact_mod_cast hq z.2
    have h := (le_div_iff₀ hq0).mp (hwidth z)
    apply (div_le_div_iff₀ (hV z) hρ0).mpr
    linarith
  have hsum : (∑ z : Option K × X, (q z.2 : ℝ) / V z) ≤ Fintype.card (Option K × X) / ρ := by
    apply (Finset.sum_le_sum (fun z _ => hratio z)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
  apply (physicalSelectedResidue_recenter_test root D base q hq T V hV hmass
    (fun z => hρ.trans (hwidth z)) φ hB hφ hZ).trans
  apply div_le_div_of_nonneg_right _ hZ.le
  apply mul_le_mul_of_nonneg_left _ hB
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 24 * (probabilityProfileLipschitz : ℝ) by positivity)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Matrix

def physicalResidueOffsetShift {K X α : Type*} [Fintype K]
    (root root₀ : K → ℤ) (D D₀ : Matrix α K ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) : X → (Unit ⊕ α) → ℤ :=
  fun d => residueMatrixShift (physicalCubeCoefficient root D) (physicalCubeCoefficient root₀ D₀)
    (q d) (fun k => r (k, d))

theorem physicalResidueOffsetShift_mem {K X α : Type*} [Fintype K] [Fintype α]
    (root root₀ : K → ℤ) (D D₀ : Matrix α K ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ d, 0 < q d) (m : ℕ)
    (hres : ∀ d, integerResidueMatrix (physicalCubeCoefficient root D) (q d * m) =
      integerResidueMatrix (physicalCubeCoefficient root₀ D₀) (q d * m)) (d : X) :
    physicalResidueOffsetShift root root₀ D D₀ r q d ∈ integerScalarLattice (Unit ⊕ α) (m : ℤ) :=
  (residueMatrixShift_spec _ _ (q d) m (hq d) (hres d) (fun k => r (k, d))).2

theorem physicalResidueReconstruction_offset_shift {K X α : Type*} [Fintype K] [Fintype α]
    (root root₀ : K → ℤ) (D D₀ : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ d, 0 < q d) (m : ℕ)
    (hres : ∀ d, integerResidueMatrix (physicalCubeCoefficient root D) (q d * m) =
      integerResidueMatrix (physicalCubeCoefficient root₀ D₀) (q d * m))
    (v : X → (Unit ⊕ α) → ℤ) :
    physicalResidueReconstruction root D base r q v =
      physicalResidueReconstruction root₀ D₀ base r q
        (v + physicalResidueOffsetShift root root₀ D D₀ r q) := by
  funext d i
  have hs := (residueMatrixShift_spec _ _ (q d) m (hq d) (hres d) (fun k => r (k, d))).1 i
  change (q d : ℤ) * physicalResidueOffsetShift root root₀ D D₀ r q d i = _ at hs
  change physicalCubeOffset base d i +
      (physicalCubeCoefficient root D *ᵥ (fun k => r (k, d))) i + (q d : ℤ) * v d i =
    physicalCubeOffset base d i +
      (physicalCubeCoefficient root₀ D₀ *ᵥ (fun k => r (k, d))) i +
        (q d : ℤ) * (v d i + physicalResidueOffsetShift root root₀ D D₀ r q d i)
  rw [mul_add, hs, Matrix.sub_mulVec, Pi.sub_apply]
  ring

theorem physicalResidueOffsetShift_bound {K X α : Type*} [Fintype K] [Fintype α]
    (root root₀ : K → ℤ) (D D₀ : Matrix α K ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ d, 0 < q d) (m : ℕ)
    (hres : ∀ d, integerResidueMatrix (physicalCubeCoefficient root D) (q d * m) =
      integerResidueMatrix (physicalCubeCoefficient root₀ D₀) (q d * m))
    (hr : ∀ k d, |(r (k, d) : ℝ)| ≤ q d) (d : X) (i : Unit ⊕ α) :
    |(physicalResidueOffsetShift root root₀ D D₀ r q d i : ℝ)| ≤
      ∑ k, |((physicalCubeCoefficient root D i k - physicalCubeCoefficient root₀ D₀ i k : ℤ) : ℝ)| :=
  residueMatrixShift_bound _ _ (q d) m (hq d) (hres d) (fun k => r (k, d)) (fun k => hr k d) i

theorem physicalResidue_test_reference_offset {K X α : Type*} [Fintype K] [Fintype α]
    (root root₀ : K → ℤ) (D D₀ : Matrix α K ℤ) (base : X → ℤ)
    (r : Option K × X → ℤ) (q : X → ℕ) (hq : ∀ d, 0 < q d) (m : ℕ)
    (hres : ∀ d, integerResidueMatrix (physicalCubeCoefficient root D) (q d * m) =
      integerResidueMatrix (physicalCubeCoefficient root₀ D₀) (q d * m))
    (mass : (X → (Unit ⊕ α) → ℤ) → ℝ) (φ : (X → (Unit ⊕ α) → ℤ) → ℂ) :
    (∑' v, (mass v : ℂ) * φ (physicalResidueReconstruction root D base r q v)) =
      ∑' v, (mass (v - physicalResidueOffsetShift root root₀ D D₀ r q) : ℂ) *
        φ (physicalResidueReconstruction root₀ D₀ base r q v) := by
  simp_rw [physicalResidueReconstruction_offset_shift root root₀ D D₀ base r q hq m hres]
  have h := (Equiv.addRight (physicalResidueOffsetShift root root₀ D D₀ r q)).tsum_eq
    (fun v => (mass (v - physicalResidueOffsetShift root root₀ D D₀ r q) : ℂ) *
      φ (physicalResidueReconstruction root₀ D₀ base r q v))
  simpa using h

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PositiveDensityNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {B K I : Type*} [Fintype K] [Fintype I]
variable (A : Finset B) (hA : A.Nonempty)
variable (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
variable (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)

noncomputable def selectedJointDensityMass (D : B → (K × I → ℤ) → ℝ) : ℝ :=
  𝔼 a ∈ A, selectedResidueDensityMass modulus T W (D a)

noncomputable def selectedJointReference :
    FiniteProbabilityWeights (A × rectangularWeightIndices 0 W 1) :=
  (FiniteProbabilityWeights.uniformFinset A hA).prod (selectedResidueFiniteLaw modulus T W hW hZ)

theorem selectedJointReference_densityMass (D : B → (K × I → ℤ) → ℝ) :
    (selectedJointReference A hA modulus T W hW hZ).mean (fun z => D z.1.val z.2.val) =
      selectedJointDensityMass A modulus T W D := by
  rw [selectedJointReference, FiniteProbabilityWeights.mean_prod]
  simp_rw [selectedResidueFiniteLaw_densityMass]
  exact FiniteProbabilityWeights.uniformFinset_mean A hA
    (fun a => selectedResidueDensityMass modulus T W (D a))

include hA in
theorem selectedJointDensityMass_bounds (D : B → (K × I → ℤ) → ℝ) {a b : ℝ}
    (hD : ∀ x, selectedResidueDensityMass modulus T W (D x) ∈ Set.Icc a b) :
    selectedJointDensityMass A modulus T W D ∈ Set.Icc a b := by
  rw [selectedJointDensityMass, ← FiniteProbabilityWeights.uniformFinset_mean A hA]
  exact (FiniteProbabilityWeights.uniformFinset A hA).mean_mem_Icc _ (fun x => hD x.val)

include hA in
theorem selectedJointDensityMass_close (D : B → (K × I → ℤ) → ℝ) {ε : ℝ}
    (hD : ∀ x, |selectedResidueDensityMass modulus T W (D x)-1| ≤ ε) :
    |selectedJointDensityMass A modulus T W D-1| ≤ ε := by
  rw [selectedJointDensityMass, ← FiniteProbabilityWeights.uniformFinset_mean A hA]
  exact (FiniteProbabilityWeights.uniformFinset A hA).abs_mean_sub_const_le _ 1 ε (fun x => hD x.val)

noncomputable def selectedJointFiniteLaw (D : B → (K × I → ℤ) → ℝ)
    (hD0 : ∀ a z, 0 ≤ D a z) (hD : 0 < selectedJointDensityMass A modulus T W D) :
    FiniteProbabilityWeights (A × rectangularWeightIndices 0 W 1) :=
  (selectedJointReference A hA modulus T W hW hZ).reweightPositive
    (fun z => D z.1.val z.2.val) (fun z => hD0 z.1.val z.2.val)
    (by rw [selectedJointReference_densityMass]; exact hD)

theorem selectedJointFiniteLaw_weight (D : B → (K × I → ℤ) → ℝ)
    (hD0 : ∀ a z, 0 ≤ D a z) (hD : 0 < selectedJointDensityMass A modulus T W D)
    (z : A × rectangularWeightIndices 0 W 1) :
    (selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).weight z =
      (A.card : ℝ)⁻¹ * (selectedResidueSmoothPMF modulus T W hW hZ z.2.val).toReal *
        D z.1.val z.2.val / selectedJointDensityMass A modulus T W D := by
  rw [selectedJointFiniteLaw, FiniteProbabilityWeights.reweightPositive_weight,
    selectedJointReference_densityMass, selectedResidueSmoothPMF_toReal]
  simp only [selectedJointReference, FiniteProbabilityWeights.prod,
    FiniteProbabilityWeights.uniformFinset, FiniteProbabilityWeights.uniform, Fintype.card_coe,
    selectedResidueFiniteLaw, finiteSupportProbability]

theorem selectedJointFiniteLaw_complexMean (D : B → (K × I → ℤ) → ℝ)
    (hD0 : ∀ a z, 0 ≤ D a z) (hD : 0 < selectedJointDensityMass A modulus T W D)
    (f : B → (K × I → ℤ) → ℂ) :
    (selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).complexMean
      (fun z => f z.1.val z.2.val) =
      (selectedJointReference A hA modulus T W hW hZ).normalizedDensityTest
        (fun z => D z.1.val z.2.val) (fun z => f z.1.val z.2.val) := by
  rw [selectedJointFiniteLaw, FiniteProbabilityWeights.reweightPositive_complexMean_eq_normalizedDensityTest]

theorem selectedJointFiniteLaw_local_comparison (D : B → (K × I → ℤ) → ℝ)
    (hD0 : ∀ a z, 0 ≤ D a z) (hD : 0 < selectedJointDensityMass A modulus T W D)
    (hlocal : ∀ a, 0 < selectedResidueDensityMass modulus T W (D a))
    (f : B → (K × I → ℤ) → ℂ) (hf : ∀ a z, ‖f a z‖ ≤ 1) {ε : ℝ}
    (hclose : ∀ a, |selectedResidueDensityMass modulus T W (D a)-1| ≤ ε) :
    ‖(selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).complexMean
        (fun z => f z.1.val z.2.val) -
      (𝔼 a ∈ A, ∑' z, ((selectedResidueDensityPMF modulus T W hW hZ (D a) (hD0 a) (hlocal a) z).toReal : ℂ) *
        f a z)‖ ≤ 2*ε := by
  let p := FiniteProbabilityWeights.uniformFinset A hA
  let q := selectedResidueFiniteLaw modulus T W hW hZ
  have h := p.joint_normalization_compare q (fun z => D z.1.val z.2.val)
    (fun z => hD0 z.1.val z.2.val)
    (fun a => by
      change 0 < q.mean (fun y => D a.val y.val)
      rw [selectedResidueFiniteLaw_densityMass modulus T W hW hZ (D a.val)]
      exact hlocal a.val)
    (by change 0 < (selectedJointReference A hA modulus T W hW hZ).mean _
        rw [selectedJointReference_densityMass]; exact hD)
    (fun z => f z.1.val z.2.val) (fun z => hf z.1.val z.2.val)
    (fun a => by
      change |q.mean (fun y => D a.val y.val)-1| ≤ ε
      rw [selectedResidueFiniteLaw_densityMass modulus T W hW hZ (D a.val)]
      exact hclose a.val)
  rw [selectedJointFiniteLaw_complexMean]
  change ‖(p.prod q).normalizedDensityTest _ _ - _‖ ≤ _
  have he (a : B) := selectedResidueDensityPMF_normalizedDensityTest modulus T W hW hZ
    (D a) (hD0 a) (hlocal a) (f a)
  have hm := FiniteProbabilityWeights.uniformFinset_complexMean A hA
    (fun a => q.normalizedDensityTest (fun z => D a z.val) (fun z => f a z.val))
  dsimp only [p] at h
  rw [hm] at h
  simpa only [he] using h

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

namespace FiniteProbabilityWeights

theorem prod_reweightPositive_mean_le_of_conditional
    {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (D : X × Y → ℝ) (hD0 : ∀ z, 0 ≤ D z)
    (hglobal : 0 < (p.prod q).mean D)
    (hlocal : ∀ x, 0 < q.mean (fun y => D (x, y)))
    (f : X × Y → ℝ) {ε : ℝ}
    (hbound : ∀ x,
      (q.reweightPositive (fun y => D (x, y)) (fun y => hD0 (x, y)) (hlocal x)).mean
        (fun y => f (x, y)) ≤ ε) :
    ((p.prod q).reweightPositive D hD0 hglobal).mean f ≤ ε := by
  have hraw (x) : q.mean (fun y => D (x, y) * f (x, y)) ≤
      ε * q.mean (fun y => D (x, y)) := by
    exact (div_le_iff₀ (hlocal x)).mp (by simpa only [reweightPositive_mean] using hbound x)
  rw [reweightPositive_mean]
  apply (div_le_iff₀ hglobal).mpr
  rw [mean_prod, mean_prod]
  calc
    _ ≤ p.mean (fun x => ε * q.mean (fun y => D (x, y))) := p.mean_mono hraw
    _ = _ := by
      change (∑ x, p.weight x * (ε * q.mean (fun y => D (x, y)))) =
        ε * ∑ x, p.weight x * q.mean (fun y => D (x, y))
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

end FiniteProbabilityWeights

theorem selectedJointFiniteLaw_conditional_event_le
    {B K I : Type*} [Fintype K] [Fintype I]
    (A : Finset B) (hA : A.Nonempty)
    (modulus : I → ℕ) (cells : Finset (ColumnResiduePattern K I modulus))
    (width : K × I → ℝ) (hwidth : ∀ z, 0 < width z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells width z)
    (D : B → (K × I → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
    (hD : 0 < selectedJointDensityMass A modulus cells width D)
    (hlocal : ∀ a, 0 < selectedResidueDensityMass modulus cells width (D a))
    (event : B → (K × I → ℤ) → Prop) {ε : ℝ}
    (hbound : ∀ a,
      (∑' z, (selectedResidueDensityPMF modulus cells width hwidth hZ
        (D a) (hD0 a) (hlocal a) z).toReal * (if event a z then 1 else 0)) ≤ ε) :
    (selectedJointFiniteLaw A hA modulus cells width hwidth hZ D hD0 hD).mean
      (fun z => if event z.1.val z.2.val then 1 else 0) ≤ ε := by
  let p := FiniteProbabilityWeights.uniformFinset A hA
  let q := selectedResidueFiniteLaw modulus cells width hwidth hZ
  have hlocal' (a : A) : 0 < q.mean (fun z => D a.val z.val) := by
    rw [selectedResidueFiniteLaw_densityMass]
    exact hlocal a.val
  have hglobal : 0 < (p.prod q).mean (fun z => D z.1.val z.2.val) := by
    change 0 < (selectedJointReference A hA modulus cells width hwidth hZ).mean _
    rw [selectedJointReference_densityMass]
    exact hD
  apply FiniteProbabilityWeights.prod_reweightPositive_mean_le_of_conditional p q
    (fun z => D z.1.val z.2.val) (fun z => hD0 z.1.val z.2.val) hglobal hlocal'
    (fun z => if event z.1.val z.2.val then 1 else 0)
  intro a
  change (selectedResidueTiltedFiniteLaw modulus cells width hwidth hZ
    (D a.val) (hD0 a.val) (hlocal a.val)).mean (fun z => if event a.val z.val then 1 else 0) ≤ ε
  rw [selectedResidueTiltedFiniteLaw_mean modulus cells width hwidth hZ (D a.val)
    (hD0 a.val) (hlocal a.val) (fun z => if event a.val z then 1 else 0)]
  exact hbound a.val

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem selectedJointDensityMass_smooth_mass_pos
    {B K I : Type*} [Fintype K] [Fintype I]
    (bases : Finset B) (modulus : I → ℕ)
    (cells : Finset (ColumnResiduePattern K I modulus))
    (W : K × I → ℝ) (D : B → (K × I → ℤ) → ℝ)
    (hD : 0 < selectedJointDensityMass bases modulus cells W D) :
    0 < ∑' z, selectedResidueSmoothWeight modulus cells W z := by
  have hn : 0 ≤ ∑' z, selectedResidueSmoothWeight modulus cells W z :=
    tsum_nonneg (selectedResidueSmoothWeight_nonneg modulus cells W)
  by_contra h
  have hz : (∑' z, selectedResidueSmoothWeight modulus cells W z) = 0 :=
    le_antisymm (le_of_not_gt h) hn
  have he : selectedJointDensityMass bases modulus cells W D = 0 := by
    simp [selectedJointDensityMass, selectedResidueDensityMass, finiteDensityMass, hz]
  exact (ne_of_gt hD) he

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {B K I : Type*} [Fintype K] [Fintype I]
variable (A : Finset B) (hA : A.Nonempty)
variable (modulus : I → ℕ) (cells : Finset (ColumnResiduePattern K I modulus))
variable (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus cells W z)
variable (D : B → (K × I → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
variable (hD : 0 < selectedJointDensityMass A modulus cells W D)

theorem selectedJointFiniteLaw_mass_le_reference
    {a C : ℝ} (ha : 0 < a)
    (hmass : a ≤ selectedJointDensityMass A modulus cells W D)
    (hcap : ∀ z : A × rectangularWeightIndices 0 W 1, D z.1.val z.2.val ≤ C)
    (F : Finset (A × rectangularWeightIndices 0 W 1)) :
    (selectedJointFiniteLaw A hA modulus cells W hW hZ D hD0 hD).mass F ≤
      (C / a) * (selectedJointReference A hA modulus cells W hW hZ).mass F := by
  let p := selectedJointReference A hA modulus cells W hW hZ
  let φ := fun z : A × rectangularWeightIndices 0 W 1 => if z ∈ F then (1 : ℝ) else 0
  have hφ : ∀ z, 0 ≤ φ z := fun z => by dsimp only [φ]; split_ifs <;> norm_num
  have hcapMean : p.mean (fun z => D z.1.val z.2.val * φ z) ≤ C * p.mean φ := by
    rw [← p.mean_const_mul]
    exact p.mean_mono fun z => mul_le_mul_of_nonneg_right (hcap z) (hφ z)
  have hm : a ≤ p.mean (fun z => D z.1.val z.2.val) := by
    simpa only [p, selectedJointReference_densityMass] using hmass
  have hp : 0 < p.mean (fun z => D z.1.val z.2.val) := ha.trans_le hm
  have h := p.reweightPositive_test_le (fun z => D z.1.val z.2.val)
    (fun z => hD0 z.1.val z.2.val) hp φ hφ (C := C) (ε := 0) ha hm (by simpa using hcapMean)
  simpa only [selectedJointFiniteLaw, φ, FiniteProbabilityWeights.mean_indicator,
    add_zero, div_mul_eq_mul_div, p] using h

theorem selectedJointReference_retained_mass
    {C ρ : ℝ} (hC : 0 < C)
    (hmass : (1 / 2 : ℝ) ≤ selectedJointDensityMass A modulus cells W D)
    (hcap : ∀ z : A × rectangularWeightIndices 0 W 1, D z.1.val z.2.val ≤ C)
    (F : Finset (A × rectangularWeightIndices 0 W 1))
    (hF : ρ < (selectedJointFiniteLaw A hA modulus cells W hW hZ D hD0 hD).mass F) :
    ρ / (2 * C) < (selectedJointReference A hA modulus cells W hW hZ).mass F := by
  have h := selectedJointFiniteLaw_mass_le_reference A hA modulus cells W hW hZ D hD0 hD
    (by norm_num : (0 : ℝ) < 1 / 2) hmass hcap F
  apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hC)).mpr
  have h' := hF.trans_le h
  convert h' using 1; ring

theorem selectedJointReference_retained_exp_mass
    {P Q : ℝ}
    (hmass : (1 / 2 : ℝ) ≤ selectedJointDensityMass A modulus cells W D)
    (hcap : ∀ z : A × rectangularWeightIndices 0 W 1,
      D z.1.val z.2.val ≤ Real.exp P)
    (F : Finset (A × rectangularWeightIndices 0 W 1))
    (hF : Real.exp (-Q) <
      (selectedJointFiniteLaw A hA modulus cells W hW hZ D hD0 hD).mass F) :
    Real.exp (-(Q + P + 1)) <
      (selectedJointReference A hA modulus cells W hW hZ).mass F := by
  have ht := selectedJointReference_retained_mass A hA modulus cells W hW hZ
    D hD0 hD (Real.exp_pos P) hmass hcap F hF
  apply lt_of_le_of_lt _ ht
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.exp_pos P))).mpr
  calc
    Real.exp (-(Q + P + 1)) * (2 * Real.exp P) =
        2 * (Real.exp (-(Q + P + 1)) * Real.exp P) := by ring
    _ = 2 * Real.exp (-(Q + 1)) := by rw [← Real.exp_add]; congr 2; ring
    _ ≤ Real.exp 1 * Real.exp (-(Q + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (-Q) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {B K I Y : Type*} [Fintype K] [Fintype I] [Fintype Y]
variable (A : Finset B) (hA : A.Nonempty)
variable (modulus : I → ℕ) (T : Finset (ColumnResiduePattern K I modulus))
variable (W : K × I → ℝ) (hW : ∀ z, 0 < W z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T W z)
variable (D : B → (K × I → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
variable (hD : 0 < selectedJointDensityMass A modulus T W D)

theorem selectedJointFiniteLaw_weighted_expectation (f : B → (K × I → ℤ) → ℂ) :
    (selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD).complexMean
      (fun z => f z.1.val z.2.val) =
      (𝔼 a ∈ A, ∑' z, ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ) *
        (f a z * (D a z : ℂ))) / (selectedJointDensityMass A modulus T W D : ℂ) := by
  rw [selectedJointFiniteLaw_complexMean, FiniteProbabilityWeights.normalizedDensityTest,
    selectedJointReference_densityMass, selectedJointReference,
    FiniteProbabilityWeights.complexMean_prod]
  rw [FiniteProbabilityWeights.uniformFinset_complexMean A hA
    (fun a => (selectedResidueFiniteLaw modulus T W hW hZ).complexMean
      (fun z => (D a z.val : ℂ) * f a z.val))]
  congr 1
  apply Finset.expect_congr rfl
  intro a _
  rw [selectedResidueFiniteLaw_complexMean modulus T W hW hZ
    (fun z => (D a z : ℂ) * f a z)]
  apply tsum_congr
  intro z
  ring

noncomputable def selectedJointTupleLaw (p : FiniteProbabilityWeights Y) :
    FiniteProbabilityWeights (Y × (A × rectangularWeightIndices 0 W 1)) :=
  p.prod (selectedJointFiniteLaw A hA modulus T W hW hZ D hD0 hD)

theorem selectedJointTupleLaw_complexMean (p : FiniteProbabilityWeights Y)
    (f : Y → B → (K × I → ℤ) → ℂ) :
    (selectedJointTupleLaw A hA modulus T W hW hZ D hD0 hD p).complexMean
      (fun z => f z.1 z.2.1.val z.2.2.val) =
      𝔼 a ∈ A, p.complexMean (fun y => ∑' z,
        ((selectedResidueSmoothPMF modulus T W hW hZ z).toReal : ℂ) *
          (f y a z * (D a z : ℂ))) / (selectedJointDensityMass A modulus T W D : ℂ) := by
  have hdiv (g : Y → ℂ) (z : ℂ) :
      p.complexMean (fun y => g y / z) = p.complexMean g / z := by
    simp only [FiniteProbabilityWeights.complexMean, mul_div_assoc, Finset.sum_div]
  rw [selectedJointTupleLaw, FiniteProbabilityWeights.complexMean_prod]
  simp_rw [selectedJointFiniteLaw_weighted_expectation]
  rw [hdiv, p.complexMean_finset_expect]
  simp only [Finset.expect_eq_sum_div_card, Finset.sum_div, div_div, mul_comm]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {B K X : Type*} [Fintype K] [Fintype X]
variable (A : Finset B) (hA : A.Nonempty)
variable (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
variable (T : Finset (ColumnResiduePattern K X modulus))
variable (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
variable (hc : ∀ r : T, 0 < shiftedSmoothProductMass
  (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus)
  (residueProfileWidth modulus V))

theorem selectedJointReference_residue_expectation (f : B → (K × X → ℤ) → ℂ) :
    (selectedJointReference A hA modulus T V hV hZ).complexMean
      (fun z => f z.1.val z.2.val) =
      𝔼 a ∈ A, ∑ r : T,
        (((∑' y, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V y) /
          (∑' y, selectedResidueSmoothWeight modulus T V y) : ℝ) : ℂ) *
        ∑' z, ((residueSmoothIndexPMF (columnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal : ℂ) *
          f a (residueLatticeArray (columnResidueRepresentative modulus r.val) modulus z) := by
  rw [selectedJointReference, FiniteProbabilityWeights.complexMean_prod]
  simp_rw [selectedResidueFiniteLaw_complexMean]
  rw [FiniteProbabilityWeights.uniformFinset_complexMean A hA
    (fun a => ∑' z, ((selectedResidueSmoothPMF modulus T V hV hZ z).toReal : ℂ) * f a z)]
  simp_rw [selectedResidueSmoothPMF_mixture modulus hmodulus T V hV hZ hc,
    residueSmoothPMF_expectation]

theorem selectedJointFiniteLaw_residue_expectation (density : B → (K × X → ℤ) → ℝ)
    (hdensity : ∀ a z, 0 ≤ density a z)
    (hmass : 0 < selectedJointDensityMass A modulus T V density)
    (f : B → (K × X → ℤ) → ℂ) :
    (selectedJointFiniteLaw A hA modulus T V hV hZ density hdensity hmass).complexMean
      (fun z => f z.1.val z.2.val) =
      (𝔼 a ∈ A, ∑ r : T,
        (((∑' y, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V y) /
          (∑' y, selectedResidueSmoothWeight modulus T V y) : ℝ) : ℂ) *
        ∑' z, ((residueSmoothIndexPMF (columnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal : ℂ) *
          ((density a (residueLatticeArray (columnResidueRepresentative modulus r.val) modulus z) : ℂ) *
            f a (residueLatticeArray (columnResidueRepresentative modulus r.val) modulus z))) /
        (selectedJointDensityMass A modulus T V density : ℂ) := by
  rw [selectedJointFiniteLaw_complexMean, FiniteProbabilityWeights.normalizedDensityTest,
    selectedJointReference_densityMass,
    selectedJointReference_residue_expectation A hA modulus hmodulus T V hV hZ hc
      (fun a z => (density a z : ℂ) * f a z)]

namespace BooleanCubeKernel

theorem selectedJointFiniteLaw_physical_cube {B K X α : Type*} [Fintype K] [Fintype X]
    (A : Finset B) (hA : A.Nonempty) (base : B → X → ℤ)
    (root : K → ℤ) (D : Matrix α K ℤ)
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (T : Finset (ColumnResiduePattern (Option K) X modulus))
    (V : Option K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V))
    (density : B → (Option K × X → ℤ) → ℝ) (hdensity : ∀ a z, 0 ≤ density a z)
    (hmass : 0 < selectedJointDensityMass A modulus T V density)
    (φ : B → (X → (Unit ⊕ α) → ℤ) → ℂ) :
    (selectedJointFiniteLaw A hA modulus T V hV hZ density hdensity hmass).complexMean
      (fun z => φ z.1.val (physicalCubeRootDifferences root D (base z.1.val) z.2.val)) =
      (𝔼 a ∈ A, ∑ r : T,
        (((∑' y, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V y) /
          (∑' y, selectedResidueSmoothWeight modulus T V y) : ℝ) : ℂ) *
        ∑' z, ((residueSmoothIndexPMF (columnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal : ℂ) *
          ((density a (residueLatticeArray (columnResidueRepresentative modulus r.val) modulus z) : ℂ) *
            φ a (physicalCubeResidueCoordinates root D (base a)
              (columnResidueRepresentative modulus r.val) modulus z))) /
        (selectedJointDensityMass A modulus T V density : ℂ) := by
  simpa only [physicalCubeRootDifferences_residue] using
    selectedJointFiniteLaw_residue_expectation A hA modulus hmodulus T V hV hZ hc
      density hdensity hmass (fun a z => φ a (physicalCubeRootDifferences root D (base a) z))

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def residueCoordinateProductLaw {K X : Type*} [Fintype K] [Fintype X]
    (residue : K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) : PMF (X → K → ℤ) :=
  dependentProductPMF (fun x => shiftedSmoothProductPMF
    (fun k => residueProfileCenter residue modulus (k, x))
    (fun k => residueProfileWidth modulus V (k, x))
    (fun k => residueProfileWidth_pos modulus V hmodulus hV (k, x))
    (shiftedSmoothProductMass_slice_pos _ _ (residueProfileWidth_pos modulus V hmodulus hV) hZ x))

theorem residueSmoothIndexPMF_grouped {K X : Type*} [Fintype K] [Fintype X]
    (residue : K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) :
    (residueSmoothIndexPMF residue modulus hmodulus V hV hZ).map (spatialCoordinateArrayEquiv K X) =
      residueCoordinateProductLaw residue modulus hmodulus V hV hZ :=
  shiftedSmoothProductPMF_grouped _ _ (residueProfileWidth_pos modulus V hmodulus hV) hZ

theorem residueSmoothIndexPMF_grouped_expectation {K X : Type*} [Fintype K] [Fintype X]
    (residue : K × X → ℤ) (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue modulus)
      (residueProfileWidth modulus V)) (φ : (K × X → ℤ) → ℂ) :
    (∑' z, ((residueSmoothIndexPMF residue modulus hmodulus V hV hZ z).toReal : ℂ) * φ z) =
      ∑' z, ((residueCoordinateProductLaw residue modulus hmodulus V hV hZ z).toReal : ℂ) *
        φ ((spatialCoordinateArrayEquiv K X).symm z) :=
  shiftedSmoothProductPMF_grouped_expectation _ _ (residueProfileWidth_pos modulus V hmodulus hV) hZ φ

theorem selectedJointFiniteLaw_grouped_expectation {B K X : Type*} [Fintype K] [Fintype X]
    (A : Finset B) (hA : A.Nonempty)
    (modulus : X → ℕ) (hmodulus : ∀ x, 0 < modulus x)
    (T : Finset (ColumnResiduePattern K X modulus))
    (V : K × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)
    (hc : ∀ r : T, 0 < shiftedSmoothProductMass
      (residueProfileCenter (columnResidueRepresentative modulus r.val) modulus)
      (residueProfileWidth modulus V))
    (density : B → (K × X → ℤ) → ℝ) (hdensity : ∀ a z, 0 ≤ density a z)
    (hmass : 0 < selectedJointDensityMass A modulus T V density)
    (f : B → (K × X → ℤ) → ℂ) :
    (selectedJointFiniteLaw A hA modulus T V hV hZ density hdensity hmass).complexMean
        (fun z => f z.1.val z.2.val) =
      (𝔼 a ∈ A, ∑ r : T,
        (((∑' y, residueSmoothWeight (columnResidueRepresentative modulus r.val) modulus V y) /
          (∑' y, selectedResidueSmoothWeight modulus T V y) : ℝ) : ℂ) *
        ∑' z, ((residueCoordinateProductLaw (columnResidueRepresentative modulus r.val)
          modulus hmodulus V hV (hc r) z).toReal : ℂ) *
          ((density a (residueLatticeArray (columnResidueRepresentative modulus r.val) modulus
            ((spatialCoordinateArrayEquiv K X).symm z)) : ℂ) *
            f a (residueLatticeArray (columnResidueRepresentative modulus r.val) modulus
              ((spatialCoordinateArrayEquiv K X).symm z)))) /
        (selectedJointDensityMass A modulus T V density : ℂ) := by
  rw [selectedJointFiniteLaw_residue_expectation A hA modulus hmodulus T V hV hZ hc density hdensity hmass f]
  simp_rw [residueSmoothIndexPMF_grouped_expectation]

end Erdos3

end

section

namespace Erdos3

theorem positiveProjectionAccuracy_mass_bound {p : ℝ} (hp : 0 ≤ p) :
    3 * positiveProjectionAccuracy p ≤ Real.exp (-p) ∧
      3 * positiveProjectionAccuracy p ≤ 1 / 2 := by
  have hfour : (3 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have htwo : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have hnine : (9 : ℝ) ≤ Real.exp 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (2 : ℝ)]
  have hsix : (6 : ℝ) ≤ Real.exp (2 * p + 4) :=
    (by linarith : (6 : ℝ) ≤ Real.exp 4).trans (Real.exp_le_exp.mpr (by linarith))
  constructor
  · calc
      _ ≤ Real.exp 4 * Real.exp (-(2 * p + 4)) :=
        mul_le_mul_of_nonneg_right hfour (Real.exp_nonneg _)
      _ = Real.exp (-(2 * p)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-p) := Real.exp_le_exp.mpr (by linarith)
  · calc
      _ = 3 / Real.exp (2 * p + 4) := by
        simp only [positiveProjectionAccuracy, Real.exp_neg, div_eq_mul_inv]
      _ ≤ 3 / (6 : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsix
      _ = 1 / 2 := by norm_num

theorem positiveProjectionAccuracy_normalizer {p Z : ℝ} (hp : 0 ≤ p)
    (hZ : |Z - 1| ≤ 3 * positiveProjectionAccuracy p) :
    |Z - 1| ≤ Real.exp (-p) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Z ∧ Z⁻¹ ≤ 2 := by
  have he := positiveProjectionAccuracy_mass_bound hp
  have hhalf := hZ.trans he.2
  have hlo : 1 / 2 ≤ Z := by have h := (abs_le.mp hhalf).1; linarith
  have hhi : Z ≤ 3 / 2 := by have h := (abs_le.mp hhalf).2; linarith
  have hpos : 0 < Z := by linarith
  refine ⟨hZ.trans he.1, ⟨hlo, hhi⟩, hpos, ?_⟩
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlo
  simpa only [one_div, inv_div, inv_one, div_one, inv_inv] using h

theorem selectedJointDensityMass_positive_accuracy {B K I : Type*} [Fintype K] [Fintype I]
    (A : Finset B) (hA : A.Nonempty) (modulus : I → ℕ)
    (T : Finset (ColumnResiduePattern K I modulus)) (W : K × I → ℝ)
    (D : B → (K × I → ℤ) → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hD : ∀ a, |selectedResidueDensityMass modulus T W (D a) - 1| ≤
      3 * positiveProjectionAccuracy p) :
    let Z := selectedJointDensityMass A modulus T W D
    |Z - 1| ≤ Real.exp (-p) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Z ∧ Z⁻¹ ≤ 2 :=
  positiveProjectionAccuracy_normalizer hp (selectedJointDensityMass_close A hA modulus T W D hD)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AnisotropicSpatialCapBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel

theorem normalizedIntegerColumns_variable_entry_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (T : J → ℝ) (P : I → ℝ) {C : ℝ}
    (hP : ∀ i, 0 < P i) (hT : ∀ j, 0 ≤ T j)
    (hM : ∀ i j, |(M i j : ℝ)| * T j ≤ C * P i) :
    ∀ i j, |normalizedIntegerColumns M T P i j| ≤ C := by
  intro i j
  rw [normalizedIntegerColumns_entry_div, abs_div, abs_mul,
    abs_of_nonneg (hT j), abs_of_pos (hP i)]
  exact (div_le_iff₀ (hP i)).mpr (hM i j)

theorem normalizedIntegerColumns_variable_norm_bound {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (T : J → ℝ) (P : I → ℝ) {C : ℝ}
    (hP : ∀ i, 0 < P i) (hC : 0 ≤ C) (hT : ∀ j, 0 ≤ T j)
    (hM : ∀ i j, |(M i j : ℝ)| * T j ≤ C * P i) :
    ‖matrixSupCLM (normalizedIntegerColumns M T P)‖ ≤ Fintype.card J * C :=
  matrixSupCLM_norm_le _ hC (normalizedIntegerColumns_variable_entry_bound M T P hP hT hM)

theorem anisotropicSpatialPivot_control {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) {A R L κ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) (hκ : 0 < κ)
    (hr : ∀ j, |(root j : ℝ)| * R ≤ A) (hD : ∀ i j, |(D i j : ℝ)| ≤ L)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    (selectedSpatialPivot root D s).det ≠ 0 ∧
      ‖(matrixSupCLM (normalizedIntegerPivot (selectedSpatialPivot root D s)
        (anisotropicSpatialScale I A R) (physicalSpatialOutputScale I A R L))).inverse‖ ≤
          physicalSpatialInverseBound I κ := by
  have h := physicalCube_pivot_control root D s hA hR hL hκ hr hD hminor
  simpa only [physicalCubeCoefficient_pivot, anisotropicSpatialScale_physicalPivot,
    physicalSpatialInverseBound] using h

theorem anisotropicSpatialFree_scaled_bound {I J : Type*}
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) {A R L : ℝ}
    (hR : 0 ≤ R) (hr : ∀ j, |(root j : ℝ)| * R ≤ A)
    (hD : ∀ i j, |(D i j : ℝ)| ≤ L) :
    ∀ i j, |(selectedSpatialFreeColumns root D s i j : ℝ)| * R ≤
      physicalSpatialOutputScale I A R L i := by
  rintro (i | i) j
  · exact hr j.val
  · exact mul_le_mul_of_nonneg_right (hD i j.val) hR

theorem anisotropicSpatial_free_norm_bound {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J)
    (C : Matrix (Unit ⊕ I) N ℤ) (Q : N → ℝ) {A R L ξ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) (hξ : ξ ≤ 1)
    (hQ : ∀ j, 0 ≤ Q j) (hr : ∀ j, |(root j : ℝ)| * R ≤ A)
    (hD : ∀ i j, |(D i j : ℝ)| ≤ L)
    (hC : ∀ i j, |(C i j : ℝ)| * Q j ≤ ξ * physicalSpatialOutputScale I A R L i) :
    ‖matrixSupCLM (normalizedIntegerColumns
      (Matrix.fromCols (selectedSpatialFreeColumns root D s) C)
      (Sum.elim (fun _ : UnselectedColumn s => R) Q) (physicalSpatialOutputScale I A R L))‖ ≤
        Fintype.card (UnselectedColumn s ⊕ N) := by
  have hP := physicalSpatialOutputScale_pos I hA hR hL
  have hscale : ∀ j, 0 ≤ Sum.elim (fun _ : UnselectedColumn s => R) Q j := by
    rintro (j | j)
    · exact hR.le
    · exact hQ j
  have hcolumns : ∀ i j,
      |((Matrix.fromCols (selectedSpatialFreeColumns root D s) C) i j : ℝ)| *
        Sum.elim (fun _ : UnselectedColumn s => R) Q j ≤
          1 * physicalSpatialOutputScale I A R L i := by
    intro i j
    cases j with
    | inl j =>
      change |(selectedSpatialFreeColumns root D s i j : ℝ)| * R ≤
        1 * physicalSpatialOutputScale I A R L i
      simpa only [one_mul] using anisotropicSpatialFree_scaled_bound root D s hR.le hr hD i j
    | inr j => exact (hC i j).trans (mul_le_mul_of_nonneg_right hξ (hP i).le)
  simpa only [mul_one] using normalizedIntegerColumns_variable_norm_bound _ _ _ hP zero_le_one hscale hcolumns

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped NNReal

noncomputable def anisotropicSpatialDensityCap {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (κ : ℝ) : ℝ :=
  (Fintype.card (Unit ⊕ I)).factorial *
    (physicalSpatialInverseBound I κ) ^ Fintype.card (Unit ⊕ I) * 2 ^ Fintype.card (UnselectedColumn s)

noncomputable def anisotropicSpatialDensityLip {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (κ : ℝ) : ℝ :=
  anisotropicSpatialDensityCap s κ *
    ((Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I) : ℝ) * probabilityProfileLipschitz) *
      physicalSpatialInverseBound I κ

theorem anisotropicSpatialDensityCap_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ anisotropicSpatialDensityCap s κ := by
  unfold anisotropicSpatialDensityCap physicalSpatialInverseBound
  positivity

theorem anisotropicSpatialDensityLip_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ anisotropicSpatialDensityLip s κ := by
  unfold anisotropicSpatialDensityLip anisotropicSpatialDensityCap physicalSpatialInverseBound
  positivity

theorem anisotropicSpatialKernelDensity_bounds {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J) {A R L κ : ℝ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) (hκ : 0 < κ)
    (hr : ∀ j, |(root j : ℝ)| * R ≤ A) (hD : ∀ i j, |(D i j : ℝ)| ≤ L)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    let hp := (anisotropicSpatialPivot_control root D s hA hR hL hκ hr hD hminor).1
    let f := anisotropicSpatialKernelDensity s root D hp A R L hA hR hL
    (∀ y, |f y| ≤ anisotropicSpatialDensityCap s κ) ∧
      LipschitzWith (Real.toNNReal (anisotropicSpatialDensityLip s κ)) f := by
  intro hp f
  let M := selectedSpatialPivot root D s
  let E := normalizedPivotEquiv M hp (anisotropicSpatialScale I A R) (physicalSpatialOutputScale I A R L)
    (anisotropicSpatialScale_pos I hA hR) (physicalSpatialOutputScale_pos I hA hR hL)
  have hi : ‖E.symm.toContinuousLinearMap‖ ≤ physicalSpatialInverseBound I κ := by
    rw [show E = normalizedPivotEquiv M hp (anisotropicSpatialScale I A R)
      (physicalSpatialOutputScale I A R L) (anisotropicSpatialScale_pos I hA hR)
      (physicalSpatialOutputScale_pos I hA hR hL) from rfl, normalizedPivotEquiv_inverse_eq]
    exact (anisotropicSpatialPivot_control root D s hA hR hL hκ hr hD hminor).2
  constructor
  · intro y
    have h := pivotOutputDensity_abs_le_uniform E
      (matrixSupCLM (normalizedIntegerColumns (selectedSpatialFreeColumns root D s)
        (fun _ => R) (physicalSpatialOutputScale I A R L)))
      (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) zero_le_one zero_le_one
      (smoothSplitProfile_zero_outside _ _) (smoothSplitProfile_norm_le _ _) hi y
    simpa only [f, anisotropicSpatialKernelDensity, normalizedFiberDensity,
      anisotropicSpatialDensityCap, E, M, mul_one] using h
  · apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq, Real.coe_toNNReal _ (anisotropicSpatialDensityLip_nonneg s hκ.le)]
    have h := pivotOutputDensity_output_bound_uniform E
      (matrixSupCLM (normalizedIntegerColumns (selectedSpatialFreeColumns root D s)
        (fun _ => R) (physicalSpatialOutputScale I A R L)))
      (smoothSplitProfile_lipschitz (UnselectedColumn s) (Unit ⊕ I)) zero_le_one
      (smoothSplitProfile_zero_outside _ _) hi v w
    simpa only [f, anisotropicSpatialKernelDensity, normalizedFiberDensity,
      anisotropicSpatialDensityLip, anisotropicSpatialDensityCap, E, M, mul_one,
      NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, dist_eq_norm, mul_assoc] using h

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel

def anisotropicSpatialCapLog {A : Type*} [Semiring A] (P : A) : A :=
  P ^ 3 + 3 * P ^ 2 + 2 * P

theorem anisotropicSpatialCapLog_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ anisotropicSpatialCapLog P := by
  unfold anisotropicSpatialCapLog
  positivity

theorem anisotropicSpatialDensityCap_exp_bound {α G : Type*} [Fintype α] [Fintype G]
    (selection : α ↪ G) {M : ℕ} {P : ℝ} (hP : 0 ≤ P) (hM : 0 < M)
    (hMP : (M : ℝ) ≤ Real.exp P)
    (hα : (Fintype.card (Unit ⊕ α) : ℝ) ≤ P) (hG : (Fintype.card G : ℝ) ≤ P) :
    anisotropicSpatialDensityCap selection (1 / (M : ℝ)) ≤ Real.exp (anisotropicSpatialCapLog P) := by
  let j := Fintype.card (Unit ⊕ α)
  have hj2 : (j : ℝ) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hα 2
  have hκ : 0 < 1 / (M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hU : physicalSpatialInverseBound α (1 / (M : ℝ)) ≤ Real.exp (P ^ 2 + 2 * P) :=
    (physicalSpatialInverseBound_le_exp α hκ (by simpa only [one_div, inv_inv] using hMP)).trans
      (Real.exp_le_exp.mpr (by change (j : ℝ) ^ 2 + j + P ≤ _; linarith))
  have hU0 : 0 ≤ physicalSpatialInverseBound α (1 / (M : ℝ)) := by
    unfold physicalSpatialInverseBound
    positivity
  have hpower := pow_le_exp_mul_of_le_exp hU0 hU (by positivity) j hα
  have hfact := (factorial_le_exp_sq j).trans (Real.exp_le_exp.mpr hj2)
  have hfree : (Fintype.card (UnselectedColumn selection) : ℝ) ≤ P := by
    have hc := selectedColumn_card selection
    exact (Nat.cast_le.mpr (by omega)).trans hG
  have htwo : (2 : ℝ) ^ Fintype.card (UnselectedColumn selection) ≤ Real.exp (2 * P) := by
    simpa only [mul_comm P 2] using pow_le_exp_mul_of_le_exp (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith [Real.add_one_le_exp (2 : ℝ)]) (by norm_num : (0 : ℝ) ≤ 2) _ hfree
  unfold anisotropicSpatialDensityCap
  calc
    _ ≤ Real.exp (P ^ 2) * Real.exp (P * (P ^ 2 + 2 * P)) * Real.exp (2 * P) := by gcongr
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      unfold anisotropicSpatialCapLog
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteChoiceLeafCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

variable {σ : Type*} [DecidableEq σ] {n : ℕ}

theorem finiteChoiceLeafInput_of_not_mem (l : List σ) :
    ∀ (v : Fin l.length → Fin (n + 1)) (x : (Fin (n + 1) × σ) → ℤ) (j : σ),
      j ∉ l → finiteChoiceLeafInput l v x j = x (0, j) := by
  induction l with
  | nil => intro v x j _; rfl
  | cons i l ih =>
      intro v x j hj
      simp only [List.mem_cons, not_or] at hj
      rw [finiteChoiceLeafInput, ih (Fin.tail v) (finiteChoiceReplaceInput i (v 0) x) j hj.2]
      simp [finiteChoiceReplaceInput, finiteChoiceReplaceIndex, hj.1]

theorem finiteChoiceLeafInput_get (l : List σ) :
    l.Nodup → ∀ (v : Fin l.length → Fin (n + 1)) (x : (Fin (n + 1) × σ) → ℤ)
      (j : Fin l.length), finiteChoiceLeafInput l v x (l.get j) = x (v j, l.get j) := by
  induction l with
  | nil => intro _ v x j; exact Fin.elim0 j
  | cons i l ih =>
      intro hl v x j
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      refine Fin.cases ?_ (fun k => ?_) j
      · change finiteChoiceLeafInput l (Fin.tail v) (finiteChoiceReplaceInput i (v 0) x) i =
          x (v 0, i)
        rw [finiteChoiceLeafInput_of_not_mem l (Fin.tail v) (finiteChoiceReplaceInput i (v 0) x) i hi]
        simp [finiteChoiceReplaceInput, finiteChoiceReplaceIndex]
      · change finiteChoiceLeafInput l (Fin.tail v) (finiteChoiceReplaceInput i (v 0) x) (l.get k) =
          x (v k.succ, l.get k)
        rw [ih hl (Fin.tail v) (finiteChoiceReplaceInput i (v 0) x) k]
        have hki : l.get k ≠ i := by
          intro heq
          apply hi
          rw [← heq]
          exact List.get_mem l k
        change x (if (v k.succ, l.get k) = (0, i) then (v 0, i) else (v k.succ, l.get k)) = _
        rw [ite_eq_right (fun h => hki (congrArg Prod.snd h))]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.MixedReplicatedCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

abbrev MixedReplicatedIndex (s : ℕ) := ReplicatedIndex (mixedCorrelationDegree s)

def mixedHead (s : ℕ) : MixedReplicatedIndex s := ⟨0, ⟨0, by change 0 < 1; omega⟩⟩

def mixedReplica {s : ℕ} (j : Fin s) : MixedReplicatedIndex s := ⟨1, ⟨j.val, j.isLt⟩⟩

theorem mixedReplica_injective (s : ℕ) : Function.Injective (mixedReplica (s := s)) := by
  intro i j h
  exact Fin.ext (congrArg (fun a : MixedReplicatedIndex s => a.2.val) h)

theorem mixedReplicated_cases {s : ℕ} (j : MixedReplicatedIndex s) :
    j = mixedHead s ∨ ∃ i : Fin s, j = mixedReplica i := by
  rcases j with ⟨b, j⟩
  fin_cases b
  · left
    change Fin 1 at j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  · exact Or.inr ⟨⟨j.val, j.isLt⟩, rfl⟩

def mixedRepeatedCoordinates (s : ℕ) : List (MixedReplicatedIndex s) :=
  List.ofFn (mixedReplica (s := s))

theorem mixedRepeatedCoordinates_length (s : ℕ) : (mixedRepeatedCoordinates s).length = s := by
  simp only [mixedRepeatedCoordinates, List.length_ofFn]

theorem mixedRepeatedCoordinates_nodup (s : ℕ) : (mixedRepeatedCoordinates s).Nodup :=
  List.nodup_ofFn.mpr (mixedReplica_injective s)

theorem mixedRepeatedCoordinates_get (s : ℕ) (j : Fin (mixedRepeatedCoordinates s).length) :
    (mixedRepeatedCoordinates s).get j = mixedReplica (Fin.cast (mixedRepeatedCoordinates_length s) j) := by
  exact List.get_ofFn (mixedReplica (s := s)) j

theorem mem_mixedRepeatedCoordinates (s : ℕ) (j : MixedReplicatedIndex s) :
    j ∈ mixedRepeatedCoordinates s ↔ j.1 = 1 := by
  change j ∈ List.ofFn (mixedReplica (s := s)) ↔ j.1 = 1
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    rfl
  · intro h
    rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
    · norm_num [mixedHead] at h
    · exact List.mem_ofFn.mpr ⟨i, rfl⟩

def mixedReplicatedInput {s : ℕ} {α : Type*} (h : α) (v : Fin s → α)
    (j : MixedReplicatedIndex s) : α :=
  if hj : j.1 = 1 then v ⟨j.2.val, by
    have hs : mixedCorrelationDegree s j.1 = s := by rw [hj]; rfl
    simpa only [hs] using j.2.isLt⟩
  else h

theorem mixedReplicatedInput_head {s : ℕ} {α : Type*} (h : α) (v : Fin s → α) :
    mixedReplicatedInput h v (mixedHead s) = h := rfl

theorem mixedReplicatedInput_replica {s : ℕ} {α : Type*} (h : α) (v : Fin s → α) (j : Fin s) :
    mixedReplicatedInput h v (mixedReplica j) = v j := rfl

theorem mixedReplicatedInput_diagonal {s : ℕ} {α : Type*} (h n : α) :
    mixedReplicatedInput h (fun _ : Fin s => n) =
      fun j : MixedReplicatedIndex s => correlationInput h n j.1 := by
  funext j
  rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
  · rfl
  · rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedFixedKernelCover
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

noncomputable def allocatedPhysicalCubeRoot : LayerSamplerVariables G I n B → ℤ :=
  fun k => c k + Sum.elim (fun g => (x g none : ℤ)) (fun j => (y j none : ℤ)) k

noncomputable def allocatedPhysicalCubeDirections : Matrix α (LayerSamplerVariables G I n B) ℤ :=
  fun i => Sum.elim (fun g => (x g (some i) : ℤ)) (fun j => (y j (some i) : ℤ))

theorem allocatedPhysicalCube_vertex (t : Finset α) :
    integerAffineCube (allocatedPhysicalCubeRoot B U basis S c x y)
        (allocatedPhysicalCubeDirections B U basis S x y) t =
      fun k => c k + Sum.elim
        (fun g => integerScalarCubeValue (fun i => (x g i : ℤ)) t)
        (fun j => integerScalarCubeValue (fun i => (y j i : ℤ)) t) k := by
  funext k
  cases k <;> simp only [integerAffineCube, allocatedPhysicalCubeRoot,
    allocatedPhysicalCubeDirections, Sum.elim_inl, Sum.elim_inr, integerScalarCubeValue] <;> ring

omit [Fintype α] in
theorem allocatedPhysicalCube_principal_columns (i : Unit ⊕ α)
    (j : PrincipalTupleIndex B (layerSamplerDegree I n)) :
    physicalCubeCoefficient (allocatedPhysicalCubeRoot B U basis S c x y)
        (allocatedPhysicalCubeDirections B U basis S x y) i (some (.inr j)) =
      principalSpatialColumns (fun j => c (.inr j)) id y i j := by
  cases i <;> rfl

omit [Fintype α] in
theorem allocatedPhysicalCube_kernel_columns (i : Unit ⊕ α) (g : G) :
    physicalCubeCoefficient (allocatedPhysicalCubeRoot B U basis S c x y)
        (allocatedPhysicalCubeDirections B U basis S x y) i (some (.inl g)) =
      rootDifferenceMatrix (fun g => c (.inl g) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) i (.inr g) := by
  cases i <;> rfl

omit [Fintype α] in
theorem allocatedPhysicalCube_base_column (i : Unit ⊕ α) :
    physicalCubeCoefficient (allocatedPhysicalCubeRoot B U basis S c x y)
        (allocatedPhysicalCubeDirections B U basis S x y) i none =
      rootDifferenceMatrix (fun g => c (.inl g) + (x g none : ℤ))
        (scalarCubeDifferenceMatrix x) i (.inl ()) := by
  cases i with
  | inl i => cases i; rfl
  | inr i => rfl

theorem allocatedPhysicalCube_physical_vertex {X : Type*} (base : X → ℤ)
    (z : Option (LayerSamplerVariables G I n B) × X → ℤ) (a : X) (t : Finset α) :
    physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U basis S c x y)
        (allocatedPhysicalCubeDirections B U basis S x y) base z a (.inl ()) +
      ∑ i ∈ t, physicalCubeRootDifferences (allocatedPhysicalCubeRoot B U basis S c x y)
        (allocatedPhysicalCubeDirections B U basis S x y) base z a (.inr i) =
      jointIntegerPhysicalSite (fun k => c k + Sum.elim
        (fun g => integerScalarCubeValue (fun i => (x g i : ℤ)) t)
        (fun j => integerScalarCubeValue (fun i => (y j i : ℤ)) t) k) (base, z) a := by
  rw [physicalCubeRootDifferences_vertex, allocatedPhysicalCube_vertex]

omit [Fintype α] in
theorem allocatedPhysicalCube_join_columns
    (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
      (allocatedPrincipalSides B U basis S))
    (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
      (allocatedPrincipalSides B U basis S))
    (i : Unit ⊕ α) (j : PrincipalTupleIndex B (layerSamplerDegree I n)) :
    physicalCubeCoefficient (allocatedPhysicalCubeRoot B U basis S c x
        (principalAxisJoin (allocatedGridAxis (I := I) U basis S.value) u v))
      (allocatedPhysicalCubeDirections B U basis S x
        (principalAxisJoin (allocatedGridAxis (I := I) U basis S.value) u v)) i (some (.inr j)) =
      allocatedSpatialColumns B U basis S u (fun _ : Unit => fun j => c (.inr j))
        (fun _ : Unit => id) v () i j := by
  exact allocatedPhysicalCube_principal_columns B U basis S c x _ i j

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators

theorem kernelCubeBox_site_le_exp {G : Type*} {q L : ℕ}
    (c : G → ℤ) (x : G → IntegerScalarCubeBox (Fin q) L) {P : ℝ}
    (hc : ∀ g, |(c g : ℝ)| ≤ Real.exp P) (hL : (L : ℝ) ≤ Real.exp P)
    (s : Finset (Fin q)) (g : G) :
    |((BooleanCubeKernel.affineSite (fun g => c g + (x g none : ℤ))
      (fun i g => (x g (some i) : ℤ)) s (some g) : ℤ) : ℝ)| ≤ Real.exp (P + (q + 2 : ℕ)) := by
  have hx (i) : |((x g i : ℤ) : ℝ)| ≤ Real.exp P := by
    have hi := Finset.mem_Ico.mp (x g i).property
    have hl : |((x g i : ℤ) : ℝ)| ≤ L := by exact_mod_cast abs_le.mpr ⟨hi.1, hi.2.le⟩
    exact hl.trans hL
  have hs : (s.card : ℝ) ≤ q := by
    exact_mod_cast (show s.card ≤ q from by simpa only [Fintype.card_fin] using s.card_le_univ)
  have hsum : |∑ i ∈ s, ((x g (some i) : ℤ) : ℝ)| ≤ (q : ℝ) * Real.exp P := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ s, Real.exp P := Finset.sum_le_sum (fun i _ => hx (some i))
      _ = (s.card : ℝ) * Real.exp P := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.exp_nonneg P)
  have hraw : |(c g : ℝ) + ((x g none : ℤ) : ℝ) + ∑ i ∈ s, ((x g (some i) : ℤ) : ℝ)| ≤
      ((q : ℝ) + 2) * Real.exp P := by
    have h := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hc g) (hx none))) hsum)
    nlinarith
  calc
    _ = |(c g : ℝ) + ((x g none : ℤ) : ℝ) + ∑ i ∈ s, ((x g (some i) : ℤ) : ℝ)| := by
      simp only [BooleanCubeKernel.affineSite, Int.cast_add, Int.cast_sum]
    _ ≤ ((q : ℝ) + 2) * Real.exp P := hraw
    _ ≤ Real.exp ((q : ℝ) + 2) * Real.exp P := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg P)
      linarith [Real.add_one_le_exp ((q : ℝ) + 2)]
    _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

namespace VectorPolynomial

open BooleanCubeKernel Polynomial

theorem exists_allocated_fixed_kernel_cover (m q : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox (Fin q) S.value)
    {P : ℝ} (_hP : 0 ≤ P) (_hG : (Fintype.card G : ℝ) ≤ P)
    (_hc : ∀ g, |(c (.inl g) : ℝ)| ≤ Real.exp P) (_hL : (S.value : ℝ) ≤ Real.exp P)
    {M : ℕ} (_hperiod : HasBoundedScalarPeriod (scalarCubeDifferenceMatrix x).mulVecLin.range M),
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Real.exp ((P + A) ^ A) ∧
    ∀ (y : PrincipalIntegerTuples B (layerSamplerDegree I n) (Fin q) (allocatedPrincipalSides B U basis S))
      {F : Type*} [Fintype F]
      (frequency : F → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ),
    (∀ a j d, d.degree ≤ j.val + 1 → ∀ t, |(frequency a j d t : ℝ)| ≤ Real.exp P) →
    ∃ b : F → ∀ j, Matrix (Finset (Fin q)) (J j) ℤ,
      (∀ a j s t, |(b a j s t : ℝ)| ≤ Real.exp ((P + A) ^ A)) ∧
      ∀ {X : Type*} (p : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (_hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (p j))
        (hm : ∀ j d, coefficients (p j) d ∈ U j) (coeff : F → ℂ)
        (z : Option (LayerSamplerVariables G I n B) → X → ℝ),
        affineCubeFourierProjection U (allocatedPhysicalCubeRoot B U basis S c x y)
          (allocatedPhysicalCubeDirections B U basis S x y) frequency p coeff z =
        retainedSiteFourierSum U (allocatedPhysicalCubeRoot B U basis S c x y)
          (allocatedPhysicalCubeDirections B U basis S x y) frequency b coeff
          (affineCoveredSiteSample U (allocatedPhysicalCubeRoot B U basis S c x y)
            (allocatedPhysicalCubeDirections B U basis S x y) D p hm z) := by
  obtain ⟨A₀, _, hcover⟩ := exists_fixed_kernel_site_fourier_projection m q
  obtain ⟨A, hA, hbudget⟩ := exists_natPolynomial_eval_budget ((X + C (q + 2 + A₀)) ^ A₀)
  refine ⟨A, hA, ?_⟩
  intro G _ I _ n B _ J _ U basis R σ S c x P hP hG hc hL M hperiod
  let Q := P + (q + 2 : ℕ)
  have hPQ : P ≤ Q := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hQ : 0 ≤ Q := hP.trans hPQ
  have hbound : (Q + A₀) ^ A₀ ≤ (P + A) ^ A := by
    simpa [Q, Polynomial.eval₂_pow, Nat.cast_add, add_assoc] using hbudget P hP
  obtain ⟨a, ha, _, hperiod⟩ := hperiod
  obtain ⟨D, hD, hDP, hrows⟩ := hcover (fun g => c (.inl g) + (x g none : ℤ))
    (fun i g => (x g (some i) : ℤ)) (a : ℤ) (by exact_mod_cast ha.ne') hperiod hQ (hG.trans hPQ)
    (kernelCubeBox_site_le_exp (fun g => c (.inl g)) x hc hL)
  refine ⟨D, hD, hDP.trans (Real.exp_le_exp.mpr hbound), ?_⟩
  intro y F _ frequency hfrequency
  obtain ⟨b, hb, he⟩ := hrows (allocatedPhysicalCubeRoot B U basis S c x y)
    (allocatedPhysicalCubeDirections B U basis S x y) Sum.inl (fun _ => rfl) (fun _ _ => rfl) U frequency
    (fun a j d hd t => (hfrequency a j d hd t).trans (Real.exp_le_exp.mpr hPQ))
  exact ⟨b, fun a j s t => (hb a j s t).trans (Real.exp_le_exp.mpr hbound), he⟩

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.QuadraticAntisymmetricCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_reflected_factor_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (z : ℤ),
      NativeIntegerVectorEquivalence 1 ((p + C) ^ C)
        (fun k (x : Fin 2 → ℤ) => W.eval k (correlationInput (x 0) (z - x 0 - x 1)))
        (fun k : Fin W.outputDim × Fin W.outputDim => fun x =>
          W.eval k.1 (correlationInput (x 0) (z - x 0)) *
            star (W.eval k.2 (correlationInput (x 0) (x 1)))) := by
  obtain ⟨C, hC, hadd⟩ := exists_addition_equivalence (mixedCorrelationDegree 1)
  refine ⟨C, hC, ?_⟩
  intro p W z
  let A : Option (Fin 2) → Fin 2 → ℤ := fun j => match j with
    | none => ![0, 1]
    | some i => if i = 0 then ![1, 0] else ![-1, -1]
  let b : Option (Fin 2) → ℤ := fun j => match j with
    | none => 0
    | some i => if i = 0 then 0 else z
  have hinput (x : Fin 2 → ℤ) : integerAffineMap A b x =
      coordinatePairInput (1 : Fin 2) (z - x 0 - x 1) (x 1) (x 0) := by
    funext j
    cases j with
    | none => simp [integerAffineMap, A, b, coordinatePairInput, Fin.sum_univ_two]
    | some i =>
      fin_cases i
      · simp [integerAffineMap, A, b, coordinatePairInput, coordinateConstantInput,
          Fin.sum_univ_two]
      · simp [integerAffineMap, A, b, coordinatePairInput, coordinateConstantInput,
          Fin.sum_univ_two]
        ring
  have hcoordinate (a n : ℤ) : coordinateConstantInput (1 : Fin 2) a n =
      correlationInput n a := by
    funext i
    fin_cases i <;> rfl
  have hdegree : (∑ i, mixedCorrelationDegree 1 i) - 1 = 1 := by
    rw [Fin.sum_univ_two]
    rfl
  have E := (hadd W (1 : Fin 2) rfl).affinePullback A b
  have E' : NativeIntegerVectorEquivalence 1 ((p + C) ^ C)
      (fun k (x : Fin 2 → ℤ) => W.eval k (correlationInput (x 0) (z - x 0)))
      (fun k : Fin W.outputDim × Fin W.outputDim => fun x =>
        W.eval k.1 (correlationInput (x 0) (z - x 0 - x 1)) *
          W.eval k.2 (correlationInput (x 0) (x 1))) := by
    simpa only [hdegree, coordinateSumVector, coordinateTensorVector, hinput,
      coordinatePairInput_sum, coordinatePairInput_left, coordinatePairInput_right,
      sub_add_cancel, hcoordinate] using E
  refine ⟨E'.left_dimension, E'.right_dimension, ?_⟩
  intro i k
  obtain ⟨R⟩ := E'.symm.expansion (i, k.2) k.1
  have heq : (fun x : Fin 2 → ℤ =>
      (W.eval i (correlationInput (x 0) (z - x 0 - x 1)) *
        W.eval k.2 (correlationInput (x 0) (x 1))) *
          star (W.eval k.1 (correlationInput (x 0) (z - x 0)))) =
      (fun x => W.eval i (correlationInput (x 0) (z - x 0 - x 1)) *
        star (W.eval k.1 (correlationInput (x 0) (z - x 0)) *
          star (W.eval k.2 (correlationInput (x 0) (x 1))))) := by
    funext x
    simp only [star_mul, star_star]
    ring
  exact ⟨heq ▸ R⟩

theorem exists_reflected_pair_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (z : ℤ),
      NativeIntegerVectorEquivalence 1 ((p + C) ^ C)
        (fun k : Fin W.outputDim × Fin W.outputDim => fun x : Fin 2 → ℤ =>
          W.eval k.1 (correlationInput (x 0) (z - x 0 - x 1)) *
            star (W.eval k.2 (correlationInput (x 1) (z - x 0 - x 1))))
        (fun k : (Fin W.outputDim × Fin W.outputDim) ×
            (Fin W.outputDim × Fin W.outputDim) => fun x =>
          W.eval k.1.1 (correlationInput (x 0) (z - x 0)) *
            star (W.eval k.2.1 (correlationInput (x 1) (z - x 1))) *
            star (W.eval k.1.2 (correlationInput (x 0) (x 1))) *
            W.eval k.2.2 (correlationInput (x 1) (x 0))) := by
  obtain ⟨a, _, hfactor⟩ := exists_reflected_factor_equivalence
  obtain ⟨b, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro p W z
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + a) ^ a
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have E := hfactor W z
  have F := (E.coordinatePullback (![1, 0] : Fin 2 → Fin 2)).conjugate
  have R := htensor hq E F
  have hcost : (q + b) ^ b ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hsub (x : Fin 2 → ℤ) : z - x 1 - x 0 = z - x 0 - x 1 := by abel
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hsub, star_mul, star_star,
    mul_assoc, mul_comm, mul_left_comm] using R.mono hcost

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeTwoVariableSplit.lie NativeTwoVariableSplit.algebra
  NativeTwoVariableSplit.topology NativeTwoVariableSplit.topologicalAdd
  NativeTwoVariableSplit.continuousSMul NativeTwoVariableSplit.hausdorff

theorem NativeTwoVariableSplit.second_eval_eq_degree_one {d : ℕ} {p epsilon : ℝ}
    {f : (Fin 2 → ℤ) → ℂ} (R : NativeTwoVariableSplit 1 d p epsilon f)
    (j : Fin R.count) (x y : Fin 2 → ℤ) (hxy : x 0 = y 0) :
    (R.test true j).eval x = (R.test true j).eval y := by
  unfold RationalFilteredNilmanifold.Niltest.eval
  rw [R.test_orbit true j, (R.multi true).orbitToOrdinary_eval,
    (R.multi true).orbitToOrdinary_eval]
  apply congrArg (R.test true j).observable
  apply congrArg QuotientGroup.mk
  apply (R.multi true).filtration.realification.polynomialOrbitEval_eq_of_zero_coordinate
    1 (show totalDegreeSplitBound 1 true 1 = 0 from rfl) (R.orbit true) x y
  intro i hi
  fin_cases i
  · exact hxy
  · exact (hi rfl).elim

theorem exists_linear_separated_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L 1 d} {p : ℝ}
      (T : D.Niltest (fun _ : Fin 2 => 1)), T.ComplexityLE p → T.normBound ≤ 1 →
      ∀ epsilon : ℝ, 0 < epsilon → 1 / epsilon ≤ Real.exp ((p + 2) ^ 2) →
      ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ Real.exp ((p + C) ^ C) ∧
        ∃ A B : Fin r → ℤ → ℂ,
          (∀ j x, ‖A j x‖ ≤ 1) ∧ (∀ j y, ‖B j y‖ ≤ 1) ∧
          ∀ x y, ‖T.eval ![x, y] - ∑ j, A j x * B j y‖ ≤ epsilon := by
  obtain ⟨C, hC, hsplit⟩ := exists_totalDegree_niltest_splitting 1 2
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p T hT hnorm epsilon hepsilon hscale
  obtain ⟨R⟩ := hsplit T hT hnorm epsilon hepsilon hscale
  let A (j : Fin R.count) (x : ℤ) := (R.test true j).eval ![x, 0]
  let B (j : Fin R.count) (y : ℤ) := (R.test false j).eval ![0, y]
  refine ⟨R.count, R.count_pos, R.count_bound, A, B, ?_, ?_, ?_⟩
  · intro j x
    exact ((R.test true j).norm_eval_le _).trans
      (show ((R.test true j).normBound : ℝ) ≤ 1 from R.test_norm true j)
  · intro j y
    exact ((R.test false j).norm_eval_le _).trans
      (show ((R.test false j).normBound : ℝ) ≤ 1 from R.test_norm false j)
  · intro x y
    have heq (j : Fin R.count) :
        (R.test false j).eval ![x, y] * (R.test true j).eval ![x, y] = A j x * B j y := by
      rw [R.first_eval_eq j ![x, y] ![0, y] rfl,
        R.second_eval_eq_degree_one j ![x, y] ![x, 0] rfl]
      exact mul_comm _ _
    simpa only [heq] using R.approximation ![x, y]

theorem exists_absorb_linear_error :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} {D : RationalFilteredNilmanifold L 1 d} {p : ℝ}
      (T : D.Niltest (fun _ : Fin 2 => 1)), T.ComplexityLE p →
      ∀ {X : Type*} (S : Finset X), S.Nonempty → ∀ (x y : X → ℤ) (F : X → ℂ),
        (∀ u ∈ S, ‖F u‖ ≤ 1) →
        Real.exp (-p) ≤ ‖𝔼 u ∈ S, F u * T.eval ![x u, y u]‖ →
        ∃ A B : ℤ → ℂ, (∀ x, ‖A x‖ ≤ 1) ∧ (∀ y, ‖B y‖ ≤ 1) ∧
          Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 u ∈ S, F u * A (x u) * B (y u)‖ := by
  obtain ⟨a, _, hsplit⟩ := exists_linear_separated_approximation
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (2 * X + (X + Polynomial.C a) ^ a + 1)
  refine ⟨C, hC, ?_⟩
  intro L _ _ _ _ _ _ d D p T hT Ω S hS x y F hF hcorr
  have hp : 0 ≤ p := (Nat.cast_nonneg d).trans hT.1.1
  let U := T.conjugate.expNormalize p
  let epsilon := Real.exp (-(2 * p + 1))
  have hscale : 1 / epsilon ≤ Real.exp ((p + 2) ^ 2) := by
    dsimp [epsilon]
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg p]
  obtain ⟨r, _, hr, A, B, hA, hB, happ⟩ := hsplit U
    (T.conjugate.expNormalize_complexity hT) (T.conjugate.expNormalize_norm hT)
    epsilon (Real.exp_pos _) hscale
  have hmean : (𝔼 u ∈ S, F u * star (U.eval ![x u, y u])) =
      (Real.exp (-p) : ℂ) * (𝔼 u ∈ S, F u * T.eval ![x u, y u]) := by
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro u _
    simp only [U, RationalFilteredNilmanifold.Niltest.expNormalize_eval,
      RationalFilteredNilmanifold.Niltest.eval_conjugate, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    ring
  have hnorm : Real.exp (-(2 * p)) ≤ ‖𝔼 u ∈ S, F u * star (U.eval ![x u, y u])‖ := by
    rw [hmean, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      _ = Real.exp (-p) * Real.exp (-p) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcorr (Real.exp_nonneg _)
  have hepsilon : epsilon ≤ Real.exp (-(2 * p)) / 2 := by
    simpa only [epsilon, show -(2 * p + 1) = -(2 * p) - 1 by ring] using
      exp_sub_one_le_half_exp (-(2 * p))
  obtain ⟨j, hj⟩ := exists_correlating_summand hS F (fun u => U.eval ![x u, y u])
    (fun j u => A j (x u) * B j (y u)) (Real.exp_pos (-(2 * p)))
    (Real.exp_pos ((p + a) ^ a)) (by simpa only [Fintype.card_fin] using hr) hF
    (fun u _ => by rw [norm_sub_rev]; exact (happ (x u) (y u)).trans hepsilon) hnorm
  have hcost : 2 * p + (p + a) ^ a + 1 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hsmall : Real.exp (-((p + C) ^ C)) ≤
      Real.exp (-(2 * p)) / (2 * Real.exp ((p + a) ^ a)) := by
    calc
      _ ≤ Real.exp (-(2 * p + (p + a) ^ a) - 1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ Real.exp (-(2 * p + (p + a) ^ a)) / 2 := exp_sub_one_le_half_exp _
      _ = _ := by rw [show -(2 * p + (p + a) ^ a) = -(2 * p) - (p + a) ^ a by ring,
        Real.exp_sub]; ring
  refine ⟨(fun x => star (A j x)), (fun y => star (B j y)), ?_, ?_, ?_⟩
  · intro x
    simpa only [norm_star] using hA j x
  · intro y
    simpa only [norm_star] using hB j y
  · simpa only [finiteCorrelation, star_mul, mul_assoc, mul_comm, mul_left_comm] using hsmall.trans hj

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

theorem NativeMultidegreeNilcharacter.reflected_pair_target_unit {p : ℝ}
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (z a b : ℤ) :
    (∑ k : (Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim),
      ‖W.eval k.1.1 (correlationInput a (z - a)) *
        star (W.eval k.2.1 (correlationInput b (z - b))) *
        star (W.eval k.1.2 (correlationInput a b)) *
        W.eval k.2.2 (correlationInput b a)‖ ^ 2) = 1 := by
  calc
    _ = ∑ k : (Fin W.outputDim × Fin W.outputDim) × (Fin W.outputDim × Fin W.outputDim),
        ‖(W.eval k.1.1 (correlationInput a (z - a)) *
          star (W.eval k.1.2 (correlationInput a b))) *
          star (W.eval k.2.1 (correlationInput b (z - b)) *
            star (W.eval k.2.2 (correlationInput b a)))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro k _
      congr 2
      simp only [star_mul, star_star]
      ring
    _ = 1 := by
      simp only [norm_mul, norm_star, mul_pow, Fintype.sum_prod_type,
        ← Finset.mul_sum, W.unit_eval, mul_one]

theorem exists_integer_antisymmetric_correlation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (z : ℤ)
      (i j : Fin W.outputDim) {Ω : Type*} (S : Finset Ω), S.Nonempty →
      ∀ (x y : Ω → ℤ) (a b : ℤ → ℂ), (∀ n, ‖a n‖ ≤ 1) → (∀ n, ‖b n‖ ≤ 1) →
      Real.exp (-p) ≤ ‖𝔼 u ∈ S,
        W.eval i (correlationInput (x u) (z - x u - y u)) *
          star (W.eval j (correlationInput (y u) (z - x u - y u))) * a (x u) * b (y u)‖ →
      ∃ (i' j' : Fin W.outputDim) (A B : ℤ → ℂ),
        (∀ n, ‖A n‖ ≤ 1) ∧ (∀ n, ‖B n‖ ≤ 1) ∧
        Real.exp (-((p + C) ^ C)) ≤ ‖𝔼 u ∈ S,
          star (W.eval i' (correlationInput (x u) (y u))) *
            W.eval j' (correlationInput (y u) (x u)) * A (x u) * B (y u)‖ := by
  obtain ⟨c, _, hcompare⟩ := NativeMultidegreeNilcharacter.exists_reflected_pair_equivalence
  obtain ⟨d, _, habsorb⟩ := exists_absorb_linear_error
  let X : Polynomial ℕ := Polynomial.X
  let Q := (X + Polynomial.C c) ^ c
  let R := X + 2 * Q + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C d) ^ d)
  refine ⟨C, hC, ?_⟩
  intro p W z i j Ω S hS x y a b ha hb hcorr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let q := (p + c) ^ c
  let r := p + 2 * q + 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqr : q ≤ r := by dsimp [r]; linarith
  have hpr : p + 2 * q ≤ r := by dsimp [r]; linarith
  let E := (hcompare W z).conjugate
  have hunit (u : Ω) : (∑ k : (Fin W.outputDim × Fin W.outputDim) ×
      (Fin W.outputDim × Fin W.outputDim), ‖star (W.eval k.1.1 (correlationInput (x u) (z - x u)) *
      star (W.eval k.2.1 (correlationInput (y u) (z - y u))) *
      star (W.eval k.1.2 (correlationInput (x u) (y u))) *
      W.eval k.2.2 (correlationInput (y u) (x u)))‖ ^ 2) = 1 := by
    simpa only [norm_star] using W.reflected_pair_target_unit z (x u) (y u)
  obtain ⟨k, l, htransfer⟩ := E.transfer_sample_correlation S (fun u => ![x u, y u])
    (i, j) (fun u => a (x u) * b (y u)) (fun u _ => hunit u)
    (by simpa only [star_star, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_assoc, mul_comm, mul_left_comm] using hcorr)
  let T := (E.selectedExpansion (i, j) k).test l
  let a₀ (n : ℤ) := W.eval k.1.1 (correlationInput n (z - n)) * a n
  let b₀ (n : ℤ) := star (W.eval k.2.1 (correlationInput n (z - n))) * b n
  let F (u : Ω) := (star (W.eval k.1.2 (correlationInput (x u) (y u))) *
    W.eval k.2.2 (correlationInput (y u) (x u))) * a₀ (x u) * b₀ (y u)
  have ha₀ (n : ℤ) : ‖a₀ n‖ ≤ 1 := by
    rw [show a₀ n = W.eval k.1.1 (correlationInput n (z - n)) * a n from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (ha n)
  have hb₀ (n : ℤ) : ‖b₀ n‖ ≤ 1 := by
    simp only [b₀, norm_mul, norm_star]
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (hb n)
  have hF (u : Ω) : ‖F u‖ ≤ 1 := by
    simp only [F, norm_mul, norm_star]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hb₀ _)
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (ha₀ _)
    exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)
  have hT : T.conjugate.ComplexityLE r := ((E.selectedExpansion (i, j) k).complexity l).mono hqr
  have hFcorr : Real.exp (-r) ≤ ‖𝔼 u ∈ S, F u * T.conjugate.eval ![x u, y u]‖ := by
    have hlarge := (Real.exp_le_exp.mpr (neg_le_neg hpr)).trans htransfer
    simpa only [F, a₀, b₀, T, E, RationalFilteredNilmanifold.Niltest.eval_conjugate,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_star,
      mul_assoc, mul_comm, mul_left_comm] using hlarge
  obtain ⟨A, B, hA, hB, hAB⟩ := habsorb T.conjugate hT S hS x y F (fun u _ => hF u) hFcorr
  have hcost : (r + d) ^ d ≤ (p + C) ^ C := by
    simpa [X, Q, R, q, r, Polynomial.eval₂_pow] using hbudget p hp
  refine ⟨k.1.2, k.2.2, (fun n => a₀ n * A n), (fun n => b₀ n * B n), ?_, ?_, ?_⟩
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha₀ n)).trans (hA n)
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hb₀ n)).trans (hB n)
  · simpa only [F, mul_assoc, mul_comm, mul_left_comm] using
      (Real.exp_le_exp.mpr (neg_le_neg hcost)).trans hAB

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.IndependentEmbeddedMixture
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J]
  {X R : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
  [∀ j, DecidableEq (R j)]

theorem pi_fiber_set (F : ∀ j, X j → R j) (r : ∀ j, R j) :
    (Finset.univ.filter (fun x => (fun j => F j (x j)) = r)) =
      piRestrictionSet (fun j => Finset.univ.filter (fun x => F j x = r j)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_piRestrictionSet, funext_iff]

theorem pi_fiber_mass (p : ∀ j, FiniteProbabilityWeights (X j))
    (F : ∀ j, X j → R j) (r : ∀ j, R j) :
    (pi p).mass (Finset.univ.filter (fun x => (fun j => F j (x j)) = r)) =
      ∏ j, (p j).mass (Finset.univ.filter (fun x => F j x = r j)) := by
  rw [pi_fiber_set, piRestriction_mass]

theorem pi_fiber_mass_pos (p : ∀ j, FiniteProbabilityWeights (X j))
    (F : ∀ j, X j → R j) (r : ∀ j, R j)
    (hr : ∀ j, 0 < (p j).mass (Finset.univ.filter (fun x => F j x = r j))) :
    0 < (pi p).mass (Finset.univ.filter (fun x => (fun j => F j (x j)) = r)) := by
  rw [pi_fiber_mass]
  exact Finset.prod_pos (fun j _ => hr j)

theorem pi_condition_fiber (p : ∀ j, FiniteProbabilityWeights (X j))
    (F : ∀ j, X j → R j) (r : ∀ j, R j)
    (hr : ∀ j, 0 < (p j).mass (Finset.univ.filter (fun x => F j x = r j))) :
    (pi p).condition (Finset.univ.filter (fun x => (fun j => F j (x j)) = r))
        (pi_fiber_mass_pos p F r hr) =
      pi (fun j => (p j).condition (Finset.univ.filter (fun x => F j x = r j)) (hr j)) := by
  simpa only [← pi_fiber_set F r] using
    (pi_condition p (fun j => Finset.univ.filter (fun x => F j x = r j)) hr).symm

variable [∀ j, Fintype (R j)]

theorem pi_retained_cell_mixture (p : ∀ j, FiniteProbabilityWeights (X j))
    (F : ∀ j, X j → R j) (S : ∀ j, Finset (R j))
    (hS : ∀ j r, r ∈ S j → 0 < (p j).mass (Finset.univ.filter (fun x => F j x = r)))
    (f : (∀ j, X j) → ℂ) :
    (∑ r : piRestrictionSet S,
      ((∏ j, (p j).mass (Finset.univ.filter (fun x => F j x = r.val j)) : ℝ) : ℂ) *
        (pi (fun j => (p j).condition (Finset.univ.filter (fun x => F j x = r.val j))
          (hS j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j)))).complexMean f) =
      (pi p).complexMean (fun x => if ∀ j, F j (x j) ∈ S j then f x else 0) := by
  have hpos : ∀ r ∈ piRestrictionSet S,
      0 < (pi p).mass (Finset.univ.filter (fun x => (fun j => F j (x j)) = r)) := by
    intro r hr
    exact pi_fiber_mass_pos p F r (fun j => hS j (r j) ((mem_piRestrictionSet S r).mp hr j))
  calc
    _ = ∑ r : piRestrictionSet S,
        ((pi p).mass (Finset.univ.filter (fun x => (fun j => F j (x j)) = r.val)) : ℂ) *
          ((pi p).condition (Finset.univ.filter (fun x => (fun j => F j (x j)) = r.val))
            (hpos r.val r.property)).complexMean f := by
      apply Finset.sum_congr rfl
      intro r _
      rw [pi_fiber_mass]
      have hc := pi_condition_fiber p F r.val
        (fun j => hS j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j))
      rw [hc]
    _ = (pi p).complexMean
        (fun x => if (fun j => F j (x j)) ∈ piRestrictionSet S then f x else 0) :=
      (pi p).sum_condition_complexMean_on (fun x j => F j (x j)) (piRestrictionSet S) hpos f
    _ = _ := by simp only [mem_piRestrictionSet]

theorem pi_retained_cell_mixture_error (p : ∀ j, FiniteProbabilityWeights (X j))
    (F : ∀ j, X j → R j) (S : ∀ j, Finset (R j))
    (hS : ∀ j r, r ∈ S j → 0 < (p j).mass (Finset.univ.filter (fun x => F j x = r)))
    (f : (∀ j, X j) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖(pi p).complexMean f - ∑ r : piRestrictionSet S,
      ((∏ j, (p j).mass (Finset.univ.filter (fun x => F j x = r.val j)) : ℝ) : ℂ) *
        (pi (fun j => (p j).condition (Finset.univ.filter (fun x => F j x = r.val j))
          (hS j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j)))).complexMean f‖ ≤
      ∑ j, (p j).mass (Finset.univ.filter (fun x => F j x ∉ S j)) := by
  classical
  rw [pi_retained_cell_mixture]
  have h := pi_remove_bad_event_error p (fun j => Finset.univ.filter (fun x => F j x ∉ S j)) f hf
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← not_forall, ite_not] using h

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem embedded_pi_cell_mixture {n : ℕ} {X R : Fin n → Type*}
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    (w : ∀ j, X j → ℝ) (hw : ∀ j x, 0 ≤ w j x) (htotal : ∀ j, 0 < ∑ x, w j x)
    (F : ∀ j, X j → R j) (S : ∀ j, Finset (R j))
    (Y : ∀ j, R j → Type*) [∀ j r, Fintype (Y j r)]
    (e : ∀ j r, Y j r ↪ X j)
    (hcell : ∀ j r, finiteEmbeddingRange (e j r) = Finset.univ.filter (fun x => F j x = r))
    (hchild : ∀ j r, r ∈ S j → 0 < ∑ y, w j (e j r y)) (f : (∀ j, X j) → ℂ) :
    let p := fun j => ofPositiveWeights (w j) (hw j) (htotal j)
    (∑ r : piRestrictionSet S,
      ((∏ j, (p j).mass (Finset.univ.filter (fun x => F j x = r.val j)) : ℝ) : ℂ) *
        (pi (fun j => ofPositiveWeights (fun y => w j (e j (r.val j) y))
          (fun y => hw j (e j (r.val j) y))
          (hchild j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j)))).complexMean
            (fun y => f (fun j => e j (r.val j) (y j)))) =
      (pi p).complexMean (fun x => if ∀ j, F j (x j) ∈ S j then f x else 0) := by
  let p := fun j => ofPositiveWeights (w j) (hw j) (htotal j)
  have hS : ∀ j r, r ∈ S j → 0 < (p j).mass (Finset.univ.filter (fun x => F j x = r)) := by
    intro j r hr
    change 0 < (ofPositiveWeights (w j) (hw j) (htotal j)).mass _
    rw [← hcell j r, ofPositiveWeights_mass, sum_finiteEmbeddingRange]
    exact div_pos (hchild j r hr) (htotal j)
  convert (pi_retained_cell_mixture p F S hS f) using 1
  swap
  · apply congrArg (pi p).complexMean
    funext x
    split_ifs <;> rfl
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  symm
  apply complexMean_pi_transport
    (fun j => (p j).condition (Finset.univ.filter (fun x => F j x = r.val j))
      (hS j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j)))
    (fun j => ofPositiveWeights (fun y => w j (e j (r.val j) y))
      (fun y => hw j (e j (r.val j) y))
      (hchild j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j)))
    (fun _ x => x) (fun j y => e j (r.val j) y) _ f
  intro j test
  have hG : 0 < (ofPositiveWeights (w j) (hw j) (htotal j)).mass
      (finiteEmbeddingRange (e j (r.val j))) := by
    rw [hcell]
    exact hS j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j)
  have h := ofPositiveWeights_condition_embedding_complexMean (w j) (hw j) (htotal j)
    (e j (r.val j)) (hchild j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j)) hG test
  simpa only [hcell, p] using h

theorem embedded_pi_cell_mixture_error {n : ℕ} {X R : Fin n → Type*}
    [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Fintype (R j)] [∀ j, DecidableEq (R j)]
    (w : ∀ j, X j → ℝ) (hw : ∀ j x, 0 ≤ w j x) (htotal : ∀ j, 0 < ∑ x, w j x)
    (F : ∀ j, X j → R j) (S : ∀ j, Finset (R j))
    (Y : ∀ j, R j → Type*) [∀ j r, Fintype (Y j r)]
    (e : ∀ j r, Y j r ↪ X j)
    (hcell : ∀ j r, finiteEmbeddingRange (e j r) = Finset.univ.filter (fun x => F j x = r))
    (hchild : ∀ j r, r ∈ S j → 0 < ∑ y, w j (e j r y))
    (f : (∀ j, X j) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    let p := fun j => ofPositiveWeights (w j) (hw j) (htotal j)
    ‖(pi p).complexMean f - ∑ r : piRestrictionSet S,
      ((∏ j, (p j).mass (Finset.univ.filter (fun x => F j x = r.val j)) : ℝ) : ℂ) *
        (pi (fun j => ofPositiveWeights (fun y => w j (e j (r.val j) y))
          (fun y => hw j (e j (r.val j) y))
          (hchild j (r.val j) ((mem_piRestrictionSet S r.val).mp r.property j)))).complexMean
            (fun y => f (fun j => e j (r.val j) (y j)))‖ ≤
      ∑ j, (p j).mass (Finset.univ.filter (fun x => F j x ∉ S j)) := by
  classical
  dsimp only
  rw [embedded_pi_cell_mixture w hw htotal F S Y e hcell hchild f]
  have h := pi_remove_bad_event_error (fun j => ofPositiveWeights (w j) (hw j) (htotal j))
    (fun j => Finset.univ.filter (fun x => F j x ∉ S j)) f hf
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, ← not_forall, ite_not] using h

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.DiagonalWrapComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def cyclicCarry {N : ℕ} (h n : ZMod N) : ℝ :=
  if N ≤ h.val + n.val then 1 else 0

noncomputable def circleCarryCutoff (δ : ℝ≥0) (x : CircleFourier.Circle) : ℝ :=
  linearCutoff (1 / 6) δ (dist x ((1 / 2 : ℝ) : CircleFourier.Circle))

noncomputable def smoothCyclicCarry (N : ℕ) (δ : ℝ≥0) (x : Fin 2 → ℤ) : ℝ :=
  circleCarryCutoff δ ((((x 0 : ℝ) + (x 1 : ℝ)) / (3 * N) : ℝ) : CircleFourier.Circle)

theorem circleCarryCutoff_range (δ : ℝ≥0) (x : CircleFourier.Circle) :
    0 ≤ circleCarryCutoff δ x ∧ circleCarryCutoff δ x ≤ 1 := linearCutoff_range _ _ _

theorem circleCarryCutoff_lipschitz (δ : ℝ≥0) (hδ : 0 < δ) :
    LipschitzWith δ⁻¹ (circleCarryCutoff δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  apply ((linearCutoff_lipschitz (1 / 6) δ hδ).dist_le_mul _ _).trans
  apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
  rw [Real.dist_eq]
  exact abs_dist_sub_le _ _ _

theorem circle_dist_half_of_unit_interval {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    dist (t : CircleFourier.Circle) ((1 / 2 : ℝ) : CircleFourier.Circle) = |t - 1 / 2| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  apply (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (by norm_num)).mpr
  norm_num only [abs_one]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem smoothCyclicCarry_eq_of_outside {N : ℕ} [NeZero N]
    (δ : ℝ≥0) (hδ : 0 < δ) (h n : ZMod N)
    (hn : n ∉ cyclicCutNeighborhood N ((N : ℤ) - h.val) (3 * N * (δ : ℝ))) :
    smoothCyclicCarry N δ ![(h.val : ℤ), (n.val : ℤ)] = cyclicCarry h n := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let s : ℝ := h.val + n.val
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs2 : s < 2 * N := by
    have hh : (h.val : ℝ) < N := Nat.cast_lt.mpr h.val_lt
    have hn' : (n.val : ℝ) < N := Nat.cast_lt.mpr n.val_lt
    dsimp [s]
    linarith
  have ht0 : 0 ≤ s / (3 * N) := by positivity
  have ht2 : s / (3 * N) ≤ 2 / 3 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hdist := circle_dist_half_of_unit_interval ⟨ht0, ht2.trans (by norm_num)⟩
  change linearCutoff (1 / 6) δ (dist ((s / (3 * N) : ℝ) : CircleFourier.Circle)
    ((1 / 2 : ℝ) : CircleFourier.Circle)) = cyclicCarry h n
  rw [hdist]
  by_cases hw : N ≤ h.val + n.val
  · have hsN : (N : ℝ) ≤ s := by dsimp [s]; exact_mod_cast hw
    have ht1 : 1 / 3 ≤ s / (3 * N) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith
    rw [linearCutoff_eq_one _ _ hδ (abs_le.mpr ⟨by linarith, by linarith⟩)]
    simp only [cyclicCarry, hw, ite_true]
  · have hsN : s < (N : ℝ) := by dsimp [s]; exact_mod_cast Nat.lt_of_not_ge hw
    have hgap := lt_of_not_ge (fun hh => hn ((mem_cyclicCutNeighborhood _ _ _ _).mpr hh))
    simp only [Int.cast_sub, Int.cast_natCast] at hgap
    rw [abs_of_neg (by dsimp [s] at hsN; linarith)] at hgap
    have hfar : 1 / 6 + (δ : ℝ) ≤ |s / (3 * N) - 1 / 2| := by
      rw [abs_of_neg (by
        have : s / (3 * N) < 1 / 3 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
        linarith)]
      have ht : s / (3 * N) ≤ 1 / 3 - (δ : ℝ) := by
        apply (div_le_iff₀ (by positivity)).mpr
        dsimp [s]
        nlinarith
      linarith
    rw [linearCutoff_eq_zero _ _ hfar]
    simp only [cyclicCarry, hw, ite_false]

theorem smoothCyclicCarry_mean_error {N : ℕ} [NeZero N] (δ : ℝ≥0) (hδ : 0 < δ) :
    (𝔼 x : Fin 2 → ZMod N,
      |cyclicCarry (x 0) (x 1) - smoothCyclicCarry N δ (fun j => ((x j).val : ℤ))|) ≤
      6 * (δ : ℝ) + 1 / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hrow (h : ZMod N) :
      (𝔼 n : ZMod N, |cyclicCarry h n - smoothCyclicCarry N δ ![(h.val : ℤ), (n.val : ℤ)]|) ≤
        6 * (δ : ℝ) + 1 / N := by
    let E := cyclicCutNeighborhood N ((N : ℤ) - h.val) (3 * N * (δ : ℝ))
    have hcard : (E.card : ℝ) ≤ 6 * N * (δ : ℝ) + 1 := by
      simpa only [show 2 * (3 * (N : ℝ) * (δ : ℝ)) = 6 * N * (δ : ℝ) by ring] using
        cyclicCutNeighborhood_card_le N ((N : ℤ) - h.val) (by positivity : 0 ≤ 3 * N * (δ : ℝ))
    have hcap (n : ZMod N) :
        |cyclicCarry h n - smoothCyclicCarry N δ ![(h.val : ℤ), (n.val : ℤ)]| ≤ 1 := by
      have hr := circleCarryCutoff_range δ
        (((((h.val : ℤ) : ℝ) + ((n.val : ℤ) : ℝ)) / (3 * N) : ℝ) : CircleFourier.Circle)
      change 0 ≤ smoothCyclicCarry N δ ![(h.val : ℤ), (n.val : ℤ)] ∧
        smoothCyclicCarry N δ ![(h.val : ℤ), (n.val : ℤ)] ≤ 1 at hr
      unfold cyclicCarry
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hh := expect_abs_le_of_exceptional_set E
      (fun n => cyclicCarry h n - smoothCyclicCarry N δ ![(h.val : ℤ), (n.val : ℤ)])
      (by norm_num : (0 : ℝ) ≤ 0) hcap (fun n hn => by
        rw [smoothCyclicCarry_eq_of_outside δ hδ h n hn, sub_self, abs_zero])
    simp only [zero_add, one_mul, ZMod.card] at hh
    apply hh.trans
    apply (div_le_iff₀ hN).mpr
    calc
      _ ≤ 6 * N * (δ : ℝ) + 1 := hcard
      _ = (6 * (δ : ℝ) + 1 / N) * N := by field_simp
  rw [expect_fin_two]
  exact (Finset.expect_le_expect (fun h _ => hrow h)).trans_eq (Fintype.expect_const _)

theorem exists_smoothCyclicCarry_expansion (N : ℕ) (δ : ℝ≥0) (hδ : 0 < δ)
    {p : ℝ} (hp : 0 ≤ p) (hinv : (δ : ℝ)⁻¹ ≤ Real.exp p) :
    Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 (p + 4)
      (fun x => (smoothCyclicCarry N δ x : ℂ))) := by
  let Ψ : (Fin 1 → CircleFourier.Circle) → ℂ := fun v => (circleCarryCutoff δ (v 0) : ℂ)
  have hΨ (v : Fin 1 → CircleFourier.Circle) : ‖Ψ v‖ ≤ (1 : ℝ≥0) := by
    change ‖(circleCarryCutoff δ (v 0) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (circleCarryCutoff_range δ _).1]
    exact (circleCarryCutoff_range δ _).2
  have hcoord : LipschitzWith 1 (fun v : Fin 1 → CircleFourier.Circle => v 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [NNReal.coe_one, one_mul] using dist_le_pi_dist v w 0
  have hLip : LipschitzWith δ⁻¹ Ψ := by
    simpa only [mul_one, one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp ((circleCarryCutoff_lipschitz δ hδ).comp hcoord)
  let T := RationalTorus.affineNiltest 1 0
    (fun _ : Fin 2 => fun _ : Fin 1 => 1 / (3 * (N : ℝ))) Ψ 1 δ⁻¹ hΨ hLip
  have hlog : Real.log (3 + (δ : ℝ)⁻¹) ≤ p + 4 := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have h1 := Real.one_le_exp hp
    have h4 : 4 ≤ Real.exp (4 : ℝ) := by linarith [Real.add_one_le_exp (4 : ℝ)]
    rw [Real.exp_add]
    nlinarith
  have hT : T.ComplexityLE (p + 4) :=
    RationalTorus.affineNiltest_complexity 1 0
      (fun _ : Fin 2 => fun _ : Fin 1 => 1 / (3 * (N : ℝ))) Ψ 1 δ⁻¹ hΨ hLip
      (by linarith) (by norm_num; linarith)
      (by simpa only [NNReal.coe_one, NNReal.coe_inv, show (2 : ℝ) + 1 = 3 by norm_num] using hlog)
  refine ⟨NativeIntegerExpansion.ofTest T hT ?_⟩
  intro x
  simp only [T, RationalTorus.affineNiltest_eval, smoothCyclicCarry, Ψ,
    Fin.sum_univ_two,
    Pi.add_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_add]
  apply congrArg (fun t : ℝ => (circleCarryCutoff δ (t : CircleFourier.Circle) : ℂ))
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem smoothCyclicCarry_fixed_shift_mean_error {N : ℕ} [NeZero N]
    (δ : ℝ≥0) (hδ : 0 < δ) (k : ZMod N) :
    (𝔼 n : ZMod N, |cyclicCarry k n -
      smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)]|) ≤ 6 * (δ : ℝ) + 1 / N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let E := cyclicCutNeighborhood N ((N : ℤ) - k.val) (3 * N * (δ : ℝ))
  have hcard : (E.card : ℝ) ≤ 6 * N * (δ : ℝ) + 1 := by
    simpa only [show 2 * (3 * (N : ℝ) * (δ : ℝ)) = 6 * N * (δ : ℝ) by ring] using
      cyclicCutNeighborhood_card_le N ((N : ℤ) - k.val) (by positivity : 0 ≤ 3 * N * (δ : ℝ))
  have hcap (n : ZMod N) :
      |cyclicCarry k n - smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)]| ≤ 1 := by
    have hr := circleCarryCutoff_range δ
      (((((k.val : ℤ) : ℝ) + ((n.val : ℤ) : ℝ)) / (3 * N) : ℝ) : CircleFourier.Circle)
    change 0 ≤ smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)] ∧
      smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)] ≤ 1 at hr
    unfold cyclicCarry
    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hh := expect_abs_le_of_exceptional_set E
    (fun n => cyclicCarry k n - smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)])
    (by norm_num : (0 : ℝ) ≤ 0) hcap (fun n hn => by
      rw [smoothCyclicCarry_eq_of_outside δ hδ k n hn, sub_self, abs_zero])
  simp only [zero_add, one_mul, ZMod.card] at hh
  apply hh.trans
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ 6 * N * (δ : ℝ) + 1 := hcard
    _ = (6 * (δ : ℝ) + 1 / N) * N := by field_simp

theorem exists_fixed_shift_smoothCyclicCarry_expansion (N : ℕ) (δ : ℝ≥0)
    (hδ : 0 < δ) {p : ℝ} (hp : 0 ≤ p) (hinv : (δ : ℝ)⁻¹ ≤ Real.exp p) (k : ℤ) :
    Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 (p + 4)
      (fun x => (smoothCyclicCarry N δ ![k, x 1] : ℂ))) := by
  obtain ⟨E⟩ := exists_smoothCyclicCarry_expansion N δ hδ hp hinv
  let A : Fin 2 → Fin 2 → ℤ := ![![0, 0], ![0, 1]]
  let b : Fin 2 → ℤ := ![k, 0]
  have hinput (x : Fin 2 → ℤ) : integerAffineMap A b x = ![k, x 1] := by
    funext i
    fin_cases i <;> simp [integerAffineMap, A, b, Fin.sum_univ_two]
  simpa only [hinput] using
    (show Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 (p + 4)
      (fun x => (smoothCyclicCarry N δ (integerAffineMap A b x) : ℂ))) from
        ⟨E.affinePullback A b⟩)

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

theorem exists_quadratic_diagonal_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p),
      NativeIntegerVectorEquivalence 1 ((p + C) ^ C)
        (fun k (x : Fin 2 → ℤ) => W.eval k (fun _ => x 1 + x 0))
        (fun k : (Fin W.outputDim × Fin W.outputDim) ×
            (Fin W.outputDim × Fin W.outputDim) => fun x =>
          (W.eval k.1.1 (fun _ => x 1) * W.eval k.1.2 (correlationInput (x 1) (x 0))) *
            (W.eval k.2.1 (correlationInput (x 0) (x 1)) * W.eval k.2.2 (fun _ => x 0))) := by
  have hbound : mixedCorrelationDegree 1 = (fun _ : Fin 2 => 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hbound]
  obtain ⟨C, hC, hexpand⟩ := exists_translation_expansion_equivalence ([0, 1] : List (Fin 2))
  refine ⟨C, hC, ?_⟩
  intro p W
  let a : Option (Fin 2) → Fin 2 := fun j => match j with
    | none => 0
    | some _ => 1
  have E := (hexpand W (by decide)).coordinatePullback a
  have hleft (k : Fin W.outputDim) (x : Fin 2 → ℤ) :
      W.eval k (coordinateTranslatedInput [0, 1] (fun j => x (a j))) =
        W.eval k (fun _ => x 1 + x 0) := by
    apply congrArg (W.eval k)
    funext i
    fin_cases i <;> simp [coordinateTranslatedInput, a]
  have hright (k : (Fin W.outputDim × Fin W.outputDim) ×
      (Fin W.outputDim × Fin W.outputDim)) (x : Fin 2 → ℤ) :
      coordinateTranslationExpansion W.eval [0, 1] k (fun j => x (a j)) =
      (W.eval k.1.1 (fun _ => x 1) * W.eval k.1.2 (correlationInput (x 1) (x 0))) *
        (W.eval k.2.1 (correlationInput (x 0) (x 1)) * W.eval k.2.2 (fun _ => x 0)) := by
    simp only [coordinateTranslationExpansion]
    apply congrArg₂ (fun z w : ℂ => z * w)
    · apply congrArg₂ (fun z w : ℂ => z * w)
      · rfl
      · apply congrArg (W.eval k.1.2)
        funext i
        fin_cases i <;> rfl
    · apply congrArg₂ (fun z w : ℂ => z * w)
      · apply congrArg (W.eval k.2.1)
        funext i
        fin_cases i <;> rfl
      · apply congrArg (W.eval k.2.2)
        funext i
        fin_cases i <;> rfl
  refine ⟨E.left_dimension, E.right_dimension, ?_⟩
  intro k l
  obtain ⟨F⟩ := E.expansion k l
  exact ⟨by simpa only [Fintype.card_fin, Nat.reduceSub, hleft, hright] using F⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def quadraticDiagonalDerivative (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.eval a.1 (fun _ => x 1) * star (W.eval a.2 (fun _ => x 1 + x 0))

noncomputable def quadraticMixedTriple (a : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  star ((W.eval a.1 (correlationInput (x 1) (x 0)) *
    W.eval a.2.1 (correlationInput (x 0) (x 1))) * W.eval a.2.2 (fun _ => x 0))

theorem quadraticDiagonalDerivative_norm (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.quadraticDiagonalDerivative a x‖ ≤ 1 := by
  simp only [quadraticDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem quadraticMixedTriple_norm (a : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.quadraticMixedTriple a x‖ ≤ 1 := by
  simp only [quadraticMixedTriple, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans
      (W.norm_eval _ _))).trans (W.norm_eval _ _)

theorem quadraticDiagonalDerivative_unit (x : Fin 2 → ℤ) :
    ∑ a, ‖W.quadraticDiagonalDerivative a x‖ ^ 2 = 1 := by
  simp only [quadraticDiagonalDerivative, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]

theorem quadraticMixedTriple_unit (x : Fin 2 → ℤ) :
    ∑ a, ‖W.quadraticMixedTriple a x‖ ^ 2 = 1 := by
  simp only [quadraticMixedTriple, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, W.unit_eval, mul_one]

theorem exists_quadratic_diagonal_derivative_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p),
      NativeIntegerVectorEquivalence 1 ((p + C) ^ C)
        W.quadraticDiagonalDerivative W.quadraticMixedTriple := by
  obtain ⟨A, _, hdiag⟩ := exists_quadratic_diagonal_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + 3 * X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have ha : 0 ≤ (p + A) ^ A := by positivity
  have hsum : (p + A) ^ A + 3 * p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hcost : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have htwo : 2 * p ≤ (p + C) ^ C := by linarith
  have hthree : 3 * p ≤ (p + C) ^ C := by linarith
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have hdim2 := card_product_le_exp_two hdim hdim
  have hdim3 : (Fintype.card (Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) : ℝ) ≤
      Real.exp (3 * p) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    apply (mul_le_mul hdim hdim2 (Nat.cast_nonneg _) (Real.exp_nonneg _)).trans_eq
    rw [← Real.exp_add]
    congr 1
    ring
  refine ⟨hdim2.trans (Real.exp_le_exp.mpr htwo),
    hdim3.trans (Real.exp_le_exp.mpr hthree), ?_⟩
  intro a b
  obtain ⟨F⟩ := (hdiag W).expansion a.2 ((a.1, b.1), (b.2.1, b.2.2))
  have heq : (fun x : Fin 2 → ℤ => star (W.eval a.2 (fun _ => x 1 + x 0) *
      star ((W.eval a.1 (fun _ => x 1) * W.eval b.1 (correlationInput (x 1) (x 0))) *
        (W.eval b.2.1 (correlationInput (x 0) (x 1)) * W.eval b.2.2 (fun _ => x 0))))) =
      (fun x => W.quadraticDiagonalDerivative a x * star (W.quadraticMixedTriple b x)) := by
    funext x
    simp only [quadraticDiagonalDerivative, quadraticMixedTriple, star_mul, star_star]
    ring
  exact ⟨heq ▸ F.conjugate.mono hcost⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open RationalFilteredNilmanifold
open scoped TensorProduct BigOperators

attribute [local instance] NativeMultidegreeNilcharacter.lie NativeMultidegreeNilcharacter.algebra
  NativeMultidegreeNilcharacter.topology NativeMultidegreeNilcharacter.topologicalAdd
  NativeMultidegreeNilcharacter.continuousSMul NativeMultidegreeNilcharacter.hausdorff

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def cyclicDiagonalDerivative {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) : ℂ :=
  W.eval a.1 (fun _ => ((x 1).val : ℤ)) *
    star (W.eval a.2 (fun _ => ((x 0 + x 1).val : ℤ)))

noncomputable def wrappedDiagonalDerivative (N : ℕ)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  W.eval a.1 (fun _ => x 1) * star (W.eval a.2 (fun _ => x 1 + x 0 - N))

noncomputable def diagonalWrapCoefficient (N : ℕ) (j k : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  W.eval k (fun _ => x 1 + x 0) * star (W.eval j (fun _ => x 1 + x 0 - N))

theorem wrappedDiagonalDerivative_norm (N : ℕ) (a : Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.wrappedDiagonalDerivative N a x‖ ≤ 1 := by
  simp only [wrappedDiagonalDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem diagonalWrapCoefficient_norm (N : ℕ) (j k : Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.diagonalWrapCoefficient N j k x‖ ≤ 1 := by
  simp only [diagonalWrapCoefficient, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans (W.norm_eval _ _)

theorem wrappedDiagonalDerivative_resolution (N : ℕ)
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) :
    W.wrappedDiagonalDerivative N a x =
      ∑ k, W.diagonalWrapCoefficient N a.2 k x * W.quadraticDiagonalDerivative (a.1, k) x := by
  have h := complex_unit_vector_resolution
    (fun k => W.eval k (fun _ => x 1 + x 0)) (W.unit_eval _)
    (star (W.eval a.2 (fun _ => x 1 + x 0 - N)))
  calc
    _ = W.eval a.1 (fun _ => x 1) *
        ∑ k, (star (W.eval a.2 (fun _ => x 1 + x 0 - N)) *
          star (W.eval k (fun _ => x 1 + x 0))) * W.eval k (fun _ => x 1 + x 0) := by
      rw [← h]
      rfl
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [diagonalWrapCoefficient, quadraticDiagonalDerivative]
      ring

theorem cyclicDiagonalDerivative_branches {N : ℕ} [NeZero N]
    (a : Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) :
    W.cyclicDiagonalDerivative a x =
      (1 - (cyclicCarry (x 0) (x 1) : ℂ)) *
          W.quadraticDiagonalDerivative a (fun z => ((x z).val : ℤ)) +
        (cyclicCarry (x 0) (x 1) : ℂ) *
          W.wrappedDiagonalDerivative N a (fun z => ((x z).val : ℤ)) := by
  have hval := cyclic_representative_add (x 0) (x 1)
  have hlt := (x 0).val_lt
  by_cases hw : N ≤ (x 0).val + (x 1).val
  · have hcut : N - (x 0).val ≤ (x 1).val := by omega
    simp only [cyclicCarry, hw, ite_true, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add,
      cyclicDiagonalDerivative, wrappedDiagonalDerivative]
    rw [hval, ite_eq_left hcut]
  · have hcut : ¬N - (x 0).val ≤ (x 1).val := by omega
    simp only [cyclicCarry, hw, ite_false, Complex.ofReal_zero, sub_zero, zero_mul, one_mul, add_zero,
      cyclicDiagonalDerivative, quadraticDiagonalDerivative]
    rw [hval, ite_eq_right hcut, sub_zero]

theorem exists_diagonalWrapCoefficient_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (N : ℕ)
      (j k : Fin W.outputDim),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + C) ^ C)
        (W.diagonalWrapCoefficient N j k)) := by
  obtain ⟨C, hC, htranslate⟩ :=
    RationalFilteredNilmanifold.UnitVerticalObservable.exists_integer_translation_equivalence_budget 1
  refine ⟨C, hC, ?_⟩
  intro p W N j k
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
  have E := htranslate W.model V (W.multi.orbitToOrdinary W.orbit) hp W.complexity.1 hdim
    0 (fun _ => -(N : ℤ))
  let A : Fin 2 → ((Fin 2 → ℤ) →+ ℤ) := fun _ =>
    { toFun := fun x => x 1 + x 0, map_zero' := by simp,
      map_add' := fun x y => by simp only [Pi.add_apply]; ring }
  obtain ⟨F⟩ := E.expansion k j
  have H := F.linearPullbackHom A
  have heval (i : Fin W.outputDim) (x : Fin 2 → ℤ) (c : ℤ) :
      V.observable i (QuotientGroup.mk (W.model.filtration.realification.polynomialOrbitEval
        (fun _ : Fin 2 => 1) ((fun l => A l x) + fun _ => c) (W.multi.orbitToOrdinary W.orbit))) =
      W.eval i (fun _ => x 1 + x 0 + c) := by
    rw [W.multi.orbitToOrdinary_eval]
    rfl
  have heq : (W.diagonalWrapCoefficient N j k) =
      (fun x => V.observable k (QuotientGroup.mk (W.model.filtration.realification.polynomialOrbitEval
          (fun _ : Fin 2 => 1) ((fun l => A l x) + 0) (W.multi.orbitToOrdinary W.orbit))) *
        star (V.observable j (QuotientGroup.mk (W.model.filtration.realification.polynomialOrbitEval
          (fun _ : Fin 2 => 1) ((fun l => A l x) + fun _ => -(N : ℤ))
          (W.multi.orbitToOrdinary W.orbit))))) := by
    funext x
    rw [show (0 : Fin 2 → ℤ) = (fun _ => 0) from rfl, heval, heval]
    simp only [diagonalWrapCoefficient, add_zero, sub_eq_add_neg]
  exact ⟨heq.symm ▸ H⟩

end Erdos3.NativeMultidegreeNilcharacter

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AnisotropicGoodKernelComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory BooleanCubeKernel
open scoped BigOperators NNReal

noncomputable def anisotropicSpatialDetAllowance (I : Type*) [Fintype I] (C : ℝ) : ℝ :=
  (Fintype.card (Unit ⊕ I)).factorial * C ^ Fintype.card (Unit ⊕ I)

noncomputable def anisotropicSpatialMeshThreshold {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (N : Type*) [Fintype N] (C : ℝ) : ℝ :=
  2 * (1 + 4 ^ (Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N)) *
    ((Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I) : ℝ) * probabilityProfileLipschitz)) *
      anisotropicSpatialDetAllowance I C

noncomputable def anisotropicSpatialError {I J : Type*} [Fintype I] [Fintype J]
    (s : I ↪ J) (N : Type*) [Fintype N] (B : ℕ) (κ C ρ ξ : ℝ) : ℝ :=
  normalizedFiberErrorConstant (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s ⊕ N))
    ((B : ℝ) ^ (Fintype.card I + 1)) (physicalSpatialInverseBound I κ)
    (Fintype.card (UnselectedColumn s ⊕ N)) 1 1
    ((Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I)) * probabilityProfileLipschitz) *
      anisotropicSpatialDetAllowance I C / ρ +
  (B : ℝ) ^ (Fintype.card I + 1) *
    (spatialKernelErrorConstant (Fintype.card (Unit ⊕ I)) (Fintype.card (UnselectedColumn s))
      (physicalSpatialInverseBound I κ) 1
      ((Fintype.card (UnselectedColumn s) + Fintype.card (Unit ⊕ I)) * probabilityProfileLipschitz) *
        (Fintype.card N * ξ))

theorem anisotropicSpatial_original_error {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    (root : J → ℤ) (D : Matrix I J ℤ) (s : I ↪ J)
    (C : Matrix (Unit ⊕ I) N ℤ) (Q : N → ℝ)
    {A R L κ C₀ ρ ξ : ℝ} {B : ℕ}
    (hA : 0 < A) (hR : 0 < R) (hL : 0 < L) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hC₀ : 1 ≤ C₀) (hr : ∀ j, |(root j : ℝ)| * R ≤ A)
    (hD : ∀ i j, |(D i j : ℝ)| ≤ L)
    (hrC : ∀ j, |(root j : ℝ)| ≤ C₀) (hDC : ∀ i j, |(D i j : ℝ)| ≤ C₀)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|)
    (hperiod : HasBoundedScalarPeriod D.mulVecLin.range B)
    (hQ : ∀ j, 0 < Q j) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hC : ∀ i j, |(C i j : ℝ)| * Q j ≤ ξ * physicalSpatialOutputScale I A R L i)
    (hscaleA : ρ ≤ A) (hscaleR : ρ ≤ R) (hscaleQ : ∀ j, ρ ≤ Q j)
    (hmesh : anisotropicSpatialMeshThreshold s N C₀ ≤ ρ) :
    let hp := (anisotropicSpatialPivot_control root D s hA hR hL hκ hr hD hminor).1
    ∀ v, |(∏ i, physicalSpatialOutputScale I A R L i) *
        (anisotropicSpatialOutputLaw root D C A R Q hA hR hQ v).toReal -
      maskedIntegerImageDensity (selectedSpatialPivot root D s)
        (Matrix.fromCols (selectedSpatialFreeColumns root D s) C) (physicalSpatialOutputScale I A R L)
        (anisotropicSpatialKernelDensity s root D hp A R L hA hR hL) v| ≤
      anisotropicSpatialError s N B κ C₀ ρ ξ := by
  intro hp
  let M := selectedSpatialPivot root D s
  let M' := selectedSpatialFreeColumns root D s
  let S := anisotropicSpatialScale I A R
  let P := physicalSpatialOutputScale I A R L
  let lip : ℝ≥0 := (Fintype.card (UnselectedColumn s ⊕ N) + Fintype.card (Unit ⊕ I)) * probabilityProfileLipschitz
  have hS := anisotropicSpatialScale_pos I hA hR
  have hP := physicalSpatialOutputScale_pos I hA hR hL
  have hFree : ∀ j, 0 < Sum.elim (fun _ : UnselectedColumn s => R) Q j := by
    rintro (j | j)
    · exact hR
    · exact hQ j
  have hscaleS : ∀ i, ρ ≤ S i := by
    rintro (i | i)
    · exact hscaleA
    · exact hscaleR
  have hscaleFree : ∀ j, ρ ≤ Sum.elim (fun _ : UnselectedColumn s => R) Q j := by
    rintro (j | j)
    · exact hscaleR
    · exact hscaleQ j
  have hcoeff : ∀ i j, |(M i j : ℝ)| ≤ C₀ * (1 : ℝ) ^ 0 := by
    intro i j
    have heq : M = (physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s) :=
      (physicalCubeCoefficient_pivot root D s).symm
    rw [heq]
    simpa only [Matrix.submatrix_apply, id_eq, pow_zero, mul_one] using
      physicalCube_coefficient_bound root D hC₀ hrC hDC i (physicalCubePivotIndex s j)
  have hdet : (M.det.natAbs : ℝ) ≤ anisotropicSpatialDetAllowance I C₀ := by
    simpa only [anisotropicSpatialDetAllowance, one_pow, mul_one] using
      integerPivot_polynomial_period_bound M 0 hcoeff
  have hm := enormousCoefficient_mesh_conditions (j := Fintype.card (Unit ⊕ I)) (h := 0)
    (D := anisotropicSpatialDetAllowance I C₀)
    (Z := 4 ^ (Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N)) * (lip : ℝ))
    (L := 1) (H := ρ) (by unfold anisotropicSpatialDetAllowance; positivity) (by positivity)
    (by norm_num) hρ (by
      simpa only [anisotropicSpatialMeshThreshold, lip, NNReal.coe_mul, NNReal.coe_add,
        NNReal.coe_natCast, one_pow, mul_one] using hmesh)
  simp only [one_pow, mul_one, div_one] at hm
  have hsmallMass : 4 ^ (Fintype.card (Unit ⊕ I) + Fintype.card (UnselectedColumn s ⊕ N)) *
      (lip : ℝ) * ((M.det.natAbs : ℝ) / ρ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdet hρ.le) (by positivity)).trans hm.2
  have hindex : ((pivotFullImage M (Matrix.fromCols M' C)).toAddSubgroup.index : ℝ) ≤
      (B : ℝ) ^ (Fintype.card I + 1) := by
    exact_mod_cast selectedSpatial_extended_index root D s C hperiod
  have hinv : ‖(normalizedPivotEquiv M hp S P hS hP).symm.toContinuousLinearMap‖ ≤
      physicalSpatialInverseBound I κ := by
    rw [normalizedPivotEquiv_inverse_eq]
    exact (anisotropicSpatialPivot_control root D s hA hR hL hκ hr hD hminor).2
  have hcol := anisotropicSpatial_free_norm_bound root D s C Q hA hR hL hξ1
    (fun j => (hQ j).le) hr hD hC
  have hmove : ∀ n, smoothProductProfile N n ≠ 0 →
      ‖matrixSupCLM (normalizedIntegerColumns C Q P) n‖ ≤ Fintype.card N * ξ := by
    apply supported_column_displacement _ _ (smoothProductProfile_zero_outside N)
    simpa only [mul_one] using normalizedIntegerColumns_variable_norm_bound C Q P hP hξ0
      (fun j => (hQ j).le) hC
  have hfull : LipschitzWith lip
      (splitFreeProfile (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) (smoothProductProfile N)) := by
    rw [splitFreeProfile_smooth]
    exact smoothSplitProfile_lipschitz _ _
  have hbound : ∀ p, ‖splitFreeProfile
      (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) (smoothProductProfile N) p‖ ≤ 1 := by
    rw [splitFreeProfile_smooth]
    exact smoothSplitProfile_norm_le _ _
  obtain ⟨hM, hpoint, _⟩ := normalizedSpatial_probability_comparison M hp M' C S P
    (fun _ : UnselectedColumn s => R) Q hS hP hFree
    (smoothSplitProfile (UnselectedColumn s) (Unit ⊕ I)) (smoothProductProfile N)
    (fun p => (smoothSplitProfile_range _ _ p).1) (fun n => (smoothProductProfile_range _ n).1)
    (smoothSplitProfile_lipschitz _ _) (smoothProductProfile_contDiff N).continuous hfull
    0 zero_le_one (mul_nonneg (Nat.cast_nonneg _) hξ0) hρ zero_le_one hscaleS hscaleFree
    (hdet.trans hm.1) hcoeff (smoothSplitProfile_zero_outside _ _) (smoothProductProfile_zero_outside N)
    (smoothSplitProfile_integral _ _) (smoothProductProfile_integral N)
    (by simpa only [max_self, show (2 : ℝ) * 1 + 2 = 4 by norm_num] using hsmallMass)
    hbound hindex hinv hcol hmove
  rw [← smoothSelectedSpatial_anisotropic_law root D s C hA hR Q hQ]
  simpa only [splitFreeProfile_smooth, max_self, one_pow, mul_one, lip, M, M', S, P,
    smoothIntegerImagePMF, anisotropicSpatialError, anisotropicSpatialDetAllowance,
    anisotropicSpatialKernelDensity] using hpoint

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators

theorem goodScalarKernelTuple_anisotropic_error {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]
    {L B : ℕ} (hL : 0 < L) (s : I ↪ J) (x : J → IntegerScalarCubeBox I L)
    (root : J → ℤ) (C : Matrix (Unit ⊕ I) N ℤ) (Q : N → ℝ)
    {A R κ C₀ ρ ξ : ℝ} (hA : 0 < A) (hR : 0 < R) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple s κ B x) (hC₀ : 1 ≤ C₀) (hLC : (L : ℝ) ≤ C₀)
    (hr : ∀ j, |(root j : ℝ)| * R ≤ A) (hrC : ∀ j, |(root j : ℝ)| ≤ C₀)
    (hQ : ∀ j, 0 < Q j) (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hC : ∀ i j, |(C i j : ℝ)| * Q j ≤ ξ * physicalSpatialOutputScale I A R L i)
    (hscaleA : ρ ≤ A) (hscaleR : ρ ≤ R) (hscaleQ : ∀ j, ρ ≤ Q j)
    (hmesh : anisotropicSpatialMeshThreshold s N C₀ ≤ ρ) :
    let hp := goodScalarKernelTuple_spatial_det_ne_zero s x root hκ hx
    ∀ v, |(∏ i, physicalSpatialOutputScale I A R L i) *
        (anisotropicSpatialOutputLaw root (scalarCubeDifferenceMatrix x) C A R Q hA hR hQ v).toReal -
      maskedIntegerImageDensity (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) s)
        (Matrix.fromCols (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) s) C)
        (physicalSpatialOutputScale I A R L)
        (anisotropicSpatialKernelDensity s root (scalarCubeDifferenceMatrix x) hp A R L
          hA hR (Nat.cast_pos.mpr hL)) v| ≤ anisotropicSpatialError s N B κ C₀ ρ ξ := by
  intro hp
  have hD : ∀ i j, |(scalarCubeDifferenceMatrix x i j : ℝ)| ≤ L := by
    intro i j
    have hi := Finset.mem_Ico.mp (x j (some i)).property
    exact_mod_cast (abs_le.mpr ⟨hi.1, hi.2.le⟩)
  have hminor : κ ≤ |(Matrix.of (fun i j => (scalarCubeDifferenceMatrix x i (s j) : ℝ) / (L : ℝ))).det| := by
    change κ ≤ |(normalizedScalarCubePivot s x).det|
    rw [normalizedScalarCubePivot_det]
    exact hx.1.le
  exact anisotropicSpatial_original_error root (scalarCubeDifferenceMatrix x) s C Q
    hA hR (Nat.cast_pos.mpr hL) hκ hρ hC₀ hr hD hrC (fun i j => (hD i j).trans hLC)
    hminor hx.2 hQ hξ0 hξ1 hC hscaleA hscaleR hscaleQ hmesh

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.MixedAssignmentSampling
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def mixedChoiceAssignmentEquiv (s n : ℕ) :
    (Fin (mixedRepeatedCoordinates s).length → Fin (n + 1)) ≃ (Fin s → Fin (n + 1)) where
  toFun v j := v (Fin.cast (mixedRepeatedCoordinates_length s).symm j)
  invFun v j := v (Fin.cast (mixedRepeatedCoordinates_length s) j)
  left_inv v := by funext j; rfl
  right_inv v := by funext j; rfl

def mixedChoiceSample {s n : ℕ} (h : ℤ) (y : Fin (n + 1) → ℤ)
    (j : Fin (n + 1) × MixedReplicatedIndex s) : ℤ :=
  correlationInput h (y j.1) j.2.1

theorem mixedChoiceSample_head {s n : ℕ} (h : ℤ) (y : Fin (n + 1) → ℤ) (a : Fin (n + 1)) :
    mixedChoiceSample h y (a, mixedHead s) = h := rfl

theorem mixedChoiceSample_replica {s n : ℕ} (h : ℤ) (y : Fin (n + 1) → ℤ)
    (a : Fin (n + 1)) (j : Fin s) : mixedChoiceSample h y (a, mixedReplica j) = y a := rfl

theorem mixedChoiceSample_sum {s n : ℕ} (h : ℤ) (y : Fin (n + 1) → ℤ) :
    finiteChoiceCoordinateInput (mixedRepeatedCoordinates s) (mixedChoiceSample h y) =
      mixedReplicatedInput h (fun _ : Fin s => ∑ a, y a) := by
  funext j
  rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
  · rw [mixedReplicatedInput_head]
    simp [finiteChoiceCoordinateInput, mem_mixedRepeatedCoordinates, mixedHead,
      mixedChoiceSample, correlationInput]
  · rw [mixedReplicatedInput_replica]
    have hi : mixedReplica i ∈ mixedRepeatedCoordinates s :=
      (mem_mixedRepeatedCoordinates s _).mpr rfl
    simp only [finiteChoiceCoordinateInput, hi, ite_true, mixedChoiceSample_replica]

theorem mixedChoiceSample_leaf {s n : ℕ} (h : ℤ) (y : Fin (n + 1) → ℤ)
    (v : Fin (mixedRepeatedCoordinates s).length → Fin (n + 1)) :
    finiteChoiceLeafInput (mixedRepeatedCoordinates s) v (mixedChoiceSample h y) =
      mixedReplicatedInput h (fun j => y (mixedChoiceAssignmentEquiv s n v j)) := by
  funext j
  rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
  · rw [mixedReplicatedInput_head]
    have hnot : mixedHead s ∉ mixedRepeatedCoordinates s := by
      simp [mem_mixedRepeatedCoordinates, mixedHead]
    rw [finiteChoiceLeafInput_of_not_mem _ v _ _ hnot]
    rfl
  · rw [mixedReplicatedInput_replica]
    let k : Fin (mixedRepeatedCoordinates s).length := Fin.cast (mixedRepeatedCoordinates_length s).symm i
    have H := finiteChoiceLeafInput_get (mixedRepeatedCoordinates s)
      (mixedRepeatedCoordinates_nodup s) v (mixedChoiceSample h y) k
    rw [mixedRepeatedCoordinates_get] at H
    have hk : Fin.cast (mixedRepeatedCoordinates_length s) k = i := rfl
    rw [hk, mixedChoiceSample_replica] at H
    exact H

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedPhysicalLongImage
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerMappedJetMatrix_eq_boundedCoefficient {Z X K α O : Type*}
    [DecidableEq α] [Fintype K] (h : ℕ) (input : K → Option α → Z ⊕ X)
    (z : Z → ℤ) (rows : O → Finset α) (x : X → ℤ) :
    integerMappedJetMatrix (fun e : VectorPolynomial.BoundedCoefficientExponent K h => e.val)
      input z rows x =
      boundedCoefficientJetMatrix (fun k => Sum.elim z x (input k none))
        (fun i k => Sum.elim z x (input k (some i))) h rows := rfl

noncomputable def translatedIntegerMappedJetMatrix {Z X K α O N : Type*} [DecidableEq α]
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℤ)
    (rows : O → Finset α) (x : X → ℤ) (c : K → ℤ) : Matrix O N ℤ :=
  integerJetMatrix (fun n => MvPolynomial.monomial (e n) 1)
    (fun t k => c k + integerMappedCubeTuple input z x t k) rows

theorem translatedIntegerMappedJetMatrix_zero {Z X K α O N : Type*} [DecidableEq α]
    (e : N → K →₀ ℕ) (input : K → Option α → Z ⊕ X) (z : Z → ℤ)
    (rows : O → Finset α) (x : X → ℤ) :
    translatedIntegerMappedJetMatrix e input z rows x (fun _ => 0) =
      integerMappedJetMatrix e input z rows x := by
  simp only [translatedIntegerMappedJetMatrix, zero_add, integerMappedJetMatrix]

theorem translatedIntegerMappedJetMatrix_eq_boundedCoefficient {Z X K α O : Type*}
    [DecidableEq α] [Fintype K] (h : ℕ) (input : K → Option α → Z ⊕ X)
    (z : Z → ℤ) (rows : O → Finset α) (x : X → ℤ) (c : K → ℤ) :
    translatedIntegerMappedJetMatrix (fun e : VectorPolynomial.BoundedCoefficientExponent K h => e.val)
      input z rows x c =
      boundedCoefficientJetMatrix (fun k => c k + Sum.elim z x (input k none))
        (fun i k => Sum.elim z x (input k (some i))) h rows := by
  have hv : (fun t k => c k + integerMappedCubeTuple input z x t k) =
      integerAffineCube (fun k => c k + Sum.elim z x (input k none))
        (fun i k => Sum.elim z x (input k (some i))) := by
    funext t k
    simp only [integerMappedCubeTuple, integerAffineCube, add_assoc]
  change integerJetMatrix
      (fun e : VectorPolynomial.BoundedCoefficientExponent K h => MvPolynomial.monomial e.val 1)
      (fun t k => c k + integerMappedCubeTuple input z x t k) rows =
    integerJetMatrix
      (fun e : VectorPolynomial.BoundedCoefficientExponent K h => MvPolynomial.monomial e.val 1)
      (integerAffineCube (fun k => c k + Sum.elim z x (input k none))
        (fun i k => Sum.elim z x (input k (some i)))) rows
  rw [hv]

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S

variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} (rows : ∀ j, O j → Finset α)

omit [DecidableEq α] in
theorem allocatedPhysicalCube_mapped_root (c : LayerSamplerVariables G I n B → ℤ) :
    (fun k => c k + Sum.elim (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u)) (principalTupleIntegers v) ((partitionedPrincipalInput grid (fun g a => (g, a))) k none)) =
      allocatedPhysicalCubeRoot B U b S c x (principalAxisJoin grid u v) := by
  funext k
  rw [partitionedPrincipalInput_value]
  cases k <;> rfl

omit [DecidableEq α] in
theorem allocatedPhysicalCube_mapped_directions :
    (fun i k => Sum.elim (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u)) (principalTupleIntegers v) ((partitionedPrincipalInput grid (fun g a => (g, a))) k (some i))) = (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) := by
  funext i k
  rw [partitionedPrincipalInput_value]
  cases k <;> rfl

noncomputable def allocatedTranslatedPartitionedJetMatrix
    (c : LayerSamplerVariables G I n B → ℤ) (j : Fin m) :
    Matrix (O j) (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) ℤ :=
  translatedIntegerMappedJetMatrix Subtype.val (partitionedPrincipalInput grid (fun g a => (g, a))) (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u)) (rows j) (principalTupleIntegers v) c

theorem allocatedTranslatedPartitionedJetMatrix_eq_physical
    (c : LayerSamplerVariables G I n B → ℤ) (j : Fin m) :
    allocatedTranslatedPartitionedJetMatrix B U b S x u v rows c j =
      boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S c x (principalAxisJoin grid u v)) (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) (j.val + 1) (rows j) := by
  unfold allocatedTranslatedPartitionedJetMatrix
  rw [translatedIntegerMappedJetMatrix_eq_boundedCoefficient,
    allocatedPhysicalCube_mapped_root, allocatedPhysicalCube_mapped_directions]

theorem allocatedPartitionedJetMatrix_eq_physical (j : Fin m) :
    allocatedPartitionedJetMatrix B U b S x u v rows j =
      boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) (j.val + 1) (rows j) := by
  rw [← allocatedTranslatedPartitionedJetMatrix_eq_physical B U b S x u v rows (fun _ => 0) j]
  exact (translatedIntegerMappedJetMatrix_zero _ (partitionedPrincipalInput grid (fun g a => (g, a))) (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u)) (rows j) (principalTupleIntegers v)).symm

theorem allocatedPhysicalJetMatrix_kernel (j : Fin m) :
    (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) (j.val + 1) (rows j)).submatrix id
      (kernelExponentEmbedding G (PrincipalTupleIndex B (layerSamplerDegree I n)) (j.val + 1)) =
      scalarKernelIntegerJet x (j.val + 1) (rows j) := by
  rw [← allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j]
  exact integerMappedJetMatrix_kernel _ (partitionedPrincipalInput grid (fun g a => (g, a))) (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u)) (principalTupleIntegers v) x (fun _ _ => rfl) (rows j)

theorem allocatedPhysicalJetMatrix_pivot (j : Fin m)
    (s : O j ↪ BoundedIntegerExponent G (j.val + 1)) :
    (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U b S (fun _ => 0) x (principalAxisJoin grid u v))
      (allocatedPhysicalCubeDirections B U b S x (principalAxisJoin grid u v)) (j.val + 1) (rows j)).submatrix id
      (s.trans (kernelExponentEmbedding G (PrincipalTupleIndex B (layerSamplerDegree I n)) (j.val + 1))) =
      (scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id s := by
  rw [← allocatedPhysicalJetMatrix_kernel B U b S x u v rows j]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)

local notation "grid" => allocatedGridAxis (I := I) U b (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U b S
local notation "split" => allocatedCoefficientSplit B U b S
local notation "source" => allocatedCoefficientSource B U b hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U b hR hσ S
local notation "longSource" => allocatedLongCoefficientSource B U b hR hσ S

variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U b S.value)
  (allocatedPrincipalSides B U b S))
variable (v : PrincipalAxisTuples (α := α) (fun a => ¬allocatedGridAxis (I := I) U b S.value a)
  (allocatedPrincipalSides B U b S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)

local notation "joined" => principalAxisJoin grid u v
local notation "root" => allocatedPhysicalCubeRoot B U b S (fun _ => 0) x joined
local notation "dirs" => allocatedPhysicalCubeDirections B U b S x joined

noncomputable def allocatedPhysicalLongJetMap
    (a : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n) :
    AllocatedLongJetRows B U b S O :=
  fun i => coefficientJetAxisEquiv O I n (canonicalCoefficientJetArrays root dirs rows a) i.val

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedPhysicalLongJetMap_measurable :
    Measurable (allocatedPhysicalLongJetMap B U b S x u v rows) :=
  Measurable.of_eval (fun i => (measurable_pi_apply i.val).comp
    ((coefficientJetAxisEquiv O I n).measurable.comp
      (canonicalCoefficientJetArrays_measurable root dirs rows)))

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedPhysicalLongJetMap_reconstruct
    (a₀ : AllocatedFrozenCoefficients B U b S) (a₁ : AllocatedLongCoefficients B U b S) :
    allocatedPhysicalLongJetMap B U b S x u v rows ((split).symm (a₀, a₁)) =
      allocatedLongJetMap B U b S x u v rows a₁ := by
  have hmatrix : (fun j => boundedCoefficientJetMatrix root dirs (j.val + 1) (rows j)) =
      allocatedPartitionedJetMatrix B U b S x u v rows :=
    funext (fun j => (allocatedPartitionedJetMatrix_eq_physical B U b S x u v rows j).symm)
  funext i
  change coefficientJetAxisEquiv O I n (canonicalCoefficientJetArrays root dirs rows _) i.val = _
  rw [canonicalCoefficientJetArrays_axis, hmatrix, allocatedCoefficientReconstruct_long]
  rfl

omit [Fintype α] [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedPhysicalLongJetMap_split
    (a : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n) :
    allocatedPhysicalLongJetMap B U b S x u v rows a =
      allocatedLongJetMap B U b S x u v rows (split a).2 := by
  simpa only [Prod.mk.eta, MeasurableEquiv.symm_apply_apply] using
    allocatedPhysicalLongJetMap_reconstruct B U b S x u v rows (split a).1 (split a).2

variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)

theorem allocatedPhysicalLongJetMap_joint_law :
    (source).map (fun a => ((split a).1, allocatedPhysicalLongJetMap B U b S x u v rows a)) =
      (frozenSource).prod
        (realDensityMeasure (allocatedLongJetReference B U b S O)
          (allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1)) := by
  let : IsProbabilityMeasure frozenSource := allocatedFrozenCoefficientSource_probability B U b hR hσ S
  let : IsProbabilityMeasure longSource := allocatedLongCoefficientSource_probability B U b hR hσ S
  have he : (fun a => ((split a).1, allocatedPhysicalLongJetMap B U b S x u v rows a)) =
      (Prod.map id (allocatedLongJetMap B U b S x u v rows)) ∘ split := by
    funext a
    exact congrArg (fun z => ((split a).1, z)) (allocatedPhysicalLongJetMap_split B U b S x u v rows a)
  rw [he, ← Measure.map_map (measurable_id.prodMap (allocatedLongJetMap_measurable B U b S x u v rows))
    (split).measurable, (allocatedCoefficientSplit_measurePreserving B U b hR hσ S).map_eq]
  rw [← Measure.map_prod_map _ _ measurable_id (allocatedLongJetMap_measurable B U b S x u v rows),
    Measure.map_id, allocatedLongJetDensity_law B U b hR hσ S x u v rows s hA hσ1]

variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

set_option maxHeartbeats 620000 in
theorem allocatedPhysicalLongJet_variable_test_mean
    (w : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
    (φ : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides →
      AllocatedFrozenCoefficients B U b S → AllocatedLongJetRows B U b S O → ℂ)
    (hφ : ∀ v, Measurable (fun p : AllocatedFrozenCoefficients B U b S × AllocatedLongJetRows B U b S O =>
      φ v p.1 p.2)) {C : ℝ} (hbound : ∀ v a z, ‖φ v a z‖ ≤ C) :
    (∫ a, w.complexMean (fun v => φ v (split a).1
      (allocatedPhysicalLongJetMap B U b S x u v rows a)) ∂source) =
      ∫ a₀, ∫ z, w.complexMean (fun v =>
        (allocatedLongJetDensity B U b hR hσ S x u v rows s hA hσ1 z : ℂ) * φ v a₀ z)
        ∂allocatedLongJetReference B U b S O ∂frozenSource := by
  classical
  let : IsProbabilityMeasure frozenSource := allocatedFrozenCoefficientSource_probability B U b hR hσ S
  let : IsProbabilityMeasure longSource := allocatedLongCoefficientSource_probability B U b hR hσ S
  have hi : Integrable (fun a : AllocatedFrozenCoefficients B U b S × AllocatedLongCoefficients B U b S =>
      w.complexMean (fun v => φ v a.1 (allocatedLongJetMap B U b S x u v rows a.2)))
      ((frozenSource).prod longSource) := by
    apply w.complexMean_integrable
    intro v
    exact (integrable_const C).mono'
      ((hφ v).comp (measurable_fst.prodMk
        ((allocatedLongJetMap_measurable B U b S x u v rows).comp measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun a => hbound v a.1 _))
  calc
    _ = ∫ a, w.complexMean (fun v => φ v (split ((split).symm a)).1
        (allocatedPhysicalLongJetMap B U b S x u v rows ((split).symm a))) ∂((frozenSource).prod longSource) :=
      (allocatedCoefficientReconstruct_measurePreserving B U b hR hσ S).integral_comp'
        (fun a => w.complexMean (fun v => φ v (split a).1
          (allocatedPhysicalLongJetMap B U b S x u v rows a))) |>.symm
    _ = ∫ a₀, ∫ a₁, w.complexMean (fun v => φ v a₀
        (allocatedLongJetMap B U b S x u v rows a₁)) ∂longSource ∂frozenSource := by
      simp only [allocatedPhysicalLongJetMap_split, MeasurableEquiv.apply_symm_apply]
      exact integral_prod _ hi
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro a₀
      exact allocatedLongJet_variable_test_mean B U b hR hσ S x u rows s hA hσ1 w
        (fun v => φ v a₀) (fun v => (hφ v).comp (measurable_const.prodMk measurable_id))
        (fun v z => hbound v a₀ z)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SecondDifferenceVectorEquivalence
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def mixedSecondDifferenceInput (j : Fin 4) (x : Fin 4 → ℤ) : Fin 2 → ℤ :=
  correlationInput (x 0) (x 1 + ![0, x 2, x 3, x 2 + x 3] j)

namespace NativeMultidegreeNilcharacter

noncomputable def mixedSecondDifferenceWithShift {s : ℕ} {p : ℝ}
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
    (c : Fin 4 → ℤ)
    (a : (Fin M.outputDim × Fin M.outputDim) × (Fin M.outputDim × Fin M.outputDim))
    (x : Fin 4 → ℤ) : ℂ :=
  (M.eval a.1.1 (mixedSecondDifferenceInput 0 x + ![0, c 0]) *
    star (M.eval a.1.2 (mixedSecondDifferenceInput 1 x + ![0, c 1]))) *
    star (M.eval a.2.1 (mixedSecondDifferenceInput 2 x + ![0, c 2]) *
      star (M.eval a.2.2 (mixedSecondDifferenceInput 3 x + ![0, c 3])))

theorem mixedSecondDifferenceWithShift_unit {s : ℕ} {p : ℝ}
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
    (c : Fin 4 → ℤ) (x : Fin 4 → ℤ) :
    ∑ a, ‖M.mixedSecondDifferenceWithShift c a x‖ ^ 2 = 1 := by
  simp only [mixedSecondDifferenceWithShift, Fintype.sum_prod_type, norm_mul, norm_star,
    mul_pow, ← Finset.mul_sum, M.unit_eval, mul_one]

theorem exists_mixed_second_difference_translation (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p) (c : Fin 4 → ℤ),
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (M.mixedSecondDifferenceWithShift c) (M.mixedSecondDifferenceWithShift 0) := by
  obtain ⟨A, _, htranslate⟩ := exists_multidegree_integer_translation s
  obtain ⟨B, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let V := (U + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((V + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p M c
  have hp : 0 ≤ p := (Nat.cast_nonneg M.dim).trans M.complexity.1.1
  let u := (p + A) ^ A
  let v := (u + B) ^ B
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hcost : (v + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, U, V, u, v, Polynomial.eval₂_pow] using hbudget p hp
  have hdegree : (∑ i, mixedCorrelationDegree s i) = s + 1 := by
    rw [Fin.sum_univ_two]
    change 1 + s = s + 1
    omega
  let F (j : Fin 4) : Fin 2 → ((Fin 4 → ℤ) →+ ℤ) := fun i =>
    { toFun := fun x => mixedSecondDifferenceInput j x i
      map_zero' := by fin_cases j <;> fin_cases i <;> rfl
      map_add' := by
        intro x y
        fin_cases i
        · rfl
        · change (x + y) 1 + ![0, (x + y) 2, (x + y) 3, (x + y) 2 + (x + y) 3] j =
            (x 1 + ![0, x 2, x 3, x 2 + x 3] j) +
              (y 1 + ![0, y 2, y 3, y 2 + y 3] j)
          fin_cases j <;> dsimp <;> ring }
  have hzero : (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
  have E (j : Fin 4) : NativeIntegerVectorEquivalence s u
      (fun i x => M.eval i (mixedSecondDifferenceInput j x + ![0, c j]))
      (fun i x => M.eval i (mixedSecondDifferenceInput j x + ![0, 0])) := by
    have T := (htranslate (mixedCorrelationDegree s) hdegree M ![0, c j] 0).linearPullbackHom (F j)
    change NativeIntegerVectorEquivalence s u
      (fun i x => M.eval i (mixedSecondDifferenceInput j x + ![0, c j]))
      (fun i x => M.eval i (mixedSecondDifferenceInput j x + 0)) at T
    simpa only [hzero] using T
  have E₀ := htensor hu (E 0) (E 1).conjugate
  have E₁ := htensor hu (E 2) (E 3).conjugate
  exact (htensor hv E₀ E₁.conjugate).mono hcost

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3

def mixedSecondDifferenceHom (j : Fin 4) (i : Fin 2) : ((Fin 4 → ℤ) →+ ℤ) where
  toFun x := mixedSecondDifferenceInput j x i
  map_zero' := by fin_cases j <;> fin_cases i <;> rfl
  map_add' x y := by
    fin_cases i
    · rfl
    · change (x + y) 1 + ![0, (x + y) 2, (x + y) 3, (x + y) 2 + (x + y) 3] j =
        (x 1 + ![0, x 2, x 3, x 2 + x 3] j) + (y 1 + ![0, y 2, y 3, y 2 + y 3] j)
      fin_cases j <;> dsimp <;> ring

noncomputable def mixedSecondDifferenceVector {I : Type*} (f : I → (Fin 2 → ℤ) → ℂ)
    (a : (I × I) × (I × I)) (x : Fin 4 → ℤ) : ℂ :=
  (f a.1.1 (mixedSecondDifferenceInput 0 x) * star (f a.1.2 (mixedSecondDifferenceInput 1 x))) *
    star (f a.2.1 (mixedSecondDifferenceInput 2 x) * star (f a.2.2 (mixedSecondDifferenceInput 3 x)))

theorem NativeMultidegreeNilcharacter.mixedSecondDifferenceWithShift_zero {s : ℕ} {p : ℝ}
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p) :
    M.mixedSecondDifferenceWithShift 0 = mixedSecondDifferenceVector M.eval := by
  have hzero : (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
  funext a x
  simp only [NativeMultidegreeNilcharacter.mixedSecondDifferenceWithShift,
    mixedSecondDifferenceVector, Pi.zero_apply, hzero, add_zero]

theorem NativeIntegerVectorEquivalence.exists_second_difference_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I J : Type*} [Fintype I] [Fintype J] {s : ℕ} {p : ℝ}
      {f : I → (Fin 2 → ℤ) → ℂ} {g : J → (Fin 2 → ℤ) → ℂ},
      0 ≤ p → NativeIntegerVectorEquivalence s p f g →
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (mixedSecondDifferenceVector f) (mixedSecondDifferenceVector g) := by
  obtain ⟨A, _, htensor⟩ := NativeIntegerVectorEquivalence.exists_tensor_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro I J _ _ s p f g hp E
  let q := (p + A) ^ A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have H (j : Fin 4) : NativeIntegerVectorEquivalence s p
      (fun i x => f i (mixedSecondDifferenceInput j x))
      (fun i x => g i (mixedSecondDifferenceInput j x)) :=
    E.linearPullbackHom (mixedSecondDifferenceHom j)
  have H₀ := htensor hp (H 0) (H 1).conjugate
  have H₁ := htensor hp (H 2) (H 3).conjugate
  have hcost : (q + A) ^ A ≤ (p + C) ^ C := by
    simpa [X, q, Polynomial.eval₂_pow] using hbudget p hp
  exact (htensor hq H₀ H₁.conjugate).mono hcost

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveFiberMarginal
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {J : Type*} [Fintype J] [DecidableEq J]
variable {X R : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
variable [∀ j, DecidableEq (R j)]
variable (p : ∀ j, FiniteProbabilityWeights (X j))
variable (F : ∀ j, X j → R j) (r : ∀ j, R j)
variable (hcell : 0 < (pi p).mass
  (Finset.univ.filter (fun x => (fun j => F j (x j)) = r)))

include hcell in
theorem coordinate_fiber_mass_pos (j : J) :
    0 < (p j).mass (Finset.univ.filter (fun x => F j x = r j)) := by
  have hp : 0 < ∏ k, (p k).mass (Finset.univ.filter (fun x => F k x = r k)) := by
    simpa only [pi_fiber_mass] using hcell
  have hn := Finset.prod_ne_zero_iff.mp hp.ne' j (Finset.mem_univ j)
  exact lt_of_le_of_ne ((p j).mass_nonneg _) hn.symm

theorem pi_condition_positive_fiber :
    (pi p).condition (Finset.univ.filter (fun x => (fun j => F j (x j)) = r)) hcell =
      pi (fun j => (p j).condition (Finset.univ.filter (fun x => F j x = r j))
        (coordinate_fiber_mass_pos p F r hcell j)) :=
  pi_condition_fiber p F r (coordinate_fiber_mass_pos p F r hcell)

set_option maxHeartbeats 475000 in
theorem pi_condition_positive_fiber_marginal
    [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
    {V : Type*} [Fintype V] (e : V → J) (he : Function.Injective e) :
    ((pi p).condition (Finset.univ.filter (fun x => (fun j => F j (x j)) = r)) hcell).toPMF.map
        (fun x v => x (e v)) =
      dependentProductPMF (fun v =>
        ((p (e v)).condition (Finset.univ.filter (fun x => F (e v) x = r (e v)))
          (coordinate_fiber_mass_pos p F r hcell (e v))).toPMF) := by
  rw [pi_condition_positive_fiber]
  have hp := toPMF_pi (fun j =>
    (p j).condition (Finset.univ.filter (fun x => F j x = r j))
      (coordinate_fiber_mass_pos p F r hcell j))
  have hm := (congrArg (fun μ : PMF (∀ j, X j) => μ.map (fun x v => x (e v))) hp)
  exact hm.trans
    (dependentProductPMF_marginal (fun j =>
      ((p j).condition (Finset.univ.filter (fun x => F j x = r j))
        (coordinate_fiber_mass_pos p F r hcell j)).toPMF) e he)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AnisotropicCanonicalDensity
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

noncomputable def coordinateRescaledDensity {I : Type*} (a : I → ℝ)
    (f : (I → ℝ) → ℝ) (x : I → ℝ) : ℝ := f (fun i => a i * x i)

theorem coordinateRescaledDensity_bound {I : Type*} (a : I → ℝ)
    (f : (I → ℝ) → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    ∀ x, |coordinateRescaledDensity a f x| ≤ C := fun x => hf (fun i => a i * x i)

theorem coordinateScale_lipschitz {I : Type*} [Fintype I]
    (a : I → ℝ) {C : ℝ≥0} (ha : ∀ i, |a i| ≤ C) :
    LipschitzWith C (fun x : I → ℝ => fun i => a i * x i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg C.coe_nonneg (norm_nonneg _))).2
  intro i
  change ‖a i * x i - a i * y i‖ ≤ _
  rw [← mul_sub, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (ha i) (norm_le_pi_norm (x - y) i) (norm_nonneg _) C.coe_nonneg

theorem coordinateRescaledDensity_lipschitz {I : Type*} [Fintype I]
    (a : I → ℝ) (f : (I → ℝ) → ℝ) {K C : ℝ≥0}
    (hf : LipschitzWith K f) (ha : ∀ i, |a i| ≤ C) :
    LipschitzWith (K * C) (coordinateRescaledDensity a f) :=
  hf.comp (coordinateScale_lipschitz a ha)

theorem maskedIntegerImageDensity_rescale {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (P : I → ℝ) (f : (I → ℝ) → ℝ)
    {H : ℝ} (hH : H ≠ 0) (hP : ∀ i, P i ≠ 0) :
    maskedIntegerImageDensity A B P f =
      maskedIntegerImageDensity A B (fun _ => H) (coordinateRescaledDensity (fun i => H / P i) f) := by
  funext v
  have he : (fun i => H / P i * ((v i : ℝ) / H)) = fun i => (v i : ℝ) / P i := by
    funext i
    field_simp [hH, hP i]
  simp only [maskedIntegerImageDensity, coordinateRescaledDensity, he]

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

variable {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, a i ≠ 0)

theorem diagonalDensityTransport_bound (f : (ι → ℝ) → ℝ) {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (x : ι → ℝ) :
    |diagonalDensityTransport a ha f x| ≤ |(∏ i, a i)⁻¹| * C := by
  rw [diagonalDensityTransport_eq, abs_mul, abs_inv, abs_abs]
  simpa only [abs_inv] using mul_le_mul_of_nonneg_left
    (hf (fun i => x i / a i)) (abs_nonneg ((∏ i, a i)⁻¹))

theorem diagonalDensityTransport_lipschitz (f : (ι → ℝ) → ℝ) {L M : ℝ≥0}
    (hf : LipschitzWith L f) (hInv : ∀ i, |(a i)⁻¹| ≤ M) :
    LipschitzWith (‖(∏ i, a i)⁻¹‖₊ * (L * M)) (diagonalDensityTransport a ha f) := by
  have hs : LipschitzWith M (fun x : ι → ℝ => fun i => x i / a i) := by
    simpa only [div_eq_mul_inv, mul_comm] using coordinateScale_lipschitz (fun i => (a i)⁻¹) hInv
  have hi := hf.comp hs
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, diagonalDensityTransport_eq, ← mul_sub, abs_mul, abs_inv, abs_abs]
  simpa only [Function.comp_def, Real.dist_eq, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs,
      abs_inv, mul_assoc] using mul_le_mul_of_nonneg_left (hi.dist_le_mul x y) (abs_nonneg ((∏ i, a i)⁻¹))

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

variable {I : Type*} [Fintype I]

theorem diagonalImageDensity_bound (d : I → ℝ) (f : (I → ℝ) → ℝ)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) (x : I → ℝ) :
    |diagonalImageDensity d f x| ≤ (∏ i, |d i|)⁻¹ * C := by
  have h : 0 ≤ (∏ i, |d i|)⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg fun i _ => abs_nonneg _)
  simpa only [diagonalImageDensity, abs_mul, abs_of_nonneg h] using
    mul_le_mul_of_nonneg_left (hf (fun i => x i / d i)) h

theorem diagonalImageDensity_lipschitz (d : I → ℝ) (f : (I → ℝ) → ℝ)
    {K C : ℝ≥0} (hf : LipschitzWith K f) (hd : ∀ i, |(d i)⁻¹| ≤ C) :
    LipschitzWith (‖(∏ i, |d i|)⁻¹‖₊ * (K * C)) (diagonalImageDensity d f) := by
  have hs : LipschitzWith C (fun x : I → ℝ => fun i => x i / d i) := by
    simpa only [div_eq_mul_inv, mul_comm] using coordinateScale_lipschitz (fun i => (d i)⁻¹) hd
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, diagonalImageDensity, ← mul_sub, abs_mul]
  simpa only [Function.comp_def, Real.dist_eq, NNReal.coe_mul, coe_nnnorm,
    Real.norm_eq_abs, mul_assoc] using
      mul_le_mul_of_nonneg_left ((hf.comp hs).dist_le_mul x y)
        (abs_nonneg ((∏ i, |d i|)⁻¹))

theorem diagonalImageDensity_zero_outside (d : I → ℝ) (hd : ∀ i, d i ≠ 0)
    (f : (I → ℝ) → ℝ) {C R : ℝ} (hC : 0 ≤ C) (hdC : ∀ i, |d i| ≤ C)
    (hf : ∀ x, R < ‖x‖ → f x = 0) (x : I → ℝ) (hx : C * R < ‖x‖) :
    diagonalImageDensity d f x = 0 := by
  have hn : ‖x‖ ≤ C * ‖fun i => x i / d i‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg _))).mpr
    intro i
    have he : x i = d i * (x i / d i) := by field_simp [hd i]
    calc
      ‖x i‖ = |d i| * ‖x i / d i‖ := by
        simpa only [norm_mul, Real.norm_eq_abs] using congrArg norm he
      _ ≤ C * ‖fun i => x i / d i‖ :=
        mul_le_mul (hdC i) (norm_le_pi_norm (fun i => x i / d i) i) (norm_nonneg _) hC
  have hR : R < ‖fun i => x i / d i‖ := by
    by_contra h
    exact (not_lt_of_ge (hn.trans (mul_le_mul_of_nonneg_left (le_of_not_gt h) hC))) hx
  simp only [diagonalImageDensity, hf _ hR, mul_zero]

end Erdos3

end

section

namespace Erdos3

open BooleanCubeKernel

noncomputable def canonicalSpatialKernelDensity {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    (W L : ℝ) (hW : 0 ≤ W) (hL : 0 < L) : ((Unit ⊕ I) → ℝ) → ℝ :=
  anisotropicSpatialKernelDensity s root D hp (1 + W) 1 L (by linarith) zero_lt_one hL

noncomputable def canonicalSpatialSiteDensity {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    (W L : ℝ) (hW : 0 ≤ W) (hL : 0 < L) : ((Unit ⊕ I) → ℝ) → ℝ :=
  coordinateRescaledDensity (fun i => (1 + W) / physicalSpatialOutputScale I (1 + W) 1 L i)
    (canonicalSpatialKernelDensity s root D hp W L hW hL)

theorem anisotropicSpatialKernelDensity_canonical {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {H T W L : ℝ} (hH : 0 < H) (hT : 0 < T) (hW : 0 ≤ W) (hL : 0 < L)
    (hscale : H = (1 + W) * T) :
    anisotropicSpatialKernelDensity s root D hp H T L hH hT hL =
      canonicalSpatialKernelDensity s root D hp W L hW hL := by
  unfold canonicalSpatialKernelDensity anisotropicSpatialKernelDensity
  apply normalizedFiberDensity_common_scale (c := T)
  · exact hT.ne'
  · rintro (i | i)
    · change H = T * (1 + W)
      nlinarith [hscale]
    · change T = T * 1
      ring
  · rintro (i | i)
    · change H = T * (1 + W)
      nlinarith [hscale]
    · change L * T = T * (L * 1)
      ring
  · intro j
    ring

theorem canonicalSpatialSiteDensity_bounds {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0)
    {W L κ : ℝ} (hW : 0 ≤ W) (hL : 0 < L) (hL1 : 1 ≤ L) (hκ : 0 < κ)
    (hr : ∀ j, |(root j : ℝ)| ≤ 1 + W) (hD : ∀ i j, |(D i j : ℝ)| ≤ L)
    (hminor : κ ≤ |(Matrix.of (fun i j => (D i (s j) : ℝ) / L)).det|) :
    (∀ z, |canonicalSpatialSiteDensity s root D hp W L hW hL z| ≤ anisotropicSpatialDensityCap s κ) ∧
      LipschitzWith (Real.toNNReal (anisotropicSpatialDensityLip s κ) * Real.toNNReal (1 + W))
        (canonicalSpatialSiteDensity s root D hp W L hW hL) := by
  have ha : 0 < 1 + W := by linarith
  have h := anisotropicSpatialKernelDensity_bounds root D s ha zero_lt_one hL hκ
    (fun j => by simpa only [mul_one] using hr j) hD hminor
  have hcap : ∀ z, |canonicalSpatialKernelDensity s root D hp W L hW hL z| ≤
      anisotropicSpatialDensityCap s κ := h.1
  have hlip : LipschitzWith (Real.toNNReal (anisotropicSpatialDensityLip s κ))
      (canonicalSpatialKernelDensity s root D hp W L hW hL) := h.2
  constructor
  · exact coordinateRescaledDensity_bound _ _ hcap
  · apply coordinateRescaledDensity_lipschitz _ _ hlip
    intro i
    rw [Real.coe_toNNReal _ ha.le]
    cases i with
    | inl i =>
      change |(1 + W) / (1 + W)| ≤ 1 + W
      rw [div_self ha.ne', abs_one]
      linarith
    | inr i =>
      change |(1 + W) / (L * 1)| ≤ 1 + W
      rw [mul_one, abs_div, abs_of_pos ha, abs_of_pos hL]
      exact div_le_self ha.le hL1

theorem anisotropicSpatial_mask_canonical {I J N : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype N]
    (s : I ↪ J) (root : J → ℤ) (D : Matrix I J ℤ)
    (hp : (selectedSpatialPivot root D s).det ≠ 0) (B : Matrix (Unit ⊕ I) N ℤ)
    {H T W L : ℝ} (hH : 0 < H) (hT : 0 < T) (hW : 0 ≤ W) (hL : 0 < L)
    (hscale : H = (1 + W) * T) :
    maskedIntegerImageDensity (selectedSpatialPivot root D s) B (physicalSpatialOutputScale I H T L)
      (anisotropicSpatialKernelDensity s root D hp H T L hH hT hL) =
    maskedIntegerImageDensity (selectedSpatialPivot root D s) B (fun _ => H)
      (canonicalSpatialSiteDensity s root D hp W L hW hL) := by
  have ha : 0 < 1 + W := by linarith
  have hratio : (fun i => H / physicalSpatialOutputScale I H T L i) =
      (fun i => (1 + W) / physicalSpatialOutputScale I (1 + W) 1 L i) := by
    funext i
    cases i with
    | inl i => exact (div_self hH.ne').trans (div_self ha.ne').symm
    | inr i =>
      change H / (L * T) = (1 + W) / (L * 1)
      rw [hscale]
      field_simp
  rw [maskedIntegerImageDensity_rescale _ _ _ _ hH.ne'
    (fun i => (physicalSpatialOutputScale_pos I hH hT hL i).ne'),
    anisotropicSpatialKernelDensity_canonical s root D hp hH hT hW hL hscale, hratio]
  rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitVerticalCyclicDifference
noncomputable section
namespace OAI

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_explicit_quadratic_root_equivalence :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p),
      NativeIntegerVectorEquivalence 1 ((p + C) ^ C) W.eval
        (tensorVector ((W.rationalDilation (1 / 2)).tensorPower 2).eval 2) := by
  have hsum : (∑ i, mixedCorrelationDegree 1 i) = 2 := by decide
  have hpos : 1 ≤ ∑ i, mixedCorrelationDegree 1 i := by rw [hsum]; norm_num
  obtain ⟨A, _, hdilation⟩ := exists_dilation_degree_equivalence (mixedCorrelationDegree 1) hpos 2
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + 6 * (X + 1) + X + 2)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hA : 0 ≤ (p + A) ^ A := by positivity
  have hbound : (p + A) ^ A + 6 * (p + 1) + p + 2 ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpr : p ≤ (p + C) ^ C := by linarith
  have hAr : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have hdimBound : 2 * tensorPowerBudget 2 p ≤ (p + C) ^ C := by
    norm_num [tensorPowerBudget]
    linarith
  let V := W.rationalDilation (1 / 2)
  let R := V.tensorPower 2
  have hleft (i : Fin W.outputDim) (x : Fin 2 → ℤ) :
      W.eval i x = integerDilationVector V.eval 2 i x :=
    (W.rationalDilation_eval_rescaled (1 / 2) 2 (by norm_num) i x).symm
  have hright (b : Fin 2 → Fin R.outputDim) (x : Fin 2 → ℤ) :
      tensorVector R.eval 2 b x =
        signedTensorVector V.eval ((2 : ℤ) ^ ∑ j, mixedCorrelationDegree 1 j)
          (rootTensorIndex W.outputDim 2 (∑ j, mixedCorrelationDegree 1 j) hpos b) x := by
    exact V.tensorPower_tensor_eval 2 (∑ j, mixedCorrelationDegree 1 j) hpos b x
  have hdim : (Fintype.card (Fin 2 → Fin R.outputDim) : ℝ) ≤ Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp (tensorPowerBudget 2 p) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) R.output_bound _
      _ = Real.exp (2 * tensorPowerBudget 2 p) := by
        simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul (tensorPowerBudget 2 p) 2).symm
      _ ≤ _ := Real.exp_le_exp.mpr hdimBound
  have E := (hdilation V).of_coordinate_maps W.eval (tensorVector R.eval 2) id
    (rootTensorIndex W.outputDim 2 (∑ j, mixedCorrelationDegree 1 j) hpos) hleft hright
    (by simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpr)) hdim hAr
  simpa only [hsum, Nat.reduceSub] using E

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_unit_vector_exchange_error {I : Type*} [Fintype I]
    (v : I → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) (hcap : ∀ i, ‖v i‖ ≤ 1)
    (a : ℂ) (g : I → ℂ) :
    ‖a - ∑ i, v i * star (g i)‖ ≤ ∑ i, ‖star a * v i - g i‖ := by
  have hsum : (∑ i, v i * star (star a * v i)) = a := by
    calc
      _ = ∑ i, (a * star (v i)) * v i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [star_mul, star_star]
        ring
      _ = a := (complex_unit_vector_resolution v hv a).symm
  have heq : a - ∑ i, v i * star (g i) = ∑ i, v i * star (star a * v i - g i) := by
    simp only [star_sub, mul_sub, Finset.sum_sub_distrib, hsum]
  rw [heq]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, norm_star]
  exact mul_le_of_le_one_left (norm_nonneg _) (hcap i)

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def quadraticSquareTriple (a : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ℂ :=
  star ((W.eval a.1 (correlationInput (x 0) (x 1)) *
    W.eval a.2.1 (correlationInput (x 0) (x 1))) * W.eval a.2.2 (fun _ => x 0))

noncomputable def diagonalSquareCorrection
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∑ j, (W.quadraticDiagonalDerivative a x * star (W.quadraticMixedTriple (j, b.2) x)) *
    star (G b.1 j x)

theorem diagonalSquareCorrection_norm {N : ℕ} [NeZero N]
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (hG : ∀ a b (x : Fin 2 → ZMod N), ‖G a b (fun z => ((x z).val : ℤ))‖ ≤ 1)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ZMod N) :
    ‖W.diagonalSquareCorrection G a b (fun z => ((x z).val : ℤ))‖ ≤ W.outputDim := by
  unfold diagonalSquareCorrection
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j : Fin W.outputDim, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      simp only [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (W.quadraticDiagonalDerivative_norm a _)).trans
          (W.quadraticMixedTriple_norm _ _))).trans (hG b.1 j x)
    _ = _ := by simp

theorem diagonalSquareCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ a b, (𝔼 x : Fin 2 → ZMod N,
      ‖W.antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
        G a b (fun z => ((x z).val : ℤ))‖) ≤ ε)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.quadraticDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
          star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
        W.diagonalSquareCorrection G a b (fun z => ((x z).val : ℤ))‖) ≤ W.outputDim * ε := by
  have hpoint (x : Fin 2 → ZMod N) :
      ‖W.quadraticDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
          star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
        W.diagonalSquareCorrection G a b (fun z => ((x z).val : ℤ))‖ ≤
      ∑ j, ‖W.antisymmetricKernel b.1 j ((x 0).val : ℤ) ((x 1).val : ℤ) -
        G b.1 j (fun z => ((x z).val : ℤ))‖ := by
    let z := fun i => ((x i).val : ℤ)
    let c := (W.quadraticDiagonalDerivative a z * W.eval b.2.1 (correlationInput (z 0) (z 1))) *
      W.eval b.2.2 (fun _ => z 0)
    have hc : ‖c‖ ≤ 1 := by
      simp only [c, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((mul_le_of_le_one_left (norm_nonneg _) (W.quadraticDiagonalDerivative_norm a z)).trans
          (W.norm_eval _ _))).trans (W.norm_eval _ _)
    have htarget : W.quadraticDiagonalDerivative a z * star (W.quadraticSquareTriple b z) =
        c * W.eval b.1 (correlationInput (z 0) (z 1)) := by
      simp only [quadraticSquareTriple, star_star, c]
      ring
    have hsum : W.diagonalSquareCorrection G a b z =
        c * ∑ j, W.eval j (correlationInput (z 1) (z 0)) * star (G b.1 j z) := by
      unfold diagonalSquareCorrection
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [quadraticMixedTriple, star_star, c]
      ring
    change ‖W.quadraticDiagonalDerivative a z * star (W.quadraticSquareTriple b z) -
      W.diagonalSquareCorrection G a b z‖ ≤ _
    rw [htarget, hsum, ← mul_sub, norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hc).trans
    exact norm_unit_vector_exchange_error
      (fun j => W.eval j (correlationInput (z 1) (z 0))) (W.unit_eval _) (fun j => W.norm_eval j _)
      (W.eval b.1 (correlationInput (z 0) (z 1))) (fun j => G b.1 j z)
  calc
    _ ≤ 𝔼 x : Fin 2 → ZMod N,
        ∑ j, ‖W.antisymmetricKernel b.1 j ((x 0).val : ℤ) ((x 1).val : ℤ) -
          G b.1 j (fun z => ((x z).val : ℤ))‖ := Finset.expect_le_expect (fun x _ => hpoint x)
    _ = ∑ j, 𝔼 x : Fin 2 → ZMod N,
        ‖W.antisymmetricKernel b.1 j ((x 0).val : ℤ) ((x 1).val : ℤ) -
          G b.1 j (fun z => ((x z).val : ℤ))‖ := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _j : Fin W.outputDim, ε := Finset.sum_le_sum (fun j _ => herr b.1 j)
    _ = _ := by simp

theorem exists_quadratic_diagonal_square_comparison :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q ε : ℝ} {N : ℕ} [NeZero N]
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)
      (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ),
      0 ≤ q →
      (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (G a b))) →
      (∀ a b (x : Fin 2 → ZMod N), ‖G a b (fun z => ((x z).val : ℤ))‖ ≤ 1) →
      (∀ a b, (𝔼 x : Fin 2 → ZMod N,
        ‖W.antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
          G a b (fun z => ((x z).val : ℤ))‖) ≤ ε) →
      ∃ F : (Fin W.outputDim × Fin W.outputDim) →
          (Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) → (Fin 2 → ℤ) → ℂ,
        (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
          ((p + q + C) ^ C) (F a b))) ∧
        (∀ a b (x : Fin 2 → ZMod N), ‖F a b (fun z => ((x z).val : ℤ))‖ ≤ W.outputDim) ∧
        (∀ a b, (𝔼 x : Fin 2 → ZMod N,
          ‖W.quadraticDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
              star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
            F a b (fun z => ((x z).val : ℤ))‖) ≤ W.outputDim * ε) := by
  obtain ⟨A, _, hdiag⟩ := exists_quadratic_diagonal_derivative_equivalence
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + Polynomial.C A) ^ A + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C B) ^ B + X)
  refine ⟨C, hC, ?_⟩
  intro p q ε N _ W G hq hG hcap herr
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q
  let r := (v + A) ^ A + v + 2
  have hv : 0 ≤ v := add_nonneg hp hq
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hqr : q ≤ r := by
    have : 0 ≤ (v + A) ^ A := by positivity
    dsimp [r, v]
    linarith
  have hAr : (p + A) ^ A ≤ r := by
    calc
      _ ≤ (v + A) ^ A := pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) A
      _ ≤ r := by dsimp [r]; linarith
  have hcost : (r + B) ^ B + p ≤ (p + q + C) ^ C := by
    have hh : (r + B) ^ B + v ≤ (p + q + C) ^ C := by
      simpa [X, R, r, v, Polynomial.eval₂_pow] using hbudget v hv
    dsimp [v] at hh
    linarith
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have hcoeff : (∑ _j : Fin W.outputDim, ‖(1 : ℂ)‖) ≤ Real.exp p := by simpa using hdim
  have hterm (a : Fin W.outputDim × Fin W.outputDim)
      (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) (j : Fin W.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((r + B) ^ B)
        (fun x => (W.quadraticDiagonalDerivative a x * star (W.quadraticMixedTriple (j, b.2) x)) *
          star (G b.1 j x))) :=
    hmul hr ((Classical.choice ((hdiag W).expansion a (j, b.2))).mono hAr)
      ((Classical.choice (hG b.1 j)).conjugate.mono hqr)
  refine ⟨W.diagonalSquareCorrection G, ?_, W.diagonalSquareCorrection_norm G hcap,
    W.diagonalSquareCorrection_mean_error G herr⟩
  intro a b
  have E := (NativeIntegerExpansion.weightedSum (fun j => Classical.choice (hterm a b j))
    (fun _ => (1 : ℂ)) hp hdim hcoeff).mono hcost
  change Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C)
    (fun x => ∑ j, (W.quadraticDiagonalDerivative a x * star (W.quadraticMixedTriple (j, b.2) x)) *
      star (G b.1 j x)))
  exact ⟨by simpa only [one_mul] using E⟩

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem norm_smoothed_branch_error (c w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1)
    (a b u v : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖((1 - c : ℝ) : ℂ) * a + (c : ℂ) * b -
      (((1 - w : ℝ) : ℂ) * u + (w : ℂ) * v)‖ ≤
      ‖a - u‖ + ‖b - v‖ + 2 * |c - w| := by
  have heq : ((1 - c : ℝ) : ℂ) * a + (c : ℂ) * b -
      (((1 - w : ℝ) : ℂ) * u + (w : ℂ) * v) =
      (((1 - w : ℝ) : ℂ) * (a - u) + (w : ℂ) * (b - v)) +
        ((c - w : ℝ) : ℂ) * (b - a) := by push_cast; ring
  have hba : ‖b - a‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  rw [heq]
  calc
    _ ≤ ‖((1 - w : ℝ) : ℂ) * (a - u)‖ + ‖(w : ℂ) * (b - v)‖ +
        ‖((c - w : ℝ) : ℂ) * (b - a)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (1 - w) * ‖a - u‖ + w * ‖b - v‖ + |c - w| * ‖b - a‖ := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 - w), abs_of_nonneg hw.1]
    _ ≤ ‖a - u‖ + ‖b - v‖ + |c - w| * 2 :=
      add_le_add (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
        (mul_le_of_le_one_left (norm_nonneg _) hw.2))
        (mul_le_mul_of_nonneg_left hba (abs_nonneg _))
    _ = _ := by ring

namespace NativeMultidegreeNilcharacter

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

theorem quadraticSquareTriple_norm (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim)
    (x : Fin 2 → ℤ) : ‖W.quadraticSquareTriple b x‖ ≤ 1 := by
  simp only [quadraticSquareTriple, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (W.norm_eval _ _)).trans
      (W.norm_eval _ _))).trans (W.norm_eval _ _)

noncomputable def wrappedDiagonalCorrection (N : ℕ)
    (F : (Fin W.outputDim × Fin W.outputDim) →
      (Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) → (Fin 2 → ℤ) → ℂ)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  ∑ k, W.diagonalWrapCoefficient N a.2 k x * F (a.1, k) b x

noncomputable def cyclicDiagonalCorrection (N : ℕ) (δ : ℝ≥0)
    (F : (Fin W.outputDim × Fin W.outputDim) →
      (Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) → (Fin 2 → ℤ) → ℂ)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) (x : Fin 2 → ℤ) : ℂ :=
  (1 - (smoothCyclicCarry N δ x : ℂ)) * F a b x +
    (smoothCyclicCarry N δ x : ℂ) * W.wrappedDiagonalCorrection N F a b x

theorem wrappedDiagonalCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (F : (Fin W.outputDim × Fin W.outputDim) →
      (Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ a b, (𝔼 x : Fin 2 → ZMod N,
      ‖W.quadraticDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
          star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
        F a b (fun z => ((x z).val : ℤ))‖) ≤ ε)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.wrappedDiagonalDerivative N a (fun z => ((x z).val : ℤ)) *
          star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
        W.wrappedDiagonalCorrection N F a b (fun z => ((x z).val : ℤ))‖) ≤ W.outputDim * ε := by
  have hpoint (x : Fin 2 → ℤ) :
      ‖W.wrappedDiagonalDerivative N a x * star (W.quadraticSquareTriple b x) -
        W.wrappedDiagonalCorrection N F a b x‖ ≤
      ∑ k, ‖W.quadraticDiagonalDerivative (a.1, k) x * star (W.quadraticSquareTriple b x) -
        F (a.1, k) b x‖ := by
    have heq : W.wrappedDiagonalDerivative N a x * star (W.quadraticSquareTriple b x) -
        W.wrappedDiagonalCorrection N F a b x =
        ∑ k, W.diagonalWrapCoefficient N a.2 k x *
          (W.quadraticDiagonalDerivative (a.1, k) x * star (W.quadraticSquareTriple b x) -
            F (a.1, k) b x) := by
      rw [W.wrappedDiagonalDerivative_resolution, Finset.sum_mul]
      simp only [wrappedDiagonalCorrection, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    rw [heq]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (W.diagonalWrapCoefficient_norm N a.2 k x)
  calc
    _ ≤ 𝔼 x : Fin 2 → ZMod N,
        ∑ k, ‖W.quadraticDiagonalDerivative (a.1, k) (fun z => ((x z).val : ℤ)) *
            star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
          F (a.1, k) b (fun z => ((x z).val : ℤ))‖ :=
      Finset.expect_le_expect (fun x _ => hpoint _)
    _ = ∑ k, 𝔼 x : Fin 2 → ZMod N,
        ‖W.quadraticDiagonalDerivative (a.1, k) (fun z => ((x z).val : ℤ)) *
            star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
          F (a.1, k) b (fun z => ((x z).val : ℤ))‖ := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _k : Fin W.outputDim, ε := Finset.sum_le_sum (fun k _ => herr (a.1, k) b)
    _ = _ := by simp

theorem cyclicDiagonalCorrection_mean_error {N : ℕ} [NeZero N] {ε : ℝ}
    (δ : ℝ≥0) (hδ : 0 < δ)
    (F : (Fin W.outputDim × Fin W.outputDim) →
      (Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ a b, (𝔼 x : Fin 2 → ZMod N,
      ‖W.quadraticDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
          star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
        F a b (fun z => ((x z).val : ℤ))‖) ≤ ε)
    (a : Fin W.outputDim × Fin W.outputDim)
    (b : Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.cyclicDiagonalDerivative a x * star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))) -
        W.cyclicDiagonalCorrection N δ F a b (fun z => ((x z).val : ℤ))‖) ≤
      (W.outputDim + 1) * ε + 12 * (δ : ℝ) + 2 / N := by
  have hpoint (x : Fin 2 → ZMod N) := norm_smoothed_branch_error
    (cyclicCarry (x 0) (x 1)) (smoothCyclicCarry N δ (fun z => ((x z).val : ℤ)))
    (circleCarryCutoff_range δ _)
    (W.quadraticDiagonalDerivative a (fun z => ((x z).val : ℤ)) *
      star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))))
    (W.wrappedDiagonalDerivative N a (fun z => ((x z).val : ℤ)) *
      star (W.quadraticSquareTriple b (fun z => ((x z).val : ℤ))))
    (F a b (fun z => ((x z).val : ℤ)))
    (W.wrappedDiagonalCorrection N F a b (fun z => ((x z).val : ℤ)))
    (by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (W.quadraticDiagonalDerivative_norm a _)).trans (W.quadraticSquareTriple_norm b _))
    (by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (W.wrappedDiagonalDerivative_norm N a _)).trans (W.quadraticSquareTriple_norm b _))
  have hm := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hpoint x)
  simp only [Complex.ofReal_sub, Complex.ofReal_one, ← mul_assoc, ← add_mul,
    ← W.cyclicDiagonalDerivative_branches] at hm
  simp only [Finset.expect_add_distrib, ← Finset.mul_expect] at hm
  have hi := herr a b
  have hw := W.wrappedDiagonalCorrection_mean_error F herr a b
  have hc := smoothCyclicCarry_mean_error (N := N) δ hδ
  dsimp only [cyclicDiagonalCorrection]
  exact hm.trans ((add_le_add (add_le_add hi hw)
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))).trans_eq (by ring))

theorem exists_cyclicDiagonalCorrection_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q e : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (N : ℕ)
      (δ : ℝ≥0), 0 < δ → 0 ≤ q → 0 ≤ e → (δ : ℝ)⁻¹ ≤ Real.exp e →
      ∀ F : (Fin W.outputDim × Fin W.outputDim) →
          (Fin W.outputDim × Fin W.outputDim × Fin W.outputDim) → (Fin 2 → ℤ) → ℂ,
        (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (F a b))) →
        ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
          ((p + q + e + C) ^ C) (W.cyclicDiagonalCorrection N δ F a b)) := by
  obtain ⟨A, _, hwrap⟩ := exists_diagonalWrapCoefficient_expansion
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + Polynomial.C A) ^ A + X + 6
  let T := (R + Polynomial.C B) ^ B + X + R + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((T + Polynomial.C B) ^ B + T + 2)
  refine ⟨C, hC, ?_⟩
  intro p q e W N δ hδ hq he hinv F hF a b
  classical
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q + e
  let r := (v + A) ^ A + v + 6
  let t := (r + B) ^ B + v + r + 2
  let d := (t + B) ^ B + t
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have har : (p + A) ^ A ≤ r := by
    calc
      _ ≤ (v + A) ^ A := pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) A
      _ ≤ r := by dsimp [r]; linarith
  have hqr : q ≤ r := by
    have : 0 ≤ (v + A) ^ A := by positivity
    dsimp [r, v]
    linarith
  have her : e + 4 ≤ r := by
    have : 0 ≤ (v + A) ^ A := by positivity
    dsimp [r, v]
    linarith
  have hrt : r ≤ t := by
    have : 0 ≤ (r + B) ^ B := by positivity
    dsimp [t]
    linarith
  have hwt : (r + B) ^ B + p ≤ t := by dsimp [t, v]; linarith
  have htd : t ≤ d := le_add_of_nonneg_left (by positivity)
  have hpd : (t + B) ^ B ≤ d := le_add_of_nonneg_right ht
  have hcost : d + 2 ≤ (p + q + e + C) ^ C := by
    simpa [X, R, T, r, t, d, v, Polynomial.eval₂_pow] using hbudget v hv
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have hcoeff : (∑ _k : Fin W.outputDim, ‖(1 : ℂ)‖) ≤ Real.exp p := by simpa using hdim
  have hterms (k : Fin W.outputDim) := hmul hr
    ((Classical.choice (hwrap W N a.2 k)).mono har) ((Classical.choice (hF (a.1, k) b)).mono hqr)
  have EW : NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 t
      (W.wrappedDiagonalCorrection N F a b) := by
    have E := (NativeIntegerExpansion.weightedSum (fun k => Classical.choice (hterms k))
      (fun _ => (1 : ℂ)) hp hdim hcoeff).mono hwt
    change NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 t
      (fun x => ∑ k, W.diagonalWrapCoefficient N a.2 k x * F (a.1, k) b x)
    simpa only [one_mul] using E
  let w := fun x => (smoothCyclicCarry N δ x : ℂ)
  have EC := (Classical.choice (exists_smoothCyclicCarry_expansion N δ hδ he hinv)).mono (her.trans hrt)
  have E₀ := (Classical.choice (hF a b)).mono (hqr.trans (hrt.trans htd))
  have E₁ := (Classical.choice (hmul ht EC EW)).mono hpd
  have E₂ := (Classical.choice (hmul ht EC ((Classical.choice (hF a b)).mono (hqr.trans hrt)))).mono hpd
  let fs : Fin 3 → (Fin 2 → ℤ) → ℂ := ![F a b,
    (fun x => w x * W.wrappedDiagonalCorrection N F a b x), (fun x => w x * F a b x)]
  have Efs (j : Fin 3) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 d (fs j)) := by
    fin_cases j
    · exact ⟨E₀⟩
    · exact ⟨E₁⟩
    · exact ⟨E₂⟩
  let cs : Fin 3 → ℂ := ![1, 1, -1]
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have E := (NativeIntegerExpansion.weightedSum (fun j => Classical.choice (Efs j)) cs
    (by norm_num : (0 : ℝ) ≤ 2) (by simpa using hthree)
    (by convert hthree using 1; norm_num [cs, Fin.sum_univ_succ])).mono hcost
  have heq : (fun x => ∑ j, cs j * fs j x) = W.cyclicDiagonalCorrection N δ F a b := by
    funext x
    simp [cs, fs, Fin.sum_univ_succ, w, cyclicDiagonalCorrection]
    ring
  exact ⟨heq ▸ E⟩

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def integerSecondDifference (u v : (Fin 2 → ℤ) → ℂ) (k : ℤ)
    (x : Fin 2 → ℤ) : ℂ := u x * star (v ![x 0, x 1 + k])

noncomputable def cyclicSecondDifference {N : ℕ} (u v : (Fin 2 → ℤ) → ℂ)
    (k : ZMod N) (h : ℤ) (n : ZMod N) : ℂ :=
  u ![h, (n.val : ℤ)] * star (v ![h, ((n + k).val : ℤ)])

noncomputable def smoothedSecondDifference (N : ℕ) (δ : ℝ≥0)
    (u v : (Fin 2 → ℤ) → ℂ) (k : ℤ) (x : Fin 2 → ℤ) : ℂ :=
  (1 - (smoothCyclicCarry N δ ![k, x 1] : ℂ)) * integerSecondDifference u v k x +
    (smoothCyclicCarry N δ ![k, x 1] : ℂ) * integerSecondDifference u v (k - N) x

theorem integerSecondDifference_norm (u v : (Fin 2 → ℤ) → ℂ)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1) (k : ℤ) (x : Fin 2 → ℤ) :
    ‖integerSecondDifference u v k x‖ ≤ 1 := by
  rw [integerSecondDifference, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans (hv _)

theorem cyclicSecondDifference_branches {N : ℕ} [NeZero N]
    (u v : (Fin 2 → ℤ) → ℂ) (k : ZMod N) (h : ℤ) (n : ZMod N) :
    cyclicSecondDifference u v k h n =
      (1 - (cyclicCarry k n : ℂ)) * integerSecondDifference u v k.val ![h, (n.val : ℤ)] +
        (cyclicCarry k n : ℂ) * integerSecondDifference u v ((k.val : ℤ) - N) ![h, (n.val : ℤ)] := by
  have hval : ((n + k).val : ℤ) = (n.val : ℤ) + k.val -
      if N - k.val ≤ n.val then (N : ℤ) else 0 := by
    simpa only [add_comm n k] using cyclic_representative_add k n
  have hk := k.val_lt
  by_cases hw : N ≤ k.val + n.val
  · have hcut : N - k.val ≤ n.val := by omega
    simp only [cyclicCarry, hw, ite_true, Complex.ofReal_one, sub_self, zero_mul, one_mul, zero_add,
      cyclicSecondDifference, integerSecondDifference, Matrix.cons_val_zero, Matrix.cons_val_one,
      hval, ite_eq_left hcut]
    rw [add_sub_assoc]
  · have hcut : ¬N - k.val ≤ n.val := by omega
    simp only [cyclicCarry, hw, ite_false, Complex.ofReal_zero, sub_zero, zero_mul, one_mul, add_zero,
      cyclicSecondDifference, integerSecondDifference, Matrix.cons_val_zero, Matrix.cons_val_one,
      hval, ite_eq_right hcut]

theorem smoothedSecondDifference_mean_error {N : ℕ} [NeZero N]
    (δ : ℝ≥0) (hδ : 0 < δ) (u v : (Fin 2 → ℤ) → ℂ)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ x, ‖v x‖ ≤ 1) (k : ZMod N) (h : ℤ) :
    (𝔼 n : ZMod N, ‖cyclicSecondDifference u v k h n -
      smoothedSecondDifference N δ u v k.val ![h, (n.val : ℤ)]‖) ≤
        12 * (δ : ℝ) + 2 / N := by
  have hp (n : ZMod N) : ‖cyclicSecondDifference u v k h n -
      smoothedSecondDifference N δ u v k.val ![h, (n.val : ℤ)]‖ ≤
        2 * |cyclicCarry k n - smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)]| := by
    have hh := norm_smoothed_branch_error (cyclicCarry k n)
      (smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)]) (circleCarryCutoff_range δ _)
      (integerSecondDifference u v k.val ![h, (n.val : ℤ)])
      (integerSecondDifference u v ((k.val : ℤ) - N) ![h, (n.val : ℤ)])
      (integerSecondDifference u v k.val ![h, (n.val : ℤ)])
      (integerSecondDifference u v ((k.val : ℤ) - N) ![h, (n.val : ℤ)])
      (integerSecondDifference_norm u v hu hv _ _)
      (integerSecondDifference_norm u v hu hv _ _)
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, sub_self, norm_zero, zero_add,
      ← cyclicSecondDifference_branches, smoothedSecondDifference, Matrix.cons_val_one,
      Matrix.cons_val_zero] using hh
  calc
    _ ≤ 𝔼 n : ZMod N,
        2 * |cyclicCarry k n - smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)]| :=
      Finset.expect_le_expect (fun n _ => hp n)
    _ = 2 * (𝔼 n : ZMod N,
        |cyclicCarry k n - smoothCyclicCarry N δ ![(k.val : ℤ), (n.val : ℤ)]|) :=
      (Finset.mul_expect _ _ _).symm
    _ ≤ 2 * (6 * (δ : ℝ) + 1 / N) :=
      mul_le_mul_of_nonneg_left (smoothCyclicCarry_fixed_shift_mean_error δ hδ k) (by norm_num)
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators NNReal

theorem exists_diagonalSquareCorrection_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p), 0 ≤ q →
      ∀ G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (G a b))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1
        ((p + q + C) ^ C) (W.diagonalSquareCorrection G a b)) := by
  obtain ⟨A, _, hdiag⟩ := exists_quadratic_diagonal_derivative_equivalence
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let R := (X + Polynomial.C A) ^ A + X + 2
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((R + Polynomial.C B) ^ B + X)
  refine ⟨C, hC, ?_⟩
  intro p q W hq G hG a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q
  let r := (v + A) ^ A + v + 2
  have hv : 0 ≤ v := add_nonneg hp hq
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hqr : q ≤ r := by
    have : 0 ≤ (v + A) ^ A := by positivity
    dsimp [r, v]
    linarith
  have hAr : (p + A) ^ A ≤ r := by
    calc
      _ ≤ (v + A) ^ A := pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) A
      _ ≤ r := by dsimp [r]; linarith
  have hcost : (r + B) ^ B + p ≤ (p + q + C) ^ C := by
    have hh : (r + B) ^ B + v ≤ (p + q + C) ^ C := by
      simpa [X, R, r, v, Polynomial.eval₂_pow] using hbudget v hv
    dsimp [v] at hh
    linarith
  have hdim : (Fintype.card (Fin W.outputDim) : ℝ) ≤ Real.exp p := by
    simpa only [Fintype.card_fin] using W.output_bound
  have hcoeff : (∑ _j : Fin W.outputDim, ‖(1 : ℂ)‖) ≤ Real.exp p := by simpa using hdim
  have hterm (j : Fin W.outputDim) :
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((r + B) ^ B)
        (fun x => (W.quadraticDiagonalDerivative a x * star (W.quadraticMixedTriple (j, b.2) x)) *
          star (G b.1 j x))) :=
    hmul hr ((Classical.choice ((hdiag W).expansion a (j, b.2))).mono hAr)
      ((Classical.choice (hG b.1 j)).conjugate.mono hqr)
  have E := (NativeIntegerExpansion.weightedSum (fun j => Classical.choice (hterm j))
    (fun _ => (1 : ℂ)) hp hdim hcoeff).mono hcost
  change Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + C) ^ C)
    (fun x => ∑ j, (W.quadraticDiagonalDerivative a x * star (W.quadraticMixedTriple (j, b.2) x)) *
      star (G b.1 j x)))
  exact ⟨by simpa only [one_mul] using E⟩

theorem exists_cyclicExchangeCorrection_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q e : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (N : ℕ)
      (δ : ℝ≥0), 0 < δ → 0 ≤ q → 0 ≤ e → (δ : ℝ)⁻¹ ≤ Real.exp e →
      ∀ G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (G a b))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + e + C) ^ C)
        (W.cyclicDiagonalCorrection N δ (W.diagonalSquareCorrection G) a b)) := by
  obtain ⟨A, _, hdiag⟩ := exists_diagonalSquareCorrection_expansion
  obtain ⟨B, _, hcyclic⟩ := exists_cyclicDiagonalCorrection_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + (X + Polynomial.C A) ^ A + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q e W N δ hδ hq he hinv G hG a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hA : (p + q + A) ^ A ≤ (p + q + e + A) ^ A :=
    pow_le_pow_left₀ (by positivity) (by linarith) A
  have hb : (p + (p + q + A) ^ A + e + B) ^ B ≤ (p + q + e + C) ^ C := by
    have hh : (p + q + e + (p + q + e + A) ^ A + B) ^ B ≤ (p + q + e + C) ^ C := by
      simpa [X, Polynomial.eval₂_pow] using hbudget (p + q + e) (by positivity)
    apply le_trans _ hh
    apply pow_le_pow_left₀ (by positivity)
    linarith
  obtain ⟨E⟩ := hcyclic W N δ hδ (by positivity : 0 ≤ (p + q + A) ^ A) he hinv
    (W.diagonalSquareCorrection G) (hdiag W hq G hG) a b
  exact ⟨E.mono hb⟩

theorem cyclicExchangeCorrection_mean_error {p ε : ℝ} {N : ℕ} [NeZero N]
    (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (δ : ℝ≥0) (hδ : 0 < δ)
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ)
    (herr : ∀ a b, (𝔼 x : Fin 2 → ZMod N,
      ‖W.antisymmetricKernel a b ((x 0).val : ℤ) ((x 1).val : ℤ) -
        G a b (fun k => ((x k).val : ℤ))‖) ≤ ε) (a b) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.cyclicDiagonalDerivative a x * star (W.quadraticSquareTriple b (fun k => ((x k).val : ℤ))) -
        W.cyclicDiagonalCorrection N δ (W.diagonalSquareCorrection G) a b
          (fun k => ((x k).val : ℤ))‖) ≤
      (W.outputDim + 1) * (W.outputDim * ε) + 12 * (δ : ℝ) + 2 / N :=
  W.cyclicDiagonalCorrection_mean_error δ hδ (W.diagonalSquareCorrection G)
    (W.diagonalSquareCorrection_mean_error G herr) a b

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_smoothedSecondDifference_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      ∀ (N : ℕ) (δ : ℝ≥0), 0 < δ → (δ : ℝ)⁻¹ ≤ Real.exp e →
      ∀ (u v : (Fin 2 → ℤ) → ℂ) (k : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 p (integerSecondDifference u v k)) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 p (integerSecondDifference u v (k - N))) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + e + C) ^ C)
        (smoothedSecondDifference N δ u v k)) := by
  obtain ⟨A, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let R := X + 4
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((R + Polynomial.C A) ^ A + R + 2)
  refine ⟨C, hC, ?_⟩
  intro p e hp he N δ hδ hinv u v k ⟨E0⟩ ⟨E1⟩
  let r := p + e + 4
  let t := (r + A) ^ A + r
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r]; linarith
  have her : e + 4 ≤ r := by dsimp [r]; linarith
  have hrt : r ≤ t := le_add_of_nonneg_left (by positivity)
  have hmt : (r + A) ^ A ≤ t := le_add_of_nonneg_right hr
  have htC : t + 2 ≤ (p + e + C) ^ C := by
    simpa [X, R, r, t, Polynomial.eval₂_pow] using hbudget (p + e) (by linarith)
  obtain ⟨EC⟩ := exists_fixed_shift_smoothCyclicCarry_expansion N δ hδ he hinv k
  obtain ⟨EM0⟩ := hmul hr (EC.mono her) (E0.mono hpr)
  obtain ⟨EM1⟩ := hmul hr (EC.mono her) (E1.mono hpr)
  let w (x : Fin 2 → ℤ) := (smoothCyclicCarry N δ ![k, x 1] : ℂ)
  let fs : Fin 3 → (Fin 2 → ℤ) → ℂ := ![integerSecondDifference u v k,
    (fun x => w x * integerSecondDifference u v (k - N) x),
    (fun x => w x * integerSecondDifference u v k x)]
  have Efs (j : Fin 3) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 t (fs j)) := by
    fin_cases j
    · exact ⟨E0.mono (hpr.trans hrt)⟩
    · exact ⟨EM1.mono hmt⟩
    · exact ⟨EM0.mono hmt⟩
  let cs : Fin 3 → ℂ := ![1, 1, -1]
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have E := (NativeIntegerExpansion.weightedSum (fun j => Classical.choice (Efs j)) cs
    (by norm_num : (0 : ℝ) ≤ 2) (by simpa using hthree)
    (by convert hthree using 1; norm_num [cs, Fin.sum_univ_succ])).mono htC
  have heq : (fun x => ∑ j, cs j * fs j x) = smoothedSecondDifference N δ u v k := by
    funext x
    simp [cs, fs, w, Fin.sum_univ_succ, smoothedSecondDifference]
    ring
  exact ⟨heq ▸ E⟩

theorem exists_cyclicSecondDifference_approximation :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      ∀ {N : ℕ} [NeZero N], Real.exp (e + 16) ≤ (N : ℝ) →
      ∀ (u v : (Fin 2 → ℤ) → ℂ), (∀ x, ‖u x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) →
      (∀ k : ℤ, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 p
        (integerSecondDifference u v k))) →
      ∀ k : ZMod N, ∃ K : (Fin 2 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + e + C) ^ C) K) ∧
        ∀ h : ℤ, (𝔼 n : ZMod N,
          ‖cyclicSecondDifference u v k h n - K ![h, (n.val : ℤ)]‖) ≤ Real.exp (-e) := by
  obtain ⟨A, _, hexpand⟩ := exists_smoothedSecondDifference_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + 16 + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p e hp he N _ hN u v hu hv hmodel k
  let δ : ℝ≥0 := ⟨Real.exp (-(e + 16)), (Real.exp_pos _).le⟩
  have hδ : 0 < δ := Real.exp_pos _
  have hinv : (δ : ℝ)⁻¹ ≤ Real.exp (e + 16) := by
    change (Real.exp (-(e + 16)))⁻¹ ≤ Real.exp (e + 16)
    rw [← Real.exp_neg, neg_neg]
  have hbudget' : (p + (e + 16) + A) ^ A ≤ (p + e + C) ^ C := by
    have hb := hbudget (p + e) (by linarith)
    simpa [X, Polynomial.eval₂_pow, add_assoc] using hb
  obtain ⟨E⟩ := hexpand hp (by linarith : 0 ≤ e + 16) N δ hδ hinv u v k.val
    (hmodel k.val) (hmodel ((k.val : ℤ) - N))
  refine ⟨smoothedSecondDifference N δ u v k.val, ⟨E.mono hbudget'⟩, ?_⟩
  intro h
  apply (smoothedSecondDifference_mean_error δ hδ u v hu hv k h).trans
  have hNinv : 1 / (N : ℝ) ≤ Real.exp (-(e + 16)) := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos (e + 16)) hN
    simpa only [one_div, ← Real.exp_neg] using hh
  have htwo : 2 / (N : ℝ) ≤ 2 * Real.exp (-(e + 16)) := by
    calc
      _ = 2 * (1 / (N : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNinv (by norm_num)
  calc
    12 * (δ : ℝ) + 2 / N ≤ 14 * Real.exp (-(e + 16)) := by
      change 12 * Real.exp (-(e + 16)) + 2 / (N : ℝ) ≤ 14 * Real.exp (-(e + 16))
      linarith only [htwo]
    _ ≤ Real.exp 16 * Real.exp (-(e + 16)) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (16 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (-e) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators NNReal

variable {p : ℝ} (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p)

noncomputable def quadraticRoot :
    NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) (tensorPowerBudget 2 p) :=
  (W.rationalDilation (1 / 2)).tensorPower 2

noncomputable def rootExchangeCorrection
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) :=
  (W.rationalDilation (1 / 2)).tensorSquareExchangeCorrection (W.halfDilationExchangeCorrection G)

noncomputable def rootCyclicCorrection (N : ℕ) (δ : ℝ≥0)
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) :=
  W.quadraticRoot.cyclicDiagonalCorrection N δ
    (W.quadraticRoot.diagonalSquareCorrection (W.rootExchangeCorrection G))

theorem rootCyclicCorrection_mean_error {N : ℕ} [NeZero N] (δ : ℝ≥0) (hδ : 0 < δ)
    (G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ) {ε : ℝ}
    (hcap : ∀ i j (x : Fin 2 → ZMod N), ‖G i j (fun k => ((x k).val : ℤ))‖ ≤ 1)
    (herr : ∀ i j, (𝔼 x : Fin 2 → ZMod N,
      ‖W.antisymmetricKernel i j ((x 0).val : ℤ) ((x 1).val : ℤ) -
        G i j (fun k => ((x k).val : ℤ))‖) ≤ ε) (a b) :
    (𝔼 x : Fin 2 → ZMod N,
      ‖W.quadraticRoot.cyclicDiagonalDerivative a x *
          star (W.quadraticRoot.quadraticSquareTriple b (fun k => ((x k).val : ℤ))) -
        W.rootCyclicCorrection N δ G a b (fun k => ((x k).val : ℤ))‖) ≤
      (W.quadraticRoot.outputDim + 1) *
        (W.quadraticRoot.outputDim * ((1 + (W.outputDim : ℝ) ^ 2) * (4 * (W.outputDim : ℝ) ^ 2 * ε))) +
        12 * (δ : ℝ) + 2 / N := by
  exact W.quadraticRoot.cyclicExchangeCorrection_mean_error δ hδ (W.rootExchangeCorrection G)
    (W.explicit_half_root_exchange_mean_error G hcap herr) a b

theorem exists_rootCyclicCorrection_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p q e : ℝ}
      (W : NativeMultidegreeNilcharacter (mixedCorrelationDegree 1) p) (N : ℕ) (δ : ℝ≥0),
      0 < δ → 0 ≤ q → 0 ≤ e → (δ : ℝ)⁻¹ ≤ Real.exp e →
      ∀ G : Fin W.outputDim → Fin W.outputDim → (Fin 2 → ℤ) → ℂ,
      (∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 q (G a b))) →
      ∀ a b, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + q + e + C) ^ C)
        (W.rootCyclicCorrection N δ G a b)) := by
  obtain ⟨A, _, hroot⟩ := exists_explicit_half_root_exchange_expansion
  obtain ⟨B, _, hcyclic⟩ := exists_cyclicExchangeCorrection_expansion
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((3 * (X + 1) + (X + Polynomial.C A) ^ A + X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p q e W N δ hδ hq he hinv G hG a b
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  let v := p + q + e
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hA : (p + q + A) ^ A ≤ (v + A) ^ A :=
    pow_le_pow_left₀ (by positivity) (by dsimp [v]; linarith) A
  have hbound : (tensorPowerBudget 2 p + (p + q + A) ^ A + e + B) ^ B ≤
      (p + q + e + C) ^ C := by
    have hh : (3 * (v + 1) + (v + A) ^ A + v + B) ^ B ≤ (v + C) ^ C := by
      simpa [X, Polynomial.eval₂_pow] using hbudget v hv
    apply le_trans _ hh
    apply pow_le_pow_left₀ (by unfold tensorPowerBudget; positivity)
    norm_num only [tensorPowerBudget, Nat.cast_ofNat] at *
    dsimp [v] at *
    linarith
  obtain ⟨E⟩ := hcyclic W.quadraticRoot N δ hδ (by positivity : 0 ≤ (p + q + A) ^ A) he hinv
    (W.rootExchangeCorrection G) (hroot W hq G hG) a b
  exact ⟨E.mono hbound⟩

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

open scoped TensorProduct BigOperators

theorem exists_cyclic_second_difference_models :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type} {I : Type*} [Fintype I]
      [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d : ℕ} (D : RationalFilteredNilmanifold L 2 d) {p e : ℝ}
      (V : D.UnitVerticalObservable (D.filtration.realification.subgroup 2) I p)
      (g : D.filtration.realification.PolynomialOrbit (fun _ : Fin 2 => 1)),
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card I : ℝ) ≤ Real.exp p → 0 ≤ e →
      ∀ {N : ℕ} [NeZero N], Real.exp (e + 16) ≤ (N : ℝ) →
      ∀ (i j : I) (k : ZMod N), ∃ K : (Fin 2 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 ((p + e + C) ^ C) K) ∧
        ∀ h : ℤ, (𝔼 n : ZMod N,
          ‖cyclicSecondDifference (V.test g i).eval (V.test g j).eval k h n -
            K ![h, (n.val : ℤ)]‖) ≤ Real.exp (-e) := by
  obtain ⟨A, _, htranslate⟩ := exists_integer_translation_equivalence_budget 1
  obtain ⟨B, _, happrox⟩ := exists_cyclicSecondDifference_approximation
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    (((X + Polynomial.C A) ^ A + X + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro L I _ _ _ _ _ _ _ d D p e V g hp hD hI he N _ hN i j k
  let r := (p + A) ^ A
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hmodels (t : ℤ) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 r
      (integerSecondDifference (V.test g i).eval (V.test g j).eval t)) := by
    have E := (htranslate D V g hp hD hI 0 ![0, t]).expansion i j
    change Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 r
      (fun x => (V.test g i).eval (x + 0) * star ((V.test g j).eval (x + ![0, t])))) at E
    have hshift (x : Fin 2 → ℤ) : x + ![0, t] = ![x 0, x 1 + t] := by
      funext a
      fin_cases a <;> simp
    change Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 1 r
      (fun x => (V.test g i).eval x * star ((V.test g j).eval ![x 0, x 1 + t])))
    simpa only [add_zero, hshift] using E
  have hcost : (r + e + B) ^ B ≤ (p + e + C) ^ C := by
    have hbase : r ≤ (p + e + A) ^ A := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hb : ((p + e + A) ^ A + (p + e) + B) ^ B ≤ (p + e + C) ^ C := by
      simpa [X, Polynomial.eval₂_pow] using hbudget (p + e) (by linarith)
    exact (pow_le_pow_left₀ (by positivity) (by linarith) B).trans hb
  obtain ⟨K, ⟨E⟩, herr⟩ := happrox hr he hN (V.test g i).eval (V.test g j).eval
    (fun x => (V.test g i).norm_eval_le x) (fun x => (V.test g j).norm_eval_le x) hmodels k
  exact ⟨K, ⟨E.mono hcost⟩, herr⟩

end Erdos3.RationalFilteredNilmanifold.UnitVerticalObservable

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.MixedPermutationTensor
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finite_product_unit_vector {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I]
    (f : A → I → ℂ) (hf : ∀ a, ∑ i, ‖f a i‖ ^ 2 = 1) :
    ∑ v : A → I, ‖∏ a, f a (v a)‖ ^ 2 = 1 := by
  simp only [norm_prod, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (a : A) (i : I) => ‖f a i‖ ^ 2)]
  simp only [hf, Finset.prod_const_one]

theorem function_card_le_exp {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] {p : ℝ}
    (hI : (Fintype.card I : ℝ) ≤ Real.exp p) :
    (Fintype.card (A → I) : ℝ) ≤ Real.exp ((Fintype.card A : ℝ) * p) := by
  simp only [Fintype.card_fun, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hI _).trans_eq (Real.exp_nat_mul _ _).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def mixedPermutationFamily {s : ℕ} (e : Equiv.Perm (Fin s)) :
    ReplicatedPermutation (mixedCorrelationDegree s) :=
  Fin.cases (motive := fun b : Fin 2 => Equiv.Perm (Fin (mixedCorrelationDegree s b)))
    (Equiv.refl _) (fun _ => e)

theorem mixedPermutation_head {s : ℕ} (e : Equiv.Perm (Fin s)) :
    replicatedPermutation (mixedCorrelationDegree s) (mixedPermutationFamily e) (mixedHead s) =
      mixedHead s := rfl

theorem mixedPermutation_replica {s : ℕ} (e : Equiv.Perm (Fin s)) (j : Fin s) :
    replicatedPermutation (mixedCorrelationDegree s) (mixedPermutationFamily e) (mixedReplica j) =
      mixedReplica (e j) := rfl

theorem mixedPermutation_symm_head {s : ℕ} (e : Equiv.Perm (Fin s)) :
    (replicatedPermutation (mixedCorrelationDegree s) (mixedPermutationFamily e)).symm (mixedHead s) =
      mixedHead s := by
  have H := (replicatedPermutation (mixedCorrelationDegree s) (mixedPermutationFamily e)).symm_apply_apply
    (mixedHead s)
  simpa only [mixedPermutation_head] using H

theorem mixedPermutation_symm_replica {s : ℕ} (e : Equiv.Perm (Fin s)) (j : Fin s) :
    (replicatedPermutation (mixedCorrelationDegree s) (mixedPermutationFamily e)).symm (mixedReplica j) =
      mixedReplica (e.symm j) := by
  have H := (replicatedPermutation (mixedCorrelationDegree s) (mixedPermutationFamily e)).symm_apply_apply
    (mixedReplica (e.symm j))
  simpa only [mixedPermutation_replica, Equiv.apply_symm_apply] using H

theorem mixedReplicatedInput_permuted {s : ℕ} {α : Type*} (e : Equiv.Perm (Fin s))
    (h : α) (v : Fin s → α) :
    (fun j => mixedReplicatedInput h v
      ((replicatedPermutation (mixedCorrelationDegree s) (mixedPermutationFamily e)).symm j)) =
      mixedReplicatedInput h (fun i => v (e.symm i)) := by
  funext j
  rcases mixedReplicated_cases j with rfl | ⟨i, rfl⟩
  · rw [mixedPermutation_symm_head, mixedReplicatedInput_head, mixedReplicatedInput_head]
  · rw [mixedPermutation_symm_replica, mixedReplicatedInput_replica, mixedReplicatedInput_replica]

namespace NativeMultidegreeNilcharacter

variable {s : ℕ} {p : ℝ}
  (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex s => 1) p)

theorem mixed_permutation_eval
    (hsym : ∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
      W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) = W.eval k x)
    (e : Equiv.Perm (Fin s)) (k : Fin W.outputDim) (h : ℤ) (v : Fin s → ℤ) :
    W.eval k (mixedReplicatedInput h (fun j => v (e j))) = W.eval k (mixedReplicatedInput h v) := by
  have H := hsym (mixedPermutationFamily e.symm) k (mixedReplicatedInput h v)
  simpa only [mixedReplicatedInput_permuted, Equiv.symm_symm] using H

theorem mixed_assignment_product_grouped
    (hsym : ∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
      W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) = W.eval k x)
    (h : ℤ) (x : Fin s → ℤ) (a : Equiv.Perm (Fin s) ⊕ MissingAssignment s → Fin W.outputDim) :
    (∏ v : Fin s → Fin s, W.eval (a ((assignmentSplitEquiv s).symm v))
      (mixedReplicatedInput h (fun j => x (v j)))) =
      (∏ e : Equiv.Perm (Fin s), W.eval (a (Sum.inl e)) (mixedReplicatedInput h x)) *
        ∏ v : MissingAssignment s, W.eval (a (Sum.inr v))
          (mixedReplicatedInput h (fun j => x (v.val j))) := by
  classical
  rw [assignment_product_split (fun v k => W.eval k (mixedReplicatedInput h (fun j => x (v j)))) a]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  exact W.mixed_permutation_eval hsym e _ h x

theorem mixed_missing_assignment_independent (v : MissingAssignment s) :
    ∃ j : Fin s, ∀ (k : Fin W.outputDim) (x y : Fin (s + 1) → ℤ),
      (∀ a, a ≠ j.succ → x a = y a) →
      W.eval k (mixedReplicatedInput (x 0) (fun i => x (v.val i).succ)) =
        W.eval k (mixedReplicatedInput (y 0) (fun i => y (v.val i).succ)) := by
  obtain ⟨j, hj⟩ := missingAssignment_coordinate v
  refine ⟨j, ?_⟩
  intro k x y hxy
  congr 1
  funext a
  rcases mixedReplicated_cases a with rfl | ⟨i, rfl⟩
  · rw [mixedReplicatedInput_head, mixedReplicatedInput_head]
    apply hxy
    exact (Fin.succ_ne_zero j).symm
  · rw [mixedReplicatedInput_replica, mixedReplicatedInput_replica]
    apply hxy
    exact fun heq => hj i (Fin.succ_injective s heq)

end NativeMultidegreeNilcharacter

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_finite_assignment_expansion (s n : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex s => 1) p),
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun k (x : Fin (n + 2) → ℤ) => W.eval k
          (mixedReplicatedInput (x 0) (fun _ : Fin s => ∑ a : Fin (n + 1), x a.succ)))
        (fun a : (Fin s → Fin (n + 1)) → Fin W.outputDim => fun x =>
          ∏ v : Fin s → Fin (n + 1), W.eval (a v)
            (mixedReplicatedInput (x 0) (fun j => x (v j).succ))) := by
  let : Nonempty (MixedReplicatedIndex s) := replicatedMixed_nonempty s
  obtain ⟨A, _, hexpand⟩ := exists_finite_assignment_equivalence n (mixedRepeatedCoordinates s)
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A) ^ A + Polynomial.C ((n + 1) ^ s) * X + X)
  refine ⟨C, hC, ?_⟩
  intro p W
  have hp : 0 ≤ p := (Nat.cast_nonneg W.dim).trans W.complexity.1.1
  have hsum : (p + A) ^ A + ((n + 1) ^ s : ℕ) * p + p ≤ (p + C) ^ C := by
    simpa [X, Polynomial.eval₂_pow] using hbudget p hp
  have hpow : 0 ≤ (p + A) ^ A := by positivity
  have hnp : 0 ≤ ((n + 1) ^ s : ℕ) * p := mul_nonneg (Nat.cast_nonneg _) hp
  have hAC : (p + A) ^ A ≤ (p + C) ^ C := by linarith
  have hpC : p ≤ (p + C) ^ C := by linarith
  have hnC : ((n + 1) ^ s : ℕ) * p ≤ (p + C) ^ C := by linarith
  let M (j : Fin (n + 1) × MixedReplicatedIndex s) : ((Fin (n + 2) → ℤ) →+ ℤ) :=
    { toFun := fun x => mixedChoiceSample (x 0) (fun a => x a.succ) j
      map_zero' := by rcases j with ⟨a, b, k⟩; fin_cases b <;> rfl
      map_add' := by intro x y; rcases j with ⟨a, b, k⟩; fin_cases b <;> rfl }
  have hM (x : Fin (n + 2) → ℤ) :
      (fun j => M j x) = mixedChoiceSample (x 0) (fun a => x a.succ) := rfl
  have E := (hexpand W (mixedRepeatedCoordinates_nodup s)).linearPullbackHom M
  have H : NativeIntegerVectorEquivalence s ((p + A) ^ A)
      (fun k (x : Fin (n + 2) → ℤ) => W.eval k
        (mixedReplicatedInput (x 0) (fun _ : Fin s => ∑ a : Fin (n + 1), x a.succ)))
      (fun a : (Fin (mixedRepeatedCoordinates s).length → Fin (n + 1)) → Fin W.outputDim =>
        fun x => ∏ v, W.eval (a v)
          (mixedReplicatedInput (x 0) (fun j => x (mixedChoiceAssignmentEquiv s n v j).succ))) := by
    simpa only [hM, finiteChoiceExpansion, mixedChoiceSample_sum, mixedChoiceSample_leaf,
      replicatedMixed_card, Nat.add_sub_cancel] using E
  have hdim : (Fintype.card ((Fin s → Fin (n + 1)) → Fin W.outputDim) : ℝ) ≤
      Real.exp ((p + C) ^ C) := by
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ ((n + 1) ^ s) := pow_le_pow_left₀ (Nat.cast_nonneg _) W.output_bound _
      _ = Real.exp (((n + 1) ^ s : ℕ) * p) := (Real.exp_nat_mul p ((n + 1) ^ s)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hnC
  apply H.of_coordinate_maps _ _ id (fun a v => a (mixedChoiceAssignmentEquiv s n v))
    (fun _ _ => rfl) _ _ hdim hAC
  · intro a x
    exact ((mixedChoiceAssignmentEquiv s n).prod_comp (fun v : Fin s → Fin (n + 1) =>
      W.eval (a v) (mixedReplicatedInput (x 0) (fun j => x (v j).succ)))).symm
  · simpa only [Fintype.card_fin] using W.output_bound.trans (Real.exp_le_exp.mpr hpC)

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def mixedPermutationProduct {s : ℕ} {I : Type*}
    (f : I → (MixedReplicatedIndex s → ℤ) → ℂ)
    (a : Equiv.Perm (Fin s) → I) (x : Fin (s + 1) → ℤ) : ℂ :=
  ∏ e, f (a e) (mixedReplicatedInput (x 0) (fun j => x j.succ))

noncomputable def mixedMissingProduct {s : ℕ} {I : Type*}
    (f : I → (MixedReplicatedIndex s → ℤ) → ℂ)
    (a : MissingAssignment s → I) (x : Fin (s + 1) → ℤ) : ℂ := by
  classical
  exact ∏ v, f (a v) (mixedReplicatedInput (x 0) (fun j => x (v.val j).succ))

noncomputable def mixedAssignmentPartitionVector {s : ℕ} {I : Type*}
    (f : I → (MixedReplicatedIndex s → ℤ) → ℂ)
    (a : Equiv.Perm (Fin s) ⊕ MissingAssignment s → I) (x : Fin (s + 1) → ℤ) : ℂ :=
  mixedPermutationProduct f (fun e => a (Sum.inl e)) x *
    mixedMissingProduct f (fun v => a (Sum.inr v)) x

theorem mixedAssignmentPartitionVector_unit {s : ℕ} {I : Type*} [Fintype I]
    (f : I → (MixedReplicatedIndex s → ℤ) → ℂ) (hf : ∀ x, ∑ i, ‖f i x‖ ^ 2 = 1)
    (x : Fin (s + 1) → ℤ) :
    ∑ a, ‖mixedAssignmentPartitionVector f a x‖ ^ 2 = 1 := by
  classical
  let F (r : Equiv.Perm (Fin s) ⊕ MissingAssignment s) (i : I) :=
    match r with
    | Sum.inl _ => f i (mixedReplicatedInput (x 0) (fun j => x j.succ))
    | Sum.inr v => f i (mixedReplicatedInput (x 0) (fun j => x (v.val j).succ))
  have hF : ∀ r, ∑ i, ‖F r i‖ ^ 2 = 1 := by
    intro r
    cases r <;> exact hf _
  simpa only [mixedAssignmentPartitionVector, mixedPermutationProduct, mixedMissingProduct,
    Fintype.prod_sum_type, F] using finite_product_unit_vector F hF

theorem mixedPermutationProduct_norm {s : ℕ} {I : Type*}
    (f : I → (MixedReplicatedIndex s → ℤ) → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (a : Equiv.Perm (Fin s) → I) (x : Fin (s + 1) → ℤ) :
    ‖mixedPermutationProduct f a x‖ ≤ 1 := by
  rw [mixedPermutationProduct, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf _ _)

theorem mixedAssignmentPartitionVector_norm {s : ℕ} {I : Type*}
    (f : I → (MixedReplicatedIndex s → ℤ) → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (a : Equiv.Perm (Fin s) ⊕ MissingAssignment s → I) (x : Fin (s + 1) → ℤ) :
    ‖mixedAssignmentPartitionVector f a x‖ ≤ 1 := by
  classical
  rw [mixedAssignmentPartitionVector, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _)
    (mixedPermutationProduct_norm f hf _ _)).trans ?_
  rw [mixedMissingProduct, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf _ _)

theorem NativeMultidegreeNilcharacter.exists_mixed_missing_factors {s : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex s => 1) p)
    (a : MissingAssignment s → Fin W.outputDim) :
    ∃ A : Fin (s + 1) → (Fin (s + 1) → ℤ) → ℂ,
      (∀ k x, ‖A k x‖ ≤ 1) ∧
      (∀ k x y, (∀ l, l ≠ k → x l = y l) → A k x = A k y) ∧
      ∀ x, (∏ k, A k x) = mixedMissingProduct W.eval a x := by
  classical
  apply exists_missing_coordinate_product_factors
    (fun v x => W.eval (a v) (mixedReplicatedInput (x 0) (fun j => x (v.val j).succ)))
    (fun _ _ => W.norm_eval _ _)
  intro v
  obtain ⟨j, hj⟩ := W.mixed_missing_assignment_independent v
  exact ⟨j.succ, hj (a v)⟩

end Erdos3

end

section

namespace Erdos3.NativeMultidegreeNilcharacter

open scoped BigOperators

theorem exists_mixed_permutation_partition_expansion (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex s => 1) p),
      (∀ (e : ReplicatedPermutation (mixedCorrelationDegree s)) k x,
        W.eval k (fun j => x ((replicatedPermutation (mixedCorrelationDegree s) e).symm j)) = W.eval k x) →
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (fun k (x : Fin (s + 1) → ℤ) => W.eval k
          (mixedReplicatedInput (x 0) (fun _ : Fin s => ∑ j : Fin s, x j.succ)))
        (fun a : Equiv.Perm (Fin s) ⊕ MissingAssignment s → Fin W.outputDim => fun x =>
          (∏ e : Equiv.Perm (Fin s), W.eval (a (Sum.inl e))
            (mixedReplicatedInput (x 0) (fun j => x j.succ))) *
          ∏ v : MissingAssignment s, W.eval (a (Sum.inr v))
            (mixedReplicatedInput (x 0) (fun j => x (v.val j).succ))) := by
  cases s with
  | zero => omega
  | succ n =>
      obtain ⟨C, hC, hexpand⟩ := exists_mixed_finite_assignment_expansion (n + 1) n
      refine ⟨C, hC, ?_⟩
      intro p W hsym
      classical
      have E := hexpand W
      apply E.of_coordinate_maps _ _ id
        (fun a v => a ((assignmentSplitEquiv (n + 1)).symm v))
        (fun _ _ => rfl) _ E.left_dimension _ le_rfl
      · intro a x
        exact (W.mixed_assignment_product_grouped hsym (x 0) (fun j => x j.succ) a).symm
      · have hcard : Fintype.card (Equiv.Perm (Fin (n + 1)) ⊕ MissingAssignment (n + 1)) =
            Fintype.card (Fin (n + 1) → Fin (n + 1)) :=
          Fintype.card_congr (assignmentSplitEquiv (n + 1))
        simpa only [Fintype.card_fun, hcard] using E.right_dimension

end Erdos3.NativeMultidegreeNilcharacter

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def mixedPermutationIndex (s : ℕ) : Equiv.Perm (Fin s) ≃ Fin s.factorial :=
  Fintype.equivFinOfCardEq (by simp only [Fintype.card_perm, Fintype.card_fin])

noncomputable def mixedPermutationTensorIndex {s : ℕ} (d : ℕ)
    (a : Equiv.Perm (Fin s) → Fin d) : Fin (d ^ s.factorial) :=
  tensorIndexEquiv d s.factorial (fun j => a ((mixedPermutationIndex s).symm j))

theorem NativeMultidegreeNilcharacter.mixedPermutationProduct_tensorPower {s : ℕ} {p : ℝ}
    (W : NativeMultidegreeNilcharacter (fun _ : MixedReplicatedIndex s => 1) p)
    (a : Equiv.Perm (Fin s) → Fin W.outputDim) (x : Fin (s + 1) → ℤ) :
    mixedPermutationProduct W.eval a x =
      (W.tensorPower s.factorial).eval (mixedPermutationTensorIndex W.outputDim a)
        (mixedReplicatedInput (x 0) (fun j => x j.succ)) := by
  simp only [tensorPower_eval, mixedPermutationTensorIndex, Equiv.symm_apply_apply]
  exact ((mixedPermutationIndex s).symm.prod_comp
    (fun e => W.eval (a e) (mixedReplicatedInput (x 0) (fun j => x j.succ)))).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.CenteredPhysicalProductLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem shiftedSmoothProductMass_zero_pos {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) : 0 < shiftedSmoothProductMass 0 S := by
  rw [shiftedSmoothProductMass_eq_prod 0 S hS]
  apply Finset.prod_pos
  intro i _
  simpa only [shiftedSmoothSampleSum, Pi.zero_apply, sub_zero, smoothSampleSum] using
    smoothSampleSum_pos (hS i)

theorem smoothProductPMF_matrix_image {K X : Type*} [Fintype K] [Fintype X]
    {I : X → Type*} [∀ x, Fintype (I x)]
    (S : K × X → ℝ) (hS : ∀ z, 0 < S z) (M : ∀ x, Matrix (I x) K ℤ) :
    (smoothProductPMF S hS).map (fun z x => M x *ᵥ (fun k => z (k, x))) =
      dependentProductPMF (fun x => smoothMatrixImagePMF (M x) (fun k => S (k, x)) (fun k => hS (k, x))) := by
  have h := shiftedSmoothProductPMF_matrix_image (0 : K × X → ℝ) S hS
    (shiftedSmoothProductMass_zero_pos S hS) M
  have hz (x : X) : (fun k : K => (0 : K × X → ℝ) (k, x)) = 0 := rfl
  simpa only [hz, shiftedSmoothProductPMF_zero, smoothMatrixImagePMF] using h

theorem smoothProductPMF_matrix_image_scaled {K X : Type*} [Fintype K] [Fintype X]
    {I : X → Type*} [∀ x, Fintype (I x)]
    (S : K × X → ℝ) (hS : ∀ z, 0 < S z) (M : ∀ x, Matrix (I x) K ℤ)
    (P : ∀ x, I x → ℝ) (v : ∀ x, I x → ℤ) :
    (∏ x, ∏ i, P x i) *
        (((smoothProductPMF S hS).map (fun z x => M x *ᵥ (fun k => z (k, x)))) v).toReal =
      ∏ x, (∏ i, P x i) * (smoothMatrixImagePMF (M x) (fun k => S (k, x)) (fun k => hS (k, x)) (v x)).toReal := by
  rw [smoothProductPMF_matrix_image, dependentProductPMF_scaled]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedAnisotropicSpatialLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open BooleanCubeKernel
open scoped BigOperators Matrix

def physicalSpatialSplitEquiv (G N : Type*) : ((Unit ⊕ G) ⊕ N) ≃ Option (G ⊕ N) :=
  (Equiv.sumAssoc Unit G N).trans (physicalCubeOptionEquiv (G ⊕ N))

theorem physicalSpatialSplit_scale (G N : Type*) (H T : ℝ) :
    physicalSpatialInputScale (G ⊕ N) H T ∘ physicalSpatialSplitEquiv G N =
      Sum.elim (anisotropicSpatialScale G H T) (fun _ : N => T) := by
  funext j
  cases j with
  | inl j => cases j <;> rfl
  | inr j => rfl

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α]
variable (c : LayerSamplerVariables G I n B → ℤ) (x : G → IntegerScalarCubeBox α S.value)
variable (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))

local notation "vars" => LayerSamplerVariables G I n B
local notation "cols" => principalSpatialColumns (fun j => c (Sum.inr j)) id y
local notation "ker" => (fun g => c (Sum.inl g) + (x g none : ℤ))
local notation "root" => allocatedPhysicalCubeRoot B U basis S c x y
local notation "dirs" => allocatedPhysicalCubeDirections B U basis S x y

omit [Fintype α] in
theorem allocatedPhysicalCube_split :
    (physicalCubeCoefficient root dirs).submatrix id
      (physicalSpatialSplitEquiv G (PrincipalTupleIndex B (layerSamplerDegree I n))) =
        Matrix.fromCols (rootDifferenceMatrix ker (scalarCubeDifferenceMatrix x)) cols := by
  ext i j
  cases j with
  | inl j =>
    cases j with
    | inl u =>
      cases u
      exact allocatedPhysicalCube_base_column B U basis S c x y i
    | inr g => exact allocatedPhysicalCube_kernel_columns B U basis S c x y i g
  | inr j => exact allocatedPhysicalCube_principal_columns B U basis S c x y i j

theorem allocatedPhysicalCube_anisotropic_law {H T : ℝ} (hH : 0 < H) (hT : 0 < T) :
    smoothMatrixImagePMF (physicalCubeCoefficient root dirs) (physicalSpatialInputScale vars H T)
      (physicalSpatialInputScale_pos vars hH hT) =
      anisotropicSpatialOutputLaw ker (scalarCubeDifferenceMatrix x) cols H T (fun _ => T)
        hH hT (fun _ => hT) := by
  have h := smoothMatrixImagePMF_reindex (physicalCubeCoefficient root dirs)
    (physicalSpatialSplitEquiv G (PrincipalTupleIndex B (layerSamplerDegree I n)))
    (physicalSpatialInputScale vars H T) (physicalSpatialInputScale_pos vars hH hT)
  rw [allocatedPhysicalCube_split] at h
  simpa only [physicalSpatialSplit_scale, anisotropicSpatialOutputLaw] using h.symm

variable [DecidableEq α] [DecidableEq G]

theorem allocatedPhysicalCube_anisotropic_error (selection : α ↪ G) {M : ℕ}
    {H T κ C₀ ρ ξ : ℝ} (hH : 0 < H) (hT : 0 < T) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hx : GoodScalarKernelTuple selection κ M x)
    (hC₀ : 1 ≤ C₀) (hLC : (S.value : ℝ) ≤ C₀)
    (hr : ∀ g, |(ker g : ℝ)| * T ≤ H) (hrC : ∀ g, |(ker g : ℝ)| ≤ C₀)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ ≤ 1)
    (hwidth : ∀ i j, ((|c (.inr j)| : ℤ) + (allocatedPrincipalSides B U basis S j : ℤ) : ℝ) * T ≤
      ξ * physicalSpatialOutputScale α H T S.value i)
    (hscaleH : ρ ≤ H) (hscaleT : ρ ≤ T)
    (hmesh : anisotropicSpatialMeshThreshold selection (PrincipalTupleIndex B (layerSamplerDegree I n)) C₀ ≤ ρ) :
    let hp := goodScalarKernelTuple_spatial_det_ne_zero selection x ker hκ hx
    ∀ v, |(∏ i, physicalSpatialOutputScale α H T S.value i) *
        (smoothMatrixImagePMF (physicalCubeCoefficient root dirs) (physicalSpatialInputScale vars H T)
          (physicalSpatialInputScale_pos vars hH hT) v).toReal -
      maskedIntegerImageDensity (selectedSpatialPivot ker (scalarCubeDifferenceMatrix x) selection)
        (Matrix.fromCols (selectedSpatialFreeColumns ker (scalarCubeDifferenceMatrix x) selection) cols)
        (physicalSpatialOutputScale α H T S.value)
        (anisotropicSpatialKernelDensity selection ker (scalarCubeDifferenceMatrix x) hp H T S.value
          hH hT (Nat.cast_pos.mpr S.positive)) v| ≤
      anisotropicSpatialError selection (PrincipalTupleIndex B (layerSamplerDegree I n)) M κ C₀ ρ ξ := by
  classical
  intro hp
  have hcols : ∀ i j, |(cols i j : ℝ)| * T ≤ ξ * physicalSpatialOutputScale α H T S.value i := by
    intro i j
    exact principalSpatialColumns_scaled_bound (fun j => c (.inr j)) id (fun _ => T)
      (fun _ => hT.le) (hwidth i) y i j
  rw [allocatedPhysicalCube_anisotropic_law B U basis S c x y hH hT]
  exact goodScalarKernelTuple_anisotropic_error S.positive selection x ker cols (fun _ => T)
    hH hT hκ hρ hx hC₀ hLC hr hrC (fun _ => hT) hξ0 hξ1 hcols hscaleH hscaleT
    (fun _ => hscaleT) hmesh

end VectorPolynomial
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedWeightedGridMixture
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))

local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) ((j : ℕ) + 1)

theorem allocatedLayerInteger_moderate_jet_blocks
    (hmoderate : basisAxisScale (basis j) i ≤ S.value ^ (layerTailDegree m + 1))
    (a : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    {α O : Type*} [Fintype α] [DecidableEq α]
    (x : LayerSamplerVariables G I n B → Option α → ℤ)
    (rows : O → Finset α) (o : O) :
    (integerJetMatrix (fun d : Slots => MvPolynomial.monomial d.val (1 : ℤ))
      (fun t v => ∑ r, (booleanFeature r t : ℤ) * x v r) rows *ᵥ a) o =
      booleanCoefficient (fun _ => a (constantCoefficientSlot _ _)) (rows o) +
        ∑ b : B ⟨j, Sum.inr i⟩,
          a (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) *
            integerBooleanBlockJet (fun v r => x (.inr ⟨⟨j, Sum.inr i⟩, b, v⟩) r) (rows o) := by
  simp only [integerJetMatrix_apply_coefficients, MvPolynomial.C_mul_monomial, mul_one]
  change booleanCoefficient (fun t => MvPolynomial.eval
      (fun v => ∑ r, (booleanFeature r t : ℤ) * x v r)
      (integerMonomialArrayPolynomial Subtype.val a)) (rows o) = _
  have he (t : Finset α) := allocatedLayerInteger_moderate_eval B U basis hR hσ S j i
    hmoderate a ha (fun v => ∑ r, (booleanFeature r t : ℤ) * x v r)
  simp_rw [he, booleanCoefficient_add, booleanCoefficient_sum, booleanCoefficient_const_mul]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))

local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) ((j : ℕ) + 1)

theorem allocatedPhysicalGridJet_blocks
    (hmoderate : basisAxisScale (basis j) i ≤ S.value ^ (layerTailDegree m + 1))
    (a : Slots → ℤ)
    (ha : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support)
    {α O : Type*} [Fintype α] [DecidableEq α]
    (x : G → IntegerScalarCubeBox α S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
    (rows : O → Finset α) (o : O) :
    (boundedCoefficientJetMatrix (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1) rows *ᵥ a) o =
      booleanCoefficient (fun _ => a (constantCoefficientSlot _ _)) (rows o) +
        ∑ b : B ⟨j, Sum.inr i⟩,
          a (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) *
            integerBooleanBlockJet (fun v r => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ r : ℤ)) (rows o) := by
  let tuple : LayerSamplerVariables G I n B → Option α → ℤ := fun v r =>
    Sum.elim (fun g => (x g r : ℤ)) (fun q => (y q r : ℤ)) v
  have hvert : integerAffineCube (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) =
      (fun t v => ∑ r, (booleanFeature r t : ℤ) * tuple v r) := by
    funext t v
    rw [allocatedPhysicalCube_vertex]
    cases v <;> simp [tuple, integerScalarCubeValue, Fintype.sum_option, booleanFeature, ite_mul]
  change (integerJetMatrix (fun d : Slots => MvPolynomial.monomial d.val (1 : ℤ))
    (integerAffineCube (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y)) rows *ᵥ a) o = _
  rw [hvert]
  exact allocatedLayerInteger_moderate_jet_blocks B U basis hR hσ S j i hmoderate a ha tuple rows o

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))

local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) ((j : ℕ) + 1)

theorem allocatedPhysicalGridJetPMF_blocks
    (hmoderate : basisAxisScale (basis j) i ≤ S.value ^ (layerTailDegree m + 1))
    {α O : Type*} [Fintype α] [DecidableEq α]
    (x : G → IntegerScalarCubeBox α S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
    (rows : O → Finset α) :
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1) rows)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i) =
      (independentProductPMF (allocatedLayerIntegerPMFs B U basis hR hσ S j i)).map
        (fun a o => booleanCoefficient (fun _ => a (constantCoefficientSlot _ _)) (rows o) +
          ∑ b : B ⟨j, Sum.inr i⟩,
            a (principalCoefficientSlot (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ b) *
              integerBooleanBlockJet (fun v r => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ r : ℤ)) (rows o)) := by
  unfold integerMatrixImagePMF
  ext z
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro a
  by_cases ha : independentProductPMF (allocatedLayerIntegerPMFs B U basis hR hσ S j i) a = 0
  · simp only [ha, ite_self]
  · have hs : ∀ d, a d ∈ (allocatedLayerIntegerPMFs B U basis hR hσ S j i d).support := by
      intro d
      change allocatedLayerIntegerPMFs B U basis hR hσ S j i d (a d) ≠ 0
      rw [independentProductPMF_apply] at ha
      exact (Finset.prod_ne_zero_iff.mp ha) d (Finset.mem_univ d)
    have he := funext (fun o => allocatedPhysicalGridJet_blocks B U basis hR hσ S j i
      hmoderate a hs x y rows o)
    rw [he]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))

local notation "Slots" => BoundedCoefficientExponent (LayerSamplerVariables G I n B) ((j : ℕ) + 1)

theorem allocatedPhysicalGridJetPMF_principal
    (hmoderate : basisAxisScale (basis j) i ≤ S.value ^ (layerTailDegree m + 1))
    {α O : Type*} [Fintype α] [DecidableEq α]
    (x : G → IntegerScalarCubeBox α S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) α (allocatedPrincipalSides B U basis S))
    (rows : O → Finset α) :
    integerMatrixImagePMF (boundedCoefficientJetMatrix
      (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x y)
      (allocatedPhysicalCubeDirections B U basis S x y) (j.val + 1) rows)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i) =
      (independentProductPMF (fun r : Option (B ⟨j, Sum.inr i⟩) =>
        allocatedLayerIntegerPMFs B U basis hR hσ S j i
          (principalCoefficientChoice (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ r))).map
        (fun c o => booleanCoefficient (fun _ => c none) (rows o) +
          ∑ b : B ⟨j, Sum.inr i⟩, c (some b) *
            integerBooleanBlockJet (fun v r => (y ⟨⟨j, Sum.inr i⟩, b, v⟩ r : ℤ)) (rows o)) := by
  rw [allocatedPhysicalGridJetPMF_blocks B U basis hR hσ S j i hmoderate x y rows]
  rw [← principalCoefficientMarginal (G := G) (B := B) (layerSamplerDegree I n)
    ⟨j, Sum.inr i⟩ (Nat.zero_lt_succ _) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)]
  rw [PMF.map_comp]
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
variable {α O : Type*} [Fintype α] [DecidableEq α] (rows : O → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "frozen" => allocatedFrozenTupleWeights (α := α) B U basis S
local notation "principalLaw" => independentProductPMF
  (fun r : Option (B (Sigma.mk j (Sum.inr i))) => allocatedLayerIntegerPMFs B U basis hR hσ S j i
    (principalCoefficientChoice (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) r))

noncomputable def allocatedFrozenPrincipalJet
    (c : Option (B ⟨j, Sum.inr i⟩) → ℤ)
    (u : PrincipalAxisTuples (α := α) grid sides) : O → ℤ :=
  fun o => booleanCoefficient (fun _ => c none) (rows o) +
    ∑ b : B ⟨j, Sum.inr i⟩, c (some b) *
      integerBooleanBlockJet (fun v r => (u ⟨⟨⟨j, Sum.inr i⟩, hgrid⟩, b, v⟩ r : ℤ)) (rows o)

theorem allocatedFrozenGrid_marked_principal_mixture
    (x : G → IntegerScalarCubeBox α S.value)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    (frozen).toPMF.bind (fun u =>
      (integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v))
        (j.val + 1) rows) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)).map
          (fun z => (u, z))) =
      (principalLaw).bind (fun c => (frozen).toPMF.map
        (fun u => (u, allocatedFrozenPrincipalJet B U basis S j i hgrid rows c u))) := by
  have hpoint (u : PrincipalAxisTuples (α := α) grid sides) :
      integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v))
        (j.val + 1) rows) (allocatedLayerIntegerPMFs B U basis hR hσ S j i) =
      (principalLaw).map (fun c => allocatedFrozenPrincipalJet B U basis S j i hgrid rows c u) := by
    rw [allocatedPhysicalGridJetPMF_principal B U basis hR hσ S j i hgrid x
      (principalAxisJoin grid u v) rows]
    congr 1
    funext c o
    simp only [allocatedFrozenPrincipalJet, principalAxisJoin, hgrid, ↓reduceDIte]
  simp_rw [hpoint, PMF.map_comp]
  exact PMF.bind_comm _ _ (fun u c =>
    PMF.pure (u, allocatedFrozenPrincipalJet B U basis S j i hgrid rows c u))

theorem allocatedFrozenGrid_separated_principal_mixture
    (x : G → IntegerScalarCubeBox α S.value)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    (frozen).toPMF.bind (fun u =>
      (integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v))
        (j.val + 1) rows) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)).map
          (fun z => (u, z))) =
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientChoice (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none)).bind
        (fun c => (independentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
          allocatedLayerIntegerPMFs B U basis hR hσ S j i
            (principalCoefficientChoice (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ (some b)))).bind
          (fun a => (frozen).toPMF.map (fun u =>
            (u, allocatedFrozenPrincipalJet B U basis S j i hgrid rows
              (fun r => r.elim c a) u)))) := by
  rw [allocatedFrozenGrid_marked_principal_mixture B U basis hR hσ S j i hgrid rows x v,
    independentProductPMF_option, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*)
variable [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
variable {α O : Type*} [Fintype α] [DecidableEq α] (rows : O → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "principalLaw" => independentProductPMF
  (fun r : Option (B (Sigma.mk j (Sum.inr i))) => allocatedLayerIntegerPMFs B U basis hR hσ S j i
    (principalCoefficientChoice (layerSamplerDegree I n) (Sigma.mk j (Sum.inr i)) r))

theorem allocatedGrid_marked_principal_mixture_of_law
    (law : PMF (PrincipalAxisTuples (α := α) grid sides))
    (x : G → IntegerScalarCubeBox α S.value)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    law.bind (fun u =>
      (integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v))
        (j.val + 1) rows) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)).map
          (fun z => (u, z))) =
      (principalLaw).bind (fun c => law.map
        (fun u => (u, allocatedFrozenPrincipalJet B U basis S j i hgrid rows c u))) := by
  let _ : ∀ index, DecidableEq (I index) := inferInstance
  let _ : ∀ axis, DecidableEq (B axis) := inferInstance
  have hpoint (u : PrincipalAxisTuples (α := α) grid sides) :
      integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v))
        (j.val + 1) rows) (allocatedLayerIntegerPMFs B U basis hR hσ S j i) =
      (principalLaw).map (fun c => allocatedFrozenPrincipalJet B U basis S j i hgrid rows c u) := by
    rw [allocatedPhysicalGridJetPMF_principal B U basis hR hσ S j i hgrid x
      (principalAxisJoin grid u v) rows]
    congr 1
    funext c o
    simp only [allocatedFrozenPrincipalJet, principalAxisJoin, hgrid, ↓reduceDIte]
  simp_rw [hpoint, PMF.map_comp]
  exact PMF.bind_comm _ _ (fun u c =>
    PMF.pure (u, allocatedFrozenPrincipalJet B U basis S j i hgrid rows c u))

theorem allocatedGrid_separated_principal_mixture_of_law
    (law : PMF (PrincipalAxisTuples (α := α) grid sides))
    (x : G → IntegerScalarCubeBox α S.value)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    law.bind (fun u =>
      (integerMatrixImagePMF (boundedCoefficientJetMatrix
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x (principalAxisJoin grid u v))
        (allocatedPhysicalCubeDirections B U basis S x (principalAxisJoin grid u v))
        (j.val + 1) rows) (allocatedLayerIntegerPMFs B U basis hR hσ S j i)).map
          (fun z => (u, z))) =
      (allocatedLayerIntegerPMFs B U basis hR hσ S j i
        (principalCoefficientChoice (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ none)).bind
        (fun c => (independentProductPMF (fun b : B ⟨j, Sum.inr i⟩ =>
          allocatedLayerIntegerPMFs B U basis hR hσ S j i
            (principalCoefficientChoice (layerSamplerDegree I n) ⟨j, Sum.inr i⟩ (some b)))).bind
          (fun a => law.map (fun u =>
            (u, allocatedFrozenPrincipalJet B U basis S j i hgrid rows
              (fun r => r.elim c a) u)))) := by
  rw [allocatedGrid_marked_principal_mixture_of_law B U basis hR hσ S j i hgrid rows law x v,
    independentProductPMF_option, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PositiveDegreeCyclicDifference
noncomputable section
namespace OAI

section

namespace Erdos3.NativeIntegerExpansion

attribute [local instance] NativeIntegerExpansion.lie NativeIntegerExpansion.algebra
  NativeIntegerExpansion.topology NativeIntegerExpansion.topologicalAdd
  NativeIntegerExpansion.continuousSMul NativeIntegerExpansion.hausdorff

noncomputable def raiseStep {σ : Type*} {w : σ → ℕ} {s t : ℕ} {p : ℝ}
    {f : (σ → ℤ) → ℂ} (E : NativeIntegerExpansion w s p f) (hst : s ≤ t) (hp : 0 ≤ p) :
    NativeIntegerExpansion w t (raisedNiltestBudget p) f :=
  { E with
    count_bound := E.count_bound.trans (Real.exp_le_exp.mpr (le_raisedNiltestBudget p))
    model := fun i => (E.model i).raiseStep hst
    test := fun i => (E.test i).raiseStep hst
    complexity := fun i => (E.test i).raiseStep_complexity hst hp (E.complexity i)
    cost := E.cost.trans (Real.exp_le_exp.mpr (le_raisedNiltestBudget p))
    eval := fun x => by
      simpa only [RationalFilteredNilmanifold.Niltest.raiseStep_eval] using E.eval x }

end Erdos3.NativeIntegerExpansion

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem exists_smoothedSecondDifference_expansion_degree (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      ∀ (N : ℕ) (δ : ℝ≥0), 0 < δ → (δ : ℝ)⁻¹ ≤ Real.exp e →
      ∀ (u v : (Fin 2 → ℤ) → ℂ) (k : ℤ),
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s p (integerSecondDifference u v k)) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s p (integerSecondDifference u v (k - N))) →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s ((p + e + C) ^ C)
        (smoothedSecondDifference N δ u v k)) := by
  obtain ⟨A, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  let R := X + (X + 6) ^ 2 + 7
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((R + Polynomial.C A) ^ A + R + 2)
  refine ⟨C, hC, ?_⟩
  intro p e hp he N δ hδ hinv u v k ⟨E0⟩ ⟨E1⟩
  let r := p + e + (p + e + 6) ^ 2 + 7
  let t := (r + A) ^ A + r
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hpr : p ≤ r := by dsimp [r]; nlinarith [sq_nonneg (p + e + 6)]
  have her : raisedNiltestBudget (e + 4) ≤ r := by
    have hsq : (e + 6) ^ 2 ≤ (p + e + 6) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    dsimp [raisedNiltestBudget, r]
    nlinarith
  have hrt : r ≤ t := le_add_of_nonneg_left (by positivity)
  have hmt : (r + A) ^ A ≤ t := le_add_of_nonneg_right hr
  have htC : t + 2 ≤ (p + e + C) ^ C := by
    simpa [X, R, r, t, Polynomial.eval₂_pow] using hbudget (p + e) (by linarith)
  obtain ⟨EC⟩ := exists_fixed_shift_smoothCyclicCarry_expansion N δ hδ he hinv k
  obtain ⟨EM0⟩ := hmul hr ((EC.raiseStep hs (by linarith)).mono her) (E0.mono hpr)
  obtain ⟨EM1⟩ := hmul hr ((EC.raiseStep hs (by linarith)).mono her) (E1.mono hpr)
  let w (x : Fin 2 → ℤ) := (smoothCyclicCarry N δ ![k, x 1] : ℂ)
  let fs : Fin 3 → (Fin 2 → ℤ) → ℂ := ![integerSecondDifference u v k,
    (fun x => w x * integerSecondDifference u v (k - N) x),
    (fun x => w x * integerSecondDifference u v k x)]
  have Efs (j : Fin 3) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s t (fs j)) := by
    fin_cases j
    · exact ⟨E0.mono (hpr.trans hrt)⟩
    · exact ⟨EM1.mono hmt⟩
    · exact ⟨EM0.mono hmt⟩
  let cs : Fin 3 → ℂ := ![1, 1, -1]
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have E := (NativeIntegerExpansion.weightedSum (fun j => Classical.choice (Efs j)) cs
    (by norm_num : (0 : ℝ) ≤ 2) (by simpa using hthree)
    (by convert hthree using 1; norm_num [cs, Fin.sum_univ_succ])).mono htC
  have heq : (fun x => ∑ j, cs j * fs j x) = smoothedSecondDifference N δ u v k := by
    funext x
    simp [cs, fs, w, Fin.sum_univ_succ, smoothedSecondDifference]
    ring
  exact ⟨heq ▸ E⟩

theorem exists_cyclicSecondDifference_approximation_degree (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p e : ℝ}, 0 ≤ p → 0 ≤ e →
      ∀ {N : ℕ} [NeZero N], Real.exp (e + 16) ≤ (N : ℝ) →
      ∀ (u v : (Fin 2 → ℤ) → ℂ), (∀ x, ‖u x‖ ≤ 1) → (∀ x, ‖v x‖ ≤ 1) →
      (∀ k : ℤ, Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s p
        (integerSecondDifference u v k))) →
      ∀ k : ZMod N, ∃ K : (Fin 2 → ℤ) → ℂ,
        Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) s ((p + e + C) ^ C) K) ∧
        ∀ h : ℤ, (𝔼 n : ZMod N,
          ‖cyclicSecondDifference u v k h n - K ![h, (n.val : ℤ)]‖) ≤ Real.exp (-e) := by
  obtain ⟨A, _, hexpand⟩ := exists_smoothedSecondDifference_expansion_degree s hs
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + 16 + Polynomial.C A) ^ A)
  refine ⟨C, hC, ?_⟩
  intro p e hp he N _ hN u v hu hv hmodel k
  let δ : ℝ≥0 := ⟨Real.exp (-(e + 16)), (Real.exp_pos _).le⟩
  have hδ : 0 < δ := Real.exp_pos _
  have hinv : (δ : ℝ)⁻¹ ≤ Real.exp (e + 16) := by
    change (Real.exp (-(e + 16)))⁻¹ ≤ Real.exp (e + 16)
    rw [← Real.exp_neg, neg_neg]
  have hbudget' : (p + (e + 16) + A) ^ A ≤ (p + e + C) ^ C := by
    have hb := hbudget (p + e) (by linarith)
    simpa [X, Polynomial.eval₂_pow, add_assoc] using hb
  obtain ⟨E⟩ := hexpand hp (by linarith : 0 ≤ e + 16) N δ hδ hinv u v k.val
    (hmodel k.val) (hmodel ((k.val : ℤ) - N))
  refine ⟨smoothedSecondDifference N δ u v k.val, ⟨E.mono hbudget'⟩, ?_⟩
  intro h
  apply (smoothedSecondDifference_mean_error δ hδ u v hu hv k h).trans
  have hNinv : 1 / (N : ℝ) ≤ Real.exp (-(e + 16)) := by
    have hh := one_div_le_one_div_of_le (Real.exp_pos (e + 16)) hN
    simpa only [one_div, ← Real.exp_neg] using hh
  have htwo : 2 / (N : ℝ) ≤ 2 * Real.exp (-(e + 16)) := by
    calc
      _ = 2 * (1 / (N : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hNinv (by norm_num)
  calc
    12 * (δ : ℝ) + 2 / N ≤ 14 * Real.exp (-(e + 16)) := by
      change 12 * Real.exp (-(e + 16)) + 2 / (N : ℝ) ≤ 14 * Real.exp (-(e + 16))
      linarith only [htwo]
    _ ≤ Real.exp 16 * Real.exp (-(e + 16)) := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (16 : ℝ)]) (Real.exp_nonneg _)
    _ = Real.exp (-e) := by rw [← Real.exp_add]; congr 1; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.CeilGridScaleRatio
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ) (j : Fin m) (i : Fin (n j))
variable (hactive : S.value ^ (j.val + 1) < basisAxisScale (basis j) i)

local notation "csource" => allocatedPrincipalNormalizedSource B U basis hR S j i hactive
local notation "gamma" => principalProfileSize (R j) (Finset.card (layerIntegerPrincipalSlots (G := G) B j i))

noncomputable def allocatedPrincipalGridScale : ℕ :=
  ⌈gamma * (basisAxisScale (basis j) i : ℝ)⌉₊

include hR hactive

theorem allocatedPrincipal_support_scale_one_le :
    1 ≤ gamma * (basisAxisScale (basis j) i : ℝ) := by
  have hw := integerAxisPrincipal_width (Nat.zero_lt_succ j.val) S.positive
    (principalProfileSize_pos (hR j) _) (S.gap j i hactive)
  have hL : (1 : ℝ) ≤ S.value := by exact_mod_cast S.positive
  have hpow : (1 : ℝ) ≤ (S.value : ℝ) ^ (j.val + 1) := one_le_pow₀ hL
  have hp : (1 : ℝ) ≤ probabilityProfileLipschitz := probabilityProfileLipschitz_one_le
  have hw' : 8 * (probabilityProfileLipschitz : ℝ) * (S.value : ℝ) ^ (j.val + 1) ≤
      gamma / 2 * (basisAxisScale (basis j) i : ℝ) := by
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (S.value : ℝ) ^ (j.val + 1))).mp
    simpa only [mul_div_assoc] using hw
  nlinarith

theorem allocatedPrincipalGridScale_bounds :
    gamma * (basisAxisScale (basis j) i : ℝ) ≤ (allocatedPrincipalGridScale (G := G) B U basis (R := R) j i : ℝ) ∧
    (allocatedPrincipalGridScale (G := G) B U basis (R := R) j i : ℝ) ≤ 2 * gamma * basisAxisScale (basis j) i := by
  have h := allocatedPrincipal_support_scale_one_le B U basis hR S j i hactive
  refine ⟨Nat.le_ceil _, ?_⟩
  have hu := Nat.ceil_lt_add_one (show 0 ≤ gamma * (basisAxisScale (basis j) i : ℝ) by linarith)
  change (⌈gamma * (basisAxisScale (basis j) i : ℝ)⌉₊ : ℝ) ≤ _
  linarith

theorem allocatedPrincipalGridScale_pos :
    0 < allocatedPrincipalGridScale (G := G) B U basis (R := R) j i := by
  have h := allocatedPrincipal_support_scale_one_le B U basis hR S j i hactive
  have hl := (allocatedPrincipalGridScale_bounds B U basis hR S j i hactive).1
  have hp : (0 : ℝ) < allocatedPrincipalGridScale (G := G) B U basis (R := R) j i := by linarith
  exact_mod_cast hp

theorem allocatedPrincipalGridScale_ratio {H : ℝ} {M : ℕ} (hH : 0 ≤ H)
    (hM : (M : ℝ) ≤ H * allocatedPrincipalGridScale (G := G) B U basis (R := R) j i) :
    (M : ℝ) / (((csource).length : ℝ) * (S.value : ℝ) ^ (j.val + 1)) ≤ H := by
  have hlen : (0 : ℝ) < (csource).length := Nat.cast_pos.mpr (csource).length_pos
  have hS : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  apply (div_le_iff₀ (by positivity)).mpr
  exact hM.trans (mul_le_mul_of_nonneg_left
    ((allocatedPrincipalGridScale_bounds B U basis hR S j i hactive).2.trans
      (allocatedPrincipalNormalizedSource_scale_bounds B U basis hR S j i hactive).1) hH)

theorem allocatedPrincipalGridScale_cardinality
    (hgrid : allocatedGridAxis (I := I) U basis S.value ⟨j, Sum.inr i⟩)
    (hgamma : gamma ≤ S.value)
    {H : ℝ} {M : ℕ} (hH : 0 ≤ H)
    (hM : (M : ℝ) ≤ H * allocatedPrincipalGridScale (G := G) B U basis (R := R) j i) (d : ℕ) :
    (M : ℝ) ^ d ≤ (2 * H) ^ d * (S.value : ℝ) ^ ((layerTailDegree m + 2) * d) := by
  have hgamma0 : 0 ≤ gamma := (principalProfileSize_pos (hR j) _).le
  change basisAxisScale (basis j) i ≤ S.value ^ (layerTailDegree m + 1) at hgrid
  have hK : (basisAxisScale (basis j) i : ℝ) ≤ (S.value : ℝ) ^ (layerTailDegree m + 1) := by
    exact_mod_cast hgrid
  have hbase : (M : ℝ) ≤ 2 * H * (S.value : ℝ) ^ (layerTailDegree m + 2) := by
    calc
      (M : ℝ) ≤ H * (2 * gamma * basisAxisScale (basis j) i) :=
        hM.trans (mul_le_mul_of_nonneg_left
          (allocatedPrincipalGridScale_bounds B U basis hR S j i hactive).2 hH)
      _ ≤ H * (2 * (S.value : ℝ) * (S.value : ℝ) ^ (layerTailDegree m + 1)) := by
        gcongr
      _ = _ := by rw [pow_succ]; ring
  calc
    (M : ℝ) ^ d ≤ (2 * H * (S.value : ℝ) ^ (layerTailDegree m + 2)) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hbase d
    _ = _ := by rw [mul_pow, ← pow_mul]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem ceilGridScale_ratio_bounds (K : ℕ) (hK : 0 < K) {γ : ℝ} (hγ : 0 < γ) :
    0 < ⌈γ * (K : ℝ)⌉₊ ∧
    γ ≤ (⌈γ * (K : ℝ)⌉₊ : ℝ) / K ∧
    (⌈γ * (K : ℝ)⌉₊ : ℝ) / K ≤ γ + 1 ∧
    (K : ℝ) / ⌈γ * (K : ℝ)⌉₊ ≤ γ⁻¹ := by
  have hKr : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK1 : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hN : 0 < ⌈γ * (K : ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hγ hKr)
  have hNr : (0 : ℝ) < ⌈γ * (K : ℝ)⌉₊ := Nat.cast_pos.mpr hN
  have hlow := Nat.le_ceil (γ * (K : ℝ))
  have hu := Nat.ceil_lt_add_one (mul_nonneg hγ.le hKr.le)
  refine ⟨hN, (le_div_iff₀ hKr).mpr hlow, (div_le_iff₀ hKr).mpr ?_, ?_⟩
  · nlinarith only [hu, hK1]
  · apply (div_le_iff₀ hNr).mpr
    calc
      (K : ℝ) = γ⁻¹ * (γ * (K : ℝ)) := by rw [← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
      _ ≤ γ⁻¹ * ⌈γ * (K : ℝ)⌉₊ := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hγ.le)

theorem ceilGridScale_mass_bound (K d : ℕ) (hK : 0 < K) {γ μ C : ℝ}
    (hγ : 0 < γ) (hμ : 0 ≤ μ) (_hC : 0 ≤ C)
    (hcap : (K : ℝ) ^ d * μ ≤ C) :
    (⌈γ * (K : ℝ)⌉₊ : ℝ) ^ d * μ ≤ (γ + 1) ^ d * C := by
  obtain ⟨_, _, hratio, _⟩ := ceilGridScale_ratio_bounds K hK hγ
  have hK0 : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK).ne'
  have hr : ((⌈γ * (K : ℝ)⌉₊ : ℝ) / K) * K = ⌈γ * (K : ℝ)⌉₊ := div_mul_cancel₀ _ hK0
  calc
    _ = ((⌈γ * (K : ℝ)⌉₊ : ℝ) / K) ^ d * ((K : ℝ) ^ d * μ) := by
      rw [← mul_assoc, ← mul_pow, hr]
    _ ≤ (γ + 1) ^ d * C := mul_le_mul
      (pow_le_pow_left₀ (by positivity) hratio d) hcap (by positivity) (by positivity)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NativeIntegerThirds
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

noncomputable def thirdsPolynomial {σ : Type*} (r : σ → ℤ) (i : σ) : MvPolynomial σ ℚ :=
  MvPolynomial.C (1 / 3 : ℚ) * (MvPolynomial.X i - MvPolynomial.C (r i : ℚ))

theorem thirdsPolynomial_support {σ : Type*} (r : σ → ℤ) (i : σ) :
    thirdsPolynomial r i ∈ weightedSupportLE (fun _ : σ => 1) 1 := by
  have hx : (MvPolynomial.X i : MvPolynomial σ ℚ) ∈ weightedSupportLE (fun _ : σ => 1) 1 := by
    simpa only [MvPolynomial.X, Finsupp.weight_single, smul_eq_mul, mul_one] using
      weightedSupportLE_monomial (fun _ : σ => 1) (Finsupp.single i 1) (1 : ℚ)
  simpa only [thirdsPolynomial, zero_add] using
    weightedSupportLE_mul (weightedSupportLE_C (fun _ : σ => 1) 0 (1 / 3 : ℚ))
      (Submodule.sub_mem _ hx (weightedSupportLE_C _ 1 (r i : ℚ)))

theorem thirdsPolynomial_eval {σ : Type*} (r x : σ → ℤ)
    (hr : ∀ i, x i % 3 = r i) (i : σ) :
    MvPolynomial.aeval (R := ℚ) (fun j => (x j : ℚ)) (thirdsPolynomial r i) =
      ((x i / 3 : ℤ) : ℚ) := by
  have hi : x i = 3 * (x i / 3) + r i := by
    have h := hr i
    omega
  have hiq : (x i : ℚ) = 3 * ((x i / 3 : ℤ) : ℚ) + (r i : ℚ) := by exact_mod_cast hi
  simp only [thirdsPolynomial, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  change (1 / 3 : ℚ) * ((x i : ℚ) - (r i : ℚ)) = ((x i / 3 : ℤ) : ℚ)
  linarith

noncomputable def pairThirdIndicator (r : Fin 2 → ZMod 3) (x : Fin 2 → ℤ) : ℂ :=
  if (fun i => (x i : ZMod 3)) = r then 1 else 0

theorem pairThirdIndicator_product (r : Fin 2 → ZMod 3) (x : Fin 2 → ℤ) :
    pairThirdIndicator r x =
      (if (x 0 : ZMod 3) = r 0 then 1 else 0) *
        (if (x 1 : ZMod 3) = r 1 then 1 else 0) := by
  classical
  have heq : (fun i => (x i : ZMod 3)) = r ↔ (x 0 : ZMod 3) = r 0 ∧ (x 1 : ZMod 3) = r 1 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i <;> assumption
  unfold pairThirdIndicator
  simp only [heq]
  split_ifs <;> simp_all

theorem exists_pairThirdIndicator_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ r : Fin 2 → ZMod 3,
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 2 (C : ℝ) (pairThirdIndicator r)) := by
  obtain ⟨A, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  refine ⟨(43 + A) ^ A + 2, by omega, ?_⟩
  intro r
  have hthree : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  obtain ⟨E0⟩ := exists_coordinate_residue_expansion (σ := Fin 2) 0 (r 0)
    (by norm_num : (0 : ℝ) ≤ 2) hthree
  obtain ⟨E1⟩ := exists_coordinate_residue_expansion (σ := Fin 2) 1 (r 1)
    (by norm_num : (0 : ℝ) ≤ 2) hthree
  have hraise : raisedNiltestBudget ((2 : ℝ) + 2) = 43 := by norm_num [raisedNiltestBudget]
  have F0 : NativeIntegerExpansion (fun _ : Fin 2 => 1) 2 43
      (fun x => if (x 0 : ZMod 3) = r 0 then 1 else 0) := by
    simpa only [hraise] using E0.raiseStep (by decide : 1 ≤ 2) (by norm_num)
  have F1 : NativeIntegerExpansion (fun _ : Fin 2 => 1) 2 43
      (fun x => if (x 1 : ZMod 3) = r 1 then 1 else 0) := by
    simpa only [hraise] using E1.raiseStep (by decide : 1 ≤ 2) (by norm_num)
  obtain ⟨F⟩ := hmul (by norm_num : (0 : ℝ) ≤ 43) F0 F1
  have hb : (43 + (A : ℝ)) ^ A ≤ (((43 + A) ^ A + 2 : ℕ) : ℝ) := by
    push_cast
    norm_num
  have heq : (fun x => (if (x 0 : ZMod 3) = r 0 then (1 : ℂ) else 0) *
      (if (x 1 : ZMod 3) = r 1 then 1 else 0)) = pairThirdIndicator r := by
    funext x
    exact (pairThirdIndicator_product r x).symm
  rw [heq] at F
  exact ⟨F.mono hb⟩

theorem card_pairThird_le_exp : (Fintype.card (Fin 2 → ZMod 3) : ℝ) ≤ Real.exp 9 := by
  norm_num only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_ofNat]
  linarith [Real.add_one_le_exp (9 : ℝ)]

theorem NativeIntegerExpansion.exists_thirds_expansion :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} {f : (Fin 2 → ℤ) → ℂ}, 0 ≤ p →
      NativeIntegerExpansion (fun _ : Fin 2 => 1) 2 p f →
      Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 2 ((p + C) ^ C)
        (fun x => f (fun i => x i / 3))) := by
  obtain ⟨A, _, hresidue⟩ := exists_pairThirdIndicator_expansion
  obtain ⟨B, _, hmul⟩ := NativeIntegerExpansion.exists_mul_budget
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget
    ((X + Polynomial.C A + 2 + Polynomial.C B) ^ B + 9)
  refine ⟨C, hC, ?_⟩
  intro p f hp E
  classical
  let t : ℝ := p + A + 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hpt : p ≤ t := by dsimp [t]; have := Nat.cast_nonneg (α := ℝ) A; linarith
  have hAt : (A : ℝ) ≤ t := by dsimp [t]; linarith
  let P (r : Fin 2 → ZMod 3) := thirdsPolynomial (fun i => ((r i).val : ℤ))
  have hP (r : Fin 2 → ZMod 3) (i : Fin 2) :
      P r i ∈ weightedSupportLE (fun _ : Fin 2 => 1) 1 := thirdsPolynomial_support _ i
  let F (r : Fin 2 → ZMod 3) := E.substitutedValue (P r) (hP r)
  have hF (r : Fin 2 → ZMod 3) : Nonempty (NativeIntegerExpansion (fun _ : Fin 2 => 1) 2
      ((t + B) ^ B) (fun x => pairThirdIndicator r x * F r x)) :=
    hmul ht ((Classical.choice (hresidue r)).mono hAt)
      ((E.substituteExpansion (P r) (hP r)).mono hpt)
  have hcost : (∑ _ : Fin 2 → ZMod 3, ‖(1 : ℂ)‖) ≤ Real.exp 9 := by
    simpa using card_pairThird_le_exp
  let S := NativeIntegerExpansion.weightedSum (fun r => Classical.choice (hF r)) (fun _ => 1)
    (by norm_num : (0 : ℝ) ≤ 9) card_pairThird_le_exp hcost
  have heq : (fun x => ∑ r : Fin 2 → ZMod 3, (1 : ℂ) * (pairThirdIndicator r x * F r x)) =
      (fun x => f (fun i => x i / 3)) := by
    funext x
    let r : Fin 2 → ZMod 3 := fun i => (x i : ZMod 3)
    rw [Finset.sum_eq_single r]
    · simp only [pairThirdIndicator, r, ite_true, one_mul]
      apply E.substitutedValue_eq (P r) (hP r) x (fun i => x i / 3)
      exact thirdsPolynomial_eval _ x (fun i => (ZMod.val_intCast (x i)).symm)
    · intro a _ ha
      have hne : (fun i => (x i : ZMod 3)) ≠ a := fun h => ha h.symm
      simp only [pairThirdIndicator, hne, ite_false, zero_mul, mul_zero]
    · simp
  have hb : (t + B) ^ B + 9 ≤ (p + C) ^ C := by
    simpa [t, X, Polynomial.eval₂_pow] using hbudget p hp
  rw [heq] at S
  exact ⟨S.mono hb⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ShiftedResidueSiteComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem refinedResidue_shifted_site_error {D I J N : Type*}
    [Fintype D] [Fintype I] [DecidableEq I] [Fintype J] [Fintype N]
    (A : Matrix (Unit ⊕ I) (Unit ⊕ I) ℤ) (B : Matrix (Unit ⊕ I) J ℤ)
    (C R : D → Matrix (Unit ⊕ I) N ℤ)
    (m : ℕ) [NeZero m]
    (hp : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤ pivotFullImage A B)
    (q : D → ℕ) (hq : ∀ d, 0 < q d) (residue : D → N → ℤ)
    (hresidue : ∀ d j, |(residue d j : ℝ)| ≤ q d)
    (hCR : ∀ d, integerResidueMatrix (C d) (q d * m) = integerResidueMatrix (R d) (q d * m))
    (f : D → ((Unit ⊕ I) → ℝ) → ℝ) {K : ℝ≥0} (hf : ∀ d, LipschitzWith K (f d))
    (H : D → ℝ) (hH : ∀ d, 0 < H d)
    (mass : D → ((Unit ⊕ I) → ℤ) → ℝ)
    {G cap E δ b r : ℝ} (hG : 0 ≤ G) (hcap0 : 0 ≤ cap) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hb : 0 < b) (hr : 0 < r)
    (hi : ∀ d, ((pivotFullImage A (Matrix.fromCols B (R d))).toAddSubgroup.index : ℝ) ≤ G)
    (hcap : ∀ d v, |f d v| ≤ cap)
    (hmass : ∀ d v, |mass d v -
      maskedIntegerImageDensity A (Matrix.fromCols B (C d)) (fun _ => H d) (f d) v| ≤ E)
    (hmove : ∀ d i, (∑ j, |((C d i j - R d i j : ℤ) : ℝ)|) ≤ δ * H d)
    (v : D → (Unit ⊕ I) → ℤ)
    (hv : ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ b) :
    let shift := fun d => residueMatrixShift (C d) (R d) (q d) (residue d)
    let E' := E + G * K * δ
    ‖((∏ d, mass d (v d - shift d) : ℝ) : ℂ) -
      ∏ d, spatialSiteApprox A (Matrix.fromCols B (R d)) m (f d) (H d) b r (v d)‖ ≤
      Fintype.card D * (E' + 4 * G * K * r) * (1 + G * cap + E') ^ Fintype.card D := by
  intro shift E'
  have hpfull (d) : integerScalarLattice (Unit ⊕ I) (m : ℤ) ≤
      pivotFullImage A (Matrix.fromCols B (R d)) := by
    rw [pivotFullImage_split]
    exact hp.trans le_sup_left
  have hshift (d) : shift d ∈ integerScalarLattice (Unit ⊕ I) (m : ℤ) :=
    (residueMatrixShift_spec (C d) (R d) (q d) m (hq d) (hCR d) (residue d)).2
  have hnorm (d) : ‖fun i => ((-shift d) i : ℝ) / H d‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg hδ).mpr
    intro i
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hH d)]
    rw [Pi.neg_apply, Int.cast_neg, abs_neg, div_le_iff₀ (hH d)]
    exact (residueMatrixShift_bound (C d) (R d) (q d) m (hq d) (hCR d)
      (residue d) (hresidue d) i).trans (hmove d i)
  have hmass' (d) (w : (Unit ⊕ I) → ℤ) :
      |mass d (w - shift d) -
        maskedIntegerImageDensity A (Matrix.fromCols B (R d)) (fun _ => H d) (f d) w| ≤ E' := by
    have hmod : integerResidueMatrix (C d) m = integerResidueMatrix (R d) m :=
      integerResidueMatrix_reduce (C d) (R d) (Nat.dvd_mul_left m (q d)) (hCR d)
    have h := shiftedMass_residueMask_error A B (C d) (R d) m hp hmod
      (fun _ => H d) (f d) (hf d) (-shift d)
      ((integerScalarLattice (Unit ⊕ I) (m : ℤ)).neg_mem (hshift d)) (hi d) (mass d) (hmass d) w
    calc
      _ ≤ E + G * K * ‖fun i => ((-shift d) i : ℝ) / H d‖ := by
        simpa only [sub_eq_add_neg] using h
      _ ≤ E' := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hnorm d)
        (mul_nonneg hG K.coe_nonneg))
  have hE' : 0 ≤ E' := by dsimp only [E']; positivity
  exact vectorSpatialSiteApprox_error A (fun d => Matrix.fromCols B (R d)) m hpfull f hf H
    (fun d w => mass d (w - shift d)) hG hcap0 hE' hb hr hi hcap hmass' v hv

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.DenseSliceGridScale
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem dense_slice_product_ratio {n : ℕ} {δ S C M V : ℝ} (H : Fin n → ℝ)
    (hδ : 0 < δ) (hS : 0 < S) (hC : 0 < C) (hM : 0 ≤ M)
    (hH : ∀ j, δ * S ≤ H j)
    (hbase : M / (C * S ^ n) ≤ V) :
    M / (C * ∏ j, H j) ≤ V / δ ^ n := by
  have hp : δ ^ n * S ^ n ≤ ∏ j, H j := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow] using
      Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin n => δ * S) (g := H)
        (fun _ _ => (mul_pos hδ hS).le) (fun j _ => hH j)
  have hd : 0 < δ ^ n * (C * S ^ n) := by positivity
  have hden : δ ^ n * (C * S ^ n) ≤ C * ∏ j, H j := by
    simpa only [mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hp hC.le
  calc
    M / (C * ∏ j, H j) ≤ M / (δ ^ n * (C * S ^ n)) :=
      div_le_div_of_nonneg_left hM hd hden
    _ = (M / (C * S ^ n)) / δ ^ n := by ring
    _ ≤ V / δ ^ n := div_le_div_of_nonneg_right hbase (pow_pos hδ _).le

theorem dense_slice_grid_cardinality {M C S δ : ℝ} (d t : ℕ)
    (hδ : 0 < δ) (hbase : M ^ d ≤ C ^ d * S ^ t) :
    M ^ d ≤ (C ^ d / δ ^ t) * (δ * S) ^ t := by
  calc
    M ^ d ≤ C ^ d * S ^ t := hbase
    _ = _ := by rw [mul_pow]; field_simp

end Erdos3

end

end OAI
end

