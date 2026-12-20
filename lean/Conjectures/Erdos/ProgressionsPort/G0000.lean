import Mathlib

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Model
noncomputable section
namespace OAI

namespace Erdos3

def HasAP (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A

def APFree (A : Set ℕ) (k : ℕ) : Prop := ¬ HasAP A k

noncomputable def extremalNumber (k N : ℕ) : ℕ := by
  classical
  exact (((Finset.Icc 1 N).powerset).filter fun S : Finset ℕ ↦ APFree (S : Set ℕ) k).sup
    Finset.card

end Erdos3

open scoped BigOperators

namespace Erdos3

noncomputable def reciprocalTerm (A : Set ℕ) (n : ℕ) : ℝ := by
  classical
  exact if n ∈ A then (n : ℝ)⁻¹ else 0

end Erdos3

namespace Erdos3

def QuantitativeDensityBound (k : ℕ) : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    ∀ N : ℕ, 3 ≤ N →
      (extremalNumber k N : ℝ) ≤
        C * N * Real.exp (-c * (Real.log (Real.log N)) ^ (1 + η))

def QuantitativeDensityTheorem : Prop :=
  ∀ k : ℕ, 3 ≤ k → QuantitativeDensityBound k

def ReciprocalProgressionTheorem : Prop :=
  ∀ A : Set ℕ, ¬ Summable (reciprocalTerm A) → ∀ k : ℕ, HasAP A k

end Erdos3

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RectangularLatticeCells
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

noncomputable def latticeSample (a S x : ℝ) : ℝ := (⌊a + S * x⌋ - a) / S

def latticeSamplingCell (a S : ℝ) (k : ℤ) : Set ℝ :=
  Set.Ico (((k : ℝ) - a) / S) (((k : ℝ) + 1 - a) / S)

theorem latticeSamplingCell_measurable (a S : ℝ) (k : ℤ) :
    MeasurableSet (latticeSamplingCell a S k) := measurableSet_Ico

theorem latticeSamplingCell_iff {a S x : ℝ} (hS : 0 < S) (k : ℤ) :
    x ∈ latticeSamplingCell a S k ↔ ⌊a + S * x⌋ = k := by
  rw [Int.floor_eq_iff]
  change (((k : ℝ) - a) / S ≤ x ∧ x < ((k : ℝ) + 1 - a) / S) ↔ _
  rw [div_le_iff₀ hS, lt_div_iff₀ hS]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> nlinarith

theorem latticeSamplingCell_volume {a S : ℝ} (hS : 0 < S) (k : ℤ) :
    volume.real (latticeSamplingCell a S k) = 1 / S := by
  rw [measureReal_def, latticeSamplingCell, Real.volume_Ico]
  have he : (((k : ℝ) + 1 - a) / S - ((k : ℝ) - a) / S) = 1 / S := by ring
  rw [he, ENNReal.toReal_ofReal (div_nonneg zero_le_one hS.le)]

theorem latticeSample_error {a S : ℝ} (hS : 0 < S) (x : ℝ) :
    |latticeSample a S x - x| ≤ 1 / S := by
  have hlo := Int.floor_le (a + S * x)
  have hhi := Int.lt_floor_add_one (a + S * x)
  have he : latticeSample a S x - x =
      (((⌊a + S * x⌋ : ℤ) : ℝ) - (a + S * x)) / S := by
    unfold latticeSample
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hS]
  apply div_le_div_of_nonneg_right _ hS.le
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem latticeSample_measurable (a S : ℝ) : Measurable (latticeSample a S) := by
  unfold latticeSample
  fun_prop

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def finiteLatticeHistogram (s : Finset ℤ) (w : ℤ → ℝ) (a S x : ℝ) : ℝ :=
  ∑ k ∈ s, (latticeSamplingCell a S k).indicator (fun _ => w k) x

theorem latticeSamplingCell_indicator_integrable (a S : ℝ) (k : ℤ) (v : ℝ) :
    Integrable ((latticeSamplingCell a S k).indicator (fun _ => v)) := by
  apply (integrable_indicator_iff (latticeSamplingCell_measurable a S k)).mpr
  exact integrableOn_const (by simp [latticeSamplingCell, Real.volume_Ico])

theorem finiteLatticeHistogram_integrable (s : Finset ℤ) (w : ℤ → ℝ) (a S : ℝ) :
    Integrable (finiteLatticeHistogram s w a S) := by
  apply integrable_finsetSum
  intro k _
  exact latticeSamplingCell_indicator_integrable a S k (w k)

theorem finiteLatticeHistogram_integral (s : Finset ℤ) (w : ℤ → ℝ) (a : ℝ)
    {S : ℝ} (hS : 0 < S) :
    (∫ x, finiteLatticeHistogram s w a S x) = (∑ k ∈ s, w k) / S := by
  unfold finiteLatticeHistogram
  rw [integral_finsetSum]
  · simp only [integral_indicator_const _ (latticeSamplingCell_measurable a S _),
      latticeSamplingCell_volume hS, smul_eq_mul, one_div]
    rw [← Finset.mul_sum]
    ring
  · intro k _
    exact latticeSamplingCell_indicator_integrable a S k (w k)

theorem finiteLatticeHistogram_eq_floor (s : Finset ℤ) (w : ℤ → ℝ)
    (hw : ∀ k, k ∉ s → w k = 0) (a : ℝ) {S : ℝ} (hS : 0 < S) (x : ℝ) :
    finiteLatticeHistogram s w a S x = w ⌊a + S * x⌋ := by
  classical
  unfold finiteLatticeHistogram
  rw [Finset.sum_eq_single ⌊a + S * x⌋]
  · exact Set.indicator_of_mem ((latticeSamplingCell_iff hS _).mpr rfl) _
  · intro k _ hne
    apply Set.indicator_of_notMem
    intro hk
    exact hne ((latticeSamplingCell_iff hS k).mp hk).symm
  · intro hn
    rw [hw _ hn]
    simp

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {J : Type*} [Fintype J]

noncomputable def rectangularLatticePoint (a S : J → ℝ) (k : J → ℤ) : J → ℝ :=
  fun j => ((k j : ℝ) - a j) / S j

noncomputable def rectangularLatticeRound (a S x : J → ℝ) : J → ℤ :=
  fun j => ⌊a j + S j * x j⌋

noncomputable def rectangularLatticeSample (a S x : J → ℝ) : J → ℝ :=
  rectangularLatticePoint a S (rectangularLatticeRound a S x)

def rectangularLatticeCell (a S : J → ℝ) (k : J → ℤ) : Set (J → ℝ) :=
  Set.univ.pi fun j => latticeSamplingCell (a j) (S j) (k j)

theorem rectangularLatticeCell_measurable (a S : J → ℝ) (k : J → ℤ) :
    MeasurableSet (rectangularLatticeCell a S k) :=
  MeasurableSet.univ_pi fun j => latticeSamplingCell_measurable (a j) (S j) (k j)

omit [Fintype J] in
theorem rectangularLatticeCell_iff (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    (x : J → ℝ) (k : J → ℤ) :
    x ∈ rectangularLatticeCell a S k ↔ rectangularLatticeRound a S x = k := by
  simp only [rectangularLatticeCell, Set.mem_univ_pi, rectangularLatticeRound,
    funext_iff, latticeSamplingCell_iff (hS _)]

theorem rectangularLatticeCell_volume (a S : J → ℝ) (hS : ∀ j, 0 < S j) (k : J → ℤ) :
    volume.real (rectangularLatticeCell a S k) = (∏ j, S j)⁻¹ := by
  rw [measureReal_def, rectangularLatticeCell, volume_pi_pi, ENNReal.toReal_prod]
  change (∏ j, volume.real (latticeSamplingCell (a j) (S j) (k j))) = _
  simp only [latticeSamplingCell_volume (hS _), one_div, Finset.prod_inv_distrib]

theorem rectangularLatticeCell_volume_ne_top (a S : J → ℝ) (k : J → ℤ) :
    volume (rectangularLatticeCell a S k) ≠ ⊤ := by
  rw [rectangularLatticeCell, volume_pi_pi]
  apply ENNReal.prod_ne_top
  intro j _
  simp only [latticeSamplingCell, Real.volume_Ico, ne_eq, ENNReal.ofReal_ne_top, not_false_eq_true]

theorem rectangularLatticeSample_error (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    {δ : ℝ} (hδ : 0 ≤ δ) (hmesh : ∀ j, 1 / S j ≤ δ) (x : J → ℝ) :
    ‖rectangularLatticeSample a S x - x‖ ≤ δ := by
  apply (pi_norm_le_iff_of_nonneg hδ).mpr
  intro j
  exact (latticeSample_error (hS j) (x j)).trans (hmesh j)

omit [Fintype J] in
theorem rectangularLatticeSample_measurable (a S : J → ℝ) :
    Measurable (rectangularLatticeSample a S) := by
  apply Measurable.of_eval
  intro j
  exact (latticeSample_measurable (a j) (S j)).comp (measurable_pi_apply j)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Results.Basic
noncomputable section
namespace OAI

section

namespace Erdos3

theorem HasAP.mono {A B : Set ℕ} {k : ℕ} (h : HasAP A k) (hAB : A ⊆ B) :
    HasAP B k := by
  obtain ⟨a, d, hd, h⟩ := h
  exact ⟨a, d, hd, fun i hi ↦ hAB (h i hi)⟩

theorem HasAP.of_le {A : Set ℕ} {k l : ℕ} (h : HasAP A k) (hlk : l ≤ k) :
    HasAP A l := by
  obtain ⟨a, d, hd, h⟩ := h
  exact ⟨a, d, hd, fun i hi ↦ h i (hi.trans_le hlk)⟩

theorem APFree.mono {A B : Set ℕ} {k : ℕ} (h : APFree B k) (hAB : A ⊆ B) :
    APFree A k := fun hA ↦ h (hA.mono hAB)

theorem APFree.of_le {A : Set ℕ} {k l : ℕ} (h : APFree A k) (hkl : k ≤ l) :
    APFree A l := fun hA ↦ h (hA.of_le hkl)

theorem HasAP.affine_image {A : Set ℕ} {k : ℕ} (h : HasAP A k)
    (u v : ℕ) (hv : 0 < v) : HasAP ((fun n ↦ u + v * n) '' A) k := by
  obtain ⟨a, d, hd, h⟩ := h
  refine ⟨u + v * a, v * d, Nat.mul_pos hv hd, fun i hi ↦ ?_⟩
  exact ⟨a + i * d, h i hi, by ring⟩

theorem APFree.affine_preimage {A : Set ℕ} {k : ℕ} (h : APFree A k)
    (u v : ℕ) (hv : 0 < v) : APFree ((fun n ↦ u + v * n) ⁻¹' A) k := by
  intro hpre
  exact h ((hpre.affine_image u v hv).mono (Set.image_preimage_subset _ _))

theorem card_le_extremalNumber {k N : ℕ} {S : Finset ℕ}
    (hSN : S ⊆ Finset.Icc 1 N) (hS : APFree (S : Set ℕ) k) :
    S.card ≤ extremalNumber k N := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSN, hS⟩)

theorem extremalNumber_le (k N : ℕ) : extremalNumber k N ≤ N := by
  classical
  apply Finset.sup_le
  intro S hS
  have hSN := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  exact (Finset.card_le_card hSN).trans (by simp)

theorem exists_extremalSet {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ APFree (S : Set ℕ) k ∧
      S.card = extremalNumber k N := by
  classical
  let candidates := ((Finset.Icc 1 N).powerset).filter
    (fun S : Finset ℕ ↦ APFree (S : Set ℕ) k)
  have hempty : APFree (∅ : Set ℕ) k := by
    rintro ⟨a, d, hd, h⟩
    exact h 0 hk
  have hne : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset,
      Finset.coe_empty, true_and]
    exact hempty
  obtain ⟨S, hS, hmax⟩ := Finset.exists_mem_eq_sup candidates hne Finset.card
  obtain ⟨hSN, hfree⟩ := Finset.mem_filter.mp hS
  exact ⟨S, Finset.mem_powerset.mp hSN, hfree, hmax.symm⟩

theorem extremalNumber_mono {k M N : ℕ} (hMN : M ≤ N) :
    extremalNumber k M ≤ extremalNumber k N := by
  classical
  apply Finset.sup_le
  intro S hS
  obtain ⟨hSM, hfree⟩ := Finset.mem_filter.mp hS
  apply card_le_extremalNumber _ hfree
  exact (Finset.mem_powerset.mp hSM).trans (Finset.Icc_subset_Icc_right hMN)

theorem hasAP_of_extremalNumber_lt_card {k N : ℕ} {S : Finset ℕ}
    (hSN : S ⊆ Finset.Icc 1 N) (hS : extremalNumber k N < S.card) :
    HasAP (S : Set ℕ) k := by
  by_contra h
  exact (not_lt_of_ge (card_le_extremalNumber hSN h)) hS

theorem monochromatic_hasAP_of_extremalNumber {k N r : ℕ}
    (hbound : r * extremalNumber k N < N) (color : ℕ → Fin r) :
    ∃ c : Fin r, HasAP {n : ℕ | n ∈ Finset.Icc 1 N ∧ color n = c} k := by
  classical
  have hcard : (Finset.univ : Finset (Fin r)).card * extremalNumber k N <
      (Finset.Icc 1 N).card := by simpa using hbound
  obtain ⟨c, _, hc⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := color) (fun n (_hn : n ∈ Finset.Icc 1 N) ↦ Finset.mem_univ (color n)) hcard
  refine ⟨c, ?_⟩
  have h := hasAP_of_extremalNumber_lt_card (Finset.filter_subset _ _) hc
  simpa only [Finset.coe_filter, Finset.mem_coe] using h

theorem card_le_extremalNumber_of_interval {k N t : ℕ} {S : Finset ℕ}
    (hSN : S ⊆ Finset.Icc (t + 1) (t + N)) (hS : APFree (S : Set ℕ) k) :
    S.card ≤ extremalNumber k N := by
  classical
  let T := S.image (fun n ↦ n - t)
  have hT : T ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    have hxN := Finset.mem_Icc.mp (hSN hx)
    apply Finset.mem_Icc.mpr
    omega
  have hfree : APFree (T : Set ℕ) k := by
    apply (hS.affine_preimage t 1 (by omega)).mono
    intro n hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
    have hxN := Finset.mem_Icc.mp (hSN hx)
    have heq : t + 1 * (x - t) = x := by omega
    simpa only [Set.mem_preimage, heq, Finset.mem_coe] using hx
  have hcard : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hxN := Finset.mem_Icc.mp (hSN hx)
    have hyN := Finset.mem_Icc.mp (hSN hy)
    change x - t = y - t at hxy
    omega
  rw [← hcard]
  exact card_le_extremalNumber hT hfree

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BufferedSiteExpansion
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped NNReal

theorem lipschitz_mul_star_of_bounds {X : Type*} [PseudoMetricSpace X]
    (f g : X → ℂ) {Kf Kg Bf Bg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    LipschitzWith (Bf * Kg + Bg * Kf) (fun x => f x * star (g x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm]
  have he : f x * star (g x) - f y * star (g y) =
      f x * star (g x - g y) + (f x - f y) * star (g y) := by
    rw [star_sub]
    ring
  rw [he]
  calc
    _ ≤ ‖f x * star (g x - g y)‖ + ‖(f x - f y) * star (g y)‖ := norm_add_le _ _
    _ = ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ := by rw [norm_mul, norm_mul, norm_star, norm_star]
    _ ≤ Bf * (Kg * dist x y) + (Kf * dist x y) * Bg := by
      apply add_le_add
      · exact mul_le_mul (hBf x) (by simpa only [dist_eq_norm] using hg.dist_le_mul x y)
          (norm_nonneg _) Bf.coe_nonneg
      · exact mul_le_mul (by simpa only [dist_eq_norm] using hf.dist_le_mul x y) (hBg y)
          (norm_nonneg _) (mul_nonneg Kf.coe_nonneg dist_nonneg)
    _ = _ := by push_cast; ring

end Erdos3

end

section

open scoped NNReal BigOperators

namespace Erdos3

theorem lipschitz_mul_of_bounds {X : Type*} [PseudoMetricSpace X]
    (f g : X → ℂ) {Kf Kg Bf Bg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hBf : ∀ x, ‖f x‖ ≤ Bf) (hBg : ∀ x, ‖g x‖ ≤ Bg) :
    LipschitzWith (Bf * Kg + Bg * Kf) (fun x => f x * g x) := by
  have hstar : LipschitzWith Kg (fun x => star (g x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, ← star_sub, norm_star] using hg.dist_le_mul x y
  simpa only [star_star] using lipschitz_mul_star_of_bounds f (fun x => star (g x)) hf hstar
    hBf (fun x => by simpa only [norm_star] using hBg x)

theorem bounded_lipschitz_finset_prod {ι X : Type*} [PseudoMetricSpace X]
    (s : Finset ι) (f : ι → X → ℂ) {B K : ℝ≥0} (hB : 1 ≤ B)
    (hf : ∀ i ∈ s, LipschitzWith K (f i)) (hn : ∀ i ∈ s, ∀ x, ‖f i x‖ ≤ B) :
    (∀ x, ‖∏ i ∈ s, f i x‖ ≤ (B : ℝ) ^ s.card) ∧
      LipschitzWith (s.card * K * B ^ s.card) (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    constructor
    · intro x
      simp
    · simpa only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul] using
        (LipschitzWith.const (α := X) (1 : ℂ))
  | @insert a s ha ih =>
    obtain ⟨hns, hls⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hn i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    constructor
    · intro x
      rw [norm_mul, pow_succ']
      exact mul_le_mul (hn a (Finset.mem_insert_self _ _) x) (hns x) (norm_nonneg _) B.coe_nonneg
    · have hm := lipschitz_mul_of_bounds (f a) (fun x => ∏ i ∈ s, f i x)
        (hf a (Finset.mem_insert_self _ _)) hls (hn a (Finset.mem_insert_self _ _))
        (Bg := B ^ s.card) (fun x => by simpa only [NNReal.coe_pow] using hns x)
      apply hm.weaken
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      have hh := mul_le_mul_of_nonneg_left hB (show 0 ≤ K * B ^ s.card from zero_le)
      nlinarith

theorem bounded_lipschitz_fintype_prod {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (f : ι → X → ℂ) {B K : ℝ≥0} (hB : 1 ≤ B)
    (hf : ∀ i, LipschitzWith K (f i)) (hn : ∀ i x, ‖f i x‖ ≤ B) :
    (∀ x, ‖∏ i, f i x‖ ≤ (B : ℝ) ^ Fintype.card ι) ∧
      LipschitzWith (Fintype.card ι * K * B ^ Fintype.card ι) (fun x => ∏ i, f i x) := by
  simpa only [Finset.card_univ] using
    bounded_lipschitz_finset_prod Finset.univ f hB (fun i _ => hf i) (fun i _ => hn i)

end Erdos3

end

section

namespace Erdos3
open scoped NNReal

theorem ambient_nsmul_lipschitz {J : Type*} [Fintype J] (a : ℕ) :
    LipschitzWith (a : ℝ≥0) (fun z : J → UnitAddCircle => a • z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← smul_sub, dist_eq_norm]
  exact norm_nsmul_le

theorem ambient_pair_lipschitz {J : Type*} [Fintype J]
    (a b : ℕ) (f g : (J → UnitAddCircle) → ℂ) {Lf Lg : ℝ≥0}
    (hf : LipschitzWith Lf f) (hg : LipschitzWith Lg g)
    (hfb : ∀ z, ‖f z‖ ≤ 1) (hgb : ∀ z, ‖g z‖ ≤ 1) :
    LipschitzWith (Lf * a + Lg * b) (fun z => f (a • z) * star (g (b • z))) ∧
      ∀ z, ‖f (a • z) * star (g (b • z))‖ ≤ 1 := by
  have hf' := hf.comp (ambient_nsmul_lipschitz (J := J) a)
  have hg' : LipschitzWith (Lg * b) (fun z => star (g (b • z))) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_star_star, Function.comp_apply] using (hg.comp (ambient_nsmul_lipschitz (J := J) b)).dist_le_mul x y
  constructor
  · simpa only [one_mul, mul_one, add_comm, Function.comp_def] using
      lipschitz_mul_of_bounds (fun z => f (a • z)) (fun z => star (g (b • z)))
        hf' hg' (Bf := 1) (Bg := 1) (fun z => hfb _) (fun z => by simpa only [norm_star, NNReal.coe_one] using hgb (b • z))
  · intro z
    rw [norm_mul, norm_star]
    exact (mul_le_mul (hfb _) (hgb _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

end Erdos3

end

section

namespace Erdos3
open scoped Classical BigOperators NNReal

theorem finite_lipschitz_linear_combination {T X : Type*} [Fintype T] [PseudoMetricSpace X]
    (c : T → ℂ) (f : T → X → ℂ) {L B : ℝ≥0}
    (hf : ∀ t, LipschitzWith L (f t)) (hb : ∀ t x, ‖f t x‖ ≤ B) :
    (∀ x, ‖∑ t, c t * f t x‖ ≤ ((∑ t, ‖c t‖₊) * B : ℝ≥0)) ∧
      LipschitzWith ((∑ t, ‖c t‖₊) * L) (fun x => ∑ t, c t * f t x) := by
  constructor
  · intro x
    calc
      _ ≤ ∑ t, ‖c t * f t x‖ := norm_sum_le _ _
      _ ≤ ∑ t, ‖c t‖ * B := Finset.sum_le_sum (fun t _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb t x) (norm_nonneg _))
      _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_sum, coe_nnnorm, Finset.sum_mul]
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      _ ≤ ∑ t, dist (c t * f t x) (c t * f t y) := dist_sum_sum_le _ _ _
      _ = ∑ t, ‖c t‖ * dist (f t x) (f t y) := by
        simp only [dist_eq_norm, ← mul_sub, norm_mul]
      _ ≤ ∑ t, ‖c t‖ * ((L : ℝ) * dist x y) := Finset.sum_le_sum (fun t _ =>
        mul_le_mul_of_nonneg_left ((hf t).dist_le_mul _ _) (norm_nonneg _))
      _ = _ := by simp only [NNReal.coe_mul, NNReal.coe_sum, coe_nnnorm, Finset.sum_mul, mul_assoc]

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators NNReal

theorem finiteSiteExpansion_product {A B S : Type*} [Fintype A] [Fintype B] [Fintype S]
    (a : A → ℂ) (b : B → ℂ) (f : A → S → ℂ) (g : B → S → ℂ) :
    (∑ i, a i * ∏ s, f i s) * (∑ j, b j * ∏ s, g j s) =
      ∑ i, ∑ j, (a i * b j) * ∏ s, f i s * g j s := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem finiteSiteExpansion_product_mass {A B : Type*} [Fintype A] [Fintype B]
    (a : A → ℂ) (b : B → ℂ) :
    (∑ i, ∑ j, ‖a i * b j‖) = (∑ i, ‖a i‖) * (∑ j, ‖b j‖) := by
  simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]

theorem finiteSiteExpansion_product_factor {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → ℂ) (g : Y → ℂ) {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hg : LipschitzWith K g)
    (hfb : ∀ x, ‖f x‖ ≤ 1) (hgb : ∀ y, ‖g y‖ ≤ 1) :
    LipschitzWith (L + K) (fun z : X × Y => f z.1 * g z.2) ∧
      ∀ z : X × Y, ‖f z.1 * g z.2‖ ≤ 1 := by
  constructor
  · simpa only [one_mul, mul_one, add_comm, Function.comp_def] using
      lipschitz_mul_of_bounds (fun z : X × Y => f z.1) (fun z : X × Y => g z.2)
        (hf.comp LipschitzWith.prod_fst) (hg.comp LipschitzWith.prod_snd)
        (Bf := 1) (Bg := 1) (fun z => hfb z.1) (fun z => hgb z.2)
  · intro z
    rw [norm_mul]
    exact (mul_le_mul (hfb _) (hgb _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem finiteNestedSiteExpansion_transport {A B C S : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype S]
    (a : A → B → ℂ) (b : C → ℂ) (f : A → B → S → ℂ) (g : C → S → ℂ)
    {z y : ℂ} (hz : z = ∑ i, ∑ j, a i j * ∏ s, f i j s)
    (hy : z * y = z * ∑ k, b k * ∏ s, g k s) :
    z * y = ∑ i, ∑ j, ∑ k, (a i j * b k) * ∏ s, f i j s * g k s := by
  rw [hy, hz, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => finiteSiteExpansion_product _ _ _ _)

theorem siteBudget_of_rowBudget {a b t E : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (ht : 0 ≤ t)
    (h : (a + 1) * (b * t) ≤ E) : t ≤ E := by
  have hbt : t ≤ b * t := (one_mul t).symm.le.trans (mul_le_mul_of_nonneg_right hb ht)
  exact hbt.trans ((le_mul_of_one_le_left (mul_nonneg (by linarith) ht) (by linarith)).trans h)

theorem finiteNestedSiteExpansion_mass {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (c : ℂ) (a : A → B → ℂ) (b : C → ℂ) :
    (∑ i, ∑ j, ∑ k, ‖(c * a i j) * b k‖) =
      ‖c‖ * (∑ i, ∑ j, ‖a i j‖) * (∑ k, ‖b k‖) := by
  simp only [norm_mul, ← Finset.mul_sum, ← Finset.sum_mul]

theorem finiteNestedSiteExpansion_product_functions {A B C S X Y : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype S]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : A → B → S → X → ℂ) (g : C → S → Y → ℂ)
    {L : ℝ≥0} {K : C → ℝ≥0}
    (hf : ∀ i j s, LipschitzWith L (f i j s)) (hg : ∀ k s, LipschitzWith (K k) (g k s))
    (hfb : ∀ i j s x, ‖f i j s x‖ ≤ 1) (hgb : ∀ k s y, ‖g k s y‖ ≤ 1) :
    ∃ h : A → B → C → S → X × Y → ℂ,
      (∀ i j k s, LipschitzWith (L + K k) (h i j k s)) ∧
      (∀ i j k s z, ‖h i j k s z‖ ≤ 1) ∧
      ∀ (a : A → B → ℂ) (b : C → ℂ) (x : S → X) (y : C → S → Y) (z w : ℂ),
        z = ∑ i, ∑ j, a i j * ∏ s, f i j s (x s) →
        z * w = z * ∑ k, b k * ∏ s, g k s (y k s) →
        z * w = ∑ i, ∑ j, ∑ k, (a i j * b k) * ∏ s, h i j k s (x s, y k s) := by
  refine ⟨fun i j k s z => f i j s z.1 * g k s z.2, ?_, ?_, ?_⟩
  · intro i j k s
    exact (finiteSiteExpansion_product_factor _ _ (hf i j s) (hg k s) (hfb i j s) (hgb k s)).1
  · intro i j k s z
    exact (finiteSiteExpansion_product_factor _ _ (hf i j s) (hg k s) (hfb i j s) (hgb k s)).2 z
  · intro a b x y z w hz hw
    exact finiteNestedSiteExpansion_transport a b (fun i j s => f i j s (x s))
      (fun k s => g k s (y k s)) hz hw

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem lipschitz_real_mul_of_bounds {X : Type*} [PseudoMetricSpace X]
    (f g : X → ℝ) {Kf Kg Bf Bg : ℝ≥0}
    (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g)
    (hBf : ∀ x, |f x| ≤ Bf) (hBg : ∀ x, |g x| ≤ Bg) :
    LipschitzWith (Bf * Kg + Bg * Kf) (fun x => f x * g x) := by
  have hfc : LipschitzWith Kf (fun x => (f x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact hf.dist_le_mul x y
  have hgc : LipschitzWith Kg (fun x => (g x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact hg.dist_le_mul x y
  have h := lipschitz_mul_of_bounds _ _ hfc hgc
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hBf x)
    (fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hBg x)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [← Complex.ofReal_mul, Complex.isometry_ofReal.dist_eq] using h.dist_le_mul x y

theorem bounded_lipschitz_real_prod {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]
    (f : ι → X → ℝ) {B K : ℝ≥0} (hB : 1 ≤ B)
    (hf : ∀ i, LipschitzWith K (f i)) (hn : ∀ i x, |f i x| ≤ B) :
    (∀ x, |∏ i, f i x| ≤ (B : ℝ)^Fintype.card ι) ∧
      LipschitzWith (Fintype.card ι * K * B^Fintype.card ι) (fun x => ∏ i, f i x) := by
  have hfc (i : ι) : LipschitzWith K (fun x => (f i x : ℂ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Complex.isometry_ofReal.dist_eq]
    exact (hf i).dist_le_mul x y
  obtain ⟨hb, hl⟩ := bounded_lipschitz_fintype_prod (fun i x => (f i x : ℂ)) hB hfc
    (fun i x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hn i x)
  constructor
  · intro x
    simpa only [← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs] using hb x
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [← Complex.ofReal_prod, Complex.isometry_ofReal.dist_eq] using hl.dist_le_mul x y

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem siteFactorTensor_identity {D S U : Type*} [Fintype D] [DecidableEq D] [Fintype S]
    {T : D → Type*} [∀ d, Fintype (T d)]
    (c : ∀ d, T d → ℂ) (f : ∀ d, T d → S → U → ℂ) (v : S → D → U) :
    (∏ d, ∑ t, c d t * ∏ s, f d t s (v s d)) =
      ∑ t : ∀ d, T d, (∏ d, c d (t d)) * ∏ s, ∏ d, f d (t d) s (v s d) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.prod_mul_distrib, Finset.prod_comm]

theorem siteFactorTensor_coefficient_sum {D : Type*} [Fintype D] [DecidableEq D]
    {T : D → Type*} [∀ d, Fintype (T d)] (c : ∀ d, T d → ℂ) :
    (∑ t : ∀ d, T d, ‖∏ d, c d (t d)‖) = ∏ d, ∑ t, ‖c d t‖ := by
  simp_rw [norm_prod]
  exact (Fintype.prod_sum (fun d t => ‖c d t‖)).symm

theorem siteFactorTensor_coefficient_bound {D : Type*} [Fintype D] [DecidableEq D]
    {T : D → Type*} [∀ d, Fintype (T d)] (c : ∀ d, T d → ℂ) (C : D → ℝ)
    (hc : ∀ d, (∑ t, ‖c d t‖) ≤ C d) :
    (∑ t : ∀ d, T d, ‖∏ d, c d (t d)‖) ≤ ∏ d, C d := by
  rw [siteFactorTensor_coefficient_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (fun d _ => hc d)

theorem siteFactorTensor_factor_bound {D U : Type*} [Fintype D] (f : D → U → ℂ)
    (hf : ∀ d x, ‖f d x‖ ≤ 1) (x : D → U) : ‖∏ d, f d (x d)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun d _ => hf d (x d))

theorem siteFactorTensor_factor_lipschitz {D U : Type*} [Fintype D] [PseudoMetricSpace U]
    (f : D → U → ℂ) {K : ℝ≥0} (hf : ∀ d, LipschitzWith K (f d))
    (hn : ∀ d x, ‖f d x‖ ≤ 1) :
    LipschitzWith (Fintype.card D * K) (fun x : D → U => ∏ d, f d (x d)) := by
  have hcoord (d : D) : LipschitzWith K (fun x : D → U => f d (x d)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hf d).dist_le_mul _ _ |>.trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y d) K.coe_nonneg)
  simpa only [one_pow, mul_one] using
    (bounded_lipschitz_fintype_prod (fun d (x : D → U) => f d (x d))
      (B := 1) le_rfl hcoord (fun d x => hn d (x d))).2

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

theorem finiteSiteExpansion_test_expect {Ω I S : Type*}
    [Fintype Ω] [Fintype I] [Fintype S]
    (c : I → ℂ) (g : I → S → Ω → ℂ) (model : Ω → ℂ)
    (hmodel : ∀ ω, model ω = ∑ i, c i * ∏ s, g i s ω)
    (test : S → Ω → ℂ) :
    (𝔼 ω, model ω * ∏ s, test s ω) =
      ∑ i, c i * (𝔼 ω, ∏ s, test s ω * g i s ω) := by
  have hpoint (ω) : model ω * ∏ s, test s ω =
      ∑ i, c i * ∏ s, test s ω * g i s ω := by
    rw [hmodel, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_mul_distrib]
    ring
  simp_rw [hpoint, Finset.expect_sum_comm, ← Finset.mul_expect]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

variable {S T U D : Type*} [Fintype S] [Fintype T]

def bufferedSiteFactor (y : S → U → D → ℝ) (χ : S → U → ℂ)
    (f : T → S → (D → ℝ) → ℂ) (k : T) (s : S) (u : U) : ℂ :=
  χ s u*f k s (y s u)

theorem bufferedSiteExpansion_identity (y : S → U → D → ℝ) (χ : S → U → ℂ)
    (c : T → ℂ) (f : T → S → (D → ℝ) → ℂ) (u : S → U) :
    (∑ k, c k*∏ s, bufferedSiteFactor y χ f k s (u s)) =
      (∏ s, χ s (u s))*(∑ k, c k*∏ s, f k s (y s (u s))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [bufferedSiteFactor, Finset.prod_mul_distrib]
  ring

omit [Fintype S] [Fintype T] in
theorem bufferedSiteFactor_bound (y : S → U → D → ℝ) (χ : S → U → ℂ)
    (f : T → S → (D → ℝ) → ℂ) (hχ : ∀ s u, ‖χ s u‖ ≤ 1)
    (hf : ∀ k s x, ‖f k s x‖ ≤ 1) (k : T) (s : S) (u : U) :
    ‖bufferedSiteFactor y χ f k s u‖ ≤ 1 := by
  unfold bufferedSiteFactor
  rw [norm_mul]
  exact (mul_le_mul (hχ s u) (hf k s _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

omit [Fintype S] [Fintype T] in
theorem bufferedSiteFactor_lipschitz [Fintype D] [PseudoMetricSpace U]
    (y : S → U → D → ℝ) (χ : S → U → ℂ) (f : T → S → (D → ℝ) → ℂ)
    {K L C : ℝ≥0} (hy : ∀ s, LipschitzWith L (y s)) (hχ : ∀ s, LipschitzWith C (χ s))
    (hf : ∀ k s, LipschitzWith K (f k s))
    (hχ1 : ∀ s u, ‖χ s u‖ ≤ 1) (hf1 : ∀ k s x, ‖f k s x‖ ≤ 1) (k : T) (s : S) :
    LipschitzWith (K*L+C) (bufferedSiteFactor y χ f k s) := by
  unfold bufferedSiteFactor
  simpa only [one_mul, Function.comp_def] using
    lipschitz_mul_of_bounds (χ s) (f k s ∘ y s) (hχ s) ((hf k s).comp (hy s))
      (Bf := 1) (Bg := 1) (hχ1 s) (fun u => hf1 k s (y s u))

theorem bufferedSiteExpansion_error (y : S → U → D → ℝ) (χ : S → U → ℂ)
    (F : (S → D → ℝ) → ℂ) (c : T → ℂ) (f : T → S → (D → ℝ) → ℂ)
    {R ε : ℝ} (hε : 0 ≤ ε) (hχ : ∀ s u, ‖χ s u‖ ≤ 1)
    (hsupport : ∀ s u, χ s u ≠ 0 → ∀ d, |y s u d| ≤ R)
    (herr : ∀ x : S → D → ℝ, (∀ s d, |x s d| ≤ R) →
      ‖F x-∑ k, c k*∏ s, f k s (x s)‖ ≤ ε) (u : S → U) :
    ‖(∏ s, χ s (u s))*F (fun s => y s (u s))-
      ∑ k, c k*∏ s, bufferedSiteFactor y χ f k s (u s)‖ ≤ ε := by
  classical
  rw [bufferedSiteExpansion_identity, ← mul_sub, norm_mul]
  by_cases hz : ∃ s, χ s (u s) = 0
  · obtain ⟨s, hs⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ s) hs, norm_zero, zero_mul]
    exact hε
  · have hbox : ∀ s d, |y s (u s) d| ≤ R := fun s => hsupport s (u s) (fun hs => hz ⟨s, hs⟩)
    have hp : ‖∏ s, χ s (u s)‖ ≤ 1 := siteFactorTensor_factor_bound χ hχ u
    exact (mul_le_mul hp (herr _ hbox) (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CompactBoxIntegral
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

variable {J : Type*} [Fintype J]

theorem compactBox_integrable (f : (J → ℝ) → ℝ) (hf : Continuous f) (R : ℝ)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : J → ℝ) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hx (hsupport x h)

theorem integral_norm_le_box (f : (J → ℝ) → ℝ) {R C : ℝ} (hR : 0 ≤ R)
    (hzero : ∀ x, R < ‖x‖ → f x = 0) (hbound : ∀ x, ‖x‖ ≤ R → ‖f x‖ ≤ C) :
    (∫ x, ‖f x‖) ≤ C * (2 * R) ^ Fintype.card J := by
  let s := Metric.closedBall (0 : J → ℝ) R
  have hs : MeasurableSet s := measurableSet_closedBall
  have hi : Integrable (s.indicator (fun _ : J → ℝ => C)) :=
    (integrableOn_const ((isCompact_closedBall (0 : J → ℝ) R).measure_lt_top.ne)).integrable_indicator hs
  have hb : ∀ x, ‖f x‖ ≤ s.indicator (fun _ : J → ℝ => C) x := by
    intro x
    by_cases hx : x ∈ s
    · have hx' : ‖x‖ ≤ R := by simpa only [s, Metric.mem_closedBall, dist_zero_right] using hx
      simpa only [Set.indicator_of_mem hx] using hbound x hx'
    · have hx' : R < ‖x‖ := by simpa only [s, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      simp only [hzero x hx', norm_zero, Set.indicator_of_notMem hx, le_refl]
  have hv : volume.real s = (2 * R) ^ Fintype.card J := by
    rw [measureReal_def, Real.volume_pi_closedBall 0 hR, ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ ∫ x, s.indicator (fun _ : J → ℝ => C) x :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg (f x))) hi
        (Filter.Eventually.of_forall hb)
    _ = _ := by rw [integral_indicator_const C hs, hv, smul_eq_mul]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.ComplexFiniteMeans
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

theorem expect_fin_cons {G M : Type*} [Fintype G] [AddCommMonoid M] [Module ℚ≥0 M]
    {n : ℕ} (F : (Fin (n + 1) → G) → M) :
    (𝔼 x, F x) = 𝔼 a : G, 𝔼 y : Fin n → G, F (Fin.cons a y) := by
  calc
    (𝔼 x, F x) = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) := by
      apply Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ G)).symm
      intro x
      congr 1
      simp
    _ = _ := by
      simpa using (Finset.expect_product' (Finset.univ : Finset G)
        (Finset.univ : Finset (Fin n → G)) (fun a y ↦ F (Fin.cons a y)))

theorem norm_expect_mul_star_sq_le {Ω : Type*} [Fintype Ω] (f g : Ω → ℂ) :
    ‖𝔼 x, f x * star (g x)‖ ^ 2 ≤
      (𝔼 x, ‖f x‖ ^ 2) * (𝔼 x, ‖g x‖ ^ 2) := by
  have hnorm : ‖𝔼 x, f x * star (g x)‖ ≤ 𝔼 x, ‖f x‖ * ‖g x‖ := by
    simpa only [norm_mul, norm_star] using
      (RCLike.norm_expect_le (K := ℂ) (f := fun x ↦ f x * star (g x)))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun x ↦ ‖f x‖) (fun x ↦ ‖g x‖))

theorem expect_square_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ f (fun _ : Ω ↦ (1 : ℝ))
  simpa using h

theorem prod_bool_tuple_succ {M : Type*} [CommMonoid M] {n : ℕ}
    (F : (Fin (n + 1) → Bool) → M) :
    (∏ ω, F ω) =
      (∏ ω : Fin n → Bool, F (Fin.cons false ω)) *
        (∏ ω : Fin n → Bool, F (Fin.cons true ω)) := by
  calc
    (∏ ω, F ω) = ∏ q : Bool × (Fin n → Bool), F (Fin.cons q.1 q.2) := by
      apply Fintype.prod_equiv (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).symm
      intro ω
      simp
    _ = _ := by rw [Fintype.prod_prod_type]; simp [mul_comm]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def orderedProductTail {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∏ j, if i < j then x j else 1

theorem orderedProductTail_zero {n : ℕ} (x : Fin (n + 1) → ℝ) :
    orderedProductTail x 0 = ∏ j : Fin n, x j.succ := by
  simp [orderedProductTail, Fin.prod_univ_succ]

theorem orderedProductTail_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (i : Fin n) :
    orderedProductTail x i.succ = orderedProductTail (fun j => x j.succ) i := by
  simp [orderedProductTail, Fin.prod_univ_succ]

theorem orderedProduct_telescope (n : ℕ) (x : Fin n → ℝ) (c : ℝ) :
    (∏ i, x i) - c ^ n = ∑ i, c ^ i.val * (x i - c) * orderedProductTail x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, orderedProductTail_zero]
    simp only [Fin.val_zero, pow_zero, one_mul]
    have hsum : (∑ i : Fin n, c ^ i.succ.val * (x i.succ - c) * orderedProductTail x i.succ) =
        c * (∑ i : Fin n, c ^ i.val * (x i.succ - c) * orderedProductTail (fun j => x j.succ) i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [orderedProductTail_succ, Fin.val_succ, pow_succ]
      ring
    rw [hsum, ← ih (fun j => x j.succ), pow_succ]
    ring

noncomputable def axisProduct {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (y : G) : ℝ := ∏ i, f i (y + t i)

noncomputable def axisSuffix {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (i : Fin n) (y : G) : ℝ :=
  orderedProductTail (fun j => f j (y + t j)) i

theorem axisSuffix_update {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (t : Fin n → G) (i : Fin n) (a y : G) :
    axisSuffix f (Function.update t i a) i y = axisSuffix f t i y := by
  classical
  unfold axisSuffix orderedProductTail
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [hij, ite_true, Function.update_of_ne (ne_of_gt hij)]
  · simp only [hij, ite_false]

theorem axisProduct_nonneg {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y) (t : Fin n → G) (y : G) :
    0 ≤ axisProduct f t y := Finset.prod_nonneg (fun i _ => hf i _)

theorem axisSuffix_nonneg {G : Type*} [Add G] {n : ℕ}
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y) (t : Fin n → G) (i : Fin n) (y : G) :
    0 ≤ axisSuffix f t i y := by
  unfold axisSuffix orderedProductTail
  apply Finset.prod_nonneg
  intro j _
  split_ifs
  · exact hf j _
  · exact zero_le_one

theorem axisProduct_le_exp {G : Type*} [Add G] {n : ℕ} {p : ℝ}
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ Real.exp p)
    (t : Fin n → G) (y : G) : axisProduct f t y ≤ Real.exp ((n : ℝ) * p) := by
  calc
    _ ≤ ∏ _i : Fin n, Real.exp p :=
      Finset.prod_le_prod₀ (fun index _ => (hf index _).1) (fun index _ => (hf index _).2)
    _ = _ := by simp [Real.exp_nat_mul]

theorem axisSuffix_le_exp {G : Type*} [Add G] {n : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (f : Fin n → G → ℝ) (hf : ∀ i y, 0 ≤ f i y ∧ f i y ≤ Real.exp p)
    (t : Fin n → G) (i : Fin n) (y : G) : axisSuffix f t i y ≤ Real.exp ((n : ℝ) * p) := by
  have h1 : 1 ≤ Real.exp p := Real.one_le_exp_iff.mpr hp
  calc
    _ ≤ ∏ _j : Fin n, Real.exp p := by
      unfold axisSuffix orderedProductTail
      apply Finset.prod_le_prod₀
      · intro j _
        split_ifs
        · exact (hf j _).1
        · exact zero_le_one
      · intro j _
        split_ifs
        · exact (hf j _).2
        · exact h1
    _ = _ := by simp [Real.exp_nat_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

noncomputable def realShiftCorrelation (a J : G → ℝ) (h : G) : ℝ :=
  𝔼 n, a n * J (n + h)

noncomputable def realBilinearAverage (a H W : G → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, H x * W y * a (x + y)

theorem bilinear_shift_identity (a J : G → ℝ) (E : Finset G) (c : ℝ) :
    realBilinearAverage a (fun x => c * J x) (fun y => if -y ∈ E then 1 else 0) =
      c * (𝔼 h, if h ∈ E then realShiftCorrelation a J h else 0) := by
  have hy (x : G) :
      (𝔼 y, (c * J x) * (if -y ∈ E then 1 else 0) * a (x + y)) =
        c * (𝔼 h, if h ∈ E then J x * a (x - h) else 0) := by
    calc
      _ = 𝔼 h, (c * J x) * (if h ∈ E then 1 else 0) * a (x - h) := by
        apply Fintype.expect_equiv (Equiv.neg G)
        intro y
        simp
      _ = _ := by
        rw [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro h _
        by_cases hh : h ∈ E <;> simp [hh, mul_assoc]
  unfold realBilinearAverage
  simp_rw [hy]
  rw [← Finset.mul_expect, Finset.expect_comm]
  congr 1
  apply Finset.expect_congr rfl
  intro h _
  by_cases hh : h ∈ E
  · simp only [hh, ite_true, realShiftCorrelation]
    symm
    apply Fintype.expect_equiv (Equiv.addRight h)
    intro n
    simp [mul_comm]
  · simp [hh]

theorem bilinear_bound_bad_shift_density (a J : G → ℝ) {M δ ε : ℝ}
    (hM : 0 < M) (hδ : 0 < δ)
    (hJ : ∀ x, 0 ≤ J x ∧ J x ≤ M)
    (hbilinear : ∀ H W : G → ℝ, (∀ x, 0 ≤ H x ∧ H x ≤ 1) →
      (∀ x, 0 ≤ W x ∧ W x ≤ 1) → realBilinearAverage a H W ≤ ε) :
    let E := Finset.univ.filter (fun h => δ < realShiftCorrelation a J h)
    (E.card : ℝ) / Fintype.card G ≤ M * ε / δ := by
  classical
  intro E
  let H : G → ℝ := fun x => M⁻¹ * J x
  let W : G → ℝ := fun y => if -y ∈ E then 1 else 0
  have hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1 := by
    intro x
    constructor
    · exact mul_nonneg (inv_nonneg.mpr hM.le) (hJ x).1
    · dsimp [H]
      calc
        M⁻¹ * J x ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hJ x).2 (inv_nonneg.mpr hM.le)
        _ = 1 := inv_mul_cancel₀ hM.ne'
  have hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := by
    intro x
    dsimp [W]
    split_ifs <;> norm_num
  have hb := hbilinear H W hH hW
  rw [bilinear_shift_identity] at hb
  have hsum : (E.card : ℝ) * δ ≤ ∑ h ∈ E, realShiftCorrelation a J h := by
    calc
      _ = ∑ _h ∈ E, δ := by simp
      _ ≤ _ := Finset.sum_le_sum (fun h hh => (Finset.mem_filter.mp hh).2.le)
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hlower : δ * ((E.card : ℝ) / Fintype.card G) ≤
      𝔼 h, if h ∈ E then realShiftCorrelation a J h else 0 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Finset.sum_ite_mem, Finset.univ_inter]
    have := div_le_div_of_nonneg_right hsum hcard.le
    simpa only [mul_div_assoc, mul_comm] using this
  have hupper : (𝔼 h, if h ∈ E then realShiftCorrelation a J h else 0) ≤ M * ε := by
    have h := mul_le_mul_of_nonneg_left hb hM.le
    simpa only [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul] using h
  exact (le_div_iff₀ hδ).mpr (by simpa only [mul_comm] using hlower.trans hupper)

theorem exists_small_bad_shift_set (a J : G → ℝ) {p : ℝ} (hp : 0 ≤ p)
    (hJ : ∀ x, 0 ≤ J x ∧ J x ≤ Real.exp p)
    (hbilinear : ∀ H W : G → ℝ, (∀ x, 0 ≤ H x ∧ H x ≤ 1) →
      (∀ x, 0 ≤ W x ∧ W x ≤ 1) → realBilinearAverage a H W ≤ Real.exp (-4 * p)) :
    ∃ E : Finset G, (E.card : ℝ) ≤ Real.exp (-p) * Fintype.card G ∧
      ∀ h ∉ E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        realShiftCorrelation a J h * t ≤ Real.exp (-p) := by
  classical
  let E := Finset.univ.filter (fun h => Real.exp (-p) < realShiftCorrelation a J h)
  have h := bilinear_bound_bad_shift_density a J (Real.exp_pos p) (Real.exp_pos (-p)) hJ hbilinear
  change (E.card : ℝ) / Fintype.card G ≤ _ at h
  have hexp : Real.exp p * Real.exp (-4 * p) / Real.exp (-p) ≤ Real.exp (-p) := by
    rw [← Real.exp_add, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine ⟨E, (div_le_iff₀ hcard).mp (h.trans hexp), ?_⟩
  intro k hk t ht ht1
  have hk' : realShiftCorrelation a J k ≤ Real.exp (-p) := by
    simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hk
  exact (mul_le_mul_of_nonneg_right hk' ht).trans
    (mul_le_of_le_one_right (Real.exp_nonneg _) ht1)

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

theorem expect_prod_boolean_pow_le {Ω : Type*} [Fintype Ω]
    (n : ℕ) (F : (Fin n → Bool) → Ω → ℝ) (hF : ∀ ω x, 0 ≤ F ω x) :
    (𝔼 x, ∏ ω, F ω x) ^ (2 ^ n) ≤ ∏ ω, 𝔼 x, F ω x ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let A (b : Bool) (x : Ω) := ∏ ω : Fin n → Bool, F (Fin.cons b ω) x
    have hprod (x : Ω) : (∏ ω, F ω x) = A false x * A true x :=
      prod_bool_tuple_succ _
    have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (A false) (A true)
    have hpart (b : Bool) : (𝔼 x, A b x ^ 2) ^ (2 ^ n) ≤
        ∏ ω : Fin n → Bool, 𝔼 x, F (Fin.cons b ω) x ^ (2 ^ (n + 1)) := by
      have h := ih (fun ω x ↦ F (Fin.cons b ω) x ^ 2) (fun _ _ ↦ sq_nonneg _)
      simpa only [A, ← Finset.prod_pow, ← pow_mul, ← pow_succ'] using h
    calc
      (𝔼 x, ∏ ω, F ω x) ^ (2 ^ (n + 1)) =
          ((𝔼 x, A false x * A true x) ^ 2) ^ (2 ^ n) := by
        simp_rw [hprod]
        rw [← pow_mul, pow_succ']
      _ ≤ ((𝔼 x, A false x ^ 2) * (𝔼 x, A true x ^ 2)) ^ (2 ^ n) :=
        pow_le_pow_left₀ (sq_nonneg _) hcs _
      _ = (𝔼 x, A false x ^ 2) ^ (2 ^ n) * (𝔼 x, A true x ^ 2) ^ (2 ^ n) :=
        mul_pow _ _ _
      _ ≤ (∏ ω : Fin n → Bool, 𝔼 x, F (Fin.cons false ω) x ^ (2 ^ (n + 1))) *
          (∏ ω : Fin n → Bool, 𝔼 x, F (Fin.cons true ω) x ^ (2 ^ (n + 1))) := by
        apply mul_le_mul (hpart false) (hpart true)
        · exact pow_nonneg (Finset.expect_nonneg (fun _ _ ↦ sq_nonneg _)) _
        · exact Finset.prod_nonneg (fun ω _ ↦ Finset.expect_nonneg
            (fun x _ ↦ pow_nonneg (hF _ x) _))
      _ = ∏ ω, 𝔼 x, F ω x ^ (2 ^ (n + 1)) :=
        (prod_bool_tuple_succ (fun ω ↦ 𝔼 x, F ω x ^ (2 ^ (n + 1)))).symm

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*}

noncomputable def cellAverage [Add G] (C : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  𝔼 c ∈ C, f (x + c)

theorem cellAverage_nonneg [Add G] (C : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ cellAverage C f x :=
  Finset.expect_nonneg (fun c _ => hf (x + c))

theorem cellAverage_le [Add G] {C : Finset G} (hC : C.Nonempty) (f : G → ℝ)
    {M : ℝ} (hf : ∀ x, f x ≤ M) (x : G) : cellAverage C f x ≤ M :=
  (Finset.expect_le_expect (fun c (_ : c ∈ C) => hf (x + c))).trans_eq (Finset.expect_const hC M)

variable [Fintype G] [DecidableEq G]

theorem expect_comp_le_expect_of_support (L : Finset G) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ L → f x = 0)
    (phi : G → G) (hphi : Function.Injective phi) :
    (𝔼 x ∈ L, f (phi x)) ≤ 𝔼 x ∈ L, f x := by
  have hsum : (∑ x ∈ L, f (phi x)) ≤ ∑ x, f x := by
    rw [← Finset.sum_image hphi.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hf x)
  have htotal : (∑ x ∈ L, f x) = ∑ x, f x :=
    Finset.sum_subset (Finset.subset_univ L) (fun x _ hx => hsupport x hx)
  simp only [Finset.expect_eq_sum_div_card]
  rw [htotal]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg L.card)

variable [AddCommGroup G]

theorem expect_cellAverage_comp_le (L C : Finset G) (hC : C.Nonempty) (f : G → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hsupport : ∀ x, x ∉ L → f x = 0)
    (phi : G → G) (hphi : Function.Injective phi) :
    (𝔼 x ∈ L, cellAverage C f (phi x)) ≤ 𝔼 x ∈ L, f x := by
  unfold cellAverage
  rw [Finset.expect_comm]
  have h := Finset.expect_le_expect (fun c (_ : c ∈ C) =>
    expect_comp_le_expect_of_support L f hf hsupport (fun x => phi x + c)
      (fun _ _ h => hphi (add_right_cancel h)))
  simpa only [Finset.expect_const hC] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem centered_product_mean_expansion {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (hS : S.Nonempty) (F : I → X → ℝ) :
    (𝔼 x, ∏ i ∈ S, (F i x - 1)) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * ((𝔼 x, ∏ i ∈ S \ U, F i x) - 1) := by
  have hpoint (x : X) : (∏ i ∈ S, (F i x - 1)) =
      ∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card * (∏ i ∈ S \ U, F i x) := by
    simpa only [Finset.prod_const_one, mul_one] using
      Finset.prod_sub (fun i => F i x) (fun _ => (1 : ℝ)) S
  have hzero : (∑ U ∈ S.powerset, (-1 : ℝ) ^ U.card) = 0 := by
    have h := (Finset.prod_sub (fun _ : I => (1 : ℝ)) (fun _ => (1 : ℝ)) S).symm
    simpa [hS.ne_empty] using h
  simp only [hpoint, Finset.expect_sum_comm, ← Finset.mul_expect]
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hzero, sub_zero]

theorem centered_product_mean_abs_le {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (hS : S.Nonempty) (F : I → X → ℝ) {error : ℝ}
    (hmean : ∀ U ⊆ S, |(𝔼 x, ∏ i ∈ U, F i x) - 1| ≤ error) :
    |𝔼 x, ∏ i ∈ S, (F i x - 1)| ≤ (2 : ℝ) ^ S.card * error := by
  rw [centered_product_mean_expansion S hS F]
  calc
    _ ≤ ∑ U ∈ S.powerset,
        |(-1 : ℝ) ^ U.card * ((𝔼 x, ∏ i ∈ S \ U, F i x) - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _U ∈ S.powerset, error := by
      apply Finset.sum_le_sum
      intro U _
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hmean (S \ U) Finset.sdiff_subset
    _ = _ := by simp

theorem absolute_centered_product_mean_le {I X : Type*} [DecidableEq I] [Fintype X]
    (S : Finset I) (F : I → X → ℝ) {A : ℝ}
    (hF : ∀ i ∈ S, ∀ x, 0 ≤ F i x)
    (hmean : ∀ U ⊆ S, (𝔼 x, ∏ i ∈ U, F i x) ≤ A) :
    (𝔼 x, ∏ i ∈ S, |F i x - 1|) ≤ (2 : ℝ) ^ S.card * A := by
  calc
    _ ≤ 𝔼 x, ∏ i ∈ S, (F i x + 1) := by
      apply Finset.expect_le_expect
      intro x _
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i hi
      exact abs_le.mpr ⟨by linarith [hF i hi x], by linarith⟩
    _ = ∑ U ∈ S.powerset, 𝔼 x, ∏ i ∈ U, F i x := by
      simp only [Finset.prod_add_one, Finset.expect_sum_comm]
    _ ≤ ∑ _U ∈ S.powerset, A := by
      apply Finset.sum_le_sum
      intro U hU
      exact hmean U (Finset.mem_powerset.mp hU)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_common_slice_of_equal_marginals {A B H : Type*}
    [Fintype A] [Fintype B] [Fintype H] [Nonempty A] [Nonempty B] [Nonempty H]
    (f : A → H → ℝ) (g : B → H → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hmarginal : ∀ h, (𝔼 a, f a h) = 𝔼 b, g b h)
    (hmean : δ ≤ 𝔼 h, 𝔼 a, f a h) :
    ∃ (a : A) (b : B), δ ^ 2 ≤ 𝔼 h, f a h * g b h := by
  have henergy := (pow_le_pow_left₀ hδ hmean 2).trans
    (expect_square_le (fun h => 𝔼 a, f a h))
  have hproduct : (𝔼 h, (𝔼 a, f a h) ^ 2) = 𝔼 a, 𝔼 b, 𝔼 h, f a h * g b h := by
    calc
      _ = 𝔼 h, (𝔼 a, f a h) * (𝔼 b, g b h) := by
        apply Finset.expect_congr rfl
        intro h _
        rw [← hmarginal h, pow_two]
      _ = 𝔼 h, 𝔼 a, 𝔼 b, f a h * g b h := by simp_rw [Fintype.expect_mul_expect]
      _ = 𝔼 a, 𝔼 h, 𝔼 b, f a h * g b h := Finset.expect_comm _ _ _
      _ = _ := by
        apply Finset.expect_congr rfl
        intro a _
        exact Finset.expect_comm _ _ _
  obtain ⟨a, _, ha⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty (henergy.trans_eq hproduct)
  obtain ⟨b, _, hb⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty ha
  exact ⟨a, b, hb⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem complex_ofReal_expect {X : Type*} [Fintype X] (f : X → ℝ) :
    (((𝔼 x, f x) : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem real_mean_le_of_complex_mean_close {X : Type*} [Fintype X]
    (f : X → ℝ) {epsilon : ℝ} (h : ‖(𝔼 x, (f x : ℂ)) - 1‖ ≤ epsilon) :
    (𝔼 x, f x) ≤ 1 + epsilon := by
  rw [← complex_ofReal_expect, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).2]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.WeightedSummandCorrelation
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

noncomputable def finiteCorrelation {Ω : Type*} (Q : Finset Ω) (f u : Ω → ℂ) : ℂ :=
  𝔼 x ∈ Q, f x * star (u x)

theorem finiteCorrelation_sub_right {Ω : Type*} (Q : Finset Ω) (f u v : Ω → ℂ) :
    finiteCorrelation Q f (fun x => u x - v x) =
      finiteCorrelation Q f u - finiteCorrelation Q f v := by
  simp only [finiteCorrelation, star_sub, mul_sub, Finset.expect_sub_distrib]

theorem finiteCorrelation_sum_right {Ω J : Type*} [Fintype J]
    (Q : Finset Ω) (f : Ω → ℂ) (u : J → Ω → ℂ) :
    finiteCorrelation Q f (fun x => ∑ j, u j x) = ∑ j, finiteCorrelation Q f (u j) := by
  simp only [finiteCorrelation, star_sum, Finset.mul_sum, Finset.expect_sum_comm]

theorem norm_finiteCorrelation_le {Ω : Type*} {Q : Finset Ω} (hQ : Q.Nonempty)
    (f u : Ω → ℂ) {B : ℝ} (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) (hu : ∀ x ∈ Q, ‖u x‖ ≤ B) :
    ‖finiteCorrelation Q f u‖ ≤ B := by
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply (Finset.expect_le_expect _).trans_eq (Finset.expect_const hQ B)
  intro x hx
  simpa only [norm_mul, norm_star, one_mul] using
    mul_le_mul (hf x hx) (hu x hx) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem norm_finiteCorrelation_sub_le {Ω : Type*} {Q : Finset Ω} (hQ : Q.Nonempty)
    (f u v : Ω → ℂ) {δ : ℝ} (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (huv : ∀ x ∈ Q, ‖u x - v x‖ ≤ δ) :
    ‖finiteCorrelation Q f u - finiteCorrelation Q f v‖ ≤ δ := by
  rw [← finiteCorrelation_sub_right]
  exact norm_finiteCorrelation_le hQ f _ hf huv

theorem exists_correlating_summand {Ω J : Type*} [Fintype J]
    {Q : Finset Ω} (hQ : Q.Nonempty) (f u : Ω → ℂ) (v : J → Ω → ℂ)
    {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M) (hcard : (Fintype.card J : ℝ) ≤ M)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (happrox : ∀ x ∈ Q, ‖(∑ j, v j x) - u x‖ ≤ ρ / 2)
    (hcorr : ρ ≤ ‖finiteCorrelation Q f u‖) :
    ∃ j, ρ / (2 * M) ≤ ‖finiteCorrelation Q f (v j)‖ := by
  classical
  have herr := norm_finiteCorrelation_sub_le hQ f (fun x => ∑ j, v j x) u hf happrox
  rw [finiteCorrelation_sum_right] at herr
  have htriangle := norm_le_norm_add_norm_sub
    (∑ j, finiteCorrelation Q f (v j)) (finiteCorrelation Q f u)
  have hsum : ρ / 2 ≤ ∑ j, ‖finiteCorrelation Q f (v j)‖ := by
    have hn := norm_sum_le (Finset.univ : Finset J) (fun j => finiteCorrelation Q f (v j))
    linarith
  have hJ : (Finset.univ : Finset J).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hsum
    linarith
  have hthreshold : 0 ≤ ρ / (2 * M) := le_of_lt (div_pos hρ (by positivity))
  have hconstants : (∑ _j : J, ρ / (2 * M)) ≤ ρ / 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ ≤ M * (ρ / (2 * M)) := mul_le_mul_of_nonneg_right hcard hthreshold
      _ = ρ / 2 := by field_simp
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hJ (hconstants.trans hsum)
  exact ⟨j, hj⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteSiteExtension {T X : Type*} [Nonempty T]
    (e : T → X) (f : T → ℂ) : X → ℂ := fun x => f (Function.invFun e x)

theorem finiteSiteExtension_apply {T X : Type*} [Nonempty T]
    (e : T → X) (he : Function.Injective e) (f : T → ℂ) (t : T) :
    finiteSiteExtension e f (e t) = f t := by
  rw [finiteSiteExtension, Function.leftInverse_invFun he t]

theorem finiteSiteExtension_norm_le {T X : Type*} [Nonempty T]
    (e : T → X) (f : T → ℂ) {B : ℝ} (hf : ∀ t, ‖f t‖ ≤ B) (x : X) :
    ‖finiteSiteExtension e f x‖ ≤ B := hf _

theorem finiteSiteExtension_test_mean {T X : Type*} [Nonempty T] [DecidableEq X]
    (e : T → X) (he : Function.Injective e) (A : Finset T)
    (f w : T → ℂ) (ψ : X → ℂ) (hw : ∀ t ∈ A, w t = star (ψ (e t))) :
    (𝔼 t ∈ A, f t * w t) = finiteCorrelation (A.image e) (finiteSiteExtension e f) ψ := by
  unfold finiteCorrelation
  rw [Finset.expect_image he.injOn]
  apply Finset.expect_congr rfl
  intro t ht
  rw [finiteSiteExtension_apply e he, hw t ht]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_correlating_weighted_summand {Ω J : Type*} [Fintype J]
    {Q : Finset Ω} (hQ : Q.Nonempty) (f u : Ω → ℂ) (v : J → Ω → ℂ) (c : J → ℂ)
    {ρ M B : ℝ} (hρ : 0 < ρ) (hM : 0 < M) (hB : 0 < B)
    (hcard : (Fintype.card J : ℝ) ≤ M) (hc : ∀ j, ‖c j‖ ≤ B)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1)
    (happrox : ∀ x ∈ Q, ‖(∑ j, c j * v j x) - u x‖ ≤ ρ / 2)
    (hcorr : ρ ≤ ‖finiteCorrelation Q f u‖) :
    ∃ j, ρ / (2 * M * B) ≤ ‖finiteCorrelation Q f (v j)‖ := by
  obtain ⟨j, hj⟩ := exists_correlating_summand hQ f u (fun j x => c j * v j x)
    hρ hM hcard hf happrox hcorr
  have heq : finiteCorrelation Q f (fun x => c j * v j x) =
      star (c j) * finiteCorrelation Q f (v j) := by
    unfold finiteCorrelation
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro x _
    simp only [star_mul]
    ring
  rw [heq, norm_mul, norm_star] at hj
  refine ⟨j, ?_⟩
  rw [← div_div]
  apply (div_le_iff₀ hB).mpr
  simpa only [mul_comm] using hj.trans
    (mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteProbabilityLipschitz
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

structure FiniteProbabilityWeights (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

namespace FiniteProbabilityWeights

variable {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)

noncomputable def mean (f : Ω → ℝ) : ℝ := ∑ x, p.weight x * f x

noncomputable def correlation (v w : Ω → ℂ) : ℂ :=
  ∑ x, (p.weight x : ℂ) * (v x * star (w x))

theorem mean_nonneg {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ p.mean f :=
  Finset.sum_nonneg (fun x _ => mul_nonneg (p.nonneg x) (hf x))

theorem mean_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : p.mean f ≤ p.mean g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x))

theorem mean_const (c : ℝ) : p.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, p.total, one_mul]

theorem mean_mul_sq_le (f g : Ω → ℝ) :
    (p.mean (fun x => f x * g x)) ^ 2 ≤
      p.mean (fun x => f x ^ 2) * p.mean (fun x => g x ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg (f x)))
    (fun x _ => mul_nonneg (p.nonneg x) (sq_nonneg (g x)))
  intro x _
  exact le_of_eq (by ring)

theorem mean_square_le (f : Ω → ℝ) : (p.mean f) ^ 2 ≤ p.mean (fun x => f x ^ 2) := by
  have h := p.mean_mul_sq_le f (fun _ => 1)
  simpa only [mul_one, one_pow, p.mean_const] using h

theorem norm_correlation_sq_le (v w : Ω → ℂ) :
    ‖p.correlation v w‖ ^ 2 ≤
      p.mean (fun x => ‖v x‖ ^ 2) * p.mean (fun x => ‖w x‖ ^ 2) := by
  have hnorm : ‖p.correlation v w‖ ≤ p.mean (fun x => ‖v x‖ * ‖w x‖) := by
    unfold correlation mean
    apply (norm_sum_le _ _).trans_eq
    apply Finset.sum_congr rfl
    intro x _
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (p.nonneg x)]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans
    (p.mean_mul_sq_le (fun x => ‖v x‖) (fun x => ‖w x‖))

theorem correlation_self (v : Ω → ℂ) :
    p.correlation v v = (p.mean (fun x => ‖v x‖ ^ 2) : ℂ) := by
  unfold correlation mean
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  change v x * (starRingEnd ℂ) (v x) = _
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem norm_correlation_symm (v w : Ω → ℂ) :
    ‖p.correlation v w‖ = ‖p.correlation w v‖ := by
  have h : star (p.correlation v w) = p.correlation w v := by
    unfold correlation
    simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [← h, norm_star]

theorem mean_single_norm [DecidableEq Ω] (x : Ω) :
    p.mean (fun y => ‖(Pi.single x (1 : ℂ) : Ω → ℂ) y‖) = p.weight x := by
  unfold mean
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

end FiniteProbabilityWeights

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {C Ω : Type*} [MeasurableSpace C] [Fintype Ω]
variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
variable (law : C → FiniteProbabilityWeights Ω)

noncomputable def centeredFiniteWeightDensity (z : C × Ω) : ℝ :=
  (law z.1).weight z.2

theorem centeredFiniteWeightDensity_measurable
    (hweight : ∀ x, Measurable (fun c => (law c).weight x)) :
    Measurable (centeredFiniteWeightDensity law) :=
  measurable_from_prod_countable_left hweight

omit [MeasurableSpace C] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem centeredFiniteWeightDensity_nonneg (z : C × Ω) :
    0 ≤ centeredFiniteWeightDensity law z := (law z.1).nonneg z.2

omit [MeasurableSpace C] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
theorem centeredFiniteWeightDensity_le_one (z : C × Ω) :
    centeredFiniteWeightDensity law z ≤ 1 := by
  change (law z.1).weight z.2 ≤ 1
  rw [← (law z.1).total]
  exact Finset.single_le_sum (fun x _ => (law z.1).nonneg x) (Finset.mem_univ z.2)

theorem centeredFiniteWeightDensity_integrable
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))
    (μ : Measure C) [IsProbabilityMeasure μ] :
    Integrable (centeredFiniteWeightDensity law) (μ.prod Measure.count) := by
  apply (integrable_const (1 : ℝ)).mono'
    (centeredFiniteWeightDensity_measurable law hweight).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => by
    rw [Real.norm_of_nonneg (centeredFiniteWeightDensity_nonneg law z)]
    exact centeredFiniteWeightDensity_le_one law z)

theorem centeredFiniteWeightDensity_integral
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))
    (μ : Measure C) [IsProbabilityMeasure μ] :
    (∫ z, centeredFiniteWeightDensity law z ∂μ.prod Measure.count) = 1 := by
  rw [integral_prod _ (centeredFiniteWeightDensity_integrable law hweight μ)]
  simp only [centeredFiniteWeightDensity, integral_count, (law _).total]
  simp

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem finiteProbability_tensor_comparison
    {E Z T O : Type*} [MeasurableSpace E] [Fintype Z]
    [MeasurableSpace T] [MeasurableSpace O]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (p : FiniteProbabilityWeights Z) (ν : Measure T) [IsProbabilityMeasure ν]
    (f : Z → O) (g : T → O) (hg : Measurable g)
    (φ : E × O → ℝ) (hφ : Measurable φ) (hφone : ∀ x, ‖φ x‖ ≤ 1)
    {ε : ℝ}
    (hcomparison : ∀ x,
      |p.mean (fun z => φ (x, f z)) - ∫ t, φ (x, g t) ∂ν| ≤ ε) :
    |(∫ x, p.mean (fun z => φ (x, f z)) ∂μ) -
      ∫ x, ∫ t, φ (x, g t) ∂ν ∂μ| ≤ ε := by
  have hmean : Measurable (fun x => p.mean (fun z => φ (x, f z))) := by
    unfold FiniteProbabilityWeights.mean
    apply Finset.measurable_sum
    intro z _
    exact measurable_const.mul (hφ.comp (measurable_id.prodMk measurable_const))
  have hmean_bound (x : E) : ‖p.mean (fun z => φ (x, f z))‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · calc
        -1 = p.mean (fun _ => -1) := (p.mean_const (-1)).symm
        _ ≤ p.mean (fun z => φ (x, f z)) :=
          p.mean_mono (fun z => (abs_le.mp (hφone (x, f z))).1)
    · calc
        p.mean (fun z => φ (x, f z)) ≤ p.mean (fun _ => 1) :=
          p.mean_mono (fun z => (abs_le.mp (hφone (x, f z))).2)
        _ = 1 := p.mean_const 1
  have hmean_int : Integrable (fun x => p.mean (fun z => φ (x, f z))) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hmean.aestronglyMeasurable
      (Filter.Eventually.of_forall hmean_bound)
  have htest : Measurable (fun x : E × T => φ (x.1, g x.2)) :=
    hφ.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  have hinner := htest.stronglyMeasurable.integral_prod_right' (ν := ν)
  have hinner_bound (x : E) : ‖∫ t, φ (x, g t) ∂ν‖ ≤ 1 := by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := ν)
        (Filter.Eventually.of_forall (fun t => hφone (x, g t)))
  have hinner_int : Integrable (fun x => ∫ t, φ (x, g t) ∂ν) μ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hinner.aestronglyMeasurable
      (Filter.Eventually.of_forall hinner_bound)
  have herr : ∀ᵐ x ∂μ,
      ‖p.mean (fun z => φ (x, f z)) - ∫ t, φ (x, g t) ∂ν‖ ≤ ε :=
    Filter.Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using hcomparison x)
  rw [← integral_sub hmean_int hinner_int, ← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const herr

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem finiteSource_density_error_measurable {Ω X I : Type*} [Fintype Ω]
    [MeasurableSpace X] [Fintype I] (p : FiniteProbabilityWeights Ω) (F : Ω → X)
    (μ : Measure X) [SFinite μ] (D : X → (I → ℝ) → ℝ)
    (hD : Measurable (Function.uncurry D)) :
    Measurable (fun v => p.mean (fun x => D (F x) v) - ∫ x, D x v ∂μ) := by
  have hleft : Measurable (fun v => p.mean (fun x => D (F x) v)) := by
    unfold FiniteProbabilityWeights.mean
    apply Finset.measurable_sum
    intro x _
    exact measurable_const.mul (hD.comp (measurable_const.prodMk measurable_id))
  exact hleft.sub hD.stronglyMeasurable.integral_prod_left'.measurable

theorem finiteSource_density_l1_of_uniform_bound {Ω X I : Type*} [Fintype Ω]
    [MeasurableSpace X] [Fintype I] (p : FiniteProbabilityWeights Ω) (F : Ω → X)
    (μ : Measure X) (S : Set X) (hF : ∀ x, F x ∈ S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    (D : X → (I → ℝ) → ℝ) {R ε : ℝ} (hR : 0 ≤ R)
    (hs : ∀ x ∈ S, ∀ v, R < ‖v‖ → D x v = 0)
    (hm : Measurable (fun v => p.mean (fun x => D (F x) v) - ∫ x, D x v ∂μ))
    (he : ∀ v, |p.mean (fun x => D (F x) v) - ∫ x, D x v ∂μ| ≤ ε) :
    Integrable (fun v => p.mean (fun x => D (F x) v) - ∫ x, D x v ∂μ) ∧
      (∫ v, |p.mean (fun x => D (F x) v) - ∫ x, D x v ∂μ|) ≤ ε*(2*R)^Fintype.card I := by
  let Δ := fun v => p.mean (fun x => D (F x) v) - ∫ x, D x v ∂μ
  have hz (v : I → ℝ) (hv : R < ‖v‖) : Δ v = 0 := by
    have hmean : p.mean (fun x => D (F x) v) = 0 := by
      have hfun : (fun x => D (F x) v) = fun _ => 0 := funext (fun x => hs _ (hF x) v hv)
      rw [hfun, p.mean_const]
    have hint : (∫ x, D x v ∂μ) = 0 :=
      integral_eq_zero_of_ae (hμ.mono (fun x hx => hs x hx v hv))
    exact sub_eq_zero.mpr (hmean.trans hint.symm)
  have hbound (v : I → ℝ) : ‖Δ v‖ ≤ (Metric.closedBall (0 : I → ℝ) R).indicator (fun _ => ε) v := by
    by_cases hv : v ∈ Metric.closedBall (0 : I → ℝ) R
    · rw [Set.indicator_of_mem hv]
      exact he v
    · have hv' : R < ‖v‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hv
      rw [Set.indicator_of_notMem hv, hz v hv', norm_zero]
  have hi : Integrable ((Metric.closedBall (0 : I → ℝ) R).indicator (fun _ => ε)) :=
    (integrableOn_const (isCompact_closedBall (0 : I → ℝ) R).measure_lt_top.ne).integrable_indicator measurableSet_closedBall
  refine ⟨hi.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hbound), ?_⟩
  exact integral_norm_le_box Δ hR hz (fun v _ => he v)

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights
open scoped Classical BigOperators NNReal

theorem mean_lipschitz_uniform {A X : Type*} [Fintype A] [PseudoMetricSpace X]
    (p : FiniteProbabilityWeights A) (f : A → X → ℝ) {L : ℝ≥0}
    (hf : ∀ a, LipschitzWith L (f a)) :
    LipschitzWith L (fun x => p.mean (fun a => f a x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    _ ≤ ∑ a, dist (p.weight a * f a x) (p.weight a * f a y) := dist_sum_sum_le _ _ _
    _ = ∑ a, p.weight a * dist (f a x) (f a y) := by
      simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (p.nonneg _)]
    _ ≤ ∑ a, p.weight a * ((L : ℝ) * dist x y) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left ((hf a).dist_le_mul _ _) (p.nonneg a))
    _ = _ := by rw [← Finset.sum_mul, p.total, one_mul]

theorem mean_lipschitz_uniform_emetric {A X : Type*} [Fintype A] [PseudoEMetricSpace X]
    (p : FiniteProbabilityWeights A) (f : A → X → ℝ) {L : ℝ≥0}
    (hf : ∀ a, LipschitzWith L (f a)) :
    LipschitzWith L (fun x => p.mean (fun a => f a x)) := by
  let w : A → ℝ≥0 := fun a => ⟨p.weight a, p.nonneg a⟩
  have hmul (a : A) : LipschitzWith (w a) (fun x : ℝ => p.weight a * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (p.nonneg a)]
    exact le_rfl
  have hsum (s : Finset A) :
      LipschitzWith (∑ a ∈ s, w a * L) (fun x => ∑ a ∈ s, p.weight a * f a x) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simpa only [Finset.sum_insert ha, Function.comp_def] using ((hmul a).comp (hf a)).add ih
  have hw : (∑ a, w a) = 1 := by
    apply NNReal.coe_injective
    change (↑(∑ a, w a) : ℝ) = 1
    rw [NNReal.coe_sum]
    exact p.total
  simpa only [← Finset.sum_mul, hw, one_mul, mean] using hsum Finset.univ

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ModelScoreComparison
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finite_model_test_difference {V I : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (A B : V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • J i) + e) {M η α β : ℝ}
    (hη : 0 ≤ η) (hc : (∑ i, ‖c i‖) ≤ M)
    (hatom : ∀ i, ‖A (J i) - B (J i)‖ ≤ η)
    (heA : ‖A e‖ ≤ α) (heB : ‖B e‖ ≤ β) :
    ‖A v - B v‖ ≤ M * η + α + β := by
  have hid : A v - B v = (∑ i, c i * (A (J i) - B (J i))) + (A e - B e) := by
    rw [hmodel, map_add, map_add, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    abel
  have hsum : ‖∑ i, c i * (A (J i) - B (J i))‖ ≤ M * η := by
    calc
      _ ≤ ∑ i, ‖c i * (A (J i) - B (J i))‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖c i‖ * η := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hatom i) (norm_nonneg _)
      _ = (∑ i, ‖c i‖) * η := (Finset.sum_mul _ _ _).symm
      _ ≤ M * η := mul_le_mul_of_nonneg_right hc hη
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add hsum
    ((norm_sub_le _ _).trans (add_le_add heA heB))).trans_eq (by ring))

theorem finite_model_score_transfer {V I : Type*} [AddCommGroup V] [Module ℂ V] [Fintype I]
    (A B : V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ)
    (hmodel : v = (∑ i, c i • J i) + e) {M η α β S : ℝ}
    (hη : 0 ≤ η) (hc : (∑ i, ‖c i‖) ≤ M)
    (hatom : ∀ i, ‖A (J i) - B (J i)‖ ≤ η)
    (heA : ‖A e‖ ≤ α) (heB : ‖B e‖ ≤ β) (hscore : S ≤ (B v).re) :
    S - (M * η + α + β) ≤ (A v).re := by
  have hnorm := finite_model_test_difference A B v e J c hmodel hη hc hatom heA heB
  have hre := (neg_le_abs ((A v - B v).re)).trans
    ((Complex.abs_re_le_norm _).trans hnorm)
  simp only [Complex.sub_re] at hre
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UnitExpansionCorrelation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_large_weighted_term {I : Type*} [Fintype I] (c z : I → ℂ)
    {delta M : ℝ} (hdelta : 0 < delta) (hM : 0 < M)
    (hc : (∑ i, ‖c i‖) ≤ M) (hsum : delta ≤ ‖∑ i, c i * z i‖) :
    ∃ i, delta / M ≤ ‖z i‖ := by
  classical
  have hI : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, norm_zero] at hsum
    linarith
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) hI
  refine ⟨i, (div_le_iff₀ hM).mpr ?_⟩
  calc
    delta ≤ ‖∑ j, c j * z j‖ := hsum
    _ ≤ ∑ j, ‖c j * z j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖c j‖ * ‖z i‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (norm_nonneg _)
    _ = (∑ j, ‖c j‖) * ‖z i‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ M * ‖z i‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖z i‖ * M := mul_comm _ _

theorem sum_pair_coefficient_norms_le {I : Type*} {J : I → Type*}
    [Fintype I] [∀ i, Fintype (J i)] (c : I → ℂ) (d : ∀ i, J i → ℂ)
    {C D : ℝ} (hD : 0 ≤ D) (hc : (∑ i, ‖c i‖) ≤ C)
    (hd : ∀ i, (∑ j, ‖d i j‖) ≤ D) :
    (∑ p : Sigma J, ‖c p.1 * d p.1 p.2‖) ≤ C * D := by
  rw [Fintype.sum_sigma]
  simp_rw [norm_mul, ← Finset.mul_sum]
  calc
    _ ≤ ∑ i, ‖c i‖ * D := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _))
    _ = (∑ i, ‖c i‖) * D := (Finset.sum_mul _ _ _).symm
    _ ≤ C * D := mul_le_mul_of_nonneg_right hc hD

theorem exists_large_weighted_pair {I : Type*} {J : I → Type*}
    [Fintype I] [∀ i, Fintype (J i)] (c : I → ℂ) (d z : ∀ i, J i → ℂ)
    {delta C D : ℝ} (hdelta : 0 < delta) (hC : 0 < C) (hD : 0 < D)
    (hc : (∑ i, ‖c i‖) ≤ C) (hd : ∀ i, (∑ j, ‖d i j‖) ≤ D)
    (hsum : delta ≤ ‖∑ i, ∑ j, (c i * d i j) * z i j‖) :
    ∃ i j, delta / (C * D) ≤ ‖z i j‖ := by
  obtain ⟨p, hp⟩ := exists_large_weighted_term
    (fun p : Sigma J => c p.1 * d p.1 p.2) (fun p => z p.1 p.2)
    hdelta (mul_pos hC hD) (sum_pair_coefficient_norms_le c d hD.le hc hd)
    (by simpa only [Fintype.sum_sigma] using hsum)
  exact ⟨p.1, p.2, hp⟩

theorem exists_large_weighted_pair_nonzero {I : Type*} {J : I → Type*}
    [Fintype I] [∀ i, Fintype (J i)] (c : I → ℂ) (d z : ∀ i, J i → ℂ)
    {delta C D : ℝ} (hdelta : 0 < delta) (hC : 0 < C) (hD : 0 < D)
    (hc : (∑ i, ‖c i‖) ≤ C) (hd : ∀ i, (∑ j, ‖d i j‖) ≤ D)
    (hsum : delta ≤ ‖∑ i, ∑ j, (c i * d i j) * z i j‖) :
    ∃ i j, c i ≠ 0 ∧ d i j ≠ 0 ∧ delta / (C * D) ≤ ‖z i j‖ := by
  classical
  let w := fun i j => if c i * d i j = 0 then 0 else z i j
  have he : ∀ i j, (c i * d i j) * w i j = (c i * d i j) * z i j := by
    intro i j
    dsimp only [w]
    split_ifs with h
    · simp only [h, zero_mul]
    · rfl
  obtain ⟨i, j, hj⟩ := exists_large_weighted_pair c d w hdelta hC hD hc hd
    (by simpa only [he] using hsum)
  have hn : c i * d i j ≠ 0 := by
    intro h
    have hpos := div_pos hdelta (mul_pos hC hD)
    simp only [w, h, ite_true, norm_zero] at hj
    exact (not_le_of_gt hpos) hj
  exact ⟨i, j, (mul_ne_zero_iff.mp hn).1, (mul_ne_zero_iff.mp hn).2,
    by simpa only [w, hn, ite_false] using hj⟩

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_correlating_components_on_finset {X I J : Type*} [Fintype I] [Fintype J]
    (s : Finset X) (hs : s.Nonempty) (U Q R : X → ℂ) (V : I → X → ℂ) (W : J → X → ℂ)
    {delta C D rho eta : ℝ} (hdelta : 0 < delta) (hC : 0 < C) (hD : 0 < D)
    (hrho : 0 ≤ rho) (_heta : 0 ≤ eta)
    (hI : (Fintype.card I : ℝ) ≤ C) (hJ : (Fintype.card J : ℝ) ≤ D)
    (hU : ∀ x ∈ s, ‖U x‖ ≤ 1) (hR : ∀ x ∈ s, ‖R x‖ ≤ 1)
    (hV : ∀ i x, x ∈ s → ‖V i x‖ ≤ 1)
    (hQa : ∀ x ∈ s, ‖Q x - ∑ i, V i x‖ ≤ rho)
    (hRa : ∀ x ∈ s, ‖R x - ∑ j, W j x‖ ≤ eta)
    (hsmall : rho + C * eta ≤ delta / 2)
    (hcorr : delta ≤ ‖𝔼 x ∈ s, U x * Q x * R x‖) :
    ∃ i j, (delta / 2) / (C * D) ≤ ‖𝔼 x ∈ s, U x * V i x * W j x‖ := by
  have hpoint (x : X) (hx : x ∈ s) :
      ‖U x * Q x * R x - ∑ i, ∑ j, U x * V i x * W j x‖ ≤ rho + C * eta := by
    have hsum : ‖∑ i, V i x‖ ≤ C := by
      apply (norm_sum_le _ _).trans
      exact (Finset.sum_le_sum (fun i _ => hV i x hx)).trans (by simpa using hI)
    have hid : U x * Q x * R x - ∑ i, ∑ j, U x * V i x * W j x =
        U x * (Q x - ∑ i, V i x) * R x +
          U x * (∑ i, V i x) * (R x - ∑ j, W j x) := by
      rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
      ring
    rw [hid]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · simp only [norm_mul]
      calc
        _ ≤ 1 * rho * 1 := mul_le_mul
          (mul_le_mul (hU x hx) (hQa x hx) (norm_nonneg _) (by norm_num))
          (hR x hx) (norm_nonneg _) (by positivity)
        _ = rho := by ring
    · simp only [norm_mul]
      calc
        _ ≤ 1 * C * eta := mul_le_mul
          (mul_le_mul (hU x hx) hsum (norm_nonneg _) (by norm_num))
          (hRa x hx) (norm_nonneg _) (by positivity)
        _ = C * eta := by ring
  have hsum : (𝔼 x ∈ s, ∑ i, ∑ j, U x * V i x * W j x) =
      ∑ i, ∑ j, 𝔼 x ∈ s, U x * V i x * W j x := by
    simp_rw [Finset.expect_sum_comm]
  have herr : ‖(𝔼 x ∈ s, U x * Q x * R x) -
      (∑ i, ∑ j, 𝔼 x ∈ s, U x * V i x * W j x)‖ ≤ delta / 2 := by
    rw [← hsum, ← Finset.expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans ((Finset.expect_le hs hpoint).trans hsmall)
  apply exists_large_weighted_pair (fun _ : I => (1 : ℂ)) (fun (_ : I) (_ : J) => (1 : ℂ))
    (fun i j => 𝔼 x ∈ s, U x * V i x * W j x) (by positivity) hC hD
  · simpa using hI
  · intro _
    simpa using hJ
  · simp only [one_mul]
    have htri := norm_add_le
      ((𝔼 x ∈ s, U x * Q x * R x) - (∑ i, ∑ j, 𝔼 x ∈ s, U x * V i x * W j x))
      (∑ i, ∑ j, 𝔼 x ∈ s, U x * V i x * W j x)
    rw [sub_add_cancel] at htri
    linarith

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem two_site_model_identity {G I : Type*} {J : I → Type*}
    [AddCommGroup G] [Fintype G] [Fintype I] [∀ i, Fintype (J i)]
    (a b ea U : G → ℂ) (Q : I → G → ℂ) (R : ∀ i, J i → G → ℂ)
    (eb : I → G → ℂ) (c : I → ℂ) (d : ∀ i, J i → ℂ)
    (ha : ∀ n, a n = (∑ i, c i * Q i n) + ea n)
    (hb : ∀ i n, b n = (∑ j, d i j * R i j n) + eb i n) (h : G) :
    (𝔼 n, U n * a n * b (n + h)) =
      (∑ i, ∑ j, (c i * d i j) * (𝔼 n, U n * Q i n * R i j (n + h))) +
      (𝔼 n, U n * ea n * b (n + h)) +
      (∑ i, c i * (𝔼 n, U n * Q i n * eb i (n + h))) := by
  have hpoint (n : G) : U n * a n * b (n + h) =
      (∑ i, ∑ j, (c i * d i j) * (U n * Q i n * R i j (n + h))) +
      U n * ea n * b (n + h) + (∑ i, c i * (U n * Q i n * eb i (n + h))) := by
    rw [ha n]
    calc
      _ = (∑ i, c i * (U n * Q i n * b (n + h))) + U n * ea n * b (n + h) := by
        simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = (∑ i, ((∑ j, (c i * d i j) * (U n * Q i n * R i j (n + h))) +
          c i * (U n * Q i n * eb i (n + h)))) + U n * ea n * b (n + h) := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [hb i (n + h)]
        simp only [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_add_distrib]; ring
  simp_rw [hpoint, Finset.expect_add_distrib, Finset.expect_sum_comm, ← Finset.mul_expect]

theorem two_site_model_error_bound {G I : Type*} {J : I → Type*}
    [AddCommGroup G] [Fintype G] [Fintype I] [∀ i, Fintype (J i)]
    (a b ea U : G → ℂ) (Q : I → G → ℂ) (R : ∀ i, J i → G → ℂ)
    (eb : I → G → ℂ) (c : I → ℂ) (d : ∀ i, J i → ℂ)
    (ha : ∀ n, a n = (∑ i, c i * Q i n) + ea n)
    (hb : ∀ i n, b n = (∑ j, d i j * R i j n) + eb i n)
    (h : G) {A : ℝ} {B : I → ℝ}
    (hfirst : ‖𝔼 n, U n * ea n * b (n + h)‖ ≤ A)
    (hsecond : ∀ i, ‖𝔼 n, U n * Q i n * eb i (n + h)‖ ≤ B i) :
    ‖(𝔼 n, U n * a n * b (n + h)) -
      (∑ i, ∑ j, (c i * d i j) * (𝔼 n, U n * Q i n * R i j (n + h)))‖ ≤
        A + ∑ i, ‖c i‖ * B i := by
  rw [two_site_model_identity a b ea U Q R eb c d ha hb h]
  rw [show ∀ x y z : ℂ, x + y + z - x = y + z by intros; ring]
  apply (norm_add_le _ _).trans
  apply add_le_add hfirst
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hsecond i) (norm_nonneg _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem complex_unit_vector_resolution {K : Type*} [Fintype K] (u : K → ℂ)
    (hu : ∑ k, ‖u k‖ ^ 2 = 1) (z : ℂ) : z = ∑ k, (z * star (u k)) * u k := by
  have hunit : (∑ k, star (u k) * u k) = (1 : ℂ) := by
    calc
      _ = ∑ k, ((‖u k‖ ^ 2 : ℝ) : ℂ) := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      _ = ((∑ k, ‖u k‖ ^ 2 : ℝ) : ℂ) := (Complex.ofReal_sum _ _).symm
      _ = 1 := by rw [hu, Complex.ofReal_one]
  rw [show (∑ k, (z * star (u k)) * u k) = z * ∑ k, star (u k) * u k by
    rw [Finset.mul_sum]; simp only [mul_assoc], hunit, mul_one]

theorem exists_unit_expansion_correlation {X K : Type*} {A : K → Type*}
    [Fintype K] [∀ k, Fintype (A k)] (s : Finset X)
    (f Q : X → ℂ) (P : K → X → ℂ) (c : ∀ k, A k → ℂ) (psi : ∀ k, A k → X → ℂ)
    (hunit : ∀ x ∈ s, ∑ k, ‖P k x‖ ^ 2 = 1)
    (hexp : ∀ k x, x ∈ s → Q x * star (P k x) = ∑ a, c k a * psi k a x)
    {rho D M : ℝ} (hrho : 0 < rho) (hD : 0 < D) (hM : 0 < M)
    (hcard : (Fintype.card K : ℝ) ≤ D) (hc : ∀ k, (∑ a, ‖c k a‖) ≤ M)
    (hcorr : rho ≤ ‖𝔼 x ∈ s, f x * Q x‖) :
    ∃ k a, rho / (D * M) ≤ ‖𝔼 x ∈ s, f x * P k x * psi k a x‖ := by
  have hpoint (x : X) (hx : x ∈ s) :
      f x * Q x = ∑ k, ∑ a, c k a * (f x * P k x * psi k a x) := by
    rw [complex_unit_vector_resolution (fun k => P k x) (hunit x hx) (Q x), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [hexp k x hx, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  have hmean : (𝔼 x ∈ s, f x * Q x) =
      ∑ k, ∑ a, c k a * (𝔼 x ∈ s, f x * P k x * psi k a x) := by
    calc
      _ = 𝔼 x ∈ s, ∑ k, ∑ a, c k a * (f x * P k x * psi k a x) :=
        Finset.expect_congr rfl hpoint
      _ = _ := by simp_rw [Finset.expect_sum_comm, ← Finset.mul_expect]
  apply exists_large_weighted_pair (fun _ : K => (1 : ℂ)) c
    (fun k a => 𝔼 x ∈ s, f x * P k x * psi k a x) hrho hD hM
  · simpa only [norm_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using hcard
  · exact hc
  · simpa only [one_mul, ← hmean] using hcorr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CorrelationDerivative
noncomputable section
namespace OAI

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

def multiplicativeDerivative (f : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (f (x + h))

noncomputable def gowersMoment : ℕ → (H → ℂ) → ℂ
  | 0, f => 𝔼 x, f x
  | j + 1, f => 𝔼 h, gowersMoment j (multiplicativeDerivative f h)

omit [AddCommGroup H] in
theorem expect_star (f : H → ℂ) : (𝔼 x, star (f x)) = star (𝔼 x, f x) := by
  simp [Fintype.expect_eq_sum_div_card]

omit [AddCommGroup H] in
theorem expect_re (f : H → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  simp [Fintype.expect_eq_sum_div_card]

omit [AddCommGroup H] in
theorem expect_im (f : H → ℂ) : (𝔼 x, f x).im = 𝔼 x, (f x).im := by
  simp [Fintype.expect_eq_sum_div_card]

theorem expect_translate (f : H → ℂ) (x : H) : (𝔼 h, f (x + h)) = 𝔼 h, f h := by
  exact Fintype.expect_equiv (Equiv.addLeft x) _ f (fun _ ↦ rfl)

omit [Fintype H] in
theorem multiplicativeDerivative_comm (f : H → ℂ) (h k : H) :
    multiplicativeDerivative (multiplicativeDerivative f h) k =
      multiplicativeDerivative (multiplicativeDerivative f k) h := by
  funext x
  simp only [multiplicativeDerivative, star_mul, star_star]
  rw [show x + k + h = x + h + k by abel]
  ring

theorem gowersMoment_one (f : H → ℂ) :
    gowersMoment 1 f = (𝔼 x, f x) * star (𝔼 x, f x) := by
  change (𝔼 h, 𝔼 x, f x * star (f (x + h))) = _
  rw [Finset.expect_comm]
  calc
    (𝔼 x, 𝔼 h, f x * star (f (x + h))) =
        𝔼 x, f x * star (𝔼 h, f h) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [← Finset.mul_expect, expect_translate (fun h ↦ star (f h)), expect_star]
    _ = _ := (Finset.expect_mul _ _ _).symm

theorem gowersMoment_re_nonneg (j : ℕ) (f : H → ℂ) :
    0 ≤ (gowersMoment (j + 1) f).re := by
  induction j generalizing f with
  | zero =>
    rw [gowersMoment_one]
    change 0 ≤ ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).re
    rw [Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  | succ j ih =>
    rw [gowersMoment, expect_re]
    exact Finset.expect_nonneg (fun h _ ↦ ih (multiplicativeDerivative f h))

theorem gowersMoment_im_zero (j : ℕ) (f : H → ℂ) :
    (gowersMoment (j + 1) f).im = 0 := by
  induction j generalizing f with
  | zero =>
    rw [gowersMoment_one]
    change ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).im = 0
    rw [Complex.mul_conj, Complex.ofReal_im]
  | succ j ih =>
    rw [gowersMoment, expect_im]
    exact Finset.expect_eq_zero (fun h _ ↦ ih (multiplicativeDerivative f h))

theorem gowersMoment_const_one (j : ℕ) : gowersMoment j (fun _ : H ↦ 1) = 1 := by
  induction j with
  | zero => simp [gowersMoment]
  | succ j ih =>
    change (𝔼 h : H, gowersMoment j (multiplicativeDerivative (fun _ : H ↦ 1) h)) = 1
    have hder (h : H) : multiplicativeDerivative (fun _ : H ↦ 1) h = (fun _ : H ↦ 1) := by
      funext x
      simp [multiplicativeDerivative]
    simp_rw [hder, ih]
    exact Fintype.expect_one (ι := H)

noncomputable def gowersNorm (j : ℕ) (f : H → ℂ) : ℝ :=
  (gowersMoment j f).re ^ (((2 ^ j : ℕ) : ℝ)⁻¹)

theorem gowersNorm_nonneg (j : ℕ) (f : H → ℂ) : 0 ≤ gowersNorm (j + 1) f :=
  Real.rpow_nonneg (gowersMoment_re_nonneg j f) _

theorem gowersNorm_pow (j : ℕ) (f : H → ℂ) :
    gowersNorm (j + 1) f ^ (2 ^ (j + 1)) = (gowersMoment (j + 1) f).re := by
  exact Real.rpow_inv_natCast_pow (n := 2 ^ (j + 1)) (gowersMoment_re_nonneg j f)
    (pow_ne_zero _ (by norm_num))

theorem gowersNorm_one (f : H → ℂ) : gowersNorm 1 f = ‖𝔼 x, f x‖ := by
  have hmoment : (gowersMoment 1 f).re = ‖𝔼 x, f x‖ ^ 2 := by
    rw [gowersMoment_one]
    change ((𝔼 x, f x) * starRingEnd ℂ (𝔼 x, f x)).re = _
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  unfold gowersNorm
  rw [hmoment]
  norm_num only [pow_one, Nat.cast_ofNat]
  simpa using Real.pow_rpow_inv_natCast (norm_nonneg (𝔼 x : H, f x))
    (by norm_num : (2 : ℕ) ≠ 0)

theorem gowersNorm_const_one (j : ℕ) : gowersNorm j (fun _ : H ↦ 1) = 1 := by
  simp [gowersNorm, gowersMoment_const_one]

theorem gowersNorm_derivative (j : ℕ) (f : H → ℂ) :
    gowersNorm (j + 2) f ^ (2 ^ (j + 2)) =
      𝔼 h, gowersNorm (j + 1) (multiplicativeDerivative f h) ^ (2 ^ (j + 1)) := by
  simp only [gowersNorm_pow]
  exact expect_re _

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

def conjugationPower : ℕ → (ℂ →+* ℂ)
  | 0 => RingHom.id ℂ
  | n + 1 => (starRingEnd ℂ).comp (conjugationPower n)

theorem conjugationPower_star (n : ℕ) (z : ℂ) :
    conjugationPower n (star z) = star (conjugationPower n z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change star (conjugationPower n (star z)) = star (star (conjugationPower n z))
    exact congrArg star ih

variable {H : Type*} [AddCommGroup H]

def cubeProduct (f : H → ℂ) (hs : List H) (x : H) : ℂ :=
  (hs.sublists'.map fun ks ↦ conjugationPower ks.length (f (x + ks.sum))).prod

@[simp] theorem cubeProduct_nil (f : H → ℂ) (x : H) : cubeProduct f [] x = f x := by
  simp [cubeProduct, conjugationPower]

theorem cubeProduct_cons (f : H → ℂ) (h : H) (hs : List H) (x : H) :
    cubeProduct f (h :: hs) x = cubeProduct f hs x * star (cubeProduct f hs (x + h)) := by
  simp only [cubeProduct, List.sublists'_cons, List.map_append, List.prod_append,
    List.map_map, Function.comp_def, List.length_cons, List.sum_cons,
    conjugationPower, RingHom.comp_apply]
  congr 1
  change _ = (starRingEnd ℂ) _
  rw [map_list_prod, List.map_map]
  simp only [Function.comp_def, add_assoc]

theorem cubeProduct_derivative (f : H → ℂ) (h : H) (hs : List H) (x : H) :
    cubeProduct (multiplicativeDerivative f h) hs x =
      cubeProduct f hs x * star (cubeProduct f hs (x + h)) := by
  induction hs generalizing x with
  | nil => simp [multiplicativeDerivative]
  | cons k hs ih =>
    simp only [cubeProduct_cons, ih, star_mul, star_star]
    rw [show x + k + h = x + h + k by abel]
    ring

theorem cubeProduct_cons_eq_derivative (f : H → ℂ) (h : H) (hs : List H) (x : H) :
    cubeProduct f (h :: hs) x = cubeProduct (multiplicativeDerivative f h) hs x := by
  rw [cubeProduct_cons, cubeProduct_derivative]

variable [Fintype H]

noncomputable def cubeAverage {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] :
    ℕ → (List H → M) → M
  | 0, F => F []
  | j + 1, F => 𝔼 h, cubeAverage j (fun hs ↦ F (h :: hs))

omit [AddCommGroup H] in

theorem cubeAverage_eq_expect_tuple {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (j : ℕ) (F : List H → M) :
    cubeAverage j F = 𝔼 h : Fin j → H, F (List.ofFn h) := by
  induction j generalizing F with
  | zero => simp [cubeAverage]
  | succ j ih =>
    rw [cubeAverage, expect_fin_cons]
    apply Finset.expect_congr rfl
    intro h hh
    rw [ih]
    apply Finset.expect_congr rfl
    intro hs hhs
    simp

omit [AddCommGroup H] in
theorem cubeAverage_re (j : ℕ) (F : List H → ℂ) :
    (cubeAverage j F).re = cubeAverage j (fun hs ↦ (F hs).re) := by
  simp only [cubeAverage_eq_expect_tuple, expect_re]

omit [AddCommGroup H] in
theorem cubeAverage_comm_expect {Ω : Type*} [Fintype Ω]
    {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M] (j : ℕ) (F : List H → Ω → M) :
    cubeAverage j (fun hs ↦ 𝔼 x, F hs x) = 𝔼 x, cubeAverage j (fun hs ↦ F hs x) := by
  simp only [cubeAverage_eq_expect_tuple]
  exact Finset.expect_comm _ _ _

omit [AddCommGroup H] in
theorem cubeAverage_norm_inner_sq_le (j : ℕ) (F G : List H → ℂ) :
    ‖cubeAverage j (fun hs ↦ F hs * star (G hs))‖ ^ 2 ≤
      cubeAverage j (fun hs ↦ ‖F hs‖ ^ 2) * cubeAverage j (fun hs ↦ ‖G hs‖ ^ 2) := by
  simp only [cubeAverage_eq_expect_tuple]
  exact norm_expect_mul_star_sq_le _ _

theorem gowersMoment_eq_cubeAverage (j : ℕ) (f : H → ℂ) :
    gowersMoment j f = cubeAverage j (fun hs ↦ 𝔼 x, cubeProduct f hs x) := by
  induction j generalizing f with
  | zero => simp [gowersMoment, cubeAverage]
  | succ j ih =>
    simp only [gowersMoment, cubeAverage, ih, cubeProduct_cons_eq_derivative]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem expect_pair_sub_real (F : G → ℝ) :
    (𝔼 h, 𝔼 k, F (h - k)) = 𝔼 d, F d := by
  rw [Finset.expect_comm]
  have hinner (k : G) : (𝔼 h, F (h - k)) = 𝔼 d, F d := by
    apply Fintype.expect_equiv (Equiv.addRight (-k))
    intro h
    simp only [Equiv.coe_addRight, sub_eq_add_neg]
  simp_rw [hinner]
  exact Fintype.expect_const _

theorem gowersNorm_pow_lower_of_pair_detector (j : ℕ) (v : G → ℂ)
    (C : G → G → ℝ) {alpha delta gamma : ℝ}
    (hdelta : 0 ≤ delta) (hgamma : 0 ≤ gamma)
    (hC : ∀ h k, C h k ≤ 1) (hmean : alpha ≤ 𝔼 h, 𝔼 k, C h k)
    (hdetect : ∀ h k, delta ≤ C h k →
      gamma ≤ gowersNorm (j + 1) (multiplicativeDerivative v (h - k))) :
    gamma ^ (2 ^ (j + 1)) * (alpha - delta) ≤
      gowersNorm (j + 2) v ^ (2 ^ (j + 2)) := by
  have hpoint (h k : G) :
      gamma ^ (2 ^ (j + 1)) * (C h k - delta) ≤
        gowersNorm (j + 1) (multiplicativeDerivative v (h - k)) ^ (2 ^ (j + 1)) := by
    by_cases hlarge : delta ≤ C h k
    · have hpow := pow_le_pow_left₀ hgamma (hdetect h k hlarge) (2 ^ (j + 1))
      have hsmall : C h k - delta ≤ 1 := by linarith [hC h k]
      exact (mul_le_of_le_one_right (pow_nonneg hgamma _) hsmall).trans hpow
    · have hleft : gamma ^ (2 ^ (j + 1)) * (C h k - delta) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hgamma _) (by linarith)
      exact hleft.trans (pow_nonneg (gowersNorm_nonneg j _) _)
  have h := Finset.expect_le_expect (fun h (_ : h ∈ (Finset.univ : Finset G)) =>
    Finset.expect_le_expect (fun k (_ : k ∈ (Finset.univ : Finset G)) => hpoint h k))
  simp_rw [← Finset.mul_expect, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty] at h
  rw [expect_pair_sub_real (fun a =>
    gowersNorm (j + 1) (multiplicativeDerivative v a) ^ (2 ^ (j + 1))),
    ← gowersNorm_derivative] at h
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hmean delta) (pow_nonneg hgamma _)).trans h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_quartic_diagonal_weights {N : ℕ} [NeZero N]
    (f : ZMod N → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (A : Fin 4 → (Fin 4 → ℤ) → ℂ) (hA : ∀ i x, ‖A i x‖ ≤ 1)
    (hAind : ∀ i x y, (∀ k, k ≠ i → x k = y k) → A i x = A i y) :
    ∃ B : Fin 4 → (Fin 4 → ℤ) → ℂ,
      (∀ i x, ‖B i x‖ ≤ 1) ∧
      (∀ i x y, (∀ k, k ≠ i → x k = y k) → B i x = B i y) ∧
      ∀ (x : Fin 4 → ℤ) (z : ℂ),
        (multiplicativeDerivative
          (multiplicativeDerivative (multiplicativeDerivative f (x 2 : ZMod N)) (x 3 : ZMod N))
          (x 0 : ZMod N) (x 1 : ZMod N) * z) * ∏ i, A i x =
        star (f ((x 1 + x 0 + x 2 + x 3 : ℤ) : ZMod N)) * z * ∏ i, B i x := by
  let c (x : Fin 4 → ℤ) : Fin 4 → ℂ :=
    ![f (x 1 : ZMod N) * star (f ((x 1 + x 2 : ℤ) : ZMod N)) *
        star (f ((x 1 + x 3 : ℤ) : ZMod N)) * f ((x 1 + x 2 + x 3 : ℤ) : ZMod N),
      1,
      star (f ((x 1 + x 0 : ℤ) : ZMod N)) * f ((x 1 + x 0 + x 3 : ℤ) : ZMod N),
      f ((x 1 + x 0 + x 2 : ℤ) : ZMod N)]
  let B (i : Fin 4) (x : Fin 4 → ℤ) := A i x * c x i
  have hc : ∀ i x, ‖c x i‖ ≤ 1 := by
    intro i x
    fin_cases i
    · change ‖f _ * star (f _) * star (f _) * f _‖ ≤ 1
      rw [norm_mul, norm_mul, norm_mul, norm_star, norm_star]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hf _)
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hf _)
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
    · change ‖(1 : ℂ)‖ ≤ 1
      simp only [norm_one, le_refl]
    · change ‖star (f _) * f _‖ ≤ 1
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)
    · exact hf _
  have hind : ∀ i x y, (∀ k, k ≠ i → x k = y k) → c x i = c y i := by
    intro i x y hxy
    fin_cases i
    · change f (x 1 : ZMod N) * star (f ((x 1 + x 2 : ℤ) : ZMod N)) *
          star (f ((x 1 + x 3 : ℤ) : ZMod N)) * f ((x 1 + x 2 + x 3 : ℤ) : ZMod N) =
        f (y 1 : ZMod N) * star (f ((y 1 + y 2 : ℤ) : ZMod N)) *
          star (f ((y 1 + y 3 : ℤ) : ZMod N)) * f ((y 1 + y 2 + y 3 : ℤ) : ZMod N)
      rw [hxy 1 (by decide), hxy 2 (by decide), hxy 3 (by decide)]
    · rfl
    · change star (f ((x 1 + x 0 : ℤ) : ZMod N)) * f ((x 1 + x 0 + x 3 : ℤ) : ZMod N) =
        star (f ((y 1 + y 0 : ℤ) : ZMod N)) * f ((y 1 + y 0 + y 3 : ℤ) : ZMod N)
      rw [hxy 0 (by decide), hxy 1 (by decide), hxy 3 (by decide)]
    · change f ((x 1 + x 0 + x 2 : ℤ) : ZMod N) = f ((y 1 + y 0 + y 2 : ℤ) : ZMod N)
      rw [hxy 0 (by decide), hxy 1 (by decide), hxy 2 (by decide)]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i x
    change ‖A i x * c x i‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA i x)).trans (hc i x)
  · intro i x y hxy
    change A i x * c x i = A i y * c y i
    rw [hAind i x y hxy, hind i x y hxy]
  · intro x z
    simp only [B, c, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, multiplicativeDerivative,
      star_mul, star_star, Int.cast_add]
    simp only [add_assoc, add_comm, add_left_comm]
    ring

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {Ω H : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)

noncomputable def complexMean (v : Ω → ℂ) : ℂ := ∑ x, (p.weight x : ℂ) * v x

theorem correlation_eq_complexMean (v w : Ω → ℂ) :
    p.correlation v w = p.complexMean (fun x => v x * star (w x)) := rfl

theorem complexMean_eq_correlation_one (v : Ω → ℂ) :
    p.complexMean v = p.correlation v (fun _ => 1) := by
  simp only [correlation, complexMean, star_one, mul_one]

theorem complexMean_mul_left (a : ℂ) (v : Ω → ℂ) :
    p.complexMean (fun x => a * v x) = a * p.complexMean v := by
  unfold complexMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem complexMean_re (v : Ω → ℂ) :
    (p.complexMean v).re = p.mean (fun x => (v x).re) := by
  simp [complexMean, mean, Complex.mul_re]

theorem norm_complexMean_sq_le (v : Ω → ℂ) :
    ‖p.complexMean v‖ ^ 2 ≤ p.mean (fun x => ‖v x‖ ^ 2) := by
  rw [p.complexMean_eq_correlation_one]
  have h := p.norm_correlation_sq_le v (fun _ => 1)
  simpa only [norm_one, one_pow, p.mean_const, mul_one] using h

theorem mean_norm_sq_le_one (v : Ω → ℂ) (hv : ∀ x, ‖v x‖ ≤ 1) :
    p.mean (fun x => ‖v x‖ ^ 2) ≤ 1 := by
  apply (p.mean_mono (fun x => ?_)).trans_eq (p.mean_const 1)
  nlinarith [hv x, norm_nonneg (v x)]

theorem norm_correlation_le_one (v w : Ω → ℂ)
    (hv : ∀ x, ‖v x‖ ≤ 1) (hw : ∀ x, ‖w x‖ ≤ 1) : ‖p.correlation v w‖ ≤ 1 := by
  have hcs := p.norm_correlation_sq_le v w
  have hprod := (mul_le_of_le_one_left (p.mean_nonneg (fun x => sq_nonneg ‖w x‖))
    (p.mean_norm_sq_le_one v hv)).trans (p.mean_norm_sq_le_one w hw)
  nlinarith [norm_nonneg (p.correlation v w)]

theorem correlation_mul_phases (v w : Ω → ℂ) (a b : ℂ) :
    p.correlation (fun x => a * v x) (fun x => b * w x) =
      (a * star b) * p.correlation v w := by
  unfold correlation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_mul]
  ring

theorem norm_correlation_mul_phases (v w : Ω → ℂ) {a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖p.correlation (fun x => a * v x) (fun x => b * w x)‖ = ‖p.correlation v w‖ := by
  rw [p.correlation_mul_phases, norm_mul, norm_mul, norm_star, ha, hb, one_mul, one_mul]

variable [Fintype H]

theorem complexMean_average (v : H → Ω → ℂ) :
    p.complexMean (fun x => 𝔼 h, v h x) = 𝔼 h, p.complexMean (v h) := by
  unfold complexMean
  simp_rw [Finset.mul_expect]
  exact (Finset.expect_sum_comm _ _ _).symm

theorem correlation_average_left (v : H → Ω → ℂ) (w : Ω → ℂ) :
    p.correlation (fun x => 𝔼 h, v h x) w = 𝔼 h, p.correlation (v h) w := by
  unfold correlation
  simp_rw [Finset.expect_mul, Finset.mul_expect]
  exact (Finset.expect_sum_comm _ _ _).symm

theorem correlation_average_right (v : Ω → ℂ) (w : H → Ω → ℂ) :
    p.correlation v (fun x => 𝔼 h, w h x) = 𝔼 h, p.correlation v (w h) := by
  unfold correlation
  simp_rw [← expect_star, Finset.mul_expect]
  exact (Finset.expect_sum_comm _ _ _).symm

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def finiteWeightedTest {Ω T : Type*} [Fintype T]
    (ψ : T → Ω) (w : T → ℂ) : (Ω → ℂ) →ₗ[ℂ] ℂ where
  toFun v := 𝔼 t, w t * v (ψ t)
  map_add' v z := by simp only [Pi.add_apply, mul_add, Finset.expect_add_distrib]
  map_smul' c v := by
    change (𝔼 t, w t * (c * v (ψ t))) = c * (𝔼 t, w t * v (ψ t))
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro t _
    ring

theorem finiteWeightedTest_real {Ω T : Type*} [Fintype T]
    (ψ : T → Ω) (w : T → ℝ) (v : Ω → ℝ) :
    (finiteWeightedTest ψ (fun t => (w t : ℂ)) (fun x => (v x : ℂ))).re =
      𝔼 t, w t * v (ψ t) := by
  change (𝔼 t, (w t : ℂ) * (v (ψ t) : ℂ)).re = _
  rw [expect_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

theorem finite_weighted_model_score_transfer {Ω T U I : Type*}
    [Fintype T] [Fintype U] [Fintype I]
    (ψ : T → Ω) (φ : U → Ω) (w : T → ℝ) (z : U → ℝ)
    (v : Ω → ℝ) (e : Ω → ℂ) (J : I → Ω → ℂ) (c : I → ℂ)
    (hmodel : (fun x => (v x : ℂ)) = (∑ i, c i • J i) + e) {M η α β S : ℝ}
    (hη : 0 ≤ η) (hc : (∑ i, ‖c i‖) ≤ M)
    (hatom : ∀ i, ‖(𝔼 t, (w t : ℂ) * J i (ψ t)) - (𝔼 u, (z u : ℂ) * J i (φ u))‖ ≤ η)
    (heA : ‖𝔼 t, (w t : ℂ) * e (ψ t)‖ ≤ α)
    (heB : ‖𝔼 u, (z u : ℂ) * e (φ u)‖ ≤ β)
    (hscore : S ≤ 𝔼 u, z u * v (φ u)) :
    S - (M * η + α + β) ≤ 𝔼 t, w t * v (ψ t) := by
  have h := finite_model_score_transfer
    (finiteWeightedTest ψ (fun t => (w t : ℂ))) (finiteWeightedTest φ (fun u => (z u : ℂ)))
    (fun x => (v x : ℂ)) e J c hmodel hη hc hatom heA heB
    (by simpa only [finiteWeightedTest_real] using hscore)
  simpa only [finiteWeightedTest_real] using h

end Erdos3

end

section

open scoped BigOperators

namespace Erdos3

variable {H : Type*} [AddCommGroup H] [Fintype H]

def crossDerivative (f g : H → ℂ) (h : H) : H → ℂ :=
  fun x ↦ f x * star (g (x + h))

omit [Fintype H] in
@[simp] theorem crossDerivative_self (f : H → ℂ) (h : H) :
    crossDerivative f f h = multiplicativeDerivative f h := rfl

omit [Fintype H] in
theorem cubeProduct_crossDerivative (f g : H → ℂ) (h : H) (hs : List H) (x : H) :
    cubeProduct (crossDerivative f g h) hs x =
      cubeProduct f hs x * star (cubeProduct g hs (x + h)) := by
  induction hs generalizing x with
  | nil => simp [crossDerivative]
  | cons k hs ih =>
    simp only [cubeProduct_cons, ih, star_mul, star_star]
    rw [show x + k + h = x + h + k by abel]
    ring

theorem expect_crossDerivative (f g : H → ℂ) :
    (𝔼 h, 𝔼 x, crossDerivative f g h x) = (𝔼 x, f x) * star (𝔼 x, g x) := by
  change (𝔼 h, 𝔼 x, f x * star (g (x + h))) = _
  rw [Finset.expect_comm]
  calc
    (𝔼 x, 𝔼 h, f x * star (g (x + h))) = 𝔼 x, f x * star (𝔼 y, g y) := by
      apply Finset.expect_congr rfl
      intro x hx
      rw [← Finset.mul_expect, expect_translate (fun y ↦ star (g y)), expect_star]
    _ = _ := (Finset.expect_mul _ _ _).symm

theorem expect_gowersMoment_crossDerivative (j : ℕ) (f g : H → ℂ) :
    (𝔼 h, gowersMoment j (crossDerivative f g h)) =
      cubeAverage j (fun hs ↦ (𝔼 x, cubeProduct f hs x) * star (𝔼 x, cubeProduct g hs x)) := by
  simp only [gowersMoment_eq_cubeAverage]
  rw [← cubeAverage_comm_expect]
  simp_rw [cubeProduct_crossDerivative]
  have hpoint : ∀ hs : List H,
      (𝔼 h, 𝔼 x, cubeProduct f hs x * star (cubeProduct g hs (x + h))) =
        (𝔼 x, cubeProduct f hs x) * star (𝔼 x, cubeProduct g hs x) := by
    intro hs
    exact expect_crossDerivative (cubeProduct f hs) (cubeProduct g hs)
  simp_rw [hpoint]

theorem mul_star_re_eq_norm_sq (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
  change (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem gowersMoment_eq_average_square (j : ℕ) (f : H → ℂ) :
    (gowersMoment (j + 1) f).re =
      cubeAverage j (fun hs ↦ ‖𝔼 x, cubeProduct f hs x‖ ^ 2) := by
  have h := congrArg Complex.re (expect_gowersMoment_crossDerivative j f f)
  change (𝔼 h, gowersMoment j (multiplicativeDerivative f h)).re = _
  simpa only [crossDerivative_self, cubeAverage_re,
    mul_star_re_eq_norm_sq] using h

theorem norm_expect_gowersMoment_crossDerivative_sq_le (j : ℕ) (f g : H → ℂ) :
    ‖𝔼 h, gowersMoment j (crossDerivative f g h)‖ ^ 2 ≤
      (gowersMoment (j + 1) f).re * (gowersMoment (j + 1) g).re := by
  rw [expect_gowersMoment_crossDerivative,
    gowersMoment_eq_average_square, gowersMoment_eq_average_square]
  exact cubeAverage_norm_inner_sq_le j _ _

theorem expect_cross_gowersNorm_pow_le (j : ℕ) (f g : H → ℂ) :
    (𝔼 h, gowersNorm (j + 1) (crossDerivative f g h) ^ (2 ^ (j + 1))) ≤
      (gowersNorm (j + 2) f * gowersNorm (j + 2) g) ^ (2 ^ (j + 1)) := by
  let A := 𝔼 h, gowersNorm (j + 1) (crossDerivative f g h) ^ (2 ^ (j + 1))
  let B := (gowersNorm (j + 2) f * gowersNorm (j + 2) g) ^ (2 ^ (j + 1))
  have hA : 0 ≤ A := Finset.expect_nonneg (fun h _ ↦
    pow_nonneg (gowersNorm_nonneg j _) _)
  have hB : 0 ≤ B := pow_nonneg
    (mul_nonneg (gowersNorm_nonneg (j + 1) f) (gowersNorm_nonneg (j + 1) g)) _
  have hnorm : A ≤ ‖𝔼 h, gowersMoment (j + 1) (crossDerivative f g h)‖ := by
    dsimp [A]
    simp only [gowersNorm_pow, ← expect_re]
    exact Complex.re_le_norm _
  have hpower : (gowersMoment (j + 2) f).re * (gowersMoment (j + 2) g).re = B ^ 2 := by
    dsimp [B]
    rw [← gowersNorm_pow, ← gowersNorm_pow, ← mul_pow, ← pow_mul]
    congr 1
  have hsq : A ^ 2 ≤ B ^ 2 := (pow_le_pow_left₀ hA hnorm 2).trans
    ((norm_expect_gowersMoment_crossDerivative_sq_le (j + 1) f g).trans_eq hpower)
  change A ≤ B
  nlinarith

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {J : Type*} [Fintype J] [DecidableEq J] {Ω : J → Type*} [∀ j, Fintype (Ω j)]

noncomputable def pi (p : ∀ j, FiniteProbabilityWeights (Ω j)) :
    FiniteProbabilityWeights (∀ j, Ω j) := by
  classical
  exact {
    weight := fun x => ∏ j, (p j).weight (x j)
    nonneg := fun x => Finset.prod_nonneg (fun j _ => (p j).nonneg (x j))
    total := by
      calc
        _ = ∏ j, ∑ x, (p j).weight x := (Fintype.prod_sum _).symm
        _ = ∏ _j : J, (1 : ℝ) := Finset.prod_congr rfl (fun j _ => (p j).total)
        _ = 1 := by simp }

theorem complexMean_pi_product (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (v : ∀ j, Ω j → ℂ) :
    (pi p).complexMean (fun x => ∏ j, v j (x j)) = ∏ j, (p j).complexMean (v j) := by
  classical
  change (∑ x : ∀ j, Ω j, ((∏ j, (p j).weight (x j) : ℝ) : ℂ) * (∏ j, v j (x j))) =
    ∏ j, ∑ x, ((p j).weight x : ℂ) * v j x
  simp_rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j (x : Ω j) => ((p j).weight x : ℂ) * v j x)).symm

theorem correlation_pi_product (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (v w : ∀ j, Ω j → ℂ) :
    (pi p).correlation (fun x => ∏ j, v j (x j)) (fun x => ∏ j, w j (x j)) =
      ∏ j, (p j).correlation (v j) (w j) := by
  classical
  change (pi p).complexMean (fun x => (∏ j, v j (x j)) * star (∏ j, w j (x j))) =
    ∏ j, (p j).complexMean (fun x => v j x * star (w j x))
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  exact complexMean_pi_product p (fun j x => v j x * star (w j x))

end Erdos3.FiniteProbabilityWeights

end

section

open scoped BigOperators

namespace Erdos3

theorem density_large_values_of_expect {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (a : Ω → ℝ) {r B : ℝ} (hr : 0 ≤ r) (hB : 0 < B)
    (ha : ∀ x, a x ≤ B) (hmean : r ≤ 𝔼 x, a x) :
    r / (2 * B) ≤ 𝔼 x, if r / 2 ≤ a x then (1 : ℝ) else 0 := by
  classical
  have hpoint (x : Ω) : a x ≤ r / 2 + B * (if r / 2 ≤ a x then (1 : ℝ) else 0) := by
    split_ifs with hx
    · simp only [mul_one]
      linarith [ha x]
    · simp only [mul_zero, add_zero]
      exact (lt_of_not_ge hx).le
  have hsum := Finset.expect_le_expect (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => hpoint x)
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at hsum
  apply (div_le_iff₀ (by positivity : 0 < 2 * B)).mpr
  nlinarith

variable {H : Type*} [AddCommGroup H] [Fintype H]

theorem correlation_sq_eq_expect_derivative (f u : H → ℂ) :
    ‖finiteCorrelation Finset.univ f u‖ ^ 2 =
      𝔼 h, (finiteCorrelation Finset.univ
        (multiplicativeDerivative f h) (multiplicativeDerivative u h)).re := by
  calc
    _ = (gowersMoment 1 (fun x => f x * star (u x))).re := by
      rw [gowersMoment_one, mul_star_re_eq_norm_sq]
      rfl
    _ = _ := by
      rw [gowersMoment, expect_re]
      apply Finset.expect_congr rfl
      intro h _
      congr 1
      change (𝔼 x, multiplicativeDerivative (fun x => f x * star (u x)) h x) = _
      apply Finset.expect_congr rfl
      intro x _
      simp only [multiplicativeDerivative, star_mul, star_star]
      ring

theorem correlation_sq_le_expect_norm_derivative (f u : H → ℂ) :
    ‖finiteCorrelation Finset.univ f u‖ ^ 2 ≤
      𝔼 h, ‖finiteCorrelation Finset.univ
        (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖ := by
  rw [correlation_sq_eq_expect_derivative]
  exact Finset.expect_le_expect (fun _ _ => Complex.re_le_norm _)

theorem norm_derivativeCorrelation_le (f u : H → ℂ) {B : ℝ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ B) (h : H) :
    ‖finiteCorrelation Finset.univ
      (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖ ≤ B ^ 2 := by
  apply norm_finiteCorrelation_le Finset.univ_nonempty
  · intro x _
    simpa only [multiplicativeDerivative, norm_mul, norm_star, one_mul] using
      mul_le_mul (hf x) (hf (x + h)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  · intro x _
    have hB : 0 ≤ B := (norm_nonneg (u x)).trans (hu x)
    simpa only [multiplicativeDerivative, norm_mul, norm_star, pow_two] using
      mul_le_mul (hu x) (hu (x + h)) (norm_nonneg _) hB

theorem density_correlating_derivatives (f u : H → ℂ) {ρ B : ℝ}
    (hρ : 0 ≤ ρ) (hB : 0 < B) (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, ‖u x‖ ≤ B)
    (hcorr : ρ ≤ ‖finiteCorrelation Finset.univ f u‖) :
    ρ ^ 2 / (2 * B ^ 2) ≤
      𝔼 h, if ρ ^ 2 / 2 ≤ ‖finiteCorrelation Finset.univ
        (multiplicativeDerivative f h) (multiplicativeDerivative u h)‖ then (1 : ℝ) else 0 := by
  apply density_large_values_of_expect _ (sq_nonneg ρ) (sq_pos_of_pos hB)
    (norm_derivativeCorrelation_le f u hf hu)
  exact (pow_le_pow_left₀ hρ hcorr 2).trans (correlation_sq_le_expect_norm_derivative f u)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueRefinedPeriod
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem integerMatrixImage_index {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) :
    A.mulVecLin.range.toAddSubgroup.index = A.det.natAbs := by
  let e := LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hA)
  have h := Submodule.natAbs_det_equiv A.mulVecLin.range e
  have he : A.mulVecLin.range.subtype.comp e.toLinearMap = A.mulVecLin := by
    ext x i
    rfl
  change (LinearMap.det (A.mulVecLin.range.subtype.comp e.toLinearMap)).natAbs = _ at h
  rw [he] at h
  rw [← Matrix.toLin'_apply', LinearMap.det_toLin'] at h
  exact h.symm

theorem integerMatrixImage_det_smul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (y : I → ℤ) : A.det • y ∈ A.mulVecLin.range := by
  refine ⟨A.adjugate *ᵥ y, ?_⟩
  change A *ᵥ (A.adjugate *ᵥ y) = A.det • y
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem integerMatrixImage_multiple_smul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) {m : ℤ} (hm : A.det ∣ m) (y : I → ℤ) :
    m • y ∈ A.mulVecLin.range := by
  obtain ⟨r, rfl⟩ := hm
  simpa only [smul_smul, mul_comm] using
    A.mulVecLin.range.smul_mem r (integerMatrixImage_det_smul A y)

theorem integerMatrixImage_natAbs_smul {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℤ) (y : I → ℤ) : (A.det.natAbs : ℤ) • y ∈ A.mulVecLin.range :=
  integerMatrixImage_multiple_smul A Int.dvd_natAbs_self y

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

def pivotFreeLattice {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) : Submodule ℤ (J → ℤ) :=
  A.mulVecLin.range.comap B.mulVecLin

def pivotFullImage {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) : Submodule ℤ (I → ℤ) :=
  A.mulVecLin.range ⊔ B.mulVecLin.range

def pivotFreeAdmissible {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (v : I → ℤ) (y : J → ℤ) : Prop :=
  v - B *ᵥ y ∈ A.mulVecLin.range

theorem pivotFreeAdmissible_iff {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (v : I → ℤ) (y : J → ℤ) :
    pivotFreeAdmissible A B v y ↔ ∃ x : I → ℤ, A *ᵥ x + B *ᵥ y = v := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (eq_sub_iff_add_eq).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (eq_sub_iff_add_eq).mpr hx⟩

theorem pivotFreeAdmissible_coset {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (v : I → ℤ)
    {y₀ : J → ℤ} (hy₀ : pivotFreeAdmissible A B v y₀) (y : J → ℤ) :
    pivotFreeAdmissible A B v y ↔ y - y₀ ∈ pivotFreeLattice A B := by
  change v - B *ᵥ y ∈ A.mulVecLin.range ↔ B *ᵥ (y - y₀) ∈ A.mulVecLin.range
  rw [Matrix.mulVec_sub]
  constructor
  · intro hy
    convert A.mulVecLin.range.sub_mem hy₀ hy using 1
    abel
  · intro hy
    convert A.mulVecLin.range.sub_mem hy₀ hy using 1
    abel

theorem pivotFullImage_iff {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (v : I → ℤ) :
    v ∈ pivotFullImage A B ↔ ∃ x : I → ℤ, ∃ y : J → ℤ, A *ᵥ x + B *ᵥ y = v := by
  rw [pivotFullImage, Submodule.mem_sup]
  constructor
  · rintro ⟨a, ⟨x, rfl⟩, b, ⟨y, rfl⟩, he⟩
    exact ⟨x, y, he⟩
  · rintro ⟨x, y, he⟩
    exact ⟨A *ᵥ x, ⟨x, rfl⟩, B *ᵥ y, ⟨y, rfl⟩, he⟩

noncomputable def pivotIntegerFiberEquiv {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) (v : I → ℤ) :
    {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v} ≃
      {y : J → ℤ // pivotFreeAdmissible A B v y} where
  toFun p := ⟨p.val.2, (pivotFreeAdmissible_iff A B v p.val.2).mpr ⟨p.val.1, p.property⟩⟩
  invFun y := ⟨⟨(pivotFreeAdmissible_iff A B v y.val).mp y.property |>.choose, y.val⟩,
    (pivotFreeAdmissible_iff A B v y.val).mp y.property |>.choose_spec⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Matrix.mulVec_injective_of_det_ne_zero hA
      have h := (pivotFreeAdmissible_iff A B v p.val.2).mp
        ((pivotFreeAdmissible_iff A B v p.val.2).mpr ⟨p.val.1, p.property⟩) |>.choose_spec
      exact add_right_cancel (h.trans p.property.symm)
    · rfl
  right_inv _ := rfl

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

theorem pivotFreeLattice_index_mul {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) :
    (pivotFreeLattice A B).toAddSubgroup.index * (pivotFullImage A B).toAddSubgroup.index =
      A.det.natAbs := by
  rw [← integerMatrixImage_index A hA]
  unfold pivotFreeLattice pivotFullImage
  rw [Submodule.sup_toAddSubgroup]
  change (A.mulVecLin.range.toAddSubgroup.comap B.mulVecLin.toAddMonoidHom).index *
    (A.mulVecLin.range.toAddSubgroup ⊔ B.mulVecLin.toAddMonoidHom.range).index = _
  rw [AddSubgroup.index_comap]
  rw [← AddSubgroup.relIndex_sup_left]
  exact AddSubgroup.relIndex_mul_index le_sup_left

def integerScalarLattice (J : Type*) [Fintype J] (m : ℤ) : Submodule ℤ (J → ℤ) :=
  (m • (LinearMap.id : (J → ℤ) →ₗ[ℤ] (J → ℤ))).range

theorem integerScalarLattice_mem {J : Type*} [Fintype J] (m : ℤ) (y : J → ℤ) :
    y ∈ integerScalarLattice J m ↔ ∃ z : J → ℤ, m • z = y := Iff.rfl

theorem integerScalarLattice_index {J : Type*} [Fintype J] [DecidableEq J]
    {m : ℤ} (hm : m ≠ 0) :
    (integerScalarLattice J m).toAddSubgroup.index = m.natAbs ^ Fintype.card J := by
  have hM : (m • (1 : Matrix J J ℤ)).det ≠ 0 := by
    simp only [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hm
  have hi := integerMatrixImage_index (m • (1 : Matrix J J ℤ)) hM
  have he : (m • (1 : Matrix J J ℤ)).mulVecLin = m • LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (m • (1 : Matrix J J ℤ)) *ᵥ x = m • x
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [he, Matrix.det_smul, Matrix.det_one, mul_one, Int.natAbs_pow] at hi
  exact hi

theorem integerScalarLattice_le_pivotFreeLattice {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) {m : ℤ} (hm : A.det ∣ m) :
    integerScalarLattice J m ≤ pivotFreeLattice A B := by
  rintro y ⟨z, rfl⟩
  change B *ᵥ (m • z) ∈ A.mulVecLin.range
  rw [Matrix.mulVec_smul]
  exact integerMatrixImage_multiple_smul A hm (B *ᵥ z)

theorem pivot_residue_index_identity {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    {m : ℤ} (hm : m ≠ 0) (hdiv : A.det ∣ m) :
    (integerScalarLattice J m).toAddSubgroup.relIndex (pivotFreeLattice A B).toAddSubgroup *
      A.det.natAbs = m.natAbs ^ Fintype.card J * (pivotFullImage A B).toAddSubgroup.index := by
  have hsub : (integerScalarLattice J m).toAddSubgroup ≤ (pivotFreeLattice A B).toAddSubgroup :=
    integerScalarLattice_le_pivotFreeLattice A B hdiv
  have hr := AddSubgroup.relIndex_mul_index hsub
  rw [integerScalarLattice_index hm] at hr
  rw [← pivotFreeLattice_index_mul A hA B, ← mul_assoc, hr]

end Erdos3

end

section

namespace Erdos3

def integerLatticeResidue {J : Type*} [Fintype J]
    (L : Submodule ℤ (J → ℤ)) (m : ℤ) :=
  L.toAddSubgroup ⧸ (integerScalarLattice J m).toAddSubgroup.addSubgroupOf L.toAddSubgroup

@[instance_reducible] noncomputable def integerLatticeResidueFintype {J : Type*}
    [Fintype J] [DecidableEq J]
    (L : Submodule ℤ (J → ℤ)) {m : ℤ} (hm : m ≠ 0) :
    Fintype (integerLatticeResidue L m) := by
  let : (integerScalarLattice J m).toAddSubgroup.FiniteIndex :=
    ⟨by rw [integerScalarLattice_index hm]; exact pow_ne_zero _ (Int.natAbs_ne_zero.mpr hm)⟩
  unfold integerLatticeResidue
  exact Fintype.ofFinite _

theorem integerLatticeResidue_card {J : Type*} [Fintype J]
    (L : Submodule ℤ (J → ℤ)) (m : ℤ) :
    Nat.card (integerLatticeResidue L m) =
      (integerScalarLattice J m).toAddSubgroup.relIndex L.toAddSubgroup := rfl

noncomputable def integerScalarPeriodEquiv {J : Type*} [Fintype J]
    (L : Submodule ℤ (J → ℤ)) {m : ℤ} (hm : m ≠ 0)
    (hL : integerScalarLattice J m ≤ L) :
    (J → ℤ) ≃ (integerScalarLattice J m).toAddSubgroup.addSubgroupOf L.toAddSubgroup where
  toFun z := ⟨⟨m • z, hL ⟨z, rfl⟩⟩, ⟨z, rfl⟩⟩
  invFun z := z.property.choose
  left_inv z := by
    funext j
    apply mul_left_cancel₀ hm
    exact congrFun (Exists.choose_spec (show ∃ w : J → ℤ, m • w = m • z from ⟨z, rfl⟩)) j
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact z.property.choose_spec

theorem integerScalarPeriodEquiv_apply {J : Type*} [Fintype J]
    (L : Submodule ℤ (J → ℤ)) {m : ℤ} (hm : m ≠ 0)
    (hL : integerScalarLattice J m ≤ L) (z : J → ℤ) :
    (((integerScalarPeriodEquiv L hm hL z).val).val) = m • z := rfl

noncomputable def additiveResidueEquiv {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) : G ≃ (G ⧸ H) × H where
  toFun x := ⟨(x : G ⧸ H), ⟨x - Quotient.out (x : G ⧸ H),
    QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq' _).symm⟩⟩
  invFun p := p.1.out + p.2.val
  left_inv x := by simp
  right_inv := by
    rintro ⟨r, n⟩
    have h : ((r.out + n.val : G) : G ⧸ H) = r := by
      calc
        _ = (r.out : G ⧸ H) := QuotientAddGroup.eq_iff_sub_mem.mpr (by simp)
        _ = r := Quotient.out_eq' r
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change r.out + n.val - Quotient.out ((r.out + n.val : G) : G ⧸ H) = n.val
      rw [h]
      simp

noncomputable def integerLatticeResidueEquiv {J : Type*} [Fintype J]
    (L : Submodule ℤ (J → ℤ)) {m : ℤ} (hm : m ≠ 0)
    (hL : integerScalarLattice J m ≤ L) :
    L ≃ integerLatticeResidue L m × (J → ℤ) :=
  (additiveResidueEquiv _).trans
    (Equiv.prodCongr (Equiv.refl _) (integerScalarPeriodEquiv L hm hL).symm)

theorem integerLatticeResidueEquiv_symm_apply {J : Type*} [Fintype J]
    (L : Submodule ℤ (J → ℤ)) {m : ℤ} (hm : m ≠ 0)
    (hL : integerScalarLattice J m ≤ L) (r : integerLatticeResidue L m) (z : J → ℤ) :
    ((integerLatticeResidueEquiv L hm hL).symm (r, z)).val = r.out.val + m • z := by
  rfl

end Erdos3

end

section

namespace Erdos3

def integerResidueMap (I : Type*) (m : ℕ) : (I → ℤ) →ₗ[ℤ] (I → ZMod m) where
  toFun v i := v i
  map_add' v w := by ext i; simp
  map_smul' r v := by ext i; simp

theorem integerResidueMap_apply {I : Type*} (m : ℕ) (v : I → ℤ) (i : I) :
    integerResidueMap I m v i = (v i : ZMod m) := rfl

theorem integerResidueMap_surjective (I : Type*) (m : ℕ) :
    Function.Surjective (integerResidueMap I m) := by
  intro v
  choose z hz using fun i => ZMod.intCast_surjective (v i)
  exact ⟨z, funext hz⟩

theorem integerResidueMap_ker (I : Type*) [Fintype I] (m : ℕ) :
    LinearMap.ker (integerResidueMap I m) = integerScalarLattice I (m : ℤ) := by
  ext v
  rw [LinearMap.mem_ker, integerScalarLattice_mem]
  constructor
  · intro hv
    have hd : ∀ i, (m : ℤ) ∣ v i := fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) m).mp (congrFun hv i)
    choose z hz using hd
    exact ⟨z, funext fun i => (hz i).symm⟩
  · rintro ⟨z, rfl⟩
    ext i
    change (((m : ℤ) * z i : ℤ) : ZMod m) = 0
    simp

theorem integerResidueMap_eq_iff {I : Type*} (m : ℕ) (v w : I → ℤ) :
    integerResidueMap I m v = integerResidueMap I m w ↔
      ∀ i, v i % (m : ℤ) = w i % (m : ℤ) := by
  constructor
  · intro h i
    exact (ZMod.intCast_eq_intCast_iff' (v i) (w i) m).mp (congrFun h i)
  · intro h
    exact funext fun i => (ZMod.intCast_eq_intCast_iff' (v i) (w i) m).mpr (h i)

end Erdos3

end

section

namespace Erdos3

open scoped Matrix ENNReal

def pivotAdmissibleLatticeEquiv {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℤ) (B : Matrix I J ℤ) (v : I → ℤ)
    (y₀ : J → ℤ) (hy₀ : pivotFreeAdmissible A B v y₀) :
    {y : J → ℤ // pivotFreeAdmissible A B v y} ≃ pivotFreeLattice A B where
  toFun y := ⟨y.val - y₀, (pivotFreeAdmissible_coset A B v hy₀ y.val).mp y.property⟩
  invFun z := ⟨y₀ + z.val, (pivotFreeAdmissible_coset A B v hy₀ _).mpr (by
    simpa only [add_sub_cancel_left] using z.property)⟩
  left_inv y := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp

noncomputable def pivotFiberGridEquiv {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) (v : I → ℤ)
    (y₀ : J → ℤ) (hy₀ : pivotFreeAdmissible A B v y₀)
    {m : ℤ} (hm : m ≠ 0) (hdiv : A.det ∣ m) :
    {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v} ≃
      integerLatticeResidue (pivotFreeLattice A B) m × (J → ℤ) :=
  (pivotIntegerFiberEquiv A hA B v).trans ((pivotAdmissibleLatticeEquiv A B v y₀ hy₀).trans
    (integerLatticeResidueEquiv (pivotFreeLattice A B) hm
      (integerScalarLattice_le_pivotFreeLattice A B hdiv)))

theorem pivotFiberGridEquiv_free {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) (v : I → ℤ)
    (y₀ : J → ℤ) (hy₀ : pivotFreeAdmissible A B v y₀)
    {m : ℤ} (hm : m ≠ 0) (hdiv : A.det ∣ m)
    (r : integerLatticeResidue (pivotFreeLattice A B) m) (z : J → ℤ) :
    ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm (r, z)).val.2 =
      y₀ + r.out.val + m • z := by
  change y₀ + ((integerLatticeResidueEquiv (pivotFreeLattice A B) hm
    (integerScalarLattice_le_pivotFreeLattice A B hdiv)).symm (r, z)).val = _
  rw [integerLatticeResidueEquiv_symm_apply, add_assoc]

theorem pivotFiberGrid_card_mul {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ)
    {m : ℤ} (hm : m ≠ 0) (hdiv : A.det ∣ m) :
    Nat.card (integerLatticeResidue (pivotFreeLattice A B) m) * A.det.natAbs =
      m.natAbs ^ Fintype.card J * (pivotFullImage A B).toAddSubgroup.index :=
  pivot_residue_index_identity A hA B hm hdiv

theorem pivotFiberGrid_tsum {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) (v : I → ℤ)
    (y₀ : J → ℤ) (hy₀ : pivotFreeAdmissible A B v y₀)
    {m : ℤ} (hm : m ≠ 0) (hdiv : A.det ∣ m)
    (w : (I → ℤ) × (J → ℤ) → ℝ≥0∞) :
    letI := integerLatticeResidueFintype (pivotFreeLattice A B) hm
    (∑' p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v}, w p.val) =
      ∑ r : integerLatticeResidue (pivotFreeLattice A B) m,
        ∑' z : J → ℤ, w ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm (r, z)).val := by
  let := integerLatticeResidueFintype (pivotFreeLattice A B) hm
  rw [← (pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm.tsum_eq (fun p => w p.val),
    ENNReal.tsum_prod', tsum_fintype]

theorem pivotFiberGrid_tsum_real {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (A : Matrix I I ℤ) (hA : A.det ≠ 0) (B : Matrix I J ℤ) (v : I → ℤ)
    (y₀ : J → ℤ) (hy₀ : pivotFreeAdmissible A B v y₀)
    {m : ℤ} (hm : m ≠ 0) (hdiv : A.det ∣ m)
    (w : (I → ℤ) × (J → ℤ) → ℝ)
    (hw : Summable (fun p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v} => w p.val)) :
    letI := integerLatticeResidueFintype (pivotFreeLattice A B) hm
    (∑' p : {p : (I → ℤ) × (J → ℤ) // A *ᵥ p.1 + B *ᵥ p.2 = v}, w p.val) =
      ∑ r : integerLatticeResidue (pivotFreeLattice A B) m,
        ∑' z : J → ℤ, w ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm (r, z)).val := by
  let := integerLatticeResidueFintype (pivotFreeLattice A B) hm
  have hs : Summable (fun p : integerLatticeResidue (pivotFreeLattice A B) m × (J → ℤ) =>
      w ((pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm p).val) :=
    hw.comp_injective (pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm.injective
  rw [← (pivotFiberGridEquiv A hA B v y₀ hy₀ hm hdiv).symm.tsum_eq (fun p => w p.val),
    hs.tsum_prod, tsum_fintype]

end Erdos3

end

section

namespace Erdos3

def residueLatticeImage {I : Type*} (L : Submodule ℤ (I → ℤ)) (m : ℕ) :
    Submodule ℤ (I → ZMod m) := L.map (integerResidueMap I m)

theorem residueLatticeImage_comap {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ) (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    (residueLatticeImage L m).comap (integerResidueMap I m) = L := by
  apply Submodule.comap_map_eq_self
  rwa [integerResidueMap_ker]

theorem residueLatticeImage_mem_iff {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ) (hperiod : integerScalarLattice I (m : ℤ) ≤ L)
    (v : I → ℤ) : v ∈ L ↔ integerResidueMap I m v ∈ residueLatticeImage L m := by
  change v ∈ L ↔ v ∈ (residueLatticeImage L m).comap (integerResidueMap I m)
  rw [residueLatticeImage_comap L m hperiod]

theorem residueLatticeImage_determines_lattice {I : Type*} [Fintype I]
    (L K : Submodule ℤ (I → ℤ)) (m : ℕ)
    (hL : integerScalarLattice I (m : ℤ) ≤ L) (hK : integerScalarLattice I (m : ℤ) ≤ K)
    (h : residueLatticeImage L m = residueLatticeImage K m) : L = K := by
  rw [← residueLatticeImage_comap L m hL, ← residueLatticeImage_comap K m hK, h]

theorem residueLatticeImage_index {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ) (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    (residueLatticeImage L m).toAddSubgroup.index = L.toAddSubgroup.index := by
  have hk : (integerResidueMap I m).toAddMonoidHom.ker ≤ L.toAddSubgroup := by
    change (LinearMap.ker (integerResidueMap I m)).toAddSubgroup ≤ L.toAddSubgroup
    rw [integerResidueMap_ker]
    exact hperiod
  have h := L.toAddSubgroup.index_map_eq (integerResidueMap_surjective I m) hk
  change (L.toAddSubgroup.map (integerResidueMap I m).toAddMonoidHom).index = _
  exact h

theorem residueLatticeImage_card_mul_index {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    Nat.card (residueLatticeImage L m) * L.toAddSubgroup.index = m ^ Fintype.card I := by
  classical
  have h := (residueLatticeImage L m).toAddSubgroup.card_mul_index
  rw [residueLatticeImage_index L m hperiod] at h
  change Nat.card (residueLatticeImage L m) * L.toAddSubgroup.index = Nat.card (I → ZMod m) at h
  have heq : Nat.card (I → ZMod m) = m ^ Fintype.card I := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  exact h.trans heq

theorem residueLatticeImage_index_eq_div {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    L.toAddSubgroup.index = m ^ Fintype.card I / Nat.card (residueLatticeImage L m) := by
  rw [← residueLatticeImage_card_mul_index L m hperiod,
    Nat.mul_div_cancel_left _ (Nat.card_pos (α := residueLatticeImage L m))]

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

def integerResidueMatrix {I J : Type*} (A : Matrix I J ℤ) (m : ℕ) : Matrix I J (ZMod m) :=
  A.map (Int.castRingHom (ZMod m))

theorem integerResidueMap_mulVec {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (m : ℕ) (x : J → ℤ) :
    integerResidueMap I m (A *ᵥ x) = integerResidueMatrix A m *ᵥ integerResidueMap J m x := by
  funext i
  exact (Int.castRingHom (ZMod m)).map_mulVec A x i

theorem integerMatrixResidue_mem {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (m : ℕ) (v : I → ZMod m) :
    v ∈ residueLatticeImage A.mulVecLin.range m ↔
      ∃ x : J → ZMod m, integerResidueMatrix A m *ᵥ x = v := by
  constructor
  · rintro ⟨y, ⟨x, rfl⟩, hy⟩
    exact ⟨integerResidueMap J m x, (integerResidueMap_mulVec A m x).symm.trans hy⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := integerResidueMap_surjective J m x
    refine ⟨A *ᵥ z, ⟨z, rfl⟩, ?_⟩
    rw [integerResidueMap_mulVec, hz, hx]

theorem integerMatrixResidue_image_eq {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (m : ℕ) :
    residueLatticeImage A.mulVecLin.range m =
      (integerResidueMatrix A m).mulVecLin.range.restrictScalars ℤ := by
  ext v
  exact integerMatrixResidue_mem A m v

theorem integerMatrixImage_residue_iff {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (m : ℕ)
    (hperiod : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range) (v : I → ℤ) :
    v ∈ A.mulVecLin.range ↔
      ∃ x : J → ZMod m, integerResidueMatrix A m *ᵥ x = integerResidueMap I m v := by
  rw [residueLatticeImage_mem_iff A.mulVecLin.range m hperiod, integerMatrixResidue_mem]

theorem integerMatrixImage_eq_of_residueMatrix {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I J ℤ) (m : ℕ)
    (hA : integerScalarLattice I (m : ℤ) ≤ A.mulVecLin.range)
    (hB : integerScalarLattice I (m : ℤ) ≤ B.mulVecLin.range)
    (hAB : integerResidueMatrix A m = integerResidueMatrix B m) :
    A.mulVecLin.range = B.mulVecLin.range := by
  apply residueLatticeImage_determines_lattice _ _ m hA hB
  rw [integerMatrixResidue_image_eq, integerMatrixResidue_image_eq, hAB]

theorem integerResidueMatrix_eq_of_mod {I J : Type*} (A B : Matrix I J ℤ) (m : ℕ)
    (hAB : ∀ i j, A i j % (m : ℤ) = B i j % (m : ℤ)) :
    integerResidueMatrix A m = integerResidueMatrix B m := by
  ext i j
  exact (ZMod.intCast_eq_intCast_iff' (A i j) (B i j) m).mpr (hAB i j)

end Erdos3

end

section

namespace Erdos3

theorem residueLatticeImage_index_le {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    L.toAddSubgroup.index ≤ m ^ Fintype.card I := by
  have h := residueLatticeImage_card_mul_index L m hperiod
  have hpos := Nat.card_pos (α := residueLatticeImage L m)
  nlinarith

theorem residueLatticeImage_real_index {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    (L.toAddSubgroup.index : ℝ) = (m : ℝ) ^ Fintype.card I /
      (Nat.card (residueLatticeImage L m) : ℝ) := by
  have hpos : (0 : ℝ) < Nat.card (residueLatticeImage L m) := by
    exact_mod_cast Nat.card_pos (α := residueLatticeImage L m)
  apply (eq_div_iff hpos.ne').mpr
  rw [mul_comm]
  exact_mod_cast residueLatticeImage_card_mul_index L m hperiod

end Erdos3

end

section

namespace Erdos3

open scoped Matrix

def reducedIntegerMatrix {I J : Type*} (A : Matrix I J ℤ) (M : ℕ) : Matrix I J ℤ :=
  fun i j => A i j % (M : ℤ)

theorem reducedIntegerMatrix_bounds {I J : Type*} (A : Matrix I J ℤ)
    (M : ℕ) [NeZero M] (i : I) (j : J) :
    0 ≤ reducedIntegerMatrix A M i j ∧ reducedIntegerMatrix A M i j < M := by
  have hM : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  exact ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩

theorem integerResidueMatrix_reduced {I J : Type*} (A : Matrix I J ℤ) (M : ℕ) :
    integerResidueMatrix (reducedIntegerMatrix A M) M = integerResidueMatrix A M := by
  apply integerResidueMatrix_eq_of_mod
  intro i j
  exact Int.emod_emod _ _

theorem reducedIntegerMatrix_residue {I J : Type*} [Fintype J]
    (A : Matrix I J ℤ) (M : ℕ) (x : J → ℤ) :
    integerResidueMap I M (A *ᵥ x) =
      integerResidueMatrix (reducedIntegerMatrix A M) M *ᵥ integerResidueMap J M x := by
  rw [integerResidueMatrix_reduced]
  exact integerResidueMap_mulVec A M x

theorem exists_bounded_integerMap_residue_matrix {I J : Type*} [Fintype J] [DecidableEq J]
    (f : (J → ℤ) →ₗ[ℤ] (I → ℤ)) (M : ℕ) [NeZero M] :
    ∃ A : Matrix I J ℤ,
      (∀ i j, 0 ≤ A i j ∧ A i j < M) ∧
      ∀ x, integerResidueMap I M (f x) = integerResidueMatrix A M *ᵥ integerResidueMap J M x := by
  refine ⟨reducedIntegerMatrix (LinearMap.toMatrix' f) M, reducedIntegerMatrix_bounds _ M, ?_⟩
  intro x
  rw [← LinearMap.toMatrix'_mulVec f x]
  exact reducedIntegerMatrix_residue _ M x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem integerResidueMatrix_eq_iff_dvd_sub {I J : Type*}
    (C D : Matrix I J ℤ) (m : ℕ) :
    integerResidueMatrix C m = integerResidueMatrix D m ↔
      ∀ i j, (m : ℤ) ∣ C i j - D i j := by
  constructor
  · intro h i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (C i j - D i j) m).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (congrFun (congrFun h i) j)
  · intro h
    ext i j
    change (C i j : ZMod m) = (D i j : ZMod m)
    apply sub_eq_zero.mp
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (C i j - D i j) m).mpr (h i j)
    simpa only [Int.cast_sub] using hz

theorem integerResidueMatrix_reduce {I J : Type*} (C D : Matrix I J ℤ)
    {m n : ℕ} (hmn : m ∣ n) (h : integerResidueMatrix C n = integerResidueMatrix D n) :
    integerResidueMatrix C m = integerResidueMatrix D m := by
  apply (integerResidueMatrix_eq_iff_dvd_sub C D m).mpr
  have hd : (m : ℤ) ∣ (n : ℤ) := by exact_mod_cast hmn
  exact fun i j => hd.trans ((integerResidueMatrix_eq_iff_dvd_sub C D n).mp h i j)

def residueMatrixShift {I J : Type*} [Fintype J]
    (C D : Matrix I J ℤ) (q : ℕ) (r : J → ℤ) : I → ℤ :=
  fun i => ((C - D) *ᵥ r) i / (q : ℤ)

theorem residueMatrixShift_spec {I J : Type*} [Fintype I] [Fintype J]
    (C D : Matrix I J ℤ) (q m : ℕ) (hq : 0 < q)
    (h : integerResidueMatrix C (q * m) = integerResidueMatrix D (q * m)) (r : J → ℤ) :
    (∀ i, (q : ℤ) * residueMatrixShift C D q r i = ((C - D) *ᵥ r) i) ∧
      residueMatrixShift C D q r ∈ integerScalarLattice I (m : ℤ) := by
  classical
  have hd (i) (j) : (q : ℤ) * (m : ℤ) ∣ C i j - D i j := by
    simpa only [Nat.cast_mul] using (integerResidueMatrix_eq_iff_dvd_sub C D (q * m)).mp h i j
  choose Z hZ using hd
  let t : I → ℤ := fun i => ∑ j, Z i j * r j
  have he (i) : ((C - D) *ᵥ r) i = (q : ℤ) * ((m : ℤ) * t i) := by
    change (∑ j, (C i j - D i j) * r j) = _
    simp_rw [hZ]
    dsimp only [t]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs (i) : residueMatrixShift C D q r i = (m : ℤ) * t i := by
    unfold residueMatrixShift
    rw [he, Int.mul_ediv_cancel_left _ hq0]
  refine ⟨fun i => by rw [hs, he], ?_⟩
  refine ⟨t, ?_⟩
  funext i
  exact (hs i).symm

theorem residueMatrixShift_bound {I J : Type*} [Fintype I] [Fintype J]
    (C D : Matrix I J ℤ) (q m : ℕ) (hq : 0 < q)
    (h : integerResidueMatrix C (q * m) = integerResidueMatrix D (q * m))
    (r : J → ℤ) (hr : ∀ j, |(r j : ℝ)| ≤ q) (i : I) :
    |(residueMatrixShift C D q r i : ℝ)| ≤ ∑ j, |((C i j - D i j : ℤ) : ℝ)| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have he := (residueMatrixShift_spec C D q m hq h r).1 i
  have heR : (q : ℝ) * (residueMatrixShift C D q r i : ℝ) = (((C - D) *ᵥ r) i : ℝ) := by
    exact_mod_cast he
  have hm : (q : ℝ) * |(residueMatrixShift C D q r i : ℝ)| =
      |∑ j, ((C i j - D i j : ℤ) : ℝ) * (r j : ℝ)| := by
    rw [← abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q), ← abs_mul, heR]
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Int.cast_sum, Int.cast_mul]
  apply (mul_le_mul_iff_right₀ hqR).mp
  rw [hm]
  calc
    _ ≤ ∑ j, |((C i j - D i j : ℤ) : ℝ) * (r j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |((C i j - D i j : ℤ) : ℝ)| * (q : ℝ) :=
      Finset.sum_le_sum (fun j _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hr j) (abs_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm.trans (mul_comm _ _)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def residueRefinedPeriod {X : Type*} [Fintype X] (m : ℕ) (q : X → ℕ) : ℕ :=
  m * ∏ d, q d

theorem residueRefinedPeriod_pos {X : Type*} [Fintype X]
    {m : ℕ} (hm : 0 < m) (q : X → ℕ) (hq : ∀ d, 0 < q d) :
    0 < residueRefinedPeriod m q :=
  Nat.mul_pos hm (Finset.prod_pos (fun d _ => hq d))

theorem stride_mul_dvd_residueRefinedPeriod {X : Type*} [Fintype X]
    (m : ℕ) (q : X → ℕ) (d : X) : q d * m ∣ residueRefinedPeriod m q := by
  classical
  obtain ⟨a, ha⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ d)
  refine ⟨a, ?_⟩
  unfold residueRefinedPeriod
  rw [ha]
  ring

theorem residueRefinedPeriod_exp_bound {X : Type*} [Fintype X]
    (m : ℕ) (q : X → ℕ) {P R : ℝ}
    (hm : (m : ℝ) ≤ Real.exp P) (hq : ∀ d, (q d : ℝ) ≤ Real.exp R) :
    (residueRefinedPeriod m q : ℝ) ≤ Real.exp (P + Fintype.card X * R) := by
  have hprod : (∏ d, (q d : ℝ)) ≤ Real.exp R ^ Fintype.card X := by
    calc
      _ ≤ ∏ _d : X, Real.exp R :=
        Finset.prod_le_prod₀ (fun direction _ => Nat.cast_nonneg (q direction))
          (fun direction _ => hq direction)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ]
  have h := mul_le_mul hm hprod (Finset.prod_nonneg (fun d _ => Nat.cast_nonneg (q d))) (Real.exp_pos P).le
  simpa only [residueRefinedPeriod, Nat.cast_mul, Nat.cast_prod, Real.exp_add, Real.exp_nat_mul] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteFiberTest
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def finiteMask (G : Finset Ω) : (Ω → ℂ) →ₗ[ℂ] (Ω → ℂ) where
  toFun v x := if x ∈ G then v x else 0
  map_add' v w := by ext x; by_cases hx : x ∈ G <;> simp [hx]
  map_smul' c v := by ext x; by_cases hx : x ∈ G <;> simp [hx]

omit [Fintype Ω] in
@[simp] theorem finiteMask_apply (G : Finset Ω) (v : Ω → ℂ) (x : Ω) :
    finiteMask G v x = if x ∈ G then v x else 0 := rfl

namespace FiniteProbabilityWeights

variable (p : FiniteProbabilityWeights Ω) (G : Finset Ω)

omit [DecidableEq Ω] in
theorem mean_add (f g : Ω → ℝ) :
    p.mean (fun x => f x + g x) = p.mean f + p.mean g := by
  simp [mean, mul_add, Finset.sum_add_distrib]

omit [DecidableEq Ω] in
theorem mean_const_mul (c : ℝ) (f : Ω → ℝ) :
    p.mean (fun x => c * f x) = c * p.mean f := by
  simp only [mean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

noncomputable def mass : ℝ := ∑ x ∈ G, p.weight x

omit [DecidableEq Ω] in
theorem mass_nonneg : 0 ≤ p.mass G :=
  Finset.sum_nonneg (fun x _ => p.nonneg x)

omit [DecidableEq Ω] in
theorem mass_le_one : p.mass G ≤ 1 := by
  rw [← p.total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
    (fun x _ _ => p.nonneg x)

omit [DecidableEq Ω] in
theorem weight_le_mass {x : Ω} (hx : x ∈ G) : p.weight x ≤ p.mass G :=
  Finset.single_le_sum (fun y _ => p.nonneg y) hx

theorem mean_indicator : p.mean (fun x => if x ∈ G then 1 else 0) = p.mass G := by
  simp [mean, mass, mul_ite]

noncomputable def condition (hG : 0 < p.mass G) : FiniteProbabilityWeights Ω where
  weight x := (if x ∈ G then p.weight x else 0) / p.mass G
  nonneg x := div_nonneg (by split_ifs; exact p.nonneg x; exact le_rfl) hG.le
  total := by
    rw [← Finset.sum_div]
    have hsum : (∑ x, if x ∈ G then p.weight x else 0) = p.mass G := by
      simp [mass]
    rw [hsum, div_self hG.ne']

theorem condition_mean (hG : 0 < p.mass G) (f : Ω → ℝ) :
    (p.condition G hG).mean f =
      p.mean (fun x => if x ∈ G then f x else 0) / p.mass G := by
  unfold mean condition
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ G <;> simp [hx, div_mul_eq_mul_div]

theorem mass_mul_condition_mean (hG : 0 < p.mass G) (f : Ω → ℝ) :
    p.mass G * (p.condition G hG).mean f =
      p.mean (fun x => if x ∈ G then f x else 0) := by
  rw [condition_mean, mul_div_cancel₀ _ hG.ne']

theorem mass_mul_condition_correlation (hG : 0 < p.mass G) (v Q : Ω → ℂ) :
    (p.mass G : ℂ) * (p.condition G hG).correlation v Q =
      p.correlation (finiteMask G v) Q := by
  unfold correlation
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ G
  · simp only [condition, hx, ite_true, finiteMask_apply]
    have hm : (p.mass G : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
    push_cast
    field_simp
  · simp [condition, hx]

theorem norm_correlation_mask (hG : 0 < p.mass G) (v Q : Ω → ℂ) :
    ‖p.correlation (finiteMask G v) Q‖ =
      p.mass G * ‖(p.condition G hG).correlation v Q‖ := by
  rw [← mass_mul_condition_correlation, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (p.mass_nonneg G)]

theorem mean_mask_zero (hG : p.mass G = 0) (f : Ω → ℝ) :
    p.mean (fun x => if x ∈ G then f x else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : x ∈ G
  · have hw : p.weight x = 0 := le_antisymm
      (by simpa [hG] using p.weight_le_mass G hx) (p.nonneg x)
    simp [hx, hw]
  · simp [hx]

end FiniteProbabilityWeights

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_productive_good_path {H : Type*} [Fintype H]
    (p : FiniteProbabilityWeights H) (productive bad : Finset H) (err : H → ℝ)
    {τ r : ℝ} (hτ : 0 < τ) (hr : 0 < r) (herr : ∀ h, 0 ≤ err h)
    (hproductive : τ ≤ p.mass productive) (hbad : p.mass bad ≤ τ / 4)
    (hmean : p.mean err ≤ τ * r / 4) :
    ∃ h ∈ productive, h ∉ bad ∧ err h ≤ r := by
  classical
  by_contra! hnone
  have hpoint (h : H) : r * (if h ∈ productive then (1 : ℝ) else 0) ≤
      r * (if h ∈ bad then (1 : ℝ) else 0) + err h := by
    by_cases hp : h ∈ productive
    · by_cases hb : h ∈ bad
      · simp only [hp, hb, ite_true, mul_one]
        linarith [herr h]
      · simpa only [hp, hb, ite_true, ite_false, mul_one, mul_zero, zero_add] using
          (hnone h hp hb).le
    · simp only [hp, ite_false, mul_zero]
      exact add_nonneg (mul_nonneg hr.le (by split_ifs <;> norm_num)) (herr h)
  have h := p.mean_mono hpoint
  rw [p.mean_add, p.mean_const_mul, p.mean_const_mul, p.mean_indicator, p.mean_indicator] at h
  have hp := mul_le_mul_of_nonneg_left hproductive hr.le
  have hb := mul_le_mul_of_nonneg_left hbad hr.le
  nlinarith [mul_pos hτ hr]

theorem exists_productive_model_transfer {H V I : Type*} [Fintype H]
    [AddCommGroup V] [Module ℂ V] [Fintype I]
    (p : FiniteProbabilityWeights H) (productive bad : Finset H)
    (A B : H → V →ₗ[ℂ] ℂ) (v e : V) (J : I → V) (c : I → ℂ) (err : H → ℝ)
    (hmodel : v = (∑ i, c i • J i) + e) {τ r M η α ρ : ℝ}
    (hτ : 0 < τ) (hr : 0 < r) (herr : ∀ h, 0 ≤ err h)
    (hproductive : τ ≤ p.mass productive) (hbad : p.mass bad ≤ τ / 4)
    (hmean : p.mean err ≤ τ * r / 4)
    (hη : 0 ≤ η) (hc : (∑ i, ‖c i‖) ≤ M)
    (hatom : ∀ h ∈ productive, h ∉ bad → ∀ i, ‖A h (J i) - B h (J i)‖ ≤ η)
    (heA : ∀ h ∈ productive, h ∉ bad → ‖A h e‖ ≤ α)
    (heB : ∀ h ∈ productive, ‖B h e‖ ≤ err h)
    (hscore : ∀ h ∈ productive, ρ ≤ (B h v).re)
    (hbudget : M * η + α + r ≤ ρ / 2) :
    ∃ h ∈ productive, h ∉ bad ∧ ρ / 2 ≤ (A h v).re := by
  obtain ⟨h, hp, hb, he⟩ := exists_productive_good_path p productive bad err hτ hr herr
    hproductive hbad hmean
  refine ⟨h, hp, hb, ?_⟩
  have hs := finite_model_score_transfer (A h) (B h) v e J c hmodel hη hc
    (hatom h hp hb) (heA h hp hb) ((heB h hp).trans he) (hscore h hp)
  linarith

theorem model_transfer_eighths {M ρ α : ℝ} (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hα : α ≤ ρ / 8) :
    M * (ρ / (8 * (1 + M))) + α + ρ / 8 ≤ ρ / 2 := by
  have hden : 0 < 8 * (1 + M) := by positivity
  have hm : M * (ρ / (8 * (1 + M))) ≤ ρ / 8 := by
    rw [← mul_div_assoc, div_le_iff₀ hden]
    nlinarith
  linarith

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)

theorem complexMean_congr_support {f g : X → ℂ}
    (h : ∀ x, p.weight x ≠ 0 → f x = g x) : p.complexMean f = p.complexMean g := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p.weight x = 0
  · simp only [hx, Complex.ofReal_zero, zero_mul]
  · rw [h x hx]

theorem complexMean_sub (f g : X → ℂ) :
    p.complexMean (fun x => f x - g x) = p.complexMean f - p.complexMean g := by
  simp only [complexMean, mul_sub, Finset.sum_sub_distrib]

theorem complexMean_ofReal (f : X → ℝ) :
    p.complexMean (fun x => (f x : ℂ)) = (p.mean f : ℂ) := by
  simp only [complexMean, mean, Complex.ofReal_sum, Complex.ofReal_mul]

theorem complexMean_ofReal_mul (f : X → ℝ) (z : ℂ) :
    p.complexMean (fun x => (f x : ℂ) * z) = (p.mean f : ℂ) * z := by
  simp only [complexMean, mean, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, mul_assoc]

theorem complexMean_finset_expect {V : Type*} (s : Finset V) (f : X → V → ℂ) :
    p.complexMean (fun x => 𝔼 v ∈ s, f x v) = 𝔼 v ∈ s, p.complexMean (fun x => f x v) := by
  unfold complexMean
  simp_rw [Finset.mul_expect]
  exact (Finset.expect_sum_comm _ _ _).symm

theorem norm_complexMean_le_mean_norm (f : X → ℂ) :
    ‖p.complexMean f‖ ≤ p.mean (fun x => ‖f x‖) := by
  apply (norm_sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro x _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg x)]

theorem norm_complexMean_sub_le (f g : X → ℂ) (e : X → ℝ)
    (h : ∀ x, p.weight x ≠ 0 → ‖f x - g x‖ ≤ e x) :
    ‖p.complexMean f - p.complexMean g‖ ≤ p.mean e := by
  rw [← p.complexMean_sub]
  apply (p.norm_complexMean_le_mean_norm _).trans
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : p.weight x = 0
  · simp only [hx, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (h x hx) (p.nonneg x)

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3
open scoped BigOperators Classical

theorem exists_external_test_bins
    {X Y I : Type*} [Fintype I] [Nonempty I]
    (external : X → Y → ℂ) (center : I → Y → ℂ) {η : ℝ}
    (hnet : ∀ x, ∃ i, ∀ y, ‖external x y - center i y‖ ≤ η) :
    ∃ bin : X → I,
      (∀ x y, ‖external x y - center (bin x) y‖ ≤ η) ∧
      ∀ {T : Type*} [Fintype T] (law : FiniteProbabilityWeights T)
        (site : T → X) (path : T → Y) (signal : X → ℂ) {B δ : ℝ},
        0 ≤ B → 0 < δ → (∀ x, ‖signal x‖ ≤ B) → B * η ≤ δ / 2 →
        δ ≤ ‖law.complexMean (fun t => signal (site t) * external (site t) (path t))‖ →
        ∃ i, δ / (2 * Fintype.card I) ≤
          ‖law.complexMean (fun t =>
            (if bin (site t) = i then signal (site t) else 0) * center i (path t))‖ := by
  choose bin hbin using hnet
  refine ⟨bin, hbin, ?_⟩
  intro T _ law site path signal B δ hB hδ hsignal hsmall hbias
  let term := fun i => law.complexMean (fun t =>
    (if bin (site t) = i then signal (site t) else 0) * center i (path t))
  have hsum : (∑ i, term i) =
      law.complexMean (fun t => signal (site t) * center (bin (site t)) (path t)) := by
    unfold term FiniteProbabilityWeights.complexMean
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [← Finset.mul_sum]
    congr 1
    simp
  have herr : ‖law.complexMean (fun t => signal (site t) * external (site t) (path t)) -
      law.complexMean (fun t => signal (site t) * center (bin (site t)) (path t))‖ ≤ δ / 2 := by
    have he := law.norm_complexMean_sub_le
      (fun t => signal (site t) * external (site t) (path t))
      (fun t => signal (site t) * center (bin (site t)) (path t)) (fun _ => B * η)
      (fun t _ => by
        rw [← mul_sub, norm_mul]
        exact mul_le_mul (hsignal _) (hbin _ _) (norm_nonneg _) hB)
    rw [law.mean_const] at he
    exact he.trans hsmall
  have hlarge : δ / 2 ≤ ‖∑ i, term i‖ := by
    rw [hsum]
    have hh := norm_sub_le_norm_sub_add_norm_sub
      (law.complexMean (fun t => signal (site t) * external (site t) (path t)))
      (law.complexMean (fun t => signal (site t) * center (bin (site t)) (path t))) 0
    simp only [sub_zero] at hh
    linarith
  obtain ⟨i, hi⟩ := exists_large_weighted_term (fun _ : I => (1 : ℂ)) term
    (by positivity : 0 < δ / 2) (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card I)
    (by simp) (by simpa using hlarge)
  refine ⟨i, ?_⟩
  convert hi using 1
  ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem norm_complex_profile_sum_sub {T : Type*} [Fintype T]
    (a f g : T → ℂ) :
    ‖(∑ t, a t * f t) - ∑ t, a t * g t‖ ≤ ∑ t, ‖a t‖ * ‖f t - g t‖ := by
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_sub, norm_mul]

theorem norm_nested_complex_profile_reference_sub {Ω R T : Type*}
    [Fintype Ω] [Fintype R] [Fintype T]
    (p : FiniteProbabilityWeights Ω) (q : FiniteProbabilityWeights R)
    (a f g : Ω → R → T → ℂ) {E Z : ℝ} (hZ : 0 < Z)
    (he : ∀ u r, (∑ t, ‖a u r t‖ * ‖f u r t - g u r t‖) ≤ E) :
    ‖p.complexMean (fun u => q.complexMean (fun r => ∑ t, a u r t * f u r t)) / (Z : ℂ) -
      p.complexMean (fun u => q.complexMean (fun r => ∑ t, a u r t * g u r t)) / (Z : ℂ)‖ ≤ E / Z := by
  have hi (u) : ‖q.complexMean (fun r => ∑ t, a u r t * f u r t) -
      q.complexMean (fun r => ∑ t, a u r t * g u r t)‖ ≤ E := by
    exact (q.norm_complexMean_sub_le _ _ (fun _ => E)
      (fun r _ => (norm_complex_profile_sum_sub (a u r) (f u r) (g u r)).trans (he u r))).trans_eq (q.mean_const E)
  have ho := (p.norm_complexMean_sub_le _ _ (fun _ => E) (fun u _ => hi u)).trans_eq (p.mean_const E)
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  exact div_le_div_of_nonneg_right ho hZ.le

theorem finiteComplexMean_sum {X T : Type*} [Fintype X] [Fintype T]
    (p : FiniteProbabilityWeights X) (f : T → X → ℂ) :
    p.complexMean (fun x => ∑ t, f t x) = ∑ t, p.complexMean (f t) := by
  unfold FiniteProbabilityWeights.complexMean
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem finiteComplexMean_const_mul {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (c : ℂ) (f : X → ℂ) :
    p.complexMean (fun x => c * f x) = c * p.complexMean f := by
  unfold FiniteProbabilityWeights.complexMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

variable {X R : Type*} [Fintype X] (p : FiniteProbabilityWeights X)

noncomputable def fiberMean (F : X → R) (r : R) (f : X → ℝ) : ℝ := by
  classical
  exact p.mean (fun x => if F x = r then f x else 0)

theorem fiberMean_nonneg (F : X → R) (r : R) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ p.fiberMean F r f := by
  classical
  apply p.mean_nonneg
  intro x
  split_ifs
  · exact hf x
  · exact le_rfl

theorem sum_fiberMean [Fintype R] (F : X → R) (f : X → ℝ) :
    (∑ r, p.fiberMean F r f) = p.mean f := by
  classical
  unfold fiberMean mean
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  simp

noncomputable def fiberLaw [Fintype R] (F : X → R) : FiniteProbabilityWeights R where
  weight r := p.fiberMean F r (fun _ => 1)
  nonneg r := p.fiberMean_nonneg F r (fun _ => 1) (fun _ => zero_le_one)
  total := by rw [p.sum_fiberMean, p.mean_const]

theorem fiberLaw_weight [Fintype R] (F : X → R) (r : R) :
    (p.fiberLaw F).weight r = p.fiberMean F r (fun _ => 1) := rfl

theorem complexMean_fiber_factor [Fintype R] (F : X → R) (f : X → ℝ) (a : R → ℂ) :
    p.complexMean (fun x => (f x : ℂ) * a (F x)) =
      ∑ r, (p.fiberMean F r f : ℂ) * a r := by
  classical
  unfold complexMean fiberMean mean
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have he (r : R) : ((if F x = r then f x else 0 : ℝ) : ℂ) =
      if F x = r then (f x : ℂ) else 0 := by split_ifs <;> rfl
  simp [he, mul_ite, ite_mul, mul_assoc]

theorem fiberMean_eq_mass_mul_condition [DecidableEq X] [DecidableEq R]
    (F : X → R) (r : R) (f : X → ℝ)
    (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))) :
    p.fiberMean F r f = p.mass (Finset.univ.filter (fun x => F x = r)) *
      (p.condition (Finset.univ.filter (fun x => F x = r)) hr).mean f := by
  rw [p.mass_mul_condition_mean]
  simp only [fiberMean, Finset.mem_filter, Finset.mem_univ, true_and]
  congr 1
  funext x
  by_cases hx : F x = r <;> simp [hx]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory
open scoped BigOperators

variable {X C : Type*} [Fintype X] [MeasurableSpace C] (p : FiniteProbabilityWeights X)

theorem mean_measurable (f : C → X → ℝ) (hf : ∀ x, Measurable (fun c => f c x)) :
    Measurable (fun c => p.mean (f c)) :=
  Finset.measurable_sum _ (fun x _ => (hf x).const_mul (p.weight x))

theorem mean_integrable (μ : Measure C) (f : C → X → ℝ)
    (hf : ∀ x, Integrable (fun c => f c x) μ) :
    Integrable (fun c => p.mean (f c)) μ :=
  integrable_finsetSum _ (fun x _ => (hf x).const_mul (p.weight x))

theorem integral_mean (μ : Measure C) (f : C → X → ℝ)
    (hf : ∀ x, Integrable (fun c => f c x) μ) :
    (∫ c, p.mean (f c) ∂μ) = p.mean (fun x => ∫ c, f c x ∂μ) := by
  unfold mean
  rw [integral_finsetSum _ (fun x _ => (hf x).const_mul (p.weight x))]
  simp only [integral_const_mul]

theorem complexMean_measurable (f : C → X → ℂ) (hf : ∀ x, Measurable (fun c => f c x)) :
    Measurable (fun c => p.complexMean (f c)) :=
  Finset.measurable_sum _ (fun x _ => (hf x).const_mul (p.weight x : ℂ))

theorem complexMean_integrable (μ : Measure C) (f : C → X → ℂ)
    (hf : ∀ x, Integrable (fun c => f c x) μ) :
    Integrable (fun c => p.complexMean (f c)) μ :=
  integrable_finsetSum _ (fun x _ => (hf x).const_mul (p.weight x : ℂ))

theorem integral_complexMean (μ : Measure C) (f : C → X → ℂ)
    (hf : ∀ x, Integrable (fun c => f c x) μ) :
    (∫ c, p.complexMean (f c) ∂μ) = p.complexMean (fun x => ∫ c, f c x ∂μ) := by
  unfold complexMean
  rw [integral_finsetSum _ (fun x _ => (hf x).const_mul (p.weight x : ℂ))]
  simp only [integral_const_mul]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights
open scoped BigOperators Classical

noncomputable def pointWeights {Y : Type*} [Fintype Y] (y : Y) : FiniteProbabilityWeights Y where
  weight z := if z = y then 1 else 0
  nonneg z := by split_ifs <;> norm_num
  total := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro z _ hz
      simp [hz]
    · simp

theorem pointWeights_complexMean {Y : Type*} [Fintype Y] (y : Y) (f : Y → ℂ) :
    (pointWeights y).complexMean f = f y := by
  unfold complexMean pointWeights
  dsimp only
  rw [Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    simp [hz]
  · simp

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {I : Type*} [Fintype I] (law : FiniteProbabilityWeights I)
variable (P : I → Prop) (hP : ∀ i, P i ↔ 0 < law.weight i)

noncomputable def positiveRestriction : FiniteProbabilityWeights {i // P i} where
  weight i := law.weight i.val
  nonneg i := law.nonneg i.val
  total := by
    have hsum := Fintype.sum_subtype_add_sum_subtype P law.weight
    have hz : (∑ i : {i // ¬P i}, law.weight i.val) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact le_antisymm (le_of_not_gt (fun h => i.property ((hP i.val).mpr h))) (law.nonneg _)
    rwa [hz, add_zero, law.total] at hsum

theorem positiveRestriction_mean (F : {i // P i} → ℝ) :
    (law.positiveRestriction P hP).mean F =
      law.mean (fun i => if h : P i then F ⟨i, h⟩ else 0) := by
  exact (Finset.sum_congr_set {i | P i}
    (fun i => law.weight i * (if h : P i then F ⟨i, h⟩ else 0))
    (fun i => law.weight i.val * F i)
    (fun i hi => by rw [dite_eq_left (show P i from hi)])
    (fun i hi => by rw [dite_eq_right (show ¬P i from hi), mul_zero])).symm

theorem positiveRestriction_complexMean (F : {i // P i} → ℂ) :
    (law.positiveRestriction P hP).complexMean F =
      law.complexMean (fun i => if h : P i then F ⟨i, h⟩ else 0) := by
  exact (Finset.sum_congr_set {i | P i}
    (fun i => (law.weight i : ℂ) * (if h : P i then F ⟨i, h⟩ else 0))
    (fun i => (law.weight i.val : ℂ) * F i)
    (fun i hi => by rw [dite_eq_left (show P i from hi)])
    (fun i hi => by rw [dite_eq_right (show ¬P i from hi), mul_zero])).symm

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

variable {Ω R : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω) (F : Ω → R)

noncomputable def fiberTest (f : Ω → ℝ) (y : R) : ℝ :=
  p.fiberMean F y f / p.fiberMean F y (fun _ => 1)

theorem fiberMean_le_mul_mass (f : Ω → ℝ) (M : ℝ) (hf : ∀ z, f z ≤ M) (y : R) :
    p.fiberMean F y f ≤ M * p.fiberMean F y (fun _ => 1) := by
  classical
  unfold fiberMean
  rw [← p.mean_const_mul]
  apply p.mean_mono
  intro z
  by_cases hz : F z = y
  · simpa only [hz, ite_true, mul_one] using hf z
  · simp only [hz, ite_false, mul_zero, le_refl]

theorem fiberMean_zero_of_mass_zero (f : Ω → ℝ) (M : ℝ)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ M) (y : R)
    (hy : p.fiberMean F y (fun _ => 1) = 0) : p.fiberMean F y f = 0 := by
  have h0 := p.fiberMean_nonneg F y f (fun z => (hf z).1)
  have h1 := p.fiberMean_le_mul_mass F f M (fun z => (hf z).2) y
  rw [hy, mul_zero] at h1
  exact le_antisymm h1 h0

theorem fiberTest_bounds (f : Ω → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ M) (y : R) :
    0 ≤ p.fiberTest F f y ∧ p.fiberTest F f y ≤ M := by
  have hmass := p.fiberMean_nonneg F y (fun _ => 1) (fun _ => zero_le_one)
  constructor
  · exact div_nonneg (p.fiberMean_nonneg F y f (fun z => (hf z).1)) hmass
  · by_cases hy : p.fiberMean F y (fun _ => 1) = 0
    · simpa only [fiberTest, hy, div_zero] using hM
    · have hp : 0 < p.fiberMean F y (fun _ => 1) := lt_of_le_of_ne hmass (Ne.symm hy)
      exact (div_le_iff₀ hp).mpr (p.fiberMean_le_mul_mass F f M (fun z => (hf z).2) y)

theorem mass_mul_fiberTest (f : Ω → ℝ) (M : ℝ) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ M) (y : R) :
    p.fiberMean F y (fun _ => 1) * p.fiberTest F f y = p.fiberMean F y f := by
  by_cases hy : p.fiberMean F y (fun _ => 1) = 0
  · rw [hy, zero_mul, p.fiberMean_zero_of_mass_zero F f M hf y hy]
  · unfold fiberTest
    field_simp

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PrimePowerCharacterScaling
noncomputable section
namespace OAI

section

namespace Erdos3

theorem finiteCharacter_exponent (G : Type*) [AddCommGroup G] [Finite G] :
    Monoid.exponent (AddChar G ℂ) = AddMonoid.exponent G := by
  apply Nat.dvd_antisymm
  · apply Monoid.exponent_dvd_of_forall_pow_eq_one
    intro χ
    ext x
    rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow, AddMonoid.exponent_nsmul_eq_zero]
    exact χ.map_zero_eq_one
  · apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
    intro x
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    rw [AddChar.map_nsmul_eq_pow]
    have h := congrArg (fun ψ : AddChar G ℂ => ψ x) (Monoid.pow_exponent_eq_one χ)
    exact h

theorem exists_character_order_eq_exponent (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ χ : AddChar G ℂ, orderOf χ = AddMonoid.exponent G := by
  obtain ⟨χ, hχ⟩ := Monoid.exists_orderOf_eq_exponent
    (G := AddChar G ℂ) Monoid.ExponentExists.of_finite
  exact ⟨χ, hχ.trans (finiteCharacter_exponent G)⟩

end Erdos3

end

section

namespace Erdos3

def characterPullback {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : AddChar H ℂ →* AddChar G ℂ where
  toFun χ := χ.compAddMonoidHom f
  map_one' := rfl
  map_mul' _ _ := rfl

theorem characterPullback_order {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (hf : Function.Surjective f) (χ : AddChar H ℂ) :
    orderOf (characterPullback f χ) = orderOf χ :=
  orderOf_injective (characterPullback f) (AddChar.compAddMonoidHom_injective_left f hf) χ

end Erdos3

end

section

namespace Erdos3

def zmodPiReduction {I : Type*} {n m : ℕ} (h : m ∣ n) :
    (I → ZMod n) →+ (I → ZMod m) :=
  AddMonoidHom.piMap fun _ => (ZMod.castHom h (ZMod m)).toAddMonoidHom

@[simp] theorem zmodPiReduction_apply {I : Type*} {n m : ℕ} (h : m ∣ n)
    (x : I → ZMod n) (i : I) :
    zmodPiReduction h x i = ZMod.castHom h (ZMod m) (x i) := rfl

theorem zmodPiReduction_surjective {I : Type*} {n m : ℕ} (h : m ∣ n) :
    Function.Surjective (zmodPiReduction (I := I) h) := by
  intro y
  choose x hx using fun i => ZMod.castHom_surjective h (y i)
  exact ⟨x, funext hx⟩

theorem zmodPiReduction_kernel_nsmul {I : Type*} {n m : ℕ} [NeZero n]
    (h : m ∣ n) (x : I → ZMod n) (hx : zmodPiReduction h x = 0) :
    ∃ y : I → ZMod n, m • y = x := by
  have hdvd (i : I) : m ∣ (x i).val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hi := congrFun hx i
    simpa only [zmodPiReduction_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
      Pi.zero_apply] using hi
  choose w hw using hdvd
  refine ⟨fun i => (w i : ZMod n), ?_⟩
  funext i
  change m • (w i : ZMod n) = x i
  rw [nsmul_eq_mul, ← Nat.cast_mul, ← hw i, ZMod.natCast_zmod_val]

theorem zmodPiReduction_kernel_character {I : Type*} {n m : ℕ} [NeZero n]
    (h : m ∣ n) (χ : AddChar (I → ZMod n) ℂ) (hχ : χ ^ m = 1)
    (x : I → ZMod n) (hx : zmodPiReduction h x = 0) : χ x = 1 := by
  obtain ⟨y, hy⟩ := zmodPiReduction_kernel_nsmul h x hx
  rw [← hy, AddChar.map_nsmul_eq_pow]
  exact congrArg (fun ψ : AddChar (I → ZMod n) ℂ => ψ y) hχ

theorem exists_zmodPiReduction_character {I : Type*} {n m : ℕ} [NeZero n]
    (h : m ∣ n) (χ : AddChar (I → ZMod n) ℂ) (hχ : χ ^ m = 1) :
    ∃ ψ : AddChar (I → ZMod m) ℂ,
      characterPullback (zmodPiReduction h) ψ = χ ∧ orderOf ψ = orderOf χ := by
  let q := zmodPiReduction (I := I) h
  let f := q.toMultiplicative
  have hf : Function.Surjective f := zmodPiReduction_surjective h
  let g := χ.toMonoidHom.toHomUnits
  have hker : f.ker ≤ g.ker := by
    intro x hx
    apply Units.ext
    change χ x.toAdd = 1
    exact zmodPiReduction_kernel_character h χ hχ x.toAdd hx
  let lifted := f.liftOfSurjective hf ⟨g, hker⟩
  let ψ : AddChar (I → ZMod m) ℂ :=
    AddChar.toMonoidHomEquiv.symm ((Units.coeHom ℂ).comp lifted)
  have heq : characterPullback q ψ = χ := by
    apply AddChar.ext
    intro x
    change (lifted (f (Multiplicative.ofAdd x)) : ℂ) = χ x
    simp only [lifted, MonoidHom.liftOfSurjective,
      MonoidHom.liftOfRightInverse_comp_apply]
    rfl
  refine ⟨ψ, heq, ?_⟩
  rw [← characterPullback_order q (zmodPiReduction_surjective h) ψ, heq]

theorem exists_primePower_character_descent {I : Type*} {p A a : ℕ}
    [NeZero (p ^ A)] (ha : a ≤ A) (χ : AddChar (I → ZMod (p ^ A)) ℂ)
    (hχ : orderOf χ = p ^ a) :
    ∃ ψ : AddChar (I → ZMod (p ^ a)) ℂ,
      characterPullback (zmodPiReduction (pow_dvd_pow p ha)) ψ = χ ∧
      orderOf ψ = p ^ a := by
  have hpow : χ ^ (p ^ a) = 1 := by
    rw [← hχ]
    exact pow_orderOf_eq_one χ
  obtain ⟨ψ, hψ, hord⟩ := exists_zmodPiReduction_character (pow_dvd_pow p ha) χ hpow
  exact ⟨ψ, hψ, hord.trans hχ⟩

end Erdos3

end

section

namespace Erdos3

theorem zmod_character_order_dvd {I : Type*} {N : ℕ}
    (χ : AddChar (I → ZMod N) ℂ) : orderOf χ ∣ N := by
  apply orderOf_dvd_of_pow_eq_one
  ext x
  rw [AddChar.pow_apply, ← AddChar.map_nsmul_eq_pow]
  have hx : N • x = 0 := by
    funext i
    simp only [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [hx, AddChar.map_zero_eq_one, AddChar.one_apply]

theorem zmod_character_order_pos {I : Type*} {N : ℕ} [NeZero N]
    (χ : AddChar (I → ZMod N) ℂ) : 0 < orderOf χ := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hdvd := zmod_character_order_dvd χ
  rw [hz, zero_dvd_iff] at hdvd
  exact NeZero.ne N hdvd

theorem exists_characterOrder_descent {I : Type*} {N : ℕ} [NeZero N]
    (χ : AddChar (I → ZMod N) ℂ) :
    ∃ ψ : AddChar (I → ZMod (orderOf χ)) ℂ,
      characterPullback (zmodPiReduction (zmod_character_order_dvd χ)) ψ = χ ∧
      orderOf ψ = orderOf χ ∧
      (∀ x, χ x = ψ (zmodPiReduction (zmod_character_order_dvd χ) x)) ∧
      ∀ b : I → ℤ, χ (fun i => (b i : ZMod N)) =
        ψ (fun i => (b i : ZMod (orderOf χ))) := by
  obtain ⟨ψ, hpull, horder⟩ := exists_zmodPiReduction_character
    (zmod_character_order_dvd χ) χ (pow_orderOf_eq_one χ)
  have hpoint (x : I → ZMod N) :
      χ x = ψ (zmodPiReduction (zmod_character_order_dvd χ) x) :=
    (congrArg (fun η : AddChar (I → ZMod N) ℂ => η x) hpull).symm
  refine ⟨ψ, hpull, horder, hpoint, ?_⟩
  intro b
  have hred : zmodPiReduction (zmod_character_order_dvd χ)
      (fun i => (b i : ZMod N)) = (fun i => (b i : ZMod (orderOf χ))) := by
    funext i
    exact map_intCast (ZMod.castHom (zmod_character_order_dvd χ) (ZMod (orderOf χ))) (b i)
  rw [hpoint, hred]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem stdAddChar_mul_modulus_ratio {n m d : ℕ} [NeZero n] [NeZero m] [NeZero d]
    (h : m ∣ n) (hn : n = m * d) (x : ZMod n) :
    ZMod.stdAddChar ((d : ZMod n) * x) =
      ZMod.stdAddChar (ZMod.castHom h (ZMod m) x) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_natCast d, ← Int.cast_mul, ZMod.stdAddChar_coe,
    map_intCast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  rw [hn, Nat.cast_mul]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp

theorem stdAddChar_primePower_scaling {p A a : ℕ} [NeZero p]
    (ha : a ≤ A) (x : ZMod (p ^ A)) :
    ZMod.stdAddChar (((p ^ (A - a) : ℕ) : ZMod (p ^ A)) * x) =
      ZMod.stdAddChar (ZMod.castHom (pow_dvd_pow p ha) (ZMod (p ^ a)) x) :=
  stdAddChar_mul_modulus_ratio (pow_dvd_pow p ha) (pow_mul_pow_sub p ha).symm x

theorem stdAddChar_primePower_row_scaling {I : Type*} [Fintype I]
    {p A a : ℕ} [NeZero p] (ha : a ≤ A)
    (coeff : I → ZMod (p ^ a)) (x : I → ZMod (p ^ A)) :
    ZMod.stdAddChar (∑ i,
      ((p ^ (A - a) : ℕ) : ZMod (p ^ A)) * ((coeff i).val : ZMod (p ^ A)) * x i) =
    ZMod.stdAddChar (∑ i, coeff i * zmodPiReduction (pow_dvd_pow p ha) x i) := by
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [stdAddChar_primePower_scaling ha]
  congr 1
  simp only [map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val,
    zmodPiReduction_apply]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CharacterCoordinateScale
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def latticeCharacterCoordinates {I : Type*} [DecidableEq I] (χ : AddChar (I → ℤ) ℂ) (i : I) : ℂ :=
  χ (Pi.single i 1)

theorem integerVector_sum_single {I : Type*} [Fintype I] [DecidableEq I] (v : I → ℤ) :
    v = ∑ i, v i • (Pi.single i 1 : I → ℤ) := by
  ext i
  simp [Pi.single_apply]

theorem latticeCharacter_eval {I : Type*} [Fintype I] [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (v : I → ℤ) :
    χ v = ∏ i, latticeCharacterCoordinates χ i ^ (v i : ℤ) := by
  have hsum (s : Finset I) : χ (∑ i ∈ s, v i • (Pi.single i 1 : I → ℤ)) =
      ∏ i ∈ s, latticeCharacterCoordinates χ i ^ (v i : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, χ.map_add_eq_mul, ih]
      rw [χ.map_zsmul_eq_zpow]
      rfl
  rw [integerVector_sum_single v]
  convert hsum Finset.univ using 1
  apply Finset.prod_congr rfl
  intro i _
  simp [Pi.single_apply]

theorem latticeCharacterCoordinates_injective {I : Type*} [Fintype I] [DecidableEq I] :
    Function.Injective (latticeCharacterCoordinates (I := I)) := by
  intro χ ψ h
  ext v
  rw [latticeCharacter_eval, latticeCharacter_eval, h]

theorem latticeCharacterCoordinates_pow {I : Type*} [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (n : ℕ) (i : I) :
    latticeCharacterCoordinates (χ ^ n) i = latticeCharacterCoordinates χ i ^ n := rfl

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem latticeCharacter_coordinate_order_dvd {I : Type*} [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (a : ℕ) (hχ : χ ^ a = 1) (i : I) :
    orderOf (latticeCharacterCoordinates χ i) ∣ a :=
  orderOf_dvd_iff_pow_eq_one.mpr
    (congrArg (fun ψ : AddChar (I → ℤ) ℂ => ψ (Pi.single i 1)) hχ)

theorem latticeCharacter_coordinate_order_pos {I : Type*} [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (hχ : 0 < orderOf χ) (i : I) :
    0 < orderOf (latticeCharacterCoordinates χ i) :=
  Nat.pos_of_dvd_of_pos
    (latticeCharacter_coordinate_order_dvd χ (orderOf χ) (pow_orderOf_eq_one χ) i) hχ

theorem latticeCharacter_order_le_product {I : Type*} [Fintype I] [DecidableEq I]
    (χ : AddChar (I → ℤ) ℂ) (hχ : 0 < orderOf χ) :
    orderOf χ ≤ ∏ i, orderOf (latticeCharacterCoordinates χ i) := by
  have hpos : 0 < ∏ i, orderOf (latticeCharacterCoordinates χ i) :=
    Finset.prod_pos (fun i _ => latticeCharacter_coordinate_order_pos χ hχ i)
  apply Nat.le_of_dvd hpos
  apply orderOf_dvd_iff_pow_eq_one.mpr
  apply latticeCharacterCoordinates_injective
  funext i
  rw [latticeCharacterCoordinates_pow]
  change (latticeCharacterCoordinates χ i) ^ (∏ j, orderOf (latticeCharacterCoordinates χ j)) = 1
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem exists_coordinate_order_power_ge {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (χ : AddChar (I → ℤ) ℂ) (hχ : 0 < orderOf χ) :
    ∃ i, 0 < orderOf (latticeCharacterCoordinates χ i) ∧
      orderOf χ ≤ orderOf (latticeCharacterCoordinates χ i) ^ Fintype.card I := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => orderOf (latticeCharacterCoordinates χ i)) Finset.univ_nonempty
  refine ⟨i, latticeCharacter_coordinate_order_pos χ hχ i, (latticeCharacter_order_le_product χ hχ).trans ?_⟩
  calc
    _ ≤ ∏ _j : I, orderOf (latticeCharacterCoordinates χ i) :=
      Finset.prod_le_prod (fun coordinate hcoordinate => hi coordinate hcoordinate)
    _ = _ := by simp

end Erdos3

end

section

namespace Erdos3

abbrev TorsionLatticeCharacter (I : Type*) (a : ℕ) :=
  {χ : AddChar (I → ℤ) ℂ // χ ^ a = 1}

noncomputable def torsionCharacterCoordinates {I : Type*} [DecidableEq I] {a : ℕ} [NeZero a]
    (χ : TorsionLatticeCharacter I a) (i : I) : rootsOfUnity a ℂ :=
  rootsOfUnity.mkOfPowEq (latticeCharacterCoordinates χ.val i)
    (congrArg (fun ψ : AddChar (I → ℤ) ℂ => ψ (Pi.single i 1)) χ.property)

theorem torsionCharacterCoordinates_injective {I : Type*} [Fintype I] [DecidableEq I]
    {a : ℕ} [NeZero a] :
    Function.Injective (torsionCharacterCoordinates (I := I) (a := a)) := by
  intro χ ψ h
  apply Subtype.ext
  apply latticeCharacterCoordinates_injective
  funext i
  exact congrArg (fun z : rootsOfUnity a ℂ => (z.val : ℂ)) (congrFun h i)

noncomputable instance torsionLatticeCharacterFintype (I : Type*) [Fintype I] (a : ℕ) [NeZero a] :
    Fintype (TorsionLatticeCharacter I a) := by
  classical
  let _ : Fintype (rootsOfUnity a ℂ) := Fintype.ofFinite _
  exact Fintype.ofInjective torsionCharacterCoordinates torsionCharacterCoordinates_injective

theorem torsionLatticeCharacter_card_le (I : Type*) [Fintype I] (a : ℕ) [NeZero a] :
    Fintype.card (TorsionLatticeCharacter I a) ≤ a ^ Fintype.card I := by
  classical
  let _ : Fintype (rootsOfUnity a ℂ) := Fintype.ofFinite _
  have h := Fintype.card_le_of_injective torsionCharacterCoordinates
    (torsionCharacterCoordinates_injective (I := I) (a := a))
  have hc : Fintype.card (rootsOfUnity a ℂ) = a := by
    rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]
  rw [Fintype.card_fun, hc] at h
  exact h

end Erdos3

end

section

namespace Erdos3

theorem exists_coordinate_order_rpow_ge {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (χ : AddChar (I → ℤ) ℂ) (hχ : 0 < orderOf χ) :
    ∃ i, 0 < orderOf (latticeCharacterCoordinates χ i) ∧
      (orderOf χ : ℝ) ^ (1 / (Fintype.card I : ℝ)) ≤ orderOf (latticeCharacterCoordinates χ i) := by
  obtain ⟨i, hi, hpow⟩ := exists_coordinate_order_power_ge χ hχ
  refine ⟨i, hi, ?_⟩
  have hq : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have hpowR : (orderOf χ : ℝ) ≤ (orderOf (latticeCharacterCoordinates χ i) : ℝ) ^ Fintype.card I := by
    exact_mod_cast hpow
  have hb : (0 : ℝ) ≤ orderOf (latticeCharacterCoordinates χ i) := Nat.cast_nonneg _
  calc
    _ ≤ ((orderOf (latticeCharacterCoordinates χ i) : ℝ) ^ Fintype.card I) ^
        (1 / (Fintype.card I : ℝ)) := Real.rpow_le_rpow (Nat.cast_nonneg _) hpowR (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hb, mul_one_div_cancel hq.ne', Real.rpow_one]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerCokernelExponent
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def integerCokernelExponent {I : Type*} (L : Submodule ℤ (I → ℤ)) : ℕ :=
  AddMonoid.exponent ((I → ℤ) ⧸ L.toAddSubgroup)

theorem integerCokernel_finite {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ) [NeZero m]
    (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    Finite ((I → ℤ) ⧸ L.toAddSubgroup) := by
  have h := residueLatticeImage_card_mul_index L m hperiod
  have hindex : L.toAddSubgroup.index ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact (pow_ne_zero _ (NeZero.ne m)) h.symm
  let : L.toAddSubgroup.FiniteIndex := ⟨hindex⟩
  infer_instance

theorem integerCokernelExponent_pos {I : Type*} (L : Submodule ℤ (I → ℤ))
    [Finite ((I → ℤ) ⧸ L.toAddSubgroup)] : 0 < integerCokernelExponent L :=
  AddMonoid.ExponentExists.of_finite.exponent_pos

theorem integerCokernelExponent_period {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) :
    integerScalarLattice I (integerCokernelExponent L : ℤ) ≤ L := by
  rintro y ⟨z, rfl⟩
  change (integerCokernelExponent L : ℤ) • z ∈ L
  rw [natCast_zsmul]
  have h := AddMonoid.exponent_nsmul_eq_zero (QuotientAddGroup.mk' L.toAddSubgroup z)
  rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
  exact h

theorem integerCokernelExponent_dvd_period {I : Type*} [Fintype I]
    (L : Submodule ℤ (I → ℤ)) (m : ℕ)
    (hperiod : integerScalarLattice I (m : ℤ) ≤ L) :
    integerCokernelExponent L ∣ m := by
  apply AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero
  intro x
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective L.toAddSubgroup x
  rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  change m • z ∈ L
  have h := hperiod ((integerScalarLattice_mem (m : ℤ) _).mpr ⟨z, rfl⟩)
  simpa only [natCast_zsmul] using h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FiniteConditionedMass
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FiniteProbabilityWeights Ω where
  weight _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem uniform_mean {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) :
    (uniform Ω).mean f = 𝔼 x, f x := by
  simp only [mean, uniform, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  exact mul_comm _ _

theorem uniform_complexMean {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℂ) :
    (uniform Ω).complexMean f = 𝔼 x, f x := by
  simp only [complexMean, uniform, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  exact mul_comm _ _

theorem uniform_correlation {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℂ) :
    (uniform Ω).correlation f g = 𝔼 x, f x * star (g x) :=
  uniform_complexMean _

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

noncomputable def eventProbability {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
    (E : Ω → Prop) : ℝ := by
  classical
  exact p.mean (fun x => if E x then 1 else 0)

theorem eventProbability_nonneg {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
    (E : Ω → Prop) : 0 ≤ p.eventProbability E := by
  classical
  exact p.mean_nonneg (fun x => by split_ifs <;> norm_num)

theorem eventProbability_false {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
    (E : Ω → Prop) (hE : ∀ x, ¬ E x) : p.eventProbability E = 0 := by
  classical
  simp only [eventProbability, hE, ite_false]
  exact p.mean_const 0

theorem eventProbability_mono {Ω : Type*} [Fintype Ω] (p : FiniteProbabilityWeights Ω)
    (E F : Ω → Prop) (hEF : ∀ x, E x → F x) : p.eventProbability E ≤ p.eventProbability F := by
  classical
  apply p.mean_mono
  intro x
  by_cases hE : E x
  · simp [hE, hEF x hE]
  · simp only [hE, ite_false]
    split_ifs <;> norm_num

theorem eventProbability_union_bound {Ω C : Type*} [Fintype Ω] [Fintype C]
    (p : FiniteProbabilityWeights Ω) (E : Ω → Prop) (F : C → Ω → Prop)
    (hEF : ∀ x, E x → ∃ c, F c x) :
    p.eventProbability E ≤ ∑ c, p.eventProbability (F c) := by
  classical
  have hpoint (x) : (if E x then (1 : ℝ) else 0) ≤ ∑ c, if F c x then (1 : ℝ) else 0 := by
    by_cases hE : E x
    · obtain ⟨c, hc⟩ := hEF x hE
      have h := Finset.single_le_sum (s := Finset.univ)
        (f := fun c => if F c x then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ c)
      simpa only [hE, hc, ite_true] using h
    · simp only [hE, ite_false]
      exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
  apply (p.mean_mono hpoint).trans_eq
  simp only [eventProbability, mean, Finset.mul_sum]
  exact Finset.sum_comm

theorem mean_pi_product {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (v : ∀ j, Ω j → ℝ) :
    (pi p).mean (fun x => ∏ j, v j (x j)) = ∏ j, (p j).mean (v j) := by
  classical
  change (∑ x : ∀ j, Ω j, (∏ j, (p j).weight (x j)) * (∏ j, v j (x j))) =
    ∏ j, ∑ x, (p j).weight x * v j x
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun j (x : Ω j) => (p j).weight x * v j x)).symm

theorem eventProbability_pi {J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)] (p : ∀ j, FiniteProbabilityWeights (Ω j))
    (E : ∀ j, Ω j → Prop) :
    (pi p).eventProbability (fun x => ∀ j, E j (x j)) = ∏ j, (p j).eventProbability (E j) := by
  classical
  have hpoint (x : ∀ j, Ω j) :
      (@ite ℝ (∀ j, E j (x j)) (Classical.propDecidable _) 1 0) =
        ∏ j, if E j (x j) then (1 : ℝ) else 0 := by
    by_cases h : ∀ j, E j (x j)
    · simp [h]
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
  simpa only [eventProbability] using
    (congrArg (pi p).mean (funext hpoint)).trans
      (mean_pi_product p (fun j y => if E j y then (1 : ℝ) else 0))

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem uniform_mass {Ω : Type*} [Fintype Ω] [Nonempty Ω] (G : Finset Ω) :
    (uniform Ω).mass G = (G.card : ℝ) / Fintype.card Ω := by
  simp [mass, uniform, div_eq_mul_inv]

theorem uniform_condition_weight_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (G : Finset Ω) (hG : 0 < (uniform Ω).mass G) (c : ℝ) (hc : 0 < c)
    (hmass : c ≤ (uniform Ω).mass G) (x : Ω) :
    ((uniform Ω).condition G hG).weight x ≤ c⁻¹ * (Fintype.card Ω : ℝ)⁻¹ := by
  have hcard : (0 : ℝ) ≤ (Fintype.card Ω : ℝ)⁻¹ := by positivity
  change (if x ∈ G then (Fintype.card Ω : ℝ)⁻¹ else 0) / (uniform Ω).mass G ≤ _
  by_cases hx : x ∈ G
  · rw [ite_eq_left hx, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hmass) hcard
  · rw [ite_eq_right hx, zero_div]
    positivity

theorem uniform_condition_mean {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (G : Finset Ω) (hG : 0 < (uniform Ω).mass G) (f : Ω → ℝ) :
    ((uniform Ω).condition G hG).mean f = 𝔼 x : G, f x := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hg : (G.card : ℝ) ≠ 0 := by
    intro hz
    rw [uniform_mass, hz, zero_div] at hG
    exact (lt_irrefl _ hG)
  rw [condition_mean, uniform_mean, uniform_mass, Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card, Finset.sum_coe_sort G f, Fintype.card_coe]
  have hsum : (∑ x, if x ∈ G then f x else 0) = ∑ x ∈ G, f x := by simp
  rw [hsum]
  field_simp

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

theorem condition_eventProbability_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FiniteProbabilityWeights Ω) (G : Finset Ω) (hG : 0 < p.mass G) (E : Ω → Prop) :
    (p.condition G hG).eventProbability E ≤ p.eventProbability E / p.mass G := by
  classical
  unfold eventProbability
  rw [condition_mean]
  apply div_le_div_of_nonneg_right _ hG.le
  apply p.mean_mono
  intro x
  by_cases hx : x ∈ G <;> by_cases hE : E x <;> simp [hx, hE]

theorem eventProbability_le_of_weight_le {Ω : Type*} [Fintype Ω]
    (p q : FiniteProbabilityWeights Ω) (C : ℝ)
    (hw : ∀ x, p.weight x ≤ C * q.weight x) (E : Ω → Prop) :
    p.eventProbability E ≤ C * q.eventProbability E := by
  classical
  unfold eventProbability mean
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : E x <;> simp [hx, hw x]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem disjoint_cells_card_mul_le {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    (μ : Measure X) (C : Ω → Set X) (A : Set X) (v : ℝ)
    (hdis : Pairwise (fun a b => Disjoint (C a) (C b))) (hm : ∀ ω, MeasurableSet (C ω))
    (hfin : ∀ ω, μ (C ω) ≠ ⊤) (hv : ∀ ω, μ.real (C ω) = v)
    (hsub : ∀ ω, C ω ⊆ A) (hA : μ A ≠ ⊤) :
    (Fintype.card Ω : ℝ) * v ≤ μ.real A := by
  have heq : μ.real (⋃ ω, C ω) = (Fintype.card Ω : ℝ) * v := by
    rw [measureReal_iUnion_fintype hdis hm hfin]
    simp only [hv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← heq]
  exact measureReal_mono (Set.iUnion_subset hsub) hA

theorem finite_cell_event_probability_le {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    (p : FiniteProbabilityWeights Ω) (E : Ω → Prop)
    (μ : Measure X) (C : Ω → Set X) (A : Set X) (M v : ℝ) (hM : 0 ≤ M)
    (hdis : Pairwise (fun a b => Disjoint (C a) (C b))) (hm : ∀ ω, MeasurableSet (C ω))
    (hfin : ∀ ω, μ (C ω) ≠ ⊤) (hv : ∀ ω, μ.real (C ω) = v)
    (hw : ∀ ω, p.weight ω ≤ M * v) (hsub : ∀ ω, E ω → C ω ⊆ A) (hA : μ A ≠ ⊤) :
    p.eventProbability E ≤ M * μ.real A := by
  classical
  let S := Finset.univ.filter E
  have hc : (S.card : ℝ) * v ≤ μ.real A := by
    have h := disjoint_cells_card_mul_le μ (fun ω : S => C ω.val) A v
      (fun a b hab => hdis (Subtype.coe_injective.ne hab))
      (fun ω => hm ω) (fun ω => hfin ω) (fun ω => hv ω)
      (fun ω => hsub ω (Finset.mem_filter.mp ω.property).2) hA
    simpa only [Fintype.card_coe] using h
  calc
    p.eventProbability E = ∑ ω ∈ S, p.weight ω := by
      simp only [FiniteProbabilityWeights.eventProbability, FiniteProbabilityWeights.mean,
        S, Finset.sum_filter, mul_ite, mul_one, mul_zero]
    _ ≤ ∑ _ω ∈ S, M * v := Finset.sum_le_sum (fun ω _ => hw ω)
    _ = M * ((S.card : ℝ) * v) := by simp [mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc hM

end Erdos3

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem condition_mass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FiniteProbabilityWeights Ω) (G R : Finset Ω) (hG : 0 < p.mass G) :
    (p.condition G hG).mass R = p.mass (G ∩ R) / p.mass G := by
  simp only [mass, condition]
  rw [← Finset.sum_div, ← Finset.sum_filter]
  congr 1
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, and_comm]

theorem mass_inter_le_condition_mass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FiniteProbabilityWeights Ω) (G R : Finset Ω) (hG : 0 < p.mass G) :
    p.mass (G ∩ R) ≤ (p.condition G hG).mass R := by
  rw [condition_mass]
  apply (le_div_iff₀ hG).mpr
  exact mul_le_of_le_one_right (p.mass_nonneg _) (p.mass_le_one G)

theorem condition_weight_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FiniteProbabilityWeights Ω) (G : Finset Ω) (hG : 0 < p.mass G)
    (c : ℝ) (hc : 0 < c) (hmass : c ≤ p.mass G) (x : Ω) :
    (p.condition G hG).weight x ≤ c⁻¹ * p.weight x := by
  change (if x ∈ G then p.weight x else 0) / p.mass G ≤ _
  by_cases hx : x ∈ G
  · rw [ite_eq_left hx, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc hmass) (p.nonneg x)
  · rw [ite_eq_right hx, zero_div]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (p.nonneg x)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.CokernelCharacterWitness
noncomputable section
namespace OAI

section

namespace Erdos3

theorem integerCokernel_character {I : Type*} (L : Submodule ℤ (I → ℤ))
    [Finite ((I → ℤ) ⧸ L.toAddSubgroup)] :
    ∃ χ : AddChar (I → ℤ) ℂ, orderOf χ = integerCokernelExponent L ∧
      ∀ x ∈ L, χ x = 1 := by
  obtain ⟨ψ, hψ⟩ := exists_character_order_eq_exponent ((I → ℤ) ⧸ L.toAddSubgroup)
  let q := QuotientAddGroup.mk' L.toAddSubgroup
  refine ⟨characterPullback q ψ,
    (characterPullback_order q (QuotientAddGroup.mk'_surjective _) ψ).trans hψ, ?_⟩
  intro x hx
  change ψ (q x) = 1
  have hzero : q x = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    exact hx
  rw [hzero, ψ.map_zero_eq_one]

theorem integerLattice_pivot_period {I : Type*} [Fintype I] [DecidableEq I]
    (L : Submodule ℤ (I → ℤ)) (A : Matrix I I ℤ) (hAin : A.mulVecLin.range ≤ L) :
    integerScalarLattice I (A.det.natAbs : ℤ) ≤ L := by
  rintro y ⟨z, rfl⟩
  change (A.det.natAbs : ℤ) • z ∈ L
  exact hAin (integerMatrixImage_natAbs_smul A z)

theorem integerCokernelExponent_le_det {I : Type*} [Fintype I] [DecidableEq I]
    (L : Submodule ℤ (I → ℤ)) (A : Matrix I I ℤ) (hA : A.det ≠ 0)
    (hAin : A.mulVecLin.range ≤ L) :
    0 < integerCokernelExponent L ∧ integerCokernelExponent L ≤ A.det.natAbs := by
  let : NeZero A.det.natAbs := ⟨Int.natAbs_ne_zero.mpr hA⟩
  have hp := integerLattice_pivot_period L A hAin
  let : Finite ((I → ℤ) ⧸ L.toAddSubgroup) := integerCokernel_finite L A.det.natAbs hp
  exact ⟨integerCokernelExponent_pos L,
    Nat.le_of_dvd (Int.natAbs_pos.mpr hA) (integerCokernelExponent_dvd_period L A.det.natAbs hp)⟩

theorem exists_bounded_annihilating_character {I : Type*} [Fintype I] [DecidableEq I]
    (L : Submodule ℤ (I → ℤ)) (A : Matrix I I ℤ) (hA : A.det ≠ 0)
    (hAin : A.mulVecLin.range ≤ L) (B : ℕ) (hB : B < integerCokernelExponent L) :
    ∃ χ : AddChar (I → ℤ) ℂ,
      B < orderOf χ ∧ orderOf χ ≤ A.det.natAbs ∧ ∀ x ∈ L, χ x = 1 := by
  let : NeZero A.det.natAbs := ⟨Int.natAbs_ne_zero.mpr hA⟩
  let : Finite ((I → ℤ) ⧸ L.toAddSubgroup) :=
    integerCokernel_finite L A.det.natAbs (integerLattice_pivot_period L A hAin)
  obtain ⟨χ, hχ, hann⟩ := integerCokernel_character L
  refine ⟨χ, ?_, ?_, hann⟩
  · rwa [hχ]
  · rw [hχ]
    exact (integerCokernelExponent_le_det L A hA hAin).2

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.IndependentCharacterEvents
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem independentCharacterEvent_probability_le {I J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (column : ∀ j, Ω j → I → ℤ)
    (χ : AddChar (I → ℤ) ℂ) {q : ℝ}
    (hsingle : ∀ j, (p j).eventProbability (fun x => χ (column j x) = 1) ≤ q) :
    (FiniteProbabilityWeights.pi p).eventProbability (fun x => ∀ j, χ (column j (x j)) = 1) ≤
      q ^ Fintype.card J := by
  rw [FiniteProbabilityWeights.eventProbability_pi p (fun j x => χ (column j x) = 1)]
  calc
    _ ≤ ∏ _j : J, q := Finset.prod_le_prod₀
      (fun j _ => (p j).eventProbability_nonneg _) (fun j _ => hsingle j)
    _ = _ := by simp

theorem largeOrderAnnihilator_probability_le {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (column : ∀ j, Ω j → I → ℤ)
    (bad : (∀ j, Ω j) → Prop) (B R : ℕ) (q : ℕ → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hbad : ∀ x, bad x → ∃ χ : AddChar (I → ℤ) ℂ,
      B < orderOf χ ∧ orderOf χ ≤ R ∧ ∀ j, χ (column j (x j)) = 1)
    (hsingle : ∀ (a : ℕ), B < a → a ≤ R → ∀ χ : AddChar (I → ℤ) ℂ,
      orderOf χ = a → ∀ j, (p j).eventProbability (fun x => χ (column j x) = 1) ≤ q a) :
    (FiniteProbabilityWeights.pi p).eventProbability bad ≤
      ∑ a : Fin R, if B < a.val + 1 then
        ((a.val + 1 : ℕ) : ℝ) ^ Fintype.card I * q (a.val + 1) ^ Fintype.card J else 0 := by
  classical
  let C := Σ a : Fin R, TorsionLatticeCharacter I (a.val + 1)
  let F : C → (∀ j, Ω j) → Prop := fun c x =>
    B < c.1.val + 1 ∧ orderOf c.2.val = c.1.val + 1 ∧ ∀ j, c.2.val (column j (x j)) = 1
  have hcover (x) (hx : bad x) : ∃ c, F c x := by
    obtain ⟨χ, hB, hR, hann⟩ := hbad x hx
    let a : Fin R := ⟨orderOf χ - 1, by omega⟩
    have ha : a.val + 1 = orderOf χ := by dsimp [a]; omega
    let c : TorsionLatticeCharacter I (a.val + 1) := ⟨χ, by rw [ha]; exact pow_orderOf_eq_one χ⟩
    refine ⟨⟨a, c⟩, ?_⟩
    change B < a.val + 1 ∧ orderOf χ = a.val + 1 ∧ ∀ j, χ (column j (x j)) = 1
    exact ⟨by rwa [ha], ha.symm, hann⟩
  apply ((FiniteProbabilityWeights.pi p).eventProbability_union_bound bad F hcover).trans
  change (∑ c : Σ a : Fin R, TorsionLatticeCharacter I (a.val + 1),
    (FiniteProbabilityWeights.pi p).eventProbability (F c)) ≤ _
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro a _
  have hterm (χ : TorsionLatticeCharacter I (a.val + 1)) :
      (FiniteProbabilityWeights.pi p).eventProbability (F ⟨a, χ⟩) ≤
        if B < a.val + 1 then q (a.val + 1) ^ Fintype.card J else 0 := by
    by_cases hB : B < a.val + 1
    · rw [ite_eq_left hB]
      by_cases ho : orderOf χ.val = a.val + 1
      · apply ((FiniteProbabilityWeights.pi p).eventProbability_mono _ _ (fun _ h => h.2.2)).trans
        exact independentCharacterEvent_probability_le p column χ.val
          (hsingle _ hB (by omega) χ.val ho)
      · rw [(FiniteProbabilityWeights.pi p).eventProbability_false _ (fun _ h => ho h.2.1)]
        exact pow_nonneg (hq _) _
    · rw [ite_eq_right hB,
        (FiniteProbabilityWeights.pi p).eventProbability_false _ (fun _ h => hB h.1)]
  calc
    _ ≤ ∑ _χ : TorsionLatticeCharacter I (a.val + 1),
        if B < a.val + 1 then q (a.val + 1) ^ Fintype.card J else 0 :=
      Finset.sum_le_sum (fun χ _ => hterm χ)
    _ = (Fintype.card (TorsionLatticeCharacter I (a.val + 1)) : ℝ) *
        (if B < a.val + 1 then q (a.val + 1) ^ Fintype.card J else 0) := by simp
    _ ≤ ((a.val + 1 : ℕ) : ℝ) ^ Fintype.card I *
        (if B < a.val + 1 then q (a.val + 1) ^ Fintype.card J else 0) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast torsionLatticeCharacter_card_le I (a.val + 1)
      · split_ifs
        · exact pow_nonneg (hq _) _
        · exact le_rfl
    _ = _ := by split_ifs <;> simp

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def RationalHeightLE (q : ℚ) (H : ℕ) : Prop :=
  q.num.natAbs ≤ H ∧ q.den ≤ H

theorem RationalHeightLE.mono {q : ℚ} {H K : ℕ}
    (hq : RationalHeightLE q H) (hHK : H ≤ K) : RationalHeightLE q K :=
  ⟨hq.1.trans hHK, hq.2.trans hHK⟩

theorem rational_fraction_entries_le (a b : ℤ) (hb : b ≠ 0) :
    ((a : ℚ) / b).num.natAbs ≤ a.natAbs ∧
      ((a : ℚ) / b).den ≤ b.natAbs := by
  obtain ⟨c, ha, hd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a hb
  have hc : c ≠ 0 := by
    intro h
    exact hb (by simpa [h] using hd)
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  constructor
  · calc
      _ ≤ c.natAbs * ((a : ℚ) / b).num.natAbs := Nat.le_mul_of_pos_left _ hcpos
      _ = a.natAbs := by simpa only [Int.natAbs_mul] using congrArg Int.natAbs ha.symm
  · calc
      _ ≤ c.natAbs * ((a : ℚ) / b).den := Nat.le_mul_of_pos_left _ hcpos
      _ = b.natAbs := by
        simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hd.symm

theorem rationalHeightLE_fraction (a b : ℤ) (hb : b ≠ 0)
    {H : ℕ} (haH : a.natAbs ≤ H) (hbH : b.natAbs ≤ H) :
    RationalHeightLE ((a : ℚ) / b) H :=
  ⟨(rational_fraction_entries_le a b hb).1.trans haH,
    (rational_fraction_entries_le a b hb).2.trans hbH⟩

section Array

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def arrayDenominator (q : ι → ℚ) : ℕ := ∏ i, (q i).den

def clearedArray (q : ι → ℚ) (i : ι) : ℤ :=
  (q i).num * (∏ j ∈ Finset.univ.erase i, (q j).den : ℕ)

omit [DecidableEq ι] in
theorem arrayDenominator_pos (q : ι → ℚ) : 0 < arrayDenominator q :=
  Finset.prod_pos fun i _ => (q i).den_pos

omit [DecidableEq ι] in
theorem arrayDenominator_le (q : ι → ℚ) {H : ℕ}
    (hq : ∀ i, (q i).den ≤ H) :
    arrayDenominator q ≤ H ^ Fintype.card ι := by
  exact (Finset.prod_le_prod fun i _ => hq i).trans_eq (by simp)

theorem arrayDenominator_eq (q : ι → ℚ) (i : ι) :
    arrayDenominator q = (q i).den * ∏ j ∈ Finset.univ.erase i, (q j).den := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

theorem clearedArray_cast (q : ι → ℚ) (i : ι) :
    (clearedArray q i : ℚ) = (arrayDenominator q : ℚ) * q i := by
  rw [arrayDenominator_eq q i]
  have hq := Rat.num_div_den (q i)
  have hd : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  dsimp only [clearedArray]
  push_cast
  conv_rhs => rhs; rw [← hq]
  field_simp

theorem clearedArray_natAbs_le (q : ι → ℚ) {H : ℕ}
    (hq : ∀ i, RationalHeightLE (q i) H) (i : ι) :
    (clearedArray q i).natAbs ≤ H ^ Fintype.card ι := by
  have hprod : (∏ j ∈ Finset.univ.erase i, (q j).den) ≤
      H ^ (Finset.univ.erase i).card := by
    exact (Finset.prod_le_prod fun j _ => (hq j).2).trans_eq (by simp)
  have hcard : (Finset.univ.erase i).card + 1 = Fintype.card ι := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ i)
  calc
    (clearedArray q i).natAbs =
        (q i).num.natAbs * ∏ j ∈ Finset.univ.erase i, (q j).den := by
      simp only [clearedArray, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ H * H ^ (Finset.univ.erase i).card := Nat.mul_le_mul (hq i).1 hprod
    _ = H ^ Fintype.card ι := by rw [← hcard, pow_succ, mul_comm]

theorem exists_bounded_integer_array (q : ι → ℚ) {H : ℕ}
    (hq : ∀ i, RationalHeightLE (q i) H) :
    ∃ D : ℕ, 0 < D ∧ D ≤ H ^ Fintype.card ι ∧
      ∃ a : ι → ℤ, (∀ i, (a i : ℚ) = (D : ℚ) * q i) ∧
        ∀ i, (a i).natAbs ≤ H ^ Fintype.card ι :=
  ⟨arrayDenominator q, arrayDenominator_pos q,
    arrayDenominator_le q (fun i => (hq i).2), clearedArray q,
    clearedArray_cast q, clearedArray_natAbs_le q hq⟩

end Array

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.LargeCokernelProbability
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

def sampledColumnMatrix {I J : Type*} {Ω : J → Type*}
    (column : ∀ j, Ω j → I → ℤ) (x : ∀ j, Ω j) : Matrix I J ℤ :=
  fun i j => column j (x j) i

theorem sampledColumn_mem_range {I J : Type*} [Fintype J] [DecidableEq J]
    {Ω : J → Type*} (column : ∀ j, Ω j → I → ℤ) (x : ∀ j, Ω j) (j : J) :
    column j (x j) ∈ (sampledColumnMatrix column x).mulVecLin.range := by
  refine ⟨Pi.single j 1, ?_⟩
  exact Matrix.mulVec_single_one _ _

def largeCokernelEvent {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {Ω : J → Type*} (column : ∀ j, Ω j → I → ℤ) (B R : ℕ) (x : ∀ j, Ω j) : Prop :=
  ∃ A : Matrix I I ℤ, A.det ≠ 0 ∧
    A.mulVecLin.range ≤ (sampledColumnMatrix column x).mulVecLin.range ∧
    A.det.natAbs ≤ R ∧ B < integerCokernelExponent (sampledColumnMatrix column x).mulVecLin.range

theorem largeCokernelEvent_character {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Ω : J → Type*} (column : ∀ j, Ω j → I → ℤ) (B R : ℕ) (x : ∀ j, Ω j)
    (hx : largeCokernelEvent column B R x) :
    ∃ χ : AddChar (I → ℤ) ℂ, B < orderOf χ ∧ orderOf χ ≤ R ∧
      ∀ j, χ (column j (x j)) = 1 := by
  obtain ⟨A, hA, hAin, hAR, hB⟩ := hx
  obtain ⟨χ, hχB, hχA, hann⟩ := exists_bounded_annihilating_character
    (sampledColumnMatrix column x).mulVecLin.range A hA hAin B hB
  exact ⟨χ, hχB, hχA.trans hAR,
    fun j => hann _ (sampledColumn_mem_range column x j)⟩

theorem largeCokernel_probability_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {Ω : J → Type*} [∀ j, Fintype (Ω j)]
    (p : ∀ j, FiniteProbabilityWeights (Ω j)) (column : ∀ j, Ω j → I → ℤ)
    (B R : ℕ) (q : ℕ → ℝ) (hq : ∀ a, 0 ≤ q a)
    (hsingle : ∀ (a : ℕ), B < a → a ≤ R → ∀ χ : AddChar (I → ℤ) ℂ,
      orderOf χ = a → ∀ j, (p j).eventProbability (fun x => χ (column j x) = 1) ≤ q a) :
    (FiniteProbabilityWeights.pi p).eventProbability (largeCokernelEvent column B R) ≤
      ∑ a : Fin R, if B < a.val + 1 then
        ((a.val + 1 : ℕ) : ℝ) ^ Fintype.card I * q (a.val + 1) ^ Fintype.card J else 0 :=
  largeOrderAnnihilator_probability_le p column _ B R q hq
    (largeCokernelEvent_character column B R) hsingle

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.CandidateFrontSourceLossBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem le_power_budget {p : ℝ} (hp : 0 ≤ p) {a : ℕ} (ha : 1 ≤ a) :
    p ≤ (p + 2) ^ a := by
  have hbase : (1 : ℝ) ≤ p + 2 := by linarith
  calc
    p ≤ p + 2 := by linarith
    _ ≤ (p + 2) ^ a := by simpa only [pow_one] using pow_le_pow_right₀ hbase ha

theorem shifted_power_budget_le {p : ℝ} (hp : 0 ≤ p) (a b : ℕ) :
    ((p + 2) ^ a + 2) ^ b ≤ (p + 2) ^ ((a + 2) * b) := by
  have hbase : (1 : ℝ) ≤ p + 2 := by linarith
  have hpow : (1 : ℝ) ≤ (p + 2) ^ a := one_le_pow₀ hbase
  have hsq : (4 : ℝ) ≤ (p + 2) ^ 2 := by nlinarith
  have hstep : (p + 2) ^ a + 2 ≤ (p + 2) ^ (a + 2) := by
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (p + 2) ^ a)]
  calc
    _ ≤ ((p + 2) ^ (a + 2)) ^ b := pow_le_pow_left₀ (by positivity) hstep b
    _ = _ := (pow_mul _ _ _).symm

theorem polynomial_budget_comp {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (a b : ℕ) (hpq : q ≤ (p + 2) ^ a) (hqr : r ≤ (q + 2) ^ b) :
    r ≤ (p + 2) ^ ((a + 2) * b) := by
  calc
    r ≤ (q + 2) ^ b := hqr
    _ ≤ ((p + 2) ^ a + 2) ^ b := by gcongr
    _ ≤ _ := shifted_power_budget_le hp a b

def budgetDepthExponent (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => (budgetDepthExponent a d + 2) * a

theorem bounded_depth_budget {p : ℝ} (hp : 0 ≤ p) (a : ℕ) (q : ℕ → ℝ)
    (hq : ∀ d, 0 ≤ q d) (hzero : q 0 ≤ p)
    (hstep : ∀ d, q (d + 1) ≤ (q d + 2) ^ a) (d : ℕ) :
    q d ≤ (p + 2) ^ budgetDepthExponent a d := by
  induction d with
  | zero => simpa only [budgetDepthExponent, pow_one] using hzero.trans (by linarith : p ≤ p + 2)
  | succ d ih => exact polynomial_budget_comp hp (hq d) _ a ih (hstep d)

theorem exponential_budget_comp {p q h : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (a b : ℕ) (hpq : q ≤ (p + 2) ^ a) (hh : h ≤ Real.exp ((q + 2) ^ b)) :
    h ≤ Real.exp ((p + 2) ^ ((a + 2) * b)) := by
  exact hh.trans (Real.exp_le_exp.mpr (polynomial_budget_comp hp hq a b hpq le_rfl))

theorem product_exponential_budget {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (a c : ℕ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf : ∀ i ∈ s, f i ≤ Real.exp ((p + 2) ^ a))
    (hcard : (s.card : ℝ) ≤ (p + 2) ^ c) :
    (∏ i ∈ s, f i) ≤ Real.exp ((p + 2) ^ (a + c)) := by
  calc
    _ ≤ ∏ _i ∈ s, Real.exp ((p + 2) ^ a) := Finset.prod_le_prod₀ hf0 hf
    _ = Real.exp ((s.card : ℝ) * (p + 2) ^ a) := by
      rw [Finset.prod_const, ← Real.exp_nat_mul]
    _ ≤ Real.exp ((p + 2) ^ (a + c)) := by
      apply Real.exp_le_exp.mpr
      rw [pow_add]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcard
        (by positivity : 0 ≤ (p + 2) ^ a)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

def candidateFrontFamilyParameter (cap : ℝ) : ℝ := (cap + 3) ^ 4

theorem candidateFrontFamilyBounds (cap native : ℝ) (layers variableCount : ℕ)
    (hcap : 0 ≤ cap) (hnative : native ≤ cap)
    (hlayers : (layers : ℝ) ≤ cap) (hvariableCount : (variableCount : ℝ) ≤ cap) :
    0 ≤ candidateFrontFamilyParameter cap ∧
    cap ≤ candidateFrontFamilyParameter cap ∧
    2 * max native 3 ≤ candidateFrontFamilyParameter cap ∧
    Real.exp (max native 3) *
      (1 + (layers : ℝ) * (((layers + 1 : ℕ) : ℝ) *
        ((variableCount + 1 : ℕ) : ℝ) ^ layers)) ≤ Real.exp (candidateFrontFamilyParameter cap) := by
  have hbase : 1 ≤ cap + 3 := by linarith
  have hsq : (cap + 3) ^ 2 ≤ candidateFrontFamilyParameter cap :=
    pow_le_pow_right₀ hbase (by decide)
  have hcapFamily : cap ≤ candidateFrontFamilyParameter cap :=
    (by nlinarith [sq_nonneg cap] : cap ≤ (cap + 3) ^ 2).trans hsq
  have hmax : max native 3 ≤ cap + 3 := max_le (by linarith) (by linarith)
  have hperiod : 2 * max native 3 ≤ candidateFrontFamilyParameter cap :=
    (by nlinarith [sq_nonneg cap] : 2 * max native 3 ≤ (cap + 3) ^ 2).trans hsq
  have hplus : cap + 1 ≤ Real.exp cap := Real.add_one_le_exp cap
  have hLayerExp : (layers : ℝ) ≤ Real.exp cap := hlayers.trans (by linarith)
  have hLayerOneExp : ((layers + 1 : ℕ) : ℝ) ≤ Real.exp cap := by
    push_cast
    linarith
  have hVariableExp : ((variableCount + 1 : ℕ) : ℝ) ≤ Real.exp cap := by
    push_cast
    linarith
  have hpower : ((variableCount + 1 : ℕ) : ℝ) ^ layers ≤ Real.exp (cap ^ 2) := by
    calc
      _ ≤ (Real.exp cap) ^ layers := pow_le_pow_left₀ (Nat.cast_nonneg _) hVariableExp layers
      _ = Real.exp ((layers : ℝ) * cap) := (Real.exp_nat_mul cap layers).symm
      _ ≤ Real.exp (cap ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hproduct : (layers : ℝ) * (((layers + 1 : ℕ) : ℝ) *
      ((variableCount + 1 : ℕ) : ℝ) ^ layers) ≤ Real.exp (2 * cap + cap ^ 2) := by
    calc
      _ ≤ Real.exp cap * (Real.exp cap * Real.exp (cap ^ 2)) := by
        gcongr
      _ = Real.exp (2 * cap + cap ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
  have hone : 1 ≤ Real.exp (2 * cap + cap ^ 2) := Real.one_le_exp (by positivity)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsum : 1 + (layers : ℝ) * (((layers + 1 : ℕ) : ℝ) *
      ((variableCount + 1 : ℕ) : ℝ) ^ layers) ≤ Real.exp (2 * cap + cap ^ 2 + 1) := by
    calc
      _ ≤ 2 * Real.exp (2 * cap + cap ^ 2) := by linarith
      _ ≤ Real.exp 1 * Real.exp (2 * cap + cap ^ 2) :=
        mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = Real.exp (2 * cap + cap ^ 2 + 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
  refine ⟨by unfold candidateFrontFamilyParameter; positivity, hcapFamily, hperiod, ?_⟩
  calc
    _ ≤ Real.exp (max native 3) * Real.exp (2 * cap + cap ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_nonneg _)
    _ = Real.exp (max native 3 + (2 * cap + cap ^ 2 + 1)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((cap + 3) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ Real.exp (candidateFrontFamilyParameter cap) := Real.exp_le_exp.mpr hsq

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

noncomputable def iteratedPowerBudget (a : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | n + 1 => (iteratedPowerBudget a p n + 2) ^ a

@[simp] theorem iteratedPowerBudget_zero (a : ℕ) (p : ℝ) : iteratedPowerBudget a p 0 = p := rfl

@[simp] theorem iteratedPowerBudget_succ (a : ℕ) (p : ℝ) (n : ℕ) :
    iteratedPowerBudget a p (n + 1) = (iteratedPowerBudget a p n + 2) ^ a := rfl

theorem iteratedPowerBudget_nonneg (a : ℕ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    0 ≤ iteratedPowerBudget a p n := by
  induction n with
  | zero => exact hp
  | succ n ih => exact pow_nonneg (by linarith) _

theorem iteratedPowerBudget_monotone {a : ℕ} (ha : 1 ≤ a) {p : ℝ} (hp : 0 ≤ p) :
    Monotone (iteratedPowerBudget a p) := by
  apply monotone_nat_of_le_succ
  intro n
  exact le_power_budget (iteratedPowerBudget_nonneg a hp n) ha

theorem iteratedPowerBudget_ge {a : ℕ} (ha : 1 ≤ a) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    p ≤ iteratedPowerBudget a p n :=
  iteratedPowerBudget_monotone ha hp (Nat.zero_le n)

theorem iteratedPowerBudget_le_power (a : ℕ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    iteratedPowerBudget a p n ≤ (p + 2) ^ budgetDepthExponent a n :=
  bounded_depth_budget hp a (iteratedPowerBudget a p)
    (iteratedPowerBudget_nonneg a hp) le_rfl (fun _ => le_rfl) n

end Erdos3

end

section

namespace Erdos3

theorem powerCover_index_allowance_le_exp (l m d : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hl : (l : ℝ) ≤ Real.exp p) (hm : (m : ℝ) ≤ Real.exp p) (hd : (d : ℝ) ≤ p) :
    (((l * m) ^ d : ℕ) : ℝ) ≤ Real.exp (2 * p ^ 2) := by
  have hprod : (l : ℝ) * m ≤ Real.exp (2 * p) := by
    calc
      _ ≤ Real.exp p * Real.exp p := mul_le_mul hl hm (by positivity) (by positivity)
      _ = Real.exp (2 * p) := by rw [← Real.exp_add]; congr 1; ring
  rw [Nat.cast_pow, Nat.cast_mul]
  calc
    _ ≤ (Real.exp (2 * p)) ^ d := pow_le_pow_left₀ (by positivity) hprod d
    _ = Real.exp ((d : ℝ) * (2 * p)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (2 * p ^ 2) := Real.exp_le_exp.mpr (by nlinarith)

theorem powerCover_grid_allowance_le_exp (l m : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hl : (l : ℝ) ≤ Real.exp p) (hm : (m : ℝ) ≤ Real.exp p) :
    (((l * m) * l : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ 2) := by
  push_cast
  calc
    _ ≤ Real.exp p * Real.exp p * Real.exp p :=
      mul_le_mul (mul_le_mul hl hm (by positivity) (by positivity)) hl
        (by positivity) (by positivity)
    _ = Real.exp (3 * p) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem quadratic_shift_exp_budget (C : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (((p + 2) ^ 2 + C) ^ C) ≤
      Real.exp ((p + (2 * C + 5)) ^ (2 * C + 5)) := by
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hbase : (p + 2) ^ 2 + C ≤ (p + (2 * C + 5)) ^ 2 := by nlinarith
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ ((p + (2 * C + 5)) ^ 2) ^ C := pow_le_pow_left₀ (by positivity) hbase C
    _ = (p + (2 * C + 5)) ^ (2 * C) := (pow_mul _ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem candidateFrontSourceLossBounds (cap p q u pModel native bin : ℝ)
    (hcap : 3 ≤ cap)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) (hmodel : 0 ≤ pModel)
    (hnative : 0 ≤ native) (hbin : 0 ≤ bin)
    (hpCap : p ≤ cap) (hqCap : q ≤ cap) (huCap : u ≤ cap)
    (hmodelCap : pModel ≤ cap) (hnativeCap : native ≤ cap) (hbinU : bin ≤ u) :
    let Q := max (max native 3) (2 * u + 4 * pModel + 20)
    let r := q + bin + Q + 6
    let M := 2 * p + q + p * (bin + (2 * Q + 2 * u + 4 * pModel + 34)) + 2
    0 ≤ Q ∧ Q ≤ 6 * cap + 20 ∧
      0 ≤ r ∧ r ≤ (cap + 3) ^ 4 ∧
      0 ≤ M ∧ M ≤ (cap + 3) ^ 4 := by
  let Q := max (max native 3) (2 * u + 4 * pModel + 20)
  have hc0 : 0 ≤ cap := le_trans (by norm_num) hcap
  have hQ0 : 0 ≤ Q := (hnative.trans (le_max_left _ _)).trans (le_max_left _ _)
  have hQcap : Q ≤ 6 * cap + 20 := by
    apply max_le
    · exact max_le (by linarith only [hnativeCap, hc0]) (by linarith only [hcap])
    · linarith only [huCap, hmodelCap]
  have hbinCap : bin ≤ cap := hbinU.trans huCap
  have hterm0 : 0 ≤ bin + (2 * Q + 2 * u + 4 * pModel + 34) := by positivity
  have hterm : bin + (2 * Q + 2 * u + 4 * pModel + 34) ≤ 19 * cap + 74 := by
    linarith only [hbinCap, hQcap, huCap, hmodelCap]
  have hproduct := mul_le_mul hpCap hterm hterm0 hc0
  have hmass : 2 * p + q + p * (bin + (2 * Q + 2 * u + 4 * pModel + 34)) + 2 ≤
      19 * cap ^ 2 + 77 * cap + 2 := by
    nlinarith only [hpCap, hqCap, hproduct]
  have hresidual : q + bin + Q + 6 ≤ 8 * cap + 26 := by
    linarith only [hqCap, hbinCap, hQcap]
  have hquartic : (cap + 3) ^ 4 = cap ^ 4 + 12 * cap ^ 3 + 54 * cap ^ 2 +
      108 * cap + 81 := by ring
  have hc2 : 0 ≤ cap ^ 2 := pow_nonneg hc0 _
  have hc3 : 0 ≤ cap ^ 3 := pow_nonneg hc0 _
  have hc4 : 0 ≤ cap ^ 4 := pow_nonneg hc0 _
  have hresidualQuartic : 8 * cap + 26 ≤ (cap + 3) ^ 4 := by
    rw [hquartic]
    linarith only [hc0, hc2, hc3, hc4]
  have hmassQuartic : 19 * cap ^ 2 + 77 * cap + 2 ≤ (cap + 3) ^ 4 := by
    rw [hquartic]
    linarith only [hc0, hc2, hc3, hc4]
  exact ⟨hQ0, hQcap, by positivity, hresidual.trans hresidualQuartic,
    by positivity, hmass.trans hmassQuartic⟩

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerColumnMinor
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem integer_det_natAbs_le (A : Matrix ι ι ℤ) {H : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ H) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  have h := Matrix.det_le (A := A) (abv := AbsoluteValue.abs) (x := (H : ℤ))
    (fun i j => show |A i j| ≤ (H : ℤ) from by
      simpa only [← Int.natCast_natAbs] using (show
        ((A i j).natAbs : ℤ) ≤ (H : ℤ) from by exact_mod_cast hA i j))
  change |A.det| ≤ (Fintype.card ι).factorial • (H : ℤ) ^ Fintype.card ι at h
  rw [← Int.natCast_natAbs, nsmul_eq_mul] at h
  exact_mod_cast h

theorem integer_cramer_natAbs_le (A : Matrix ι ι ℤ) (b : ι → ℤ) {H : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ H) (hb : ∀ i, (b i).natAbs ≤ H) (i : ι) :
    (A.cramer b i).natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  rw [Matrix.cramer_apply]
  apply integer_det_natAbs_le
  intro j k
  rw [Matrix.updateCol_apply]
  split
  · exact hb j
  · exact hA j k

def rationalCramerSolution (A : Matrix ι ι ℚ) (b : ι → ℚ) : ι → ℚ :=
  A.det⁻¹ • A.cramer b

theorem rationalCramerSolution_solves (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (hA : A.det ≠ 0) : A *ᵥ rationalCramerSolution A b = b := by
  rw [rationalCramerSolution, Matrix.mulVec_smul, Matrix.mulVec_cramer,
    smul_smul, inv_mul_cancel₀ hA, one_smul]

theorem rationalCramerSolution_unique (A : Matrix ι ι ℚ) (b x : ι → ℚ)
    (hA : A.det ≠ 0) (hx : A *ᵥ x = b) : x = rationalCramerSolution A b := by
  apply Matrix.mulVec_injective_of_isUnit (A.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr hA))
  exact hx.trans (rationalCramerSolution_solves A b hA).symm

theorem integerCramerSolution_apply (A : Matrix ι ι ℤ) (b : ι → ℤ) (i : ι) :
    rationalCramerSolution (A.map (Int.castRingHom ℚ)) (fun j => (b j : ℚ)) i =
      (A.cramer b i : ℚ) / (A.det : ℚ) := by
  have hdet : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det A).symm
  have hnum : (A.map (Int.castRingHom ℚ)).cramer (fun j => (b j : ℚ)) i =
      (A.cramer b i : ℚ) := by
    rw [Matrix.cramer_apply, Matrix.cramer_apply]
    have h := ((Int.castRingHom ℚ).map_det (A.updateCol i b)).symm
    change ((A.updateCol i b).map (Int.castRingHom ℚ)).det = _ at h
    rw [Matrix.map_updateCol] at h
    exact h
  simp only [rationalCramerSolution, Pi.smul_apply, smul_eq_mul, hdet, hnum,
    div_eq_mul_inv, mul_comm]

theorem integerCramerSolution_height (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (hdet : A.det ≠ 0) {H : ℕ} (hA : ∀ i j, (A i j).natAbs ≤ H)
    (hb : ∀ i, (b i).natAbs ≤ H) (i : ι) :
    RationalHeightLE
      (rationalCramerSolution (A.map (Int.castRingHom ℚ)) (fun j => (b j : ℚ)) i)
      ((Fintype.card ι).factorial * H ^ Fintype.card ι) := by
  rw [integerCramerSolution_apply]
  exact rationalHeightLE_fraction _ _ hdet (integer_cramer_natAbs_le A b hA hb i)
    (integer_det_natAbs_le A hA)

theorem exists_bounded_integer_system_solution (A : Matrix ι ι ℤ) (b : ι → ℤ)
    (hdet : A.det ≠ 0) {H : ℕ} (hA : ∀ i j, (A i j).natAbs ≤ H)
    (hb : ∀ i, (b i).natAbs ≤ H) :
    ∃ x : ι → ℚ, (A.map (Int.castRingHom ℚ)) *ᵥ x = (fun i => (b i : ℚ)) ∧
      ∀ i, RationalHeightLE (x i)
        ((Fintype.card ι).factorial * H ^ Fintype.card ι) := by
  refine ⟨rationalCramerSolution _ _, rationalCramerSolution_solves _ _ ?_,
    integerCramerSolution_height A b hdet hA hb⟩
  have h : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) :=
    ((Int.castRingHom ℚ).map_det A).symm
  rw [h]
  exact_mod_cast hdet

end Erdos3

end

section

namespace Erdos3

theorem integerColumnMinor_range_le {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℤ) (s : I → J) :
    (A.submatrix id s).mulVecLin.range ≤ A.mulVecLin.range := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply Submodule.span_mono
  rintro v ⟨i, rfl⟩
  exact ⟨s i, rfl⟩

theorem integerColumnMinor_det_bound {I J : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I J ℤ) (s : I → J) (H : ℕ) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    (A.submatrix id s).det.natAbs ≤ (Fintype.card I).factorial * H ^ Fintype.card I :=
  integer_det_natAbs_le _ (fun i j => hA i (s j))

theorem nonzeroMinor_largeCokernelEvent {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J]
    {Ω : J → Type*} (column : ∀ j, Ω j → I → ℤ) (x : ∀ j, Ω j) (B H : ℕ)
    (hbound : ∀ i j, (column j (x j) i).natAbs ≤ H)
    (hminor : ∃ s : I → J, ((sampledColumnMatrix column x).submatrix id s).det ≠ 0)
    (hB : B < integerCokernelExponent (sampledColumnMatrix column x).mulVecLin.range) :
    largeCokernelEvent column B ((Fintype.card I).factorial * H ^ Fintype.card I) x := by
  obtain ⟨s, hs⟩ := hminor
  exact ⟨_, hs, integerColumnMinor_range_le _ s,
    integerColumnMinor_det_bound _ s H hbound, hB⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FiniteSupportTranslation
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem translation_difference_zero_off {G : Type*} [AddCommGroup G] [DecidableEq G]
    (w : G → ℝ) (S : Finset G) (hw : ∀ x ∉ S, w x = 0) (v x : G)
    (hx : x ∉ S ∪ S.image (fun y => y + v)) : w (x - v) - w x = 0 := by
  have hxS : x ∉ S := fun h => hx (Finset.mem_union_left _ h)
  have hyS : x - v ∉ S := by
    intro h
    apply hx
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x - v, h, sub_add_cancel x v⟩)
  rw [hw _ hyS, hw _ hxS, sub_self]

theorem finiteSupport_translation_l1_bound {G : Type*} [AddCommGroup G]
    (w : G → ℝ) (S : Finset G) (hw : ∀ x ∉ S, w x = 0) (v : G)
    {B : ℝ} (hB : 0 ≤ B) (hstep : ∀ x, |w (x - v) - w x| ≤ B) :
    (∑' x, |w (x - v) - w x|) ≤ 2 * (S.card : ℝ) * B := by
  classical
  let U := S ∪ S.image (fun y => y + v)
  have hz (x : G) (hx : x ∉ U) : |w (x - v) - w x| = 0 := by
    rw [translation_difference_zero_off w S hw v x hx, abs_zero]
  have hc : (U.card : ℝ) ≤ 2 * (S.card : ℝ) := by
    have hn : U.card ≤ S.card + S.card :=
      (Finset.card_union_le S (S.image (fun y => y + v))).trans
        (Nat.add_le_add_left Finset.card_image_le _)
    exact_mod_cast (show U.card ≤ 2 * S.card by omega)
  calc
    (∑' x, |w (x - v) - w x|) = ∑ x ∈ U, |w (x - v) - w x| :=
      (hasSum_sum_of_ne_finset_zero hz).tsum_eq
    _ ≤ ∑ _x ∈ U, B := Finset.sum_le_sum (fun x _ => hstep x)
    _ = (U.card : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hB

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalRowReduction
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

def rationalSolveHeight (r H : ℕ) : ℕ :=
  r.factorial * (H ^ (r * r + r)) ^ r

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_bounded_rational_system_solution (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (hdet : A.det ≠ 0) {H : ℕ} (hA : ∀ i j, RationalHeightLE (A i j) H)
    (hb : ∀ i, RationalHeightLE (b i) H) :
    ∃ x : ι → ℚ, A *ᵥ x = b ∧
      ∀ i, RationalHeightLE (x i) (rationalSolveHeight (Fintype.card ι) H) := by
  let q : (ι × ι) ⊕ ι → ℚ := Sum.elim (fun p => A p.1 p.2) b
  have hq : ∀ u, RationalHeightLE (q u) H := by
    intro u
    cases u with
    | inl p => exact hA p.1 p.2
    | inr i => exact hb i
  obtain ⟨D, hDpos, _, a, ha, hbound⟩ := exists_bounded_integer_array q hq
  let Z : Matrix ι ι ℤ := fun i j => a (.inl (i, j))
  let c : ι → ℤ := fun i => a (.inr i)
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hZ : Z.map (Int.castRingHom ℚ) = (D : ℚ) • A := by
    ext i j
    exact ha (.inl (i, j))
  have hc : (fun i => (c i : ℚ)) = (D : ℚ) • b := by
    funext i
    exact ha (.inr i)
  have hZdet : Z.det ≠ 0 := by
    have hcast : (Z.det : ℚ) = (D : ℚ) ^ Fintype.card ι * A.det := by
      calc
        (Z.det : ℚ) = (Z.map (Int.castRingHom ℚ)).det :=
          (Int.castRingHom ℚ).map_det Z
        _ = _ := by rw [hZ, Matrix.det_smul]
    have hn := mul_ne_zero (pow_ne_zero (Fintype.card ι) hD) hdet
    rw [← hcast] at hn
    exact_mod_cast hn
  have hZA : ∀ i j, (Z i j).natAbs ≤ H ^ (Fintype.card ι * Fintype.card ι +
      Fintype.card ι) := by
    intro i j
    simpa only [Fintype.card_sum, Fintype.card_prod] using hbound (.inl (i, j))
  have hcA : ∀ i, (c i).natAbs ≤ H ^ (Fintype.card ι * Fintype.card ι +
      Fintype.card ι) := by
    intro i
    simpa only [Fintype.card_sum, Fintype.card_prod] using hbound (.inr i)
  obtain ⟨x, hx, hxH⟩ := exists_bounded_integer_system_solution Z c hZdet hZA hcA
  refine ⟨x, ?_, hxH⟩
  rw [hZ, hc, Matrix.smul_mulVec] at hx
  funext i
  have hi := congrFun hx i
  change (D : ℚ) * (A *ᵥ x) i = (D : ℚ) * b i at hi
  exact mul_left_cancel₀ hD hi

theorem rationalCramerSolution_height (A : Matrix ι ι ℚ) (b : ι → ℚ)
    (hdet : A.det ≠ 0) {H : ℕ} (hA : ∀ i j, RationalHeightLE (A i j) H)
    (hb : ∀ i, RationalHeightLE (b i) H) (i : ι) :
    RationalHeightLE (rationalCramerSolution A b i)
      (rationalSolveHeight (Fintype.card ι) H) := by
  obtain ⟨x, hx, hheight⟩ := exists_bounded_rational_system_solution A b hdet hA hb
  rw [← rationalCramerSolution_unique A b x hdet hx]
  exact hheight i

theorem rationalHeightLE_zero {H : ℕ} (hH : 1 ≤ H) : RationalHeightLE 0 H := by
  exact ⟨by simp, by simpa using hH⟩

theorem rationalHeightLE_one {H : ℕ} (hH : 1 ≤ H) : RationalHeightLE 1 H := by
  exact ⟨by simpa using hH, by simpa using hH⟩

theorem exists_bounded_rational_right_inverse (A : Matrix ι ι ℚ) (hdet : A.det ≠ 0)
    {H : ℕ} (hH : 1 ≤ H) (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ B : Matrix ι ι ℚ, A * B = 1 ∧
      ∀ i j, RationalHeightLE (B i j) (rationalSolveHeight (Fintype.card ι) H) := by
  let B : Matrix ι ι ℚ := fun i j => rationalCramerSolution A (Pi.single j 1) i
  refine ⟨B, ?_, ?_⟩
  · ext i j
    have h := congrFun (rationalCramerSolution_solves A (Pi.single j 1) hdet) i
    change (A *ᵥ rationalCramerSolution A (Pi.single j 1)) i = (1 : Matrix ι ι ℚ) i j
    simpa only [Pi.single_apply, Matrix.one_apply, eq_comm] using h
  · intro i j
    apply rationalCramerSolution_height A (Pi.single j 1) hdet hA
    intro k
    by_cases hkj : k = j
    · simpa [Pi.single_apply, hkj] using rationalHeightLE_one hH
    · simpa [Pi.single_apply, hkj, Ne.symm hkj] using rationalHeightLE_zero hH

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

theorem RationalHeightLE.neg {q : ℚ} {H : ℕ} (hq : RationalHeightLE q H) :
    RationalHeightLE (-q) H := by
  simpa only [RationalHeightLE, Rat.neg_num, Rat.neg_den, Int.natAbs_neg] using hq

theorem RationalHeightLE.mul {q r : ℚ} {H K : ℕ}
    (hq : RationalHeightLE q H) (hr : RationalHeightLE r K) :
    RationalHeightLE (q * r) (H * K) := by
  have hd : (q.den : ℤ) * r.den ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast q.den_ne_zero) (by exact_mod_cast r.den_ne_zero)
  have heq : q * r = ((q.num * r.num : ℤ) : ℚ) / ((q.den : ℤ) * r.den : ℤ) := by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  rw [heq]
  apply rationalHeightLE_fraction _ _ hd
  · simpa only [Int.natAbs_mul] using Nat.mul_le_mul hq.1 hr.1
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Nat.mul_le_mul hq.2 hr.2

theorem RationalHeightLE.add {q r : ℚ} {H K : ℕ}
    (hq : RationalHeightLE q H) (hr : RationalHeightLE r K) :
    RationalHeightLE (q + r) (2 * H * K) := by
  have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hrd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hd : (q.den : ℤ) * r.den ≠ 0 := by
    exact_mod_cast mul_ne_zero hqd hrd
  have heq : q + r = ((q.num * r.den + (q.den : ℤ) * r.num : ℤ) : ℚ) /
      ((q.den : ℤ) * r.den : ℤ) := by
    calc
      q + r = (q.num : ℚ) / q.den + (r.num : ℚ) / r.den :=
        congrArg₂ (· + ·) q.num_div_den.symm r.num_div_den.symm
      _ = _ := by push_cast; exact div_add_div _ _ hqd hrd
  rw [heq]
  apply rationalHeightLE_fraction _ _ hd
  · calc
      _ ≤ (q.num * r.den).natAbs + ((q.den : ℤ) * r.num).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ H * K + H * K := by
        simp only [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.add_le_add (Nat.mul_le_mul hq.1 hr.2) (Nat.mul_le_mul hq.2 hr.1)
      _ = _ := by ring
  · calc
      _ = q.den * r.den := by simp only [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ H * K := Nat.mul_le_mul hq.2 hr.2
      _ ≤ 2 * H * K := by
        simpa only [mul_assoc] using Nat.le_mul_of_pos_left (H * K) (by decide : 0 < 2)

theorem RationalHeightLE.sub {q r : ℚ} {H K : ℕ}
    (hq : RationalHeightLE q H) (hr : RationalHeightLE r K) :
    RationalHeightLE (q - r) (2 * H * K) := by
  simpa only [sub_eq_add_neg] using hq.add hr.neg

theorem rationalHeightLE_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℚ) {H : ℕ} (hq : ∀ i, RationalHeightLE (q i) H) :
    RationalHeightLE (∑ i, q i) ((Fintype.card ι + 1) * H ^ Fintype.card ι) := by
  obtain ⟨D, hDpos, hD, a, ha, hbound⟩ := exists_bounded_integer_array q hq
  have hsum : ((∑ i, a i : ℤ) : ℚ) = (D : ℚ) * ∑ i, q i := by
    push_cast
    simp_rw [ha]
    rw [Finset.mul_sum]
  have heq : (∑ i, q i) = ((∑ i, a i : ℤ) : ℚ) / (D : ℤ) := by
    apply (eq_div_iff (by exact_mod_cast hDpos.ne')).mpr
    simpa only [Int.cast_natCast, mul_comm] using hsum.symm
  rw [heq]
  apply rationalHeightLE_fraction _ _ (by exact_mod_cast hDpos.ne')
  · calc
      _ ≤ ∑ i, (a i).natAbs := Int.natAbs_sum_le _ _
      _ ≤ ∑ _ : ι, H ^ Fintype.card ι := Finset.sum_le_sum fun i _ => hbound i
      _ = Fintype.card ι * H ^ Fintype.card ι := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  · simp only [Int.natAbs_natCast]
    exact hD.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem rationalHeightLE_matrix_mul {ι κ ν : Type*}
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℚ) (B : Matrix κ ν ℚ)
    {H K : ℕ} (hA : ∀ i j, RationalHeightLE (A i j) H)
    (hB : ∀ i j, RationalHeightLE (B i j) K) (i : ι) (j : ν) :
    RationalHeightLE ((A * B) i j) ((Fintype.card κ + 1) * (H * K) ^ Fintype.card κ) :=
  rationalHeightLE_sum (fun k => A i k * B k j) (fun k => (hA i k).mul (hB k j))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in

theorem exists_nonsingular_columns (A : Matrix ι κ ℚ)
    (hA : Function.Surjective A.mulVec) :
    ∃ c : ι → κ, Function.Injective c ∧ (A.submatrix id c).det ≠ 0 := by
  classical
  have hspan : Submodule.span ℚ (Set.range A.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact hA
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range A.col)
  rw [hspan, finrank_top, Module.finrank_pi] at hex
  obtain ⟨v, hv, _, hli⟩ := hex
  choose f hf using hv
  let e := Fintype.equivFin ι
  let c : ι → κ := fun i => f (e i)
  have hcol : (A.submatrix id c).col = fun i => v (e i) := by
    funext i
    exact hf (e i)
  have hcols : LinearIndependent ℚ (A.submatrix id c).col := by
    rw [hcol]
    exact hli.comp e e.injective
  refine ⟨c, ?_, ?_⟩
  · intro i j hij
    apply hcols.injective
    change A.col (c i) = A.col (c j)
    rw [hij]
  · exact (isUnit_iff_ne_zero.mp
      ((A.submatrix id c).isUnit_iff_isUnit_det.mp
        (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)))

def extendRows (c : ι → κ) (B : Matrix ι ι ℚ) : Matrix κ ι ℚ :=
  fun k j => ∑ i, if c i = k then B i j else 0

omit [Fintype κ] in
theorem extendRows_apply (c : ι → κ) (hc : Function.Injective c)
    (B : Matrix ι ι ℚ) (i j : ι) : extendRows c B (c i) j = B i j := by
  simp only [extendRows, hc.eq_iff]
  simp

omit [DecidableEq ι] [Fintype κ] in
theorem extendRows_apply_of_not_mem (c : ι → κ) (B : Matrix ι ι ℚ)
    (k : κ) (hk : k ∉ Set.range c) (j : ι) : extendRows c B k j = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact ite_eq_right (fun h => hk ⟨i, h⟩)

omit [DecidableEq ι] in
theorem mul_extendRows (A : Matrix ι κ ℚ) (c : ι → κ) (B : Matrix ι ι ℚ) :
    A * extendRows c B = A.submatrix id c * B := by
  ext r j
  change (∑ k, A r k * ∑ i, if c i = k then B i j else 0) =
    ∑ i, A r (c i) * B i j
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite, mul_zero]
  simp

theorem rationalSolveHeight_pos (r : ℕ) {H : ℕ} (hH : 1 ≤ H) :
    0 < rationalSolveHeight r H := by
  have hHpos : 0 < H := Nat.zero_lt_one.trans_le hH
  unfold rationalSolveHeight
  positivity

theorem exists_bounded_rational_section (A : Matrix ι κ ℚ)
    (hsurj : Function.Surjective A.mulVec) {H : ℕ} (hH : 1 ≤ H)
    (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ S : Matrix κ ι ℚ, A * S = 1 ∧
      ∀ i j, RationalHeightLE (S i j) (rationalSolveHeight (Fintype.card ι) H) := by
  obtain ⟨c, hc, hdet⟩ := exists_nonsingular_columns A hsurj
  obtain ⟨B, hB, hBH⟩ := exists_bounded_rational_right_inverse (A.submatrix id c) hdet
    hH (fun i j => hA i (c j))
  refine ⟨extendRows c B, ?_, ?_⟩
  · rw [mul_extendRows, hB]
  · intro k j
    by_cases hk : k ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hk
      rw [extendRows_apply c hc]
      exact hBH i j
    · rw [extendRows_apply_of_not_mem c B k hk]
      exact rationalHeightLE_zero (rationalSolveHeight_pos _ hH)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem rationalHeightLE_prod {ι : Type*} (s : Finset ι) (q : ι → ℚ) (H : ι → ℕ)
    (hq : ∀ i ∈ s, RationalHeightLE (q i) (H i)) :
    RationalHeightLE (∏ i ∈ s, q i) (∏ i ∈ s, H i) := by
  classical
  revert hq
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.prod_empty] using rationalHeightLE_one (by decide : 1 ≤ 1)
  | @insert i s hi ih =>
    intro hq
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (hq i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hq j (Finset.mem_insert_of_mem hj))

theorem rational_product_exp_height {ι : Type*} (s : Finset ι) (q : ι → ℚ) (H : ι → ℕ)
    (hq : ∀ i ∈ s, RationalHeightLE (q i) (H i))
    {p : ℝ} (hp : 0 ≤ p) (a c : ℕ)
    (hH : ∀ i ∈ s, (H i : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (hcard : (s.card : ℝ) ≤ (p + 2) ^ c) :
    ((∏ i ∈ s, q i).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ (a + c)) ∧
      ((∏ i ∈ s, q i).den : ℝ) ≤ Real.exp ((p + 2) ^ (a + c)) := by
  have hheight := rationalHeightLE_prod s q H hq
  have hprod : ((∏ i ∈ s, H i : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (a + c)) := by
    simpa only [Nat.cast_prod] using
      product_exponential_budget s (fun i => (H i : ℝ)) hp a c (fun _ _ => Nat.cast_nonneg _) hH hcard
  constructor
  · exact (show ((∏ i ∈ s, q i).num.natAbs : ℝ) ≤ (∏ i ∈ s, H i : ℕ) from
      by exact_mod_cast hheight.1).trans hprod
  · exact (show ((∏ i ∈ s, q i).den : ℝ) ≤ (∏ i ∈ s, H i : ℕ) from
      by exact_mod_cast hheight.2).trans hprod

theorem rational_sum_cost_le_exp (m H : ℕ) {p : ℝ} (hp : 0 ≤ p) (a c : ℕ)
    (hH : (H : ℝ) ≤ Real.exp ((p + 2) ^ a)) (hm : (m : ℝ) ≤ (p + 2) ^ c) :
    (((m + 1) * H ^ m : ℕ) : ℝ) ≤ Real.exp ((p + 2) ^ (a + c + 1)) := by
  have hpower := pow_le_pow_left₀ (Nat.cast_nonneg H) hH m
  rw [← Real.exp_nat_mul] at hpower
  have hone : 1 + (p + 2) ^ a ≤ (p + 2) ^ (a + 1) := by
    have ha : (1 : ℝ) ≤ (p + 2) ^ a := one_le_pow₀ (by linarith)
    calc
      _ ≤ 2 * (p + 2) ^ a := by linarith
      _ ≤ (p + 2) * (p + 2) ^ a :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  push_cast
  calc
    _ ≤ Real.exp m * Real.exp ((m : ℝ) * (p + 2) ^ a) :=
      mul_le_mul (Real.add_one_le_exp m) hpower (by positivity) (by positivity)
    _ = Real.exp ((m : ℝ) * (1 + (p + 2) ^ a)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((p + 2) ^ c * (p + 2) ^ (a + 1)) :=
      Real.exp_le_exp.mpr (mul_le_mul hm hone (by positivity) (by positivity))
    _ = _ := by rw [← pow_add]; congr 2; omega

theorem rational_sum_exp_height {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → ℚ) {H : ℕ} (hq : ∀ i, RationalHeightLE (q i) H)
    {p : ℝ} (hp : 0 ≤ p) (a c : ℕ)
    (hH : (H : ℝ) ≤ Real.exp ((p + 2) ^ a))
    (hcard : (Fintype.card ι : ℝ) ≤ (p + 2) ^ c) :
    ((∑ i, q i).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ (a + c + 1)) ∧
      ((∑ i, q i).den : ℝ) ≤ Real.exp ((p + 2) ^ (a + c + 1)) := by
  have hheight := rationalHeightLE_sum q hq
  have hcost := rational_sum_cost_le_exp (Fintype.card ι) H hp a c hH hcard
  constructor
  · exact (show ((∑ i, q i).num.natAbs : ℝ) ≤ ((Fintype.card ι + 1) * H ^ Fintype.card ι : ℕ) from
      by exact_mod_cast hheight.1).trans hcost
  · exact (show ((∑ i, q i).den : ℝ) ≤ ((Fintype.card ι + 1) * H ^ Fintype.card ι : ℕ) from
      by exact_mod_cast hheight.2).trans hcost

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype ι] in

theorem mulVec_eq_zero_iff_row_span (A : Matrix ι κ ℚ) (x : κ → ℚ) :
    A *ᵥ x = 0 ↔ ∀ v ∈ Submodule.span ℚ (Set.range A.row), v ⬝ᵥ x = 0 := by
  constructor
  · intro hx v hv
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact congrFun hx i
    | zero => exact zero_dotProduct x
    | add y z _ _ hy hz => rw [add_dotProduct, hy, hz, add_zero]
    | smul a y _ hy => rw [smul_dotProduct, hy, smul_zero]
  · intro hx
    funext i
    exact hx (A.row i) (Submodule.subset_span ⟨i, rfl⟩)

theorem mulVec_surjective_of_independent_rows (A : Matrix ι κ ℚ)
    (hA : LinearIndependent ℚ A.row) : Function.Surjective A.mulVec := by
  change Function.Surjective A.mulVecLin
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  change A.rank = Module.finrank ℚ (ι → ℚ)
  rw [hA.rank_matrix, Module.finrank_pi]

theorem exists_independent_defining_rows (A : Matrix ι κ ℚ) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ ∃ rows : Fin r → ι,
      Function.Injective rows ∧ Function.Surjective (A.submatrix rows id).mulVec ∧
      LinearMap.ker (A.submatrix rows id).mulVecLin = LinearMap.ker A.mulVecLin := by
  classical
  let r := Module.finrank ℚ (Submodule.span ℚ (Set.range A.row))
  obtain ⟨v, hv, hspan, hli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range A.row)
  choose rows hrows using hv
  have hrow : (A.submatrix rows id).row = v := by
    funext i
    exact hrows i
  have hind : LinearIndependent ℚ (A.submatrix rows id).row := by
    rw [hrow]
    exact hli
  refine ⟨r, ?_, rows, ?_, mulVec_surjective_of_independent_rows _ hind, ?_⟩
  · change Module.finrank ℚ (Submodule.span ℚ (Set.range A.row)) ≤ Fintype.card ι
    rw [← A.rank_eq_finrank_span_row]
    exact A.rank_le_card_height
  · intro i j hij
    apply hind.injective
    change A.row (rows i) = A.row (rows j)
    rw [hij]
  · ext x
    change (A.submatrix rows id) *ᵥ x = 0 ↔ A *ᵥ x = 0
    rw [mulVec_eq_zero_iff_row_span, mulVec_eq_zero_iff_row_span, hrow, hspan]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.IntegerFiberCount
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem card_integer_set_le_diameter_add_one (A : Finset ℤ) {L : ℝ} (hL : 0 ≤ L)
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, |(x : ℝ) - y| ≤ L) :
    (A.card : ℝ) ≤ L + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  have hsub : A ⊆ Finset.Icc (A.min' hA) (A.max' hA) := by
    intro x hx
    exact Finset.mem_Icc.mpr ⟨A.min'_le x hx, A.le_max' x hx⟩
  have hcard : (A.card : ℝ) ≤ (A.max' hA : ℝ) + 1 - A.min' hA := by
    have hc := Finset.card_le_card hsub
    have hi := Int.card_Icc_of_le (A.min' hA) (A.max' hA)
      (le_trans (A.min'_le_max' hA) (by omega))
    have hc' : (A.card : ℤ) ≤ A.max' hA + 1 - A.min' hA := by
      exact_mod_cast hi ▸ (show (A.card : ℤ) ≤ (Finset.Icc (A.min' hA) (A.max' hA)).card by
        exact_mod_cast hc)
    exact_mod_cast hc'
  have hd := (abs_le.mp (hdiam _ (A.max'_mem hA) _ (A.min'_mem hA))).2
  linarith

theorem count_integer_phase_fibers (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η : ℝ} (hH : 0 ≤ H) (hθ : 0 < θ) (hη : 0 ≤ η)
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    (D.card : ℝ) ≤ (2 * H * θ + 2 * η + 1) * (2 * η / θ + 1) := by
  have hm (h : ℤ) (hh : h ∈ D) : |(m h : ℝ)| ≤ H * θ + η := by
    have ha := abs_le.mp (hD h hh)
    have he := abs_le.mp (hclose h hh)
    have hlo := mul_le_mul_of_nonneg_right ha.1 hθ.le
    have hhi := mul_le_mul_of_nonneg_right ha.2 hθ.le
    rw [abs_le]
    constructor <;> nlinarith only [hlo, hhi, he.1, he.2]
  have himage : ((D.image m).card : ℝ) ≤ 2 * H * θ + 2 * η + 1 := by
    apply card_integer_set_le_diameter_add_one _ (by positivity)
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hx' := abs_le.mp (hm x hx)
    have hy' := abs_le.mp (hm y hy)
    rw [abs_le]
    constructor <;> linarith
  have hfiber (a : ℤ) : ((D.filter (fun h => m h = a)).card : ℝ) ≤ 2 * η / θ + 1 := by
    apply card_integer_set_le_diameter_add_one _ (by positivity)
    intro x hx y hy
    obtain ⟨hx, hmx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy, hmy⟩ := Finset.mem_filter.mp hy
    have he₁ := abs_le.mp (hclose x hx)
    have he₂ := abs_le.mp (hclose y hy)
    rw [hmx] at he₁
    rw [hmy] at he₂
    apply (le_div_iff₀ hθ).mpr
    rw [← abs_of_pos hθ, ← abs_mul, abs_le]
    constructor <;> nlinarith only [he₁.1, he₁.2, he₂.1, he₂.2]
  calc
    (D.card : ℝ) = ∑ a ∈ D.image m, ((D.filter (fun h => m h = a)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    _ ≤ ∑ _a ∈ D.image m, (2 * η / θ + 1) := Finset.sum_le_sum (fun a _ => hfiber a)
    _ = ((D.image m).card : ℝ) * (2 * η / θ + 1) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * H * θ + 2 * η + 1) * (2 * η / θ + 1) :=
      mul_le_mul_of_nonneg_right himage (by positivity)

theorem count_integer_phase_fibers_abs (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η : ℝ} (hH : 0 ≤ H) (hθ : θ ≠ 0) (hη : 0 ≤ η)
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    (D.card : ℝ) ≤ (2 * H * |θ| + 2 * η + 1) * (2 * η / |θ| + 1) := by
  rcases lt_or_gt_of_ne hθ with ht | ht
  · have he : ∀ h ∈ D, |(h : ℝ) * (-θ) - ((-m h : ℤ) : ℝ)| ≤ η := by
      intro h hh
      simpa only [Int.cast_neg, mul_neg, neg_sub_neg, abs_sub_comm] using hclose h hh
    simpa only [abs_of_neg ht] using count_integer_phase_fibers D (fun h => -m h)
      hH (neg_pos.mpr ht) hη hD he
  · simpa only [abs_of_pos ht] using count_integer_phase_fibers D m hH ht hη hD hclose

theorem small_linear_phase_of_many_near_integers (D : Finset ℤ) (m : ℤ → ℤ)
    {H θ η ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hη : 0 ≤ η) (hηone : η ≤ 1)
    (hsmall : 16 * η ≤ ρ) (hθsmall : |θ| ≤ 2 * η)
    (hsize : ρ * H ≤ (D.card : ℝ))
    (hD : ∀ h ∈ D, |(h : ℝ)| ≤ H)
    (hclose : ∀ h ∈ D, |(h : ℝ) * θ - m h| ≤ η) :
    |θ| ≤ 24 * η / (ρ * H) := by
  by_cases ht : θ = 0
  · rw [ht, abs_zero]
    positivity
  have hθ : 0 < |θ| := abs_pos.mpr ht
  have hc := count_integer_phase_fibers_abs D m hH.le ht hη hD hclose
  have hc' : ρ * H ≤ (2 * H * |θ| + 3) * (2 * η / |θ| + 1) := by
    apply hsize.trans (hc.trans _)
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hp := mul_le_mul_of_nonneg_right hc' hθ.le
  have hid : ((2 * H * |θ| + 3) * (2 * η / |θ| + 1)) * |θ| =
      4 * H * |θ| * η + 2 * H * |θ| ^ 2 + 6 * η + 3 * |θ| := by
    field_simp
    ring
  rw [hid] at hp
  have hsquare := mul_le_mul_of_nonneg_left hθsmall
    (show 0 ≤ 2 * H * |θ| by positivity)
  have hcost := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ H * |θ| by positivity)
  apply (le_div_iff₀ (mul_pos hρ hH)).mpr
  nlinarith only [hp, hsquare, hcost, hθsmall]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.LocalAverageAmplitude
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem finite_weighted_test_summable {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw : ∀ x ∉ S, w x = 0) (f : X → ℂ) : Summable (fun x => (w x : ℂ) * f x) := by
  apply (hasSum_sum_of_ne_finset_zero (s := S) _).summable
  intro x hx
  simp only [hw x hx, Complex.ofReal_zero, zero_mul]

theorem finite_weighted_test_norm_le {X : Type*} (w : X → ℝ) (S : Finset X)
    (hw : ∀ x ∉ S, w x = 0) (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖∑' x, (w x : ℂ) * f x‖ ≤ ∑' x, |w x| := by
  have hs : Summable (fun x => |w x|) :=
    (hasSum_sum_of_ne_finset_zero (s := S) (fun x hx => by rw [hw x hx, abs_zero])).summable
  apply tsum_of_norm_bounded hs.hasSum
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (hf x) (abs_nonneg _)).trans_eq (mul_one _)

theorem finite_weighted_translation_test_le {G : Type*} [AddCommGroup G]
    (w : G → ℝ) (S : Finset G) (hw : ∀ x ∉ S, w x = 0)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (v : G) :
    ‖(∑' x, (w x : ℂ) * f (x + v)) - ∑' x, (w x : ℂ) * f x‖ ≤
      ∑' x, |w (x - v) - w x| := by
  classical
  have hshift (x : G) (hx : x ∉ S.image (fun y => y + v)) : w (x - v) = 0 := by
    apply hw
    intro hy
    exact hx (Finset.mem_image.mpr ⟨x - v, hy, sub_add_cancel x v⟩)
  have hleft : (∑' x, (w x : ℂ) * f (x + v)) = ∑' x, (w (x - v) : ℂ) * f x := by
    simpa using (Equiv.addRight v).tsum_eq (fun x => (w (x - v) : ℂ) * f x)
  have he : (∑' x, (w x : ℂ) * f (x + v)) - ∑' x, (w x : ℂ) * f x =
      ∑' x, ((w (x - v) - w x : ℝ) : ℂ) * f x := by
    rw [hleft, ← (finite_weighted_test_summable _ _ hshift f).tsum_sub
      (finite_weighted_test_summable w S hw f)]
    apply tsum_congr
    intro x
    rw [Complex.ofReal_sub, sub_mul]
  rw [he]
  exact finite_weighted_test_norm_le _ (S ∪ S.image (fun y => y + v))
    (translation_difference_zero_off w S hw v) f hf

theorem normalized_finite_translation_test_le {G : Type*} [AddCommGroup G]
    (w : G → ℝ) (S : Finset G) (hw : ∀ x ∉ S, w x = 0)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (v : G) {Z : ℝ} (hZ : 0 < Z) :
    ‖(∑' x, ((w x / Z : ℝ) : ℂ) * f (x + v)) -
      ∑' x, ((w x / Z : ℝ) : ℂ) * f x‖ ≤ (∑' x, |w (x - v) - w x|) / Z := by
  have h := finite_weighted_translation_test_le (fun x => w x / Z) S
    (fun x hx => by rw [hw x hx, zero_div]) f hf v
  simpa only [← sub_div, abs_div, abs_of_pos hZ, tsum_div_const] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finite_weighted_expect_comm {G X : Type*} [Fintype X]
    (w : G → ℝ) (S : Finset G) (hw : ∀ x ∉ S, w x = 0) (F : X → G → ℂ) :
    (𝔼 u, ∑' x, (w x : ℂ) * F u x) = ∑' x, (w x : ℂ) * (𝔼 u, F u x) := by
  have ht (f : G → ℂ) : (∑' x, (w x : ℂ) * f x) = ∑ x ∈ S, (w x : ℂ) * f x := by
    apply (hasSum_sum_of_ne_finset_zero (s := S) _).tsum_eq
    intro x hx
    simp only [hw x hx, Complex.ofReal_zero, zero_mul]
  simp_rw [ht]
  rw [Finset.expect_sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact (Finset.mul_expect _ _ _).symm

theorem finite_probability_test_norm_le {G : Type*}
    (w : G → ℝ) (S : Finset G) (hw : ∀ x ∉ S, w x = 0)
    (hw0 : ∀ x, 0 ≤ w x) (hmass : (∑' x, w x) = 1)
    (f : G → ℂ) {B : ℝ} (hf : ∀ x, ‖f x‖ ≤ B) :
    ‖∑' x, (w x : ℂ) * f x‖ ≤ B := by
  have hs : Summable w := (hasSum_sum_of_ne_finset_zero hw).summable
  have hm : HasSum (fun x => w x * B) B := by
    simpa only [hmass, one_mul] using hs.hasSum.mul_right B
  apply tsum_of_norm_bounded hm
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw0 x)]
  exact mul_le_mul_of_nonneg_left (hf x) (hw0 x)

theorem finite_probability_shift_transfer {G X : Type*} [AddCommGroup G]
    [Fintype X] [Nonempty X]
    (w : G → ℝ) (S : Finset G) (hw : ∀ x ∉ S, w x = 0)
    (hw0 : ∀ x, 0 ≤ w x) (hmass : (∑' x, w x) = 1)
    (shift : X → G) (f : G → ℂ) {ε B : ℝ}
    (hmove : ∀ u, ‖(∑' x, (w x : ℂ) * f (x + shift u)) -
      ∑' x, (w x : ℂ) * f x‖ ≤ ε)
    (hlocal : ∀ x, ‖𝔼 u, f (x + shift u)‖ ≤ B) :
    ‖∑' x, (w x : ℂ) * f x‖ ≤ ε + B := by
  let base := ∑' x, (w x : ℂ) * f x
  let mean := 𝔼 u, ∑' x, (w x : ℂ) * f (x + shift u)
  have he : mean - base = 𝔼 u, ((∑' x, (w x : ℂ) * f (x + shift u)) - base) := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
  have hdiff : ‖mean - base‖ ≤ ε := by
    rw [he]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    exact (Finset.expect_le_expect (fun u _ => hmove u)).trans_eq (Fintype.expect_const ε)
  have hmean : ‖mean‖ ≤ B := by
    dsimp only [mean]
    rw [finite_weighted_expect_comm w S hw]
    exact finite_probability_test_norm_le w S hw hw0 hmass _ hlocal
  calc
    ‖base‖ = ‖(base - mean) + mean‖ := by rw [sub_add_cancel]
    _ ≤ ‖base - mean‖ + ‖mean‖ := norm_add_le _ _
    _ ≤ ε + B := add_le_add (by simpa only [norm_sub_rev] using hdiff) hmean

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

theorem norm_local_average_amplitude_le {G X : Type*} [Fintype X] [Nonempty X]
    (point : X → G) (f amplitude : G → ℂ) (base : G)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hamp : ‖amplitude base‖ ≤ 1)
    {η β : ℝ} (hvariation : ∀ u, ‖amplitude (point u) - amplitude base‖ ≤ η)
    (hlocal : ‖𝔼 u, f (point u)‖ ≤ β) :
    ‖𝔼 u, amplitude (point u) * f (point u)‖ ≤ η + β := by
  have he : (𝔼 u, amplitude (point u) * f (point u)) =
      (𝔼 u, (amplitude (point u) - amplitude base) * f (point u)) +
        amplitude base * (𝔼 u, f (point u)) := by
    rw [Finset.mul_expect, ← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro u _
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply (Finset.expect_le_expect (fun u _ => ?_)).trans_eq (Fintype.expect_const η)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hf _) (norm_nonneg _)).trans (by simpa using hvariation u)
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hamp (norm_nonneg _)).trans (by simpa using hlocal)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.LinearMapCoordinateHeight
noncomputable section
namespace OAI

section

namespace Erdos3

open Module

variable {V W ι κ : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [Fintype ι]

theorem linearMap_coordinate_height (e : Basis ι ℚ V) (f : Basis κ ℚ W)
    (T : V →ₗ[ℚ] W) {H K : ℕ}
    (hT : ∀ i j, RationalHeightLE (f.repr (T (e i)) j) H)
    (x : V) (hx : ∀ i, RationalHeightLE (e.repr x i) K) (j : κ) :
    RationalHeightLE (f.repr (T x) j) ((Fintype.card ι + 1) * (K * H) ^ Fintype.card ι) := by
  classical
  have he : f.repr (T x) j = ∑ i, e.repr x i * f.repr (T (e i)) j := by
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [he]
  exact rationalHeightLE_sum _ (fun i => (hx i).mul (hT i j))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CompactIntervalIntegral
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem compactInterval_integrable (f : ℝ → ℝ) (hf : Continuous f) (R : ℝ)
    (hsupport : ∀ x, R < |x| → f x = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R))
  intro x hx
  apply abs_le.mp
  by_contra! h
  exact hx (hsupport x h)

theorem integral_norm_le_interval (f : ℝ → ℝ) {u v C : ℝ} (huv : u ≤ v)
    (hzero : ∀ x, x ∉ Set.Icc u v → f x = 0)
    (hbound : ∀ x ∈ Set.Icc u v, ‖f x‖ ≤ C) :
    (∫ x, ‖f x‖) ≤ C * (v - u) := by
  have hi : Integrable ((Set.Icc u v).indicator (fun _ : ℝ => C)) :=
    (integrableOn_const (by simp : volume (Set.Icc u v) ≠ ⊤)).integrable_indicator measurableSet_Icc
  have hb : ∀ x, ‖f x‖ ≤ (Set.Icc u v).indicator (fun _ : ℝ => C) x := by
    intro x
    by_cases hx : x ∈ Set.Icc u v
    · simpa only [Set.indicator_of_mem hx] using hbound x hx
    · simp only [hzero x hx, norm_zero, Set.indicator_of_notMem hx, le_refl]
  calc
    _ ≤ ∫ x, (Set.Icc u v).indicator (fun _ : ℝ => C) x :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => norm_nonneg (f x))) hi
        (Filter.Eventually.of_forall hb)
    _ = C * (v - u) := by
      rw [integral_indicator_const C measurableSet_Icc, Real.volume_real_Icc_of_le huv, smul_eq_mul]
      ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PartialComplexScaledQuadrature
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

noncomputable def sampledWeightIndices (a S R : ℝ) : Finset ℤ :=
  Finset.Icc ⌈a - S * R⌉ ⌊a + S * R⌋

noncomputable def sampledWeight (ψ : ℝ → ℝ) (a S : ℝ) (k : ℤ) : ℝ :=
  ψ (((k : ℝ) - a) / S)

noncomputable def sampledWeightSum (ψ : ℝ → ℝ) (a S R : ℝ) : ℝ :=
  ∑ k ∈ sampledWeightIndices a S R, sampledWeight ψ a S k

noncomputable def sampledWeightHistogram (ψ : ℝ → ℝ) (a S R : ℝ) : ℝ → ℝ :=
  finiteLatticeHistogram (sampledWeightIndices a S R) (sampledWeight ψ a S) a S

theorem sampledWeight_zero_off_indices (ψ : ℝ → ℝ) {a S R : ℝ} (hS : 0 < S)
    (hsupport : ∀ x, R < |x| → ψ x = 0) (k : ℤ)
    (hk : k ∉ sampledWeightIndices a S R) : sampledWeight ψ a S k = 0 := by
  by_contra hn
  have hb : |((k : ℝ) - a) / S| ≤ R := by
    by_contra! hb
    exact hn (hsupport _ hb)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hb
  have hlo' := (le_div_iff₀ hS).mp hlo
  have hhi' := (div_le_iff₀ hS).mp hhi
  apply hk
  apply Finset.mem_Icc.mpr
  exact ⟨Int.ceil_le.mpr (by nlinarith), Int.le_floor.mpr (by nlinarith)⟩

theorem sampledWeightSum_eq_tsum (ψ : ℝ → ℝ) {a S R : ℝ} (hS : 0 < S)
    (hsupport : ∀ x, R < |x| → ψ x = 0) :
    sampledWeightSum ψ a S R = ∑' k : ℤ, ψ (((k : ℝ) - a) / S) :=
  (hasSum_sum_of_ne_finset_zero (sampledWeight_zero_off_indices ψ hS hsupport)).tsum_eq.symm

theorem sampledWeightHistogram_eq (ψ : ℝ → ℝ) {a S R : ℝ} (hS : 0 < S)
    (hsupport : ∀ x, R < |x| → ψ x = 0) (x : ℝ) :
    sampledWeightHistogram ψ a S R x = ψ (latticeSample a S x) :=
  finiteLatticeHistogram_eq_floor _ _ (sampledWeight_zero_off_indices ψ hS hsupport) a hS x

theorem sampledWeightHistogram_integrable (ψ : ℝ → ℝ) (a S R : ℝ) :
    Integrable (sampledWeightHistogram ψ a S R) := finiteLatticeHistogram_integrable _ _ _ _

theorem sampledWeightHistogram_integral (ψ : ℝ → ℝ) (a : ℝ) {S : ℝ} (hS : 0 < S) (R : ℝ) :
    (∫ x, sampledWeightHistogram ψ a S R x) = sampledWeightSum ψ a S R / S :=
  finiteLatticeHistogram_integral _ _ a hS

theorem sampledWeightSum_nonneg (ψ : ℝ → ℝ) (hψ : ∀ x, 0 ≤ ψ x) (a S R : ℝ) :
    0 ≤ sampledWeightSum ψ a S R := Finset.sum_nonneg (fun _ _ => hψ _)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {J : Type*} [Fintype J]

noncomputable def finiteRectangularHistogram (s : Finset (J → ℤ)) (w : (J → ℤ) → ℝ)
    (a S x : J → ℝ) : ℝ :=
  ∑ k ∈ s, (rectangularLatticeCell a S k).indicator (fun _ => w k) x

theorem rectangularLatticeCell_indicator_integrable (a S : J → ℝ) (k : J → ℤ) (v : ℝ) :
    Integrable ((rectangularLatticeCell a S k).indicator (fun _ => v)) :=
  (integrableOn_const (rectangularLatticeCell_volume_ne_top a S k)).integrable_indicator
    (rectangularLatticeCell_measurable a S k)

theorem finiteRectangularHistogram_integrable (s : Finset (J → ℤ)) (w : (J → ℤ) → ℝ)
    (a S : J → ℝ) : Integrable (finiteRectangularHistogram s w a S) := by
  apply integrable_finsetSum
  intro k _
  exact rectangularLatticeCell_indicator_integrable a S k (w k)

theorem finiteRectangularHistogram_integral (s : Finset (J → ℤ)) (w : (J → ℤ) → ℝ)
    (a S : J → ℝ) (hS : ∀ j, 0 < S j) :
    (∫ x, finiteRectangularHistogram s w a S x) = (∑ k ∈ s, w k) / (∏ j, S j) := by
  unfold finiteRectangularHistogram
  rw [integral_finsetSum]
  · simp only [integral_indicator_const _ (rectangularLatticeCell_measurable a S _),
      rectangularLatticeCell_volume a S hS, smul_eq_mul]
    rw [← Finset.mul_sum]
    ring
  · intro k _
    exact rectangularLatticeCell_indicator_integrable a S k (w k)

omit [Fintype J] in
theorem finiteRectangularHistogram_eq_round (s : Finset (J → ℤ)) (w : (J → ℤ) → ℝ)
    (hw : ∀ k, k ∉ s → w k = 0) (a S : J → ℝ) (hS : ∀ j, 0 < S j) (x : J → ℝ) :
    finiteRectangularHistogram s w a S x = w (rectangularLatticeRound a S x) := by
  classical
  unfold finiteRectangularHistogram
  rw [Finset.sum_eq_single (rectangularLatticeRound a S x)]
  · exact Set.indicator_of_mem ((rectangularLatticeCell_iff a S hS x _).mpr rfl) _
  · intro k _ hne
    apply Set.indicator_of_notMem
    intro hk
    exact hne ((rectangularLatticeCell_iff a S hS x k).mp hk).symm
  · intro hn
    rw [hw _ hn]
    simp

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

theorem finiteRectangularHistogram_mul_test {J : Type*} [Fintype J]
    (s : Finset (J → ℤ)) (w f : (J → ℤ) → ℝ) (a S : J → ℝ) (hS : ∀ j, 0 < S j) (x : J → ℝ) :
    finiteRectangularHistogram s w a S x * f (rectangularLatticeRound a S x) =
      finiteRectangularHistogram s (fun k => w k * f k) a S x := by
  unfold finiteRectangularHistogram
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hx : x ∈ rectangularLatticeCell a S k
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
      (rectangularLatticeCell_iff a S hS x k).mp hx]
  · simp only [Set.indicator_of_notMem hx, zero_mul]

theorem finiteRectangularHistogram_test_integral {J : Type*} [Fintype J]
    (s : Finset (J → ℤ)) (w f : (J → ℤ) → ℝ) (a S : J → ℝ) (hS : ∀ j, 0 < S j) :
    (∫ x, finiteRectangularHistogram s w a S x * f (rectangularLatticeRound a S x)) =
      (∑ k ∈ s, w k * f k) / (∏ j, S j) := by
  simp_rw [finiteRectangularHistogram_mul_test s w f a S hS]
  exact finiteRectangularHistogram_integral s _ a S hS

theorem finiteRectangularHistogram_normalized_mean {J : Type*} [Fintype J]
    (s : Finset (J → ℤ)) (f : (J → ℤ) → ℝ) (a S : J → ℝ) (hS : ∀ j, 0 < S j) :
    (∫ x, (finiteRectangularHistogram s (fun _ => 1) a S x /
      (∫ y, finiteRectangularHistogram s (fun _ => 1) a S y)) * f (rectangularLatticeRound a S x)) =
      𝔼 k ∈ s, f k := by
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div, finiteRectangularHistogram_test_integral s (fun _ => 1) f a S hS,
    finiteRectangularHistogram_integral s (fun _ => 1) a S hS]
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hP : (∏ j, S j) ≠ 0 := (Finset.prod_pos (fun j _ => hS j)).ne'
  rw [div_div_div_cancel_right₀ hP]
  exact (Finset.expect_eq_sum_div_card s f).symm

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators

variable {J : Type*} [Fintype J]

noncomputable def rectangularWeightIndices (a S : J → ℝ) (R : ℝ) : Finset (J → ℤ) := by
  classical
  exact Fintype.piFinset fun j => sampledWeightIndices (a j) (S j) R

noncomputable def rectangularWeight (f : (J → ℝ) → ℝ) (a S : J → ℝ) (k : J → ℤ) : ℝ :=
  f (rectangularLatticePoint a S k)

noncomputable def rectangularWeightSum (f : (J → ℝ) → ℝ) (a S : J → ℝ) (R : ℝ) : ℝ :=
  ∑ k ∈ rectangularWeightIndices a S R, rectangularWeight f a S k

noncomputable def rectangularWeightHistogram (f : (J → ℝ) → ℝ) (a S : J → ℝ) (R : ℝ) :
    (J → ℝ) → ℝ :=
  finiteRectangularHistogram (rectangularWeightIndices a S R) (rectangularWeight f a S) a S

theorem rectangularWeight_zero_off_indices (f : (J → ℝ) → ℝ) (a S : J → ℝ)
    (hS : ∀ j, 0 < S j) {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0)
    (k : J → ℤ) (hk : k ∉ rectangularWeightIndices a S R) : rectangularWeight f a S k = 0 := by
  classical
  by_contra hn
  have hb : ‖rectangularLatticePoint a S k‖ ≤ R := by
    by_contra! h
    exact hn (hsupport _ h)
  apply hk
  apply Fintype.mem_piFinset.mpr
  intro j
  have hj : |((k j : ℝ) - a j) / S j| ≤ R :=
    (norm_le_pi_norm (rectangularLatticePoint a S k) j).trans hb
  obtain ⟨hlo, hhi⟩ := abs_le.mp hj
  have hlo' := (le_div_iff₀ (hS j)).mp hlo
  have hhi' := (div_le_iff₀ (hS j)).mp hhi
  apply Finset.mem_Icc.mpr
  exact ⟨Int.ceil_le.mpr (by nlinarith), Int.le_floor.mpr (by nlinarith)⟩

theorem rectangularWeight_summable (f : (J → ℝ) → ℝ) (a S : J → ℝ)
    (hS : ∀ j, 0 < S j) {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    Summable (rectangularWeight f a S) :=
  (hasSum_sum_of_ne_finset_zero (rectangularWeight_zero_off_indices f a S hS hsupport)).summable

theorem rectangularWeightSum_eq_tsum (f : (J → ℝ) → ℝ) (a S : J → ℝ)
    (hS : ∀ j, 0 < S j) {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    rectangularWeightSum f a S R = ∑' k : J → ℤ, f (rectangularLatticePoint a S k) :=
  (hasSum_sum_of_ne_finset_zero (rectangularWeight_zero_off_indices f a S hS hsupport)).tsum_eq.symm

theorem rectangularWeightHistogram_eq (f : (J → ℝ) → ℝ) (a S : J → ℝ)
    (hS : ∀ j, 0 < S j) {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0) (x : J → ℝ) :
    rectangularWeightHistogram f a S R x = f (rectangularLatticeSample a S x) :=
  finiteRectangularHistogram_eq_round _ _ (rectangularWeight_zero_off_indices f a S hS hsupport)
    a S hS x

theorem rectangularWeightHistogram_integrable (f : (J → ℝ) → ℝ) (a S : J → ℝ) (R : ℝ) :
    Integrable (rectangularWeightHistogram f a S R) := finiteRectangularHistogram_integrable _ _ a S

theorem rectangularWeightHistogram_integral (f : (J → ℝ) → ℝ) (a S : J → ℝ)
    (hS : ∀ j, 0 < S j) (R : ℝ) :
    (∫ x, rectangularWeightHistogram f a S R x) = rectangularWeightSum f a S R / (∏ j, S j) :=
  finiteRectangularHistogram_integral _ _ a S hS

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {J : Type*} [Fintype J]

theorem rectangularWeightHistogram_error (f : (J → ℝ) → ℝ) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    {R δ : ℝ} (hδ : 0 ≤ δ) (hmesh : ∀ j, 1 / S j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (x : J → ℝ) :
    ‖rectangularWeightHistogram f a S R x - f x‖ ≤ (L : ℝ) * δ := by
  rw [rectangularWeightHistogram_eq f a S hS hsupport]
  exact (hLip.norm_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left (rectangularLatticeSample_error a S hS hδ hmesh x) L.coe_nonneg)

theorem rectangularWeightHistogram_zero_outside (f : (J → ℝ) → ℝ) (a S : J → ℝ)
    (hS : ∀ j, 0 < S j) (hmesh : ∀ j, 1 / S j ≤ 1) {R : ℝ}
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (x : J → ℝ) (hx : R + 1 < ‖x‖) :
    rectangularWeightHistogram f a S R x = 0 := by
  have he := rectangularLatticeSample_error a S hS zero_le_one hmesh x
  have ht : ‖x‖ ≤ ‖rectangularLatticeSample a S x‖ + ‖rectangularLatticeSample a S x - x‖ := by
    calc
      ‖x‖ = ‖rectangularLatticeSample a S x + (x - rectangularLatticeSample a S x)‖ := by
        congr 1
        abel
      _ ≤ ‖rectangularLatticeSample a S x‖ + ‖x - rectangularLatticeSample a S x‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev x (rectangularLatticeSample a S x)]
  rw [rectangularWeightHistogram_eq f a S hS hsupport]
  exact hsupport _ (by linarith)

theorem rectangularWeightHistogram_l1_error (f : (J → ℝ) → ℝ) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1 / S j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    (∫ x, ‖rectangularWeightHistogram f a S R x - f x‖) ≤
      (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  have hz : ∀ x, R + 1 < ‖x‖ → rectangularWeightHistogram f a S R x - f x = 0 := by
    intro x hx
    rw [rectangularWeightHistogram_zero_outside f a S hS (fun j => (hmesh j).trans hδ1)
      hsupport x hx, hsupport x (by linarith), sub_self]
  have he := integral_norm_le_box (fun x => rectangularWeightHistogram f a S R x - f x)
    (R := R + 1) (C := (L : ℝ) * δ) (by linarith) hz
    (fun x _ => rectangularWeightHistogram_error f hLip a S hS hδ hmesh hsupport x)
  exact he.trans_eq (by rw [mul_add, mul_one]; ring)

theorem rectangularWeightSum_error (f : (J → ℝ) → ℝ) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1 / S j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    |rectangularWeightSum f a S R / (∏ j, S j) - ∫ x, f x| ≤
      (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  rw [← rectangularWeightHistogram_integral f a S hS R,
    ← integral_sub (rectangularWeightHistogram_integrable f a S R)
      (compactBox_integrable f hLip.continuous R hsupport)]
  exact (norm_integral_le_integral_norm _).trans
    (rectangularWeightHistogram_l1_error f hLip a S hS hR hδ hδ1 hmesh hsupport)

theorem rectangularLattice_quadrature (f : (J → ℝ) → ℝ) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (a S : J → ℝ) (hS : ∀ j, 0 < S j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, 1 / S j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    |(∑' k : J → ℤ, f (rectangularLatticePoint a S k)) / (∏ j, S j) - ∫ x, f x| ≤
      (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  rw [← rectangularWeightSum_eq_tsum f a S hS hsupport]
  exact rectangularWeightSum_error f hLip a S hS hR hδ hδ1 hmesh hsupport

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem sampledWeightIndices_mem_bound {a S R : ℝ} {k : ℤ}
    (hk : k ∈ sampledWeightIndices a S R) : |(k : ℝ) - a| ≤ S * R := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
  have hl := Int.ceil_le.mp hlo
  have hh := Int.le_floor.mp hhi
  rw [abs_le]
  constructor <;> linarith

theorem sampledWeightIndices_card_le (a S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    ((sampledWeightIndices a S R).card : ℝ) ≤ 2 * S * R + 1 := by
  apply card_integer_set_le_diameter_add_one _ (by positivity)
  intro x hx y hy
  have h := (abs_sub_le (x : ℝ) a y).trans
    (add_le_add (sampledWeightIndices_mem_bound hx)
      (by simpa only [abs_sub_comm] using sampledWeightIndices_mem_bound hy))
  linarith

theorem rectangularWeightIndices_card_le {I : Type*} [Fintype I]
    (a S : I → ℝ) (hS : ∀ i, 1 ≤ S i) {R : ℝ} (hR : 0 ≤ R) :
    ((rectangularWeightIndices a S R).card : ℝ) ≤
      (2 * R + 1) ^ Fintype.card I * ∏ i, S i := by
  have hi (i : I) : ((sampledWeightIndices (a i) (S i) R).card : ℝ) ≤ (2 * R + 1) * S i := by
    apply (sampledWeightIndices_card_le _ _ _ (zero_le_one.trans (hS i)) hR).trans
    nlinarith [hS i]
  calc
    ((rectangularWeightIndices a S R).card : ℝ) =
        ∏ i, ((sampledWeightIndices (a i) (S i) R).card : ℝ) := by
      simp [rectangularWeightIndices]
    _ ≤ ∏ i, ((2 * R + 1) * S i) :=
      Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hi i)
    _ = _ := by simp [Finset.prod_mul_distrib]

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {J : Type*} [Fintype J]

omit [Fintype J] in
theorem rectangularLatticePoint_scaled (c T : J → ℝ) {m : ℝ} (hm : m ≠ 0) (z : J → ℤ) :
    rectangularLatticePoint (fun j => -c j / m) (fun j => T j / m) z =
      fun j => (c j + m * z j) / T j := by
  funext j
  unfold rectangularLatticePoint
  field_simp
  ring

theorem scaledRectangularWeight_summable (f : (J → ℝ) → ℝ) (c T : J → ℝ)
    {m : ℝ} (hm : 0 < m) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    Summable (fun z : J → ℤ => f (fun j => (c j + m * z j) / T j)) := by
  have h := rectangularWeight_summable f (fun j => -c j / m) (fun j => T j / m)
    (fun j => div_pos (hT j) hm) hsupport
  unfold rectangularWeight at h
  simpa only [rectangularLatticePoint_scaled c T hm.ne'] using h

theorem scaledRectangular_quadrature (f : (J → ℝ) → ℝ) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (c T : J → ℝ) {m : ℝ} (hm : 0 < m) (hT : ∀ j, 0 < T j)
    {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ j, m / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    |(m ^ Fintype.card J / (∏ j, T j)) *
        (∑' z : J → ℤ, f (fun j => (c j + m * z j) / T j)) - ∫ x, f x| ≤
      (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  have h := rectangularLattice_quadrature f hLip (fun j => -c j / m) (fun j => T j / m)
    (fun j => div_pos (hT j) hm) hR hδ hδ1 (by simpa only [one_div_div] using hmesh) hsupport
  simp only [rectangularLatticePoint_scaled c T hm.ne', Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ] at h
  have he (v : ℝ) : v / ((∏ j, T j) / m ^ Fintype.card J) =
      (m ^ Fintype.card J / (∏ j, T j)) * v := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simpa only [he] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem rectangularLatticePoint_zero_origin {I : Type*} [Fintype I]
    (S : I → ℝ) (k : I → ℤ) :
    rectangularLatticePoint 0 S k = fun i => (k i : ℝ) / S i := by
  funext i
  simp [rectangularLatticePoint]

theorem rectangularLatticePoint_sub_displacement {I : Type*} [Fintype I]
    (a S : I → ℝ) (k v : I → ℤ) :
    rectangularLatticePoint a S (k - v) - rectangularLatticePoint a S k =
      -rectangularLatticePoint 0 S v := by
  funext i
  simp only [rectangularLatticePoint, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Int.cast_sub]
  ring

theorem rectangularWeight_translation_pointwise {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (a S : I → ℝ) (v k : I → ℤ) :
    |rectangularWeight f a S (k - v) - rectangularWeight f a S k| ≤
      L * ‖rectangularLatticePoint 0 S v‖ := by
  have h := hf.norm_sub_le (rectangularLatticePoint a S (k - v)) (rectangularLatticePoint a S k)
  rw [rectangularLatticePoint_sub_displacement, norm_neg] at h
  exact h

theorem rectangularWeight_translation_l1 {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (a S : I → ℝ) (hS : ∀ i, 1 ≤ S i) {R : ℝ} (hR : 0 ≤ R)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) (v : I → ℤ) :
    (∑' k, |rectangularWeight f a S (k - v) - rectangularWeight f a S k|) ≤
      2 * ((2 * R + 1) ^ Fintype.card I * ∏ i, S i) *
        (L * ‖rectangularLatticePoint 0 S v‖) := by
  have h := finiteSupport_translation_l1_bound (rectangularWeight f a S)
    (rectangularWeightIndices a S R)
    (rectangularWeight_zero_off_indices f a S (fun i => zero_lt_one.trans_le (hS i)) hsupport)
    v (mul_nonneg L.coe_nonneg (norm_nonneg _)) (rectangularWeight_translation_pointwise f hf a S v)
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rectangularWeightIndices_card_le a S hS hR) (by norm_num))
    (mul_nonneg L.coe_nonneg (norm_nonneg _)))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

variable {J : Type*} [Fintype J]

theorem scaledRectangularComplex_summable (f : (J → ℝ) → ℂ) (c T : J → ℝ)
    {q : ℝ} (hq : 0 < q) (hT : ∀ j, 0 < T j)
    {R : ℝ} (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    Summable (fun z : J → ℤ => f (fun j => (c j + q * z j) / T j)) := by
  have hre := scaledRectangularWeight_summable (fun x => (f x).re) c T hq hT
    (fun x hx => by rw [hsupport x hx, Complex.zero_re])
  have him := scaledRectangularWeight_summable (fun x => (f x).im) c T hq hT
    (fun x hx => by rw [hsupport x hx, Complex.zero_im])
  have h := (Complex.summable_ofReal.mpr hre).add
    ((Complex.summable_ofReal.mpr him).mul_right Complex.I)
  simpa only [Complex.re_add_im] using h

theorem compactBox_complex_integrable (f : (J → ℝ) → ℂ) (hf : Continuous f)
    (R : ℝ) (hsupport : ∀ x, R < ‖x‖ → f x = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : J → ℝ) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hn
  exact hx (hsupport x hn)

theorem scaledRectangular_complex_quadrature (f : (J → ℝ) → ℂ) {L : ℝ≥0}
    (hLip : LipschitzWith L f) (c T : J → ℝ) {q : ℝ} (hq : 0 < q)
    (hT : ∀ j, 0 < T j) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hmesh : ∀ j, q / T j ≤ δ)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) :
    ‖((q ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
        (∑' z : J → ℤ, f (fun j => (c j + q * z j) / T j)) - ∫ x, f x‖ ≤
      2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ := by
  have hreLip : LipschitzWith L (fun x => (f x).re) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      (by simpa only [dist_eq_norm] using hLip.dist_le_mul x y)
  have himLip : LipschitzWith L (fun x => (f x).im) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans
      (by simpa only [dist_eq_norm] using hLip.dist_le_mul x y)
  have hre := scaledRectangular_quadrature (fun x => (f x).re) hreLip c T hq hT
    hR hδ hδ1 hmesh (fun x hx => by rw [hsupport x hx, Complex.zero_re])
  have him := scaledRectangular_quadrature (fun x => (f x).im) himLip c T hq hT
    hR hδ hδ1 hmesh (fun x hx => by rw [hsupport x hx, Complex.zero_im])
  have hs := scaledRectangularComplex_summable f c T hq hT hsupport
  have hi := compactBox_complex_integrable f hLip.continuous R hsupport
  have hire : (∫ x, f x).re = ∫ x, (f x).re := by
    simpa only [RCLike.re_eq_complex_re] using (integral_re hi).symm
  have hiim : (∫ x, f x).im = ∫ x, (f x).im := by
    simpa only [RCLike.im_eq_complex_im] using (integral_im hi).symm
  have h := (Complex.norm_le_abs_re_add_abs_im
    ((((q ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
      (∑' z : J → ℤ, f (fun j => (c j + q * z j) / T j))) - ∫ x, f x)).trans
    (add_le_add (by simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_tsum hs, hire] using hre)
      (by simpa only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.im_tsum hs, hiim] using him))
  exact h.trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem normalized_rectangular_translation_test_le {I : Type*} [Fintype I]
    (f : (I → ℝ) → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (a S : I → ℝ) (hS : ∀ i, 1 ≤ S i) {R : ℝ} (hR : 0 ≤ R)
    (hsupport : ∀ x, R < ‖x‖ → f x = 0) {Z : ℝ}
    (hmass : (∏ i, S i) / 2 ≤ Z) (φ : (I → ℤ) → ℂ) (hφ : ∀ x, ‖φ x‖ ≤ 1)
    (v : I → ℤ) :
    ‖(∑' x, ((rectangularWeight f a S x / Z : ℝ) : ℂ) * φ (x + v)) -
      ∑' x, ((rectangularWeight f a S x / Z : ℝ) : ℂ) * φ x‖ ≤
        4 * (2 * R + 1) ^ Fintype.card I * (L * ‖rectangularLatticePoint 0 S v‖) := by
  have hprod : 0 < ∏ i, S i := Finset.prod_pos (fun i _ => zero_lt_one.trans_le (hS i))
  have hZ : 0 < Z := (div_pos hprod (by norm_num)).trans_le hmass
  have hratio : (∏ i, S i) / Z ≤ 2 := (div_le_iff₀ hZ).mpr (by linarith)
  apply (normalized_finite_translation_test_le (rectangularWeight f a S)
    (rectangularWeightIndices a S R)
    (rectangularWeight_zero_off_indices f a S (fun i => zero_lt_one.trans_le (hS i)) hsupport)
    φ hφ v hZ).trans
  apply (div_le_div_of_nonneg_right (rectangularWeight_translation_l1 f hf a S hS hR hsupport v) hZ.le).trans
  calc
    (2 * ((2 * R + 1) ^ Fintype.card I * ∏ i, S i) *
        (L * ‖rectangularLatticePoint 0 S v‖)) / Z =
      (2 * (2 * R + 1) ^ Fintype.card I) * ((∏ i, S i) / Z) *
        (L * ‖rectangularLatticePoint 0 S v‖) := by ring
    _ ≤ (2 * (2 * R + 1) ^ Fintype.card I) * 2 *
        (L * ‖rectangularLatticePoint 0 S v‖) := by
      apply mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped NNReal BigOperators

theorem partial_scaledRectangular_complex_quadrature
    {C J : Type*} [Fintype C] [Fintype J]
    (f : (C → ℝ) → (J → ℝ) → ℂ) {L : ℝ≥0}
    (hLip : ∀ v, LipschitzWith L (f v)) (c T : J → ℝ)
    {q : ℝ} (hq : 0 < q) (hT : ∀ j, 0 < T j)
    {Rc R δ : ℝ} (hRc : 0 ≤ Rc) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hmesh : ∀ j, q / T j ≤ δ)
    (hsupport : ∀ v y, R < ‖y‖ → f v y = 0)
    (hcontinuousSupport : ∀ v, Rc < ‖v‖ → ∀ y, f v y = 0) :
    ‖∫ v, (((q ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
        (∑' z : J → ℤ, f v (fun j => (c j + q * z j) / T j)) - ∫ y, f v y)‖ ≤
      (2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ) * (2 * Rc) ^ Fintype.card C := by
  let err := fun v : C → ℝ => (((q ^ Fintype.card J / (∏ j, T j) : ℝ) : ℂ) *
    (∑' z : J → ℤ, f v (fun j => (c j + q * z j) / T j)) - ∫ y, f v y)
  have he (v : C → ℝ) : ‖err v‖ ≤ 2 * (2 * R + 2) ^ Fintype.card J * (L : ℝ) * δ :=
    scaledRectangular_complex_quadrature (f v) (hLip v) c T hq hT hR hδ hδ1 hmesh (hsupport v)
  have hz (v : C → ℝ) (hv : Rc < ‖v‖) : ‖err v‖ = 0 := by
    simp only [err, hcontinuousSupport v hv, tsum_zero, mul_zero, integral_zero, sub_self, norm_zero]
  have hb := integral_norm_le_box (fun v : C → ℝ => ‖err v‖) hRc hz
    (fun v _ => by simpa only [norm_norm] using he v)
  change ‖∫ v, err v‖ ≤ _
  exact (norm_integral_le_integral_norm err).trans (by simpa only [norm_norm] using hb)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SpanKernelGenerators
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem range_kernel_projection (A : Matrix ι κ ℚ) (S : Matrix κ ι ℚ)
    (hS : A * S = 1) :
    LinearMap.range (1 - S * A).mulVecLin = LinearMap.ker A.mulVecLin := by
  have hzero : A * (1 - S * A) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hS, Matrix.one_mul, sub_self]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    change A *ᵥ ((1 - S * A) *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]
  · intro hy
    change A *ᵥ y = 0 at hy
    refine ⟨y, ?_⟩
    change (1 - S * A) *ᵥ y = y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hy, Matrix.mulVec_zero, sub_zero]

def rationalKernelHeight (r H : ℕ) : ℕ :=
  2 * (r + 1) * (rationalSolveHeight r H * H) ^ r

omit [DecidableEq ι] in
theorem exists_bounded_kernel_projection (A : Matrix ι κ ℚ) {H : ℕ}
    (hH : 1 ≤ H) (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧ ∃ P : Matrix κ κ ℚ,
      LinearMap.range P.mulVecLin = LinearMap.ker A.mulVecLin ∧
      ∀ i j, RationalHeightLE (P i j) (rationalKernelHeight r H) := by
  obtain ⟨r, hr, rows, _, hsurj, hker⟩ := exists_independent_defining_rows A
  let R := A.submatrix rows id
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_section R hsurj hH
    (fun i j => hA (rows i) j)
  refine ⟨r, hr, 1 - S * R, (range_kernel_projection R S hS).trans hker, ?_⟩
  intro i j
  have hI : RationalHeightLE ((1 : Matrix κ κ ℚ) i j) 1 := by
    by_cases hij : i = j
    · simpa [Matrix.one_apply, hij] using rationalHeightLE_one (by decide : 1 ≤ 1)
    · simpa [Matrix.one_apply, hij] using rationalHeightLE_zero (by decide : 1 ≤ 1)
  have hprod := rationalHeightLE_matrix_mul S R hSH (fun i j => hA (rows i) j) i j
  have hout := hI.sub hprod
  simpa only [Matrix.sub_apply, Fintype.card_fin, rationalKernelHeight, mul_one,
    mul_assoc] using hout

omit [DecidableEq ι] in

theorem exists_bounded_rational_kernel_family (A : Matrix ι κ ℚ) {H : ℕ}
    (hH : 1 ≤ H) (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      ∃ v : Fin (Module.finrank ℚ (LinearMap.ker A.mulVecLin)) → (κ → ℚ),
        LinearIndependent ℚ v ∧ Submodule.span ℚ (Set.range v) = LinearMap.ker A.mulVecLin ∧
        ∀ i j, RationalHeightLE (v i j) (rationalKernelHeight r H) := by
  obtain ⟨r, hr, P, hP, hPH⟩ := exists_bounded_kernel_projection A hH hA
  have hspan : Submodule.span ℚ (Set.range P.col) = LinearMap.ker A.mulVecLin := by
    rw [← Matrix.range_mulVecLin, hP]
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range P.col)
  rw [hspan] at hex
  obtain ⟨v, hv, hvspan, hli⟩ := hex
  refine ⟨r, hr, v, hli, hvspan, ?_⟩
  intro i j
  obtain ⟨k, hk⟩ := hv i
  rw [← hk]
  exact hPH j k

omit [DecidableEq ι] in

theorem exists_bounded_rational_kernel_basis (A : Matrix ι κ ℚ) {H : ℕ}
    (hH : 1 ≤ H) (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ r : ℕ, r ≤ Fintype.card ι ∧
      ∃ b : Module.Basis (Fin (Module.finrank ℚ (LinearMap.ker A.mulVecLin)))
        ℚ (LinearMap.ker A.mulVecLin),
        ∀ i j, RationalHeightLE ((b i : κ → ℚ) j) (rationalKernelHeight r H) := by
  obtain ⟨r, hr, v, hli, hspan, hv⟩ := exists_bounded_rational_kernel_family A hH hA
  refine ⟨r, hr, (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan), ?_⟩
  intro i j
  simpa only [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply] using hv i j

end Erdos3

end

section

namespace Erdos3

open Module
open scoped Matrix

variable {K V W κ : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype κ]

noncomputable def finiteCombination (v : κ → V) : (κ → K) →ₗ[K] V :=
  (Pi.basisFun K κ).constr K v

theorem finiteCombination_apply (v : κ → V) (x : κ → K) :
    finiteCombination v x = ∑ i, x i • v i := by
  classical
  rw [finiteCombination, Basis.constr_apply_fintype]
  rfl

theorem finiteCombination_basis (v : κ → V) (i : κ) :
    finiteCombination v (Pi.basisFun K κ i) = v i :=
  Basis.constr_basis (Pi.basisFun K κ) K v i

theorem finiteCombination_range (v : κ → V) :
    LinearMap.range (finiteCombination (K := K) v) = Submodule.span K (Set.range v) :=
  Basis.constr_range (Pi.basisFun K κ) K

theorem finiteCombination_kernel_image (v : κ → V) (P : V →ₗ[K] W) :
    (LinearMap.ker (P.comp (finiteCombination v))).map (finiteCombination v) =
      Submodule.span K (Set.range v) ⊓ LinearMap.ker P := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(finiteCombination_range v).le ⟨x, rfl⟩, hx⟩
  · rintro ⟨hy, hP⟩
    obtain ⟨x, rfl⟩ := (finiteCombination_range v).ge hy
    exact ⟨x, hP, rfl⟩

section Rational

variable {V W ι η κ : Type*} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [Fintype κ] [Fintype η]

theorem finiteCombination_constraint_kernel (f : Basis η ℚ W) (P : V →ₗ[ℚ] W)
    (v : κ → V) :
    LinearMap.ker (Matrix.mulVecLin (show Matrix η κ ℚ from fun i j => f.repr (P (v j)) i)) =
      LinearMap.ker (P.comp (finiteCombination v)) := by
  classical
  ext x
  have he : (show Matrix η κ ℚ from fun i j => f.repr (P (v j)) i) *ᵥ x =
      f.equivFun (P (finiteCombination v x)) := by
    ext i
    simp only [finiteCombination_apply, map_sum, map_smul, Basis.equivFun_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  change (show Matrix η κ ℚ from fun i j => f.repr (P (v j)) i) *ᵥ x = 0 ↔
    P (finiteCombination v x) = 0
  rw [he, LinearEquiv.map_eq_zero_iff]

theorem exists_bounded_span_kernel_generators (e : Basis ι ℚ V) (f : Basis η ℚ W)
    (P : V →ₗ[ℚ] W) (v : κ → V) {H B : ℕ} (hB : 1 ≤ B)
    (hv : ∀ i j, RationalHeightLE (e.repr (v i) j) H)
    (hPv : ∀ i j, RationalHeightLE (f.repr (P (v i)) j) B) :
    ∃ r : ℕ, r ≤ Fintype.card η ∧ ∃ z : κ → V,
      Submodule.span ℚ (Set.range z) = Submodule.span ℚ (Set.range v) ⊓ LinearMap.ker P ∧
      ∀ i j, RationalHeightLE (e.repr (z i) j)
        ((Fintype.card κ + 1) * (rationalKernelHeight r B * H) ^ Fintype.card κ) := by
  classical
  let A : Matrix η κ ℚ := fun i j => f.repr (P (v j)) i
  obtain ⟨r, hr, Q, hQ, hQH⟩ := exists_bounded_kernel_projection A hB (fun i j => hPv j i)
  refine ⟨r, hr, fun i => finiteCombination v (Q.col i), ?_, ?_⟩
  · rw [← finiteCombination_kernel_image v P, ← finiteCombination_constraint_kernel f P v,
      ← hQ, Matrix.range_mulVecLin, Submodule.map_span, ← Set.range_comp]
    rfl
  · intro i j
    exact linearMap_coordinate_height (Pi.basisFun ℚ κ) e (finiteCombination v)
      (by intro a b; rw [finiteCombination_basis]; exact hv a b)
      (Q.col i) (fun a => hQH a i) j

end Rational
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.NormalizedDensityL1
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory

theorem positive_mass_inverse_difference {I J : ℝ} (hI : 0 < I) (hJ : 0 < J) :
    J * |1 / I - 1 / J| = |I - J| / I := by
  have he : 1 / I - 1 / J = (J - I) / (I * J) := by field_simp
  rw [he, abs_div, abs_mul, abs_of_pos hI, abs_of_pos hJ, abs_sub_comm J I]
  field_simp

theorem normalized_density_l1 {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hg0 : ∀ x, 0 ≤ g x) (hI : 0 < ∫ x, f x ∂μ) (hJ : 0 < ∫ x, g x ∂μ) :
    (∫ x, |f x / (∫ y, f y ∂μ) - g x / (∫ y, g y ∂μ)| ∂μ) ≤
      2 * (∫ x, |f x - g x| ∂μ) / (∫ x, f x ∂μ) := by
  let I := ∫ x, f x ∂μ
  let J := ∫ x, g x ∂μ
  have hI' : 0 < I := hI
  have hJ' : 0 < J := hJ
  have habs : Integrable (fun x => |f x - g x|) μ := (hf.sub hg).abs
  have hpoint (x : X) : |f x / I - g x / J| ≤
      |f x - g x| / I + g x * |1 / I - 1 / J| := by
    have he : f x / I - g x / J = (f x - g x) / I + g x * (1 / I - 1 / J) := by ring
    rw [he]
    simpa only [abs_div, abs_of_pos hI', abs_mul, abs_of_nonneg (hg0 x)] using
      abs_add_le ((f x - g x) / I) (g x * (1 / I - 1 / J))
  have hbound := integral_mono ((hf.div_const I).sub (hg.div_const J)).abs
    ((habs.div_const I).add (hg.mul_const |1 / I - 1 / J|)) hpoint
  dsimp only [Pi.sub_apply, Pi.add_apply] at hbound
  rw [integral_add (habs.div_const I) (hg.mul_const _), integral_div, integral_mul_const] at hbound
  change (∫ x, |f x / I - g x / J| ∂μ) ≤
    (∫ x, |f x - g x| ∂μ) / I + J * |1 / I - 1 / J| at hbound
  rw [positive_mass_inverse_difference hI' hJ'] at hbound
  have hm := abs_integral_le_integral_abs (f := fun x => f x - g x) (μ := μ)
  rw [integral_sub hf hg] at hm
  have hd := div_le_div_of_nonneg_right hm hI'.le
  change |I - J| / I ≤ (∫ x, |f x - g x| ∂μ) / I at hd
  change (∫ x, |f x / I - g x / J| ∂μ) ≤ 2 * (∫ x, |f x - g x| ∂μ) / I
  calc
    _ ≤ (∫ x, |f x - g x| ∂μ) / I + |I - J| / I := hbound
    _ ≤ (∫ x, |f x - g x| ∂μ) / I + (∫ x, |f x - g x| ∂μ) / I :=
      by linarith
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.CompactLatticeApproximation
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem sampledWeightHistogram_error (ψ : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L ψ)
    {a S R : ℝ} (hS : 0 < S) (hsupport : ∀ x, R < |x| → ψ x = 0) (x : ℝ) :
    ‖sampledWeightHistogram ψ a S R x - ψ x‖ ≤ (L : ℝ) / S := by
  rw [sampledWeightHistogram_eq ψ hS hsupport]
  calc
    _ ≤ (L : ℝ) * ‖latticeSample a S x - x‖ := hLip.norm_sub_le _ _
    _ ≤ (L : ℝ) * (1 / S) :=
      mul_le_mul_of_nonneg_left (latticeSample_error hS x) L.coe_nonneg
    _ = _ := by ring

theorem sampledWeightHistogram_zero_outside (ψ : ℝ → ℝ) {a S R : ℝ}
    (hS : 1 ≤ S) (hsupport : ∀ x, R < |x| → ψ x = 0) (x : ℝ) (hx : R + 1 < |x|) :
    sampledWeightHistogram ψ a S R x = 0 := by
  have hSp : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have he : |latticeSample a S x - x| ≤ 1 :=
    (latticeSample_error hSp x).trans ((div_le_one hSp).mpr hS)
  have ht : |x| ≤ |latticeSample a S x| + |latticeSample a S x - x| := by
    have h := abs_sub_le x (latticeSample a S x) 0
    simpa only [sub_zero, abs_sub_comm x (latticeSample a S x), add_comm] using h
  rw [sampledWeightHistogram_eq ψ hSp hsupport]
  exact hsupport _ (by linarith)

theorem sampledWeightHistogram_l1_error (ψ : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L ψ)
    {a S R : ℝ} (hR : 0 ≤ R) (hS : 1 ≤ S) (hsupport : ∀ x, R < |x| → ψ x = 0) :
    (∫ x, ‖sampledWeightHistogram ψ a S R x - ψ x‖) ≤ (2 * R + 2) * (L : ℝ) / S := by
  have hz : ∀ x, x ∉ Set.Icc (-(R + 1)) (R + 1) →
      sampledWeightHistogram ψ a S R x - ψ x = 0 := by
    intro x hx
    have hx' : R + 1 < |x| := lt_of_not_ge (fun h => hx (abs_le.mp h))
    rw [sampledWeightHistogram_zero_outside ψ hS hsupport x hx', hsupport x (by linarith), sub_self]
  have he := integral_norm_le_interval (fun x => sampledWeightHistogram ψ a S R x - ψ x)
    (u := -(R + 1)) (v := R + 1) (C := (L : ℝ) / S) (by linarith)
    hz (fun x _ => sampledWeightHistogram_error ψ hLip
      (lt_of_lt_of_le zero_lt_one hS) hsupport x)
  exact he.trans_eq (by ring)

theorem sampledWeightSum_error (ψ : ℝ → ℝ) {L : ℝ≥0} (hLip : LipschitzWith L ψ)
    {a S R : ℝ} (hR : 0 ≤ R) (hS : 1 ≤ S) (hsupport : ∀ x, R < |x| → ψ x = 0) :
    |sampledWeightSum ψ a S R / S - ∫ x, ψ x| ≤ (2 * R + 2) * (L : ℝ) / S := by
  rw [← sampledWeightHistogram_integral ψ a (lt_of_lt_of_le zero_lt_one hS) R,
    ← integral_sub (sampledWeightHistogram_integrable ψ a S R)
      (compactInterval_integrable ψ hLip.continuous R hsupport)]
  exact (norm_integral_le_integral_norm _).trans
    (sampledWeightHistogram_l1_error ψ hLip hR hS hsupport)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.RationalHeightBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped Matrix

theorem factorial_le_exp_sq (r : ℕ) :
    (r.factorial : ℝ) ≤ Real.exp ((r : ℝ) ^ 2) := by
  calc
    (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    _ ≤ (Real.exp r) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp r)) r
    _ = Real.exp ((r : ℝ) ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem rationalSolveHeight_le_exp (r H : ℕ) {p : ℝ} (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalSolveHeight r H : ℝ) ≤
      Real.exp ((r : ℝ) ^ 2 + p * ((r : ℝ) ^ 3 + (r : ℝ) ^ 2)) := by
  have hpower : (((H : ℝ) ^ (r * r + r)) ^ r) ≤
      Real.exp (p * ((r : ℝ) ^ 3 + (r : ℝ) ^ 2)) := by
    calc
      _ ≤ ((Real.exp p) ^ (r * r + r)) ^ r := by gcongr
      _ = _ := by rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  unfold rationalSolveHeight
  push_cast
  calc
    _ ≤ Real.exp ((r : ℝ) ^ 2) *
        Real.exp (p * ((r : ℝ) ^ 3 + (r : ℝ) ^ 2)) :=
      mul_le_mul (factorial_le_exp_sq r) hpower (by positivity) (by positivity)
    _ = _ := (Real.exp_add _ _).symm

theorem rationalSolveHeight_le_budget (r H : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hr : (r : ℝ) ≤ p) (hH : (H : ℝ) ≤ Real.exp p) :
    (rationalSolveHeight r H : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  apply (rationalSolveHeight_le_exp r H hH).trans
  apply Real.exp_le_exp.mpr
  calc
    (r : ℝ) ^ 2 + p * ((r : ℝ) ^ 3 + (r : ℝ) ^ 2) ≤
        p ^ 2 + p * (p ^ 3 + p ^ 2) := by gcongr
    _ ≤ (p + 2) ^ 5 := by
      have h : 0 ≤ p ^ 5 + 9 * p ^ 4 + 39 * p ^ 3 + 79 * p ^ 2 + 80 * p + 32 := by
        positivity
      nlinarith

theorem exists_rational_section_exp_height {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℚ) (hsurj : Function.Surjective A.mulVec)
    {H : ℕ} (hHpos : 1 ≤ H) (hA : ∀ i j, RationalHeightLE (A i j) H)
    {p : ℝ} (hp : 0 ≤ p) (hdim : (Fintype.card ι : ℝ) ≤ p)
    (hH : (H : ℝ) ≤ Real.exp p) :
    ∃ S : Matrix κ ι ℚ, A * S = 1 ∧ ∀ i j,
      ((S i j).num.natAbs : ℝ) ≤ Real.exp ((p + 2) ^ 5) ∧
      ((S i j).den : ℝ) ≤ Real.exp ((p + 2) ^ 5) := by
  obtain ⟨S, hS, hSH⟩ := exists_bounded_rational_section A hsurj hHpos hA
  refine ⟨S, hS, fun i j => ?_⟩
  have hbudget := rationalSolveHeight_le_budget (Fintype.card ι) H hp hdim hH
  constructor
  · exact (show ((S i j).num.natAbs : ℝ) ≤ rationalSolveHeight (Fintype.card ι) H from
      by exact_mod_cast (hSH i j).1).trans hbudget
  · exact (show ((S i j).den : ℝ) ≤ rationalSolveHeight (Fintype.card ι) H from
      by exact_mod_cast (hSH i j).2).trans hbudget

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RationalSubspaces
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem exists_bounded_rational_image_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℚ) {H : ℕ} (hA : ∀ i j, RationalHeightLE (A i j) H) :
    ∃ b : Module.Basis (Fin (Module.finrank ℚ (LinearMap.range A.mulVecLin)))
      ℚ (LinearMap.range A.mulVecLin),
      ∀ i j, RationalHeightLE ((b i : ι → ℚ) j) H := by
  have hspan : Submodule.span ℚ (Set.range A.col) = LinearMap.range A.mulVecLin :=
    A.range_mulVecLin.symm
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range A.col)
  rw [hspan] at hex
  obtain ⟨v, hv, hvspan, hli⟩ := hex
  refine ⟨(Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hvspan), ?_⟩
  intro i j
  simp only [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.coe_span_apply]
  obtain ⟨k, hk⟩ := hv i
  rw [← hk]
  exact hA j k

section Intersection

variable {η κ : Type*} [Fintype η] [Fintype κ] [DecidableEq κ]
variable {ρ : η → Type*} [∀ i, Fintype (ρ i)]

def jointMatrix (A : ∀ i, Matrix (ρ i) κ ℚ) : Matrix (Σ i, ρ i) κ ℚ :=
  fun ij k => A ij.1 ij.2 k

omit [Fintype η] [∀ i, Fintype (ρ i)] [DecidableEq κ] in
theorem jointMatrix_ker (A : ∀ i, Matrix (ρ i) κ ℚ) :
    LinearMap.ker (jointMatrix A).mulVecLin = ⨅ i, LinearMap.ker (A i).mulVecLin := by
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    funext_iff, Pi.zero_apply]
  exact ⟨fun h i j => h ⟨i, j⟩, fun h ij => h ij.1 ij.2⟩

theorem exists_bounded_rational_intersection_basis (A : ∀ i, Matrix (ρ i) κ ℚ)
    {H : ℕ} (hH : 1 ≤ H) (hA : ∀ i j k, RationalHeightLE (A i j k) H) :
    ∃ r : ℕ, r ≤ ∑ i, Fintype.card (ρ i) ∧
      ∃ b : Module.Basis (Fin (Module.finrank ℚ
        (⨅ i, LinearMap.ker (A i).mulVecLin : Submodule ℚ (κ → ℚ))))
        ℚ (⨅ i, LinearMap.ker (A i).mulVecLin : Submodule ℚ (κ → ℚ)),
        ∀ i j, RationalHeightLE ((b i : κ → ℚ) j) (rationalKernelHeight r H) := by
  have h := exists_bounded_rational_kernel_basis (jointMatrix A) hH
    (fun ij k => hA ij.1 ij.2 k)
  rw [← jointMatrix_ker A]
  simpa only [Fintype.card_sigma] using h

end Intersection

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteReciprocalTenthTail
noncomputable section
namespace OAI

section

namespace Erdos3

theorem one_sub_sum_mul_prod_one_add_le_one {ι : Type*} (S : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ S, 0 ≤ e i) :
    (1 - ∑ i ∈ S, e i) * (∏ i ∈ S, (1 + e i)) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have heS : ∀ i ∈ S, 0 ≤ e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
    have hea := he a (Finset.mem_insert_self _ _)
    have hs := Finset.sum_nonneg heS
    have hp : 0 ≤ ∏ i ∈ S, (1 + e i) := Finset.prod_nonneg (fun i hi => by linarith [heS i hi])
    have hstep : (1 - (e a + ∑ i ∈ S, e i)) * (1 + e a) ≤ 1 - ∑ i ∈ S, e i := by
      nlinarith [mul_nonneg hea hs, sq_nonneg (e a)]
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hstep hp).trans (ih heS)

theorem prod_one_add_le_one_add_twice_sum {ι : Type*} (S : Finset ι) (e : ι → ℝ)
    (he : ∀ i ∈ S, 0 ≤ e i) (hsmall : (∑ i ∈ S, e i) ≤ 1 / 2) :
    (∏ i ∈ S, (1 + e i)) ≤ 1 + 2 * ∑ i ∈ S, e i := by
  have h := one_sub_sum_mul_prod_one_add_le_one S e he
  have hs := Finset.sum_nonneg he
  have hp : 0 ≤ ∏ i ∈ S, (1 + e i) := Finset.prod_nonneg (fun i hi => by linarith [he i hi])
  have hp2 : (∏ i ∈ S, (1 + e i)) ≤ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hp2 hs]

theorem one_sub_sum_le_positive_prod {ι : Type*} (S : Finset ι) (f e : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (he : ∀ i ∈ S, e i ∈ Set.Icc (0 : ℝ) 1)
    (hlower : ∀ i ∈ S, 1 - e i ≤ f i) :
    1 - ∑ i ∈ S, e i ≤ ∏ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hfS := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heS := fun i hi => he i (Finset.mem_insert_of_mem hi)
    have hlS := fun i hi => hlower i (Finset.mem_insert_of_mem hi)
    have hea := he a (Finset.mem_insert_self _ _)
    have hs := Finset.sum_nonneg (fun i hi => (heS i hi).1)
    have h₁ := mul_le_mul_of_nonneg_left (ih hfS heS hlS) (sub_nonneg.mpr hea.2)
    have h₂ := mul_le_mul_of_nonneg_right (hlower a (Finset.mem_insert_self _ _))
      (Finset.prod_nonneg hfS)
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [mul_nonneg hea.1 hs]

theorem positive_prod_sub_one_le_twice_sum {ι : Type*} (S : Finset ι) (f e : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (he : ∀ i ∈ S, 0 ≤ e i)
    (herror : ∀ i ∈ S, |f i - 1| ≤ e i) (hsmall : (∑ i ∈ S, e i) ≤ 1 / 2) :
    |(∏ i ∈ S, f i) - 1| ≤ 2 * ∑ i ∈ S, e i := by
  have hs := Finset.sum_nonneg he
  have he1 (i) (hi : i ∈ S) : e i ≤ 1 :=
    (Finset.single_le_sum he hi).trans (hsmall.trans (by norm_num))
  have hlo := one_sub_sum_le_positive_prod S f e hf (fun i hi => ⟨he i hi, he1 i hi⟩)
    (fun i hi => by have h := (abs_le.mp (herror i hi)).1; linarith)
  have hhi : (∏ i ∈ S, f i) ≤ 1 + 2 * ∑ i ∈ S, e i := by
    apply (Finset.prod_le_prod₀ hf (fun index hindex => ?_)).trans
      (prod_one_add_le_one_add_twice_sum S e he hsmall)
    have hupper := (abs_le.mp (herror index hindex)).2
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos3

end

section

namespace Erdos3

theorem reciprocal_square_le_reciprocal_difference {n : ℕ} (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) + 1 := by positivity
  calc
    _ ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) :=
      one_div_le_one_div_of_le (mul_pos hnR hp) (by nlinarith)
    _ = _ := by field_simp; ring

theorem finite_shifted_reciprocal_square_tail (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hS : ∀ n ∈ S, N ≤ n) :
    (∑ n ∈ S, 1 / ((n : ℝ) + 1) ^ 2) ≤ 1 / (N : ℝ) := by
  let B := max N (S.sup id + 1)
  have hNB : N ≤ B := Nat.le_max_left _ _
  have hsub : S ⊆ Finset.Ico N B := by
    intro n hn
    apply Finset.mem_Ico.mpr
    exact ⟨hS n hn, (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)).trans_le (Nat.le_max_right _ _)⟩
  have htel : (∑ n ∈ Finset.Ico N B, (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) =
      1 / (N : ℝ) - 1 / (B : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, neg_sub_neg] using
      Finset.sum_Ico_sub (fun n : ℕ => -(1 / (n : ℝ))) hNB
  calc
    _ ≤ ∑ n ∈ Finset.Ico N B, 1 / ((n : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Ico N B, (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact reciprocal_square_le_reciprocal_difference (hN.trans_le (Finset.mem_Ico.mp hn).1)
    _ = 1 / (N : ℝ) - 1 / (B : ℝ) := htel
    _ ≤ 1 / (N : ℝ) := sub_le_self _ (by positivity)

theorem finite_reciprocal_square_tail (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (hS : ∀ n ∈ S, N < n) :
    (∑ n ∈ S, 1 / (n : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hinj : Set.InjOn (fun n : ℕ => n - 1) S := by
    intro n hn m hm h
    change n - 1 = m - 1 at h
    have hn' := hS n hn
    have hm' := hS m hm
    omega
  have hshift : (∑ n ∈ S.image (fun n : ℕ => (n - 1 : ℕ)), 1 / ((n : ℝ) + 1) ^ 2) =
      ∑ n ∈ S, 1 / (n : ℝ) ^ 2 := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro n hn
    have heq : n - 1 + 1 = n := by have h := hS n hn; omega
    have hr : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast heq
    rw [hr]
  rw [← hshift]
  apply finite_shifted_reciprocal_square_tail _ hN
  intro n hn
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
  have h := hS m hm
  omega

theorem finite_positive_product_tail (S : Finset ℕ) (f : ℕ → ℝ) {N : ℕ} {K : ℝ}
    (hN : 0 < N) (hK : 0 ≤ K) (hS : ∀ n ∈ S, N < n)
    (hf : ∀ n ∈ S, 0 ≤ f n) (herror : ∀ n ∈ S, |f n - 1| ≤ K / (n : ℝ) ^ 2)
    (hsmall : K / N ≤ 1 / 2) :
    |(∏ n ∈ S, f n) - 1| ≤ 2 * K / N := by
  have hsum : (∑ n ∈ S, K / (n : ℝ) ^ 2) ≤ K / N := by
    have h := mul_le_mul_of_nonneg_left (finite_reciprocal_square_tail S hN hS) hK
    simpa only [Finset.mul_sum, mul_one_div] using h
  have h := positive_prod_sub_one_le_twice_sum S f (fun n => K / (n : ℝ) ^ 2)
    hf (fun _ _ => by positivity) herror (hsum.trans hsmall)
  exact h.trans ((mul_le_mul_of_nonneg_left hsum (by norm_num)).trans_eq (by ring))

theorem exists_uniform_positive_product_cutoff {K δ : ℝ} (hK : 0 ≤ K)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (S : Finset ℕ) (f : ℕ → ℝ),
      (∀ n ∈ S, N < n) → (∀ n ∈ S, 0 ≤ f n) →
      (∀ n ∈ S, |f n - 1| ≤ K / (n : ℝ) ^ 2) → |(∏ n ∈ S, f n) - 1| ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (2 * K / δ))
  have hN1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNpos : 0 < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hbound : 2 * K / N ≤ δ := by
    apply (div_le_iff₀ hNreal).mpr
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hN)
    simpa only [mul_comm] using h
  refine ⟨N, hNpos, fun S f hS hf he => ?_⟩
  have hsmall : K / N ≤ 1 / 2 := by
    have h : 2 * (K / N) ≤ 1 := by
      simpa only [mul_div_assoc] using hbound.trans hδ1
    linarith
  exact (finite_positive_product_tail S f hNpos hK hS hf he hsmall).trans hbound

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem finite_reciprocal_power_tail (S : Finset ℕ) {N k : ℕ} (hN : 0 < N)
    (hk : 2 ≤ k) (hS : ∀ n ∈ S, N < n) :
    (∑ n ∈ S, 1 / (n : ℝ) ^ k) ≤ 1 / (N : ℝ) ^ (k - 1) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsplit : k = 2 + (k - 2) := by omega
  have hsplit' : k - 1 = 1 + (k - 2) := by omega
  calc
    _ ≤ ∑ n ∈ S, (1 / (N : ℝ) ^ (k - 2)) * (1 / (n : ℝ) ^ 2) := by
      apply Finset.sum_le_sum
      intro n hn
      have hnR : (0 : ℝ) < n := hNR.trans (by exact_mod_cast hS n hn)
      have hp : (N : ℝ) ^ (k - 2) ≤ (n : ℝ) ^ (k - 2) :=
        pow_le_pow_left₀ hNR.le (by exact_mod_cast (hS n hn).le) _
      have hi := one_div_le_one_div_of_le (pow_pos hNR _) hp
      calc
        _ = (1 / (n : ℝ) ^ (k - 2)) * (1 / (n : ℝ) ^ 2) := by
          nth_rw 1 [hsplit]
          rw [pow_add]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hi (by positivity)
    _ = (1 / (N : ℝ) ^ (k - 2)) * ∑ n ∈ S, 1 / (n : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (1 / (N : ℝ) ^ (k - 2)) * (1 / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left (finite_reciprocal_square_tail S hN hS) (by positivity)
    _ = _ := by rw [hsplit', pow_add, pow_one]; ring

theorem finite_divisor_error_tail (S : Finset ℕ) {N k : ℕ} (hN : 0 < N)
    (hk : 2 ≤ k) (hS : ∀ n ∈ S, N < n) {L : ℝ} (hL : 0 < L) :
    (∑ n ∈ S, (1 / (n : ℝ) + 1 / L) ^ k) ≤
      2 ^ (k - 1) * (1 / (N : ℝ) ^ (k - 1) + (S.card : ℝ) / L ^ k) := by
  calc
    _ ≤ ∑ n ∈ S, (2 : ℝ) ^ (k - 1) * (1 / (n : ℝ) ^ k + 1 / L ^ k) := by
      apply Finset.sum_le_sum
      intro n _
      simpa only [one_div_pow] using
        (add_pow_le (by positivity : 0 ≤ 1 / (n : ℝ)) (by positivity : 0 ≤ 1 / L) k)
    _ = 2 ^ (k - 1) * ((∑ n ∈ S, 1 / (n : ℝ) ^ k) + (S.card : ℝ) / L ^ k) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (finite_reciprocal_power_tail S hN hk hS) le_rfl) (by positivity)

end Erdos3

end

section

namespace Erdos3
open scoped BigOperators

private theorem reciprocal_tenth_le_difference {n : ℕ} (hn : 0 < n) :
    1 / ((n : ℝ) + 1) ^ 10 ≤ 1 / (9 * (n : ℝ) ^ 9) - 1 / (9 * ((n : ℝ) + 1) ^ 9) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  apply (le_sub_iff_add_le).mpr
  have heq : 1 / ((n : ℝ) + 1) ^ 10 + 1 / (9 * ((n : ℝ) + 1) ^ 9) =
      ((n : ℝ) + 10) / (9 * ((n : ℝ) + 1) ^ 10) := by
    field_simp
    ring
  rw [heq]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hpoly : 0 ≤ ((n : ℝ) + 1) ^ 10 - ((n : ℝ) + 10) * (n : ℝ) ^ 9 := by
    ring_nf
    positivity
  nlinarith only [hpoly]

theorem finite_reciprocal_tenth_tail (S : Finset ℕ) {R : ℕ} (hR : 0 < R)
    (hS : ∀ d ∈ S, R < d) :
    (∑ d ∈ S, 1 / (d : ℝ) ^ 10) ≤ 1 / (9 * (R : ℝ) ^ 9) := by
  let shifted := S.image (fun d => d - 1)
  let B := max R (shifted.sup id + 1)
  have hRB : R ≤ B := Nat.le_max_left _ _
  have hshift : (∑ n ∈ shifted, 1 / ((n : ℝ) + 1) ^ 10) =
      ∑ d ∈ S, 1 / (d : ℝ) ^ 10 := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro d hd
      have heq : d - 1 + 1 = d := by have := hS d hd; omega
      have hreal : ((d - 1 : ℕ) : ℝ) + 1 = d := by exact_mod_cast heq
      rw [hreal]
    · intro d hd e he hde
      change d - 1 = e - 1 at hde
      have := hS d hd
      have := hS e he
      omega
  have hsub : shifted ⊆ Finset.Ico R B := by
    intro n hn
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp hn
    have hlo : R ≤ n := by have := hS d hd; omega
    exact Finset.mem_Ico.mpr ⟨hlo,
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)).trans_le (Nat.le_max_right _ _)⟩
  have htel : (∑ n ∈ Finset.Ico R B,
      (1 / (9 * (n : ℝ) ^ 9) - 1 / (9 * ((n : ℝ) + 1) ^ 9))) =
      1 / (9 * (R : ℝ) ^ 9) - 1 / (9 * (B : ℝ) ^ 9) := by
    convert Finset.sum_Ico_sub (fun n : ℕ => -(1 / (9 * (n : ℝ) ^ 9))) hRB using 1
    · apply Finset.sum_congr rfl
      intro n _
      push_cast
      ring
    · ring
  rw [← hshift]
  calc
    _ ≤ ∑ n ∈ Finset.Ico R B, 1 / ((n : ℝ) + 1) ^ 10 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ n ∈ Finset.Ico R B,
        (1 / (9 * (n : ℝ) ^ 9) - 1 / (9 * ((n : ℝ) + 1) ^ 9)) := by
      apply Finset.sum_le_sum
      intro n hn
      exact reciprocal_tenth_le_difference (hR.trans_le (Finset.mem_Ico.mp hn).1)
    _ = _ := htel
    _ ≤ _ := sub_le_self _ (by positivity)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.BoundedProductDifference
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem bounded_nonnegative_prod_difference {ι : Type*} (s : Finset ι) (f g C : ι → ℝ)
    (hC : ∀ i, 1 ≤ C i) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) (C i))
    (hg : ∀ i, g i ∈ Set.Icc (0 : ℝ) (C i)) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (∏ i ∈ s, C i) * ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hp0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg (fun j _ => (hf j).1)
    have hc0 : 0 ≤ ∏ j ∈ s, C j := Finset.prod_nonneg (fun j _ => zero_le_one.trans (hC j))
    have hpc : (∏ j ∈ s, f j) ≤ ∏ j ∈ s, C j :=
      Finset.prod_le_prod₀ (fun index _ => (hf index).1) (fun index _ => (hf index).2)
    have hmul : |f i - g i| * (∏ j ∈ s, C j) ≤ C i * (|f i - g i| * ∏ j ∈ s, C j) :=
      le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) hc0) (hC i)
    calc
      |f i * (∏ j ∈ s, f j) - g i * ∏ j ∈ s, g j| =
          |(f i - g i) * (∏ j ∈ s, f j) + g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)| := by
        congr 1
        ring
      _ ≤ |(f i - g i) * (∏ j ∈ s, f j)| + |g i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j)| := abs_add_le _ _
      _ = |f i - g i| * (∏ j ∈ s, f j) + g i * |(∏ j ∈ s, f j) - ∏ j ∈ s, g j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (hg i).1]
      _ ≤ |f i - g i| * (∏ j ∈ s, C j) + C i * ((∏ j ∈ s, C j) * ∑ j ∈ s, |f j - g j|) :=
        add_le_add (mul_le_mul_of_nonneg_left hpc (abs_nonneg _))
          (mul_le_mul (hg i).2 ih (abs_nonneg _) (zero_le_one.trans (hC i)))
      _ ≤ C i * (|f i - g i| * ∏ j ∈ s, C j) + C i * ((∏ j ∈ s, C j) * ∑ j ∈ s, |f j - g j|) :=
        add_le_add hmul le_rfl
      _ = (C i * ∏ j ∈ s, C j) * (|f i - g i| + ∑ j ∈ s, |f j - g j|) := by ring

end Erdos3

end

end OAI
end

