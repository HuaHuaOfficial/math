import Conjectures.Erdos.ProgressionsPort.G0078
import Conjectures.Erdos.ProgressionsPort.G0079
import Conjectures.Erdos.ProgressionsPort.G0080
import Conjectures.Erdos.ProgressionsPort.G0081

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Geometry.SpatialShiftedWindowError
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

theorem mem_rectangular_zero_radius_iff {I : Type*} [Fintype I]
    (H : I → ℝ) (R : ℝ) (v : I → ℤ) :
    v ∈ rectangularWeightIndices 0 H R ↔ ∀ i, |(v i : ℝ)| ≤ H i * R := by
  classical
  constructor
  · intro hv i
    have h := sampledWeightIndices_mem_bound (Fintype.mem_piFinset.mp hv i)
    simpa only [Pi.zero_apply, sub_zero] using h
  · intro hv
    apply Fintype.mem_piFinset.mpr
    intro i
    change v i ∈ sampledWeightIndices 0 (H i) R
    simp only [sampledWeightIndices, zero_sub, zero_add, Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (abs_le.mp (hv i)).1, Int.le_floor.mpr (abs_le.mp (hv i)).2⟩

noncomputable def commonSpatialWindow {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) : Finset (X → (Unit ⊕ α) → ℤ) := by
  classical
  exact (Fintype.piFinset (fun d => rectangularWeightIndices 0 (fun _ : Unit ⊕ α => H d) 3)).image
    (fun w d => spatialUnstar (w d))

theorem mem_commonSpatialWindow_iff {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) (v : X → (Unit ⊕ α) → ℤ) :
    v ∈ commonSpatialWindow H ↔ ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ)| ≤ H d * 3 := by
  classical
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    intro d i
    have h := (mem_rectangular_zero_radius_iff (fun _ : Unit ⊕ α => H d) 3 (w d)).mp
      (Fintype.mem_piFinset.mp hw d) i
    simpa only [spatialStar_unstar] using h
  · intro hv
    apply Finset.mem_image.mpr
    refine ⟨fun d => spatialStar (v d), ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro d
      exact (mem_rectangular_zero_radius_iff (fun _ : Unit ⊕ α => H d) 3 _).mpr (hv d)
    · funext d
      exact spatialUnstar_star (v d)

theorem mem_commonSpatialWindow_scaled_iff {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) (hH : ∀ d, 0 < H d) (v : X → (Unit ⊕ α) → ℤ) :
    v ∈ commonSpatialWindow H ↔ ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ 3 := by
  rw [mem_commonSpatialWindow_iff]
  simp only [abs_div, abs_of_pos (hH _), div_le_iff₀ (hH _), mul_comm]

theorem commonSpatialWindow_card {X α : Type*} [Fintype X] [Fintype α]
    (H T : X → ℝ) {W L : ℝ} (hH : ∀ d, 1 ≤ H d)
    (hL : L ≠ 0) (hscale : ∀ d, H d = (1 + W) * T d) :
    ((commonSpatialWindow (α := α) H).card : ℝ) ≤
      (7 ^ Fintype.card (X × (Unit ⊕ α)) * (((1 + W) / L) ^ Fintype.card α) ^ Fintype.card X) *
        ∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) L i := by
  apply spatialStarWindow_card_anisotropic _ H T hH hL hscale
  intro v hv
  exact (mem_commonSpatialWindow_scaled_iff H (fun d => zero_lt_one.trans_le (hH d)) v).mp hv

theorem centeredPhysicalCubeWindow_subset_common {K X α : Type*}
    [Fintype K] [Fintype X] [Fintype α]
    (root : K → ℤ) (D : Matrix α K ℤ) (Q : Option K × X → ℝ) (H T : X → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hH : ∀ d, 0 < H d) (hT : ∀ d, 0 ≤ T d)
    (hscale : ∀ d, H d = (1 + W) * T d)
    (hQ : ∀ d, (fun k => Q (k, d)) = physicalSpatialInputScale K (H d) (T d))
    (hroot : (∑ k, |(root k : ℝ)|) ≤ W)
    (hD : ∀ i, (∑ k, |(D i k : ℝ)|) ≤ W) :
    centeredPhysicalCubeWindow root D Q ⊆ commonSpatialWindow H := by
  intro v hv
  exact (mem_commonSpatialWindow_scaled_iff H hH v).mpr
    (centeredPhysicalCubeWindow_star_bound root D Q H T hW hH hT hscale hQ hroot hD v hv)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

theorem spatialStar_add {I R : Type*} [AddCommMonoid R]
    (v w : (Unit ⊕ I) → R) : spatialStar (v + w) = spatialStar v + spatialStar w := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => simp only [spatialStar, Sum.elim_inr, Pi.add_apply]; abel

namespace BooleanCubeKernel

open scoped BigOperators

noncomputable def spatialWindow {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) (b : ℝ) : Finset (X → (Unit ⊕ α) → ℤ) := by
  classical
  exact (Fintype.piFinset (fun d => rectangularWeightIndices 0 (fun _ : Unit ⊕ α => H d) b)).image
    (fun w d => spatialUnstar (w d))

theorem spatialWindow_three {X α : Type*} [Fintype X] [Fintype α] (H : X → ℝ) :
    spatialWindow (α := α) H 3 = commonSpatialWindow H := rfl

theorem mem_spatialWindow_iff {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) (b : ℝ) (v : X → (Unit ⊕ α) → ℤ) :
    v ∈ spatialWindow H b ↔ ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ)| ≤ H d * b := by
  classical
  constructor
  · intro hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    intro d i
    have h := (mem_rectangular_zero_radius_iff (fun _ : Unit ⊕ α => H d) b (w d)).mp
      (Fintype.mem_piFinset.mp hw d) i
    simpa only [spatialStar_unstar] using h
  · intro hv
    apply Finset.mem_image.mpr
    refine ⟨fun d => spatialStar (v d), ?_, ?_⟩
    · apply Fintype.mem_piFinset.mpr
      intro d
      exact (mem_rectangular_zero_radius_iff (fun _ : Unit ⊕ α => H d) b _).mpr (hv d)
    · funext d
      exact spatialUnstar_star (v d)

theorem mem_spatialWindow_scaled_iff {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) (hH : ∀ d, 0 < H d) (b : ℝ) (v : X → (Unit ⊕ α) → ℤ) :
    v ∈ spatialWindow H b ↔ ∀ d i, |((spatialStar (v d) i : ℤ) : ℝ) / H d| ≤ b := by
  rw [mem_spatialWindow_iff]
  simp only [abs_div, abs_of_pos (hH _), div_le_iff₀ (hH _), mul_comm]

theorem spatialWindow_add {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) {a b : ℝ} {v s : X → (Unit ⊕ α) → ℤ}
    (hv : v ∈ spatialWindow H a) (hs : s ∈ spatialWindow H b) :
    v + s ∈ spatialWindow H (a + b) := by
  apply (mem_spatialWindow_iff H (a+b) _).mpr
  intro d i
  change |((spatialStar (v d + s d) i : ℤ) : ℝ)| ≤ _
  rw [spatialStar_add, Pi.add_apply, Int.cast_add]
  calc
    _ ≤ |((spatialStar (v d) i : ℤ) : ℝ)| + |((spatialStar (s d) i : ℤ) : ℝ)| := abs_add_le _ _
    _ ≤ H d * a + H d * b := add_le_add
      ((mem_spatialWindow_iff H a v).mp hv d i) ((mem_spatialWindow_iff H b s).mp hs d i)
    _ = _ := (mul_add _ _ _).symm

theorem spatialWindow_of_coordinate_bound {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) (hH : ∀ d, 0 ≤ H d) {t : ℝ} (ht : 0 ≤ t)
    (s : X → (Unit ⊕ α) → ℤ) (hs : ∀ d i, |(s d i : ℝ)| ≤ H d * t) :
    s ∈ spatialWindow H (2*t) := by
  apply (mem_spatialWindow_iff H (2*t) s).mpr
  intro d i
  cases i with
  | inl i =>
    change |(s d (.inl ()) : ℝ)| ≤ _
    nlinarith [hs d (.inl ()), mul_nonneg (hH d) ht]
  | inr i =>
    change |((s d (.inl ()) + s d (.inr i) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (by nlinarith [hs d (.inl ()), hs d (.inr i)])

theorem spatialWindow_card {X α : Type*} [Fintype X] [Fintype α]
    (H : X → ℝ) (hH : ∀ d, 1 ≤ H d) {b : ℝ} (hb : 0 ≤ b) :
    ((spatialWindow (α := α) H b).card : ℝ) ≤
      (2*b+1) ^ Fintype.card (X × (Unit ⊕ α)) * (∏ d, ∏ _i : Unit ⊕ α, H d) := by
  classical
  let F : (X → (Unit ⊕ α) → ℤ) → (X × (Unit ⊕ α) → ℤ) :=
    fun v z => spatialStar (v z.1) z.2
  have hinj : Function.Injective F := by
    intro v w h
    funext d
    have he : spatialStar (v d) = spatialStar (w d) := funext (fun i => congrFun h (d, i))
    have hu := congrArg spatialUnstar he
    simpa only [spatialUnstar_star] using hu
  have hinto : (spatialWindow H b).image F ⊆
      rectangularWeightIndices 0 (fun z : X × (Unit ⊕ α) => H z.1) b := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    apply (mem_rectangular_zero_radius_iff _ b _).mpr
    intro z
    exact (mem_spatialWindow_iff H b v).mp hv z.1 z.2
  have hc : (spatialWindow (α := α) H b).card ≤
      (rectangularWeightIndices 0 (fun z : X × (Unit ⊕ α) => H z.1) b).card := by
    rw [← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card hinto
  apply (Nat.cast_le.mpr hc).trans
  simpa only [Fintype.prod_prod_type] using
    rectangularWeightIndices_card_le (0 : X × (Unit ⊕ α) → ℝ)
      (fun z => H z.1) (fun z => hH z.1) hb

theorem spatialWindow_card_anisotropic {X α : Type*} [Fintype X] [Fintype α]
    (H T : X → ℝ) {W L b : ℝ} (hH : ∀ d, 1 ≤ H d) (hb : 0 ≤ b)
    (hL : L ≠ 0) (hscale : ∀ d, H d = (1 + W) * T d) :
    ((spatialWindow (α := α) H b).card : ℝ) ≤
      ((2*b+1) ^ Fintype.card (X × (Unit ⊕ α)) *
        (((1+W)/L) ^ Fintype.card α) ^ Fintype.card X) *
      ∏ d, ∏ i, physicalSpatialOutputScale α (H d) (T d) L i := by
  have h := spatialWindow_card (α := α) H hH hb
  rw [physicalSpatial_uniform_volume H T hL hscale, ← mul_assoc] at h
  exact h

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

theorem spatialStar_neg {I R : Type*} [AddCommGroup R] (v : (Unit ⊕ I) → R) :
    spatialStar (-v) = -spatialStar v := by
  funext i
  cases i with
  | inl i => rfl
  | inr i => simp only [spatialStar, Sum.elim_inr, Pi.neg_apply, neg_add]

namespace BooleanCubeKernel

variable {X I : Type*} [Fintype X] [Fintype I]

theorem spatialWindow_radius_mono (H : X → ℝ) (hH : ∀ x, 0 ≤ H x) {a b : ℝ} (hab : a ≤ b) :
    spatialWindow (α := I) H a ⊆ spatialWindow H b := by
  intro v hv
  apply (mem_spatialWindow_iff H b v).2
  intro x i
  exact ((mem_spatialWindow_iff H a v).1 hv x i).trans (mul_le_mul_of_nonneg_left hab (hH x))

theorem spatialWindow_neg (H : X → ℝ) (a : ℝ) (v : X → (Unit ⊕ I) → ℤ)
    (hv : v ∈ spatialWindow H a) : -v ∈ spatialWindow H a := by
  apply (mem_spatialWindow_iff H a (-v)).2
  intro x i
  change |((spatialStar (-(v x)) i : ℤ) : ℝ)| ≤ _
  rw [spatialStar_neg, Pi.neg_apply, Int.cast_neg, abs_neg]
  exact (mem_spatialWindow_iff H a v).1 hv x i

theorem spatialWeight_shift_global (H : X → ℝ) (hH : ∀ x, 0 ≤ H x)
    (f : (X → (Unit ⊕ I) → ℤ) → ℂ) {a b e E : ℝ} (he : 0 ≤ e) (hE : 0 ≤ E)
    (hab : a + e ≤ b)
    (hf : ∀ v, v ∉ spatialWindow H a → f v = 0)
    (s : X → (Unit ⊕ I) → ℤ) (hs : s ∈ spatialWindow H e)
    (hoverlap : ∀ v, v ∈ spatialWindow H b → v + s ∈ spatialWindow H b → ‖f (v + s) - f v‖ ≤ E) :
    ∀ v, ‖f (v + s) - f v‖ ≤ E := by
  have hab' : a ≤ b := le_trans (le_add_of_nonneg_right he) hab
  have hsmall := spatialWindow_radius_mono (I := I) H hH hab'
  have hlarge := spatialWindow_radius_mono (I := I) H hH hab
  intro v
  by_cases hv : v ∈ spatialWindow H b
  · by_cases hvs : v + s ∈ spatialWindow H b
    · exact hoverlap v hv hvs
    · have hzero₁ : f (v + s) = 0 := hf _ (fun h => hvs (hsmall h))
      have hzero₀ : f v = 0 := hf _ (fun h => hvs (hlarge (spatialWindow_add H h hs)))
      rw [hzero₁, hzero₀, sub_self, norm_zero]
      exact hE
  · have hzero₀ : f v = 0 := hf _ (fun h => hv (hsmall h))
    have hzero₁ : f (v + s) = 0 := by
      apply hf
      intro h
      have hback := hlarge (spatialWindow_add H h (spatialWindow_neg H e s hs))
      have hid : v + s + -s = v := by abel
      rw [hid] at hback
      exact hv hback
    rw [hzero₁, hzero₀, sub_self, norm_zero]
    exact hE

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

theorem finite_window_sum_eq_of_support {V : Type*} (s t : Finset V) (f : V → ℂ)
    (hs : ∀ v ∈ s, v ∉ t → f v = 0) (ht : ∀ v ∈ t, v ∉ s → f v = 0) :
    (∑ v ∈ s, f v) = ∑ v ∈ t, f v := by
  have hleft : (∑ v ∈ s ∩ t, f v) = ∑ v ∈ s, f v :=
    Finset.sum_subset Finset.inter_subset_left (fun v hv hn => hs v hv
      (fun h => hn (Finset.mem_inter.mpr ⟨hv, h⟩)))
  have hright : (∑ v ∈ s ∩ t, f v) = ∑ v ∈ t, f v :=
    Finset.sum_subset Finset.inter_subset_right (fun v hv hn => ht v hv
      (fun h => hn (Finset.mem_inter.mpr ⟨h, hv⟩)))
  exact hleft.symm.trans hright

namespace BooleanCubeKernel

variable {X I : Type*} [Fintype X] [Fintype I]

theorem spatialWeight_shifted_window_eq (H : X → ℝ) (hH : ∀ x, 0 ≤ H x)
    (f φ : (X → (Unit ⊕ I) → ℤ) → ℂ) {a b e : ℝ} (he : 0 ≤ e) (hab : a + e ≤ b)
    (hf : ∀ v, v ∉ spatialWindow H a → f v = 0)
    (s : X → (Unit ⊕ I) → ℤ) (hs : s ∈ spatialWindow H e) :
    (∑ v ∈ (spatialWindow H b).image (fun w => w + s), f (v - s) * φ v) =
      ∑ v ∈ spatialWindow H b, f (v - s) * φ v := by
  have hsmall := spatialWindow_radius_mono (I := I) H hH
    (le_trans (le_add_of_nonneg_right he) hab)
  have hlarge := spatialWindow_radius_mono (I := I) H hH hab
  apply finite_window_sum_eq_of_support
  · intro v _ hn
    have hz : f (v - s) = 0 := by
      apply hf
      intro h
      have hmem := hlarge (spatialWindow_add H h hs)
      rw [sub_add_cancel] at hmem
      exact hn hmem
    rw [hz, zero_mul]
  · intro v _ hn
    have hz : f (v - s) = 0 := by
      apply hf
      intro h
      exact hn (Finset.mem_image.mpr ⟨v - s, hsmall h, sub_add_cancel v s⟩)
    rw [hz, zero_mul]

theorem spatialWeight_shifted_window_error (H : X → ℝ) (hH : ∀ x, 0 ≤ H x)
    (f φ : (X → (Unit ⊕ I) → ℤ) → ℂ) {a b e E : ℝ} (he : 0 ≤ e) (hab : a + e ≤ b)
    (hf : ∀ v, v ∉ spatialWindow H a → f v = 0)
    (s : X → (Unit ⊕ I) → ℤ) (hs : s ∈ spatialWindow H e)
    (hshift : ∀ v, ‖f (v + s) - f v‖ ≤ E) :
    ‖(∑ v ∈ (spatialWindow H b).image (fun w => w + s), f (v - s) * φ v) -
      ∑ v ∈ spatialWindow H b, f v * φ v‖ ≤ E * ∑ v ∈ spatialWindow H b, ‖φ v‖ := by
  rw [spatialWeight_shifted_window_eq H hH f φ he hab hf s hs, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro v _
  rw [← sub_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [sub_add_cancel, norm_sub_rev] using hshift (v - s)

theorem spatialWeight_mean_shifted_window_error {Ω : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (H : X → ℝ) (hH : ∀ x, 0 ≤ H x)
    (f φ : Ω → (X → (Unit ⊕ I) → ℤ) → ℂ) {a b e E Z : ℝ}
    (he : 0 ≤ e) (hab : a + e ≤ b) (hZ : 0 < Z)
    (hf : ∀ y, p.weight y ≠ 0 → ∀ v, v ∉ spatialWindow H a → f y v = 0)
    (s : Ω → X → (Unit ⊕ I) → ℤ)
    (hs : ∀ y, p.weight y ≠ 0 → s y ∈ spatialWindow H e)
    (hshift : ∀ y, p.weight y ≠ 0 → ∀ v, ‖f y (v + s y) - f y v‖ ≤ E) :
    ‖p.complexMean (fun y => ∑ v ∈ (spatialWindow H b).image (fun w => w + s y),
        f y (v - s y) * φ y v) / (Z : ℂ) -
      p.complexMean (fun y => ∑ v ∈ spatialWindow H b, f y v * φ y v) / (Z : ℂ)‖ ≤
      E * p.mean (fun y => ∑ v ∈ spatialWindow H b, ‖φ y v‖) / Z := by
  rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le]
  apply div_le_div_of_nonneg_right _ hZ.le
  have h := p.norm_complexMean_sub_le _ _ _ (fun y hy =>
    spatialWeight_shifted_window_error H hH (f y) (φ y) he hab (hf y hy) (s y) (hs y hy) (hshift y hy))
  simpa only [FiniteProbabilityWeights.mean_const_mul] using h

end BooleanCubeKernel
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ProductPolynomialMaps
noncomputable section
namespace OAI

section

namespace Erdos3

open Module VectorPolynomial NilpotentLieFiltration NilpotentLieBCHGroup
open scoped TensorProduct

namespace NilpotentLieFiltration

theorem piRealOrbit_projection_log {ι σ : Type*} [Fintype ι]
    {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ}
    (F : ∀ i, NilpotentLieFiltration (L i) s) {w : σ → ℕ}
    (g : ∀ i, (F i).realification.PolynomialOrbit w) (a : ι) :
    VectorPolynomial.map ((realificationLieHom (liePiEval a)).toLinearMap.restrictScalars ℚ)
      (piRealOrbit F g).log = (g a).log := by
  classical
  apply coefficients.injective
  ext α
  simp only [coefficients_map, piRealOrbit, polynomialOrbitOfLog_log, map_sum,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single a]
  · exact realProductSingle_projection a _
  · intro j _ hja
    exact realProductSingle_projection_ne (Ne.symm hja) _
  · simp

end NilpotentLieFiltration

namespace RationalFilteredNilmanifold

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {L : ι → Type*}
  [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
  (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (f : κ → ι)

noncomputable def productRestrictionIndex
    (k : Fin (Fintype.card (Σ j : κ, Fin (d (f j))))) :
    Fin (Fintype.card (Σ i, Fin (d i))) :=
  let z := (Fintype.equivFin (Σ j : κ, Fin (d (f j)))).symm k
  Fintype.equivFin (Σ i, Fin (d i)) ⟨f z.1, z.2⟩

theorem productRestriction_coordinates (x : ∀ i, L i)
    (k : Fin (Fintype.card (Σ j : κ, Fin (d (f j))))) :
    (pi (fun j => D (f j))).basis.repr (liePiMap (fun j => liePiEval (R := ℚ) (f j)) x) k =
      (pi D).basis.repr x (productRestrictionIndex (d := d) f k) := by
  rw [productFinBasis_repr]
  exact productFinBasis_repr_component D x _ _

theorem productRestriction_layers (j : ℕ) (x : ∀ i, L i)
    (hx : x ∈ (pi D).filtration.layer j) :
    liePiMap (fun k => liePiEval (R := ℚ) (f k)) x ∈ (pi (fun k => D (f k))).filtration.layer j := by
  apply (mem_pi_layer (fun k => (D (f k)).filtration) j _).mpr
  intro k
  exact (mem_pi_layer (fun i => (D i).filtration) j x).mp hx (f k)

theorem productRestriction_lattice :
    (pi D).lattice ≤ (pi (fun j => D (f j))).lattice.comap
      (mapOfSteps (hL := (pi D).filtration.lowerCentralSeries_eq_bot)
        (hM := (pi (fun j => D (f j))).filtration.lowerCentralSeries_eq_bot)
        (liePiMap (fun j => liePiEval (R := ℚ) (f j)))) := by
  intro x hx
  apply (mem_piBCHSubgroup _ _ _).mpr
  intro j
  exact (mem_piBCHSubgroup _ _ x).mp hx (f j)

theorem productRestriction_realLattice (x : (pi D).RealGroup) (hx : x ∈ (pi D).realLattice) :
    realificationMap (hnil := (pi D).filtration.lowerCentralSeries_eq_bot)
      (hM := (pi (fun j => D (f j))).filtration.lowerCentralSeries_eq_bot)
      (liePiMap (fun j => liePiEval (R := ℚ) (f j))) x ∈ (pi (fun j => D (f j))).realLattice :=
  realificationMap_subgroup _ _ _ (productRestriction_lattice D f) hx

theorem productRestriction_piRealOrbit_log {σ : Type*} {w : σ → ℕ}
    (g : ∀ i, (D i).filtration.realification.PolynomialOrbit w) :
    VectorPolynomial.map ((realificationLieHom (liePiMap (fun j => liePiEval (R := ℚ) (f j)))).toLinearMap.restrictScalars ℚ)
      (piRealOrbit (fun i => (D i).filtration) g).log =
        (piRealOrbit (fun j => (D (f j)).filtration) (fun j => g (f j))).log := by
  apply coefficients.injective
  ext α
  apply ((pi (fun j => D (f j))).basis.baseChange ℝ).repr.injective
  ext k
  rw [realProductFinBasis_repr, realProductFinBasis_repr, coefficients_map]
  let z := (Fintype.equivFin (Σ j : κ, Fin (d (f j)))).symm k
  change ((D (f z.1)).basis.baseChange ℝ).repr
    (realificationLieHom (liePiEval z.1)
      (realificationLieHom (liePiMap (fun j => liePiEval (R := ℚ) (f j)))
        (coefficients (piRealOrbit (fun i => (D i).filtration) g).log α))) z.2 =
    ((D (f z.1)).basis.baseChange ℝ).repr (realificationLieHom (liePiEval z.1)
      (coefficients (piRealOrbit (fun j => (D (f j)).filtration) (fun j => g (f j))).log α)) z.2
  rw [realification_liePiEval_liePiMap]
  have hleft := congrArg (fun p => coefficients p α)
    (piRealOrbit_projection_log (fun i => (D i).filtration) g (f z.1))
  have hright := congrArg (fun p => coefficients p α)
    (piRealOrbit_projection_log (fun j => (D (f j)).filtration) (fun j => g (f j)) z.1)
  simp only [coefficients_map] at hleft hright
  exact congrArg (fun x => ((D (f z.1)).basis.baseChange ℝ).repr x z.2)
    (hleft.trans hright.symm)

end RationalFilteredNilmanifold
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CubeSignalAlgebra
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def mixedCubeInput {d : ℕ} (ω : Fin d → Bool) (x : Fin (d + 2) → ℤ) : Fin 2 → ℤ :=
  correlationInput (x 0) (x 1 + cubeShift (fun j => x j.succ.succ) ω)

namespace NativeMultidegreeNilcharacter

noncomputable def mixedCubeWithShift {s d : ℕ} {p : ℝ}
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
    (c : (Fin d → Bool) → ℤ) (a : (Fin d → Bool) → Fin M.outputDim)
    (x : Fin (d + 2) → ℤ) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω)
    (M.eval (a ω) (mixedCubeInput ω x + ![0, c ω]))

theorem mixedCubeWithShift_unit {s d : ℕ} {p : ℝ}
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
    (c : (Fin d → Bool) → ℤ) (x : Fin (d + 2) → ℤ) :
    ∑ a, ‖M.mixedCubeWithShift c a x‖ ^ 2 = 1 := by
  simp only [mixedCubeWithShift, norm_prod, ← Finset.prod_pow, conjugationPower_norm]
  rw [← Fintype.prod_sum (fun ω (i : Fin M.outputDim) =>
    ‖M.eval i (mixedCubeInput ω x + ![0, c ω])‖ ^ 2)]
  simp only [M.unit_eval, Finset.prod_const_one]

theorem mixedCubeWithShift_diagonal {s d : ℕ} {p : ℝ}
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
    (c : (Fin d → Bool) → ℤ) (i : Fin M.outputDim) (h n : ℤ) (k : Fin d → ℤ) :
    M.mixedCubeWithShift c (fun _ => i) (Fin.cons h (Fin.cons n k)) =
      integerCubeProductWithShift (fun z => M.eval i (correlationInput h z)) k c n := by
  have hinput (ω : Fin d → Bool) :
      mixedCubeInput ω (Fin.cons h (Fin.cons n k)) + ![0, c ω] =
        correlationInput h (n + cubeShift k ω + c ω) := by
    funext j
    fin_cases j <;> simp [mixedCubeInput, correlationInput, cubeShift]
    rfl
  simp only [mixedCubeWithShift, integerCubeProductWithShift, hinput]

theorem exists_mixed_cube_translation (s d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ}
      (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p)
      (c : (Fin d → Bool) → ℤ),
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (M.mixedCubeWithShift c) (M.mixedCubeWithShift 0) := by
  obtain ⟨A, _, htranslate⟩ := exists_multidegree_integer_translation s
  obtain ⟨B, _, hprod⟩ := NativeIntegerVectorEquivalence.exists_finite_product_budget (Fin d → Bool)
  let X : Polynomial ℕ := Polynomial.X
  let P := (X + Polynomial.C A) ^ A
  let U := X + P
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget ((U + Polynomial.C B) ^ B)
  refine ⟨C, hC, ?_⟩
  intro p M c
  have hp : 0 ≤ p := (Nat.cast_nonneg M.dim).trans M.complexity.1.1
  let q := (p + A) ^ A
  let u := p + q
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hu : 0 ≤ u := add_nonneg hp hq
  have hpu : p ≤ u := le_add_of_nonneg_right hq
  have hqu : q ≤ u := le_add_of_nonneg_left hp
  have hcost : (u + B) ^ B ≤ (p + C) ^ C := by
    simpa [X, P, U, q, u, Polynomial.eval₂_pow] using hbudget p hp
  have hdegree : (∑ i, mixedCorrelationDegree s i) = s + 1 := by
    rw [Fin.sum_univ_two]
    change 1 + s = s + 1
    omega
  let F (ω : Fin d → Bool) : Fin 2 → ((Fin (d + 2) → ℤ) →+ ℤ) := fun i =>
    { toFun := fun x => mixedCubeInput ω x i
      map_zero' := by
        fin_cases i <;> simp [mixedCubeInput, correlationInput, cubeShift]
        rfl
      map_add' := by
        intro x y
        fin_cases i
        · rfl
        · change x 1 + y 1 + cubeShift (fun j => x j.succ.succ + y j.succ.succ) ω =
            (x 1 + cubeShift (fun j => x j.succ.succ) ω) +
              (y 1 + cubeShift (fun j => y j.succ.succ) ω)
          have hs : cubeShift (fun j => x j.succ.succ + y j.succ.succ) ω =
              cubeShift (fun j => x j.succ.succ) ω + cubeShift (fun j => y j.succ.succ) ω := by
            simp only [cubeShift, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> simp
          rw [hs]
          ring }
  have hzero : (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
  have E (ω : Fin d → Bool) : NativeIntegerVectorEquivalence s u
      (fun i x => M.eval i (mixedCubeInput ω x + ![0, c ω]))
      (fun i x => M.eval i (mixedCubeInput ω x + ![0, 0])) := by
    have T := ((htranslate (mixedCorrelationDegree s) hdegree M ![0, c ω] 0).linearPullbackHom (F ω)).mono hqu
    change NativeIntegerVectorEquivalence s u
      (fun i x => M.eval i (mixedCubeInput ω x + ![0, c ω]))
      (fun i x => M.eval i (mixedCubeInput ω x + 0)) at T
    simpa only [hzero] using T
  have hdim : (Fintype.card (Fin M.outputDim) : ℝ) ≤ Real.exp u := by
    simpa only [Fintype.card_fin] using M.output_bound.trans (Real.exp_le_exp.mpr hpu)
  exact (hprod _ _ hu hdim hdim (fun ω => (E ω).conjugationPower (booleanWeight ω))).mono hcost

end NativeMultidegreeNilcharacter
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def mixedCubeInputHom {d : ℕ} (ω : Fin d → Bool) : Fin 2 → ((Fin (d + 2) → ℤ) →+ ℤ) :=
  fun i =>
    { toFun := fun x => mixedCubeInput ω x i
      map_zero' := by
        fin_cases i <;> simp [mixedCubeInput, correlationInput, cubeShift]
        rfl
      map_add' := by
        intro x y
        fin_cases i
        · rfl
        · change x 1 + y 1 + cubeShift (fun j => x j.succ.succ + y j.succ.succ) ω =
            (x 1 + cubeShift (fun j => x j.succ.succ) ω) +
              (y 1 + cubeShift (fun j => y j.succ.succ) ω)
          have hs : cubeShift (fun j => x j.succ.succ + y j.succ.succ) ω =
              cubeShift (fun j => x j.succ.succ) ω + cubeShift (fun j => y j.succ.succ) ω := by
            simp only [cubeShift, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> simp
          rw [hs]
          ring }

def mixedCubeObservable {J : Type*} {d : ℕ} (f : J → (Fin 2 → ℤ) → ℂ)
    (a : (Fin d → Bool) → J) (x : Fin (d + 2) → ℤ) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (f (a ω) (mixedCubeInput ω x))

theorem mixedCubeObservable_unit {J : Type*} [Fintype J] {d : ℕ}
    (f : J → (Fin 2 → ℤ) → ℂ) (hf : ∀ y, ∑ j, ‖f j y‖ ^ 2 = 1)
    (x : Fin (d + 2) → ℤ) : ∑ a, ‖mixedCubeObservable f a x‖ ^ 2 = 1 := by
  simp only [mixedCubeObservable, norm_prod, ← Finset.prod_pow, conjugationPower_norm]
  rw [← Fintype.prod_sum (fun ω (j : J) => ‖f j (mixedCubeInput ω x)‖ ^ 2)]
  simp only [hf, Finset.prod_const_one]

theorem NativeMultidegreeNilcharacter.mixedCubeWithShift_zero_eq {s d : ℕ} {p : ℝ}
    (M : NativeMultidegreeNilcharacter (mixedCorrelationDegree s) p) :
    M.mixedCubeWithShift (d := d) 0 = mixedCubeObservable M.eval := by
  funext a x
  have hzero : (![0, 0] : Fin 2 → ℤ) = 0 := by ext i; fin_cases i <;> rfl
  simp only [NativeMultidegreeNilcharacter.mixedCubeWithShift, mixedCubeObservable,
    Pi.zero_apply, hzero, add_zero]

theorem NativeIntegerVectorEquivalence.exists_mixed_cube_budget (d : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {I J : Type*} [Fintype I] [Fintype J] {s : ℕ} {p : ℝ}
      {f : I → (Fin 2 → ℤ) → ℂ} {g : J → (Fin 2 → ℤ) → ℂ},
      0 ≤ p → NativeIntegerVectorEquivalence s p f g →
      NativeIntegerVectorEquivalence s ((p + C) ^ C)
        (mixedCubeObservable (d := d) f) (mixedCubeObservable (d := d) g) := by
  obtain ⟨C, hC, hprod⟩ := NativeIntegerVectorEquivalence.exists_finite_product_budget (Fin d → Bool)
  refine ⟨C, hC, ?_⟩
  intro I J _ _ s p f g hp E
  have H (ω : Fin d → Bool) : NativeIntegerVectorEquivalence s p
      (fun i x => f i (mixedCubeInput ω x)) (fun j x => g j (mixedCubeInput ω x)) :=
    E.linearPullbackHom (mixedCubeInputHom ω)
  exact hprod _ _ hp E.left_dimension E.right_dimension
    (fun ω => (H ω).conjugationPower (booleanWeight ω))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem mixedCubeObservable_norm_le_one {J : Type*} {d : ℕ}
    (f : J → (Fin 2 → ℤ) → ℂ) (hf : ∀ j x, ‖f j x‖ ≤ 1)
    (a : (Fin d → Bool) → J) (x : Fin (d + 2) → ℤ) : ‖mixedCubeObservable f a x‖ ≤ 1 := by
  unfold mixedCubeObservable
  rw [norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro ω _
  rw [conjugationPower_norm]
  exact hf _ _

theorem conjugationPower_next_self (n : ℕ) (z : ℂ) :
    conjugationPower (n + 1) (conjugationPower n z) = star z := by
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hn with hn | hn <;> simp [conjugationPower_eq_if_mod, Nat.add_mod, hn]

theorem norm_expect_conjugationPower {X : Type*} (S : Finset X) (n : ℕ) (f : X → ℂ) :
    ‖𝔼 x ∈ S, conjugationPower n (f x)‖ = ‖𝔼 x ∈ S, f x‖ := by
  by_cases hn : n % 2 = 0
  · simp only [conjugationPower_eq_if_mod, hn, ite_true]
  · simp only [conjugationPower_eq_if_mod, hn, ite_false]
    have hs : (𝔼 x ∈ S, star (f x)) = star (𝔼 x ∈ S, f x) := by
      simp [Finset.expect_eq_sum_div_card]
    rw [hs, norm_star]

theorem cubeProduct_swap_head {G : Type*} [AddCommGroup G]
    (f : G → ℂ) (h k : G) (hs : List G) (x : G) :
    cubeProduct f (h :: k :: hs) x = cubeProduct f (k :: h :: hs) x := by
  simp only [cubeProduct_cons_eq_derivative, multiplicativeDerivative_comm f h k]

theorem cubeProduct_comp_addHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (f : H → ℂ) (hs : List G) (x : G) :
    cubeProduct (fun y => f (φ y)) hs x = cubeProduct f (hs.map φ) (φ x) := by
  induction hs generalizing x with
  | nil => simp only [cubeProduct_nil, List.map_nil]
  | cons h hs ih => simp only [List.map_cons, cubeProduct_cons, ih, map_add]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedFixedKernelReplacement
noncomputable section
namespace OAI

section

namespace Erdos3

theorem coefficientFiberControl_change_decidableEq {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] {d₁ d₂ : DecidableEq J}
    {A : Matrix I J ℤ} {s : I ↪ J} {S : J → ℝ} {H L C U M : ℝ} {h : ℕ}
    (hc : @CoefficientFiberControl I J _ _ _ d₁ A s S H L h C U M) :
    @CoefficientFiberControl I J _ _ _ d₂ A s S H L h C U M := by
  have hd : d₁ = d₂ := Subsingleton.elim _ _
  cases hd
  exact hc

def layerKernelIndexBound (m B : ℕ) : ℕ := B^(m*2^(m+1))

theorem layerKernelIndexBound_row {m B : ℕ} {α O : Type*} [Fintype α] [Fintype O]
    (hB : 0 < B) (hq : Fintype.card α ≤ m+1) (rows : O → Finset α)
    (hinj : Function.Injective rows) (j : Fin m) :
    (B^(j.val+1))^Fintype.card O ≤ layerKernelIndexBound m B := by
  have hc : Fintype.card O ≤ 2^(m+1) := by
    have hr : Fintype.card O ≤ 2^Fintype.card α := by
      simpa only [Fintype.card_finset] using Fintype.card_le_of_injective rows hinj
    exact hr.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hq)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hB (Nat.mul_le_mul (Nat.succ_le_of_lt j.isLt) hc)

theorem layerKernelIndexBound_le_exp (m : ℕ) {B : ℕ} {p : ℝ}
    (hB : (B : ℝ) ≤ Real.exp p) :
    (layerKernelIndexBound m B : ℝ) ≤ Real.exp ((m*2^(m+1) : ℕ)*p) := by
  unfold layerKernelIndexBound
  rw [Nat.cast_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB _

noncomputable def fixedKernelInverseBound {α G O : Type*}
    [Fintype α] [DecidableEq α] [Fintype G] [DecidableEq G] [Fintype O] [DecidableEq O]
    {L : ℕ} (hL : 0 < L) (x : G → IntegerScalarCubeBox α L) (degree : ℕ)
    (rows : O → Finset α) (s : O ↪ BoundedIntegerExponent G degree)
    (hA : ((scalarKernelIntegerJet x degree rows).submatrix id s).det ≠ 0) (κ : ℝ) : Prop :=
  ‖(scalarKernelFixedPivot hL x degree rows s hA).symm.toContinuousLinearMap‖ ≤
    kernelJetInverseAllowance (Fintype.card α) (Fintype.card G) (Fintype.card O) degree κ

namespace VectorPolynomial

open scoped Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))

theorem allocatedPartitionedInput_bound
    (u : PrincipalAxisTuples (α := α) grid sides)
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) :
    ∀ k a, |((Sum.elim
      (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
      (principalTupleIntegers v) (input k a) : ℤ) : ℝ) / layerSamplerBox B U basis S k| ≤ 1 := by
  exact mappedPrincipal_normalized_bound
    (fun a : {a // ¬grid a} => B a.val) (fun a => layerSamplerDegree I n a.val)
    (principalAxisLength (fun a => ¬grid a) sides)
    (fun d => allocatedPrincipalSides_pos B U basis S ⟨d.1.val, d.2⟩) input
    (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
    (Sum.elim (fun ga : G × Option α => ((x ga.1 ga.2 : ℤ) : ℝ)/S.value)
      (principalTupleNormalized (principalAxisLength grid sides) u))
    (allocatedPartitionedInput_frozen_bound B U basis S x u) (layerSamplerBox B U basis S) v
    (allocatedPartitionedInput_normalized B U basis S x u v)

variable [DecidableEq G]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

theorem allocatedGoodKernel_controls {κ : ℝ} {M : ℕ}
    (selection : α ↪ G) (hκ : 0 < κ) (hx : GoodScalarKernelTuple selection κ M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1) :
    ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) κ) ∧
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) j (i : Fin (n j)),
      CoefficientFiberControl
        (Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) (rows j))
          (allocatedNonkernelJetMatrix B U basis S x u rows j v))
        ((s j).trans Function.Embedding.inl)
        (Sum.elim (kernelJetCoefficientScale G (j.val+1) S.value (basisAxisScale (basis j) i))
          (fun d => (basisAxisScale (basis j) i : ℝ) /
            monomialScale (layerSamplerBox B U basis S) (allocatedNonkernelExponent B j d)))
        (basisAxisScale (basis j) i) S.value (j.val+1)
        (kernelJetEntryAllowance (Fintype.card α) (j.val+1))
        (kernelJetInverseAllowance (Fintype.card α) (Fintype.card G) (Fintype.card (O j)) (j.val+1) κ)
        (layerKernelIndexBound m M) := by
  have hM : 0 < M := by
    obtain ⟨a, ha, haM, _⟩ := hx.2
    exact ha.trans_le haM
  obtain ⟨s, hA, hi⟩ := goodKernel_fixed_pivots
    S.positive selection hκ x hx (fun j : Fin m => j.val+1) rows hinj hrows
  refine ⟨s, hA, hi, ?_⟩
  intro u v j i
  have hH : (0 : ℝ) < basisAxisScale (basis j) i := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  have hcontrol := fixedKernel_mapped_control S.positive selection x hx (j.val+1) (rows j)
    (hinj j) (hrows j) (s j) (hA j) (hi j) hH (allocatedNonkernelExponent B j) input
    (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
    (principalTupleIntegers v) (layerSamplerBox B U basis S)
    (fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S k))
    (layerSamplerBox_le B U basis S) (allocatedNonkernelExponent_degree B j)
    (allocatedPartitionedInput_bound B U basis S x u v)
    (show (((M^(j.val+1))^Fintype.card (O j) : ℕ) : ℝ) ≤ layerKernelIndexBound m M by
      exact_mod_cast layerKernelIndexBound_row hM hq (rows j) (hinj j) j)
  exact coefficientFiberControl_change_decidableEq hcontrol

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))

variable [DecidableEq G]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

theorem allocatedFixedKernel_controls {κ : ℝ} {M : ℕ}
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection κ M x)
    (hq : Fintype.card α ≤ m+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) κ) :
    ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) j (i : Fin (n j)),
      CoefficientFiberControl
        (Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) (rows j))
          (allocatedNonkernelJetMatrix B U basis S x u rows j v))
        ((s j).trans Function.Embedding.inl)
        (Sum.elim (kernelJetCoefficientScale G (j.val+1) S.value (basisAxisScale (basis j) i))
          (fun d => (basisAxisScale (basis j) i : ℝ) /
            monomialScale (layerSamplerBox B U basis S) (allocatedNonkernelExponent B j d)))
        (basisAxisScale (basis j) i) S.value (j.val+1)
        (kernelJetEntryAllowance (Fintype.card α) (j.val+1))
        (kernelJetInverseAllowance (Fintype.card α) (Fintype.card G) (Fintype.card (O j)) (j.val+1) κ)
        (layerKernelIndexBound m M) := by
  have hM : 0 < M := by
    obtain ⟨a, ha, haM, _⟩ := hx.2
    exact ha.trans_le haM
  intro u v j i
  have hH : (0 : ℝ) < basisAxisScale (basis j) i := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  have hcontrol := fixedKernel_mapped_control S.positive selection x hx (j.val+1) (rows j)
    (hinj j) (hrows j) (s j) (hA j) (hi j) hH (allocatedNonkernelExponent B j) input
    (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
    (principalTupleIntegers v) (layerSamplerBox B U basis S)
    (fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S k))
    (layerSamplerBox_le B U basis S) (allocatedNonkernelExponent_degree B j)
    (allocatedPartitionedInput_bound B U basis S x u v)
    (show (((M^(j.val+1))^Fintype.card (O j) : ℕ) : ℝ) ≤ layerKernelIndexBound m M by
      exact_mod_cast layerKernelIndexBound_row hM hq (rows j) (hinj j) j)
  exact coefficientFiberControl_change_decidableEq hcontrol

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem layerKernelIndexBound_row_withCutoff (d : ℕ)
    {m B : ℕ} {α O : Type*} [Fintype α] [Fintype O]
    (hB : 0 < B) (hq : Fintype.card α ≤ d + 1) (rows : O → Finset α)
    (hinj : Function.Injective rows) (j : Fin m) :
    (B ^ (j.val + 1)) ^ Fintype.card O ≤ layerKernelIndexBound (max m d) B := by
  let j' : Fin (max m d) := ⟨j.val, j.isLt.trans_le (le_max_left m d)⟩
  exact layerKernelIndexBound_row hB
    (hq.trans (Nat.succ_le_succ (le_max_right m d))) rows hinj j'

namespace VectorPolynomial

open scoped Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable [DecidableEq G]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val + 1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))

theorem allocatedGoodKernel_controls_withCutoff (d : ℕ) {κ : ℝ} {M : ℕ}
    (selection : α ↪ G) (hκ : 0 < κ) (hx : GoodScalarKernelTuple selection κ M x)
    (hq : Fintype.card α ≤ d + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val + 1) :
    ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val + 1))
      (hA : ∀ j, ((scalarKernelIntegerJet x (j.val + 1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val + 1) (rows j) (s j) (hA j) κ) ∧
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) j (i : Fin (n j)),
      CoefficientFiberControl
        (Matrix.fromCols (scalarKernelIntegerJet x (j.val + 1) (rows j))
          (allocatedNonkernelJetMatrix B U basis S x u rows j v))
        ((s j).trans Function.Embedding.inl)
        (Sum.elim (kernelJetCoefficientScale G (j.val + 1) S.value (basisAxisScale (basis j) i))
          (fun e => (basisAxisScale (basis j) i : ℝ) /
            monomialScale (layerSamplerBox B U basis S) (allocatedNonkernelExponent B j e)))
        (basisAxisScale (basis j) i) S.value (j.val + 1)
        (kernelJetEntryAllowance (Fintype.card α) (j.val + 1))
        (kernelJetInverseAllowance (Fintype.card α) (Fintype.card G) (Fintype.card (O j))
          (j.val + 1) κ)
        (layerKernelIndexBound (max m d) M) := by
  have hM : 0 < M := by
    obtain ⟨a, ha, haM, _⟩ := hx.2
    exact ha.trans_le haM
  obtain ⟨s, hA, hi⟩ := goodKernel_fixed_pivots
    S.positive selection hκ x hx (fun j : Fin m => j.val + 1) rows hinj hrows
  refine ⟨s, hA, hi, ?_⟩
  intro u v j i
  have hH : (0 : ℝ) < basisAxisScale (basis j) i := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  have hcontrol := fixedKernel_mapped_control S.positive selection x hx (j.val + 1) (rows j)
    (hinj j) (hrows j) (s j) (hA j) (hi j) hH (allocatedNonkernelExponent B j) input
    (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
    (principalTupleIntegers v) (layerSamplerBox B U basis S)
    (fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S k))
    (layerSamplerBox_le B U basis S) (allocatedNonkernelExponent_degree B j)
    (allocatedPartitionedInput_bound B U basis S x u v)
    (show (((M ^ (j.val + 1)) ^ Fintype.card (O j) : ℕ) : ℝ) ≤
        layerKernelIndexBound (max m d) M by
      exact_mod_cast layerKernelIndexBound_row_withCutoff d hM hq (rows j) (hinj j) j)
  exact coefficientFiberControl_change_decidableEq hcontrol

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable {O : Fin m → Type*} [∀ j, Fintype (O j)]
variable (rows : ∀ j, O j → Finset α)

theorem allocatedIntegerKernelMask_bound {M : ℕ} {κ : ℝ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection κ M x)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val + 1)
    (j : Fin m) (modulus : ℕ)
    (residue : Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (z : O j → ℤ) :
    0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus residue z ∧
      allocatedIntegerKernelMask B U basis S x rows j modulus residue z ≤ layerKernelIndexBound m M := by
  unfold allocatedIntegerKernelMask coefficientResidueMultiplier
  refine ⟨coefficientImageMultiplier_nonneg _ _, (coefficientImageMultiplier_le_index _ _).trans ?_⟩
  have hi := scalarKernelJet_extended_index selection x hx (j.val + 1) (rows j)
    (hinj j) (hrows j) (liftResidueMatrix residue)
  exact_mod_cast hi.trans (layerKernelIndexBound_row hM hq (rows j) (hinj j) j)

theorem allocatedIntegerKernelMask_le_exp {M : ℕ} {κ p : ℝ} (hM : 0 < M)
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection κ M x)
    (hq : Fintype.card α ≤ m + 1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val + 1) (hMp : (M : ℝ) ≤ Real.exp p)
    (j : Fin m) (modulus : ℕ)
    (residue : Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))
    (z : O j → ℤ) :
    allocatedIntegerKernelMask B U basis S x rows j modulus residue z ≤
      Real.exp ((m * 2 ^ (m + 1) : ℕ) * p) :=
  (allocatedIntegerKernelMask_bound B U basis S x rows hM selection hx hq hinj hrows j modulus residue z).2.trans
    (layerKernelIndexBound_le_exp m hMp)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Matrix

noncomputable def allocatedKernelLog (G α : Type*) [Fintype G] [Fintype α]
    {m : ℕ} (O : Fin m → Type*) [∀ j, Fintype (O j)] (P : ℝ) : ℝ :=
  P + (m*2^(m+1) : ℕ)*P + (Fintype.card α : ℝ)*(m+1) +
    ∑ j, kernelInverseLog (Fintype.card α) (Fintype.card G) (Fintype.card (O j)) (j.val+1) P

theorem allocatedKernelLog_bounds (G α : Type*) [Fintype G] [Fintype α]
    {m : ℕ} (O : Fin m → Type*) [∀ j, Fintype (O j)] {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ allocatedKernelLog G α O P ∧ P ≤ allocatedKernelLog G α O P ∧
    (m*2^(m+1) : ℕ)*P ≤ allocatedKernelLog G α O P ∧
    (Fintype.card α : ℝ)*(m+1) ≤ allocatedKernelLog G α O P ∧
    ∀ j, kernelInverseLog (Fintype.card α) (Fintype.card G) (Fintype.card (O j)) (j.val+1) P ≤
      allocatedKernelLog G α O P := by
  have hi (j : Fin m) : 0 ≤ kernelInverseLog
      (Fintype.card α) (Fintype.card G) (Fintype.card (O j)) (j.val+1) P := by
    unfold kernelInverseLog
    positivity
  have hs := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hi j)
  have hidx : 0 ≤ (m*2^(m+1) : ℕ)*(P : ℝ) := by positivity
  have hentry : 0 ≤ (Fintype.card α : ℝ)*(m+1) := by positivity
  unfold allocatedKernelLog
  refine ⟨by positivity, by linarith, by linarith, by linarith, ?_⟩
  intro j
  have hj := Finset.single_le_sum (fun k _ => hi k) (Finset.mem_univ j)
  linarith

theorem allocatedKernelLog_allowances (G α : Type*) [Fintype G] [Fintype α]
    {m : ℕ} (O : Fin m → Type*) [∀ j, Fintype (O j)] {P : ℝ} {M : ℕ}
    (hP : 0 ≤ P) (hM : 0 < M) (hMP : (M : ℝ) ≤ Real.exp P) :
    (layerKernelIndexBound m M : ℝ) ≤ Real.exp (allocatedKernelLog G α O P) ∧
    ∀ j, kernelJetEntryAllowance (Fintype.card α) (j.val+1) ≤ Real.exp (allocatedKernelLog G α O P) ∧
      kernelJetInverseAllowance (Fintype.card α) (Fintype.card G) (Fintype.card (O j)) (j.val+1)
        (1/(M : ℝ)) ≤ Real.exp (allocatedKernelLog G α O P) := by
  have hb := allocatedKernelLog_bounds G α O hP
  refine ⟨(layerKernelIndexBound_le_exp m hMP).trans (Real.exp_le_exp.mpr hb.2.2.1), ?_⟩
  intro j
  constructor
  · apply (kernelJetEntryAllowance_le_exp (Fintype.card α) (j.val+1)).trans
    apply Real.exp_le_exp.mpr
    apply le_trans _ hb.2.2.2.1
    gcongr
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  · have hκ : 0 < 1/(M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
    have hv := kernelJetInverseAllowance_le_exp (Fintype.card α) (Fintype.card G)
      (Fintype.card (O j)) (j.val+1) hκ hP (by simpa only [one_div, inv_inv] using hMP)
    exact hv.trans (Real.exp_le_exp.mpr (hb.2.2.2.2 j))

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

noncomputable def allocatedKernelReplacementLog (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] (P e : ℝ) : ℝ :=
  ∑ j, coefficientFrontLog (Fintype.card (O j))
    (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))
    (allocatedKernelLog G α O P) (4*(P+8)) e

theorem allocatedKernelReplacementLog_front_le (α : Type*) [Fintype α]
    (O : Fin m → Type*) [∀ j, Fintype (O j)] {P e : ℝ} (hP : 0 ≤ P) (he : 0 ≤ e) (j : Fin m) :
    coefficientFrontLog (Fintype.card (O j))
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)))
      (allocatedKernelLog G α O P) (4*(P+8)) e ≤ allocatedKernelReplacementLog (G := G) B α O P e := by
  apply Finset.single_le_sum _ (Finset.mem_univ j)
  intro k _
  exact coefficientFrontLog_nonneg _ _ (allocatedKernelLog_bounds G α O hP).1 (by positivity) he

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedGoodKernel_replacement {M : ℕ} (hM : 0 < M)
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
    ∃ (modulus : ℕ) (_hm : 0 < modulus), modulus ≤ M^(m+1) ∧
      (∀ root : G → ℤ, integerScalarLattice (Unit ⊕ α) (modulus : ℤ) ≤
        pivotFullImage (selectedSpatialPivot root (scalarCubeDifferenceMatrix x) selection)
          (selectedSpatialFreeColumns root (scalarCubeDifferenceMatrix x) selection)) ∧
      (∀ j, integerScalarLattice (O j) (modulus : ℤ) ≤
        (scalarKernelIntegerJet x (j.val+1) (rows j)).mulVecLin.range) ∧
      ∃ (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
        (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0),
      (∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) ∧
      ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (p : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
      (∀ v, p.weight v ≠ 0 → ∀ j,
        integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j) →
      ∀ j i (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i),
      (∀ z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
        allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ layerKernelIndexBound m M) ∧
      ∀ v, p.weight v ≠ 0 → ∀ z,
        |(basisAxisScale (basis j) i : ℝ)^Fintype.card (O j) *
            (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j) henormous z).toReal -
          allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z *
            allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j)
              (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
              (fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ))| ≤ ε := by
  have hκ : 0 < 1/(M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  obtain ⟨modulus, hm, hmB, hspatial, hperiod⟩ := goodKernel_common_period selection x hx (m+1)
    (Nat.succ_le_succ (Nat.zero_le m)) (fun j : Fin m => j.val+1)
    (fun j => (Nat.succ_le_of_lt j.isLt).trans (Nat.le_succ _)) rows hinj hrows
  obtain ⟨s, hA, hi, hcontrol⟩ := allocatedGoodKernel_controls B U basis S x rows selection hκ hx hq hinj hrows
  refine ⟨modulus, hm, hmB, hspatial, hperiod, s, hA, hi, ?_⟩
  intro u p residue hr j i henormous
  have hb := allocatedKernelLog_bounds G α O hP
  have ha := allocatedKernelLog_allowances G α O hP hM hMP
  have ht : 0 ≤ 4*(P+8) := by positivity
  have hf := (Real.exp_le_exp.mpr (allocatedKernelReplacementLog_front_le (G := G) B α O hP he j)).trans hlarge
  exact allocatedIntegerKernel_residue_family B U basis hR hσ S x u rows j i (s j) (hA j) (hσ1 j)
    henormous p modulus (residue j) (hperiod j) (fun v hv => hr v hv j)
    (kernelJetEntryAllowance_pos _ _).le (kernelJetInverseAllowance_nonneg _ _ _ _ hκ)
    (Nat.cast_nonneg _) (fun v _ => hcontrol u v j i)
    hb.1 ht hε ha.1 (ha.2 j).2 (ha.2 j).1 ((hRP j).trans (Real.exp_le_exp.mpr hb.2.1))
    (allocatedUnitProfileWidth_inverse_exp _ hP (hR j) (hσ j) (hRi j) (hσi j) (hcount j))
    (allocatedInteger_replacementScale_le B U basis S j i (rows j) (hinj j) hq (s j)
      hb.1 ht he hε hεe hf henormous)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "input" => partitionedPrincipalInput grid (fun g a => (g, a))

variable [DecidableEq G]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

theorem allocatedFixedKernel_controls_withCutoff (d : ℕ) {κ : ℝ} {M : ℕ}
    (selection : α ↪ G) (hx : GoodScalarKernelTuple selection κ M x)
    (hq : Fintype.card α ≤ d+1) (hinj : ∀ j, Function.Injective (rows j))
    (hrows : ∀ j o, (rows j o).card ≤ j.val+1)
    (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
    (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) κ) :
    ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) j (i : Fin (n j)),
      CoefficientFiberControl
        (Matrix.fromCols (scalarKernelIntegerJet x (j.val+1) (rows j))
          (allocatedNonkernelJetMatrix B U basis S x u rows j v))
        ((s j).trans Function.Embedding.inl)
        (Sum.elim (kernelJetCoefficientScale G (j.val+1) S.value (basisAxisScale (basis j) i))
          (fun e => (basisAxisScale (basis j) i : ℝ) /
            monomialScale (layerSamplerBox B U basis S) (allocatedNonkernelExponent B j e)))
        (basisAxisScale (basis j) i) S.value (j.val+1)
        (kernelJetEntryAllowance (Fintype.card α) (j.val+1))
        (kernelJetInverseAllowance (Fintype.card α) (Fintype.card G) (Fintype.card (O j)) (j.val+1) κ)
        (layerKernelIndexBound (max m d) M) := by
  have hM : 0 < M := by
    obtain ⟨a, ha, haM, _⟩ := hx.2
    exact ha.trans_le haM
  intro u v j i
  have hH : (0 : ℝ) < basisAxisScale (basis j) i := Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)
  have hcontrol := fixedKernel_mapped_control S.positive selection x hx (j.val+1) (rows j)
    (hinj j) (hrows j) (s j) (hA j) (hi j) hH (allocatedNonkernelExponent B j) input
    (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
    (principalTupleIntegers v) (layerSamplerBox B U basis S)
    (fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U basis S k))
    (layerSamplerBox_le B U basis S) (allocatedNonkernelExponent_degree B j)
    (allocatedPartitionedInput_bound B U basis S x u v)
    (show (((M^(j.val+1))^Fintype.card (O j) : ℕ) : ℝ) ≤ layerKernelIndexBound (max m d) M by
      exact_mod_cast layerKernelIndexBound_row_withCutoff d hM hq (rows j) (hinj j) j)
  exact coefficientFiberControl_change_decidableEq hcontrol

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Matrix

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α] (x : G → IntegerScalarCubeBox α S.value)
variable [DecidableEq G] [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable [∀ j : Fin m, DecidableEq (BoundedIntegerExponent G (j.val+1))]
variable [∀ j : Fin m, DecidableEq (AllocatedNonkernelCoefficient (G := G) B j)]
variable (rows : ∀ j, O j → Finset α)

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S

theorem allocatedFixedKernel_replacement {M : ℕ} (hM : 0 < M)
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
    (hi : ∀ j : Fin m, fixedKernelInverseBound S.positive x (j.val+1) (rows j) (s j) (hA j) (1/(M : ℝ))) :
    ∀ (u : PrincipalAxisTuples (α := α) grid sides)
        (p : FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides))
        (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)),
      (∀ v, p.weight v ≠ 0 → ∀ j,
        integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus = residue j) →
      ∀ j i (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i),
      (∀ z, 0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
        allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ layerKernelIndexBound m M) ∧
      ∀ v, p.weight v ≠ 0 → ∀ z,
        |(basisAxisScale (basis j) i : ℝ)^Fintype.card (O j) *
            (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j) henormous z).toReal -
          allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z *
            allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j)
              (principalTupleNormalized (principalAxisLength (fun a => ¬grid a) sides) v)
              (fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ))| ≤ ε := by
  have hκ : 0 < 1/(M : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hM)
  have hcontrol := allocatedFixedKernel_controls B U basis S x rows selection hx hq hinj hrows s hA hi
  intro u p residue hr j i henormous
  have hb := allocatedKernelLog_bounds G α O hP
  have ha := allocatedKernelLog_allowances G α O hP hM hMP
  have ht : 0 ≤ 4*(P+8) := by positivity
  have hf := (Real.exp_le_exp.mpr (allocatedKernelReplacementLog_front_le (G := G) B α O hP he j)).trans hlarge
  exact allocatedIntegerKernel_residue_family B U basis hR hσ S x u rows j i (s j) (hA j) (hσ1 j)
    henormous p modulus (residue j) (hperiod j) (fun v hv => hr v hv j)
    (kernelJetEntryAllowance_pos _ _).le (kernelJetInverseAllowance_nonneg _ _ _ _ hκ)
    (Nat.cast_nonneg _) (fun v _ => hcontrol u v j i)
    hb.1 ht hε ha.1 (ha.2 j).2 (ha.2 j).1 ((hRP j).trans (Real.exp_le_exp.mpr hb.2.1))
    (allocatedUnitProfileWidth_inverse_exp _ hP (hR j) (hσ j) (hRi j) (hσi j) (hcount j))
    (allocatedInteger_replacementScale_le B U basis S j i (rows j) (hinj j) hq (s j)
      hb.1 ht he hε hεe hf henormous)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedRefinedLongJetComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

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

noncomputable def allocatedLongJetOutputScale : {a // ¬grid a} → ℝ
  | ⟨⟨_, .inl _⟩, _⟩ => 1
  | ⟨⟨j, .inr i⟩, _⟩ => (basisAxisScale (basis j) i : ℝ)^Fintype.card (O j)

omit [∀ j, DecidableEq (O j)] in
theorem allocatedLongJetOutputScale_pos (a : {a // ¬grid a}) :
    0 < allocatedLongJetOutputScale B U basis S (O := O) a := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i => exact zero_lt_one
  | inr i => exact pow_pos (Nat.cast_pos.mpr (basisAxisScale_pos (basis j) i)) _

noncomputable def allocatedLongJetTarget
    (y : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℝ) :
    ∀ a : {a // ¬grid a}, CoefficientJetAxisRow O a.val → ℝ
  | ⟨⟨j, .inl i⟩, _⟩ => allocatedContinuousKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y
  | ⟨⟨j, .inr i⟩, _⟩ => fun z => allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j) y
      (fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ))

noncomputable def allocatedLongJetMask (modulus : ℕ)
    (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus)) :
    ∀ a : {a // ¬grid a}, CoefficientJetAxisRow O a.val → ℝ
  | ⟨⟨_, .inl _⟩, _⟩ => fun _ => 1
  | ⟨⟨j, .inr _⟩, _⟩ => allocatedIntegerKernelMask B U basis S x rows j modulus (residue j)

include hR hσ in
theorem allocatedLongJetTarget_row_bounds (hσ1 : ∀ j, σ j ≤ 1) (a : {a // ¬grid a}) :
    ∃ C K : ℝ≥0, ∀ z : CoefficientJetAxisRow O a.val,
      (∀ y, |allocatedLongJetTarget B U basis S x u rows s hA y a z| ≤ C) ∧
      LipschitzOnWith K (fun y => allocatedLongJetTarget B U basis S x u rows s hA y a z)
        (Metric.closedBall 0 1) := by
  rcases a with ⟨⟨j, a⟩, ha⟩
  cases a with
  | inl i =>
    exact ⟨_, _, fun z => allocatedContinuousKernelDensity_bounds B U basis hR hσ S j i x u
      (rows j) (s j) (hA j) (hσ1 j) z⟩
  | inr i =>
    exact ⟨_, _, fun z => allocatedIntegerKernelDensity_bounds B U basis hR hσ S j i x u
      (rows j) (s j) (hA j) (hσ1 j) (fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ))⟩

include hR hσ in
theorem allocatedLongJetTarget_uniform_bounds (hσ1 : ∀ j, σ j ≤ 1) :
    ∃ C K : ℝ≥0, 1 ≤ C ∧
      (∀ y a z, |allocatedLongJetTarget B U basis S x u rows s hA y a z| ≤ C) ∧
      (∀ a z, LipschitzOnWith K
        (fun y => allocatedLongJetTarget B U basis S x u rows s hA y a z) (Metric.closedBall 0 1)) := by
  classical
  choose C K h using allocatedLongJetTarget_row_bounds B U basis hR hσ S x u rows s hA hσ1
  have hC (a) : C a ≤ 1 + ∑ a, C a :=
    (Finset.single_le_sum (fun b _ => show 0 ≤ C b from zero_le) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hK (a) : K a ≤ ∑ a, K a :=
    Finset.single_le_sum (fun b _ => show 0 ≤ K b from zero_le) (Finset.mem_univ a)
  refine ⟨1 + ∑ a, C a, ∑ a, K a, le_add_of_nonneg_right (by positivity), ?_, ?_⟩
  · intro y a z
    exact ((h a z).1 y).trans (by exact_mod_cast hC a)
  · intro a z
    exact (h a z).2.weaken (hK a)

theorem allocatedLongJet_scaled_density
    (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hσ1 : ∀ j, σ j ≤ 1) (z : AllocatedLongJetRows B U basis S O) :
    (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) *
      allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z =
    ∏ a, allocatedLongJetOutputScale B U basis S (O := O) a *
      allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a (z a) := by
  simp only [allocatedLongJetDensity, Finset.prod_mul_distrib]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (modulus : ℕ) (hmodulus : 0 < modulus)
variable (r : PrincipalTupleIndex
  (fun a : {a // ¬allocatedGridAxis (I := I) U basis S.value a} => B a.val)
  (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus)
variable (hsize : ∀ d, (Fintype.card α+1)*modulus ≤
  principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
    (allocatedPrincipalSides B U basis S) d)

noncomputable def allocatedLongResidueWeights :
    FiniteProbabilityWeights (PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides) := by
  exact principalResidueWeights (fun a : {a // ¬grid a} => B a.val)
    (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val) lengths
    (fun d => allocatedPrincipalSides_pos B U basis S ⟨d.1.val, d.2⟩)
    modulus hmodulus r hsize

variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod modulus))

local notation "weights" => allocatedLongResidueWeights B U basis S modulus hmodulus r hsize

omit [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)] in
theorem allocatedLongResidueWeights_matrix
    (ref : PrincipalAxisParameter (B := B) (h := layerSamplerDegree I n) (α := α) (fun a => ¬grid a) → ℤ)
    (href : integerResidueMap _ modulus ref = principalTupleResidues r)
    (j : Fin m) (v : PrincipalAxisTuples (α := α) (fun a => ¬grid a) sides)
    (hv : (weights).weight v ≠ 0) :
    integerResidueMatrix (allocatedNonkernelJetMatrix B U basis S x u rows j v) modulus =
      integerResidueMatrix (integerMappedJetMatrix (allocatedNonkernelExponent B j)
        (partitionedPrincipalInput grid (fun g a => (g, a)))
        (Sum.elim (fun ga : G × Option α => (x ga.1 ga.2 : ℤ)) (principalTupleIntegers u))
        (rows j) ref) modulus :=
  principalResidueWeights_matrix (fun a : {a // ¬grid a} => B a.val)
    (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val) lengths
    (fun d => allocatedPrincipalSides_pos B U basis S ⟨d.1.val, d.2⟩)
    modulus hmodulus r hsize _ _ _ _ ref href v hv

theorem allocatedLongJet_principal_comparison
    (hsmall : ∀ d, scalarCubeGridBoundaryConstant α * ((modulus : ℝ)/lengths d) <
      volume.real (scalarCubeDomain α))
    (C K : ℝ≥0) (hC : 1 ≤ C) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hcap : ∀ y a z, |allocatedLongJetTarget B U basis S x u rows s hA y a z| ≤ C)
    (hLip : ∀ a z, LipschitzOnWith K
      (fun y => allocatedLongJetTarget B U basis S x u rows s hA y a z) (Metric.closedBall 0 1))
    (hmask : ∀ j i, S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i → ∀ z,
      0 ≤ allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ∧
        allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z ≤ M)
    (herror : ∀ v, (weights).weight v ≠ 0 → ∀ j i
      (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i) z,
      |(basisAxisScale (basis j) i : ℝ)^Fintype.card (O j) *
          (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j) henormous z).toReal -
        allocatedIntegerKernelMask B U basis S x rows j modulus (residue j) z *
          allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j)
            (principalTupleNormalized lengths v) (fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ))| ≤ ε)
    (z : AllocatedLongJetRows B U basis S O) :
    |(weights).mean (fun v => (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) *
        allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
      (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) *
        (∫ y, (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a))
          ∂jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))| ≤
      Fintype.card {a // ¬grid a} * ε * (1+M*C+ε)^Fintype.card {a // ¬grid a} +
        M^Fintype.card {a // ¬grid a} * jointTupleQuadratureError (α := α)
          (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
          (Fintype.card {a // ¬grid a}) C K lengths modulus := by
  have hm (a : {a // ¬grid a}) :
      0 ≤ allocatedLongJetMask B U basis S x rows modulus residue a (z a) ∧
        allocatedLongJetMask B U basis S x rows modulus residue a (z a) ≤ M := by
    rcases a with ⟨⟨j, a⟩, ha⟩
    cases a with
    | inl i => exact ⟨zero_le_one, hM⟩
    | inr i => exact hmask j i (Nat.lt_of_not_ge ha) _
  have he (v) (hv : (weights).weight v ≠ 0) (a : {a // ¬grid a}) :
      |allocatedLongJetOutputScale B U basis S (O := O) a *
          allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a (z a) -
        allocatedLongJetMask B U basis S x rows modulus residue a (z a) *
          allocatedLongJetTarget B U basis S x u rows s hA (principalTupleNormalized lengths v) a (z a)| ≤ ε := by
    rcases a with ⟨⟨j, a⟩, ha⟩
    cases a with
    | inl i => simpa only [allocatedLongJetOutputScale, allocatedLongJetFactor,
        allocatedLongJetMask, allocatedLongJetTarget, sub_self, abs_zero] using hε
    | inr i => exact herror v hv j i (Nat.lt_of_not_ge ha) _
  have hquad := sharedTupleProduct_riemann (fun a : {a // ¬grid a} => B a.val)
    (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val) lengths
    (fun d => allocatedPrincipalSides_pos B U basis S ⟨d.1.val, d.2⟩)
    modulus hmodulus r hsize hsmall
    (fun a y => allocatedLongJetTarget B U basis S x u rows s hA y a (z a)) C K hC
    (fun a => hLip a (z a)) (fun a y => hcap y a (z a))
  have hm0 : 0 ≤ ∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a) :=
    Finset.prod_nonneg (fun a _ => (hm a).1)
  have hmM : (∏ a, allocatedLongJetMask B U basis S x rows modulus residue a (z a)) ≤
      M^Fintype.card {a // ¬grid a} := by
    calc
      _ ≤ ∏ _a : {a // ¬grid a}, M := Finset.prod_le_prod₀ (fun a _ => (hm a).1) (fun a _ => (hm a).2)
      _ = _ := by simp
  apply finiteMean_masked_comparison_of_support weights _ _ hm0 hmM ((abs_nonneg _).trans hquad) _ hquad
  intro v hv
  rw [allocatedLongJet_scaled_density]
  exact masked_product_error _ _ _ C.coe_nonneg (zero_le_one.trans hM) hε
    (fun a => hcap _ a (z a)) (fun a => by rw [abs_of_nonneg (hm a).1]; exact (hm a).2) (he v hv)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Matrix NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {α : Type*} [Fintype α] [DecidableEq α]
variable [∀ j, DecidableEq (I j)] [∀ a, DecidableEq (B a)]

local notation "grid" => allocatedGridAxis (I := I) U basis (LayerSamplerScale.value S)
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "lengths" => principalAxisLength (fun a => ¬grid a) sides

variable (modulus : ℕ) (hmodulus : 0 < modulus)
variable (r : PrincipalTupleIndex
  (fun a : {a // ¬allocatedGridAxis (I := I) U basis S.value a} => B a.val)
  (fun a => layerSamplerDegree I n a.val) → Option α → ZMod modulus)
variable (hsize : ∀ d, (Fintype.card α+1)*modulus ≤
  principalAxisLength (fun a => ¬allocatedGridAxis (I := I) U basis S.value a)
    (allocatedPrincipalSides B U basis S) d)

variable (x : G → IntegerScalarCubeBox α S.value)
variable (u : PrincipalAxisTuples (α := α) (allocatedGridAxis (I := I) U basis S.value)
  (allocatedPrincipalSides B U basis S))
variable {O : Fin m → Type*} [∀ j, Fintype (O j)] [∀ j, DecidableEq (O j)]
variable (rows : ∀ j, O j → Finset α)
variable (s : ∀ j, O j ↪ BoundedIntegerExponent G (j.val+1))
variable (hA : ∀ j, ((scalarKernelIntegerJet x (j.val+1) (rows j)).submatrix id (s j)).det ≠ 0)
variable (hσ1 : ∀ j, σ j ≤ 1)
variable (kernelModulus : ℕ)
variable (residue : ∀ j, Matrix (O j) (AllocatedNonkernelCoefficient (G := G) B j) (ZMod kernelModulus))

local notation "weights" => allocatedLongResidueWeights B U basis S modulus hmodulus r hsize

theorem allocatedLongJet_refined_principal_comparison
    (hsmall : ∀ d, scalarCubeGridBoundaryConstant α * ((modulus : ℝ)/lengths d) <
      volume.real (scalarCubeDomain α))
    (C K : ℝ≥0) (hC : 1 ≤ C) {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hcap : ∀ y a z, |allocatedLongJetTarget B U basis S x u rows s hA y a z| ≤ C)
    (hLip : ∀ a z, LipschitzOnWith K
      (fun y => allocatedLongJetTarget B U basis S x u rows s hA y a z) (Metric.closedBall 0 1))
    (hmask : ∀ j i, S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i → ∀ z,
      0 ≤ allocatedIntegerKernelMask B U basis S x rows j kernelModulus (residue j) z ∧
        allocatedIntegerKernelMask B U basis S x rows j kernelModulus (residue j) z ≤ M)
    (herror : ∀ v, (weights).weight v ≠ 0 → ∀ j i
      (henormous : S.value^(layerTailDegree m+1) < basisAxisScale (basis j) i) z,
      |(basisAxisScale (basis j) i : ℝ)^Fintype.card (O j) *
          (allocatedIntegerKernelPMF B U basis hR hσ S x u v rows j i (hσ1 j) henormous z).toReal -
        allocatedIntegerKernelMask B U basis S x rows j kernelModulus (residue j) z *
          allocatedIntegerKernelDensity B U basis S j i x u (rows j) (s j) (hA j)
            (principalTupleNormalized lengths v) (fun o => (z o : ℝ)/(basisAxisScale (basis j) i : ℝ))| ≤ ε)
    (z : AllocatedLongJetRows B U basis S O) :
    |(weights).mean (fun v => (∏ a, allocatedLongJetOutputScale B U basis S (O := O) a) *
        allocatedLongJetDensity B U basis hR hσ S x u v rows s hA hσ1 z) -
      (∏ a, allocatedLongJetMask B U basis S x rows kernelModulus residue a (z a)) *
        (∫ y, (∏ a, allocatedLongJetTarget B U basis S x u rows s hA y a (z a))
          ∂jointBooleanSource (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val))| ≤
      Fintype.card {a // ¬grid a} * ε * (1+M*C+ε)^Fintype.card {a // ¬grid a} +
        M^Fintype.card {a // ¬grid a} * jointTupleQuadratureError (α := α)
          (fun a : {a // ¬grid a} => B a.val) (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val)
          (Fintype.card {a // ¬grid a}) C K lengths modulus := by
  have hm (a : {a // ¬grid a}) :
      0 ≤ allocatedLongJetMask B U basis S x rows kernelModulus residue a (z a) ∧
        allocatedLongJetMask B U basis S x rows kernelModulus residue a (z a) ≤ M := by
    rcases a with ⟨⟨j, a⟩, ha⟩
    cases a with
    | inl i => exact ⟨zero_le_one, hM⟩
    | inr i => exact hmask j i (Nat.lt_of_not_ge ha) _
  have he (v) (hv : (weights).weight v ≠ 0) (a : {a // ¬grid a}) :
      |allocatedLongJetOutputScale B U basis S (O := O) a *
          allocatedLongJetFactor B U basis hR hσ S x u v rows s hA hσ1 a (z a) -
        allocatedLongJetMask B U basis S x rows kernelModulus residue a (z a) *
          allocatedLongJetTarget B U basis S x u rows s hA (principalTupleNormalized lengths v) a (z a)| ≤ ε := by
    rcases a with ⟨⟨j, a⟩, ha⟩
    cases a with
    | inl i => simpa only [allocatedLongJetOutputScale, allocatedLongJetFactor,
        allocatedLongJetMask, allocatedLongJetTarget, sub_self, abs_zero] using hε
    | inr i => exact herror v hv j i (Nat.lt_of_not_ge ha) _
  have hquad := sharedTupleProduct_riemann (fun a : {a // ¬grid a} => B a.val)
    (fun a : {a // ¬grid a} => layerSamplerDegree I n a.val) lengths
    (fun d => allocatedPrincipalSides_pos B U basis S ⟨d.1.val, d.2⟩)
    modulus hmodulus r hsize hsmall
    (fun a y => allocatedLongJetTarget B U basis S x u rows s hA y a (z a)) C K hC
    (fun a => hLip a (z a)) (fun a y => hcap y a (z a))
  have hm0 : 0 ≤ ∏ a, allocatedLongJetMask B U basis S x rows kernelModulus residue a (z a) :=
    Finset.prod_nonneg (fun a _ => (hm a).1)
  have hmM : (∏ a, allocatedLongJetMask B U basis S x rows kernelModulus residue a (z a)) ≤
      M^Fintype.card {a // ¬grid a} := by
    calc
      _ ≤ ∏ _a : {a // ¬grid a}, M := Finset.prod_le_prod₀ (fun a _ => (hm a).1) (fun a _ => (hm a).2)
      _ = _ := by simp
  apply finiteMean_masked_comparison_of_support weights _ _ hm0 hmM ((abs_nonneg _).trans hquad) _ hquad
  intro v hv
  rw [allocatedLongJet_scaled_density]
  exact masked_product_error _ _ _ C.coe_nonneg (zero_le_one.trans hM) hε
    (fun a => hcap _ a (z a)) (fun a => by rw [abs_of_nonneg (hm a).1]; exact (hm a).2) (he v hv)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.RelativeSliceParameterCellLaw
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

namespace FiniteProbabilityWeights

theorem complexMean_finitePushforward_relativeSlice {U T : Type*} [Fintype U] [Fintype T]
    (p : FiniteProbabilityWeights U) (f : U → T) (g : T → ℂ) :
    (p.finitePushforward f).complexMean g = p.complexMean (fun u => g (f u)) := by
  simp only [complexMean, finitePushforward, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp [apply_ite, ite_mul]

theorem uniform_finitePushforward_complexMean {U T : Type*}
    [Fintype U] [Nonempty U] [Fintype T] (f : U → T) (g : T → ℂ) :
    ((uniform U).finitePushforward f).complexMean g = 𝔼 u, g (f u) := by
  rw [complexMean_finitePushforward_relativeSlice, uniform_complexMean]

theorem uniform_condition_complexMean {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (G : Finset Ω) (hG : 0 < (uniform Ω).mass G) (f : Ω → ℂ) :
    ((uniform Ω).condition G hG).complexMean f = 𝔼 x ∈ G, f x := by
  have hc : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hg : (G.card : ℂ) ≠ 0 := by
    have hgNat : G.card ≠ 0 := by
      intro hz
      rw [uniform_mass, hz, Nat.cast_zero, zero_div] at hG
      exact (lt_irrefl _ hG)
    exact_mod_cast hgNat
  have hm : (((uniform Ω).mass G : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  apply (mul_left_cancel₀ hm)
  rw [mass_mul_condition_complexMean, uniform_complexMean, uniform_mass,
    Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  have hsum : (∑ x, if x ∈ G then f x else 0) = ∑ x ∈ G, f x := by simp
  rw [hsum, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  field_simp

end FiniteProbabilityWeights

namespace BoxProgressionPartition

variable {I : Type*} [Fintype I] [DecidableEq I] {L : I → ℕ}
  [Nonempty (∀ i, Fin (L i))] (Q : ∀ i, FiniteProgressionPartition (L i))

theorem uniform_cell_mass_pos (c : ∀ i, (Q i).Label)
    (hlen : ∀ i, 0 < (Q i).length (c i)) :
    0 < (FiniteProbabilityWeights.uniform (∀ i, Fin (L i))).mass (partitionCell (cell Q) c) := by
  rw [FiniteProbabilityWeights.uniform_mass, card_cell]
  apply div_pos
  · exact_mod_cast Finset.prod_pos (fun i _ => hlen i)
  · exact Nat.cast_pos.mpr Fintype.card_pos

theorem uniform_condition_complexMean (c : ∀ i, (Q i).Label)
    (hc : 0 < (FiniteProbabilityWeights.uniform (∀ i, Fin (L i))).mass
      (partitionCell (cell Q) c)) (f : (∀ i, Fin (L i)) → ℂ) :
    ((FiniteProbabilityWeights.uniform (∀ i, Fin (L i))).condition
      (partitionCell (cell Q) c) hc).complexMean f =
      𝔼 u : (∀ i, Fin ((Q i).length (c i))), f (point Q c u) := by
  rw [FiniteProbabilityWeights.uniform_condition_complexMean, expect_cell_complex]

end BoxProgressionPartition

namespace ResidueBoxSlice

variable {X : Type*} [Fintype X] [DecidableEq X] {N : X → ℕ} {q : ℕ}

theorem fullSliceLaw_complexMean (S : ResidueBoxSlice N q) (hlen : ∀ i, 0 < S.length i)
    (f : integerBox N → ℂ) :
    (S.fullSliceLaw hlen).complexMean f = 𝔼 u, f (S.fullSlicePointInIntegerBox u) := by
  let : ∀ i, Nonempty (Fin (S.length i)) := fun i => ⟨⟨0, hlen i⟩⟩
  exact FiniteProbabilityWeights.uniform_finitePushforward_complexMean _ _

theorem fullSliceParameterCell_complexMean (S : ResidueBoxSlice N q)
    [Nonempty (∀ i, Fin (S.length i))]
    (Q : ∀ i, FiniteProgressionPartition (S.length i)) (c : ∀ i, (Q i).Label)
    (hc : 0 < (FiniteProbabilityWeights.uniform (∀ i, Fin (S.length i))).mass
      (partitionCell (BoxProgressionPartition.cell Q) c)) (f : integerBox N → ℂ) :
    ((FiniteProbabilityWeights.uniform (∀ i, Fin (S.length i))).condition
      (partitionCell (BoxProgressionPartition.cell Q) c) hc).complexMean
        (fun t => f (S.fullSlicePointInIntegerBox t)) =
      𝔼 u : (∀ i, Fin ((Q i).length (c i))),
        f (S.fullSlicePointInIntegerBox (BoxProgressionPartition.point Q c u)) :=
  BoxProgressionPartition.uniform_condition_complexMean Q c hc _

end ResidueBoxSlice
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.RelativeSliceAffineThreeFactorLaw
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {keep : X → Prop} [DecidablePred keep] {N : X → ℕ} {q : ℕ}

def fiberParameterLength
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q) (i : X) : ℕ :=
  if hi : keep i then S.length ⟨i, hi⟩ else 1

def fiberParameterStart
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (fixed : {x // ¬keep x} → ℤ) (i : X) : ℤ :=
  if hi : keep i then (S.start ⟨i, hi⟩ : ℤ) else fixed ⟨i, hi⟩

def fiberParameterStride (i : X) : ℕ := if keep i then q else 0

omit [Fintype X] [DecidableEq X] in
theorem fiberParameterLength_pos
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (i : X) : 0 < S.fiberParameterLength i := by
  unfold fiberParameterLength
  split
  · exact hlen _
  · exact Nat.zero_lt_one

omit [Fintype X] [DecidableEq X] in
theorem fiberParameterLength_of_keep
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (i : X) (hi : keep i) : S.fiberParameterLength i = S.length ⟨i, hi⟩ := by
  simp only [fiberParameterLength, dite_eq_left hi]

omit [Fintype X] [DecidableEq X] in
theorem fiberParameterLength_of_not_keep
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (i : X) (hi : ¬keep i) : S.fiberParameterLength i = 1 := by
  simp only [fiberParameterLength, dite_eq_right hi]

def fiberFullParameters
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (u : ∀ k, Fin (S.length k)) (i : X) : Fin (S.fiberParameterLength i) :=
  ⟨if hi : keep i then (u ⟨i, hi⟩).val else 0, by
    by_cases hi : keep i
    · simpa only [fiberParameterLength, dite_eq_left hi] using (u ⟨i, hi⟩).isLt
    · simp only [fiberParameterLength, dite_eq_right hi, Nat.zero_lt_one]⟩

def fiberKeptParameters
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (v : ∀ i, Fin (S.fiberParameterLength i)) (k : {x // keep x}) : Fin (S.length k) :=
  ⟨(v k.val).val, by
    simpa only [fiberParameterLength, dite_eq_left k.property] using (v k.val).isLt⟩

def fiberFullParameterEquiv
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q) :
    (∀ k, Fin (S.length k)) ≃ (∀ i, Fin (S.fiberParameterLength i)) where
  toFun := S.fiberFullParameters
  invFun := S.fiberKeptParameters
  left_inv u := by
    funext k
    apply Fin.ext
    simp only [fiberKeptParameters, fiberFullParameters, dite_eq_left k.property]
  right_inv v := by
    funext i
    apply Fin.ext
    by_cases hi : keep i
    · simp only [fiberFullParameters, fiberKeptParameters, dite_eq_left hi]
    · have hv : (v i).val < 1 := by
        simpa only [fiberParameterLength, dite_eq_right hi] using (v i).isLt
      simp only [fiberFullParameters, dite_eq_right hi]
      omega

def fiberAffineIntegerPoint
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (fixed : {x // ¬keep x} → ℤ) (v : ∀ i, Fin (S.fiberParameterLength i)) : X → ℤ :=
  fun i => S.fiberParameterStart fixed i +
    (fiberParameterStride (keep := keep) (q := q) i : ℤ) * (v i).val

omit [Fintype X] [DecidableEq X] in
theorem fiberAffineIntegerPoint_eq
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (fixed : {x // ¬keep x} → ℤ) (v : ∀ i, Fin (S.fiberParameterLength i)) :
    S.fiberAffineIntegerPoint fixed v = S.fiberIntegerPoint fixed (S.fiberKeptParameters v) := by
  funext i
  by_cases hi : keep i
  · simp only [fiberAffineIntegerPoint, fiberParameterStart, fiberParameterStride,
      fiberIntegerPoint, finiteSplitPoint, dite_eq_left hi, ite_eq_left hi,
      point, fiberKeptParameters, Nat.cast_add, Nat.cast_mul]
  · simp only [fiberAffineIntegerPoint, fiberParameterStart, fiberParameterStride,
      fiberIntegerPoint, finiteSplitPoint, dite_eq_right hi, ite_eq_right hi,
      Nat.cast_zero, zero_mul, add_zero]

def fiberAffinePointInBox
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (v : ∀ i, Fin (S.fiberParameterLength i)) : integerBox N :=
  ⟨S.fiberAffineIntegerPoint fixed v, by
    rw [fiberAffineIntegerPoint_eq]
    exact S.fiberIntegerPoint_mem_integerBox fixed hfixed _⟩

theorem fiberSliceLaw_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (test : integerBox N → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean test =
      𝔼 u, test (S.fiberPointInBox fixed hfixed u) := by
  let : ∀ k, Nonempty (Fin (S.length k)) := fun k => ⟨⟨0, hlen k⟩⟩
  exact FiniteProbabilityWeights.uniform_finitePushforward_complexMean _ _

theorem fiberSliceLaw_affine_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (test : integerBox N → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean test =
      𝔼 v : (∀ i, Fin (S.fiberParameterLength i)), test (S.fiberAffinePointInBox fixed hfixed v) := by
  rw [fiberSliceLaw_complexMean]
  apply Fintype.expect_equiv S.fiberFullParameterEquiv
  intro u
  congr 1
  apply Subtype.ext
  change S.fiberIntegerPoint fixed u =
    S.fiberAffineIntegerPoint fixed (S.fiberFullParameterEquiv u)
  rw [fiberAffineIntegerPoint_eq]
  exact congrArg (S.fiberIntegerPoint fixed) (S.fiberFullParameterEquiv.left_inv u).symm

noncomputable def fiberAffineLaw
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ)) :
    FiniteProbabilityWeights (integerBox N) := by
  letI : ∀ i, Nonempty (Fin (S.fiberParameterLength i)) :=
    fun i => ⟨⟨0, S.fiberParameterLength_pos hlen i⟩⟩
  exact (FiniteProbabilityWeights.uniform (∀ i, Fin (S.fiberParameterLength i))).finitePushforward
    (S.fiberAffinePointInBox fixed hfixed)

theorem fiberAffineLaw_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (test : integerBox N → ℂ) :
    (S.fiberAffineLaw hlen fixed hfixed).complexMean test =
      𝔼 v : (∀ i, Fin (S.fiberParameterLength i)), test (S.fiberAffinePointInBox fixed hfixed v) := by
  let : ∀ i, Nonempty (Fin (S.fiberParameterLength i)) :=
    fun i => ⟨⟨0, S.fiberParameterLength_pos hlen i⟩⟩
  exact FiniteProbabilityWeights.uniform_finitePushforward_complexMean _ _

private theorem weights_eq_of_complexMean {Ω : Type*} [Fintype Ω]
    (p r : FiniteProbabilityWeights Ω)
    (hmean : ∀ test, p.complexMean test = r.complexMean test) : p = r := by
  classical
  have hw (x : Ω) : p.weight x = r.weight x := by
    apply Complex.ofReal_injective
    have h := hmean (fun y => if y = x then 1 else 0)
    simpa only [FiniteProbabilityWeights.complexMean, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h
  cases p
  cases r
  congr
  exact funext hw

theorem fiberSliceLaw_eq_affineLaw
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ)) :
    S.fiberSliceLaw hlen fixed hfixed = S.fiberAffineLaw hlen fixed hfixed := by
  apply weights_eq_of_complexMean
  intro test
  rw [fiberSliceLaw_affine_complexMean, fiberAffineLaw_complexMean]

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] [DecidableEq D]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)] (h : D → ℕ)
variable (L H step : PrincipalTupleIndex B h → ℕ) (start : PrincipalTupleIndex B h → ℤ)
variable (hinside : ∀ j (t : Fin (H j)),
  0 ≤ start j + (step j : ℤ) * t.val ∧ start j + (step j : ℤ) * t.val < L j)

def principalAffineIntervalPoint (t : ∀ j, Fin (H j)) : PrincipalIntegerTuples B h Empty L :=
  fun j _ => ⟨start j + (step j : ℤ) * (t j).val, Finset.mem_Ico.mpr
    ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans (hinside j (t j)).1, (hinside j (t j)).2⟩⟩

omit [Fintype D] [DecidableEq D] [∀ index, Fintype (B index)]
  [∀ index, DecidableEq (B index)] in
@[simp] theorem principalAffineIntervalPoint_value (t : ∀ j, Fin (H j))
    (j : PrincipalTupleIndex B h) (a : Option Empty) :
    (principalAffineIntervalPoint B h L H step start hinside t j a : ℤ) =
      start j + (step j : ℤ) * (t j).val := rfl

omit [Fintype D] [DecidableEq D] [∀ index, Fintype (B index)]
  [∀ index, DecidableEq (B index)] in
theorem principalAffineIntervalPoint_cube (t : ∀ j, Fin (H j))
    (j : PrincipalTupleIndex B h) :
    IntegerScalarCube (L j)
      (fun a => (principalAffineIntervalPoint B h L H step start hinside t j a : ℤ)) := by
  intro row
  have he : row = ∅ := Subsingleton.elim _ _
  simpa only [he, integerScalarCubeValue, Finset.sum_empty, add_zero,
    principalAffineIntervalPoint_value] using hinside j (t j)

variable (hH : ∀ j, 0 < H j)

noncomputable def principalAffineIntervalLaw : FiniteProbabilityWeights (PrincipalIntegerTuples B h Empty L) := by
  letI : ∀ j, Nonempty (Fin (H j)) := fun j => ⟨⟨0, hH j⟩⟩
  exact (FiniteProbabilityWeights.uniform (∀ j, Fin (H j))).finitePushforward
    (principalAffineIntervalPoint B h L H step start hinside)

theorem principalAffineIntervalLaw_mean (f : PrincipalIntegerTuples B h Empty L → ℝ) :
    (principalAffineIntervalLaw B h L H step start hinside hH).mean f =
      𝔼 t : (∀ j, Fin (H j)), f (principalAffineIntervalPoint B h L H step start hinside t) := by
  let : ∀ j, Nonempty (Fin (H j)) := fun j => ⟨⟨0, hH j⟩⟩
  exact FiniteProbabilityWeights.uniform_finitePushforward_mean _ _

theorem principalAffineIntervalLaw_complexMean (f : PrincipalIntegerTuples B h Empty L → ℂ) :
    (principalAffineIntervalLaw B h L H step start hinside hH).complexMean f =
      𝔼 t : (∀ j, Fin (H j)), f (principalAffineIntervalPoint B h L H step start hinside t) := by
  let : ∀ j, Nonempty (Fin (H j)) := fun j => ⟨⟨0, hH j⟩⟩
  exact FiniteProbabilityWeights.uniform_finitePushforward_complexMean _ _

theorem principalAffineIntervalLaw_support
    (y : PrincipalIntegerTuples B h Empty L)
    (hy : (principalAffineIntervalLaw B h L H step start hinside hH).weight y ≠ 0) :
    ∃ t : ∀ j, Fin (H j), principalAffineIntervalPoint B h L H step start hinside t = y := by
  let : ∀ j, Nonempty (Fin (H j)) := fun j => ⟨⟨0, hH j⟩⟩
  by_contra hn
  apply hy
  unfold principalAffineIntervalLaw FiniteProbabilityWeights.finitePushforward
  apply Finset.sum_eq_zero
  intro t _
  exact ite_eq_right (fun ht => hn ⟨t, ht⟩)

theorem principalAffineIntervalLaw_cube_support
    (y : PrincipalIntegerTuples B h Empty L)
    (hy : (principalAffineIntervalLaw B h L H step start hinside hH).weight y ≠ 0)
    (j : PrincipalTupleIndex B h) :
    IntegerScalarCube (L j) (fun a => (y j a : ℤ)) := by
  obtain ⟨t, rfl⟩ := principalAffineIntervalLaw_support B h L H step start hinside hH y hy
  exact principalAffineIntervalPoint_cube B h L H step start hinside t j

theorem principalAffineIntervalLaw_coordinate_support
    (y : PrincipalIntegerTuples B h Empty L)
    (hy : (principalAffineIntervalLaw B h L H step start hinside hH).weight y ≠ 0)
    (j : PrincipalTupleIndex B h) (a : Option Empty) :
    (y j a : ℤ) ∈ integerProgressionSupport (start j) (step j : ℤ) (H j) := by
  obtain ⟨t, rfl⟩ := principalAffineIntervalLaw_support B h L H step start hinside hH y hy
  rw [principalAffineIntervalPoint_value, integerProgressionSupport, mem_translateSupport]
  apply Finset.mem_image.mpr
  refine ⟨((t j).val : ℤ), Finset.mem_Ico.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast (t j).isLt⟩, ?_⟩
  change (step j : ℤ) * (t j).val = _
  ring

noncomputable def principalAffineIntervalAxisLaw (P : D → Prop) :
    FiniteProbabilityWeights (PrincipalAxisTuples (α := Empty) P L) :=
  (principalAffineIntervalLaw B h L H step start hinside hH).finitePushforward
    (principalAxisRestrict P)

theorem principalAffineIntervalAxisLaw_complexMean (P : D → Prop)
    (f : PrincipalAxisTuples (α := Empty) P L → ℂ) :
    (principalAffineIntervalAxisLaw B h L H step start hinside hH P).complexMean f =
      𝔼 t : (∀ j, Fin (H j)),
        f (principalAxisRestrict P (principalAffineIntervalPoint B h L H step start hinside t)) := by
  rw [principalAffineIntervalAxisLaw, FiniteProbabilityWeights.complexMean_finitePushforward,
    principalAffineIntervalLaw_complexMean]

theorem principalAffineIntervalAxisLaw_mass_one (P : D → Prop) :
    ∑ u, (principalAffineIntervalAxisLaw B h L H step start hinside hH P).weight u = 1 :=
  (principalAffineIntervalAxisLaw B h L H step start hinside hH P).total

end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {keep : X → Prop} [DecidablePred keep] {N : X → ℕ} {q : ℕ}

theorem fiberParameter_inside
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (i : X) (t : Fin (S.fiberParameterLength i)) :
    0 ≤ S.fiberParameterStart fixed i +
      (fiberParameterStride (keep := keep) (q := q) i : ℤ) * t.val ∧
      S.fiberParameterStart fixed i +
        (fiberParameterStride (keep := keep) (q := q) i : ℤ) * t.val < N i := by
  let zero : ∀ j, Fin (S.fiberParameterLength j) :=
    fun j => ⟨0, S.fiberParameterLength_pos hlen j⟩
  let v := Function.update zero i t
  have hv := (mem_integerBox N _).mp (S.fiberAffinePointInBox fixed hfixed v).property i
  simpa only [fiberAffinePointInBox, fiberAffineIntegerPoint, v, Function.update_self] using hv

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators

variable {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]
variable {keep : G ⊕ P → Prop} [DecidablePred keep] {N : G ⊕ P → ℕ} {q : ℕ}

theorem fiberSliceLaw_affine_sum_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (test : integerBox N → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean test =
      𝔼 g : (∀ i, Fin (S.fiberParameterLength (Sum.inl i))),
        𝔼 p : (∀ j, Fin (S.fiberParameterLength (Sum.inr j))),
          test (S.fiberAffinePointInBox fixed hfixed (Sum.rec g p)) := by
  rw [fiberSliceLaw_affine_complexMean]
  exact uniformDependentFin_expect S.fiberParameterLength _

theorem fiberSliceLaw_affine_sum_value_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (test : (G ⊕ P → ℤ) → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean (fun x => test x.val) =
      𝔼 g : (∀ i, Fin (S.fiberParameterLength (Sum.inl i))),
        𝔼 p : (∀ j, Fin (S.fiberParameterLength (Sum.inr j))),
          test (Sum.elim
            (fun i => S.fiberParameterStart fixed (Sum.inl i) +
              (fiberParameterStride (keep := keep) (q := q) (Sum.inl i) : ℤ) * (g i).val)
            (fun j => S.fiberParameterStart fixed (Sum.inr j) +
              (fiberParameterStride (keep := keep) (q := q) (Sum.inr j) : ℤ) * (p j).val)) := by
  rw [fiberSliceLaw_affine_sum_complexMean]
  apply Finset.expect_congr rfl
  intro g _
  apply Finset.expect_congr rfl
  intro p _
  congr 1
  funext k
  cases k <;> rfl

theorem fiberSliceLaw_kernel_principal_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (hkernel : ∀ i, keep (Sum.inl i)) (test : (G ⊕ P → ℤ) → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean (fun x => test x.val) =
      𝔼 g : (∀ i, Fin (S.fiberParameterLength (Sum.inl i))),
        𝔼 p : (∀ j, Fin (S.fiberParameterLength (Sum.inr j))),
          test (Sum.elim
            (fun i => (S.start ⟨Sum.inl i, hkernel i⟩ : ℤ) + (q : ℤ) * (g i).val)
            (fun j => S.fiberParameterStart fixed (Sum.inr j) +
              (fiberParameterStride (keep := keep) (q := q) (Sum.inr j) : ℤ) * (p j).val)) := by
  rw [fiberSliceLaw_affine_sum_value_complexMean]
  apply Finset.expect_congr rfl
  intro g _
  apply Finset.expect_congr rfl
  intro p _
  congr 2
  funext i
  simp only [fiberParameterStart, fiberParameterStride, dite_eq_left (hkernel i),
    ite_eq_left (hkernel i)]

def fiberKernelParameterEquiv
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hkernel : ∀ i, keep (Sum.inl i)) :
    (∀ i, Fin (S.fiberParameterLength (Sum.inl i))) ≃
      (∀ i, Fin (S.length ⟨Sum.inl i, hkernel i⟩)) where
  toFun g i := ⟨(g i).val, by
    simpa only [fiberParameterLength, dite_eq_left (hkernel i)] using (g i).isLt⟩
  invFun g i := ⟨(g i).val, by
    simpa only [fiberParameterLength, dite_eq_left (hkernel i)] using (g i).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fiberSliceLaw_kernel_principal_intervals_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (hkernel : ∀ i, keep (Sum.inl i)) (test : (G ⊕ P → ℤ) → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean (fun x => test x.val) =
      𝔼 g : (∀ i, Fin (S.length ⟨Sum.inl i, hkernel i⟩)),
        𝔼 p : (∀ j, Fin (S.fiberParameterLength (Sum.inr j))),
          test (Sum.elim
            (fun i => (S.start ⟨Sum.inl i, hkernel i⟩ : ℤ) + (q : ℤ) * (g i).val)
            (fun j => S.fiberParameterStart fixed (Sum.inr j) +
              (fiberParameterStride (keep := keep) (q := q) (Sum.inr j) : ℤ) * (p j).val)) := by
  rw [fiberSliceLaw_kernel_principal_complexMean S hlen fixed hfixed hkernel]
  apply Fintype.expect_equiv (S.fiberKernelParameterEquiv hkernel)
  intro g
  rfl

end Erdos3.ResidueBoxSlice

end

section

namespace Erdos3
open scoped BigOperators Classical

variable {D : Type*} [Fintype D] [DecidableEq D]
variable (B : D → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable (h : D → ℕ) (L : PrincipalTupleIndex B h → ℕ)

def principalZeroTupleFromIntegerBox (z : integerBox L) :
    PrincipalIntegerTuples B h Empty L :=
  fun j _ => ⟨z.val j, Finset.mem_Ico.mpr
    ⟨(neg_nonpos.mpr (Int.natCast_nonneg _)).trans ((mem_integerBox L z.val).mp z.property j).1,
      ((mem_integerBox L z.val).mp z.property j).2⟩⟩

@[simp] theorem principalZeroTupleFromIntegerBox_value (z : integerBox L)
    (j : PrincipalTupleIndex B h) (a : Option Empty) :
    (principalZeroTupleFromIntegerBox B h L z j a : ℤ) = z.val j := rfl

variable {keep : PrincipalTupleIndex B h → Prop} [DecidablePred keep] {q : ℕ}
variable (S : ResidueBoxSlice (fun j : {j // keep j} => L j.val) q)
variable (hlen : ∀ j, 0 < S.length j)
variable (fixed : {j // ¬keep j} → ℤ)
variable (hfixed : ∀ j, 0 ≤ fixed j ∧ fixed j < (L j.val : ℤ))

noncomputable def principalFiberSliceLaw : FiniteProbabilityWeights (PrincipalIntegerTuples B h Empty L) :=
  (S.fiberSliceLaw hlen fixed hfixed).finitePushforward (principalZeroTupleFromIntegerBox B h L)

theorem principalFiberSliceLaw_complexMean (f : PrincipalIntegerTuples B h Empty L → ℂ) :
    (principalFiberSliceLaw B h L S hlen fixed hfixed).complexMean f =
      𝔼 t : (∀ j, Fin (S.fiberParameterLength j)),
        f (principalZeroTupleFromIntegerBox B h L (S.fiberAffinePointInBox fixed hfixed t)) := by
  rw [principalFiberSliceLaw, FiniteProbabilityWeights.complexMean_finitePushforward,
    ResidueBoxSlice.fiberSliceLaw_affine_complexMean]

theorem principalZeroTupleFromIntegerBox_affinePoint
    (hinside : ∀ j (t : Fin (S.fiberParameterLength j)),
      0 ≤ S.fiberParameterStart fixed j +
          (ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q) j : ℤ) * t.val ∧
        S.fiberParameterStart fixed j +
          (ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q) j : ℤ) * t.val < L j)
    (t : ∀ j, Fin (S.fiberParameterLength j)) :
    principalZeroTupleFromIntegerBox B h L (S.fiberAffinePointInBox fixed hfixed t) =
      principalAffineIntervalPoint B h L S.fiberParameterLength
        (ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q))
        (S.fiberParameterStart fixed) hinside t := by
  funext j a
  apply Subtype.ext
  rfl

theorem principalFiberSliceLaw_eq_affine :
    principalFiberSliceLaw B h L S hlen fixed hfixed =
      principalAffineIntervalLaw B h L S.fiberParameterLength
        (ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q))
        (S.fiberParameterStart fixed) (S.fiberParameter_inside hlen fixed hfixed) (S.fiberParameterLength_pos hlen) := by
  have hm (f : PrincipalIntegerTuples B h Empty L → ℂ) :
      (principalFiberSliceLaw B h L S hlen fixed hfixed).complexMean f =
        (principalAffineIntervalLaw B h L S.fiberParameterLength
          (ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q))
          (S.fiberParameterStart fixed) (S.fiberParameter_inside hlen fixed hfixed) (S.fiberParameterLength_pos hlen)).complexMean f := by
    rw [principalFiberSliceLaw_complexMean, principalAffineIntervalLaw_complexMean]
    apply Finset.expect_congr rfl
    intro t _
    rw [principalZeroTupleFromIntegerBox_affinePoint B h L S fixed hfixed (S.fiberParameter_inside hlen fixed hfixed)]
  have hw (z : PrincipalIntegerTuples B h Empty L) :=
    congrArg Complex.re (hm (fun y => if y = z then 1 else 0))
  simp only [FiniteProbabilityWeights.complexMean_re, apply_ite, Complex.one_re,
    Complex.zero_re, FiniteProbabilityWeights.mean, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hw
  cases hp : principalFiberSliceLaw B h L S hlen fixed hfixed
  cases hr : principalAffineIntervalLaw B h L S.fiberParameterLength
    (ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q))
    (S.fiberParameterStart fixed) (S.fiberParameter_inside hlen fixed hfixed)
    (S.fiberParameterLength_pos hlen)
  simp only [hp, hr] at hw
  congr
  exact funext hw

end Erdos3

end

section

namespace Erdos3.ResidueBoxSlice

open scoped BigOperators

variable {G P : Type*} [Fintype G] [Fintype P] [DecidableEq G] [DecidableEq P]
variable {keep : G ⊕ P → Prop} [DecidablePred keep] {N : G ⊕ P → ℕ} {q : ℕ}

def fiberKernelActiveShortPoint
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (fixed : {x // ¬keep x} → ℤ) (hkernel : ∀ i, keep (Sum.inl i))
    (active : P → Prop) [DecidablePred active]
    (g : ∀ i, Fin (S.length ⟨Sum.inl i, hkernel i⟩))
    (a : ∀ j : {p // active p}, Fin (S.fiberParameterLength (Sum.inr j.val)))
    (s : ∀ j : {p // ¬active p}, Fin (S.fiberParameterLength (Sum.inr j.val))) :
    G ⊕ P → ℤ :=
  Sum.elim
    (fun i => (S.start ⟨Sum.inl i, hkernel i⟩ : ℤ) + (q : ℤ) * (g i).val)
    (finiteSplitPoint active
      (fun j => S.fiberParameterStart fixed (Sum.inr j.val) +
        (fiberParameterStride (keep := keep) (q := q) (Sum.inr j.val) : ℤ) * (a j).val)
      (fun j => S.fiberParameterStart fixed (Sum.inr j.val) +
        (fiberParameterStride (keep := keep) (q := q) (Sum.inr j.val) : ℤ) * (s j).val))

theorem fiberSliceLaw_kernel_active_short_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (hkernel : ∀ i, keep (Sum.inl i))
    (active : P → Prop) [DecidablePred active] (test : (G ⊕ P → ℤ) → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean (fun x => test x.val) =
      𝔼 g : (∀ i, Fin (S.length ⟨Sum.inl i, hkernel i⟩)),
        𝔼 a : (∀ j : {p // active p}, Fin (S.fiberParameterLength (Sum.inr j.val))),
          𝔼 s : (∀ j : {p // ¬active p}, Fin (S.fiberParameterLength (Sum.inr j.val))),
            test (S.fiberKernelActiveShortPoint fixed hkernel active g a s) := by
  rw [fiberSliceLaw_kernel_principal_intervals_complexMean S hlen fixed hfixed hkernel]
  apply Finset.expect_congr rfl
  intro g _
  rw [uniformDependentFinSubtype_expect active]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro s _
  congr 1
  funext k
  cases k with
  | inl i => rfl
  | inr j =>
    by_cases hj : active j <;>
      simp only [fiberKernelActiveShortPoint, Sum.elim_inr, finiteSplitPoint,
        Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk, hj, dite_true, dite_false]

theorem fiberSliceLaw_short_kernel_active_complexMean
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (hlen : ∀ k, 0 < S.length k) (fixed : {x // ¬keep x} → ℤ)
    (hfixed : ∀ k, 0 ≤ fixed k ∧ fixed k < (N k.val : ℤ))
    (hkernel : ∀ i, keep (Sum.inl i))
    (active : P → Prop) [DecidablePred active] (test : (G ⊕ P → ℤ) → ℂ) :
    (S.fiberSliceLaw hlen fixed hfixed).complexMean (fun x => test x.val) =
      𝔼 s : (∀ j : {p // ¬active p}, Fin (S.fiberParameterLength (Sum.inr j.val))),
        𝔼 g : (∀ i, Fin (S.length ⟨Sum.inl i, hkernel i⟩)),
          𝔼 a : (∀ j : {p // active p}, Fin (S.fiberParameterLength (Sum.inr j.val))),
            test (S.fiberKernelActiveShortPoint fixed hkernel active g a s) := by
  rw [fiberSliceLaw_kernel_active_short_complexMean S hlen fixed hfixed hkernel active]
  calc
    _ = 𝔼 g : (∀ i, Fin (S.length ⟨Sum.inl i, hkernel i⟩)),
        𝔼 s : (∀ j : {p // ¬active p}, Fin (S.fiberParameterLength (Sum.inr j.val))),
          𝔼 a : (∀ j : {p // active p}, Fin (S.fiberParameterLength (Sum.inr j.val))),
            test (S.fiberKernelActiveShortPoint fixed hkernel active g a s) := by
      apply Finset.expect_congr rfl
      intro g _
      exact Finset.expect_comm _ _ _
    _ = _ := Finset.expect_comm _ _ _

end Erdos3.ResidueBoxSlice

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CyclicNiltestDetection
noncomputable section
namespace OAI

section

namespace Erdos3

open CircleFourier
open scoped TensorProduct BigOperators

theorem boxNiltestDetection_succ.{u,v} {s c : ℕ}
    (hI : BoxNiltestDetection.{u,v} s (fun p => (p + c) ^ c)) :
    ∃ C : ℕ, 2 ≤ C ∧ BoxNiltestDetection.{u,v} (s + 1) (fun p => (p + C) ^ C) := by
  classical
  obtain ⟨av, _, hav⟩ := exists_verticalDecompositionBudget_bound
  obtain ⟨bs, _, hder⟩ := exists_vertical_derivative_detection s
  obtain ⟨C, hC, hbudget⟩ := exists_boxDetectionStepBudget_bound s av bs c
  refine ⟨C, hC, ?_⟩
  intro σ _ _ L _ _ d _ _ _ _ D p hp hσ w hw T hT z lengths _ f hf hc
  let Q := translatedIntegerBox z lengths
  have hQ : Q.Nonempty := translatedIntegerBox_nonempty lengths z
  obtain ⟨η, U, hU, hcorrU, hchar⟩ :=
    T.exists_detection_vertical_mode av hav hp hT hQ f hf hc
  let r := boxModeBudget av p
  let q := boxInductionInputBudget av bs p
  let ℓ := boxRetainedBudget av p
  let ρ := Real.exp (-r)
  let δ := Real.exp (-(ℓ + p))
  let η0 := Real.exp (-((q + c) ^ c))
  let μ := Real.exp (-ℓ)
  let P := fun h : σ → ℤ =>
    ρ ^ 2 / 2 ≤ ‖finiteCorrelation (derivativeSupport Q h)
      (multiplicativeDerivative f h) (multiplicativeDerivative U.eval h)‖ ∧
    δ * Q.card < ((derivativeSupport Q h).card : ℝ)
  have hcost := boxInductionInputBudget_bounds av bs hp
  have hq : 0 ≤ q := hp.trans hcost.2.2
  have hρsq : Real.exp (-q) ≤ ρ ^ 2 / 2 := by
    have hq' : 2 * r + 1 ≤ q := hcost.2.1
    have he : ρ ^ 2 = Real.exp (-2 * r) := by
      dsimp [ρ]
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact (Real.exp_le_exp.mpr (by linarith : -q ≤ -2 * r - 1)).trans
      (exp_sub_one_le_half_exp (-2 * r))
  have hweight := weight_correlating_large_box_overlaps z lengths f U.eval
    (ρ := ρ) (B := Real.exp (p + 1)) (δ := δ)
    (Real.exp_nonneg _) (Real.exp_pos _) (Real.exp_nonneg _) hf
    (fun x _ => U.eval_budget hU x) hcorrU
  have hμ : μ ≤ ∑ h ∈ cubeDifferenceSupport Q,
      (((derivativeSupport Q h).card : ℝ) / (Q.card : ℝ) ^ 2) * (if P h then (1 : ℝ) else 0) :=
    (retained_exponential_weight (Fintype.card σ) (r := r) hσ).trans hweight
  have hretained (h : σ → ℤ) (hh : h ∈ cubeDifferenceSupport Q) (hP : P h) :
      δ * Q.card ≤ ((derivativeSupport Q h).card : ℝ) ∧
      η0 ≤ finiteSupportGowersNorm (s + 1) (derivativeSupport Q h) (multiplicativeDerivative f h) := by
    refine ⟨hP.2.le, ?_⟩
    let lens := fun i => ((lengths i : ℤ) - |h i|).toNat
    let origin := fun i => z i + max 0 (-h i)
    let : ∀ i, NeZero (lens i) := fun i => ⟨(box_overlap_length_pos z lengths hh i).ne'⟩
    have hR : derivativeSupport Q h = translatedIntegerBox origin lens :=
      derivativeSupport_translatedIntegerBox z lengths h
    have hunit : ∀ x ∈ translatedIntegerBox origin lens, ‖multiplicativeDerivative f h x‖ ≤ 1 := by
      rw [← hR]
      intro x hx
      obtain ⟨hx, hxh⟩ := Finset.mem_filter.mp hx
      simpa only [multiplicativeDerivative, norm_mul, norm_star, one_mul] using
        mul_le_mul (hf x hx) (hf (x + h) hxh) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    have hcorr : Real.exp (-q) ≤ ‖finiteCorrelation (translatedIntegerBox origin lens)
        (multiplicativeDerivative f h) (multiplicativeDerivative U.eval h)‖ := by
      rw [← hR]
      exact hρsq.trans hP.1
    have hd := hder c hI D (p + 1) q (by linarith) hq (hσ.trans hcost.2.2) hcost.1
      w hw U hU (fun g => ((realifyFunctional η g.coord : ℝ) : CircleFourier.Circle)) hchar
      h origin lens (multiplicativeDerivative f h) hunit hcorr
    rwa [← hR] at hd
  have hgowers := box_gowers_lower_bound_of_overlaps z lengths s f P
    (Real.exp_nonneg _) (Real.exp_nonneg _) hμ hretained
  have hpow : Real.exp (-boxDetectionStepBudget s av bs c p) ≤
      finiteSupportGowersNorm (s + 2) Q f ^ (2 ^ (s + 2)) :=
    (box_detection_exponential_product s av bs c (Fintype.card σ) hσ).trans hgowers
  have hnorm : 0 ≤ finiteSupportGowersNorm (s + 2) Q f := by
    rw [finiteSupportGowersNorm_eq_restricted (translatedIntegerBox_reflectsPairSums lengths z)]
    exact restrictedGowersNorm_nonneg (s + 1) _ _
  exact (Real.exp_le_exp.mpr (neg_le_neg (hbudget p hp))).trans
    (exp_neg_le_of_pow hnorm (boxDetectionStepBudget_nonneg s av bs c hp)
      (pow_ne_zero _ (by norm_num)) hpow)

theorem exists_boxNiltestDetection.{u,v} (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ BoxNiltestDetection.{u,v} s (fun p => (p + C) ^ C) := by
  induction s with
  | zero =>
    refine ⟨2, le_rfl, ?_⟩
    intro σ _ _ L _ _ d _ _ _ _ D p hp hσ w hw T hT z lengths _ f hf hc
    have hb : 2 * p ≤ (p + (2 : ℕ)) ^ 2 := by
      norm_num only [Nat.cast_ofNat]
      nlinarith [sq_nonneg p]
    exact (Real.exp_le_exp.mpr (neg_le_neg hb)).trans
      (boxNiltestDetection_zero D p hp hσ w hw T hT z lengths f hf hc)
  | succ s ih =>
    obtain ⟨c, _, hc⟩ := ih
    exact boxNiltestDetection_succ hc

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

theorem exists_intervalNiltestDetection.{u} (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      1 ≤ p → ∀ (w : Fin 1 → ℕ), (∀ i, 0 < w i) →
      ∀ (T : D.Niltest w), T.ComplexityLE p →
      ∀ (a : ℤ) (len : ℕ) [NeZero len] (f : ℤ → ℂ),
      (∀ x ∈ Finset.Ico a (a + len), ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico a (a + len)) f
        (fun x => T.eval (fun _ => x))‖ →
      Real.exp (-((p + C) ^ C)) ≤ finiteSupportGowersNorm (s + 1)
        (Finset.Ico a (a + len)) f := by
  obtain ⟨C, hC, hdet⟩ := exists_boxNiltestDetection s
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp w hw T hT a len hlen f hf hc
  have hunit : ∀ x ∈ translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => len),
      ‖f (x 0)‖ ≤ 1 := by
    intro x hx
    exact hf (x 0) (Finset.mem_Ico.mpr ((mem_translatedIntegerBox _ _ x).mp hx 0))
  have hcorr : Real.exp (-p) ≤ ‖finiteCorrelation
      (translatedIntegerBox (fun _ : Fin 1 => a) (fun _ => len)) (fun x => f (x 0)) T.eval‖ := by
    rwa [oneDimensionalBox_correlation]
  have hp0 : 0 ≤ p := by linarith
  have hdim : (Fintype.card (Fin 1) : ℝ) ≤ p := by simpa using hp
  have hh := @hdet (Fin 1) inferInstance inferInstance L inferInstance inferInstance d
    inferInstance inferInstance inferInstance inferInstance D p hp0 hdim w hw T hT
    (fun _ => a) (fun _ => len) (fun _ => hlen) (fun x => f (x 0)) hunit hcorr
  simpa only [oneDimensionalBox_norm] using hh

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct BigOperators

def CyclicNiltestDetection.{u} (s : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (p : ℝ),
    0 ≤ p → ∀ (w : Fin 1 → ℕ), (∀ i, 0 < w i) →
    ∀ (T : D.Niltest w), T.ComplexityLE p →
    ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ),
    (∀ x, ‖f x‖ ≤ 1) →
    Real.exp (-p) ≤ ‖finiteCorrelation Finset.univ f
      (fun x => T.eval (fun _ => (x.val : ℤ)))‖ →
    Real.exp (-F p) ≤ gowersNorm (s + 1) f

theorem cyclicNiltestDetection_zero.{u} : CyclicNiltestDetection.{u} 0 (fun p => 2 * p) := by
  intro L _ _ d _ _ _ _ D p hp w hw T hT N _ f hf hc
  have hh := RationalFilteredNilmanifold.Niltest.detection_step_zero_sample
    D T hT Finset.univ (fun x : ZMod N => fun _ => (x.val : ℤ)) f hc
  have he : Real.exp (-p) / Real.exp p = Real.exp (-(2 * p)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rwa [he, ← gowersNorm_one] at hh

theorem exists_cyclicNiltestDetection_succ.{u} (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicNiltestDetection.{u} (s + 1) (fun p => (p + C) ^ C) := by
  obtain ⟨c, _, hdet⟩ := exists_intervalNiltestDetection.{u} (s + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_cyclicDetectionBudget_bound s c
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp w hw T hT N _ f hf hc
  obtain ⟨i, hi, hcorr, hvol⟩ := exists_correlating_cyclicQuarter f
    (fun x => T.eval (fun _ => (x.val : ℤ))) (Real.exp_pos (-p)) (Real.exp_pos p)
    hf (fun x => T.eval_budget hT _) hc
  let a := quarterLower N i
  let len := quarterUpper N i - quarterLower N i
  have hb := quarter_bounds N i
  have hlen : len ≤ N := by dsimp [len]; omega
  have hcard : (cyclicQuarter N i).card = len :=
    cyclicInterval_card (a : ZMod N) hlen
  have hlenpos : 0 < len := by rw [← hcard]; exact hi.card_pos
  let : NeZero len := ⟨hlenpos.ne'⟩
  have hshort : 2 * ((len : ℤ) - 1) < N := by
    have hs := quarter_short N (NeZero.pos N) i
    dsimp [len]
    omega
  have hbound : a + len ≤ N := by dsimp [a, len]; omega
  have hvolume : Real.exp (-(2 * p + 8)) ≤ (len : ℝ) / N := by
    rw [hcard] at hvol
    exact (cyclic_retained_volume_exp p).trans hvol
  have hcorr' : Real.exp (-(p + 8)) ≤ ‖finiteCorrelation
      (Finset.Ico (a : ℤ) (a + len)) (fun x => f (x : ZMod N))
      (fun x => T.eval (fun _ => x))‖ := by
    change Real.exp (-p) / 8 ≤ ‖finiteCorrelation (cyclicInterval (a : ZMod N) len) f
      (fun x => T.eval (fun _ => (x.val : ℤ)))‖ at hcorr
    rw [cyclicInterval_representative_correlation a len hbound hshort f
      (fun x => T.eval (fun _ => x))] at hcorr
    have he : Real.exp (-(p + 8)) ≤ Real.exp (-p) / 8 := by
      simpa only [neg_add_rev, sub_eq_add_neg, add_comm] using exp_sub_eight_le_eighth_exp (-p)
    exact he.trans hcorr
  have hlocal := hdet D (p + 8) (by linarith) w hw T (hT.mono (by linarith))
    (a : ℤ) len (fun x => f (x : ZMod N)) (fun x _ => hf _) hcorr'
  have hpow := cyclicInterval_gowersNorm_lower_pow (a : ℤ) len (s + 1) hshort f
    (Real.exp_nonneg (-(2 * p + 8))) (Real.exp_nonneg (-((p + 8 + c) ^ c))) hvolume hlocal
  have hpower : Real.exp (-cyclicCutoffBudget s c p) ≤
      gowersNorm (s + 2) (fun x => f x * finiteIndicator (cyclicInterval (a : ZMod N) len) x)
        ^ (2 ^ (s + 2)) := by
    apply (cyclic_cutoff_exponential_product s c p).trans
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, add_assoc, Int.cast_natCast] at hpow ⊢
    exact hpow
  have hcut := exp_neg_le_of_pow (gowersNorm_nonneg (s + 1) _)
    (cyclicCutoffBudget_nonneg s c hp) (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) hpower
  have htransfer := gowersNorm_transfer_cyclicInterval s f hf (a : ZMod N) len
    (Real.exp_pos (-cyclicCutoffBudget s c p))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cyclicCutoffBudget_nonneg s c hp))) hcut
  exact (Real.exp_le_exp.mpr (neg_le_neg (hbudget p hp))).trans
    ((cyclic_transfer_exponential s c p).trans htransfer)

theorem exists_cyclicNiltestDetection.{u} (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicNiltestDetection.{u} s (fun p => (p + C) ^ C) := by
  cases s with
  | zero =>
    refine ⟨2, le_rfl, ?_⟩
    intro L _ _ d _ _ _ _ D p hp w hw T hT N _ f hf hc
    have hb : 2 * p ≤ (p + (2 : ℕ)) ^ 2 := by
      norm_num only [Nat.cast_ofNat]
      nlinarith [sq_nonneg p]
    exact (Real.exp_le_exp.mpr (neg_le_neg hb)).trans
      (cyclicNiltestDetection_zero D p hp w hw T hT N f hf hc)
  | succ s => exact exists_cyclicNiltestDetection_succ s

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CyclicProductDetection
noncomputable section
namespace OAI

section

open scoped TensorProduct BigOperators

namespace Erdos3

def CyclicProductNiltestDetection.{u,v} (s : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ {ι : Type v} [Fintype ι] {L : ι → Type u}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : ι → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (p : ℝ),
    0 ≤ p → (Fintype.card ι : ℝ) ≤ p →
    ∀ (w : Fin 1 → ℕ), (∀ j, 0 < w j) →
    ∀ (T : ∀ i, (D i).Niltest w), (∀ i, (T i).ComplexityLE p) →
    ∀ (N : ℕ) [NeZero N] (h : ι → ZMod N) (f : ZMod N → ℂ),
    (∀ x, ‖f x‖ ≤ 1) →
    Real.exp (-p) ≤ ‖finiteCorrelation Finset.univ f
      (translatedCyclicProduct h (fun i n => (T i).eval (fun _ => n)))‖ →
    Real.exp (-F p) ≤ gowersNorm (s + 1) f

theorem cyclicProductNiltestDetection_zero.{u,v} :
    CyclicProductNiltestDetection.{u,v} 0 (fun p => p + p ^ 2) := by
  intro ι _ L _ _ d _ _ _ _ D p hp hι w hw T hT N _ h f hf hc
  let c : ℂ := ∏ i, (T i).eval (fun _ => 0)
  have he (x : ZMod N) : translatedCyclicProduct h (fun i n => (T i).eval (fun _ => n)) x = c := by
    unfold translatedCyclicProduct c
    apply Finset.prod_congr rfl
    intro i _
    simp only [RationalFilteredNilmanifold.Niltest.eval_step_zero (D i)]
  have hcnorm : ‖c‖ ≤ Real.exp (p ^ 2) := by
    unfold c
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : ι, Real.exp p :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (T i).eval_budget (hT i) _)
      _ = Real.exp ((Fintype.card ι : ℝ) * p) := by
        rw [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  have heq : finiteCorrelation Finset.univ f
      (translatedCyclicProduct h (fun i n => (T i).eval (fun _ => n))) =
      (𝔼 x, f x) * star c := by
    simp only [finiteCorrelation, he, ← Finset.expect_mul]
  rw [heq, norm_mul, norm_star] at hc
  have hg : Real.exp (-p) / Real.exp (p ^ 2) ≤ ‖𝔼 x, f x‖ := by
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    exact hc.trans (mul_le_mul_of_nonneg_left hcnorm (norm_nonneg _))
  have he' : Real.exp (-p) / Real.exp (p ^ 2) = Real.exp (-(p + p ^ 2)) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  rwa [he', ← gowersNorm_one] at hg

end Erdos3

end

section

open scoped TensorProduct BigOperators

namespace Erdos3

theorem exists_cyclicProductNiltestDetection_succ.{u,v} (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicProductNiltestDetection.{u,v} (s + 1) (fun p => (p + C) ^ C) := by
  obtain ⟨c, _, hdet⟩ := exists_intervalNiltestDetection (s + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_cyclicProductDetectionBudget_bound s c
  refine ⟨C, hC, ?_⟩
  intro ι _ L _ _ d _ _ _ _ D p hp hι w hw T hT N _ h f hf hc
  obtain ⟨a, hlen, hbound, hshort, hS, hcorr, hvol⟩ :=
    exists_correlating_niltest_product_piece D w hw T hT h f hf hc
  let len := intervalCutUpper (commonCyclicCuts h) N a - a.val
  let S := fun i => (T i).translate hw (fun _ => cyclicTranslationOffset (h i) a)
  change 0 < len at hlen
  let : NeZero len := ⟨hlen.ne'⟩
  let : FiniteDimensional ℚ (∀ i, L i) :=
    (RationalFilteredNilmanifold.productFinBasis D).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, L i))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, L i)) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, L i)) :=
    realification_moduleTopology_t2 (RationalFilteredNilmanifold.productFinBasis D)
  obtain ⟨U, hU, hUeval⟩ := RationalFilteredNilmanifold.exists_product_niltest D S hp hι hS
  have hq := cyclicProductInputBudget_bounds hp
  have heval : (fun n : ℤ => U.eval (fun _ => n)) =
      (fun n => ∏ i, (S i).eval (fun _ => n)) := funext (fun n => hUeval (fun _ => n))
  have hcU : Real.exp (-cyclicProductInputBudget p) ≤
      ‖finiteCorrelation (Finset.Ico (a.val : ℤ) (a.val + len)) (fun x => f (x : ZMod N))
        (fun n => U.eval (fun _ => n))‖ := by
    rw [heval]
    exact (Real.exp_le_exp.mpr (neg_le_neg hq.2.2)).trans
      ((cyclic_product_retained_correlation (Fintype.card ι) hι).trans hcorr)
  have hlocal := hdet (RationalFilteredNilmanifold.pi D) (cyclicProductInputBudget p)
    hq.1 w hw U (hU.mono hq.2.1) (a.val : ℤ) len (fun x => f (x : ZMod N))
    (fun x _ => hf _) hcU
  have hvolume : Real.exp (-cyclicProductVolumeBudget p) ≤ (len : ℝ) / N :=
    (cyclic_product_retained_volume (Fintype.card ι) hp hι).trans hvol
  have hpow := cyclicInterval_gowersNorm_lower_pow (a.val : ℤ) len (s + 1) hshort f
    (Real.exp_nonneg (-cyclicProductVolumeBudget p))
    (Real.exp_nonneg (-((cyclicProductInputBudget p + c) ^ c))) hvolume hlocal
  have hpower : Real.exp (-cyclicProductCutoffBudget s c p) ≤
      gowersNorm (s + 2) (fun x => f x * finiteIndicator (cyclicInterval (a.val : ZMod N) len) x)
        ^ (2 ^ (s + 2)) := by
    apply (cyclic_product_cutoff_exponential s c p).trans
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.add_assoc, add_assoc, Int.cast_natCast] at hpow ⊢
    exact hpow
  have hcut := exp_neg_le_of_pow (gowersNorm_nonneg (s + 1) _)
    (cyclicProductCutoffBudget_nonneg s c hp) (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) hpower
  have htransfer := gowersNorm_transfer_cyclicInterval s f hf (a.val : ZMod N) len
    (Real.exp_pos (-cyclicProductCutoffBudget s c p))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cyclicProductCutoffBudget_nonneg s c hp))) hcut
  exact (Real.exp_le_exp.mpr (neg_le_neg (hbudget p hp))).trans
    ((cyclic_product_transfer_exponential s c p).trans htransfer)

theorem exists_cyclicProductNiltestDetection.{u,v} (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicProductNiltestDetection.{u,v} s (fun p => (p + C) ^ C) := by
  cases s with
  | zero =>
    refine ⟨2, le_rfl, ?_⟩
    intro ι _ L _ _ d _ _ _ _ D p hp hι w hw T hT N _ h f hf hc
    have hb : p + p ^ 2 ≤ (p + (2 : ℕ)) ^ 2 := by
      norm_num only [Nat.cast_ofNat]
      nlinarith
    exact (Real.exp_le_exp.mpr (neg_le_neg hb)).trans
      (cyclicProductNiltestDetection_zero D p hp hι w hw T hT N h f hf hc)
  | succ s => exact exists_cyclicProductNiltestDetection_succ s

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.CyclicPairNiltestDetection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem cyclic_pair_niltest_detection.{u,v}
    {s : ℕ} {F : ℝ → ℝ} (hdet : CyclicProductNiltestDetection.{u,0} s F)
    {ι : Type v} {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
    {d : ι → ℕ} [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)]
    [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    {p : ℝ} (hp : 2 ≤ p) (w : Fin 1 → ℕ) (hw : ∀ j, 0 < w j)
    (T : ∀ i, (D i).Niltest w) (hT : ∀ i, (T i).ComplexityLE p)
    (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (i j : ι) (a : ZMod N)
    (hc : Real.exp (-p) ≤ ‖𝔼 x, f x * (T i).eval (fun _ => (x.val : ℤ)) *
      star ((T j).eval (fun _ => ((x + a).val : ℤ)))‖) :
    Real.exp (-F p) ≤ gowersNorm (s + 1) f := by
  let index : Fin 2 → ι := ![i, j]
  let D' := fun k : Fin 2 => D (index k)
  let U : ∀ k : Fin 2, (D' k).Niltest w := fun k =>
    if k = 0 then (T (index k)).conjugate else T (index k)
  have hU : ∀ k, (U k).ComplexityLE p := by
    intro k
    dsimp only [U]
    split_ifs <;> exact hT (index k)
  let shifts : Fin 2 → ZMod N := ![0, a]
  have heval (x : ZMod N) :
      translatedCyclicProduct shifts (fun k n => (U k).eval (fun _ => n)) x =
        star ((T i).eval (fun _ => (x.val : ℤ))) *
          (T j).eval (fun _ => ((x + a).val : ℤ)) := by
    simp [translatedCyclicProduct, Fin.prod_univ_two, shifts, U, D', index, add_comm]
    rfl
  have hcorr : Real.exp (-p) ≤ ‖finiteCorrelation Finset.univ f
      (translatedCyclicProduct shifts (fun k n => (U k).eval (fun _ => n)))‖ := by
    convert hc using 1
    congr 1
    unfold finiteCorrelation
    apply Finset.expect_congr rfl
    intro x _
    rw [heval]
    simp only [star_mul, star_star]
    ring
  exact hdet D' p (by linarith) (by simpa using hp) w hw U hU N shifts f hf hcorr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveShiftTestingGowers
noncomputable section
namespace OAI

section

namespace Erdos3

theorem shift_detection_exponential_gap {p : ℝ} (hp : 2 ≤ p) :
    Real.exp (-6 * p) ≤
      Real.exp (-p) ^ 2 / (4 * Real.exp p ^ 2) - Real.exp (-6 * p) := by
  have hthree : 3 ≤ Real.exp p := by linarith [Real.add_one_le_exp p]
  have htwo : 8 ≤ Real.exp (2 * p) := by
    have he : Real.exp (2 * p) = Real.exp p ^ 2 := by
      simpa using Real.exp_nat_mul p 2
    rw [he]
    nlinarith
  have hratio : Real.exp (-p) ^ 2 / (4 * Real.exp p ^ 2) = Real.exp (-4 * p) / 4 := by
    calc
      _ = (Real.exp (-p) / Real.exp p) ^ 2 / 4 := by field_simp
      _ = _ := by
        rw [← Real.exp_sub, ← Real.exp_nat_mul]
        congr 2
        ring
  have hprod : Real.exp (-4 * p) = Real.exp (-6 * p) * Real.exp (2 * p) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hratio, hprod]
  nlinarith [Real.exp_pos (-6 * p)]

def shiftDetectionLoss (s C : ℕ) (p : ℝ) : ℝ :=
  6 * p + (2 ^ (s + 1) : ℕ) * (6 * p + C) ^ C

theorem shiftDetectionLoss_nonneg (s C : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ shiftDetectionLoss s C p := by unfold shiftDetectionLoss; positivity

theorem shift_detection_exponential_product (s C : ℕ) (p : ℝ) :
    Real.exp (-shiftDetectionLoss s C p) =
      Real.exp (-((6 * p + C) ^ C)) ^ (2 ^ (s + 1)) * Real.exp (-6 * p) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  unfold shiftDetectionLoss
  ring

noncomputable def shiftDetectionPolynomial (s C : ℕ) : Polynomial ℕ :=
  Polynomial.C 6 * Polynomial.X + Polynomial.C (2 ^ (s + 1)) *
    (Polynomial.C 6 * Polynomial.X + Polynomial.C C) ^ C

theorem shiftDetectionPolynomial_eval (s C : ℕ) (p : ℝ) :
    (shiftDetectionPolynomial s C).eval₂ (Nat.castRingHom ℝ) p = shiftDetectionLoss s C p := by
  simp [shiftDetectionPolynomial, shiftDetectionLoss, Polynomial.eval₂_pow]

theorem exists_shiftDetectionLoss_fixed_power (s C : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ p : ℝ, 2 ≤ p → shiftDetectionLoss s C p ≤ (p + 2) ^ D := by
  obtain ⟨D, hD, hbound⟩ := exists_natPolynomial_fixed_power_budget (shiftDetectionPolynomial s C)
  refine ⟨D, hD, ?_⟩
  intro p hp
  simpa only [shiftDetectionPolynomial_eval] using hbound p (by linarith)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

def CyclicShiftTestingDetection.{u,v} (s : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ {ι : Type v} [Nonempty ι] {L : ι → Type u}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : ι → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (p : ℝ),
    2 ≤ p → ∀ (w : Fin 1 → ℕ), (∀ j, 0 < w j) →
    ∀ (T : ∀ i, (D i).Niltest w), (∀ i, (T i).ComplexityLE p) →
    ∀ (N : ℕ) [NeZero N], (∀ i (x : ZMod N), ‖(T i).eval (fun _ => (x.val : ℤ))‖ ≤ 1) →
    ∀ (v B : ZMod N → ℂ), (∀ x, ‖v x‖ ≤ 1) → (∀ x, ‖B x‖ ≤ Real.exp p) →
    Real.exp (-p) ≤ shiftTestingSeminorm B (fun i x => (T i).eval (fun _ => (x.val : ℤ))) v →
    Real.exp (-F p) ≤ gowersNorm (s + 2) v

theorem cyclicShiftTestingDetection_of_product.{u,v} {s C : ℕ}
    (hdet : CyclicProductNiltestDetection.{u,0} s (fun p => (p + C) ^ C)) :
    CyclicShiftTestingDetection.{u,v} s (shiftDetectionLoss s C) := by
  intro ι _ L _ _ d _ _ _ _ D p hp w hw T hT N _ hunit v B hv hB hlarge
  have hp0 : 0 ≤ p := by linarith
  have hG : Real.exp (-((6 * p + C) ^ C)) ^ (2 ^ (s + 1)) *
      (Real.exp (-p) ^ 2 / (4 * Real.exp p ^ 2) - Real.exp (-6 * p)) ≤
        gowersNorm (s + 2) v ^ (2 ^ (s + 2)) := by
    apply shiftTestingSeminorm_gowers_lower s v B
      (fun i x => (T i).eval (fun _ => (x.val : ℤ)))
      (Real.exp_pos _) (Real.exp_pos _) (Real.exp_nonneg _) (Real.exp_nonneg _)
      hv hB hunit hlarge
    intro i j a f hf hc
    apply cyclic_pair_niltest_detection hdet D (p := 6 * p) (by linarith) w hw T
      (fun i => (hT i).mono (by linarith)) N f hf i j a
    simpa only [neg_mul] using hc
  apply exp_neg_le_of_pow (gowersNorm_nonneg (s + 1) v)
    (shiftDetectionLoss_nonneg s C hp0) (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
  rw [shift_detection_exponential_product]
  exact (mul_le_mul_of_nonneg_left (shift_detection_exponential_gap hp)
    (pow_nonneg (Real.exp_nonneg _) _)).trans hG

theorem exists_cyclicShiftTestingDetection.{u,v} (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicShiftTestingDetection.{u,v} s (fun p => (p + 2) ^ C) := by
  obtain ⟨c, _, hdet⟩ : ∃ c : ℕ, 2 ≤ c ∧
      CyclicProductNiltestDetection.{u,0} s (fun p => (p + c) ^ c) :=
    exists_cyclicProductNiltestDetection s
  obtain ⟨C, hC, hbudget⟩ := exists_shiftDetectionLoss_fixed_power s c
  have hraw : CyclicShiftTestingDetection.{u,v} s (shiftDetectionLoss s c) :=
    cyclicShiftTestingDetection_of_product (s := s) (C := c) (hdet := @hdet)
  refine ⟨C, hC, ?_⟩
  intro ι _ L _ _ d _ _ _ _ D p hp w hw T hT N _ hunit v B hv hB hlarge
  exact (Real.exp_le_exp.mpr (neg_le_neg (hbudget p hp))).trans
    (hraw D p hp w hw T hT N hunit v B hv hB hlarge)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

theorem cyclic_translated_pair_niltest_detection.{u,v}
    {s : ℕ} {F : ℝ → ℝ} (hdet : CyclicProductNiltestDetection.{u,0} s F)
    {ι : Type v} {L : ι → Type u} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)]
    {d : ι → ℕ} [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)]
    [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    {p : ℝ} (hp : 2 ≤ p) (w : Fin 1 → ℕ) (hw : ∀ j, 0 < w j)
    (T : ∀ i, (D i).Niltest w) (hT : ∀ i, (T i).ComplexityLE p)
    (N : ℕ) [NeZero N] (f : ZMod N → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (i j : ι) (b c : ZMod N)
    (hc : Real.exp (-p) ≤ ‖𝔼 x, f x * (T i).eval (fun _ => ((x + b).val : ℤ)) *
      star ((T j).eval (fun _ => ((x + c).val : ℤ)))‖) :
    Real.exp (-F p) ≤ gowersNorm (s + 1) f := by
  let index : Fin 2 → ι := ![i, j]
  let D' := fun k : Fin 2 => D (index k)
  let U : ∀ k : Fin 2, (D' k).Niltest w := fun k =>
    if k = 0 then (T (index k)).conjugate else T (index k)
  have hU : ∀ k, (U k).ComplexityLE p := by
    intro k
    dsimp only [U]
    split_ifs <;> exact hT (index k)
  let shifts : Fin 2 → ZMod N := ![b, c]
  have heval (x : ZMod N) :
      translatedCyclicProduct shifts (fun k n => (U k).eval (fun _ => n)) x =
        star ((T i).eval (fun _ => ((x + b).val : ℤ))) *
          (T j).eval (fun _ => ((x + c).val : ℤ)) := by
    simp [translatedCyclicProduct, Fin.prod_univ_two, shifts, U, D', index, add_comm]
    rfl
  have hcorr : Real.exp (-p) ≤ ‖finiteCorrelation Finset.univ f
      (translatedCyclicProduct shifts (fun k n => (U k).eval (fun _ => n)))‖ := by
    convert hc using 1
    congr 1
    unfold finiteCorrelation
    apply Finset.expect_congr rfl
    intro x _
    rw [heval]
    simp only [star_mul, star_star]
    ring
  exact hdet D' p (by linarith) (by simpa using hp) w hw U hU N shifts f hf hcorr

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators TensorProduct

def CyclicTranslatedShiftTestingDetection.{u,v} (s : ℕ) (F : ℝ → ℝ) : Prop :=
  ∀ {ι : Type v} [Nonempty ι] {L : ι → Type u}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {d : ι → ℕ}
    [∀ i, TopologicalSpace (ℝ ⊗[ℚ] L i)] [∀ i, IsTopologicalAddGroup (ℝ ⊗[ℚ] L i)]
    [∀ i, ContinuousSMul ℝ (ℝ ⊗[ℚ] L i)] [∀ i, T2Space (ℝ ⊗[ℚ] L i)]
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i)) (p : ℝ),
    2 ≤ p → ∀ (w : Fin 1 → ℕ), (∀ j, 0 < w j) →
    ∀ (T : ∀ i, (D i).Niltest w), (∀ i, (T i).ComplexityLE p) →
    ∀ (N : ℕ) [NeZero N], (∀ i (x : ZMod N), ‖(T i).eval (fun _ => (x.val : ℤ))‖ ≤ 1) →
    ∀ (v B : ZMod N → ℂ), (∀ x, ‖v x‖ ≤ 1) → (∀ x, ‖B x‖ ≤ Real.exp p) →
    Real.exp (-p) ≤ shiftTestingSeminorm B
      (translatedTestFamily (fun i x => (T i).eval (fun _ => (x.val : ℤ)))) v →
    Real.exp (-F p) ≤ gowersNorm (s + 2) v

theorem cyclicTranslatedShiftTestingDetection_of_product.{u,v} {s C : ℕ}
    (hdet : CyclicProductNiltestDetection.{u,0} s (fun p => (p + C) ^ C)) :
    CyclicTranslatedShiftTestingDetection.{u,v} s (shiftDetectionLoss s C) := by
  intro ι _ L _ _ d _ _ _ _ D p hp w hw T hT N _ hunit v B hv hB hlarge
  have hp0 : 0 ≤ p := by linarith
  have hG : Real.exp (-((6 * p + C) ^ C)) ^ (2 ^ (s + 1)) *
      (Real.exp (-p) ^ 2 / (4 * Real.exp p ^ 2) - Real.exp (-6 * p)) ≤
        gowersNorm (s + 2) v ^ (2 ^ (s + 2)) := by
    apply shiftTestingSeminorm_gowers_lower s v B
      (translatedTestFamily (fun i x => (T i).eval (fun _ => (x.val : ℤ))))
      (Real.exp_pos _) (Real.exp_pos _) (Real.exp_nonneg _) (Real.exp_nonneg _)
      hv hB (translatedTestFamily_norm_le_one _ hunit) hlarge
    intro i j a f hf hc
    apply cyclic_translated_pair_niltest_detection hdet D (p := 6 * p) (by linarith) w hw T
      (fun i => (hT i).mono (by linarith)) N f hf i.2 j.2 i.1 (a + j.1)
    simpa only [neg_mul, translatedTestFamily, add_assoc] using hc
  apply exp_neg_le_of_pow (gowersNorm_nonneg (s + 1) v)
    (shiftDetectionLoss_nonneg s C hp0) (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0))
  rw [shift_detection_exponential_product]
  exact (mul_le_mul_of_nonneg_left (shift_detection_exponential_gap hp)
    (pow_nonneg (Real.exp_nonneg _) _)).trans hG

theorem exists_cyclicTranslatedShiftTestingDetection.{u,v} (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ CyclicTranslatedShiftTestingDetection.{u,v} s (fun p => (p + 2) ^ C) := by
  obtain ⟨c, _, hdet⟩ : ∃ c : ℕ, 2 ≤ c ∧
      CyclicProductNiltestDetection.{u,0} s (fun p => (p + c) ^ c) :=
    exists_cyclicProductNiltestDetection s
  obtain ⟨C, hC, hbudget⟩ := exists_shiftDetectionLoss_fixed_power s c
  have hraw : CyclicTranslatedShiftTestingDetection.{u,v} s (shiftDetectionLoss s c) :=
    cyclicTranslatedShiftTestingDetection_of_product (s := s) (C := c) (hdet := @hdet)
  refine ⟨C, hC, ?_⟩
  intro ι _ L _ _ d _ _ _ _ D p hp w hw T hT N _ hunit v B hv hB hlarge
  exact (Real.exp_le_exp.mpr (neg_le_neg (hbudget p hp))).trans
    (hraw D p hp w hw T hT N hunit v B hv hB hlarge)

end Erdos3

end

section

namespace Erdos3

open scoped TensorProduct

universe u

theorem shiftTestingSeminorm_eq_zero_of_isEmpty {G ι : Type*}
    [AddCommGroup G] [Fintype G] [IsEmpty ι] (B : G → ℂ) (T : ι → G → ℂ) (v : G → ℂ) :
    shiftTestingSeminorm B T v = 0 := by
  simp [shiftTestingSeminorm, shiftTestSeminormAt, Seminorm.sSup_empty]
  rfl

namespace PositiveShiftBasis

attribute [local instance] PositiveShiftBasis.lie PositiveShiftBasis.algebra
  PositiveShiftBasis.topology PositiveShiftBasis.topologicalAdd
  PositiveShiftBasis.continuousSMul PositiveShiftBasis.hausdorff

theorem exists_testingFamily_gowers_detection (s : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {N : ℕ} [NeZero N] {q : ℝ} {a J : ZMod N → ℝ}
      (B : PositiveShiftBasis.{u} s N q a J) {p : ℝ}, 2 ≤ p → q + 2 ≤ p →
      ∀ v W : ZMod N → ℂ, (∀ x, ‖v x‖ ≤ 1) → (∀ x, ‖W x‖ ≤ Real.exp p) →
      (Real.exp (-p) ≤ shiftTestingSeminorm W B.testingFamily v →
        Real.exp (-((p + 2) ^ A)) ≤ gowersNorm (s + 2) v) ∧
      (Real.exp (-p) ≤ shiftTestingSeminorm W (translatedTestFamily B.testingFamily) v →
        Real.exp (-((p + 2) ^ A)) ≤ gowersNorm (s + 2) v) := by
  obtain ⟨A₁, hA₁, h₁⟩ : ∃ A : ℕ, 2 ≤ A ∧
      CyclicShiftTestingDetection.{u,0} s (fun p => (p + 2) ^ A) :=
    exists_cyclicShiftTestingDetection s
  obtain ⟨A₂, _, h₂⟩ : ∃ A : ℕ, 2 ≤ A ∧
      CyclicTranslatedShiftTestingDetection.{u,0} s (fun p => (p + 2) ^ A) :=
    exists_cyclicTranslatedShiftTestingDetection s
  refine ⟨max A₁ A₂, hA₁.trans (le_max_left _ _), ?_⟩
  intro N _ q a J B p hp hqp v W hv hW
  cases isEmpty_or_nonempty (ZMod N × Fin B.count) with
  | inl he =>
    let := he
    constructor <;> intro hlarge
    · rw [shiftTestingSeminorm_eq_zero_of_isEmpty] at hlarge
      exact False.elim ((not_le_of_gt (Real.exp_pos _)) hlarge)
    · rw [shiftTestingSeminorm_eq_zero_of_isEmpty] at hlarge
      exact False.elim ((not_le_of_gt (Real.exp_pos _)) hlarge)
  | inr he =>
    let := he
    have hT (i : ZMod N × Fin B.count) : (B.testingNiltest i).ComplexityLE p :=
      (B.testingNiltest_complexity i).mono hqp
    have hunit (i : ZMod N × Fin B.count) (x : ZMod N) :
        ‖(B.testingNiltest i).eval (fun _ => (x.val : ℤ))‖ ≤ 1 := by
      rw [B.testingNiltest_eval]
      exact B.testingFamily_norm_le i x
    have hbase : 1 ≤ p + 2 := by linarith
    constructor
    · intro hlarge
      apply (Real.exp_le_exp.mpr (neg_le_neg
        (pow_le_pow_right₀ hbase (le_max_left A₁ A₂)))).trans
      exact h₁ (ι := ZMod N × Fin B.count) (L := fun _ => B.L)
        (d := fun _ => B.dim) (fun _ => B.model) p hp (fun _ => 1)
        (fun _ => Nat.zero_lt_one) B.testingNiltest hT N hunit v W hv hW
        (by simpa only [B.testingNiltest_eval] using hlarge)
    · intro hlarge
      apply (Real.exp_le_exp.mpr (neg_le_neg
        (pow_le_pow_right₀ hbase (le_max_right A₁ A₂)))).trans
      exact h₂ (ι := ZMod N × Fin B.count) (L := fun _ => B.L)
        (d := fun _ => B.dim) (fun _ => B.model) p hp (fun _ => 1)
        (fun _ => Nat.zero_lt_one) B.testingNiltest hT N hunit v W hv hW
        (by simpa only [B.testingNiltest_eval] using hlarge)

end PositiveShiftBasis
end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.KernelScalarEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3

def kernelInverseEnvelope {A : Type*} [Semiring A] (D p : A) : A :=
  D + D^2 + D*(D*(D+1)) + D*(D*D+D*(D^2+D+p+2))

def kernelGeometryEnvelope {A : Type*} [Semiring A] (D p : A) : A :=
  p+D+D+D*(D+1)+kernelInverseEnvelope D p

def kernelOutputEnvelope {A : Type*} [Semiring A] (D p : A) : A :=
  D^2+(D+1)*kernelGeometryEnvelope D p+(D+D+(D+1)*p)+
    D*(kernelGeometryEnvelope D p+1)+
    (4*kernelGeometryEnvelope D p+D+D+D*D+2)+1

theorem kernelInverseEnvelope_nonneg {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) :
    0 ≤ kernelInverseEnvelope D p := by
  unfold kernelInverseEnvelope
  positivity

theorem kernelGeometryEnvelope_nonneg {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) :
    0 ≤ kernelGeometryEnvelope D p := by
  have hi := kernelInverseEnvelope_nonneg hD hp
  unfold kernelGeometryEnvelope
  positivity

theorem kernelOutputEnvelope_nonneg {D p : ℝ} (hD : 0 ≤ D) (hp : 0 ≤ p) :
    0 ≤ kernelOutputEnvelope D p := by
  have hg := kernelGeometryEnvelope_nonneg hD hp
  unfold kernelOutputEnvelope
  positivity

theorem kernelInverseLog_le_envelope {q n j d : ℕ} {D p : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hq : (q : ℝ) ≤ D) (hn : (n : ℝ) ≤ D)
    (hj : (j : ℝ) ≤ D) (hd : (d : ℝ) ≤ D) :
    kernelInverseLog q n j d p ≤ kernelInverseEnvelope D p := by
  have hj' : ((j-1 : ℕ) : ℝ) ≤ D := (Nat.cast_le.mpr (Nat.sub_le j 1)).trans hj
  unfold kernelInverseLog kernelInverseEnvelope
  gcongr

theorem kernelGeometryLog_le_envelope {q n j k d : ℕ} {D p : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hq : (q : ℝ) ≤ D) (hn : (n : ℝ) ≤ D)
    (hj : (j : ℝ) ≤ D) (hk : (k : ℝ) ≤ D) (hd : (d : ℝ) ≤ D) :
    kernelGeometryLog q n j k d p ≤ kernelGeometryEnvelope D p := by
  have hi := kernelInverseLog_le_envelope hD hp hq hn hj hd
  unfold kernelGeometryLog kernelGeometryEnvelope
  gcongr

theorem kernelRowOutputLog_le_envelope {q n j k u d : ℕ} {D p : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hq : (q : ℝ) ≤ D) (hn : (n : ℝ) ≤ D)
    (hj : (j : ℝ) ≤ D) (hk : (k : ℝ) ≤ D) (hu : (u : ℝ) ≤ D)
    (hd : (d : ℝ) ≤ D) (hprofile : (probabilityProfileLipschitz : ℝ) ≤ D) :
    kernelRowOutputLog q n j k u d p ≤ kernelOutputEnvelope D p := by
  have hG := kernelGeometryLog_le_envelope hD hp hq hn hj hk hd
  have hG0 := (kernelGeometryLog_bounds q n j k d hp).1
  have hGe := kernelGeometryEnvelope_nonneg hD hp
  dsimp only [kernelRowOutputLog, kernelOutputEnvelope, affineProfileLogBound, jetOutputRadiusLog]
  gcongr

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PhysicalSupportedCubes
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

def physicalCubeParametersEquiv (X : Type*) (dim : ℕ) :
    (X → (Unit ⊕ Fin dim) → ℤ) ≃ (Fin dim → X → ℤ) × (X → ℤ) where
  toFun v := (fun i x => v x (.inr i), fun x => v x (.inl ()))
  invFun p := fun x => Sum.elim (fun _ => p.2 x) (fun i => p.1 i x)
  left_inv v := by
    funext x i
    cases i with
    | inl i => cases i; rfl
    | inr i => rfl
  right_inv p := rfl

theorem physicalCubeParametersEquiv_vertex {X : Type*} (dim : ℕ)
    (v : X → (Unit ⊕ Fin dim) → ℤ) (ω : Fin dim → Bool) :
    physicalCubeVertexValue v (Finset.univ.filter (fun i => ω i)) =
      (physicalCubeParametersEquiv X dim v).2 +
        cubeShift (physicalCubeParametersEquiv X dim v).1 ω := by
  funext x
  change v x (.inl ()) + ∑ i ∈ Finset.univ.filter (fun i => ω i), v x (.inr i) =
    v x (.inl ()) + (∑ i, if ω i then (fun x => v x (.inr i)) else 0) x
  simp only [Finset.sum_filter, Finset.sum_apply]
  apply congrArg (fun z : ℤ => v x (.inl ()) + z)
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> rfl

theorem physicalCubeParametersEquiv_support_iff {X : Type*} (dim : ℕ)
    (Q : Set (X → ℤ)) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    (∀ s : Finset (Fin dim), physicalCubeVertexValue v s ∈ Q) ↔
      ∀ ω : Fin dim → Bool, (physicalCubeParametersEquiv X dim v).2 +
        cubeShift (physicalCubeParametersEquiv X dim v).1 ω ∈ Q := by
  classical
  constructor
  · intro hv ω
    rw [← physicalCubeParametersEquiv_vertex]
    exact hv _
  · intro hv s
    have h := hv (fun i => decide (i ∈ s))
    rw [← physicalCubeParametersEquiv_vertex] at h
    simpa using h

def physicalSupportedCubeEquiv (X : Type*) (dim : ℕ) (Q : Set (X → ℤ)) :
    {v : X → (Unit ⊕ Fin dim) → ℤ // ∀ s, physicalCubeVertexValue v s ∈ Q} ≃
      SupportedCube dim Q where
  toFun v := ⟨physicalCubeParametersEquiv X dim v.val,
    (physicalCubeParametersEquiv_support_iff dim Q v.val).mp v.property⟩
  invFun p := ⟨(physicalCubeParametersEquiv X dim).symm p.val,
    (physicalCubeParametersEquiv_support_iff dim Q _).mpr (by
      simpa only [Equiv.apply_symm_apply] using p.property)⟩
  left_inv v := by apply Subtype.ext; exact Equiv.symm_apply_apply _ _
  right_inv p := by apply Subtype.ext; exact Equiv.apply_symm_apply _ _

noncomputable def physicalIntegerBoxCubes {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (dim : ℕ) : Finset (X → (Unit ⊕ Fin dim) → ℤ) :=
  Finset.univ.image (fun p : SupportedCube dim (integerBox N : Set (X → ℤ)) =>
    (physicalCubeParametersEquiv X dim).symm p.val)

theorem mem_physicalIntegerBoxCubes {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (dim : ℕ) (v : X → (Unit ⊕ Fin dim) → ℤ) :
    v ∈ physicalIntegerBoxCubes N dim ↔ ∀ s, physicalCubeVertexValue v s ∈ integerBox N := by
  classical
  constructor
  · intro hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
    exact ((physicalSupportedCubeEquiv X dim (integerBox N : Set (X → ℤ))).symm p).property
  · intro hv
    let p := physicalSupportedCubeEquiv X dim (integerBox N : Set (X → ℤ)) ⟨v, hv⟩
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, Equiv.symm_apply_apply _ _⟩

theorem physicalIntegerBoxCubes_card {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (dim : ℕ) :
    (physicalIntegerBoxCubes N dim).card = integerBoxCubeCount N dim := by
  classical
  rw [physicalIntegerBoxCubes, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, integerBoxCubeCount, Nat.card_eq_fintype_card]
  · exact (physicalCubeParametersEquiv X dim).symm.injective.comp Subtype.val_injective

theorem physicalIntegerBoxCubes_sum {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) (dim : ℕ) (φ : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) :
    (∑ v ∈ physicalIntegerBoxCubes N dim, φ v) =
      ∑ p : SupportedCube dim (integerBox N : Set (X → ℤ)),
        φ ((physicalCubeParametersEquiv X dim).symm p.val) := by
  classical
  rw [physicalIntegerBoxCubes, Finset.sum_image]
  intro p _ t _ h
  exact Subtype.ext ((physicalCubeParametersEquiv X dim).symm.injective h)

theorem physicalIntegerBoxCubes_sum_eq_count_mul_mean {X : Type*}
    [Fintype X] [DecidableEq X] (N : X → ℕ) (dim : ℕ)
    (φ : (X → (Unit ⊕ Fin dim) → ℤ) → ℂ) :
    (∑ v ∈ physicalIntegerBoxCubes N dim, φ v) =
      (integerBoxCubeCount N dim : ℂ) *
        𝔼 p : SupportedCube dim (integerBox N : Set (X → ℤ)),
          φ ((physicalCubeParametersEquiv X dim).symm p.val) := by
  rw [physicalIntegerBoxCubes_sum, integerBoxCubeCount, Nat.card_eq_fintype_card,
    ← nsmul_eq_mul, Fintype.card_smul_expect]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PositiveComparisonDataBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

noncomputable def positiveComparisonDataBudget (m q : ℕ) (p : ℝ) : ℝ :=
  (2 * p + 4) + allocatedFourierOutputBudget m (2 * p + 4) +
    allocatedFourierLogBudget m (2 * p + 4) + 3 * p + (q + 1) * (4 * p + 5) + 4

theorem positiveComparisonDataBudget_bounds (m q : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    let Q := positiveComparisonDataBudget m q p
    0 ≤ Q ∧ p ≤ Q ∧ 2 * p + 4 ≤ Q ∧
      allocatedFourierOutputBudget m (2 * p + 4) ≤ Q ∧
      allocatedFourierLogBudget m (2 * p + 4) + 3 * p + (q + 1) * (4 * p + 5) + 4 ≤ Q := by
  have hB := allocatedFourierLogBudget_nonneg m (by linarith : 0 ≤ 2 * p + 4)
  have hF : 0 ≤ allocatedFourierOutputBudget m (2 * p + 4) := by
    unfold allocatedFourierOutputBudget
    positivity
  have hL : 0 ≤ ((q : ℝ) + 1) * (4 * p + 5) := by positivity
  dsimp only [positiveComparisonDataBudget]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem exists_positiveComparisonDataBudget_bound (m q : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ p : ℝ, 0 ≤ p → positiveComparisonDataBudget m q p ≤ (p + a) ^ a := by
  obtain ⟨b, _, hb⟩ := exists_allocatedFourierOutputBudget_bound m
  obtain ⟨a, ha, haBound⟩ := exists_natPolynomial_eval_budget
    ((2 * Polynomial.X + 4) + 2 * (2 * Polynomial.X + 4 + Polynomial.C b) ^ b +
      3 * Polynomial.X + Polynomial.C (q + 1) * (4 * Polynomial.X + 5) + 4)
  refine ⟨a, ha, ?_⟩
  intro p hp
  have hP : 0 ≤ 2 * p + 4 := by linarith
  have hB := allocatedFourierLogBudget_nonneg m hP
  have hBF : allocatedFourierLogBudget m (2 * p + 4) ≤ allocatedFourierOutputBudget m (2 * p + 4) := by
    have h := (allocatedFourierOutputBudget_dominates m hP).2.2
    have hnonneg : 0 ≤ 2 * allocatedFourierLogBudget m (2 * p + 4) *
        (2 * allocatedFourierLogBudget m (2 * p + 4) + 2) ^ 4 := by positivity
    linarith
  have hpoly : (2 * p + 4) + 2 * (2 * p + 4 + b) ^ b + 3 * p +
      (q + 1 : ℕ) * (4 * p + 5) + 4 ≤ (p + a) ^ a := by
    simpa [Polynomial.eval₂_pow] using haBound p hp
  apply le_trans _ hpoly
  unfold positiveComparisonDataBudget
  have hF := hb (2 * p + 4) hP
  push_cast
  linarith

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AllocatedPositiveFourierData
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type*} [Fintype G] {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)

include hC hV in
theorem exists_allocated_positive_fourier_data (q : ℕ)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {p : ℝ} (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp p) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp p)
    (hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ p)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ p) (hn : ∀ j, (n j : ℝ) ≤ p)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp p) (hLP : (S.value : ℝ) ≤ Real.exp p)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp p) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp p) :
    let Q := positiveComparisonDataBudget m q p
    let b := allocatedFourierLogBudget m (2 * p + 4)
    ((allocatedAmbientFactorCap (G := G) B R σ S.value V : ℝ) ^
      Fintype.card (CoefficientSlot (LayerSamplerVariables G I n B) m) ≤ Real.exp b) ∧
    ∃ (F : Type) (inst : Fintype F), letI := inst
    ∃ (frequency : F → ∀ j, (LayerSamplerVariables G I n B →₀ ℕ) → J j → ℤ) (coeff : F → ℂ),
      (∀ t j d, d.degree ≤ j.val + 1 → ∀ i, |(frequency t j d i : ℝ)| ≤ Real.exp Q) ∧
      (∑ t, ‖coeff t‖) ≤ Real.exp Q ∧
      ∀ z, ‖(allocatedCoefficientDensity B U basis hb o hR hσ S z : ℂ) -
        coefficientTorusFourierSum U frequency coeff z‖ ≤ positiveProjectionAccuracy p := by
  let P := 2 * p + 4
  have hP : 0 ≤ P := by dsimp [P]; linarith
  have hpP : p ≤ P := by dsimp [P]; linarith
  have hE := Real.exp_le_exp.mpr hpP
  have hdata := allocatedCoefficient_fourier_input_budget B (J := J) R σ S.value S.positive C V
    hP (hm.trans hpP) (hK.trans hpP) hR hσ
    (fun j => (hRP j).trans hE) (fun j => (hσP j).trans hE)
    (fun j => (hcount j).trans hpP) (fun j => (hI j).trans hpP) (fun j => (hn j).trans hpP)
    (fun j => (hJ j).trans hpP) (hAP.trans hE) (hLP.trans hE)
    (fun j => (hCP j).trans hE) (fun j => (hVP j).trans hE)
  refine ⟨hdata.2.2.1, ?_⟩
  obtain ⟨F, inst, frequency, coeff, _, hfreq, hcoeff, happ⟩ :=
    exists_allocated_coefficient_uniform_fourier B U basis hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall hP (hm.trans hpP) (hK.trans hpP)
      (fun j => (hRP j).trans hE) (fun j => (hσP j).trans hE)
      (fun j => (hcount j).trans hpP) (fun j => (hI j).trans hpP) (fun j => (hn j).trans hpP)
      (fun j => (hJ j).trans hpP) (hAP.trans hE) (hLP.trans hE)
      (fun j => (hCP j).trans hE) (fun j => (hVP j).trans hE)
      (show 0 < positiveProjectionAccuracy p from Real.exp_pos _)
      (by simp only [positiveProjectionAccuracy, Real.exp_neg, inv_inv]; exact le_rfl)
  let _ := inst
  have hQ := (positiveComparisonDataBudget_bounds m q hp).2.2.2.1
  have hF := allocatedFourierOutputBudget_dominates m hP
  refine ⟨F, inst, frequency, coeff, ?_, ?_, happ⟩
  · exact fun t j d hd i => (hfreq t j d hd i).trans (Real.exp_le_exp.mpr (hF.2.1.trans hQ))
  · exact hcoeff.trans (Real.exp_le_exp.mpr (hF.2.2.trans hQ))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PhysicalDensityNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Matrix

theorem shiftedUnitProfile_eq_translate {J : Type*} [Fintype J] (a S : J → ℝ) :
    shiftedUnitProfile a S = fun x => smoothProductProfile J (x - fun j => a j / S j) := by
  funext x
  simp only [shiftedUnitProfile, affineProductProfile_eq, profileWidthFactor,
    inv_one, Finset.prod_const_one, one_mul, div_one]
  rfl

theorem selectedCoefficientDensity_shifted {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (a : J → ℝ) (v : I → ℝ) :
    selectedCoefficientDensity M s hM S P hS hP (shiftedUnitProfile a S) v =
      selectedCoefficientDensity M s hM S P hS hP (smoothProductProfile J)
        (v - normalizedIntegerColumns M S P *ᵥ (fun j => a j / S j)) := by
  rw [shiftedUnitProfile_eq_translate, selectedCoefficientDensity_input_translate]

theorem normalizedIntegerColumns_real_mulVec {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, S j ≠ 0) (a : J → ℝ) :
    normalizedIntegerColumns M S P *ᵥ (fun j => a j / S j) =
      fun i => (∑ j, (M i j : ℝ) * a j) / P i := by
  funext i
  simp only [Matrix.mulVec, dotProduct, normalizedIntegerColumns_entry_div, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hS j]

theorem normalizedIntegerColumns_residue_center {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (S : J → ℝ) (P : I → ℝ)
    (hS : ∀ j, S j ≠ 0) (r : J → ℤ) (q : ℝ) :
    normalizedIntegerColumns M S P *ᵥ (fun j => (-(r j : ℝ) / q) / S j) =
      fun i => -((M *ᵥ r) i : ℝ) / (q * P i) := by
  rw [normalizedIntegerColumns_real_mulVec M S P hS]
  funext i
  have hs : (∑ j, (M i j : ℝ) * (-(r j : ℝ) / q)) =
      (∑ j, (M i j : ℝ) * (r j : ℝ)) * (-q⁻¹) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hs]
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

theorem selectedCoefficientDensity_residue_recenter {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℤ) (s : I ↪ J) (hM : (M.submatrix id s).det ≠ 0)
    (S : J → ℝ) (P : I → ℝ) (hS : ∀ j, 0 < S j) (hP : ∀ i, 0 < P i)
    (r : J → ℤ) (q : ℝ) (v : I → ℝ) :
    selectedCoefficientDensity M s hM S P hS hP
        (shiftedUnitProfile (fun j => -(r j : ℝ) / q) S)
        (fun i => (v i - ((M *ᵥ r) i : ℝ)) / (q * P i)) =
      selectedCoefficientDensity M s hM S P hS hP (smoothProductProfile J)
        (fun i => v i / (q * P i)) := by
  rw [selectedCoefficientDensity_shifted,
    normalizedIntegerColumns_residue_center M S P (fun j => (hS j).ne') r q]
  congr 1
  funext i
  simp only [Pi.sub_apply]
  ring

end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped Matrix

variable {α K : Type*} [Fintype α] [DecidableEq α] [Fintype K] [DecidableEq K]

theorem physicalCube_normalized_scale_independent (root : K → ℤ) (D : Matrix α K ℤ)
    {W A R L : ℝ} (hW : 0 ≤ W) (hR : R ≠ 0) (hL : L ≠ 0) (hA : A = (1 + W) * R) :
    normalizedIntegerColumns (physicalCubeCoefficient root D)
        (physicalSpatialInputScale K A R) (physicalSpatialOutputScale α A R L) =
      normalizedIntegerColumns (physicalCubeCoefficient root D)
        (physicalSpatialInputScale K (1 + W) 1) (physicalSpatialOutputScale α (1 + W) 1 L) := by
  have hW' : 1 + W ≠ 0 := ne_of_gt (by linarith)
  have hA' : A ≠ 0 := by rw [hA]; exact mul_ne_zero hW' hR
  rw [physicalCube_normalized_columns root D hA' hR hL,
    physicalCube_normalized_columns root D hW' one_ne_zero hL]
  ext i k
  cases i <;> cases k <;> simp only
  rw [hA]
  field_simp

noncomputable def fixedPhysicalSpatialDensity (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K)
    (hp : ((physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s)).det ≠ 0)
    {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L) : ((Unit ⊕ α) → ℝ) → ℝ :=
  selectedCoefficientDensity (physicalCubeCoefficient root D) (physicalCubePivotIndex s) hp
    (physicalSpatialInputScale K (1 + W) 1) (physicalSpatialOutputScale α (1 + W) 1 L)
    (physicalSpatialInputScale_pos K (by linarith) zero_lt_one)
    (physicalSpatialOutputScale_pos α (by linarith) zero_lt_one hL) (smoothProductProfile (Option K))

theorem trimmedSpatialDensity_eq_fixed (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K)
    (hp : ((physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s)).det ≠ 0)
    {X : Type*} {W τ L : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hL : 0 < L)
    (N q : X → ℕ) (d : X) (hN : 0 < N d) (hq : 0 < q d)
    (hi : ∀ k, 0 < physicalSpatialInputScale K (trimmedSpatialRootScale τ N q d)
      (trimmedSpatialSlopeScale W τ N q d) k)
    (ho : ∀ i, 0 < physicalSpatialOutputScale α (trimmedSpatialRootScale τ N q d)
      (trimmedSpatialSlopeScale W τ N q d) L i) :
    selectedCoefficientDensity (physicalCubeCoefficient root D) (physicalCubePivotIndex s) hp
        (physicalSpatialInputScale K (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d))
        (physicalSpatialOutputScale α (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d) L)
        hi ho (smoothProductProfile (Option K)) = fixedPhysicalSpatialDensity root D s hp hW hL := by
  apply selectedCoefficientDensity_normalized_congr
  exact physicalCube_normalized_scale_independent root D hW
    (trimmedSpatial_scales_pos hW hτ N q d hN hq).2.ne' hL.ne' (trimmedSpatial_scale_ratio hW N q d)

omit [Fintype α] [DecidableEq α] in
theorem trimmedSpatialOutputScale_residue_cancel {X : Type*} {W τ L : ℝ}
    (N q : X → ℕ) (d : X) (hq : 0 < q d) (i : Unit ⊕ α) :
    (q d : ℝ) * physicalSpatialOutputScale α (trimmedSpatialRootScale τ N q d)
        (trimmedSpatialSlopeScale W τ N q d) L i =
      physicalSpatialOutputScale α (τ * (N d : ℝ) / 8)
        (τ * (N d : ℝ) / (8 * (1 + W))) L i := by
  have hq' : (q d : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hq)
  cases i <;> simp only [physicalSpatialOutputScale, Sum.elim_inl, Sum.elim_inr,
    trimmedSpatialRootScale, trimmedSpatialSlopeScale] <;> field_simp

theorem trimmedSpatialDensity_residue_fixed (root : K → ℤ) (D : Matrix α K ℤ) (s : α ↪ K)
    (hp : ((physicalCubeCoefficient root D).submatrix id (physicalCubePivotIndex s)).det ≠ 0)
    {X : Type*} {W τ L : ℝ} (hW : 0 ≤ W) (hτ : 0 < τ) (hL : 0 < L)
    (N q : X → ℕ) (d : X) (hN : 0 < N d) (hq : 0 < q d)
    (hi : ∀ k, 0 < physicalSpatialInputScale K (trimmedSpatialRootScale τ N q d)
      (trimmedSpatialSlopeScale W τ N q d) k)
    (ho : ∀ i, 0 < physicalSpatialOutputScale α (trimmedSpatialRootScale τ N q d)
      (trimmedSpatialSlopeScale W τ N q d) L i)
    (r : Option K → ℤ) (v : (Unit ⊕ α) → ℝ) :
    selectedCoefficientDensity (physicalCubeCoefficient root D) (physicalCubePivotIndex s) hp
        (physicalSpatialInputScale K (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d))
        (physicalSpatialOutputScale α (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d) L)
        hi ho (shiftedUnitProfile (fun k => -(r k : ℝ) / q d)
          (physicalSpatialInputScale K (trimmedSpatialRootScale τ N q d) (trimmedSpatialSlopeScale W τ N q d)))
        (fun i => (v i - ((physicalCubeCoefficient root D *ᵥ r) i : ℝ)) /
          ((q d : ℝ) * physicalSpatialOutputScale α (trimmedSpatialRootScale τ N q d)
            (trimmedSpatialSlopeScale W τ N q d) L i)) =
      fixedPhysicalSpatialDensity root D s hp hW hL
        (fun i => v i / physicalSpatialOutputScale α (τ * (N d : ℝ) / 8)
          (τ * (N d : ℝ) / (8 * (1 + W))) L i) := by
  rw [selectedCoefficientDensity_residue_recenter,
    trimmedSpatialDensity_eq_fixed root D s hp hW hτ hL N q d hN hq hi ho]
  congr 1
  funext i
  rw [trimmedSpatialOutputScale_residue_cancel N q d hq]

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PositivePhysicalProjectionError
noncomputable section
namespace OAI

section

namespace Erdos3.BooleanCubeKernel

open VectorPolynomial

variable {I K F : Type*} [Fintype I] [Fintype K] [Fintype F] {m q : ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (root : K → ℤ) (difference : Fin q → K → ℤ) (D : ℕ)
variable (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
variable (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
variable (hm : ∀ j d, coefficients (p j) d ∈ U j)
variable (frequency : F → ∀ j, (K →₀ ℕ) → J j → ℤ) (c : F → ℂ)
variable (test : Finset (Fin q) → (I → ℝ) → ℂ) (htest : ∀ s v, ‖test s v‖ ≤ 1)
variable (base : I → ℤ) (modulus : I → ℕ)
variable (T : Finset (ColumnResiduePattern (Option K) I modulus))
variable (V : Option K × I → ℝ) (hV : ∀ z, 0 < V z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight modulus T V z)

local notation "frame" => (fun z : Option K × I → ℤ => fun k i => (z (k, i) : ℝ))
local notation "output" => physicalCubeRootDifferences root (Matrix.of difference) base
local notation "law" => selectedResidueSmoothPMF modulus T V hV hZ

include hp htest in
theorem selectedResidue_positive_density_projection_error
    (density : CoefficientTorus (K := K) U → ℝ)
    (f : EuclideanJetLayers U (fun j : Fin m => BoundedBooleanJet (Fin q) (j.val + 1)) → ℝ)
    {η δ : ℝ} (hη : 0 ≤ η)
    (happrox : ∀ x, ‖(density x : ℂ) - coefficientTorusFourierSum U frequency c x‖ ≤ η) :
    let pa := fun j => translate (fun i => (base i : ℝ)) (p j)
    let hma := fun j => coefficients_translate_mem (U j) (fun i => (base i : ℝ)) (p j) (hm j)
    ∀ (_hpositive : ∀ z, ‖affineCubeFourierProjection U root difference frequency pa c (frame z) -
      (f (euclideanCoefficientJetMap U root (Matrix.of difference)
        (fun j => (Subtype.val : BoundedBooleanJet (Fin q) (j.val + 1) → Finset (Fin q)))
        (affineCoefficientCoverSample U pa hma D (frame z))) : ℂ)‖ ≤ η)
    (_hprojection :
      ‖(∑' z, ((law z).toReal : ℂ) * (physicalCubeSiteTest test (output z) *
        affineCubeFourierSum frequency pa c (frame z))) -
        ∑' z, ((law z).toReal : ℂ) * (physicalCubeSiteTest test (output z) *
          affineCubeFourierProjection U root difference frequency pa c (frame z))‖ ≤ δ),
    ‖(∑' z, ((law z).toReal : ℂ) * (physicalCubeSiteTest test (output z) *
      (density (affineSampleCoefficientTorus U pa hma (frame z)) : ℂ))) -
      ∑' z, ((law z).toReal : ℂ) * physicalCubePositiveTest U D p hm f test (output z)‖ ≤ 2 * η + δ := by
  intro pa hma hpositive hprojection
  have hpa (j) : DegreeLE (1 : I → ℕ) (j.val + 1) (pa j) :=
    degreeLE_translate (1 : I → ℕ) (fun _ => by norm_num) _ (p j) (hp j)
  have happ (z) : ‖(density (affineSampleCoefficientTorus U pa hma (frame z)) : ℂ) -
      affineCubeFourierSum frequency pa c (frame z)‖ ≤ η := by
    have h := happrox (affineSampleCoefficientTorus U pa hma (frame z))
    rw [coefficientTorusFourierSum_sample U frequency c pa hpa hma (frame z)] at h
    exact h
  have hpos (z) : ‖affineCubeFourierProjection U root difference frequency pa c (frame z) -
      (f (physicalCubeEuclideanSample U D p hm (output z)) : ℂ)‖ ≤ η := by
    have h := hpositive z
    rw [coefficientCoverSample_physicalJet U root difference D p hp hm base z] at h
    exact h
  exact selectedResidueSmoothPMF_projection_approximation modulus T V hV hZ
    (fun z => physicalCubeSiteTest test (output z))
    (fun z => (density (affineSampleCoefficientTorus U pa hma (frame z)) : ℂ))
    (fun z => affineCubeFourierSum frequency pa c (frame z))
    (fun z => affineCubeFourierProjection U root difference frequency pa c (frame z))
    (fun z => (f (physicalCubeEuclideanSample U D p hm (output z)) : ℂ))
    hη (fun z _ => physicalCubeSiteTest_norm_le test htest (output z))
    (fun z _ => happ z) (fun z _ => hpos z) hprojection

end Erdos3.BooleanCubeKernel

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.WeightedSupportedComplexMixture
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

theorem fiberComplexMean_zero (p : FiniteProbabilityWeights X) (F : X → R) (r : R)
    (hr : (p.fiberLaw F).weight r = 0) (f : X → ℂ) : p.fiberComplexMean F r f = 0 := by
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  calc
    ‖p.fiberComplexMean F r f‖ ≤ p.mean (fun x => ‖if F x = r then f x else 0‖) :=
      p.norm_complexMean_le_mean_norm _
    _ = p.fiberMean F r (fun x => ‖f x‖) := by
      unfold fiberMean
      apply congrArg p.mean
      funext x
      by_cases hx : F x = r <;> simp [hx]
    _ = 0 := p.fiberMean_zero F r hr _

theorem fiberComplexMean_condition_error (p : FiniteProbabilityWeights X) (F : X → R) (r : R)
    (f : X → ℂ) {target : ℂ} {ε : ℝ}
    (he : ∀ hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r)),
      ‖(p.condition _ hr).complexMean f - target‖ ≤ ε) :
    ‖p.fiberComplexMean F r f - ((p.fiberLaw F).weight r : ℂ) * target‖ ≤
      (p.fiberLaw F).weight r * ε := by
  by_cases hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))
  · rw [p.fiberComplexMean_eq_condition F r f hr, p.fiberLaw_weight_eq_mass,
      ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.mass_nonneg _)]
    exact mul_le_mul_of_nonneg_left (he hr) (p.mass_nonneg _)
  · have hz : (p.fiberLaw F).weight r = 0 := by
      rw [p.fiberLaw_weight_eq_mass]
      exact le_antisymm (le_of_not_gt hr) (p.mass_nonneg _)
    rw [p.fiberComplexMean_zero F r hz f, hz]
    simp

theorem complexMean_supported_fiber_error (p : FiniteProbabilityWeights X) (F : X → R)
    (f : X → ℂ) (target : R → ℂ) {ε : ℝ}
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      ‖(p.condition _ hr).complexMean f - target r‖ ≤ ε) :
    ‖p.complexMean f - (p.fiberLaw F).complexMean target‖ ≤ ε := by
  have hsplit : p.complexMean f = ∑ r, p.fiberComplexMean F r f := by
    simpa only [Finset.mem_univ, ite_true] using
      (p.sum_fiberComplexMean_on F Finset.univ f).symm
  rw [hsplit, complexMean, ← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ r, (p.fiberLaw F).weight r * ε :=
      Finset.sum_le_sum (fun r _ => p.fiberComplexMean_condition_error F r f (he r))
    _ = ε := by rw [← Finset.sum_mul, (p.fiberLaw F).total, one_mul]

omit [Fintype R] in
theorem condition_complexMean_fiber_mul (p : FiniteProbabilityWeights X) (F : X → R)
    (r : R) (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r)))
    (f : X → ℂ) (b : R → ℂ) :
    (p.condition _ hr).complexMean (fun x => b (F x) * f x) =
      b r * (p.condition _ hr).complexMean f := by
  refine ((p.condition _ hr).complexMean_congr_support ?_).trans
    ((p.condition _ hr).complexMean_mul_left (b r) f)
  intro x hx
  have hxr : F x = r := (Finset.mem_filter.mp (condition_weight_support p _ hr x hx).1).2
  rw [hxr]

theorem complexMean_supported_fiber_mul_error (p : FiniteProbabilityWeights X) (F : X → R)
    (f : X → ℂ) (target b : R → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ r, ‖b r‖ ≤ 1)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      ‖(p.condition _ hr).complexMean f - target r‖ ≤ ε) :
    ‖p.complexMean (fun x => b (F x) * f x) -
      (p.fiberLaw F).complexMean (fun r => b r * target r)‖ ≤ ε := by
  apply p.complexMean_supported_fiber_error F
  intro r hr
  rw [p.condition_complexMean_fiber_mul F r hr f b, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_left (he r hr) (norm_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right (hb r) hε).trans_eq (one_mul ε))

omit [DecidableEq X] [Fintype R] [DecidableEq R] in
theorem toPMF_bind_scaled_complexMean {Y : Type*} (p : FiniteProbabilityWeights X)
    (q : X → PMF Y) (C : ℝ) (y : Y) :
    p.complexMean (fun x => ((C * (q x y).toReal : ℝ) : ℂ)) =
      ((C * ((p.toPMF.bind q) y).toReal : ℝ) : ℂ) := by
  simp only [complexMean, toPMF_bind_toReal, mean, Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

theorem complexMean_supported_fiber_variable_error (p : FiniteProbabilityWeights X) (F : X → R)
    (f : X → ℂ) (target : R → ℂ) (error : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      ‖(p.condition _ hr).complexMean f - target r‖ ≤ error r) :
    ‖p.complexMean f - (p.fiberLaw F).complexMean target‖ ≤ (p.fiberLaw F).mean error := by
  have hsplit : p.complexMean f = ∑ r, p.fiberComplexMean F r f := by
    simpa only [Finset.mem_univ, ite_true] using
      (p.sum_fiberComplexMean_on F Finset.univ f).symm
  rw [hsplit, complexMean, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum (fun r _ => p.fiberComplexMean_condition_error F r f (he r)))

theorem complexMean_supported_fiber_weighted_error (p : FiniteProbabilityWeights X) (F : X → R)
    (f : X → ℂ) (target b : R → ℂ) {ε : ℝ}
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      ‖(p.condition _ hr).complexMean f - target r‖ ≤ ε) :
    ‖p.complexMean (fun x => b (F x) * f x) -
      (p.fiberLaw F).complexMean (fun r => b r * target r)‖ ≤
        ε * (p.fiberLaw F).mean (fun r => ‖b r‖) := by
  have h := p.complexMean_supported_fiber_variable_error F
    (fun x => b (F x) * f x) (fun r => b r * target r) (fun r => ‖b r‖ * ε) (by
      intro r hr
      rw [p.condition_complexMean_fiber_mul F r hr f b, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_left (he r hr) (norm_nonneg _))
  apply h.trans_eq
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialBoxDetection
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem exists_polynomial_box_detection.{u,v} (s : ℕ) (P : Polynomial ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
      ∀ {σ : Type v} [Fintype σ] [DecidableEq σ] {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ), 0 ≤ p →
      (Fintype.card σ : ℝ) ≤ P.eval₂ (Nat.castRingHom ℝ) p →
      ∀ (w : σ → ℕ), (∀ i, 0 < w i) →
      ∀ (T : D.Niltest w), T.ComplexityLE (P.eval₂ (Nat.castRingHom ℝ) p) →
      ∀ (a : σ → ℤ) (lengths : σ → ℕ) [∀ i, NeZero (lengths i)] (f : (σ → ℤ) → ℂ),
      (∀ x ∈ translatedIntegerBox a lengths, ‖f x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (translatedIntegerBox a lengths) f T.eval‖ →
      Real.exp (-((p + C) ^ C)) ≤ finiteSupportGowersNorm (s + 1) (translatedIntegerBox a lengths) f := by
  obtain ⟨c, _, hc⟩ := exists_boxNiltestDetection s
  let R := (Polynomial.X + P + Polynomial.C c) ^ c
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro σ _ _ L _ _ d _ _ _ _ D p hp hσ w hw T hT a lengths _ f hf hcorr
  let q := p + P.eval₂ (Nat.castRingHom ℝ) p
  have hP : 0 ≤ P.eval₂ (Nat.castRingHom ℝ) p := natPolynomial_eval_nonneg P hp
  have hq : 0 ≤ q := add_nonneg hp hP
  have hPq : P.eval₂ (Nat.castRingHom ℝ) p ≤ q := by dsimp [q]; linarith
  have hpq : p ≤ q := by dsimp [q]; linarith
  have hcorrq := (Real.exp_le_exp.mpr (neg_le_neg hpq)).trans hcorr
  have hn := hc D q hq (hσ.trans hPq) w hw T (hT.mono hPq) a lengths f hf hcorrq
  have hbudget : (q + c) ^ c ≤ (p + C) ^ C := by
    simpa [R, q, Polynomial.eval₂_pow] using hbound p hp
  exact (Real.exp_le_exp.mpr (neg_le_neg hbudget)).trans hn

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedComplexSelection
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped Classical

variable {X R : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

theorem complexMean_disintegrate_supported (p : FiniteProbabilityWeights X)
    (F : X → R) (f : X → ℂ) :
    p.complexMean f = (p.fiberLaw F).complexMean (fun r =>
      if hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r)) then
        (p.condition _ hr).complexMean f else 0) := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply p.complexMean_supported_fiber_error F
  intro r hr
  simp only [dite_eq_left hr, sub_self, norm_zero, le_refl]

theorem exists_positive_fiber_ge_complexMean_re (p : FiniteProbabilityWeights X)
    (F : X → R) (f : X → ℂ) :
    ∃ (r : R) (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      (p.complexMean f).re ≤ ((p.condition _ hr).complexMean f).re := by
  rw [p.complexMean_disintegrate_supported F f]
  obtain ⟨r, hr, hv⟩ := (p.fiberLaw F).exists_positive_weight_ge_complexMean_re
    (fun r => if hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r)) then
      (p.condition _ hr).complexMean f else 0)
  rw [p.fiberLaw_weight_eq_mass] at hr
  exact ⟨r, hr, by simpa only [dite_eq_left hr] using hv⟩

omit [DecidableEq X] in
theorem exists_good_ge_complexMean_re_sub_bad [DecidableEq X] (p : FiniteProbabilityWeights X)
    (Good : X → Prop) (f : X → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    {δ η : ℝ} (hδ : 0 < δ) (hbad : p.eventProbability (fun x => ¬Good x) ≤ η)
    (hlarge : δ + η ≤ (p.complexMean f).re) :
    ∃ x, 0 < p.weight x ∧ Good x ∧ δ ≤ (f x).re := by
  have herr := p.complexMean_goodPart_comparison Good f (fun x _ => f x)
    (show (0 : ℝ) ≤ 0 from le_rfl) hf (fun _ _ => by simp)
  rw [zero_add] at herr
  have hre := (Complex.re_le_norm _).trans (herr.trans hbad)
  rw [Complex.sub_re] at hre
  have hgood : δ ≤ (p.complexMean (fun x => if _ : Good x then f x else 0)).re := by
    linarith only [hre, hlarge]
  obtain ⟨x, hx, hv⟩ := p.exists_positive_weight_ge_complexMean_re
    (fun x => if _ : Good x then f x else 0)
  have hselected := hgood.trans hv
  by_cases hg : Good x
  · exact ⟨x, hx, hg, by simpa only [dite_eq_left hg] using hselected⟩
  · simp only [dite_eq_right hg, Complex.zero_re] at hselected
    exact (not_le_of_gt hδ hselected).elim

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCubePlateauSite
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {B α T : Type*} [Fintype B] [DecidableEq B] [Fintype α] [DecidableEq α]
variable {n K M : ℕ} [NeZero M]
variable (s : B → Fin (n + 1) → NormalizedScalarCubeSource α)
variable (u : B → Fin (n + 1) → Option α → ℤ) (v : B → Fin (n + 1) → Option α → ℕ)

noncomputable def affineCubePlateauCoefficient (K M : ℕ) (rows : Finset (Finset α))
    (k : rows → Fin M) : ℂ :=
  ((K : ℂ) / M) ^ rows.card * ∏ b, affineWeightedCubeGridCoefficient (s b) (fun j i => (u b j i : ℝ)) (v b) M rows k

omit [NeZero M] [DecidableEq B] in
theorem affineCubePlateauCoefficient_sum_le (rows : Finset (Finset α))
    (F : Finset (rows → Fin M)) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, affineWeightedCubeGridCoefficient (s b) (fun j i => (u b j i : ℝ)) (v b) M rows k‖) ≤ C) :
    (∑ k : F, ‖affineCubePlateauCoefficient s u v K M rows k‖) ≤ C := by
  rw [← Finset.sum_subtype F (fun _ => Iff.rfl)
    (fun k => ‖affineCubePlateauCoefficient s u v K M rows k‖)]
  simp only [affineCubePlateauCoefficient, norm_mul, norm_pow, norm_div,
    Complex.norm_natCast, ← Finset.mul_sum]
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  apply (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_univ_sum_of_nonneg (fun _ => norm_nonneg _)).trans hcap) (by positivity)).trans
  exact mul_le_of_le_one_left hC hscale

variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]

theorem affineCubePlateauMixture_model
    (p : PMF T) (hK : 0 < K) (H : ℝ) (rows : Finset (Finset α))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K)
    (shift : T → rows → ℤ) (z : rows → ℤ) :
    (∫ zeta, affineCubePlateauApproximation s u v K H rows (shift zeta) z F ∂p.toMeasure) =
      finiteResidueModeModel (fun k : F => D k) (fun k => a k)
        (fun k => affineCubePlateauCoefficient s u v K M rows k)
        (fun k => plateauModeMixture p H (D k) K (a k) (ω k) shift)
        (fun k => integerGridResidue (D k) z) (fun t => (z t : ℝ) / K) := by
  rw [affineCubePlateauMixture_expansion s u v p hK H rows shift z F D a ω hfreq]
  let term (k : rows → Fin M) := affineCubePlateauCoefficient s u v K M rows k *
    (star (rationalGridPhase (D k) (a k) (integerGridResidue (D k) z)) *
      plateauModeMixture p H (D k) K (a k) (ω k) shift (fun t => (z t : ℝ) / K))
  calc
    _ = ∑ k ∈ F, term k := by
      simp only [term, affineCubePlateauCoefficient, Finset.mul_sum, mul_assoc]
    _ = ∑ k : F, term k := Finset.sum_subtype F (fun _ => Iff.rfl) term
    _ = _ := rfl

theorem exists_affineCube_plateau_site_approximation
    (p : PMF T) (hK : 0 < K) (H : ℝ) (rows : Finset (Finset α))
    (F : Finset (rows → Fin M)) (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K)
    (shift : T → rows → ℤ) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, affineWeightedCubeGridCoefficient (s b) (fun j i => (u b j i : ℝ)) (v b) M rows k‖) ≤ C)
    (W : ℝ≥0) (hW : ∀ k ∈ F, ∀ t, |ω k t| ≤ W)
    {R δ P : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hδP : (δ / (C + 1))⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ N : F → ℕ, (∀ k, (N k : ℝ) ≤ Real.exp (4 * P + 8)) ∧
      (Fintype.card (PlateauSiteIndex α F N) : ℝ) ≤
        F.card * Real.exp (Fintype.card (Finset α) * (4 * P + 8)) ∧
      ∃ (β : PlateauSiteIndex α F N → ℂ)
        (f : (k : PlateauSiteIndex α F N) → Finset α → ZMod (D k.1) → ℝ → ℂ),
        (∑ k, ‖β k‖) ≤ C * Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P) ∧
        (∀ k u r x, ‖f k u r x‖ ≤ 1) ∧
        (∀ k u r, LipschitzWith ⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ (f k u r)) ∧
        ∀ y : Finset α → ℤ, (∀ u, |(y u : ℝ) / K| ≤ R) →
          ‖(∫ zeta, affineCubePlateauApproximation s u v K H rows (shift zeta)
                (fun t => booleanCoefficient y t) F ∂p.toMeasure) -
            ∑ k, β k * ∏ u, f k u (y u : ZMod (D k.1)) ((y u : ℝ) / K)‖ ≤ δ := by
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  have htol : 0 < δ / (C + 1) := div_pos hδ (by positivity)
  obtain ⟨N, hN, hcard, β, f, hβ, hf, hLf, he⟩ :=
    exists_integer_plateau_sum_site_approximation p H K rows (fun k : F => D k)
      (fun k => a k) (fun k => ω k) shift
      (fun k => affineCubePlateauCoefficient s u v K M rows k)
      (affineCubePlateauCoefficient_sum_le s u v rows F hscale hcap)
      W (fun k => hW k k.property) hR htol hP hRP hδP hLP
  refine ⟨N, hN, ?_, β, f, hβ, hf, hLf, ?_⟩
  · simpa only [Fintype.card_coe] using hcard
  · intro y hy
    rw [affineCubePlateauMixture_model s u v p hK H rows F D a ω hfreq shift]
    apply (he y hy).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < C + 1)).mpr
    nlinarith only [hC, hδ]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineModeratePlateauSite
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators Classical NNReal

variable {B α T : Type*} [Fintype B] [Fintype α] [DecidableEq α]
variable [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
variable {b K M : ℕ} [NeZero M]

theorem exists_weighted_affine_plateau_site_approximation
    (c : B → NormalizedScalarCubeSource Empty) (s : B → Fin b → NormalizedScalarCubeSource α)
    (u : B → Fin b → Option α → ℤ) (v : B → Fin b → Option α → ℕ)
    (offset : B → ℤ) (p : PMF T) (hK : 0 < K) (H : ℝ)
    (rows : Finset (Finset α)) (F : Finset (rows → Fin M))
    (D : (rows → Fin M) → ℕ) [∀ k, NeZero (D k)]
    (a : (rows → Fin M) → rows → ℤ) (ω : (rows → Fin M) → rows → ℝ)
    (hfreq : ∀ k ∈ F, ∀ t, ((k t).val : ℝ) / M = (a k t : ℝ) / D k + ω k t / K)
    (shift : T → rows → ℤ) (hscale : ((K : ℝ) / M) ^ rows.card ≤ 1) {C : ℝ}
    (hcap : (∑ k, ‖∏ b, weightedAffineModerateGridCoefficient (c b) (s b) (fun j i => (u b j i : ℝ)) (v b) (offset b : ℝ) M rows k‖) ≤ C)
    (W : ℝ≥0) (hW : ∀ k ∈ F, ∀ t, |ω k t| ≤ W)
    {R δ P : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hP : 0 ≤ P)
    (hRP : R ≤ Real.exp P) (hδP : (δ / (C + 1))⁻¹ ≤ Real.exp P)
    (hLP : ((CircleFourier.characterLipConstant * (rows.card * W) + 4) *
      (2 : ℝ≥0) ^ Fintype.card α : ℝ≥0) ≤ Real.exp P) :
    ∃ n : F → ℕ, (∀ k, (n k : ℝ) ≤ Real.exp (4 * P + 8)) ∧
      (Fintype.card (PlateauSiteIndex α F n) : ℝ) ≤
        F.card * Real.exp (Fintype.card (Finset α) * (4 * P + 8)) ∧
      ∃ (β : PlateauSiteIndex α F n → ℂ)
        (f : (k : PlateauSiteIndex α F n) → Finset α → ZMod (D k.1) → ℝ → ℂ),
        (∑ k, ‖β k‖) ≤ C * Real.exp (Fintype.card (Finset α) * (4 * P + 8) + P) ∧
        (∀ k u r x, ‖f k u r x‖ ≤ 1) ∧
        (∀ k u r, LipschitzWith ⟨Real.exp (1 + 6 * P + 12), Real.exp_nonneg _⟩ (f k u r)) ∧
        ∀ y : Finset α → ℤ, (∀ u, |(y u : ℝ) / K| ≤ R) →
          ‖(∫ zeta, weightedAffineModeratePlateauApproximation c s u v offset K H rows (shift zeta)
                (fun t => booleanCoefficient y t) F ∂p.toMeasure) -
            ∑ k, β k * ∏ u, f k u (y u : ZMod (D k.1)) ((y u : ℝ) / K)‖ ≤ δ := by
  have hC : 0 ≤ C := (Finset.sum_nonneg (fun _ _ => norm_nonneg _)).trans hcap
  have htol : 0 < δ / (C + 1) := div_pos hδ (by positivity)
  obtain ⟨n, hn, hcard, β, f, hβ, hf, hLf, he⟩ :=
    exists_integer_plateau_sum_site_approximation p H K rows (fun k : F => D k)
      (fun k => a k) (fun k => ω k) shift
      (fun k => weightedAffinePlateauModeCoefficient c s u v offset K M rows k)
      (weightedAffinePlateauModeCoefficient_sum_le c s u v offset rows F hscale hcap)
      W (fun k => hW k k.property) hR htol hP hRP hδP hLP
  refine ⟨n, hn, ?_, β, f, hβ, hf, hLf, ?_⟩
  · simpa only [Fintype.card_coe] using hcard
  · intro y hy
    rw [weightedAffinePlateauModeModel_grid_value c s u v offset p hK H rows F D a ω hfreq shift]
    apply (he y hy).trans
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < C + 1)).mpr
    nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedFiberApproximation
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory
open scoped BigOperators

variable {X Y : Type*} [Fintype X] [MeasurableSpace Y]

theorem complexMean_integrable_of_support (p : FiniteProbabilityWeights X)
    (μ : Measure Y) (f : Y → X → ℂ)
    (hf : ∀ x, p.weight x ≠ 0 → Integrable (fun y => f y x) μ) :
    Integrable (fun y => p.complexMean (f y)) μ := by
  apply integrable_finsetSum
  intro x _
  by_cases hx : p.weight x = 0
  · simp only [hx, Complex.ofReal_zero, zero_mul, integrable_fun_zero]
  · exact (hf x hx).const_mul (p.weight x : ℂ)

theorem integral_complexMean_of_support (p : FiniteProbabilityWeights X)
    (μ : Measure Y) (f : Y → X → ℂ)
    (hf : ∀ x, p.weight x ≠ 0 → Integrable (fun y => f y x) μ) :
    (∫ y, p.complexMean (f y) ∂μ) = p.complexMean (fun x => ∫ y, f y x ∂μ) := by
  have hi (x : X) : Integrable (fun y => (p.weight x : ℂ) * f y x) μ := by
    by_cases hx : p.weight x = 0
    · simp only [hx, Complex.ofReal_zero, zero_mul, integrable_fun_zero]
    · exact (hf x hx).const_mul (p.weight x : ℂ)
  unfold complexMean
  rw [integral_finsetSum _ (fun x _ => hi x)]
  simp only [integral_const_mul]

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory
open scoped BigOperators Classical

variable {X R Y : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
variable [MeasurableSpace Y]

theorem complexMean_supported_fiber_l1_error (p : FiniteProbabilityWeights X) (F : X → R)
    (μ : Measure Y) (f : X → Y → ℂ) (target : R → Y → ℂ) (ε : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      Integrable (fun y => (p.condition _ hr).complexMean (fun x => f x y) - target r y) μ ∧
      (∫ y, ‖(p.condition _ hr).complexMean (fun x => f x y) - target r y‖ ∂μ) ≤ ε r) :
    Integrable (fun y => p.complexMean (fun x => f x y) - (p.fiberLaw F).complexMean (fun r => target r y)) μ ∧
      (∫ y, ‖p.complexMean (fun x => f x y) - (p.fiberLaw F).complexMean (fun r => target r y)‖ ∂μ) ≤
        (p.fiberLaw F).mean ε := by
  let w := p.fiberLaw F
  let D (r : R) (y : Y) : ℂ := p.fiberComplexMean F r (fun x => f x y) - (w.weight r : ℂ) * target r y
  have hD (r : R) : Integrable (D r) μ ∧ (∫ y, ‖D r y‖ ∂μ) ≤ w.weight r * ε r := by
    by_cases hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))
    · have hw : w.weight r = p.mass (Finset.univ.filter (fun x => F x = r)) :=
        p.fiberLaw_weight_eq_mass F r
      have hEq : D r = fun y => (w.weight r : ℂ) *
          ((p.condition _ hr).complexMean (fun x => f x y) - target r y) := by
        funext y
        dsimp only [D]
        rw [p.fiberComplexMean_eq_condition F r _ hr, ← hw, mul_sub]
      rw [hEq]
      refine ⟨(he r hr).1.const_mul (w.weight r : ℂ), ?_⟩
      simp_rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (w.nonneg r)]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (he r hr).2 (w.nonneg r)
    · have hz : w.weight r = 0 := by
        rw [p.fiberLaw_weight_eq_mass]
        exact le_antisymm (le_of_not_gt hr) (p.mass_nonneg _)
      have hEq : D r = fun _ => 0 := by
        funext y
        dsimp only [D]
        rw [p.fiberComplexMean_zero F r hz, hz, Complex.ofReal_zero, zero_mul, sub_zero]
      rw [hEq]
      constructor
      · exact integrable_fun_zero Y ℂ μ
      · simp only [norm_zero, integral_zero, hz, zero_mul, le_refl]
  have hEq : (fun y => p.complexMean (fun x => f x y) - w.complexMean (fun r => target r y)) =
      (fun y => ∑ r, D r y) := by
    funext y
    have hs : p.complexMean (fun x => f x y) = ∑ r, p.fiberComplexMean F r (fun x => f x y) := by
      simpa only [Finset.mem_univ, ite_true] using
        (p.sum_fiberComplexMean_on F Finset.univ (fun x => f x y)).symm
    rw [hs]
    change (∑ r, p.fiberComplexMean F r (fun x => f x y)) -
      (∑ r, (w.weight r : ℂ) * target r y) = ∑ r, D r y
    rw [← Finset.sum_sub_distrib]
  change Integrable (fun y => p.complexMean (fun x => f x y) - w.complexMean (fun r => target r y)) μ ∧
    (∫ y, ‖p.complexMean (fun x => f x y) - w.complexMean (fun r => target r y)‖ ∂μ) ≤ w.mean ε
  have hpoint (y : Y) := congrFun hEq y
  simp_rw [hpoint]
  have hi : Integrable (fun y => ∑ r, D r y) μ := integrable_finsetSum _ (fun r _ => (hD r).1)
  have hn : Integrable (fun y => ∑ r, ‖D r y‖) μ := integrable_finsetSum _ (fun r _ => (hD r).1.norm)
  refine ⟨hi, ?_⟩
  calc
    (∫ y, ‖∑ r, D r y‖ ∂μ) ≤ ∫ y, ∑ r, ‖D r y‖ ∂μ :=
      integral_mono hi.norm hn (fun y => norm_sum_le _ _)
    _ = ∑ r, ∫ y, ‖D r y‖ ∂μ := integral_finsetSum _ (fun r _ => (hD r).1.norm)
    _ ≤ ∑ r, w.weight r * ε r := Finset.sum_le_sum (fun r _ => (hD r).2)
    _ = w.mean ε := rfl

theorem complexMean_supported_fiber_l1_error_uniform (p : FiniteProbabilityWeights X) (F : X → R)
    (μ : Measure Y) (f : X → Y → ℂ) (target : R → Y → ℂ) {ε : ℝ}
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      Integrable (fun y => (p.condition _ hr).complexMean (fun x => f x y) - target r y) μ ∧
      (∫ y, ‖(p.condition _ hr).complexMean (fun x => f x y) - target r y‖ ∂μ) ≤ ε) :
    Integrable (fun y => p.complexMean (fun x => f x y) - (p.fiberLaw F).complexMean (fun r => target r y)) μ ∧
      (∫ y, ‖p.complexMean (fun x => f x y) - (p.fiberLaw F).complexMean (fun r => target r y)‖ ∂μ) ≤ ε := by
  simpa only [(p.fiberLaw F).mean_const] using p.complexMean_supported_fiber_l1_error F μ f target (fun _ => ε) he

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory
open scoped Classical

variable {X R Y : Type*} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
variable [MeasurableSpace Y]

omit [Fintype R] [MeasurableSpace Y] in
theorem exists_mem_positive_fiber (p : FiniteProbabilityWeights X) (F : X → R) (r : R)
    (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))) : ∃ x, F x = r := by
  obtain ⟨x, hx⟩ := (p.condition _ hr).exists_weight_pos
  exact ⟨x, (Finset.mem_filter.mp (condition_weight_support p _ hr x hx.ne').1).2⟩

theorem exists_supported_fiber_l1_approximation
    (p : FiniteProbabilityWeights X) (F : X → R) (μ : Measure Y)
    (f : X → Y → ℂ) (ε : R → ℝ) (Spec : R → (Y → ℂ) → Prop)
    (hlocal : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      ∃ g : Y → ℂ, Spec r g ∧ Measurable g ∧
        Integrable (fun y => (p.condition _ hr).complexMean (fun x => f x y) - g y) μ ∧
        (∫ y, ‖(p.condition _ hr).complexMean (fun x => f x y) - g y‖ ∂μ) ≤ ε r) :
    ∃ target : R → Y → ℂ,
      (∀ r, Measurable (target r)) ∧
      (∀ r, 0 < p.mass (Finset.univ.filter (fun x => F x = r)) → Spec r (target r)) ∧
      Integrable (fun y => p.complexMean (fun x => f x y) - (p.fiberLaw F).complexMean (fun r => target r y)) μ ∧
      (∫ y, ‖p.complexMean (fun x => f x y) - (p.fiberLaw F).complexMean (fun r => target r y)‖ ∂μ) ≤
        (p.fiberLaw F).mean ε := by
  let target (r : R) : Y → ℂ := if hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))
    then Classical.choose (hlocal r hr) else fun _ => 0
  have ht (r : R) (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))) :
      Spec r (target r) ∧ Measurable (target r) ∧
        Integrable (fun y => (p.condition _ hr).complexMean (fun x => f x y) - target r y) μ ∧
        (∫ y, ‖(p.condition _ hr).complexMean (fun x => f x y) - target r y‖ ∂μ) ≤ ε r := by
    simpa only [target, dite_eq_left hr] using Classical.choose_spec (hlocal r hr)
  refine ⟨target, ?_, fun r hr => (ht r hr).1, ?_⟩
  · intro r
    by_cases hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))
    · exact (ht r hr).2.1
    · simpa only [target, dite_eq_right hr] using (measurable_const : Measurable (fun _ : Y => (0 : ℂ)))
  · exact p.complexMean_supported_fiber_l1_error F μ f target ε (fun r hr => (ht r hr).2.2)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ConditionalWindowIntegral
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory
open scoped BigOperators Classical

theorem toPMF_bind_zero_component {Ω X : Type*} [Fintype Ω]
    (p : FiniteProbabilityWeights Ω) (K : Ω → PMF X) (a : Ω)
    (ha : p.weight a ≠ 0) (x : X) (hx : p.toPMF.bind K x = 0) : K a x = 0 := by
  by_contra hk
  have hp : p.toPMF a ≠ 0 := by
    intro h
    apply ha
    rw [← p.toPMF_toReal a, h, ENNReal.toReal_zero]
  exact ((PMF.mem_support_bind_iff p.toPMF K x).mpr ⟨a, hp, hk⟩) hx

theorem conditional_window_weighted_integral_error
    {Ω R X Y : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype R] [DecidableEq R]
    [Countable X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y]
    (p : FiniteProbabilityWeights Ω) (F : Ω → R) (K : Ω → PMF X)
    (W : Finset X) (g : R → X → ℂ) (μ : Measure Y) (z : Y → X) (w : R → Y → ℂ)
    (hz : Measurable z) {N ε : ℝ} (hN : 0 < N)
    (hw : ∀ r, Measurable (w r))
    (hzero : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun a => F a = r))) x,
      x ∉ W → ((p.condition _ hr).toPMF.bind K x = 0 ∧ g r x = 0))
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun a => F a = r))) x,
      ‖(N : ℂ) * (((p.condition _ hr).toPMF.bind K x).toReal : ℂ) - g r x‖ ≤ ε)
    (hweight : ∀ r, 0 < p.mass (Finset.univ.filter (fun a => F a = r)) →
      Integrable (fun y => if z y ∈ W then ‖w r y‖ else 0) μ) :
    ‖p.complexMean (fun a => ∫ y, w (F a) y * ((K a (z y)).toReal : ℂ) ∂μ) -
      (p.fiberLaw F).complexMean (fun r => ∫ y, w r y * g r (z y) ∂μ) / (N : ℂ)‖ ≤
      (ε / N) * (p.fiberLaw F).mean (fun r => ∫ y, if z y ∈ W then ‖w r y‖ else 0 ∂μ) := by
  have hdiv : (p.fiberLaw F).complexMean
      (fun r => (∫ y, w r y * g r (z y) ∂μ) / (N : ℂ)) =
      (p.fiberLaw F).complexMean (fun r => ∫ y, w r y * g r (z y) ∂μ) / (N : ℂ) := by
    simp only [complexMean, Finset.sum_div, mul_div_assoc]
  rw [← hdiv, ← (p.fiberLaw F).mean_const_mul]
  apply p.complexMean_supported_fiber_variable_error F
  intro r hr
  let c : FiniteProbabilityWeights Ω := p.condition (Finset.univ.filter (fun a => F a = r)) hr
  have hi (a : Ω) (ha : c.weight a ≠ 0) :
      Integrable (fun y => w r y * ((K a (z y)).toReal : ℂ)) μ := by
    apply finite_window_weighted_integrable W (fun x => ((K a x).toReal : ℂ)) μ z (w r) hz (hw r)
    · intro x hx
      rw [c.toPMF_bind_zero_component K a ha x (hzero r hr x hx).1,
        ENNReal.toReal_zero, Complex.ofReal_zero]
    · exact hweight r hr
  have hsplit : c.complexMean (fun a => ∫ y, w (F a) y * ((K a (z y)).toReal : ℂ) ∂μ) =
      ∫ y, w r y * ((c.toPMF.bind K (z y)).toReal : ℂ) ∂μ := by
    calc
      _ = c.complexMean (fun a => ∫ y, w r y * ((K a (z y)).toReal : ℂ) ∂μ) := by
        apply c.complexMean_congr_support
        intro a ha
        have har : F a = r := (Finset.mem_filter.mp (condition_weight_support p _ hr a ha).1).2
        rw [har]
      _ = ∫ y, c.complexMean (fun a => w r y * ((K a (z y)).toReal : ℂ)) ∂μ :=
        (c.integral_complexMean_of_support μ _ hi).symm
      _ = _ := by
        apply integral_congr_ae
        apply ae_of_all
        intro y
        change c.complexMean (fun a => w r y * ((K a (z y)).toReal : ℂ)) =
          w r y * ((c.toPMF.bind K (z y)).toReal : ℂ)
        rw [c.complexMean_mul_left, c.complexMean_ofReal, ← c.toPMF_bind_toReal]
  rw [hsplit]
  apply finite_window_weighted_integral_error W
    (fun x => ((c.toPMF.bind K x).toReal : ℂ)) (g r) μ z (w r) hz (hw r) hN
  · intro x hx
    refine ⟨?_, (hzero r hr x hx).2⟩
    rw [(hzero r hr x hx).1, ENNReal.toReal_zero, Complex.ofReal_zero]
  · exact he r hr
  · exact hweight r hr

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SupportedFiberFiniteMeanError
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators Classical

variable {X R Y : Type*} [Fintype X] [DecidableEq X]
variable [Fintype R] [DecidableEq R] [Fintype Y]

theorem mean_norm_supported_fiber_error
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) (F : X → R)
    (f : X → Y → ℂ) (target : R → Y → ℂ) (ε : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      q.mean (fun y => ‖(p.condition _ hr).complexMean (fun x => f x y) - target r y‖) ≤ ε r) :
    q.mean (fun y => ‖p.complexMean (fun x => f x y) -
      (p.fiberLaw F).complexMean (fun r => target r y)‖) ≤ (p.fiberLaw F).mean ε := by
  let D : R → Y → ℂ := fun r y => p.fiberComplexMean F r (fun x => f x y) -
    ((p.fiberLaw F).weight r : ℂ) * target r y
  have hsplit (y : Y) : p.complexMean (fun x => f x y) -
      (p.fiberLaw F).complexMean (fun r => target r y) = ∑ r, D r y := by
    have h := p.sum_fiberComplexMean_on F Finset.univ (fun x => f x y)
    simp only [Finset.mem_univ, ite_true] at h
    rw [← h, complexMean, ← Finset.sum_sub_distrib]
  have hcell (r : R) : q.mean (fun y => ‖D r y‖) ≤ (p.fiberLaw F).weight r * ε r := by
    by_cases hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))
    · have hfactor (y : Y) : ‖D r y‖ = p.mass (Finset.univ.filter (fun x => F x = r)) *
          ‖(p.condition _ hr).complexMean (fun x => f x y) - target r y‖ := by
        dsimp only [D]
        rw [p.fiberComplexMean_eq_condition F r _ hr, p.fiberLaw_weight_eq_mass,
          ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.mass_nonneg _)]
      simp_rw [hfactor]
      rw [p.fiberLaw_weight_eq_mass]
      calc
        _ = p.mass (Finset.univ.filter (fun x => F x = r)) *
            q.mean (fun y => ‖(p.condition _ hr).complexMean (fun x => f x y) - target r y‖) := by
          simp only [mean, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (he r hr) (p.mass_nonneg _)
    · have hz : (p.fiberLaw F).weight r = 0 := by
        rw [p.fiberLaw_weight_eq_mass]
        exact le_antisymm (le_of_not_gt hr) (p.mass_nonneg _)
      simp only [D, p.fiberComplexMean_zero F r hz, hz, Complex.ofReal_zero,
        zero_mul, sub_self, norm_zero, q.mean_const, le_refl]
  calc
    _ = q.mean (fun y => ‖∑ r, D r y‖) := by simp only [hsplit]
    _ ≤ q.mean (fun y => ∑ r, ‖D r y‖) := q.mean_mono (fun y => norm_sum_le _ _)
    _ = ∑ r, q.mean (fun y => ‖D r y‖) := by
      simp only [mean, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ r, (p.fiberLaw F).weight r * ε r := Finset.sum_le_sum (fun r _ => hcell r)
    _ = _ := rfl

theorem mean_norm_supported_fiber_error_uniform
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) (F : X → R)
    (f : X → Y → ℂ) (target : R → Y → ℂ) {ε : ℝ}
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      q.mean (fun y => ‖(p.condition _ hr).complexMean (fun x => f x y) - target r y‖) ≤ ε) :
    q.mean (fun y => ‖p.complexMean (fun x => f x y) -
      (p.fiberLaw F).complexMean (fun r => target r y)‖) ≤ ε := by
  simpa only [mean_const] using p.mean_norm_supported_fiber_error q F f target (fun _ => ε) he

theorem complexMean_supported_fiber_test_error
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y) (F : X → R)
    (f : X → Y → ℂ) (target : R → Y → ℂ) (ε : R → ℝ)
    (he : ∀ r (hr : 0 < p.mass (Finset.univ.filter (fun x => F x = r))),
      q.mean (fun y => ‖(p.condition _ hr).complexMean (fun x => f x y) - target r y‖) ≤ ε r)
    (φ : Y → ℂ) (hφ : ∀ y, ‖φ y‖ ≤ 1) :
    ‖q.complexMean (fun y =>
      (p.complexMean (fun x => f x y) - (p.fiberLaw F).complexMean (fun r => target r y)) * φ y)‖ ≤
      (p.fiberLaw F).mean ε := by
  apply (q.norm_complexMean_le_mean_norm _).trans
  apply le_trans (q.mean_mono (fun y => ?_)) (p.mean_norm_supported_fiber_error q F f target ε he)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hφ y)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedCanonicalPeriodPrimitiveBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem canonicalCoefficientDeckPeriodCap_le_exp {m : ℕ} (O Q : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (Q j)] {period : ℕ} {L : ℝ}
    (hperiod : (period : ℝ) ≤ Real.exp L) :
    coefficientDeckPeriodCap O Q period ≤
      Real.exp (∑ j, (Fintype.card (Q j) : ℝ) * (Fintype.card (O j) * L)) := by
  unfold coefficientDeckPeriodCap
  calc
    _ ≤ ∏ j, ∏ _i : Q j, Real.exp ((Fintype.card (O j) : ℝ) * L) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hperiod _
    _ = _ := by
      simp only [← Real.exp_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem periodFunctionLabelCard_le_exp {m : ℕ} (Q : Fin m → Type*)
    [∀ j, Fintype (Q j)] {period : ℕ} [NeZero period] {L : ℝ}
    (hperiod : (period : ℝ) ≤ Real.exp L) :
    (Fintype.card (∀ j, Q j → ZMod period) : ℝ) ≤
      Real.exp (∑ j, (Fintype.card (Q j) : ℝ) * L) := by
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Nat.cast_prod, Nat.cast_pow]
  calc
    _ ≤ ∏ j, Real.exp ((Fintype.card (Q j) : ℝ) * L) := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hperiod _
    _ = _ := (Real.exp_sum _ _).symm

theorem canonicalPeriod_primitive_bounds {m M period : ℕ} [NeZero period]
    (A : Type*) [Fintype A] (n : Fin m → ℕ) (O Q : Fin m → Type*)
    [∀ j, Fintype (O j)] [∀ j, Fintype (Q j)] {Pk : ℝ}
    (hM : (M : ℝ) ≤ Real.exp Pk) (hperiod : period ≤ M ^ (m + 1)) :
    let L := ((m + 1 : ℕ) : ℝ) * Pk
    let maskLog := (Fintype.card A : ℝ) * ((m * 2 ^ (m + 1) : ℕ) * Pk) +
      ∑ j, (Fintype.card (Q j) : ℝ) * (Fintype.card (O j) * L)
    let labelLog := (∑ j, (n j : ℝ) * L) + ∑ j, (Fintype.card (Q j) : ℝ) * L
    (period : ℝ) ≤ Real.exp L ∧
    (layerKernelIndexBound m M : ℝ) ^ Fintype.card A * coefficientDeckPeriodCap O Q period ≤
      Real.exp maskLog ∧
    (Fintype.card ((∀ j, Fin (n j) → ZMod period) × (∀ j, Q j → ZMod period)) : ℝ) ≤
      Real.exp labelLog := by
  intro L maskLog labelLog
  have hp : (period : ℝ) ≤ Real.exp L := by
    calc
      _ ≤ ((M ^ (m + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hperiod
      _ = (M : ℝ) ^ (m + 1) := Nat.cast_pow _ _
      _ ≤ (Real.exp Pk) ^ (m + 1) := pow_le_pow_left₀ (Nat.cast_nonneg _) hM _
      _ = _ := (Real.exp_nat_mul _ _).symm
  have hk : (layerKernelIndexBound m M : ℝ) ^ Fintype.card A ≤
      Real.exp ((Fintype.card A : ℝ) * ((m * 2 ^ (m + 1) : ℕ) * Pk)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (layerKernelIndexBound_le_exp m hM) _
  have hd := canonicalCoefficientDeckPeriodCap_le_exp O Q hp
  have hleft := periodFunctionLabelCard_le_exp (fun j => Fin (n j)) hp
  have hright := periodFunctionLabelCard_le_exp Q hp
  refine ⟨hp, ?_, ?_⟩
  · calc
      _ ≤ Real.exp ((Fintype.card A : ℝ) * ((m * 2 ^ (m + 1) : ℕ) * Pk)) *
          Real.exp (∑ j, (Fintype.card (Q j) : ℝ) * (Fintype.card (O j) * L)) :=
        mul_le_mul hk hd (coefficientDeckPeriodCap_nonneg O Q period) (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  · have hh := mul_le_mul hleft hright (Nat.cast_nonneg
        (Fintype.card (∀ j, Q j → ZMod period))) (Real.exp_nonneg _)
    rw [Fintype.card_prod, Nat.cast_mul]
    simpa only [Nat.card_fin, ← Real.exp_add, labelLog,
      ← Nat.card_eq_fintype_card] using hh

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.PreparedEarlySpatialWidth
noncomputable section
namespace OAI

section

namespace Erdos3

theorem preparedEarlySpatialWidth (d : ℕ) {gainLog : ℝ} (hg : 0 ≤ gainLog) :
    let Pτ := gainLog + (d : ℝ) + 8
    let τ := Real.exp (-Pτ)
    0 ≤ Pτ ∧ 0 < τ ∧ τ ≤ 1 / 2 ∧ (d : ℝ) * τ ≤ 1 / 2 ∧
      τ⁻¹ = Real.exp Pτ ∧
      (∀ Pmaster : ℝ, Pτ ≤ Pmaster → τ⁻¹ ≤ Real.exp Pmaster) ∧
      (∀ Pprod gain : ℝ, gainLog + 8 ≤ Pprod → Real.exp (-gainLog) ≤ gain →
        Real.exp (-Pprod) ≤ gain / 16 ∧
          12 * positiveProjectionAccuracy Pprod + 2 * (d : ℝ) * τ ≤ gain / 8) := by
  dsimp only
  have hnonneg : 0 ≤ gainLog + (d : ℝ) + 8 := by positivity
  have hexp : Real.exp (-gainLog) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hg)
  have hprecision := preparedModularProductivity_precision d hg
    (Pprod := gainLog + 8) (Pphysical := gainLog + (d : ℝ) + 8)
    (gain := Real.exp (-gainLog)) le_rfl le_rfl le_rfl
  have hτhalf : Real.exp (-(gainLog + (d : ℝ) + 8)) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-1 : ℝ) := Real.exp_le_exp.mpr (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hτdim : (d : ℝ) * Real.exp (-(gainLog + (d : ℝ) + 8)) ≤ 1 / 2 := by
    have ha : 0 ≤ positiveProjectionAccuracy (gainLog + 8) := Real.exp_nonneg _
    linarith only [hprecision.2, hexp, ha]
  have hinv : (Real.exp (-(gainLog + (d : ℝ) + 8)))⁻¹ =
      Real.exp (gainLog + (d : ℝ) + 8) := by rw [Real.exp_neg, inv_inv]
  refine ⟨hnonneg, Real.exp_pos _, hτhalf, hτdim, hinv, ?_, ?_⟩
  · intro Pmaster hmaster
    rw [hinv]
    exact Real.exp_le_exp.mpr hmaster
  · intro Pprod gain hprod hgain
    exact preparedModularProductivity_precision d hg hprod le_rfl hgain

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.RetainedPhysicalLowerDegree
noncomputable section
namespace OAI

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

namespace NilpotentLieFiltration

def HasNativeLowerDegreeOrbit {σ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (w : σ → ℕ) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) : Prop :=
  ∃ (q : (F.gradedRefiltration W).realification.PolynomialOrbit w)
    (qbar : (F.gradedRefiltration W).quotientTop.realification.PolynomialOrbit w),
    VectorPolynomial.map
      (realLieHomToRat (realificationLieHom (F.gradedRefiltrationSubalgebra W).incl)).toLinearMap
      q.log = p ∧ coefficients q.log 0 = 0 ∧ DegreeLE w s qbar.log ∧
    ∀ x, (F.gradedRefiltration W).quotientTop.realification.polynomialOrbitEval w x qbar =
      (F.gradedRefiltration W).realQuotientStepHom
        ((F.gradedRefiltration W).layerIdeal (s + 1)) le_rfl
        ((F.gradedRefiltration W).realification.polynomialOrbitEval w x q)

theorem hasNativeLowerDegreeOrbit_of_coefficients {σ L : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s : ℕ} (F : NilpotentLieFiltration L (s + 1)) (W : LieSubalgebra ℚ F.AssociatedGraded)
    (w : σ → ℕ) (hw : ∀ i, 0 < w i) (p : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L))
    (hp : ∀ α, coefficients p α ∈ F.realGradedRefiltrationLayer W (Finsupp.weight w α))
    (hzero : coefficients p 0 = 0) : F.HasNativeLowerDegreeOrbit W w p := by
  apply F.exists_native_refiltered_quotient_orbits W w hw p hp hzero

end NilpotentLieFiltration

theorem exists_retained_lower_degree_factorization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J L : Type*} [Fintype σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (U : J → LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : J → Fin d → D.filtration.AssociatedGraded) (n : J → ℕ)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w (U j).toSubmodule) →
      (∀ j i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v j i) k) ≤ p) →
      (∀ j, 0 < n j) → (∀ j, (n j : ℝ) ≤ Real.exp p) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      ∀ g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group,
      (∀ j, D.filtration.SymbolFactorizationIn D.basis w hF A
        (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g) p (n j) (U j)) →
      ∃ (v₀ : Fin d → D.filtration.AssociatedGraded) (m : ℕ) (κ : D.RealGroup)
        (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v₀) = (⨅ j, U j).toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w (⨅ j, U j).toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v₀ i) k) ≤
          (p + C) ^ C) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (∀ j, n j ∣ m) ∧ κ ∈ D.realLattice ∧
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          D.filtration.realGradedRefiltrationLayer (⨅ j, U j) (Finsupp.weight (fun _ => 1) α)) ∧
        (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
          realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra (⨅ j, U j))) ∧
        D.filtration.HasNativeLowerDegreeOrbit (⨅ j, U j) (fun _ : σ => 1)
          (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := by
  obtain ⟨C, hC, hnormalize⟩ := exists_retained_lattice_normalization (s + 1)
  refine ⟨C, hC, ?_⟩
  intro σ J L _ _ _ _ d _ _ _ D w hF U v n p hp hD hσ hJ hv hU hheight hn hnp A hA g hfactor
  obtain ⟨v₀, m, κ, E, b, R, hv₀, hW, hvheight, hm, hmp, hnm, hκ, hprod,
      hE, hR, hb0, hR0, hcoeff, hvalues⟩ :=
    hnormalize D w hF U v n p hp hD hσ hJ hv hU hheight hn hnp A hA g hfactor
  refine ⟨v₀, m, κ, E, b, R, hv₀, hW, hvheight, hm, hmp, hnm, hκ, hprod,
    hE, hR, hb0, hR0, hcoeff, hvalues, ?_⟩
  apply D.filtration.hasNativeLowerDegreeOrbit_of_coefficients (⨅ j, U j) (fun _ : σ => 1)
    (fun _ => Nat.zero_lt_one) b.coord hcoeff hb0

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

theorem exists_retained_affine_lower_degree_factorization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J L : Type*} [Fintype σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (U : J → LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : J → Fin d → D.filtration.AssociatedGraded) (n den : J → ℕ)
      (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w (U j).toSubmodule) →
      (∀ j i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v j i) k) ≤ p) →
      (∀ j, 0 < n j) → (∀ j, 0 < den j) →
      (∀ j, ((n j * den j ^ (s + 1) : ℕ) : ℝ) ≤ Real.exp p) →
      ∀ A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      ∀ (T : D.Niltest (fun _ : σ => 1)) (r : ℚ) (shift : σ → ℚ)
        (oldScale : J → ℚ) (oldShift offset : J → σ → ℚ)
        (a : J → ℤ) (oldSides : J → σ → ℝ) (oldBudget loss : J → ℝ),
      (∀ j, a j ≠ 0) →
      (∀ j, oldScale j * ((a j : ℚ) / den j) = r) →
      (∀ j i, oldScale j * offset j i + oldShift j i = shift i) →
      (∀ j i, 0 < oldSides j i) → (∀ j, 0 ≤ loss j) →
      (∀ j i, Real.exp (-loss j) * (|(((a j : ℚ) / den j : ℚ) : ℝ)| * A i) ≤ oldSides j i) →
      (∀ j, oldBudget j + ((s + 1 : ℕ) : ℝ) * loss j ≤ p) →
      (∀ j, D.filtration.SymbolFactorizationIn D.basis w hF (oldSides j)
        ((T.scalarAffinePullback (oldScale j) (oldShift j)).symbol D.basis w hF)
        (oldBudget j) (n j) (U j)) →
      let current := T.scalarAffinePullback r shift
      let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
        ⟨⟨current.orbit.log, current.orbit.property⟩⟩
      ∃ (v₀ : Fin d → D.filtration.AssociatedGraded) (m : ℕ) (κ : D.RealGroup)
        (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v₀) = (⨅ j, U j).toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w (⨅ j, U j).toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v₀ i) k) ≤
          (p + C) ^ C) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (∀ j, n j * den j ^ (s + 1) ∣ m) ∧ κ ∈ D.realLattice ∧
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          D.filtration.realGradedRefiltrationLayer (⨅ j, U j) (Finsupp.weight (fun _ => 1) α)) ∧
        (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
          realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra (⨅ j, U j))) ∧
        D.filtration.HasNativeLowerDegreeOrbit (⨅ j, U j) (fun _ : σ => 1)
          (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := by
  obtain ⟨C, hC, hnormalize⟩ := exists_retained_lower_degree_factorization s
  refine ⟨C, hC, ?_⟩
  intro σ J L _ _ _ _ d _ _ _ _ D w hF U v n den p hp hD hσ hJ hv hU hheight
    hn hden hnp A hA T r shift oldScale oldShift offset a oldSides oldBudget loss
    ha hr hshift hSides hloss hphysical hbudget hold current g
  have hApos : ∀ i, 0 < A i := fun i => (Real.exp_pos _).trans_le (hA i)
  have hfactor : ∀ j, D.filtration.SymbolFactorizationIn D.basis w hF A
      (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g)
      p (n j * den j ^ (s + 1)) (U j) := by
    intro j
    change D.filtration.SymbolFactorizationIn D.basis w hF A
      ((T.scalarAffinePullback r shift).symbol D.basis w hF) p (n j * den j ^ (s + 1)) (U j)
    have htransport := T.scalarAffinePullback_transition_factorization D.basis w hF
      (oldScale j) r (oldShift j) shift (offset j) (hold j) (a j) (den j)
      (ha j) (hden j) (hr j) (hshift j) (hSides j) hApos (hloss j) (hphysical j)
    exact htransport.mono D.filtration D.basis w hF (hbudget j) hApos
  exact hnormalize D w hF U v (fun j => n j * den j ^ (s + 1)) p hp hD hσ hJ hv hU hheight
    (fun j => Nat.mul_pos (hn j) (pow_pos (hden j) _)) hnp A hA g hfactor

end Erdos3

end

section

namespace Erdos3

open Module NilpotentLieFiltration VectorPolynomial
open scoped TensorProduct

theorem exists_retained_physical_lower_degree_factorization (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ J L : Type*} [Fintype σ] [Fintype J]
      [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (w : Fin d → ℕ)
      (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
      (U : J → LieSubalgebra ℚ D.filtration.AssociatedGraded)
      (v : J → Fin d → D.filtration.AssociatedGraded) (n aux oldModulus : J → ℕ)
      (M : ℕ) (p : ℝ), 0 ≤ p → D.GeometryComplexityLE p →
      (Fintype.card σ : ℝ) ≤ p → (Fintype.card J : ℝ) ≤ p →
      (∀ j, Submodule.span ℚ (Set.range (v j)) = (U j).toSubmodule) →
      (∀ j, BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w (U j).toSubmodule) →
      (∀ j i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v j i) k) ≤ p) →
      (∀ j, 0 < n j) → (∀ j, 0 < aux j) → (∀ j, 0 < oldModulus j) → 0 < M →
      (∀ j, oldModulus j ∣ M) → (∀ j, (n j : ℝ) ≤ Real.exp p) →
      (∀ j, (aux j : ℝ) ≤ Real.exp p) →
      ∀ W A : σ → ℝ, (∀ i, Real.exp ((p + C) ^ C) ≤ A i) →
      ∀ (T : D.Niltest (fun _ : σ => 1)) (shift : σ → ℚ)
        (oldShift : J → σ → ℚ) (oldSides : J → σ → ℝ),
      (∀ j i, 0 < oldSides j i) → (∀ i, (M : ℝ) * A i ≤ W i) →
      (∀ j i, Real.exp (-p) * W i ≤ ((oldModulus j : ℝ) * aux j) * oldSides j i) →
      (∀ j, D.filtration.SymbolFactorizationIn D.basis w hF (oldSides j)
        ((T.scalarAffinePullback ((oldModulus j : ℚ) * aux j) (oldShift j)).symbol D.basis w hF)
        p (n j) (U j)) →
      let current := T.scalarAffinePullback (M : ℚ) shift
      let g : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group :=
        ⟨⟨current.orbit.log, current.orbit.property⟩⟩
      ∃ (v₀ : Fin d → D.filtration.AssociatedGraded) (m : ℕ) (κ : D.RealGroup)
        (E b R : (D.filtration.realification.adaptedPolynomialFiltration (fun _ : σ => 1)).Group),
        Submodule.span ℚ (Set.range v₀) = (⨅ j, U j).toSubmodule ∧
        BasisGradedSubmodule (D.filtration.associatedGradedBasis D.basis w hF) w (⨅ j, U j).toSubmodule ∧
        (∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis w hF).repr (v₀ i) k) ≤
          (p + C) ^ C) ∧
        0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ (∀ j, n j * aux j ^ (s + 1) ∣ m) ∧ κ ∈ D.realLattice ∧
        E * b * R * D.filtration.realification.adaptedConstantGroupHom (fun _ => 1) κ = g ∧
        (∀ α i, |(D.basis.baseChange ℝ).repr
          (coefficients (E.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α) i| ≤
            Real.exp ((p + C) ^ C) / monomialScale A α) ∧
        ((fun z : (σ →₀ ℕ) × Fin d => (D.basis.baseChange ℝ).repr
          (coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) z.1) z.2) ∈ realDenominatorGrid m) ∧
        coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        coefficients (R.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) 0 = 0 ∧
        (∀ α, coefficients (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) α ∈
          D.filtration.realGradedRefiltrationLayer (⨅ j, U j) (Finsupp.weight (fun _ => 1) α)) ∧
        (∀ t : σ → ℝ, eval₂ t (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) ∈
          realificationLieSubalgebra (D.filtration.gradedRefiltrationSubalgebra (⨅ j, U j))) ∧
        D.filtration.HasNativeLowerDegreeOrbit (⨅ j, U j) (fun _ : σ => 1)
          (b.coord : VectorPolynomial σ ℚ (ℝ ⊗[ℚ] L)) := by
  obtain ⟨a, _, hnormalize⟩ := exists_retained_lower_degree_factorization s
  let Q : Polynomial ℕ := (Polynomial.C (s + 2) * Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro σ J L _ _ _ _ d _ _ _ _ D w hF U v n aux oldModulus M p hp hD hσ hJ
    hv hU hheight hn haux hOld hM hdiv hnp hauxp W A hA T shift oldShift oldSides
    hSides hcurrent hphysical hold current g
  let P : ℝ := (s + 2 : ℕ) * p
  have hpP : p ≤ P := by
    dsimp only [P]
    have hs : (1 : ℝ) ≤ (s + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ s + 2)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hp
  have hP : 0 ≤ P := hp.trans hpP
  have hcost : (P + a) ^ a ≤ (p + C) ^ C := by
    simpa [P, Q, Polynomial.eval₂_pow] using hbudget p hp
  have hApos : ∀ i, 0 < A i := fun i => (Real.exp_pos _).trans_le (hA i)
  have hfactor : ∀ j, D.filtration.SymbolFactorizationIn D.basis w hF A
      (D.filtration.realPolynomialSymbolHom D.basis w hF (fun _ => 1) g)
      P (n j * aux j ^ (s + 1)) (U j) := by
    intro j
    change D.filtration.SymbolFactorizationIn D.basis w hF A
      ((T.scalarAffinePullback (M : ℚ) shift).symbol D.basis w hF) P _ _
    have ht := T.scalarAffinePullback_residue_factorization D.basis w hF
      (hOld j) hM (haux j) (hdiv j) (oldShift j) shift (hold j) (hSides j) hApos hp
      (hphysical j) hcurrent
    have hbound : p + ((s + 1 : ℕ) : ℝ) * p ≤ P := by
      apply le_of_eq
      dsimp only [P]
      push_cast
      ring
    exact ht.mono D.filtration D.basis w hF hbound hApos
  have hden : ∀ j, ((n j * aux j ^ (s + 1) : ℕ) : ℝ) ≤ Real.exp P := by
    intro j
    have he : (((s + 1 : ℕ) : ℝ) + 1) * p = P := by
      dsimp only [P]
      push_cast
      ring
    simpa only [he] using residueTransition_denominator_bound (hnp j) (hauxp j) (s + 1)
  obtain ⟨v₀, m, κ, E, b, R, hv₀, hgraded, hvheight, hm, hmp, hnm, hκ, hprod,
    hE, hR, hb0, hR0, hcoeff, hvalues, hlower⟩ :=
    hnormalize D w hF U v (fun j => n j * aux j ^ (s + 1)) P hP (hD.mono D hpP)
      (hσ.trans hpP) (hJ.trans hpP) hv hU (fun j i k => (hheight j i k).trans hpP)
      (fun j => Nat.mul_pos (hn j) (pow_pos (haux j) _)) hden A
      (fun i => (Real.exp_le_exp.mpr hcost).trans (hA i)) g hfactor
  refine ⟨v₀, m, κ, E, b, R, hv₀, hgraded, fun i k => (hvheight i k).trans hcost,
    hm, hmp.trans (Real.exp_le_exp.mpr hcost), hnm, hκ, hprod, ?_, hR, hb0, hR0, hcoeff, hvalues, hlower⟩
  intro α i
  exact (hE α i).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hcost)
    (monomialScale_pos A hApos α).le)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedDenseFiberSliceForecastGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.ResidueBoxSlice

theorem denseCoordinate_geometry {X : Type*} {N : X → ℕ} {q : ℕ}
    (S : ResidueBoxSlice N q) (i : X) {cost : ℝ}
    (hq : 0 < q) (hN : 0 < N i)
    (hdense : Real.exp (-cost) * (N i : ℝ) ≤ S.length i)
    (hfloor : 2 ≤ Real.exp (-cost) * (N i : ℝ)) :
    2 ≤ S.length i ∧
      0 ≤ (S.start i : ℝ) / N i ∧
      Real.exp (-cost) / 2 ≤ (q : ℝ) * ((S.length i - 1 : ℕ) : ℝ) / N i ∧
      (S.start i : ℝ) / N i +
        (q : ℝ) * ((S.length i - 1 : ℕ) : ℝ) / N i < 1 ∧
      (q : ℝ) * ((S.length i - 1 : ℕ) : ℝ) / N i ≤ 1 ∧
      (q : ℝ) ≤ 2 * Real.exp cost := by
  have hlenR : (2 : ℝ) ≤ S.length i := hfloor.trans hdense
  have hlen : 2 ≤ S.length i := by exact_mod_cast hlenR
  have hinside (t : Fin (S.length i)) :
      0 ≤ (S.start i : ℤ) + (q : ℤ) * (t.val : ℤ) ∧
      (S.start i : ℤ) + (q : ℤ) * (t.val : ℤ) < N i := by
    constructor
    · positivity
    · exact_mod_cast S.inside i t.val t.isLt
  have hbounds := affineInterval_normalized_bounds hN hlen hq hinside
  have hNR : (0 : ℝ) < N i := by exact_mod_cast hN
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hsub : ((S.length i - 1 : ℕ) : ℝ) = (S.length i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hhalf : Real.exp (-cost) * (N i : ℝ) / 2 ≤
      ((S.length i - 1 : ℕ) : ℝ) := by
    rw [hsub]
    linarith
  have hscaled : (q : ℝ) * Real.exp (-cost) / 2 ≤
      (q : ℝ) * ((S.length i - 1 : ℕ) : ℝ) / N i := by
    apply (le_div_iff₀ hNR).mpr
    have h := mul_le_mul_of_nonneg_left hhalf hq0
    nlinarith
  have hwidth : Real.exp (-cost) / 2 ≤
      (q : ℝ) * ((S.length i - 1 : ℕ) : ℝ) / N i := by
    calc
      Real.exp (-cost) / 2 ≤ (q : ℝ) * Real.exp (-cost) / 2 := by
        nlinarith [Real.exp_pos (-cost)]
      _ ≤ _ := hscaled
  have hprod : (q : ℝ) * Real.exp (-cost) ≤ 2 := by
    linarith [hscaled.trans hbounds.2.2.2]
  have hcancel : Real.exp (-cost) * Real.exp cost = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hstep : (q : ℝ) ≤ 2 * Real.exp cost := by
    calc
      (q : ℝ) = ((q : ℝ) * Real.exp (-cost)) * Real.exp cost := by
        rw [mul_assoc, hcancel, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hprod (Real.exp_pos cost).le
  exact ⟨hlen, by simpa only [Int.cast_natCast] using hbounds.1, hwidth,
    by simpa only [Int.cast_natCast] using hbounds.2.2.1, hbounds.2.2.2, hstep⟩

theorem fiberParameterStride_le {X : Type*} {keep : X → Prop}
    [DecidablePred keep] {q : ℕ} (i : X) :
    fiberParameterStride (keep := keep) (q := q) i ≤ q := by
  unfold fiberParameterStride
  split <;> omega

theorem fiberParameter_dense_of_keep {X : Type*} {keep : X → Prop}
    [DecidablePred keep] {N : X → ℕ} {q : ℕ}
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    {density : ℝ} (hdense : ∀ k, density * (N k.val : ℝ) ≤ S.length k)
    (hq : 0 < q) (i : X) (hi : keep i) :
    density * (N i : ℝ) ≤ S.fiberParameterLength i ∧
      0 < fiberParameterStride (keep := keep) (q := q) i := by
  constructor
  · rw [fiberParameterLength_of_keep S i hi]
    exact hdense ⟨i, hi⟩
  · simpa only [fiberParameterStride, ite_eq_left hi] using hq

theorem fiberParameter_regular_of_threshold {X Y : Type*} {keep : X → Prop}
    [DecidablePred keep] {N : X → ℕ} {q H : ℕ}
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    {density : ℝ} (hdense : ∀ k, density * (N k.val : ℝ) ≤ S.length k)
    (hq : 0 < q) (hkeep : ∀ i, H ≤ N i → keep i) (index : Y → X) :
    (∃ y, N (index y) < H) ∨
      ((∀ y, density * (N (index y) : ℝ) ≤ S.fiberParameterLength (index y)) ∧
        ∀ y, 0 < fiberParameterStride (keep := keep) (q := q) (index y)) := by
  classical
  by_cases hsmall : ∃ y, N (index y) < H
  · exact Or.inl hsmall
  · right
    have hret (y : Y) : keep (index y) :=
      hkeep (index y) (Nat.le_of_not_gt fun h => hsmall ⟨y, h⟩)
    exact ⟨fun y => (S.fiberParameter_dense_of_keep hdense hq (index y) (hret y)).1,
      fun y => (S.fiberParameter_dense_of_keep hdense hq (index y) (hret y)).2⟩

theorem fiberParameter_dense_geometry {X : Type*} {keep : X → Prop}
    [DecidablePred keep] {N : X → ℕ} {q : ℕ}
    (S : ResidueBoxSlice (fun k : {x // keep x} => N k.val) q)
    (fixed : {x // ¬keep x} → ℤ) (i : X) (hi : keep i) {cost : ℝ}
    (hq : 0 < q) (hN : 0 < N i)
    (hdense : Real.exp (-cost) * (N i : ℝ) ≤ S.length ⟨i, hi⟩)
    (hfloor : 2 ≤ Real.exp (-cost) * (N i : ℝ)) :
    let lower := (S.fiberParameterStart fixed i : ℝ) / N i
    let width := (fiberParameterStride (keep := keep) (q := q) i : ℝ) *
      ((S.fiberParameterLength i - 1 : ℕ) : ℝ) / N i
    2 ≤ S.fiberParameterLength i ∧ 0 ≤ lower ∧
      Real.exp (-cost) / 2 ≤ width ∧ lower + width < 1 ∧
      |lower| + |width| ≤ 1 := by
  dsimp only
  simp only [fiberParameterLength, fiberParameterStart, fiberParameterStride,
    dite_eq_left hi, ite_eq_left hi, Int.cast_natCast]
  have h := S.denseCoordinate_geometry ⟨i, hi⟩ hq hN hdense hfloor
  have hw : 0 ≤ (q : ℝ) * ((S.length ⟨i, hi⟩ - 1 : ℕ) : ℝ) / N i :=
    (by positivity : (0 : ℝ) ≤ Real.exp (-cost) / 2).trans h.2.2.1
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  rw [abs_of_nonneg h.2.1, abs_of_nonneg hw]
  exact h.2.2.2.1.le

end Erdos3.ResidueBoxSlice

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.UniformFiniteMarkedFactorParameters
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct

def MarkedRationalFactorFreezing
    {σ κ L T : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (l : ℕ) (B : ℝ) : Prop :=
  ∃ M m : ℕ, 0 < M ∧ 0 < m ∧ (M : ℝ) ≤ B ∧ (m : ℝ) ≤ B ∧
    ∀ (R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
      (RF : (F.realification.adaptedPolynomialFiltration w).Group),
      D.filtration.PolynomialRationalGrid D.basis w l R →
      F.PolynomialRationalGrid c w l RF →
      D.filtration.realPolynomialGroupMap F φ hφ w R = RF →
      ∃ r : (σ → ZMod M) → D.RealGroup,
        (∀ a, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := F.lowerCentralSeries_eq_bot) φ (r a) = 1 ∧
          (∀ i, |(D.basis.baseChange ℝ).repr (r a).coord i| ≤ B) ∧
          (D.basis.baseChange ℝ).equivFun (r a).coord ∈ realDenominatorGrid m) ∧
        ∀ x : σ → ℤ, ∃ γ ∈ D.realLattice,
          D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ))
              ((D.filtration.filteredRealPolynomialSection F w S hS RF)⁻¹ * R) =
            r (fun j => (x j : ZMod M)) * γ ∧
          D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) R =
            D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ))
                (D.filtration.filteredRealPolynomialSection F w S hS RF) *
              r (fun j => (x j : ZMod M)) * γ

theorem exists_native_marked_rational_factor_freezing_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ κ L T : Type*} [Fintype σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
      (w : σ → ℕ), (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∀ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
      Function.RightInverse S φ →
      (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
        (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) →
      ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
      D.MarkedRationalFactorFreezing F c φ hφ w S hS l (Real.exp ((p + C) ^ C)) := by
  obtain ⟨a, _, hgrid⟩ := NilpotentLieFiltration.exists_marked_kernel_rational_grid_bound s
  obtain ⟨b, _, hreps⟩ := exists_native_marked_kernel_residue_representatives s
  let U : Polynomial ℕ := (Polynomial.X + 3) ^ 11
  let V : Polynomial ℕ := (U + Polynomial.C a) ^ a + U
  let P : Polynomial ℕ := (V + Polynomial.C b) ^ b
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ κ L T _ _ _ _ _ _ _ _ _ _ d t D F c ω hlayers φ hφ w hw p hp hD hσ hκ hφb
    S hS hright hSb l hl hlp
  classical
  let p0 := p + 1
  let u := (p0 + 2) ^ 11
  let v := (u + a) ^ a + u
  let H := ⌈Real.exp p⌉₊
  have hp0 : 0 ≤ p0 := by dsimp [p0]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hpu : p ≤ u := (show p ≤ p0 by dsimp [p0]; linarith).trans
    (le_power_budget hp0 (by decide : 1 ≤ 11))
  have huv : u ≤ v := le_add_of_nonneg_left (by positivity)
  have hpv : p ≤ v := hpu.trans huv
  have hv : 0 ≤ v := hu.trans huv
  have hd0 : (Fintype.card (Fin d) : ℝ) ≤ p0 := by
    simpa only [Fintype.card_fin] using hD.1.trans (show p ≤ p0 by dsimp [p0]; linarith)
  have hκ0 : (Fintype.card κ : ℝ) ≤ p0 := hκ.trans (by dsimp [p0]; linarith)
  have hH : (H : ℝ) ≤ Real.exp p0 := ceil_exp_le_exp_add_one hp
  have hφH : ∀ i j, RationalHeightLE (c.repr (φ (D.basis j)) i) H :=
    fun i j => rationalHeightLE_ceil_exp (hφb i j)
  have hden : ((matrixDenominator (LinearMap.toMatrix c D.basis S) * l : ℕ) : ℝ) ≤
      Real.exp u := by
    apply filtered_section_single_denominator_le_exp
      (LinearMap.toMatrix D.basis c φ.toLinearMap) (LinearMap.toMatrix c D.basis S) l
      hp0 hd0 hκ0 hH
    · intro i j
      rw [LinearMap.toMatrix_apply]
      exact hφH i j
    · simpa only [LinearMap.toMatrix_apply] using hSb
    · exact hlp.trans (Real.exp_le_exp.mpr (by dsimp [p0]; linarith))
  have hHpu : (H : ℝ) ≤ Real.exp u := hH.trans
    (Real.exp_le_exp.mpr (le_power_budget hp0 (by decide : 1 ≤ 11)))
  obtain ⟨q, hq, hqb, _, hqgrid⟩ := hgrid D.filtration F D.basis c ω hlayers w hw H u
    (one_le_ceil_exp p) hu (by simpa only [Fintype.card_fin] using hD.1.trans hpu)
    (hσ.trans hpu) hHpu (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
    S hS l hl hden
  have hqv : (q : ℝ) ≤ Real.exp v := hqb.trans
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right hu))
  obtain ⟨M, m, hM, hm, hMb, hmb, hfreeze⟩ := hreps D F c φ w hw v hv
    (GeometryComplexityLE.mono D hD hpv) (hσ.trans hpv) (hκ.trans hpv)
    (fun i j => (hφb i j).trans hpv) q hq hqv
  have hb : (v + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, V, U, v, u, p0, Polynomial.eval₂_pow, add_assoc,
      show (1 : ℝ) + 2 = 3 by norm_num] using hbudget p hp
  refine ⟨M, m, hM, hm, hMb.trans (Real.exp_le_exp.mpr hb),
    hmb.trans (Real.exp_le_exp.mpr hb), ?_⟩
  intro R RF hR hRF hmark
  let KR := (D.filtration.filteredRealPolynomialSection F w S hS RF)⁻¹ * R
  have hKR : D.filtration.realPolynomialGroupMap F φ hφ w KR = 1 := by
    dsimp only [KR]
    rw [map_mul, map_inv, hmark,
      D.filtration.realPolynomialGroupMap_filteredSection F w φ hφ S hS hright RF,
      inv_mul_cancel]
  have hpoint (x : σ → ℤ) : realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := F.lowerCentralSeries_eq_bot) φ
      (D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) KR) = 1 := by
    rw [← D.filtration.realPolynomialGroupMap_value F φ hφ w, hKR, map_one]
  obtain ⟨r, hr, hfac⟩ := hfreeze KR (hqgrid R RF hR hRF) hpoint
  refine ⟨r, fun z => ⟨(hr z).1, fun i => ((hr z).2.1 i).trans
    (Real.exp_le_exp.mpr hb), (hr z).2.2⟩, ?_⟩
  intro x
  obtain ⟨γ, hγ, heq⟩ := hfac x
  refine ⟨γ, hγ, heq, ?_⟩
  have heq' := heq
  dsimp only [KR] at heq'
  rw [map_mul, map_inv] at heq'
  calc
    _ = D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ))
        (D.filtration.filteredRealPolynomialSection F w S hS RF) *
        (r (fun j => (x j : ZMod M)) * γ) := by
      rw [← heq']
      group
    _ = _ := (mul_assoc _ _ _).symm

theorem exists_native_marked_rational_factor_freezing (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ κ L T : Type*} [Fintype σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (τ : κ → ℕ) (_hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j),
      (∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
      ∀ w : σ → ℕ, (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∃ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
        Function.RightInverse S φ ∧
        (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
          (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) ∧
        ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
          D.MarkedRationalFactorFreezing F c φ hφ w S hS l (Real.exp ((p + C) ^ C)) := by
  obtain ⟨C, hC, hfreeze⟩ := exists_native_marked_rational_factor_freezing_bound s
  refine ⟨C, hC, ?_⟩
  intro σ κ L T _ _ _ _ _ _ _ _ _ _ d t D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  obtain ⟨S, hright, hS, hSb⟩ := D.filtration.exists_bounded_filtered_section F D.basis ω
    hDlayers c τ hFlayers φ.toLinearMap hsurj (one_le_ceil_exp p)
    (fun i j => rationalHeightLE_ceil_exp (hφb i j))
  exact ⟨S, hS, hright, hSb,
    hfreeze D F c ω hDlayers φ hφ w hw p hp hD hσ hκ hφb S hS hright hSb⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module NilpotentLieBCHGroup
open scoped TensorProduct

theorem MarkedRationalFactorFreezing.finite_enumeration
    {σ κ L T : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (l : ℕ) {B p : ℝ} (hp : 0 ≤ p) (hd : (d : ℝ) ≤ p) (hB : B ≤ Real.exp p)
    (hfreeze : D.MarkedRationalFactorFreezing F c φ hφ w S hS l B) :
    ∃ M m n : ℕ, 0 < M ∧ 0 < m ∧ 0 < n ∧
      (M : ℝ) ≤ B ∧ (m : ℝ) ≤ B ∧ (n : ℝ) ≤ Real.exp ((p + 2) ^ 3) ∧
      ∃ center : Fin n → D.RealGroup,
        (∀ a, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
            (hM := F.lowerCentralSeries_eq_bot) φ (center a) = 1 ∧
          (∀ i, |(D.basis.baseChange ℝ).repr (center a).coord i| ≤ B) ∧
          (D.basis.baseChange ℝ).equivFun (center a).coord ∈ realDenominatorGrid m) ∧
        ∀ (R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
          (RF : (F.realification.adaptedPolynomialFiltration w).Group),
          D.filtration.PolynomialRationalGrid D.basis w l R →
          F.PolynomialRationalGrid c w l RF →
          D.filtration.realPolynomialGroupMap F φ hφ w R = RF →
          ∃ label : (σ → ZMod M) → Fin n,
            ∀ x : σ → ℤ, ∃ γ ∈ D.realLattice,
              D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ))
                  ((D.filtration.filteredRealPolynomialSection F w S hS RF)⁻¹ * R) =
                center (label (fun j => (x j : ZMod M))) * γ ∧
              D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) R =
                D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ))
                    (D.filtration.filteredRealPolynomialSection F w S hS RF) *
                  center (label (fun j => (x j : ZMod M))) * γ := by
  classical
  obtain ⟨M, m, hM, hm, hMb, hmb, hfactor⟩ := hfreeze
  have hB0 : 0 ≤ B := (Nat.cast_nonneg m).trans hmb
  obtain ⟨n, hn, hnb, center, hcenters, hcover⟩ :=
    exists_bounded_kernel_grid_enumeration_exp (D.basis.baseChange ℝ)
      (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) φ) m hm hp hB0
      (by simpa only [Fintype.card_fin] using hd) (hmb.trans hB) hB
  refine ⟨M, m, n, hM, hm, hn, hMb, hmb, hnb, center, hcenters, ?_⟩
  intro R RF hR hRF hmark
  obtain ⟨r, hr, hfac⟩ := hfactor R RF hR hRF hmark
  choose label hlabel using fun a => hcover (r a) (hr a).1 (hr a).2.1 (hr a).2.2
  refine ⟨label, ?_⟩
  intro x
  obtain ⟨γ, hγ, hKR, hRfac⟩ := hfac x
  refine ⟨γ, hγ, ?_, ?_⟩
  · simpa only [hlabel] using hKR
  · simpa only [hlabel] using hRfac

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module

theorem MarkedRationalFactorFreezing.mono
    {σ κ L T : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {F : NilpotentLieFiltration T t} {c : Basis κ ℚ T} {φ : L →ₗ⁅ℚ⁆ T}
    {hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j}
    {w : σ → ℕ} {S : T →ₗ[ℚ] L}
    {hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j}
    {l : ℕ} {B B' : ℝ}
    (h : D.MarkedRationalFactorFreezing F c φ hφ w S hS l B) (hBB' : B ≤ B') :
    D.MarkedRationalFactorFreezing F c φ hφ w S hS l B' := by
  obtain ⟨M, m, hM, hm, hMB, hmB, hfreeze⟩ := h
  refine ⟨M, m, hM, hm, hMB.trans hBB', hmB.trans hBB', ?_⟩
  intro R RF hR hRF hmark
  obtain ⟨r, hr, hfac⟩ := hfreeze R RF hR hRF hmark
  exact ⟨r, fun a => ⟨(hr a).1, fun i => ((hr a).2.1 i).trans hBB', (hr a).2.2⟩,
    hfac⟩

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold

open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

def MarkedSlowFactorFreezing
    {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (Tbox : σ → ℝ) (A ε B : ℝ) : Prop :=
  letI := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  ∃ N Q : ℕ, 0 < N ∧ 0 < Q ∧
    (Fintype.card (Fin d → Fin (N + 1)) : ℝ) ≤ B ∧
    (Fintype.card (σ → Fin (Q + 1)) : ℝ) ≤ B ∧
    ∃ center : (Fin d → Fin (N + 1)) → D.RealGroup,
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
        (hM := F.lowerCentralSeries_eq_bot) φ (center j) = 1) ∧
      (∀ j i, |(D.basis.baseChange ℝ).repr (center j).coord i| ≤ B) ∧
      ∀ (E : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (EF : (F.realification.adaptedPolynomialFiltration w).Group),
        D.filtration.PolynomialSlowBound D.basis w Tbox A E →
        F.PolynomialSlowBound c w Tbox A EF →
        D.filtration.realPolynomialGroupMap F φ hφ w E = EF →
        ∃ label : (σ → Fin (Q + 1)) → (Fin d → Fin (N + 1)),
          ∀ j (v : σ → ℝ), (∀ i, |v i| ≤ Tbox i) →
            (∀ i, |v i - normalizedRealBoxGrid Tbox Q j i| ≤ Tbox i * (2 / Q)) →
            dist (D.filtration.adaptedPolynomialRealValueHom w v
              (E * (D.filtration.filteredRealPolynomialSection F w S hS EF)⁻¹))
              (center (label j)) ≤ ε

theorem exists_uniform_marked_factor_parameters (s a u : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (τ : κ → ℕ) (_hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j),
      (∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
      ∀ w : σ → ℕ, (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∃ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
        Function.RightInverse S φ ∧
        (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
          (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) ∧
        ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
          ∀ Tbox : σ → ℝ, (∀ i, 0 < Tbox i) →
            D.MarkedRationalFactorFreezing F c φ hφ w S hS l (Real.exp ((p + C) ^ C)) ∧
            D.MarkedSlowFactorFreezing F c φ hφ w S hS Tbox
              (Real.exp ((p + 2) ^ a)) (Real.exp (-((p + 2) ^ u)))
              (Real.exp ((p + C) ^ C)) := by
  obtain ⟨A, _, hrat⟩ := exists_native_marked_rational_factor_freezing s
  obtain ⟨B, _, hslow⟩ := NilpotentLieFiltration.exists_actual_marked_slow_kernel_cells s (max a 7) u
  let P : Polynomial ℕ := (Polynomial.X + Polynomial.C A) ^ A +
    (Polynomial.X + 1 + Polynomial.C B) ^ B
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ κ L T _ _ _ _ _ _ _ _ _ _ _ d t D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  classical
  obtain ⟨S, hS, hright, hSb, hratS⟩ := hrat D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  have hsum : (p + A) ^ A + (p + 1 + B) ^ B ≤ (p + C) ^ C := by
    simpa [P, Polynomial.eval₂_pow] using hbudget p hp
  have hA : (p + A) ^ A ≤ (p + C) ^ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ (p + 1 + B) ^ B)).trans hsum
  have hB : (p + 1 + B) ^ B ≤ (p + C) ^ C :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ (p + A) ^ A)).trans hsum
  refine ⟨S, hS, hright, hSb, ?_⟩
  intro l hl hlp Tbox hT
  refine ⟨(hratS l hl hlp).mono (Real.exp_le_exp.mpr hA), ?_⟩
  let := rightMetricSpace (hnil := D.filtration.realification.lowerCentralSeries_eq_bot)
    (D.basis.baseChange ℝ)
  let H := ⌈Real.exp p⌉₊
  have hp1 : 0 ≤ p + 1 := by positivity
  have hp_le : p ≤ p + 1 := by linarith
  have hH : (H : ℝ) ≤ Real.exp (p + 1) := ceil_exp_le_exp_add_one hp
  have hK := rationalKernelHeight_le_budget (Fintype.card κ) H hp1 (hκ.trans hp_le) hH
  have hentry : ∀ i j, |(D.basis.repr (S (c j)) i : ℝ)| ≤
      Real.exp (((p + 1) + 2) ^ max a 7) := by
    intro i j
    apply ((hSb i j).abs_real_le.trans hK).trans
    apply Real.exp_le_exp.mpr
    exact pow_le_pow_right₀ (by linarith : 1 ≤ (p + 1) + 2) (le_max_right _ _)
  obtain ⟨N, Q, hN, hQ, hNcard, hQcard, center, hmark, hcap, hfreeze⟩ :=
    hslow D.filtration F D.basis c ω hDlayers w hw φ hφ S hS hright H (p + 1)
      (one_le_ceil_exp p) hp1 (by simpa only [Fintype.card_fin] using hD.1.trans hp_le)
      (hκ.trans hp_le) (hσ.trans hp_le) hH
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k)) hentry Tbox hT
  refine ⟨N, Q, hN, hQ, hNcard.trans (Real.exp_le_exp.mpr hB),
    hQcard.trans (Real.exp_le_exp.mpr hB), center, hmark,
    fun j i => (hcap j i).trans (Real.exp_le_exp.mpr hB), ?_⟩
  intro E EF hE hEF hproj
  have hinput : Real.exp ((p + 2) ^ a) ≤ Real.exp (((p + 1) + 2) ^ max a 7) := by
    apply Real.exp_le_exp.mpr
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ p + 2)
      (by linarith : p + 2 ≤ (p + 1) + 2) a).trans
      (pow_le_pow_right₀ (by linarith : 1 ≤ (p + 1) + 2) (le_max_left _ _))
  obtain ⟨label, hlabel⟩ := hfreeze E EF
    (D.filtration.polynomialSlowBound_mono D.basis w Tbox hT hinput E hE)
    (F.polynomialSlowBound_mono c w Tbox hT hinput EF hEF) hproj
  refine ⟨label, ?_⟩
  intro j v hv hvj
  apply (hlabel j v hv hvj).trans
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (pow_le_pow_left₀ (by linarith : 0 ≤ p + 2)
    (by linarith : p + 2 ≤ (p + 1) + 2) u)

end Erdos3.RationalFilteredNilmanifold

end

section

namespace Erdos3.RationalFilteredNilmanifold
open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

def FiniteMarkedRationalFactorFreezing
    {σ κ L T : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (l : ℕ) (B : ℝ) : Prop :=
  ∃ M m n : ℕ, 0 < M ∧ 0 < m ∧ 0 < n ∧
    (M : ℝ) ≤ B ∧ (m : ℝ) ≤ B ∧ (n : ℝ) ≤ B ∧
    ∃ center : Fin n → D.RealGroup,
      (∀ a, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (center a) = 1 ∧
        (∀ i, |(D.basis.baseChange ℝ).repr (center a).coord i| ≤ B) ∧
        (D.basis.baseChange ℝ).equivFun (center a).coord ∈ realDenominatorGrid m) ∧
      ∀ (R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (RF : (F.realification.adaptedPolynomialFiltration w).Group),
        D.filtration.PolynomialRationalGrid D.basis w l R →
        F.PolynomialRationalGrid c w l RF →
        D.filtration.realPolynomialGroupMap F φ hφ w R = RF →
        ∃ label : (σ → ZMod M) → Fin n,
          ∀ x : σ → ℤ, ∃ γ ∈ D.realLattice,
            D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ))
                ((D.filtration.filteredRealPolynomialSection F w S hS RF)⁻¹ * R) =
              center (label (fun j => (x j : ZMod M))) * γ ∧
            D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ)) R =
              D.filtration.adaptedPolynomialRealValueHom w (fun j => (x j : ℝ))
                  (D.filtration.filteredRealPolynomialSection F w S hS RF) *
                center (label (fun j => (x j : ZMod M))) * γ

theorem MarkedSlowFactorFreezing.mono_bound
    {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {F : NilpotentLieFiltration T t} {c : Basis κ ℚ T} {φ : L →ₗ⁅ℚ⁆ T}
    {hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j}
    {w : σ → ℕ} {S : T →ₗ[ℚ] L}
    {hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j}
    {Tbox : σ → ℝ} {A ε B B' : ℝ}
    (h : D.MarkedSlowFactorFreezing F c φ hφ w S hS Tbox A ε B) (hBB' : B ≤ B') :
    D.MarkedSlowFactorFreezing F c φ hφ w S hS Tbox A ε B' := by
  obtain ⟨N, Q, hN, hQ, hNc, hQc, center, hmark, hcap, hfreeze⟩ := h
  exact ⟨N, Q, hN, hQ, hNc.trans hBB', hQc.trans hBB', center, hmark,
    fun j i => (hcap j i).trans hBB', hfreeze⟩

theorem exists_uniform_finite_marked_factor_parameters (s a u : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (τ : κ → ℕ) (_hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j),
      (∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
      ∀ w : σ → ℕ, (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∃ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
        Function.RightInverse S φ ∧
        (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
          (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) ∧
        ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
          ∀ Tbox : σ → ℝ, (∀ i, 0 < Tbox i) →
            D.FiniteMarkedRationalFactorFreezing F c φ hφ w S hS l (Real.exp ((p + C) ^ C)) ∧
            D.MarkedSlowFactorFreezing F c φ hφ w S hS Tbox
              (Real.exp ((p + 2) ^ a)) (Real.exp (-((p + 2) ^ u)))
              (Real.exp ((p + C) ^ C)) := by
  obtain ⟨A, hA, hparams⟩ := exists_uniform_marked_factor_parameters s a u
  let X : Polynomial ℕ := Polynomial.X
  let U := (X + Polynomial.C A) ^ A
  let P := U + (X + U + 2) ^ 3
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget P
  refine ⟨C, hC, ?_⟩
  intro σ κ L T _ _ _ _ _ _ _ _ _ _ _ d t D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  obtain ⟨S, hS, hright, hSb, hboth⟩ := hparams D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  refine ⟨S, hS, hright, hSb, ?_⟩
  intro l hl hlp Tbox hT
  obtain ⟨hrat, hslow⟩ := hboth l hl hlp Tbox hT
  let q := p + (p + A) ^ A
  have hAp : 0 ≤ (p + A) ^ A := by positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hpq : p ≤ q := le_add_of_nonneg_right hAp
  have hAq : (p + A) ^ A ≤ q := le_add_of_nonneg_left hp
  have hbud : (p + A) ^ A + (q + 2) ^ 3 ≤ (p + C) ^ C := by
    simpa [P, U, X, q, Polynomial.eval₂_pow] using hbudget p hp
  have hAcap : (p + A) ^ A ≤ (p + C) ^ C := by
    have : 0 ≤ (q + 2) ^ 3 := by positivity
    linarith
  have hqcap : (q + 2) ^ 3 ≤ (p + C) ^ C := by linarith
  have hBB : Real.exp ((p + A) ^ A) ≤ Real.exp ((p + C) ^ C) := Real.exp_le_exp.mpr hAcap
  refine ⟨?_, hslow.mono_bound hBB⟩
  obtain ⟨M, m, n, hM, hm, hn, hMb, hmb, hnb, center, hcenter, hfac⟩ :=
    MarkedRationalFactorFreezing.finite_enumeration D F c φ hφ w S hS l hq
      (hD.1.trans hpq) (Real.exp_le_exp.mpr hAq) hrat
  exact ⟨M, m, n, hM, hm, hn, hMb.trans hBB, hmb.trans hBB,
    hnb.trans (Real.exp_le_exp.mpr hqcap), center,
    fun j => ⟨(hcenter j).1, fun i => ((hcenter j).2.1 i).trans hBB, (hcenter j).2.2⟩, hfac⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.UniformFiniteMarkedPolynomialFreezing
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold
open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

def FiniteMarkedPolynomialFreezing
    {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (l : ℕ) (Tbox : σ → ℝ) (A ε B : ℝ) : Prop :=
  ∃ N Q M m n : ℕ, 0 < N ∧ 0 < Q ∧ 0 < M ∧ 0 < m ∧ 0 < n ∧
    (Fintype.card (Fin d → Fin (N + 1)) : ℝ) ≤ B ∧
    (Fintype.card (σ → Fin (Q + 1)) : ℝ) ≤ B ∧
    (M : ℝ) ≤ B ∧ (m : ℝ) ≤ B ∧ (n : ℝ) ≤ B ∧
    (Fintype.card ((Fin d → Fin (N + 1)) × Fin n) : ℝ) ≤ B ^ 2 ∧
    ∃ (left : (Fin d → Fin (N + 1)) → D.RealGroup) (right : Fin n → D.RealGroup),
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (left j) = 1 ∧
        ∀ i, |(D.basis.baseChange ℝ).repr (left j).coord i| ≤ B) ∧
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (right j) = 1 ∧
        (∀ i, |(D.basis.baseChange ℝ).repr (right j).coord i| ≤ B) ∧
        (D.basis.baseChange ℝ).equivFun (right j).coord ∈ realDenominatorGrid m) ∧
      ∀ (E : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (EF : (F.realification.adaptedPolynomialFiltration w).Group)
        (R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (RF : (F.realification.adaptedPolynomialFiltration w).Group),
        D.filtration.PolynomialSlowBound D.basis w Tbox A E →
        F.PolynomialSlowBound c w Tbox A EF →
        D.filtration.PolynomialRationalGrid D.basis w l R →
        F.PolynomialRationalGrid c w l RF →
        D.filtration.realPolynomialGroupMap F φ hφ w E = EF →
        D.filtration.realPolynomialGroupMap F φ hφ w R = RF →
        ∃ (leftLabel : (σ → Fin (Q + 1)) → (Fin d → Fin (N + 1)))
          (rightLabel : (σ → ZMod M) → Fin n),
          (∀ i j,
            D.filtration.realPolynomialGroupMap F φ hφ w
              (D.filtration.frozenMarkedLeft F w S hS EF (left i)) = EF ∧
            D.filtration.realPolynomialGroupMap F φ hφ w
              (D.filtration.frozenMarkedRight F w S hS RF (right j)) = RF) ∧
          ∀ (test : D.Niltest w)
            (g P : (D.filtration.realification.adaptedPolynomialFiltration w).Group),
            E * P * R = g →
            ∀ j (x : σ → ℤ), (∀ i, |(x i : ℝ)| ≤ Tbox i) →
              (∀ i, |(x i : ℝ) - normalizedRealBoxGrid Tbox Q j i| ≤ Tbox i * (2 / Q)) →
              ‖test.observable (QuotientGroup.mk
                  (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) g)) -
                test.observable (QuotientGroup.mk
                  (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ))
                    (D.filtration.frozenMarkedLeft F w S hS EF (left (leftLabel j)) * P *
                      D.filtration.frozenMarkedRight F w S hS RF
                        (right (rightLabel (fun i => (x i : ZMod M)))))))‖ ≤
                (test.lipBound : ℝ) * ε

theorem finiteMarkedPolynomialFreezing_of_factors
    {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (hsection : Function.RightInverse S φ)
    (l : ℕ) (Tbox : σ → ℝ) (A ε B : ℝ)
    (hrat : D.FiniteMarkedRationalFactorFreezing F c φ hφ w S hS l B)
    (hslow : D.MarkedSlowFactorFreezing F c φ hφ w S hS Tbox A ε B) :
    D.FiniteMarkedPolynomialFreezing F c φ hφ w S hS l Tbox A ε B := by
  obtain ⟨N, Q, hN, hQ, hNc, hQc, left, hlmark, hlcap, hl⟩ := hslow
  obtain ⟨M, m, n, hM, hm, hn, hMb, hmb, hnb, right, hr, hright⟩ := hrat
  have hB0 : 0 ≤ B := (Nat.cast_nonneg n).trans hnb
  have hpair : (Fintype.card ((Fin d → Fin (N + 1)) × Fin n) : ℝ) ≤ B ^ 2 := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two] using
      mul_le_mul hNc hnb (Nat.cast_nonneg n) hB0
  refine ⟨N, Q, M, m, n, hN, hQ, hM, hm, hn, hNc, hQc, hMb, hmb, hnb, hpair,
    left, right, fun j => ⟨hlmark j, hlcap j⟩, hr, ?_⟩
  intro E EF R RF hE hEF hR hRF hEmark hRmark
  obtain ⟨leftLabel, hleftLabel⟩ := hl E EF hE hEF hEmark
  obtain ⟨rightLabel, hrightLabel⟩ := hright R RF hR hRF hRmark
  refine ⟨leftLabel, rightLabel, ?_, ?_⟩
  · intro i j
    exact D.filtration.frozenMarked_factors_mark F w φ hφ S hS hsection EF RF
      (left i) (right j) (hlmark i) (hr j).1
  · intro test g P hfac j x hx hj
    obtain ⟨γ, hγ, hKR, _⟩ := hrightLabel x
    have hcoset : (QuotientGroup.mk (D.filtration.adaptedPolynomialRealValueHom w
        (fun i => (x i : ℝ))
        ((D.filtration.filteredRealPolynomialSection F w S hS RF)⁻¹ * R)) : D.Space) =
        QuotientGroup.mk (right (rightLabel (fun i => (x i : ZMod M)))) := by
      rw [hKR]
      exact QuotientGroup.mk_mul_of_mem _ hγ
    exact (test.observable_frozenMarked_polynomial_factors F φ S hS hsection g E P R hfac
      EF RF (left (leftLabel j)) (right (rightLabel (fun i => (x i : ZMod M))))
      (hlmark _) (hr _).1 (fun i => (x i : ℝ)) hcoset).trans
        (mul_le_mul_of_nonneg_left (hleftLabel j _ hx hj) (NNReal.coe_nonneg _))

theorem exists_uniform_finite_marked_polynomial_freezing (s a u : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (τ : κ → ℕ) (_hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j),
      (∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
      ∀ w : σ → ℕ, (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∃ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
        Function.RightInverse S φ ∧
        (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
          (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) ∧
        ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
          ∀ Tbox : σ → ℝ, (∀ i, 0 < Tbox i) →
            D.FiniteMarkedPolynomialFreezing F c φ hφ w S hS l Tbox
              (Real.exp ((p + 2) ^ a)) (Real.exp (-((p + 2) ^ u)))
              (Real.exp ((p + C) ^ C)) := by
  obtain ⟨C, hC, hparams⟩ := exists_uniform_finite_marked_factor_parameters s a u
  refine ⟨C, hC, ?_⟩
  intro σ κ L T _ _ _ _ _ _ _ _ _ _ _ d t D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  obtain ⟨S, hS, hright, hSb, hboth⟩ := hparams D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  refine ⟨S, hS, hright, hSb, ?_⟩
  intro l hl hlp Tbox hT
  obtain ⟨hrat, hslow⟩ := hboth l hl hlp Tbox hT
  exact D.finiteMarkedPolynomialFreezing_of_factors F c φ hφ w S hS hright l Tbox
    _ _ _ hrat hslow

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.FiniteMarkedFreezingCellBound
noncomputable section
namespace OAI

section

namespace Erdos3.RationalFilteredNilmanifold
open Module NilpotentLieBCHGroup
open scoped TensorProduct NNReal

def BoundedCellMarkedPolynomialFreezing
    {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T) (φ : L →ₗ⁅ℚ⁆ T)
    (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j)
    (w : σ → ℕ) (S : T →ₗ[ℚ] L)
    (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j)
    (l : ℕ) (Tbox : σ → ℝ) (A ε B : ℝ) : Prop :=
  ∃ N Q M m n : ℕ, 0 < N ∧ 0 < Q ∧ (Q : ℝ) ≤ max 1 B ∧ 0 < M ∧ 0 < m ∧ 0 < n ∧
    (Fintype.card (Fin d → Fin (N + 1)) : ℝ) ≤ B ∧
    (Fintype.card (σ → Fin (Q + 1)) : ℝ) ≤ B ∧
    (M : ℝ) ≤ B ∧ (m : ℝ) ≤ B ∧ (n : ℝ) ≤ B ∧
    (Fintype.card ((Fin d → Fin (N + 1)) × Fin n) : ℝ) ≤ B ^ 2 ∧
    ∃ (left : (Fin d → Fin (N + 1)) → D.RealGroup) (right : Fin n → D.RealGroup),
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (left j) = 1 ∧
        ∀ i, |(D.basis.baseChange ℝ).repr (left j).coord i| ≤ B) ∧
      (∀ j, realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := F.lowerCentralSeries_eq_bot) φ (right j) = 1 ∧
        (∀ i, |(D.basis.baseChange ℝ).repr (right j).coord i| ≤ B) ∧
        (D.basis.baseChange ℝ).equivFun (right j).coord ∈ realDenominatorGrid m) ∧
      ∀ (E : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (EF : (F.realification.adaptedPolynomialFiltration w).Group)
        (R : (D.filtration.realification.adaptedPolynomialFiltration w).Group)
        (RF : (F.realification.adaptedPolynomialFiltration w).Group),
        D.filtration.PolynomialSlowBound D.basis w Tbox A E →
        F.PolynomialSlowBound c w Tbox A EF →
        D.filtration.PolynomialRationalGrid D.basis w l R →
        F.PolynomialRationalGrid c w l RF →
        D.filtration.realPolynomialGroupMap F φ hφ w E = EF →
        D.filtration.realPolynomialGroupMap F φ hφ w R = RF →
        ∃ (leftLabel : (σ → Fin (Q + 1)) → (Fin d → Fin (N + 1)))
          (rightLabel : (σ → ZMod M) → Fin n),
          (∀ i j,
            D.filtration.realPolynomialGroupMap F φ hφ w
              (D.filtration.frozenMarkedLeft F w S hS EF (left i)) = EF ∧
            D.filtration.realPolynomialGroupMap F φ hφ w
              (D.filtration.frozenMarkedRight F w S hS RF (right j)) = RF) ∧
          ∀ (test : D.Niltest w)
            (g P : (D.filtration.realification.adaptedPolynomialFiltration w).Group),
            E * P * R = g →
            ∀ j (x : σ → ℤ), (∀ i, |(x i : ℝ)| ≤ Tbox i) →
              (∀ i, |(x i : ℝ) - normalizedRealBoxGrid Tbox Q j i| ≤ Tbox i * (2 / Q)) →
              ‖test.observable (QuotientGroup.mk
                  (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ)) g)) -
                test.observable (QuotientGroup.mk
                  (D.filtration.adaptedPolynomialRealValueHom w (fun i => (x i : ℝ))
                    (D.filtration.frozenMarkedLeft F w S hS EF (left (leftLabel j)) * P *
                      D.filtration.frozenMarkedRight F w S hS RF
                        (right (rightLabel (fun i => (x i : ZMod M)))))))‖ ≤
                (test.lipBound : ℝ) * ε

theorem subdivisionCount_le_function_card {σ : Type*} [Fintype σ] [DecidableEq σ]
    [Nonempty σ] (Q : ℕ) : Q + 1 ≤ Fintype.card (σ → Fin (Q + 1)) := by
  classical
  have hinj : Function.Injective (fun a : Fin (Q + 1) => fun _ : σ => a) := by
    intro a b hab
    exact congrFun hab (Classical.choice inferInstance)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

theorem FiniteMarkedPolynomialFreezing.bounded_cells
    {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [LieRing L] [LieAlgebra ℚ L]
    [LieRing T] [LieAlgebra ℚ T]
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {F : NilpotentLieFiltration T t} {c : Basis κ ℚ T} {φ : L →ₗ⁅ℚ⁆ T}
    {hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j}
    {w : σ → ℕ} {S : T →ₗ[ℚ] L}
    {hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j}
    {l : ℕ} {Tbox : σ → ℝ} {A ε B : ℝ}
    (h : D.FiniteMarkedPolynomialFreezing F c φ hφ w S hS l Tbox A ε B) :
    D.BoundedCellMarkedPolynomialFreezing F c φ hφ w S hS l Tbox A ε B := by
  obtain ⟨N, Q, M, m, n, hN, hQ, hM, hm, hn, hNc, hQc, hMb, hmb, hnb, hpair,
    left, right, hl, hr, hfreeze⟩ := h
  cases isEmpty_or_nonempty σ with
  | inr hne =>
    let : Nonempty σ := hne
    have hQb : (Q : ℝ) ≤ max 1 B := by
      have hQc' : ((Q + 1 : ℕ) : ℝ) ≤ B :=
        (Nat.cast_le.mpr (subdivisionCount_le_function_card (σ := σ) Q)).trans hQc
      exact (show (Q : ℝ) ≤ B by push_cast at hQc'; linarith).trans (le_max_right _ _)
    exact ⟨N, Q, M, m, n, hN, hQ, hQb, hM, hm, hn, hNc, hQc, hMb, hmb, hnb,
      hpair, left, right, hl, hr, hfreeze⟩
  | inl hempty =>
    let : IsEmpty σ := hempty
    have hone : (1 : ℝ) ≤ B :=
      (show (1 : ℝ) ≤ n by exact_mod_cast hn).trans hnb
    have hcard : (Fintype.card (σ → Fin (1 + 1)) : ℝ) ≤ B := by simpa using hone
    refine ⟨N, 1, M, m, n, hN, by omega, ?_, hM, hm, hn, hNc, hcard, hMb, hmb,
      hnb, hpair, left, right, hl, hr, ?_⟩
    · simpa only [Nat.cast_one] using le_max_left (1 : ℝ) B
    · intro E EF R RF hE hEF hR hRF hEproj hRproj
      obtain ⟨leftLabel, rightLabel, hmarks, herror⟩ := hfreeze E EF R RF
        hE hEF hR hRF hEproj hRproj
      let emptyCell : σ → Fin (Q + 1) := fun i => isEmptyElim i
      refine ⟨fun _ => leftLabel emptyCell, rightLabel, hmarks, ?_⟩
      intro test g P hfac j x hx hj
      exact herror test g P hfac emptyCell x hx (fun i => isEmptyElim i)

theorem exists_uniform_bounded_cell_marked_polynomial_freezing (s a u : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {σ κ L T : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L] [LieRing T] [LieAlgebra ℚ T]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d t : ℕ} (D : RationalFilteredNilmanifold L s d)
      (F : NilpotentLieFiltration T t) (c : Basis κ ℚ T)
      (ω : Fin d → ℕ)
      (_hDlayers : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
      (τ : κ → ℕ) (_hFlayers : ∀ j, F.layer j = Submodule.span ℚ (c '' {i | j ≤ τ i}))
      (φ : L →ₗ⁅ℚ⁆ T) (hφ : ∀ j, ∀ x ∈ D.filtration.layer j, φ x ∈ F.layer j),
      (∀ j, ∀ y ∈ F.layer j, ∃ x ∈ D.filtration.layer j, φ x = y) →
      ∀ w : σ → ℕ, (∀ i, 0 < w i) → ∀ p : ℝ,
      0 ≤ p → D.GeometryComplexityLE p → (Fintype.card σ : ℝ) ≤ p →
      (Fintype.card κ : ℝ) ≤ p →
      (∀ i j, rationalLogHeight (c.repr (φ (D.basis j)) i) ≤ p) →
      ∃ (S : T →ₗ[ℚ] L) (hS : ∀ j, ∀ y ∈ F.layer j, S y ∈ D.filtration.layer j),
        Function.RightInverse S φ ∧
        (∀ i j, RationalHeightLE (D.basis.repr (S (c j)) i)
          (rationalKernelHeight (Fintype.card κ) ⌈Real.exp p⌉₊)) ∧
        ∀ l : ℕ, 0 < l → (l : ℝ) ≤ Real.exp p →
          ∀ Tbox : σ → ℝ, (∀ i, 0 < Tbox i) →
            D.BoundedCellMarkedPolynomialFreezing F c φ hφ w S hS l Tbox
              (Real.exp ((p + 2) ^ a)) (Real.exp (-((p + 2) ^ u)))
              (Real.exp ((p + C) ^ C)) := by
  obtain ⟨C, hC, hbase⟩ := exists_uniform_finite_marked_polynomial_freezing s a u
  refine ⟨C, hC, ?_⟩
  intro σ κ L T _ _ _ _ _ _ _ _ _ _ _ d t D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  obtain ⟨S, hS, hright, hSb, hfreeze⟩ := hbase D F c ω hDlayers τ hFlayers φ hφ hsurj
    w hw p hp hD hσ hκ hφb
  exact ⟨S, hS, hright, hSb, fun l hl hlp Tbox hT =>
    (hfreeze l hl hlp Tbox hT).bounded_cells⟩

end Erdos3.RationalFilteredNilmanifold

end

end OAI
end

