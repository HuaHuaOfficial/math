import Conjectures.Erdos.ProgressionsPort.G0042

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.ScalarResidueInteriorCell
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

def paddedIntegerPoint {I : Type*} (L P : ℕ) (x : I → Fin P) : I → ℤ :=
  fun i => (x i).val - L

theorem paddedIntegerPoint_injective {I : Type*} (L P : ℕ) :
    Function.Injective (paddedIntegerPoint (I := I) L P) := by
  intro x y h
  funext i
  apply Fin.ext
  have hi := congrFun h i
  dsimp only [paddedIntegerPoint] at hi
  omega

theorem paddedIntegerPoint_covers {I : Type*} {L P : ℕ} (hP : 2 * L ≤ P)
    (k : I → ℤ) (hk : ∀ i, -(L : ℤ) ≤ k i ∧ k i < L) :
    ∃ x : I → Fin P, paddedIntegerPoint L P x = k := by
  let x : I → Fin P := fun i => ⟨(k i + L).toNat, by
    have := hk i
    omega⟩
  refine ⟨x, ?_⟩
  funext i
  have := hk i
  dsimp only [paddedIntegerPoint, x]
  omega

theorem sum_eq_sum_of_cover_and_support {X Y V : Type*} [Fintype X]
    [DecidableEq Y] [AddCommMonoid V] (S : Finset Y) (e : X → Y)
    (he : Function.Injective e) (hcover : ∀ y ∈ S, ∃ x, e x = y)
    (F : Y → V) (hsupport : ∀ y, y ∉ S → F y = 0) :
    (∑ y ∈ S, F y) = ∑ x, F (e x) := by
  classical
  have hsub : S ⊆ Finset.univ.image e := by
    intro y hy
    obtain ⟨x, hx⟩ := hcover y hy
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  calc
    _ = ∑ y ∈ Finset.univ.image e, F y :=
      Finset.sum_subset hsub (fun y _ hy => hsupport y hy)
    _ = _ := Finset.sum_image (fun _ _ _ _ h => he h)

theorem expect_eq_card_ratio_mul_expect {X Y : Type*} [Fintype X] [Nonempty X]
    [DecidableEq Y] (S : Finset Y) (e : X → Y) (he : Function.Injective e)
    (hcover : ∀ y ∈ S, ∃ x, e x = y) (F : Y → ℂ)
    (hsupport : ∀ y, y ∉ S → F y = 0) :
    (𝔼 y ∈ S, F y) = ((Fintype.card X : ℂ) / S.card) * 𝔼 x, F (e x) := by
  have hc : (Fintype.card X : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    sum_eq_sum_of_cover_and_support S e he hcover F hsupport]
  field_simp

end Erdos3

end

section

namespace Erdos3

noncomputable def residueCellLength (δ : ℝ) (L M : ℕ) : ℕ := ⌊δ * L / M⌋₊

def residueCellCount (L N : ℕ) : ℕ := 2 * L / N + 1

theorem residueCellCount_pos (L N : ℕ) : 0 < residueCellCount L N := by
  exact Nat.succ_pos _

theorem residueCellCount_padding {L N : ℕ} (hN : 0 < N) (hNL : N ≤ L) :
    2 * L ≤ residueCellCount L N * N ∧ residueCellCount L N * N ≤ 3 * L := by
  have hdiv := Nat.div_add_mod (2 * L) N
  have hmod := Nat.mod_lt (2 * L) hN
  unfold residueCellCount
  constructor
  · calc
      2 * L = N * (2 * L / N) + 2 * L % N := hdiv.symm
      _ ≤ N * (2 * L / N) + N := Nat.add_le_add_left hmod.le _
      _ = (2 * L / N + 1) * N := by ring
  · have hprod : N * (2 * L / N) ≤ 2 * L := by omega
    calc
      (2 * L / N + 1) * N = N * (2 * L / N) + N := by ring
      _ ≤ 2 * L + N := Nat.add_le_add_right hprod _
      _ ≤ 3 * L := by omega

theorem residueCellLength_bounds {δ : ℝ} {L M : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 0 < L) (hM : 0 < M)
    (hlarge : 2 * (M : ℝ) ≤ δ * L) :
    0 < residueCellLength δ L M ∧ residueCellLength δ L M ≤ L ∧
      δ * L / (2 * M) ≤ (residueCellLength δ L M : ℝ) ∧
      (M : ℝ) / L * residueCellLength δ L M ≤ δ := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hx0 : 0 ≤ δ * L / M := by positivity
  have hx2 : 2 ≤ δ * L / M := (le_div_iff₀ hM').mpr hlarge
  have hfloor := Nat.floor_le hx0
  have hceil := Nat.lt_floor_add_one (δ * L / M)
  have hpos : 0 < residueCellLength δ L M := by
    unfold residueCellLength
    apply Nat.floor_pos.mpr
    linarith
  have hxL : δ * L / M ≤ L := by
    apply (div_le_iff₀ hM').mpr
    nlinarith
  have hNL : residueCellLength δ L M ≤ L := by
    exact_mod_cast hfloor.trans hxL
  refine ⟨hpos, hNL, ?_, ?_⟩
  · change δ * L / (2 * M) ≤ (⌊δ * L / M⌋₊ : ℝ)
    have he : δ * L / (2 * M) = (δ * L / M) / 2 := by ring
    rw [he]
    have hp : (1 : ℝ) ≤ ⌊δ * L / M⌋₊ := by exact_mod_cast hpos
    linarith
  · have hmul := (le_div_iff₀ hM').mp hfloor
    change (M : ℝ) / L * (⌊δ * L / M⌋₊ : ℝ) ≤ δ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hL').mpr
    nlinarith

theorem residueCellLength_stride_mesh {δ : ℝ} {L M : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hL : 0 < L) (hM : 0 < M)
    (hlarge : 2 * (M : ℝ) ≤ δ * L) {m : ℕ} (hm : m ≤ M) :
    |(m : ℝ) / L| * residueCellLength δ L M ≤ δ := by
  rw [abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) / L)]
  apply le_trans _ (residueCellLength_bounds hδ hδ1 hL hM hlarge).2.2.2
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity)) (by positivity)

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

def scalarResidueGridPoint {I : Type*} (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (k : Option I → ℤ) : Option I → ℤ := fun i => (r i).val + (m i : ℤ)*k i

noncomputable def scalarResidueGridOffset {I : Type*} (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) : Option I → ℝ :=
  fun i => -((r i).val : ℝ) / m i

noncomputable def scalarResidueGridScale {I : Type*} (L : ℕ) (m : Option I → ℕ) : Option I → ℝ :=
  fun i => (L : ℝ) / m i

theorem scalarResidueGridScale_pos {I : Type*} {L : ℕ} (hL : 0 < L)
    (m : Option I → ℕ) (hm : ∀ i, 0 < m i) (i : Option I) : 0 < scalarResidueGridScale L m i := by
  unfold scalarResidueGridScale
  exact div_pos (by exact_mod_cast hL) (by exact_mod_cast hm i)

theorem scalarResidueGrid_normalized {I : Type*} [Fintype I] {L : ℕ} (hL : 0 < L)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i) (k : Option I → ℤ) :
    rectangularLatticePoint (scalarResidueGridOffset m r) (scalarResidueGridScale L m) k =
      fun i => (scalarResidueGridPoint m r k i : ℝ) / L := by
  funext i
  have hmi : (m i : ℝ) ≠ 0 := by exact_mod_cast (hm i).ne'
  simp only [rectangularLatticePoint, scalarResidueGridOffset, scalarResidueGridScale,
    scalarResidueGridPoint, Int.cast_add, Int.cast_natCast, Int.cast_mul]
  field_simp
  ring

theorem integerScalarCube_iff_normalized {I : Type*} [Fintype I] [DecidableEq I]
    {L : ℕ} (hL : 0 < L) (z : Option I → ℤ) :
    IntegerScalarCube L z ↔ (fun i => (z i : ℝ) / L) ∈ halfOpenScalarCubeDomain I := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have he (t : Finset I) : scalarCubeValue (fun i => (z i : ℝ) / L) t = (integerScalarCubeValue z t : ℝ) / L := by
    simp only [scalarCubeValue_formula, integerScalarCubeValue, Int.cast_add, Int.cast_sum, add_div, Finset.sum_div]
  constructor
  · intro hz t
    rw [he]
    constructor
    · exact div_nonneg (by exact_mod_cast (hz t).1) hLp.le
    · exact (div_lt_one hLp).mpr (by exact_mod_cast (hz t).2)
  · intro hz t
    have ht := hz t
    rw [he] at ht
    constructor
    · have hh : (0 : ℝ) ≤ (integerScalarCubeValue z t : ℝ) := by
        simpa only [zero_mul] using (le_div_iff₀ hLp).mp ht.1
      exact_mod_cast hh
    · exact_mod_cast (div_lt_one hLp).mp ht.2

theorem scalarResidueGridPoint_residue {I : Type*} (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (k : Option I → ℤ) (i : Option I) :
    (scalarResidueGridPoint m r k i : ZMod (m i)) = r i := by
  let : NeZero (m i) := ⟨(hm i).ne'⟩
  simp [scalarResidueGridPoint]

theorem scalarResidueGridPoint_injective {I : Type*} (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) : Function.Injective (scalarResidueGridPoint m r) := by
  intro k l h
  funext i
  have hh := congrFun h i
  have hmi : (m i : ℤ) ≠ 0 := by exact_mod_cast (hm i).ne'
  exact mul_left_cancel₀ hmi (add_left_cancel hh)

theorem scalarResidueGridPoint_surjective {I : Type*} (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (z : Option I → ℤ)
    (hz : ∀ i, (z i : ZMod (m i)) = r i) : ∃ k, scalarResidueGridPoint m r k = z := by
  have hi (i : Option I) : ∃ k : ℤ, z i = (r i).val + (m i : ℤ)*k := by
    let : NeZero (m i) := ⟨(hm i).ne'⟩
    have he : (((r i).val : ℤ) : ZMod (m i)) = (z i : ZMod (m i)) := by simpa using (hz i).symm
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((r i).val : ℤ) (z i) (m i)).mp he
    exact ⟨k, by linarith⟩
  choose k hk using hi
  exact ⟨k, funext (fun i => (hk i).symm)⟩

noncomputable def scalarCubeResidueGridEquiv (I : Type*) [Fintype I] [DecidableEq I]
    (L : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i) :
    ↥(scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m)) ≃
      ↥((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r) := by
  let F : ↥(scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m)) →
      ↥((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r) := fun k => by
    have hk := (mem_scalarCubeGridSet _ _ (scalarResidueGridScale_pos hL m hm) k.val).mp k.property
    rw [scalarResidueGrid_normalized hL m r hm] at hk
    have hc := (integerScalarCube_iff_normalized hL _).mpr hk
    let z : IntegerScalarCubeBox I L := fun i => ⟨scalarResidueGridPoint m r k.val i,
      Finset.mem_Ico.mpr ⟨(integerScalarCube_coordinates hc i).1.le, (integerScalarCube_coordinates hc i).2⟩⟩
    exact ⟨z, Finset.mem_inter.mpr ⟨(mem_integerScalarCubeSet L z).mpr hc,
      (mem_scalarCubeResidueSet L m r z).mpr (scalarResidueGridPoint_residue m r hm k.val)⟩⟩
  apply Equiv.ofBijective F
  constructor
  · intro k l h
    apply Subtype.ext
    apply scalarResidueGridPoint_injective m r hm
    exact funext (fun i => congrArg (fun z : ↥((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r) =>
      (z.val i : ℤ)) h)
  · intro z
    obtain ⟨k,hk⟩ := scalarResidueGridPoint_surjective m r hm (fun i => (z.val i : ℤ))
      ((mem_scalarCubeResidueSet L m r z.val).mp (Finset.mem_inter.mp z.property).2)
    have hc := (mem_integerScalarCubeSet L z.val).mp (Finset.mem_inter.mp z.property).1
    have hmem : k ∈ scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m) := by
      rw [mem_scalarCubeGridSet _ _ (scalarResidueGridScale_pos hL m hm), scalarResidueGrid_normalized hL m r hm, hk]
      exact (integerScalarCube_iff_normalized hL _).mp hc
    refine ⟨⟨k,hmem⟩, ?_⟩
    apply Subtype.ext
    funext i
    apply Subtype.ext
    exact congrFun hk i

theorem scalarCubeResidueGridEquiv_apply (I : Type*) [Fintype I] [DecidableEq I]
    (L : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i)
    (k : ↥(scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m))) (i : Option I) :
    (((scalarCubeResidueGridEquiv I L hL m r hm k).val i : ℤ)) = scalarResidueGridPoint m r k.val i := rfl

theorem scalarCubeResidueWeights_grid_mean (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1)*M ≤ L)
    (φ : (Option I → ℝ) → ℝ) :
    (scalarCubeResidueWeights I L M hL m r hm hmM hsize).mean
      (fun z => φ (fun i => (z i : ℝ) / L)) =
      𝔼 k ∈ scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m),
        φ (rectangularLatticePoint (scalarResidueGridOffset m r) (scalarResidueGridScale L m) k) := by
  rw [scalarCubeResidueWeights_mean]
  let e := scalarCubeResidueGridEquiv I L hL m r hm
  have he (k : ↥(scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m))) :
      rectangularLatticePoint (scalarResidueGridOffset m r) (scalarResidueGridScale L m) k.val =
        fun i => ((e k).val i : ℝ) / L := by
    rw [scalarResidueGrid_normalized hL m r hm]
    funext i
    rfl
  calc
    _ = 𝔼 k : ↥(scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m)),
        φ (rectangularLatticePoint (scalarResidueGridOffset m r) (scalarResidueGridScale L m) k.val) := by
      symm
      exact Fintype.expect_equiv e _ _ (fun k => congrArg φ (he k))
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Fintype.card_coe]
      congr 1
      exact Finset.sum_coe_sort _ (fun k =>
        φ (rectangularLatticePoint (scalarResidueGridOffset m r) (scalarResidueGridScale L m) k))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem FiniteProbabilityWeights.complexMean_im {X : Type*} [Fintype X]
    (p : FiniteProbabilityWeights X) (F : X → ℂ) :
    (p.complexMean F).im = p.mean (fun x => (F x).im) := by
  simp [complexMean, mean, Complex.mul_im]

theorem scalarCubeResidueWeights_grid_complexMean (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1)*M ≤ L)
    (F : (Option I → ℝ) → ℂ) :
    (scalarCubeResidueWeights I L M hL m r hm hmM hsize).complexMean
      (fun z => F (fun i => (z i : ℝ) / L)) =
      𝔼 k ∈ scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m),
        F (rectangularLatticePoint (scalarResidueGridOffset m r) (scalarResidueGridScale L m) k) := by
  apply Complex.ext
  · rw [FiniteProbabilityWeights.complexMean_re, Complex.re_expect]
    exact scalarCubeResidueWeights_grid_mean I L M hL m r hm hmM hsize (fun x => (F x).re)
  · rw [FiniteProbabilityWeights.complexMean_im, Complex.im_expect]
    exact scalarCubeResidueWeights_grid_mean I L M hL m r hm hmM hsize (fun x => (F x).im)

end Erdos3

end

section

namespace Erdos3

theorem residue_index_bounds {L m : ℕ} (hm : 0 < m) (r : ZMod m) (k : ℤ)
    (hk : -(L : ℤ) < (r.val : ℤ) + m * k ∧ (r.val : ℤ) + m * k < L) :
    -(L : ℤ) ≤ k ∧ k < L := by
  let : NeZero m := ⟨hm.ne'⟩
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hr : (r.val : ℤ) < m := by exact_mod_cast ZMod.val_lt r
  have hr0 : (0 : ℤ) ≤ r.val := by positivity
  constructor
  · by_contra! h
    have hmul := mul_le_mul_of_nonneg_left (show k ≤ -(L : ℤ) - 1 by omega) (by positivity : (0 : ℤ) ≤ m)
    have hsize := mul_le_mul_of_nonneg_right hm' (by positivity : (0 : ℤ) ≤ L)
    nlinarith [hk.1]
  · by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℤ) ≤ m)
    have hsize := mul_le_mul_of_nonneg_right hm' (by positivity : (0 : ℤ) ≤ L)
    nlinarith [hk.2]

theorem scalarCubeResidueGrid_index_bounds {I : Type*} [Fintype I] [DecidableEq I]
    {L : ℕ} (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (k : Option I → ℤ)
    (hk : k ∈ scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m)) :
    ∀ i, -(L : ℤ) ≤ k i ∧ k i < L := by
  have hx := (mem_scalarCubeGridSet _ _ (scalarResidueGridScale_pos hL m hm) k).mp hk
  rw [scalarResidueGrid_normalized hL m r hm] at hx
  have hc := (integerScalarCube_iff_normalized hL _).mpr hx
  intro i
  exact residue_index_bounds (hm i) (r i) (k i) (integerScalarCube_coordinates hc i)

theorem scalarCubeResidueGrid_padded_cover {I : Type*} [Fintype I] [DecidableEq I]
    {L P : ℕ} (hL : 0 < L) (hP : 2 * L ≤ P)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i)
    (k : Option I → ℤ)
    (hk : k ∈ scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m)) :
    ∃ x : Option I → Fin P, paddedIntegerPoint L P x = k :=
  paddedIntegerPoint_covers hP k (scalarCubeResidueGrid_index_bounds hL m r hm k hk)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem scalarCubeResidueWeights_riemann (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1)*M ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant I * ((M : ℝ)/L) < volume.real (scalarCubeDomain I))
    (φ : (Option I → ℝ) → ℝ) {K : ℝ≥0} {B : ℝ}
    (hφ : LipschitzWith K φ) (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) :
    |(scalarCubeResidueWeights I L M hL m r hm hmM hsize).mean
        (fun z => φ (fun i => (z i : ℝ) / L)) - ∫ x, φ x ∂scalarCubeMeasure I| ≤
      (2 * B * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K) * ((M : ℝ)/L) := by
  rw [scalarCubeResidueWeights_grid_mean]
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hML : M ≤ L := by nlinarith
  have hδ : (0 : ℝ) ≤ (M : ℝ)/L := by positivity
  have hδ1 : (M : ℝ)/L ≤ 1 := (div_le_one hLp).mpr (by exact_mod_cast hML)
  have hS := scalarResidueGridScale_pos hL m hm
  have hmesh (i : Option I) : 1 / scalarResidueGridScale L m i ≤ (M : ℝ)/L := by
    simp only [scalarResidueGridScale, one_div_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmM i) hLp.le
  have hpos := scalarCubeGridHistogram_mass_pos I (scalarResidueGridOffset m r) _ hS hδ hδ1 hmesh hsmall
  exact (scalarCubeGrid_comparison I _ _ hS hδ hδ1 hmesh hpos φ hφ hB hb).trans_eq (by ring)

end Erdos3

end

section

namespace Erdos3

noncomputable def paddedResidueOffset {I : Type*} (L : ℕ) (m : Option I → ℕ)
    (r : ∀ i, ZMod (m i)) : Option I → ℝ :=
  fun i => ((r i).val - (m i : ℝ) * L) / L

noncomputable def paddedResidueStep {I : Type*} (L : ℕ) (m : Option I → ℕ) : Option I → ℝ :=
  fun i => (m i : ℝ) / L

theorem paddedResidueCoordinates_eq {I : Type*} [Fintype I] {L P : ℕ} (hL : 0 < L)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i)
    (x : Option I → Fin P) :
    rectangularLatticePoint (scalarResidueGridOffset m r) (scalarResidueGridScale L m)
      (paddedIntegerPoint L P x) =
      fun i => paddedResidueOffset L m r i + paddedResidueStep L m i * (x i).val := by
  rw [scalarResidueGrid_normalized hL m r hm]
  funext i
  simp only [scalarResidueGridPoint, paddedIntegerPoint, paddedResidueOffset,
    paddedResidueStep, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  ring

theorem scalarCubeResidueGrid_card (I : Type*) [Fintype I] [DecidableEq I]
    {L : ℕ} (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) :
    (scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m)).card =
      ((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (scalarCubeResidueGridEquiv I L hL m r hm)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def scalarCubeResidueCutoffBudget (I : Type*) [Fintype I] [DecidableEq I]
    (A r : ℝ≥0) (L M : ℕ) : ℝ :=
  scalarCubeBoundaryConstant I * r +
    (2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) +
      scalarCubeCutoffLipschitzConstant I A r) * ((M : ℝ) / L)

theorem scalarCubeResidueCutoff_loss (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant I * ((M : ℝ) / L) <
      volume.real (scalarCubeDomain I))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    {r : ℝ≥0} (hr : 0 < r) :
    (scalarCubeResidueWeights I L M hL m res hm hmM hsize).mean
      (fun z => 1 - inequalityBoundaryCutoff (fun _ : Bool × Finset I => (r : ℝ))
        scalarCubeFace (fun i => (z i : ℝ) / L)) ≤
      scalarCubeResidueCutoffBudget I A r L M := by
  let b := inequalityBoundaryCutoff (fun _ : Bool × Finset I => (r : ℝ)) scalarCubeFace
  have hLip : LipschitzWith (scalarCubeCutoffLipschitzConstant I A r)
      (fun x => 1 - b x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, show (1 - b x) - (1 - b y) = b y - b x by ring, abs_sub_comm]
    exact (scalarCubeBoundaryCutoff_lipschitz I A hA hr).dist_le_mul x y
  have hbound (x : Option I → ℝ) : ‖1 - b x‖ ≤ 1 := by
    have h := inequalityBoundaryCutoff_range (fun _ : Bool × Finset I => (r : ℝ)) scalarCubeFace x
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.2)]
    linarith [h.1]
  have hquad := scalarCubeResidueWeights_riemann I L M hL m res hm hmM hsize hsmall
    (fun x => 1 - b x) hLip zero_le_one hbound
  have hcont := scalarCubeBoundaryCutoff_mass_loss I (show (0 : ℝ) < r from hr)
  have hu := (le_abs_self _).trans hquad
  dsimp only [scalarCubeResidueCutoffBudget]
  dsimp only [b] at hu
  linarith

theorem scalarCubeResidueCutoff_bias (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant I * ((M : ℝ) / L) <
      volume.real (scalarCubeDomain I))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    {r : ℝ≥0} (hr : 0 < r) (F : IntegerScalarCubeBox I L → ℂ)
    (hF : ∀ z, ‖F z‖ ≤ 1) {ζ : ℝ}
    (hbias : ζ ≤ ‖(scalarCubeResidueWeights I L M hL m res hm hmM hsize).complexMean F‖) :
    ζ - scalarCubeResidueCutoffBudget I A r L M ≤
      ‖(scalarCubeResidueWeights I L M hL m res hm hmM hsize).complexMean
        (fun z => (inequalityBoundaryCutoff (fun _ : Bool × Finset I => (r : ℝ))
          scalarCubeFace (fun i => (z i : ℝ) / L) : ℂ) * F z)‖ :=
  FiniteProbabilityWeights.cutoff_bias_lower _ _ F
    (fun _ => inequalityBoundaryCutoff_range _ _ _) hF hbias
    (scalarCubeResidueCutoff_loss I L M hL m res hm hmM hsize hsmall A hA hr)

end Erdos3

end

section

namespace Erdos3

noncomputable def paddedResidueDensityFactor (I : Type*) [Fintype I] (L P : ℕ)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) : ℝ :=
  (P : ℝ) ^ (Fintype.card I + 1) /
    ((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r).card

noncomputable def paddedResidueDensityCap (I : Type*) [Fintype I] (M : ℕ) : ℝ :=
  2 ^ (Fintype.card I + 1) * scalarCubeResidueDensityCap I M

theorem scalarCubeResidue_card_pos (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L) :
    0 < ((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r).card := by
  have hcap := scalarCubeResidueDensityCap_pos I M ((hm none).trans_le (hmM none))
  have h := scalarCubeResidueReference_mass_lower I L M hL m r hm hmM hsize
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  rw [integerScalarCubeReference, FiniteProbabilityWeights.uniform_mass] at h
  by_contra! hz
  have hzero : ((integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r).card = 0 := by omega
  rw [hzero, Nat.cast_zero, zero_div] at h
  exact (not_le_of_gt (inv_pos.mpr hcap)) h

theorem paddedResidueDensityFactor_pos (I : Type*) [Fintype I] [DecidableEq I]
    (L M P : ℕ) (hL : 0 < L) (hP : 0 < P)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i)
    (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L) :
    0 < paddedResidueDensityFactor I L P m r := by
  apply div_pos (pow_pos (by exact_mod_cast hP) _)
  exact_mod_cast scalarCubeResidue_card_pos I L M hL m r hm hmM hsize

theorem paddedResidueDensityFactor_le (I : Type*) [Fintype I] [DecidableEq I]
    (L M P : ℕ) (hL : 0 < L) (hP : P ≤ 4 * L)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i)
    (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L) :
    paddedResidueDensityFactor I L P m r ≤ paddedResidueDensityCap I M := by
  let S := (integerScalarCubeSet I L) ∩ scalarCubeResidueSet I L m r
  have hS : (0 : ℝ) < S.card := by
    exact_mod_cast scalarCubeResidue_card_pos I L M hL m r hm hmM hsize
  have hcap := scalarCubeResidueDensityCap_pos I M ((hm none).trans_le (hmM none))
  have hbase : (0 : ℝ) < (2 * (L : ℝ)) ^ (Fintype.card I + 1) := by positivity
  have h := scalarCubeResidueReference_mass_lower I L M hL m r hm hmM hsize
  let : Nonempty (IntegerScalarCubeBox I L) := ⟨integerScalarCubeBoxZero I L hL⟩
  rw [integerScalarCubeReference, FiniteProbabilityWeights.uniform_mass,
    integerScalarCubeBox_card] at h
  push_cast at h
  have hmass : (2 * (L : ℝ)) ^ (Fintype.card I + 1) ≤
      S.card * scalarCubeResidueDensityCap I M := by
    have hh : 1 / scalarCubeResidueDensityCap I M ≤
        (S.card : ℝ) / (2 * (L : ℝ)) ^ (Fintype.card I + 1) := by
      simpa only [one_div, S] using h
    simpa only [one_mul] using (div_le_div_iff₀ hcap hbase).mp hh
  apply (div_le_iff₀ hS).mpr
  calc
    (P : ℝ) ^ (Fintype.card I + 1) ≤ (2 * (2 * (L : ℝ))) ^ (Fintype.card I + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg P)
        (by exact_mod_cast (show P ≤ 2 * (2 * L) by omega)) _
    _ = 2 ^ (Fintype.card I + 1) * (2 * (L : ℝ)) ^ (Fintype.card I + 1) := mul_pow _ _ _
    _ ≤ 2 ^ (Fintype.card I + 1) * (S.card * scalarCubeResidueDensityCap I M) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = paddedResidueDensityCap I M * S.card := by unfold paddedResidueDensityCap; ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem scalarCubeResidueWeights_padded_mean (I : Type*) [Fintype I] [DecidableEq I]
    (L M P : ℕ) (hL : 0 < L) (hP : 2 * L ≤ P)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i)
    (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) (hw : Function.support w ⊆ halfOpenScalarCubeDomain I)
    (F : (Option I → ℝ) → ℂ) :
    (scalarCubeResidueWeights I L M hL m r hm hmM hsize).complexMean
      (fun z => (w (fun i => (z i : ℝ) / L) : ℂ) * F (fun i => (z i : ℝ) / L)) =
      𝔼 x : Option I → Fin P,
        ((paddedResidueDensityFactor I L P m r *
          w (fun i => paddedResidueOffset L m r i + paddedResidueStep L m i * (x i).val) : ℝ) : ℂ) *
        F (fun i => paddedResidueOffset L m r i + paddedResidueStep L m i * (x i).val) := by
  have hPpos : 0 < P := by omega
  let : Nonempty (Fin P) := ⟨⟨0, hPpos⟩⟩
  let S := scalarCubeGridSet I (scalarResidueGridOffset m r) (scalarResidueGridScale L m)
  let f := fun k => (w (rectangularLatticePoint (scalarResidueGridOffset m r)
    (scalarResidueGridScale L m) k) : ℂ) *
    F (rectangularLatticePoint (scalarResidueGridOffset m r) (scalarResidueGridScale L m) k)
  have hsupport (k) (hk : k ∉ S) : f k = 0 := by
    have hz : w (rectangularLatticePoint (scalarResidueGridOffset m r)
        (scalarResidueGridScale L m) k) = 0 := by
      by_contra h
      exact hk ((mem_scalarCubeGridSet _ _ (scalarResidueGridScale_pos hL m hm) k).mpr (hw h))
    simp only [f, hz, Complex.ofReal_zero, zero_mul]
  rw [scalarCubeResidueWeights_grid_complexMean I L M hL m r hm hmM hsize
    (fun y => (w y : ℂ) * F y)]
  change (𝔼 k ∈ S, f k) = _
  rw [expect_eq_card_ratio_mul_expect S (paddedIntegerPoint L P)
    (paddedIntegerPoint_injective L P)
    (scalarCubeResidueGrid_padded_cover hL hP m r hm) f hsupport]
  have hfactor : (Fintype.card (Option I → Fin P) : ℂ) / S.card =
      (paddedResidueDensityFactor I L P m r : ℂ) := by
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, S,
      scalarCubeResidueGrid_card I hL m r hm, paddedResidueDensityFactor,
      Nat.cast_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hfactor, Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro x _
  dsimp only [f]
  rw [paddedResidueCoordinates_eq hL m r hm x, Complex.ofReal_mul, mul_assoc]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem scalarCubeResidueWeights_padded_bias (I : Type*) [Fintype I] [DecidableEq I]
    (L M P : ℕ) (hL : 0 < L) (hP : 2 * L ≤ P) (hPupper : P ≤ 4 * L)
    (m : Option I → ℕ) (r : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i)
    (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) (hw : Function.support w ⊆ halfOpenScalarCubeDomain I)
    (F : (Option I → ℝ) → ℂ) {ζ : ℝ}
    (hbias : ζ ≤ ‖(scalarCubeResidueWeights I L M hL m r hm hmM hsize).complexMean
      (fun z => (w (fun i => (z i : ℝ) / L) : ℂ) * F (fun i => (z i : ℝ) / L))‖) :
    ζ / paddedResidueDensityCap I M ≤
      ‖𝔼 x : Option I → Fin P,
        (w (fun i => paddedResidueOffset L m r i + paddedResidueStep L m i * (x i).val) : ℂ) *
        F (fun i => paddedResidueOffset L m r i + paddedResidueStep L m i * (x i).val)‖ := by
  have hcap : 0 < paddedResidueDensityCap I M := by
    unfold paddedResidueDensityCap
    exact mul_pos (by positivity)
      (scalarCubeResidueDensityCap_pos I M ((hm none).trans_le (hmM none)))
  have hfactor := paddedResidueDensityFactor_pos I L M P hL (by omega) m r hm hmM hsize
  have hle := paddedResidueDensityFactor_le I L M P hL hPupper m r hm hmM hsize
  have hlaw := scalarCubeResidueWeights_padded_mean I L M P hL hP m r hm hmM hsize w hw F
  simp only [Complex.ofReal_mul, mul_assoc, ← Finset.mul_expect] at hlaw
  rw [hlaw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfactor.le] at hbias
  apply (div_le_iff₀ hcap).mpr
  exact hbias.trans ((mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq (mul_comm _ _))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem scalarCubeResidue_exists_interior_cell (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant I * ((M : ℝ) / L) <
      volume.real (scalarCubeDomain I))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {r : ℝ≥0} (hr : 0 < r)
    {δ η ζ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (hlarge : 2 * (M : ℝ) ≤ δ * L)
    (hmargin : ((Fintype.card I : ℝ) + 1) * δ < r)
    (herror : scalarCubeResidueCutoffBudget I A r L M +
      paddedResidueDensityCap I M * (scalarCubeCutoffLipschitzConstant I A r * δ + η) ≤ ζ)
    (F : (Option I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hbias : ζ ≤ ‖(scalarCubeResidueWeights I L M hL m res hm hmM hsize).complexMean
      (fun z => F (fun i => (z i : ℝ) / L))‖) :
    ∃ N K : ℕ, 0 < N ∧ N ≤ L ∧ δ * L / (2 * M) ≤ (N : ℝ) ∧ 0 < K ∧
      ∃ k : Option I → Fin K,
        (∀ t : Option I → Fin N,
          (fun i => progressionCellCorner (fun _ => N) (paddedResidueOffset L m res)
            (paddedResidueStep L m) k i + paddedResidueStep L m i * (t i).val) ∈ scalarCubeDomain I) ∧
        η ≤ ‖𝔼 t : Option I → Fin N,
          F (fun i => progressionCellCorner (fun _ => N) (paddedResidueOffset L m res)
            (paddedResidueStep L m) k i + paddedResidueStep L m i * (t i).val)‖ := by
  let N := residueCellLength δ L M
  let K := residueCellCount L N
  have hM : 0 < M := (hm none).trans_le (hmM none)
  have hN := residueCellLength_bounds hδ hδ1 hL hM hlarge
  have hK : 0 < K := residueCellCount_pos L N
  have hP : 2 * L ≤ K * N ∧ K * N ≤ 3 * L := residueCellCount_padding hN.1 hN.2.1
  let b := inequalityBoundaryCutoff (fun _ : Bool × Finset I => (r : ℝ)) scalarCubeFace
  let Q := scalarCubeCutoffLipschitzConstant I A r
  let B := paddedResidueDensityCap I M
  have hB : 0 < B := by
    exact mul_pos (by positivity) (scalarCubeResidueDensityCap_pos I M hM)
  have hb : Function.support b ⊆ halfOpenScalarCubeDomain I := by
    intro x hx
    exact scalarCubeDomain_subset_halfOpen I
      (scalarCubeBoundaryCutoff_tsupport_domain I (show (0 : ℝ) < r from hr) (subset_closure hx))
  have hcut := scalarCubeResidueCutoff_bias I L M hL m res hm hmM hsize hsmall A hA hr
    (fun z => F (fun i => (z i : ℝ) / L)) (fun z => hF _) hbias
  have hpad := scalarCubeResidueWeights_padded_bias I L M (K * N) hL hP.1
    (by omega) m res hm hmM hsize b hb F hcut
  have hthreshold : Q * δ + η ≤ (ζ - scalarCubeResidueCutoffBudget I A r L M) / B := by
    apply (le_div_iff₀ hB).mpr
    dsimp only [Q, B]
    nlinarith
  have hpad' := hthreshold.trans hpad
  obtain ⟨k, hinside, hphase⟩ := exists_interior_progression_cell
    (fun _ : Option I => K) (fun _ => N) (fun _ => hK) (fun _ => hN.1)
    (paddedResidueOffset L m res) (paddedResidueStep L m) b (scalarCubeDomain I)
    (scalarCubeBoundaryCutoff_lipschitz I A hA hr) hδ.le zero_lt_one
    (show (Q : ℝ) * δ < Q * δ + η by linarith)
    (fun i => residueCellLength_stride_mesh hδ hδ1 hL hM hlarge (hmM i))
    (fun x => inequalityBoundaryCutoff_range _ _ x)
    (scalarCube_cutoff_safe (show (0 : ℝ) < r from hr) hmargin b Set.Subset.rfl)
    (fun x => F (fun i => paddedResidueOffset L m res i + paddedResidueStep L m i * (x i).val))
    (fun x => hF _) hpad'
  refine ⟨N, K, hN.1, hN.2.1, hN.2.2.1, hK, k, hinside, ?_⟩
  have he (t : Option I → Fin N) := finiteRectangleRefinement_affine
    (fun _ : Option I => K) (fun _ => N) (paddedResidueOffset L m res) (paddedResidueStep L m) k t
  simp only [he, Q, add_sub_cancel_left, div_one] at hphase
  exact hphase

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ScalarCubeHistogramMeasure
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory
open scoped BigOperators Classical

noncomputable def imageMeasure {X Y : Type*} [Fintype X] [MeasurableSpace Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) : Measure Y :=
  ∑ x, ENNReal.ofReal (p.weight x) • Measure.dirac (F x)

theorem imageMeasure_probability {X Y : Type*} [Fintype X] [MeasurableSpace Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) : IsProbabilityMeasure (p.imageMeasure F) := by
  constructor
  simp only [imageMeasure, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x), p.total, ENNReal.ofReal_one]

theorem imageMeasure_apply {X Y : Type*} [Fintype X] [MeasurableSpace Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) (s : Set Y) (hs : MeasurableSet s) :
    p.imageMeasure F s = ∑ x, if F x ∈ s then ENNReal.ofReal (p.weight x) else 0 := by
  simp only [imageMeasure, Measure.finsetSum_apply, Measure.smul_apply, Measure.dirac_apply' _ hs,
    Set.indicator_apply, Pi.one_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp

theorem imageMeasure_integral {X Y : Type*} [Fintype X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : FiniteProbabilityWeights X) (F : X → Y) (φ : Y → ℝ) :
    (∫ y, φ y ∂p.imageMeasure F) = p.mean (fun x => φ (F x)) := by
  rw [imageMeasure, integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (p.nonneg _),
      smul_eq_mul, mean]
  · intro x _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3.FiniteProbabilityWeights

open MeasureTheory
open scoped BigOperators Classical

theorem imageMeasure_pi {D : Type*} [Fintype D] [DecidableEq D]
    {X Y : D → Type*} [∀ d, Fintype (X d)] [∀ d, MeasurableSpace (Y d)]
    (p : ∀ d, FiniteProbabilityWeights (X d)) (F : ∀ d, X d → Y d) :
    Measure.pi (fun d => (p d).imageMeasure (F d)) =
      (pi p).imageMeasure (fun x d => F d (x d)) := by
  let : ∀ d, IsProbabilityMeasure ((p d).imageMeasure (F d)) := fun d => imageMeasure_probability _ _
  apply Measure.pi_eq
  intro s hs
  rw [imageMeasure_apply _ _ _ (MeasurableSet.univ_pi hs)]
  simp_rw [imageMeasure_apply _ _ _ (hs _)]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hw : ENNReal.ofReal ((pi p).weight x) = ∏ d, ENNReal.ofReal ((p d).weight (x d)) :=
    ENNReal.ofReal_prod_of_nonneg (fun d _ => (p d).nonneg (x d))
  rw [hw]
  by_cases hx : ∀ d, F d (x d) ∈ s d
  · have hm : (fun d => F d (x d)) ∈ Set.univ.pi s := fun d _ => hx d
    simp only [hm, ite_true, hx]
  · have hm : (fun d => F d (x d)) ∉ Set.univ.pi s := fun h => hx (fun d => h d (Set.mem_univ _))
    rw [ite_eq_right hm]
    obtain ⟨d,hd⟩ := not_forall.mp hx
    exact (Finset.prod_eq_zero (Finset.mem_univ d) (ite_eq_right hd)).symm

end Erdos3.FiniteProbabilityWeights

end

section

namespace Erdos3

open MeasureTheory

noncomputable def scalarCubeProbabilityDensity (I : Type*) [Fintype I] [DecidableEq I]
    (x : Option I → ℝ) : ℝ := scalarCubeIndicator I x / volume.real (scalarCubeDomain I)

noncomputable def scalarCubeGridDensity (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (x : Option I → ℝ) : ℝ :=
  scalarCubeGridHistogram I a S x / (∫ y, scalarCubeGridHistogram I a S y)

theorem scalarCubeProbabilityDensity_measurable (I : Type*) [Fintype I] [DecidableEq I] :
    Measurable (scalarCubeProbabilityDensity I) := by
  have hm : Measurable (scalarCubeIndicator I) :=
    measurable_const.indicator (halfOpenScalarCubeDomain_measurable I)
  exact hm.div_const _

theorem scalarCubeProbabilityDensity_spec (I : Type*) [Fintype I] [DecidableEq I] :
    Integrable (scalarCubeProbabilityDensity I) ∧
      (∀ x, 0 ≤ scalarCubeProbabilityDensity I x) ∧ (∫ x, scalarCubeProbabilityDensity I x) = 1 := by
  have hV := scalarCubeDomain_volumeReal_pos I
  refine ⟨(scalarCubeIndicator_integrable I).div_const _,
    fun x => div_nonneg (scalarCubeIndicator_range I x).1 hV.le, ?_⟩
  change (∫ x, scalarCubeIndicator I x / volume.real (scalarCubeDomain I)) = 1
  rw [integral_div, scalarCubeIndicator_integral, div_self hV.ne']

theorem scalarCubeProbabilityDensity_measure (I : Type*) [Fintype I] [DecidableEq I] :
    realDensityMeasure volume (scalarCubeProbabilityDensity I) = scalarCubeMeasure I := by
  have h := scalarCubeProbabilityDensity_spec I
  let : IsFiniteMeasure (realDensityMeasure volume (scalarCubeProbabilityDensity I)) :=
    realDensityMeasure_finite volume _ h.1 h.2.1
  apply finiteMeasure_eq_of_integrals
  intro φ _
  rw [realDensityMeasure_integral _ _ (scalarCubeProbabilityDensity_measurable I) h.2.1]
  exact scalarCubeIndicator_test I φ

theorem scalarCubeGridDensity_measurable (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) : Measurable (scalarCubeGridDensity I a S) := by
  have hm : Measurable (scalarCubeIndicator I) :=
    measurable_const.indicator (halfOpenScalarCubeDomain_measurable I)
  have hh : Measurable (scalarCubeGridHistogram I a S) := by
    have he : scalarCubeGridHistogram I a S =
        fun x => scalarCubeIndicator I (rectangularLatticeSample a S x) :=
      funext (scalarCubeGridHistogram_eq I a S hS)
    rw [he]
    exact hm.comp (rectangularLatticeSample_measurable a S)
  exact hh.div_const _

theorem scalarCubeGridDensity_spec (I : Type*) [Fintype I] [DecidableEq I]
    (a S : Option I → ℝ) (hS : ∀ i, 0 < S i) (hpos : 0 < ∫ x, scalarCubeGridHistogram I a S x) :
    Integrable (scalarCubeGridDensity I a S) ∧ (∀ x, 0 ≤ scalarCubeGridDensity I a S x) ∧
      (∫ x, scalarCubeGridDensity I a S x) = 1 := by
  refine ⟨(scalarCubeGridHistogram_integrable I a S).div_const _, ?_, ?_⟩
  · intro x
    unfold scalarCubeGridDensity
    rw [scalarCubeGridHistogram_eq I a S hS]
    exact div_nonneg (scalarCubeIndicator_range I _).1 hpos.le
  · unfold scalarCubeGridDensity
    rw [integral_div, div_self hpos.ne']

theorem scalarCubeResidue_imageMeasure (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1)*M ≤ L)
    (hpos : 0 < ∫ x, scalarCubeGridHistogram I (scalarResidueGridOffset m r) (scalarResidueGridScale L m) x) :
    (scalarCubeResidueWeights I L M hL m r hm hmM hsize).imageMeasure
      (fun z i => (z i : ℝ) / L) =
      (realDensityMeasure volume (scalarCubeGridDensity I (scalarResidueGridOffset m r) (scalarResidueGridScale L m))).map
        (rectangularLatticeSample (scalarResidueGridOffset m r) (scalarResidueGridScale L m)) := by
  have hS := scalarResidueGridScale_pos hL m hm
  have hs := scalarCubeGridDensity_spec I _ _ hS hpos
  have hmeas := scalarCubeGridDensity_measurable I (scalarResidueGridOffset m r)
    (scalarResidueGridScale L m) hS
  let : IsProbabilityMeasure ((scalarCubeResidueWeights I L M hL m r hm hmM hsize).imageMeasure
      (fun z i => (z i : ℝ) / L)) := FiniteProbabilityWeights.imageMeasure_probability _ _
  let : IsFiniteMeasure (realDensityMeasure volume
      (scalarCubeGridDensity I (scalarResidueGridOffset m r) (scalarResidueGridScale L m))) :=
    realDensityMeasure_finite _ _ hs.1 hs.2.1
  apply finiteMeasure_eq_of_integrals
  intro φ hφ
  rw [FiniteProbabilityWeights.imageMeasure_integral,
    integral_map (rectangularLatticeSample_measurable _ _).aemeasurable hφ.aestronglyMeasurable,
    realDensityMeasure_integral _ _ hmeas hs.2.1]
  rw [scalarCubeResidueWeights_grid_mean]
  exact (scalarCubeGridHistogram_mean I _ _ hS φ).symm

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.NormalizedExpectationWeights
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

noncomputable def ofDensity {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (htotal : (𝔼 x, w x) = 1) : FiniteProbabilityWeights X where
  weight x := (Fintype.card X : ℝ)⁻¹ * w x
  nonneg x := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hw x)
  total := by
    rw [← Finset.mul_sum]
    simpa only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm] using htotal

theorem ofDensity_mean {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (htotal : (𝔼 x, w x) = 1) (f : X → ℝ) :
    (ofDensity w hw htotal).mean f = 𝔼 x, w x * f x := by
  simp only [mean, ofDensity, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem ofDensity_complexMean {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (htotal : (𝔼 x, w x) = 1) (f : X → ℂ) :
    (ofDensity w hw htotal).complexMean f = 𝔼 x, (w x : ℂ) * f x := by
  simp only [complexMean, ofDensity, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
    Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem reweight_mean {X : Type*} [Fintype X] (p : FiniteProbabilityWeights X)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (htotal : p.mean w = 1) (f : X → ℝ) :
    (p.reweight w hw htotal).mean f = p.mean (fun x => w x * f x) := by
  simp only [mean, reweight, mul_assoc]

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCoefficientSubspace
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct Classical

noncomputable def integerContractedRow {σ J : Type*}
    (frequency : (σ →₀ ℕ) → J → ℤ) (P : MvPolynomial σ ℤ) : J → ℤ :=
  fun j => ∑ d ∈ P.support, P.coeff d * frequency d j

theorem integerContractedRow_cast {σ J : Type*}
    (Λ : VectorPolynomial σ ℝ (J → ℝ) →ₗ[ℝ] ℝ)
    (frequency : (σ →₀ ℕ) → J → ℤ) {h : ℕ}
    (hfrequency : ∀ d : σ →₀ ℕ, d.degree = h → ∀ j,
      Λ (MvPolynomial.monomial d 1 ⊗ₜ[ℝ] Pi.single j 1) = (frequency d j : ℝ))
    {P : MvPolynomial σ ℤ} (hP : P.IsHomogeneous h) (j : J) :
    (integerContractedRow frequency P j : ℝ) = contractedRow Λ (MvPolynomial.map (Int.castRingHom ℝ) P) j := by
  change _ = ((TensorProduct.curry Λ).flip (Pi.single j 1)) (MvPolynomial.map (Int.castRingHom ℝ) P)
  rw [polynomialFunctional_map_expansion]
  simp only [integerContractedRow, Int.cast_sum, Int.cast_mul, Int.coe_castRingHom]
  apply Finset.sum_congr rfl
  intro d hd
  have hdeg : d.degree = h := by
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hP (MvPolynomial.mem_support_iff.mp hd)
  change _ = ((P.coeff d : ℤ) : ℝ) * Λ (MvPolynomial.monomial d 1 ⊗ₜ[ℝ] Pi.single j 1)
  rw [hfrequency d hdeg j]

theorem integerContractedRow_coefficientFunctional {σ J : Type*} [Fintype J]
    (frequency : (σ →₀ ℕ) → J → ℤ) {P : MvPolynomial σ ℤ} {h : ℕ}
    (hP : P.IsHomogeneous h) (j : J) :
    (integerContractedRow frequency P j : ℝ) = contractedRow
      (coefficientFunctional (fun d j => (frequency d j : ℝ)))
      (MvPolynomial.map (Int.castRingHom ℝ) P) j :=
  integerContractedRow_cast _ frequency (fun d _ j => coefficientFunctional_unit _ d j) hP j

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators Classical

theorem integer_cube_root_bound {K : Type*} {q : ℕ}
    (root : K → ℤ) (difference : Fin q → K → ℤ) {L : ℝ}
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L) :
    ∀ k, |(root k : ℝ)| ≤ L := by
  intro k
  simpa only [affineSite, Finset.sum_empty, add_zero] using hsite ∅ k

theorem integer_cube_difference_bound {K : Type*} {q : ℕ}
    (root : K → ℤ) (difference : Fin q → K → ℤ) {L : ℝ}
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L) :
    ∀ i k, |(difference i k : ℝ)| ≤ 2 * L := by
  intro i k
  have he : (difference i k : ℝ) =
      ((affineSite root difference {i} (some k) : ℤ) : ℝ) - (root k : ℝ) := by
    simp [affineSite]
  rw [he]
  have ht := hsite {i} k
  have hr := integer_cube_root_bound root difference hsite k
  exact (abs_sub _ _).trans (by linarith)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

theorem integerCubeWitnessBound_le_polynomial (q : ℕ) {H D : ℝ}
    (hH : 0 ≤ H) (hD : 0 ≤ D) :
    integerCubeWitnessBound q H D ≤
      (q.factorial : ℝ) * (2 + (q : ℝ) * (q + 1)) * (1 + H + D) ^ (q + 2) := by
  let M := 1 + H + D
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hDq : D ^ q ≤ M ^ q := pow_le_pow_left₀ hD (by dsimp [M]; linarith) q
  have hDm : D ^ (q - 1) ≤ M ^ q :=
    (pow_le_pow_left₀ hD (by dsimp [M]; linarith) (q - 1)).trans
      (pow_le_pow_right₀ hM (Nat.sub_le _ _))
  have hHM : 1 + H ≤ M := by dsimp [M]; linarith
  have hA : (q.factorial : ℝ) * D ^ q ≤ (q.factorial : ℝ) * M ^ q :=
    mul_le_mul_of_nonneg_left hDq (Nat.cast_nonneg _)
  have hB : (q : ℝ) * ((q.factorial : ℝ) * D ^ (q - 1) * (1 + H)) ≤
      (q : ℝ) * (q.factorial : ℝ) * M ^ (q + 1) := by
    calc
      _ ≤ (q : ℝ) * ((q.factorial : ℝ) * M ^ q * M) := by gcongr
      _ = _ := by rw [pow_succ]; ring
  have hfactor : (q : ℝ) * D + 1 ≤ ((q : ℝ) + 1) * M := by
    have hd : D ≤ M := by dsimp [M]; linarith
    nlinarith [show (0 : ℝ) ≤ (q : ℝ) from Nat.cast_nonneg q]
  have hbase : 2 + H ≤ 2 * M := by dsimp [M]; linarith
  have hpow : M ^ (q + 1) ≤ M ^ (q + 2) := pow_le_pow_right₀ hM (by omega)
  unfold integerCubeWitnessBound integerFormMassBound
  calc
    _ ≤ (q.factorial : ℝ) * M ^ q * (2 * M) +
        (((q : ℝ) + 1) * M) * ((q : ℝ) * (q.factorial : ℝ) * M ^ (q + 1)) := by
      exact add_le_add (mul_le_mul hA hbase (by positivity) (by positivity))
        (mul_le_mul hfactor hB (by positivity) (by positivity))
    _ = 2 * (q.factorial : ℝ) * M ^ (q + 1) +
        ((q : ℝ) * (q + 1) * (q.factorial : ℝ)) * M ^ (q + 2) := by
      simp only [pow_succ]
      ring
    _ ≤ 2 * (q.factorial : ℝ) * M ^ (q + 2) +
        ((q : ℝ) * (q + 1) * (q.factorial : ℝ)) * M ^ (q + 2) := by gcongr
    _ = _ := by dsimp [M]; ring

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators TensorProduct Classical

theorem exists_bounded_integer_mode_witness {K J : Type*} [Fintype K] [Fintype J] {q : ℕ}
    (W : Submodule ℝ (J → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {H D C : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hroot : ∀ k, |(root k : ℝ)| ≤ H) (hdiff : ∀ i k, |(difference i k : ℝ)| ≤ D)
    (frequency : ((Option K) →₀ ℕ) → J → ℤ) (h : ℕ)
    (hbound : ∀ d, d.degree = h → ∀ j, |(frequency d j : ℝ)| ≤ C)
    (hnonfactor : ¬ ∃ M : (Finset (Fin q) → W) →ₗ[ℝ] ℝ,
      ∀ p, VectorPolynomial.Homogeneous h p →
        VectorPolynomial.coefficientFunctional (fun d j => (frequency d j : ℝ))
          (VectorPolynomial.map W.subtype p) = M (VectorPolynomial.siteEvaluation
          (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ P : Fin h → MvPolynomial (Option K) ℤ,
      (∀ i, (P i).IsHomogeneous 1 ∧
        realPolynomialMass (map (Int.castRingHom ℝ) (P i)) ≤ integerCubeWitnessBound q H D) ∧
      (∀ s : Finset (Fin q), ∃ i, eval (affineSite root difference s) (P i) = 0) ∧
      (∀ j, |(VectorPolynomial.integerContractedRow frequency (∏ i, P i) j : ℝ)| ≤
        C * integerCubeWitnessBound q H D ^ h) ∧
      ∃ w : W, (∑ j, (VectorPolynomial.integerContractedRow frequency (∏ i, P i) j : ℝ) * w.val j) ≠ 0 := by
  obtain ⟨P, hP, hz, hb, w, hw⟩ := exists_bounded_ambient_mode_witness W root difference hlin
    hH hD hC hroot hdiff (VectorPolynomial.coefficientFunctional (fun d j => (frequency d j : ℝ)))
    h (VectorPolynomial.coefficientFunctional_rowBound _ hbound) hnonfactor
  have hp : (∏ i, P i).IsHomogeneous h := by
    simpa using IsHomogeneous.prod Finset.univ P (fun _ => 1) (fun i _ => (hP i).1)
  have hcast (j : J) := VectorPolynomial.integerContractedRow_coefficientFunctional frequency hp j
  refine ⟨P, hP, hz, ?_, w, ?_⟩
  · intro j
    rw [hcast j]
    exact hb j
  · simp_rw [hcast]
    exact hw

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators TensorProduct Classical

theorem rowPolynomial_homogeneous {σ R : Type*} [Fintype σ] [CommRing R] (a : σ → R) :
    (rowPolynomial a).IsHomogeneous 1 :=
  IsHomogeneous.sum Finset.univ _ 1 (fun i _ => isHomogeneous_C_mul_X (a i) i)

theorem VectorPolynomial.integerContractedRow_apply {σ J : Type*} [Fintype J]
    (frequency : (σ →₀ ℕ) → J → ℤ) {P : MvPolynomial σ ℤ} {h : ℕ}
    (hP : P.IsHomogeneous h) (w : J → ℝ) :
    (∑ j, (integerContractedRow frequency P j : ℝ) * w j) =
      coefficientFunctional (fun d j => (frequency d j : ℝ))
        ((MvPolynomial.map (Int.castRingHom ℝ) P) ⊗ₜ[ℝ] w) := by
  simp_rw [integerContractedRow_coefficientFunctional frequency hP]
  exact contractedRow_apply _ _ w

namespace BooleanCubeKernel

theorem exists_bounded_integer_mode_rows {K J : Type*} [Fintype K] [Fintype J] {q : ℕ}
    (W : Submodule ℝ (J → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {H D C : ℝ} (hH : 0 ≤ H) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (hroot : ∀ k, |(root k : ℝ)| ≤ H) (hdiff : ∀ i k, |(difference i k : ℝ)| ≤ D)
    (frequency : ((Option K) →₀ ℕ) → J → ℤ) (h : ℕ)
    (hbound : ∀ d, d.degree = h → ∀ j, |(frequency d j : ℝ)| ≤ C)
    (hnonfactor : ¬ ∃ M : (Finset (Fin q) → W) →ₗ[ℝ] ℝ,
      ∀ p, VectorPolynomial.Homogeneous h p →
        VectorPolynomial.coefficientFunctional (fun d j => (frequency d j : ℝ))
          (VectorPolynomial.map W.subtype p) = M (VectorPolynomial.siteEvaluation
          (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ rows : Fin h → Option K → ℤ,
      (∀ i k, |(rows i k : ℝ)| ≤ integerCubeWitnessBound q H D) ∧
      (∀ s : Finset (Fin q), ∃ i, (∑ k, rows i k * affineSite root difference s k) = 0) ∧
      (∀ j, |(VectorPolynomial.integerContractedRow frequency (∏ i, rowPolynomial (rows i)) j : ℝ)| ≤
        C * integerCubeWitnessBound q H D ^ h) ∧
      ∃ w : W, (∑ j, (VectorPolynomial.integerContractedRow frequency
        (∏ i, rowPolynomial (rows i)) j : ℝ) * w.val j) ≠ 0 := by
  obtain ⟨P, hP, hz, hb, hw⟩ := exists_bounded_integer_mode_witness W root difference hlin
    hH hD hC hroot hdiff frequency h hbound hnonfactor
  let rows := fun i => polynomialLinearRow (P i)
  have hp (i : Fin h) : rowPolynomial (rows i) = P i :=
    (homogeneous_eq_rowPolynomial _ (hP i).1).symm
  have hprod : (∏ i, rowPolynomial (rows i)) = ∏ i, P i := by simp_rw [hp]
  refine ⟨rows, ?_, ?_, ?_, ?_⟩
  · intro i k
    exact (integer_coefficient_le_mass (P i) (Finsupp.single k 1)).trans (hP i).2
  · intro s
    obtain ⟨i, hi⟩ := hz s
    refine ⟨i, ?_⟩
    change (∑ k, polynomialLinearRow (P i) k * affineSite root difference s k) = 0
    rw [← homogeneous_eval_eq_row _ (hP i).1]
    exact hi
  · rw [hprod]
    exact hb
  · rw [hprod]
    exact hw

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def affineParameterSubstitution {I K : Type*} [Fintype K]
    (b : Option K → I → ℝ) (j : I) : MvPolynomial K ℝ :=
  MvPolynomial.C (b none j) + rowPolynomial (fun k => b (some k) j)

theorem dehomogenize_rowPolynomial {K : Type*} [Fintype K] (a : Option K → ℝ) :
    MvPolynomial.aeval dehomogenizingSubstitution (rowPolynomial a) =
      MvPolynomial.C (a none) + rowPolynomial (fun k => a (some k)) := by
  simp [rowPolynomial, dehomogenizingSubstitution, Fintype.sum_option]

theorem affineParameterSubstitution_degree {I K : Type*} [Fintype K]
    (b : Option K → I → ℝ) (j : I) : (affineParameterSubstitution b j).totalDegree ≤ 1 := by
  apply (MvPolynomial.totalDegree_add _ _).trans
  exact max_le (by simp) (rowPolynomial_homogeneous (fun k => b (some k) j)).totalDegree_le

theorem affineParameterSubstitution_eval {I K : Type*} [Fintype K]
    (b : Option K → I → ℝ) (t : K → ℝ) (j : I) :
    MvPolynomial.aeval t (affineParameterSubstitution b j) =
      b none j + ∑ k, b (some k) j * t k := by
  change MvPolynomial.eval t (affineParameterSubstitution b j) = _
  rw [affineParameterSubstitution, map_add, MvPolynomial.eval_C, rowPolynomial_eval]

noncomputable def affineModeLift {K W : Type*} [AddCommGroup W] [Module ℝ W]
    (Λ : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) : VectorPolynomial (Option K) ℝ W →ₗ[ℝ] ℝ :=
  Λ.comp (substitute dehomogenizingSubstitution)

theorem affineModeLift_substitute {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W]
    (Λ : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (p : VectorPolynomial I ℝ W)
    (b : Option K → I → ℝ) :
    affineModeLift Λ (substitute (fun j => rowPolynomial (fun k => b k j)) p) =
      Λ (substitute (affineParameterSubstitution b) p) := by
  rw [affineModeLift, LinearMap.comp_apply, substitute_comp]
  simp only [dehomogenize_rowPolynomial]
  rfl

theorem coefficientModePolynomial_affine_eval {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W]
    (Λ : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (p : VectorPolynomial I ℝ W)
    (b : Option K → I → ℝ) :
    MvPolynomial.eval (fun z => b z.1 z.2) (coefficientModePolynomial (affineModeLift Λ) p) =
      Λ (substitute (affineParameterSubstitution b) p) := by
  rw [coefficientModePolynomial_eval, affineModeLift_substitute]

theorem coefficientModePolynomial_degreeLE {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (p : VectorPolynomial I ℝ W)
    {h : ℕ} (hp : DegreeLE (1 : I → ℕ) h p) :
    (coefficientModePolynomial L p).totalDegree ≤ h := by
  unfold coefficientModePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro d hd
  apply (mapPolynomialCoefficients_degree _ _).trans
  apply parameterPolynomialPullback_degree
  have hb : d.sum (fun _ n => n) ≤ h := by
    simpa only [Finsupp.weight_apply, Pi.one_def, smul_eq_mul, mul_one] using
      (degreeLE_iff (1 : I → ℕ) h p).mp hp d hd
  exact (MvPolynomial.totalDegree_monomial_le d 1).trans hb

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators

theorem rowPolynomial_integer_site {I K : Type*} [Fintype K]
    (site : K → ℤ) (b : K → I → ℝ) :
    (fun i => MvPolynomial.aeval (fun k => (site k : ℝ)) (rowPolynomial (fun k => b k i))) =
      integerSiteValue site b := by
  funext i
  change MvPolynomial.eval (fun k => (site k : ℝ)) (rowPolynomial (fun k => b k i)) = _
  rw [rowPolynomial_eval]
  change (∑ k, b k i * (site k : ℝ)) = (∑ k, site k • b k) i
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  change b k i * (site k : ℝ) = site k • b k i
  rw [zsmul_eq_mul, mul_comm]

theorem exists_absorbed_integer_site_tests {A I K S : Type*} {W : A → Type*}
    [Fintype A] [Fintype K] [Fintype S] [DecidableEq S]
    [∀ a, AddCommGroup (W a)] [∀ a, Module ℝ (W a)]
    (h : A → ℕ) (site : S → K → ℤ)
    (L : ∀ a, VectorPolynomial K ℝ (W a) →ₗ[ℝ] ℝ)
    (hfactor : ∀ a, ∃ M : (S → W a) →ₗ[ℝ] ℝ,
      ∀ q, DegreeLE (1 : K → ℕ) (h a) q →
        L a q = M (siteEvaluation (fun s k => (site s k : ℝ)) q))
    (p : ∀ a, VectorPolynomial I ℝ (W a)) (hp : ∀ a, DegreeLE (1 : I → ℕ) (h a) (p a))
    (low : (K → I → ℝ) → ℝ)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1) :
    ∃ test' : S → (I → ℝ) → ℂ, (∀ s x, ‖test' s x‖ ≤ 1) ∧ ∀ b,
      character ((low b + ∑ a, L a (substitute (fun i => rowPolynomial (fun k => b k i)) (p a)) : ℝ) :
        CircleFourier.Circle) * (∏ s, test s (integerSiteValue (site s) b)) =
      character (low b : CircleFourier.Circle) * (∏ s, test' s (integerSiteValue (site s) b)) := by
  have hf (a : A) : ∃ M : (S → W a) →ₗ[ℝ] ℝ,
      ∀ q, Homogeneous (h a) q → L a (substitute dehomogenizingSubstitution q) =
        M (siteEvaluation (fun s (k : Option K) => k.elim 1 (fun k => (site s k : ℝ))) q) := by
    obtain ⟨M, hM⟩ := hfactor a
    exact ⟨M, (homogeneous_site_factorization_iff (h a)
      (fun s k => (site s k : ℝ)) (L a) M).mpr hM⟩
  obtain ⟨test', ht, he⟩ := exists_absorbed_polynomial_site_tests h
    (fun s k => (site s k : ℝ)) L hf p hp
    (fun (b : K → I → ℝ) i => rowPolynomial (fun k => b k i))
    (fun b i => (rowPolynomial_homogeneous (fun k => b k i)).totalDegree_le) low test htest
  refine ⟨test', ht, ?_⟩
  intro b
  simpa only [rowPolynomial_integer_site] using he b

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.BooleanCubeKernel

open MvPolynomial
open scoped BigOperators TensorProduct Classical

def cubeModePolynomialBudget (q : ℕ) (L : ℝ) : ℝ :=
  (q.factorial : ℝ) * (2 + (q : ℝ) * (q + 1)) * (1 + 3 * L) ^ (q + 2)

theorem integerCubeWitnessBound_le_vertex_budget (q : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    integerCubeWitnessBound q L (2 * L) ≤ cubeModePolynomialBudget q L := by
  have he : 1 + L + 2 * L = 1 + 3 * L := by ring
  simpa only [cubeModePolynomialBudget, he] using
    integerCubeWitnessBound_le_polynomial q hL (show 0 ≤ 2 * L by positivity)

theorem exists_vertex_bounded_integer_mode {K J : Type*} [Fintype K] [Fintype J] {q : ℕ}
    (W : Submodule ℝ (J → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ((Option K) →₀ ℕ) → J → ℤ) (h : ℕ)
    (hbound : ∀ d, d.degree = h → ∀ j, |(frequency d j : ℝ)| ≤ C)
    (hnonfactor : ¬ ∃ M : (Finset (Fin q) → W) →ₗ[ℝ] ℝ,
      ∀ p, VectorPolynomial.Homogeneous h p →
        VectorPolynomial.coefficientFunctional (fun d j => (frequency d j : ℝ))
          (VectorPolynomial.map W.subtype p) = M (VectorPolynomial.siteEvaluation
          (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ rows : Fin h → Option K → ℤ,
      (∀ i k, |(rows i k : ℝ)| ≤ cubeModePolynomialBudget q L) ∧
      (∀ s : Finset (Fin q), ∃ i, (∑ k, rows i k * affineSite root difference s k) = 0) ∧
      (∀ j, |(VectorPolynomial.integerContractedRow frequency (∏ i, rowPolynomial (rows i)) j : ℝ)| ≤
        C * cubeModePolynomialBudget q L ^ h) ∧
      ∃ w : W, (∑ j, (VectorPolynomial.integerContractedRow frequency
        (∏ i, rowPolynomial (rows i)) j : ℝ) * w.val j) ≠ 0 := by
  obtain ⟨rows, hr, hz, hb, hw⟩ := exists_bounded_integer_mode_rows W root difference hlin
    hL (show 0 ≤ 2 * L by positivity) hC
    (integer_cube_root_bound root difference hsite)
    (integer_cube_difference_bound root difference hsite) frequency h hbound hnonfactor
  have hbudget := integerCubeWitnessBound_le_vertex_budget q hL
  refine ⟨rows, (fun i k => (hr i k).trans hbudget), hz, ?_, hw⟩
  intro j
  exact (hb j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integerCubeWitnessBound_nonneg q hL (by positivity)) hbudget h) hC)

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3.VectorPolynomial

theorem degreeLE_dehomogenize {K W : Type*} [AddCommGroup W] [Module ℝ W]
    {h : ℕ} {p : VectorPolynomial (Option K) ℝ W}
    (hp : DegreeLE (1 : Option K → ℕ) h p) :
    DegreeLE (1 : K → ℕ) h (substitute dehomogenizingSubstitution p) := by
  apply degreeLE_substitute_affine _ _ p hp
  intro k
  cases k <;> simp [dehomogenizingSubstitution]

theorem affineModeLift_factorization_iff {K S W : Type*} [AddCommGroup W] [Module ℝ W]
    (h : ℕ) (site : S → K → ℝ) (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    (M : (S → W) →ₗ[ℝ] ℝ) :
    (∀ q, Homogeneous h q → affineModeLift L q =
      M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q)) ↔
    (∀ q, DegreeLE (1 : Option K → ℕ) h q → affineModeLift L q =
      M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q)) := by
  constructor
  · intro hf q hq
    have ho := (homogeneous_site_factorization_iff h site L M).mp hf
    change L (substitute dehomogenizingSubstitution q) = _
    rw [← siteEvaluation_dehomogenize]
    exact ho _ (degreeLE_dehomogenize hq)
  · intro hf q hq
    exact hf q (homogeneous_degreeLE hq)

theorem affineModeLift_exists_factorization_iff {K S W : Type*}
    [AddCommGroup W] [Module ℝ W]
    (h : ℕ) (site : S → K → ℝ) (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) :
    (∃ M : (S → W) →ₗ[ℝ] ℝ, ∀ q, Homogeneous h q → affineModeLift L q =
      M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q)) ↔
    (∃ M : (S → W) →ₗ[ℝ] ℝ, ∀ q, DegreeLE (1 : Option K → ℕ) h q → affineModeLift L q =
      M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q)) :=
  exists_congr (fun M => affineModeLift_factorization_iff h site L M)

theorem exists_highest_affine_nonfactor {K S : Type*} {m : ℕ} {W : Fin m → Type*}
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (site : S → K → ℝ) (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (hbad : ∃ i, ¬∃ M : (S → W i) →ₗ[ℝ] ℝ,
      ∀ q, Homogeneous (i.val + 1) q → affineModeLift (L i) q =
        M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q)) :
    ∃ i, (¬∃ M : (S → W i) →ₗ[ℝ] ℝ,
      ∀ q, Homogeneous (i.val + 1) q → affineModeLift (L i) q =
        M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q)) ∧
      ∀ j, i < j → ∃ M : (S → W j) →ₗ[ℝ] ℝ,
        ∀ q, DegreeLE (1 : Option K → ℕ) (j.val + 1) q → affineModeLift (L j) q =
          M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q) := by
  obtain ⟨i, hi, hh⟩ := exists_highest_exceptional_layer _ hbad
  refine ⟨i, hi, ?_⟩
  intro j hj
  exact (affineModeLift_exists_factorization_iff (j.val + 1) site (L j)).mp (hh j hj)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators

theorem exists_absorbed_affine_site_tests {A I K S : Type*} {W : A → Type*}
    [Fintype A] [Fintype K] [Fintype S] [DecidableEq S]
    [∀ a, AddCommGroup (W a)] [∀ a, Module ℝ (W a)]
    (h : A → ℕ) (site : S → K → ℝ)
    (Λ : ∀ a, VectorPolynomial K ℝ (W a) →ₗ[ℝ] ℝ)
    (hfactor : ∀ a, ∃ M : (S → W a) →ₗ[ℝ] ℝ,
      ∀ q, Homogeneous (h a) q → affineModeLift (Λ a) q =
        M (siteEvaluation (fun s (i : Option K) => i.elim 1 (site s)) q))
    (p : ∀ a, VectorPolynomial I ℝ (W a)) (hp : ∀ a, DegreeLE (1 : I → ℕ) (h a) (p a))
    (low : (Option K → I → ℝ) → ℝ)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1) :
    ∃ test' : S → (I → ℝ) → ℂ, (∀ s x, ‖test' s x‖ ≤ 1) ∧ ∀ b,
      character ((low b + ∑ a, MvPolynomial.eval (fun z => b z.1 z.2)
        (coefficientModePolynomial (affineModeLift (Λ a)) (p a)) : ℝ) : CircleFourier.Circle) *
        (∏ s, test s (fun i => b none i + ∑ k, b (some k) i * site s k)) =
      character (low b : CircleFourier.Circle) *
        (∏ s, test' s (fun i => b none i + ∑ k, b (some k) i * site s k)) := by
  obtain ⟨test', htest', he⟩ := exists_absorbed_polynomial_site_tests h site Λ hfactor p hp
    affineParameterSubstitution affineParameterSubstitution_degree low test htest
  refine ⟨test', htest', ?_⟩
  intro b
  simpa only [coefficientModePolynomial_affine_eval, affineParameterSubstitution_eval] using he b

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open CircleFourier MvPolynomial
open scoped BigOperators Classical

def FiniteSitePhaseRemoval {h : ℕ} {S K X V : Type*}
    [Fintype S] [Fintype K] [Fintype X] [AddCommGroup V]
    (site : S → K → ℤ) (rows : Fin h → K → ℤ) : Prop :=
  ∀ (base : K → V) (shift : X → V) (phase : (K → V) → ℝ) (test : S → V → ℂ),
    (∀ s v, ‖test s v‖ ≤ 1) →
    ‖𝔼 x, character (phase (rowShiftedTuple base rows shift x) : CircleFourier.Circle) *
      ∏ s, test s (integerSiteValue (site s) (rowShiftedTuple base rows shift x))‖ ^ (2 ^ h) ≤
      ‖𝔼 u, 𝔼 v, character ((additiveBoxDifference h
        (fun x (_ : Unit) => phase (rowShiftedTuple base rows shift x)) u v () : ℝ) : CircleFourier.Circle)‖

theorem finiteSitePhaseRemoval_of_annihilates {h : ℕ} {S K X V : Type*}
    [Fintype S] [Fintype K] [Fintype X] [Nonempty X] [AddCommGroup V]
    (hh : 0 < h) (site : S → K → ℤ) (rows : Fin h → K → ℤ)
    (hzero : ∀ s, ∃ i, (∑ k, rows i k * site s k) = 0) :
    FiniteSitePhaseRemoval (X := X) (V := V) site rows := by
  intro base shift phase test htest
  exact row_shifted_site_phase_cauchySchwarz hh site base rows shift hzero phase test htest

namespace BooleanCubeKernel

theorem exists_vertex_mode_with_phase_removal {K J X V : Type*}
    [Fintype K] [Fintype J] [Fintype X] [Nonempty X] [AddCommGroup V] {q h : ℕ}
    (hh : 0 < h) (W : Submodule ℝ (J → ℝ)) (root : K → ℤ) (difference : Fin q → K → ℤ)
    (hlin : LinearIndependent ℝ (fun i k => (difference i k : ℝ)))
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hsite : ∀ (s : Finset (Fin q)) k, |((affineSite root difference s (some k) : ℤ) : ℝ)| ≤ L)
    (frequency : ((Option K) →₀ ℕ) → J → ℤ)
    (hbound : ∀ d, d.degree = h → ∀ j, |(frequency d j : ℝ)| ≤ C)
    (hnonfactor : ¬ ∃ M : (Finset (Fin q) → W) →ₗ[ℝ] ℝ,
      ∀ p, VectorPolynomial.Homogeneous h p →
        VectorPolynomial.coefficientFunctional (fun d j => (frequency d j : ℝ))
          (VectorPolynomial.map W.subtype p) = M (VectorPolynomial.siteEvaluation
          (fun s => affineSite (fun k => (root k : ℝ)) (fun i k => (difference i k : ℝ)) s) p)) :
    ∃ rows : Fin h → Option K → ℤ,
      (∀ i k, |(rows i k : ℝ)| ≤ cubeModePolynomialBudget q L) ∧
      (∀ s : Finset (Fin q), ∃ i, (∑ k, rows i k * affineSite root difference s k) = 0) ∧
      (∀ j, |(VectorPolynomial.integerContractedRow frequency (∏ i, rowPolynomial (rows i)) j : ℝ)| ≤
        C * cubeModePolynomialBudget q L ^ h) ∧
      (∃ w : W, (∑ j, (VectorPolynomial.integerContractedRow frequency
        (∏ i, rowPolynomial (rows i)) j : ℝ) * w.val j) ≠ 0) ∧
      FiniteSitePhaseRemoval (X := X) (V := V) (fun s => affineSite root difference s) rows := by
  obtain ⟨rows, hr, hz, hb, hw⟩ := exists_vertex_bounded_integer_mode W root difference hlin
    hL hC hsite frequency h hbound hnonfactor
  exact ⟨rows, hr, hz, hb, hw, finiteSitePhaseRemoval_of_annihilates hh _ rows hz⟩

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

theorem affineModeLift_comp_map {K V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) :
    affineModeLift (L.comp (map f)) = (affineModeLift L).comp (map f) := by
  apply LinearMap.ext
  intro q
  simp only [affineModeLift, LinearMap.comp_apply, map_substitute]

theorem exists_highest_affine_subspace_nonfactor {K S : Type*} {m : ℕ}
    {V : Fin m → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    (U : ∀ j, Submodule ℝ (V j)) (site : S → K → ℝ)
    (L : ∀ j, VectorPolynomial K ℝ (V j) →ₗ[ℝ] ℝ)
    (hbad : ∃ i, ¬∃ M : (S → U i) →ₗ[ℝ] ℝ,
      ∀ q, Homogeneous (i.val + 1) q → affineModeLift (L i) (map (U i).subtype q) =
        M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q)) :
    ∃ i, (¬∃ M : (S → U i) →ₗ[ℝ] ℝ,
      ∀ q, Homogeneous (i.val + 1) q → affineModeLift (L i) (map (U i).subtype q) =
        M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q)) ∧
      ∀ j, i < j → ∃ M : (S → U j) →ₗ[ℝ] ℝ,
        ∀ q, DegreeLE (1 : Option K → ℕ) (j.val + 1) q →
          affineModeLift (L j) (map (U j).subtype q) =
            M (siteEvaluation (fun s (k : Option K) => k.elim 1 (site s)) q) := by
  have hh := exists_highest_affine_nonfactor site (fun j => (L j).comp (map (U j).subtype))
    (by simpa only [affineModeLift_comp_map, LinearMap.comp_apply] using hbad)
  simpa only [affineModeLift_comp_map, LinearMap.comp_apply] using hh

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.JointCoefficientRetainedTest
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem finiteSource_comparison_on_set {Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    [MeasurableSpace X] (p : FiniteProbabilityWeights Ω) (F : Ω → X) (μ : Measure X)
    (S : Set X) (hF : ∀ x, F x ∈ S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    {K : ℝ≥0} {B ε : ℝ} (hB : 0 ≤ B)
    (hglobal : ∀ g : X → ℝ, LipschitzWith K g → (∀ x, ‖g x‖ ≤ B) →
      |p.mean (g ∘ F) - ∫ x, g x ∂μ| ≤ ε)
    (φ : X → ℝ) (hφ : LipschitzOnWith K φ S) (hb : ∀ x ∈ S, ‖φ x‖ ≤ B) :
    |p.mean (φ ∘ F) - ∫ x, φ x ∂μ| ≤ ε := by
  obtain ⟨g,hg,heq,hgb⟩ := exists_real_lipschitz_extension_interval φ S K hφ (-B) B
    (neg_le_self hB) (fun x hx => abs_le.mp (by simpa only [Real.norm_eq_abs] using hb x hx))
  have hmean : p.mean (φ ∘ F) = p.mean (g ∘ F) := by
    congr 1
    funext x
    exact heq (hF x)
  have hint : (∫ x, φ x ∂μ) = ∫ x, g x ∂μ :=
    integral_congr_ae (hμ.mono (fun x hx => heq hx))
  rw [hmean, hint]
  exact hglobal g hg (fun x => by simpa only [Real.norm_eq_abs] using abs_le.mpr (hgb x))

theorem finiteSource_comparison_on_support {Ω X : Type*} [Fintype Ω] [PseudoMetricSpace X]
    [MeasurableSpace X] (p : FiniteProbabilityWeights Ω) (F : Ω → X) (μ : Measure X)
    (S : Set X) (hF : ∀ x, 0 < p.weight x → F x ∈ S) (hμ : ∀ᵐ x ∂μ, x ∈ S)
    {K : ℝ≥0} {B ε : ℝ} (hB : 0 ≤ B)
    (hglobal : ∀ g : X → ℝ, LipschitzWith K g → (∀ x, ‖g x‖ ≤ B) →
      |p.mean (g ∘ F) - ∫ x, g x ∂μ| ≤ ε)
    (φ : X → ℝ) (hφ : LipschitzOnWith K φ S) (hb : ∀ x ∈ S, ‖φ x‖ ≤ B) :
    |p.mean (φ ∘ F) - ∫ x, φ x ∂μ| ≤ ε := by
  obtain ⟨g,hg,heq,hgb⟩ := exists_real_lipschitz_extension_interval φ S K hφ (-B) B
    (neg_le_self hB) (fun x hx => abs_le.mp (by simpa only [Real.norm_eq_abs] using hb x hx))
  have hmean : p.mean (φ ∘ F) = p.mean (g ∘ F) := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : p.weight x = 0
    · simp only [hx, zero_mul]
    · rw [Function.comp_apply, Function.comp_apply, heq (hF x (lt_of_le_of_ne (p.nonneg x) (Ne.symm hx))) ]
  have hint : (∫ x, φ x ∂μ) = ∫ x, g x ∂μ :=
    integral_congr_ae (hμ.mono (fun x hx => heq hx))
  rw [hmean, hint]
  exact hglobal g hg (fun x => by simpa only [Real.norm_eq_abs] using abs_le.mpr (hgb x))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem product_density_rounding_error {J X : Type*} [Fintype J] [DecidableEq J]
    [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : J → Measure X) [∀ j, SigmaFinite (μ j)] (f g : J → X → ℝ)
    (hf : ∀ j, Integrable (f j) (μ j)) (hg : ∀ j, Integrable (g j) (μ j))
    (hf0 : ∀ j x, 0 ≤ f j x) (hg0 : ∀ j x, 0 ≤ g j x)
    (hfm : ∀ j, (∫ x, f j x ∂μ j) = 1) (hgm : ∀ j, (∫ x, g j x ∂μ j) = 1)
    (R : J → X → X) (hR : ∀ j, Measurable (R j)) (δ ε : J → ℝ)
    (hδ : ∀ j, 0 ≤ δ j) (he : ∀ j, (∫ x, |f j x-g j x| ∂μ j) ≤ ε j)
    (hm : ∀ j x, dist (R j x) x ≤ δ j)
    (φ : (J → X) → ℝ) {K : ℝ≥0} {B : ℝ} (hφ : LipschitzWith K φ)
    (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) :
    |(∫ x, (∏ j, f j (x j)) * φ (fun j => R j (x j)) ∂Measure.pi μ) -
      ∫ x, (∏ j, g j (x j)) * φ x ∂Measure.pi μ| ≤ B * (∑ j, ε j) + K * (∑ j, δ j) := by
  have herr := (tensor_density_l1_le_sum μ f g hf hg hf0 hg0 hfm hgm).trans
    (Finset.sum_le_sum (fun j _ => he j))
  have hmove (x : J → X) : dist (fun j => R j (x j)) x ≤ ∑ j, δ j := by
    apply (dist_pi_le_iff (Finset.sum_nonneg (fun j _ => hδ j))).mpr
    intro j
    exact (hm j (x j)).trans (Finset.single_le_sum (fun k _ => hδ k) (Finset.mem_univ j))
  have hmass : (∫ x, (∏ j, g j (x j)) ∂Measure.pi μ) = 1 := by
    rw [integral_fintype_prod_eq_prod]
    simp only [hgm, Finset.prod_const_one]
  exact density_rounding_test_error (Measure.pi μ) _ _ (Integrable.fintype_prod_dep hf)
    (Integrable.fintype_prod_dep hg) (fun x => Finset.prod_nonneg (fun j _ => hg0 j (x j)))
    hmass (fun x j => R j (x j)) (Measurable.of_eval (fun j => (hR j).comp (measurable_pi_apply j)))
    hB herr hmove φ hφ hb

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem finiteSource_product_comparison {Ω Z X : Type*} [Fintype Ω]
    [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : FiniteProbabilityWeights Ω) (F : Ω → X)
    (μ : Measure Z) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (φ : Z × X → ℝ) (hφ : Measurable φ) {B ε : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B)
    (he : ∀ᵐ z ∂μ, |p.mean (fun x => φ (z, F x)) - ∫ x, φ (z, x) ∂ν| ≤ ε) :
    |(∫ z, p.mean (fun x => φ (z, F x)) ∂μ) - ∫ x, φ x ∂μ.prod ν| ≤ ε := by
  let : IsProbabilityMeasure (p.imageMeasure F) := FiniteProbabilityWeights.imageMeasure_probability p F
  have hf : Integrable φ (μ.prod (p.imageMeasure F)) :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hg : Integrable φ (μ.prod ν) :=
    (integrable_const B).mono' hφ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  have hfi : Integrable (fun z => p.mean (fun x => φ (z, F x))) μ := by
    simpa only [FiniteProbabilityWeights.imageMeasure_integral] using hf.integral_prod_left
  rw [integral_prod _ hg, ← integral_sub hfi hg.integral_prod_left]
  have hbound : ∀ᵐ z ∂μ, ‖p.mean (fun x => φ (z, F x)) - ∫ x, φ (z, x) ∂ν‖ ≤ ε := by
    simpa only [Real.norm_eq_abs] using he
  have ht := norm_integral_le_of_norm_le (integrable_const ε (μ := μ)) hbound
  simpa only [Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using ht

end Erdos3

end

section

namespace Erdos3

open MeasureTheory

theorem scalarCubeProductDensity_measure (J I : Type*) [Fintype J] [Fintype I] [DecidableEq I] :
    scalarCubeProductMeasure J I =
      realDensityMeasure volume (tensorCutoffWeight (fun _ : J => scalarCubeProbabilityDensity I)) := by
  rw [scalarCubeProductMeasure, ← scalarCubeProbabilityDensity_measure I]
  exact realDensityMeasure_pi (fun _ => volume) _
    (fun _ => (scalarCubeProbabilityDensity_spec I).1)
    (fun _ => (scalarCubeProbabilityDensity_spec I).2.1)

theorem scalarCubeResidue_pi_imageMeasure {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (L M : J → ℕ) (hL : ∀ j, 0 < L j) (m : J → Option I → ℕ)
    (r : ∀ j i, ZMod (m j i)) (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I + 1)*M j ≤ L j)
    (hpos : ∀ j, 0 < ∫ x, scalarCubeGridHistogram I (scalarResidueGridOffset (m j) (r j))
      (scalarResidueGridScale (L j) (m j)) x) :
    (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).imageMeasure (fun z j i => (z j i : ℝ) / L j) =
      (realDensityMeasure volume (tensorCutoffWeight (fun j =>
        scalarCubeGridDensity I (scalarResidueGridOffset (m j) (r j)) (scalarResidueGridScale (L j) (m j))))).map
      (fun x j => rectangularLatticeSample (scalarResidueGridOffset (m j) (r j))
        (scalarResidueGridScale (L j) (m j)) (x j)) := by
  let f := fun j => scalarCubeGridDensity I (scalarResidueGridOffset (m j) (r j))
    (scalarResidueGridScale (L j) (m j))
  have hs (j : J) := scalarCubeGridDensity_spec I _ _ (scalarResidueGridScale_pos (hL j) (m j) (hm j)) (hpos j)
  let : ∀ j, IsFiniteMeasure (realDensityMeasure volume (f j)) :=
    fun j => realDensityMeasure_finite volume (f j) (hs j).1 (hs j).2.1
  rw [← FiniteProbabilityWeights.imageMeasure_pi
    (fun j => scalarCubeResidueWeights I (L j) (M j) (hL j) (m j) (r j) (hm j) (hmM j) (hsize j))
    (fun j z i => (z i : ℝ) / L j)]
  simp_rw [scalarCubeResidue_imageMeasure I _ _ _ _ _ _ _ _ (hpos _)]
  rw [← Measure.pi_map_pi (fun j => (rectangularLatticeSample_measurable
    (scalarResidueGridOffset (m j) (r j)) (scalarResidueGridScale (L j) (m j))).aemeasurable)]
  rw [realDensityMeasure_pi (fun _ => volume) f (fun j => (hs j).1) (fun j => (hs j).2.1)]
  rfl

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem scalarCubeResidueWeights_pi_riemann {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (L M : J → ℕ) (hL : ∀ j, 0 < L j) (m : J → Option I → ℕ)
    (r : ∀ j i, ZMod (m j i)) (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I + 1)*M j ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant I * ((M j : ℝ)/L j) <
      volume.real (scalarCubeDomain I))
    (φ : (J → Option I → ℝ) → ℝ) {K : ℝ≥0} {B : ℝ}
    (hφ : LipschitzWith K φ) (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (fun j i => (z j i : ℝ) / L j)) -
      ∫ x, φ x ∂scalarCubeProductMeasure J I| ≤
      (2 * B * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K) *
        ∑ j, (M j : ℝ)/L j := by
  let a := fun j => scalarResidueGridOffset (m j) (r j)
  let S := fun j => scalarResidueGridScale (L j) (m j)
  let δ := fun j => (M j : ℝ)/L j
  let f := fun j => scalarCubeGridDensity I (a j) (S j)
  let g := fun _ : J => scalarCubeProbabilityDensity I
  have hS (j) : ∀ i, 0 < S j i := scalarResidueGridScale_pos (hL j) (m j) (hm j)
  have hδ (j) : 0 ≤ δ j := by dsimp only [δ]; positivity
  have hδ1 (j) : δ j ≤ 1 := by
    have hML : M j ≤ L j := by nlinarith [hsize j]
    exact (div_le_one (by exact_mod_cast hL j)).mpr (by exact_mod_cast hML)
  have hmesh (j) (i : Option I) : 1 / S j i ≤ δ j := by
    dsimp only [S, δ, scalarResidueGridScale]
    rw [one_div_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hmM j i) (by positivity)
  have hpos (j) : 0 < ∫ x, scalarCubeGridHistogram I (a j) (S j) x :=
    scalarCubeGridHistogram_mass_pos I _ _ (hS j) (hδ j) (hδ1 j) (hmesh j) (hsmall j)
  have hf (j) := scalarCubeGridDensity_spec I (a j) (S j) (hS j) (hpos j)
  have hg := scalarCubeProbabilityDensity_spec I
  have hfm : Measurable (tensorCutoffWeight f) := by
    apply Finset.measurable_prod
    intro j _
    exact (scalarCubeGridDensity_measurable I (a j) (S j) (hS j)).comp (measurable_pi_apply j)
  have hgm : Measurable (tensorCutoffWeight g) := by
    apply Finset.measurable_prod
    intro j _
    exact (scalarCubeProbabilityDensity_measurable I).comp (measurable_pi_apply j)
  have hR : Measurable (fun (x : J → Option I → ℝ) j => rectangularLatticeSample (a j) (S j) (x j)) :=
    Measurable.of_eval (fun j => (rectangularLatticeSample_measurable _ _).comp (measurable_pi_apply j))
  rw [← FiniteProbabilityWeights.imageMeasure_integral _ _ φ,
    scalarCubeResidue_pi_imageMeasure L M hL m r hm hmM hsize hpos,
    integral_map hR.aemeasurable hφ.continuous.measurable.aestronglyMeasurable,
    realDensityMeasure_integral _ _ hfm (tensorCutoffWeight_nonneg f (fun j => (hf j).2.1)),
    scalarCubeProductDensity_measure,
    realDensityMeasure_integral _ _ hgm (tensorCutoffWeight_nonneg g (fun _ => hg.2.1))]
  have he (j) : (∫ x, |f j x-g j x|) ≤
      (2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I)) * δ j :=
    (scalarCubeGridHistogram_normalized_l1 I (a j) (S j) (hS j) (hδ j) (hδ1 j)
      (hmesh j) (hpos j)).trans_eq (by ring)
  have hmove (j) (x) : dist (rectangularLatticeSample (a j) (S j) x) x ≤ δ j := by
    rw [dist_eq_norm]
    exact rectangularLatticeSample_error _ _ (hS j) (hδ j) (hmesh j) x
  exact (product_density_rounding_error (fun _ => volume) f g
    (fun j => (hf j).1) (fun _ => hg.1) (fun j => (hf j).2.1) (fun _ => hg.2.1)
    (fun j => (hf j).2.2) (fun _ => hg.2.2) (fun j => rectangularLatticeSample (a j) (S j))
    (fun j => rectangularLatticeSample_measurable (a j) (S j)) δ _ hδ he hmove φ hφ hB hb).trans_eq
      (by rw [← Finset.mul_sum]; dsimp only [δ]; ring)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem principalTuple_residue_riemann {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L M : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : PrincipalTupleIndex B h → Option α → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α + 1)*M j ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ)/L j) <
      volume.real (scalarCubeDomain α))
    (φ : (JointBlockParameter B h α → ℝ) → ℝ) {K : ℝ≥0} {A : ℝ}
    (hφ : LipschitzWith K φ) (hA : 0 ≤ A) (hb : ∀ x, ‖φ x‖ ≤ A) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (fun s => (z ⟨s.1, s.2.1, s.2.2.1⟩ s.2.2.2 : ℝ) / L ⟨s.1, s.2.1, s.2.2.1⟩)) -
      ∫ x, φ x ∂jointBooleanSource h| ≤
      (2 * A * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + K) *
        ∑ j, (M j : ℝ)/L j := by
  have htest : LipschitzWith K (φ ∘ principalTupleFlatten B h α) := by
    simpa only [mul_one] using hφ.comp (principalTupleFlatten_lipschitz B h α)
  rw [jointBooleanSource_principalTuple_integral]
  exact scalarCubeResidueWeights_pi_riemann L M hL m r hm hmM hsize hsmall
    (φ ∘ principalTupleFlatten B h α) htest hA (fun x => hb _)

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem scalarCubeResidueWeights_pi_riemann_on_box {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (L M : J → ℕ) (hL : ∀ j, 0 < L j) (m : J → Option I → ℕ)
    (r : ∀ j i, ZMod (m j i)) (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I + 1)*M j ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant I * ((M j : ℝ)/L j) <
      volume.real (scalarCubeDomain I))
    (φ : (J → Option I → ℝ) → ℝ) {K : ℝ≥0} {B : ℝ}
    (hφ : LipschitzOnWith K φ (Metric.closedBall 0 1))
    (hB : 0 ≤ B) (hb : ∀ x ∈ Metric.closedBall 0 1, ‖φ x‖ ≤ B) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (fun j i => (z j i : ℝ) / L j)) -
      ∫ x, φ x ∂scalarCubeProductMeasure J I| ≤
      (2 * B * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K) *
        ∑ j, (M j : ℝ)/L j := by
  apply finiteSource_comparison_on_set _ _ _ (Metric.closedBall 0 1) _
    (scalarCubeProductMeasure_ae_closedBall J I) hB
    (fun g hg hgb => scalarCubeResidueWeights_pi_riemann L M hL m r hm hmM hsize hsmall g hg hB hgb)
    φ hφ hb
  intro z
  rw [Metric.mem_closedBall, dist_zero_right]
  exact integerScalarCubeTuple_normalized_norm_le hL z

theorem principalTuple_residue_riemann_on_box {D α : Type*} [Fintype D] [DecidableEq D]
    [Fintype α] [DecidableEq α] (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)]
    (h : D → ℕ) (L M : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : PrincipalTupleIndex B h → Option α → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α + 1)*M j ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ)/L j) <
      volume.real (scalarCubeDomain α))
    (φ : (JointBlockParameter B h α → ℝ) → ℝ) {K : ℝ≥0} {A : ℝ}
    (hφ : LipschitzOnWith K φ (Metric.closedBall 0 1))
    (hA : 0 ≤ A) (hb : ∀ x ∈ Metric.closedBall 0 1, ‖φ x‖ ≤ A) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (fun s => (z ⟨s.1, s.2.1, s.2.2.1⟩ s.2.2.2 : ℝ) / L ⟨s.1, s.2.1, s.2.2.1⟩)) -
      ∫ x, φ x ∂jointBooleanSource h| ≤
      (2 * A * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + K) *
        ∑ j, (M j : ℝ)/L j := by
  apply finiteSource_comparison_on_set _ _ _ (Metric.closedBall 0 1) _
    (jointBooleanSource_ae_closedBall B h) hA
    (fun g hg hgb => principalTuple_residue_riemann B h L M hL m r hm hmM hsize hsmall g hg hA hgb)
    φ hφ hb
  intro z
  rw [Metric.mem_closedBall, dist_zero_right]
  exact principalTuple_normalized_norm_le B h hL z

end Erdos3

end

section

namespace Erdos3

open scoped NNReal BigOperators

theorem masked_product_error {D : Type*} [Fintype D]
    (a f m : D → ℝ) {C G ε : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hf : ∀ d, |f d| ≤ C) (hm : ∀ d, |m d| ≤ G)
    (he : ∀ d, |a d-m d*f d| ≤ ε) :
    |(∏ d, a d) - (∏ d, m d)*(∏ d, f d)| ≤
      Fintype.card D * ε * (1+G*C+ε)^Fintype.card D := by
  have hb : 1 ≤ 1+G*C+ε := by nlinarith [mul_nonneg hG hC]
  have hmf (d) : |m d*f d| ≤ G*C := by
    rw [abs_mul]
    exact mul_le_mul (hm d) (hf d) (abs_nonneg _) hG
  have ha (d) : |a d| ≤ 1+G*C+ε := by
    have ht := abs_add_le (a d-m d*f d) (m d*f d)
    rw [sub_add_cancel] at ht
    linarith [he d, hmf d]
  simpa only [Finset.card_univ, Finset.prod_mul_distrib] using
    abs_finset_prod_sub_prod_le Finset.univ a (fun d => m d*f d) hb hε
      (fun d _ => ha d) (fun d _ => (hmf d).trans (by linarith)) (fun d _ => he d)

theorem finiteProduct_cap {D X : Type*} [Fintype D] (f : D → X → ℝ) {C : ℝ}
    (_hC : 0 ≤ C) (hf : ∀ d x, |f d x| ≤ C) (x : X) :
    |∏ d, f d x| ≤ C^Fintype.card D := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ _d : D, C := Finset.prod_le_prod₀ (fun d _ => abs_nonneg _) (fun d _ => hf d x)
    _ = _ := by simp

theorem finiteProduct_lipschitzOn {D X : Type*} [Fintype D] [PseudoMetricSpace X]
    (f : D → X → ℝ) (S : Set X) (C K : ℝ≥0) (hC : 1 ≤ C)
    (hf : ∀ d, LipschitzOnWith K (f d) S) (hcap : ∀ d x, x ∈ S → |f d x| ≤ C) :
    LipschitzOnWith (Fintype.card D*K*C^Fintype.card D) (fun x => ∏ d, f d x) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq]
  have he := abs_finset_prod_sub_prod_le Finset.univ (fun d => f d x) (fun d => f d y)
    (show (1 : ℝ) ≤ C from hC) (show 0 ≤ (K : ℝ)*dist x y by positivity)
    (fun d _ => hcap d x hx) (fun d _ => hcap d y hy)
    (fun d _ => by simpa only [Real.dist_eq] using (hf d).dist_le_mul x hx y hy)
  simpa only [Finset.card_univ, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, mul_assoc,
    mul_left_comm, mul_comm] using he

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem finiteSource_density_l1_of_test_quadrature {Ω T X : Type*} [Fintype Ω]
    [PseudoMetricSpace T] [MeasurableSpace T] [MeasurableSpace X]
    (p : FiniteProbabilityWeights Ω) (F : Ω → T) (μ : Measure T) (ν : Measure X)
    [IsProbabilityMeasure μ] [SFinite ν] (S : Set T)
    (hF : ∀ a, F a ∈ S) (hμ : ∀ᵐ t ∂μ, t ∈ S)
    (D : T → X → ℝ) (hD : Measurable (Function.uncurry D))
    (hp : ∀ t ∈ S, (∀ x, 0 ≤ D t x) ∧ Integrable (D t) ν ∧ (∫ x, D t x ∂ν) = 1)
    {K : ℝ≥0} (hlip : ∀ a ∈ S, ∀ b ∈ S, (∫ x, |D a x - D b x| ∂ν) ≤ K * dist a b)
    {ε : ℝ} (hq : ∀ φ : T → ℝ, LipschitzOnWith K φ S → (∀ t ∈ S, ‖φ t‖ ≤ 1) →
      |p.mean (fun a => φ (F a)) - ∫ t, φ t ∂μ| ≤ ε) :
    Integrable (fun x => p.mean (fun a => D (F a) x) - densityMixture μ D x) ν ∧
      (∫ x, |p.mean (fun a => D (F a) x) - densityMixture μ D x| ∂ν) ≤ ε := by
  have hmi : Integrable (fun x => p.mean (fun a => D (F a) x)) ν :=
    integrable_finsetSum _ (fun a _ => ((hp _ (hF a)).2.1).const_mul (p.weight a))
  have hmm : Measurable (fun x => p.mean (fun a => D (F a) x)) :=
    p.mean_measurable _ (fun a => hD.comp (measurable_const.prodMk measurable_id))
  have hd := densityMixture_joint_integrable μ ν D hD (hμ.mono (fun t ht => hp t ht))
  have hdm : Measurable (densityMixture μ D) :=
    hD.stronglyMeasurable.integral_prod_left'.measurable
  refine ⟨hmi.sub hd.integral_prod_right, ?_⟩
  apply density_l1_le_of_bounded_tests ν _ _ hmm hdm hmi hd.integral_prod_right
  intro φ hφ hb
  have htest := hq (fun t => ∫ x, D t x * φ x ∂ν)
    (density_test_lipschitzOn ν D S (fun t ht => (hp t ht).2.1) hlip φ hφ hb)
    (fun t ht => density_test_norm_le_one ν (D t) (hp t ht).2.1
      (hp t ht).1 (hp t ht).2.2 φ hb)
  rw [densityMixture_test_integral μ ν D hd φ hφ hb]
  have hmtest : (∫ x, p.mean (fun a => D (F a) x) * φ x ∂ν) =
      p.mean (fun a => ∫ x, D (F a) x * φ x ∂ν) := by
    simp only [FiniteProbabilityWeights.mean, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun a _ =>
      (((hp _ (hF a)).2.1).mul_bdd hφ.aestronglyMeasurable
        (Filter.Eventually.of_forall hb)).const_mul (p.weight a))]
    simp only [integral_const_mul]
  rw [hmtest]
  exact htest

theorem principalTuple_density_l1_of_l1_regular {D α X : Type*}
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α] [MeasurableSpace X]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L M : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : PrincipalTupleIndex B h → Option α → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α+1)*M j ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ)/L j) < volume.real (scalarCubeDomain α))
    (ν : Measure X) [SFinite ν]
    (ρ : (JointBlockParameter B h α → ℝ) → X → ℝ) (hρ : Measurable (Function.uncurry ρ))
    (hp : ∀ t ∈ Metric.closedBall 0 1,
      (∀ x, 0 ≤ ρ t x) ∧ Integrable (ρ t) ν ∧ (∫ x, ρ t x ∂ν) = 1)
    {K : ℝ≥0} (hlip : ∀ a ∈ Metric.closedBall 0 1, ∀ b ∈ Metric.closedBall 0 1,
      (∫ x, |ρ a x - ρ b x| ∂ν) ≤ K * dist a b) :
    let Δ := fun v => (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun y => ρ (fun s => (y ⟨s.1, s.2.1, s.2.2.1⟩ s.2.2.2 : ℝ) / L ⟨s.1, s.2.1, s.2.2.1⟩) v) -
      ∫ x, ρ x v ∂jointBooleanSource h
    Integrable Δ ν ∧ (∫ v, |Δ v| ∂ν) ≤
      (2 * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + K) *
        ∑ j, (M j : ℝ)/L j := by
  refine finiteSource_density_l1_of_test_quadrature _ _ (jointBooleanSource h) ν
    (Metric.closedBall 0 1) ?_ (jointBooleanSource_ae_closedBall B h) ρ hρ hp hlip ?_
  · intro y
    rw [Metric.mem_closedBall, dist_zero_right]
    exact principalTuple_normalized_norm_le B h hL y
  · intro φ hφ hb
    simpa only [mul_one] using principalTuple_residue_riemann_on_box B h L M hL m r hm hmM
      hsize hsmall φ hφ (by norm_num : (0 : ℝ) ≤ 1) hb

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem principalTuple_residue_retained_riemann {Z D α : Type*} [MeasurableSpace Z]
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L M : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j)
    (m : PrincipalTupleIndex B h → Option α → ℕ) (r : ∀ j i, ZMod (m j i))
    (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card α + 1)*M j ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((M j : ℝ)/L j) <
      volume.real (scalarCubeDomain α))
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (φ : Z × (JointBlockParameter B h α → ℝ) → ℝ) (hφ : Measurable φ)
    {K : ℝ≥0} {A : ℝ} (hA : 0 ≤ A) (hb : ∀ x, ‖φ x‖ ≤ A)
    (hlip : ∀ z, LipschitzOnWith K (fun x => φ (z, x)) (Metric.closedBall 0 1)) :
    |(∫ u, (FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights α (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (u, fun s => (z ⟨s.1, s.2.1, s.2.2.1⟩ s.2.2.2 : ℝ) / L ⟨s.1, s.2.1, s.2.2.1⟩)) ∂μ) -
      ∫ x, φ x ∂μ.prod (jointBooleanSource h)| ≤
      (2 * A * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) + K) *
        ∑ j, (M j : ℝ)/L j := by
  apply finiteSource_product_comparison _ _ μ (jointBooleanSource h) φ hφ hb
  apply Filter.Eventually.of_forall
  intro z
  exact principalTuple_residue_riemann_on_box B h L M hL m r hm hmM hsize hsmall
    (fun x => φ (z, x)) (hlip z) hA (fun x _ => hb (z, x))

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem jointCoefficient_product_error {D : Type*} [Fintype D] {X : D → Type*}
    [∀ d, Countable (X d)] [∀ d, MeasurableSpace (X d)] [∀ d, MeasurableSingletonClass (X d)]
    (p : ∀ d, PMF (X d)) (S : D → ℝ) (m f : ∀ d, X d → ℝ)
    {C G ε : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hcap : ∀ d x, |f d x| ≤ C) (hmask : ∀ d x, |m d x| ≤ G)
    (he : ∀ d x, |S d*(p d x).toReal-m d x*f d x| ≤ ε) (x : ∀ d, X d) :
    |(∏ d, S d)*(dependentProductPMF p x).toReal - (∏ d, m d (x d))*(∏ d, f d (x d))| ≤
      Fintype.card D*ε*(1+G*C+ε)^Fintype.card D := by
  rw [dependentProductPMF_scaled]
  exact masked_product_error _ _ _ hC hG hε (fun d => hcap d (x d))
    (fun d => hmask d (x d)) (fun d => he d (x d))

theorem jointCoefficient_mean_error {Ω D : Type*} [Fintype Ω] [Fintype D] {X : D → Type*}
    [∀ d, Countable (X d)] [∀ d, MeasurableSpace (X d)] [∀ d, MeasurableSingletonClass (X d)]
    (q : FiniteProbabilityWeights Ω) (p : Ω → ∀ d, PMF (X d)) (S : D → ℝ)
    (m : ∀ d, X d → ℝ) (f : Ω → ∀ d, X d → ℝ)
    {C G ε : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hcap : ∀ ω, q.weight ω ≠ 0 → ∀ d x, |f ω d x| ≤ C)
    (hmask : ∀ d x, |m d x| ≤ G)
    (he : ∀ ω, q.weight ω ≠ 0 → ∀ d x, |S d*(p ω d x).toReal-m d x*f ω d x| ≤ ε)
    (x : ∀ d, X d) :
    |q.mean (fun ω => (∏ d, S d)*(dependentProductPMF (p ω) x).toReal) -
      q.mean (fun ω => (∏ d, m d (x d))*(∏ d, f ω d (x d)))| ≤
        Fintype.card D*ε*(1+G*C+ε)^Fintype.card D := by
  apply finiteMean_abs_sub_le_of_support
  intro ω hω
  exact jointCoefficient_product_error (p ω) S m (f ω) hC hG hε (hcap ω hω) hmask (he ω hω) x

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

noncomputable def jointTupleQuadratureError {D α : Type*} [Fintype D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] (h : D → ℕ) (n : ℕ) (C K : ℝ≥0)
    (L : PrincipalTupleIndex B h → ℕ) (m : ℕ) : ℝ :=
  (2 * (C : ℝ)^n * scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) +
    (n : ℝ)*K*(C : ℝ)^n) * ∑ j, (m : ℝ)/L j

theorem sharedTupleProduct_riemann {A D α : Type*} [Fintype A]
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) (hm : 0 < m)
    (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((m : ℝ)/L j) < volume.real (scalarCubeDomain α))
    (f : A → (JointBlockParameter B h α → ℝ) → ℝ) (C K : ℝ≥0) (hC : 1 ≤ C)
    (hf : ∀ d, LipschitzOnWith K (f d) (Metric.closedBall 0 1))
    (hcap : ∀ d x, |f d x| ≤ C) :
    |(principalResidueWeights B h L hL m hm r hsize).mean
      (fun y => ∏ d, f d (principalTupleNormalized L y)) -
      ∫ x, (∏ d, f d x) ∂jointBooleanSource h| ≤
        jointTupleQuadratureError (α := α) B h (Fintype.card A) C K L m := by
  have hp := finiteProduct_lipschitzOn f (Metric.closedBall 0 1) C K hC hf (fun d x _ => hcap d x)
  have hb := finiteProduct_cap f C.coe_nonneg hcap
  exact principalTuple_residue_riemann_on_box B h L (fun _ => m) hL (fun _ _ => m) r
    (fun _ _ => hm) (fun _ _ => le_rfl) hsize hsmall (fun x => ∏ d, f d x) hp
    (by positivity) (fun x _ => hb x)

theorem sharedTupleProduct_retained_riemann {Z A D α : Type*} [MeasurableSpace Z] [Fintype A]
    [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (m : ℕ) (hm : 0 < m)
    (r : PrincipalTupleIndex B h → Option α → ZMod m)
    (hsize : ∀ j, (Fintype.card α+1)*m ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((m : ℝ)/L j) < volume.real (scalarCubeDomain α))
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (f : Z → A → (JointBlockParameter B h α → ℝ) → ℝ) (C K : ℝ≥0) (hC : 1 ≤ C)
    (hfm : ∀ d, Measurable (fun p : Z × (JointBlockParameter B h α → ℝ) => f p.1 d p.2))
    (hf : ∀ z d, LipschitzOnWith K (f z d) (Metric.closedBall 0 1))
    (hcap : ∀ z d x, |f z d x| ≤ C) :
    |(∫ z, (principalResidueWeights B h L hL m hm r hsize).mean
      (fun y => ∏ d, f z d (principalTupleNormalized L y)) ∂μ) -
      ∫ p, (∏ d, f p.1 d p.2) ∂μ.prod (jointBooleanSource h)| ≤
        jointTupleQuadratureError (α := α) B h (Fintype.card A) C K L m := by
  apply finiteSource_product_comparison _ (principalTupleNormalized L) μ (jointBooleanSource h)
    (fun p => ∏ d, f p.1 d p.2) (Finset.measurable_prod _ (fun d _ => hfm d))
    (fun p => finiteProduct_cap (f p.1) C.coe_nonneg (hcap p.1) p.2)
  exact Filter.Eventually.of_forall (fun z => sharedTupleProduct_riemann B h L hL m hm r hsize hsmall
    (f z) C K hC (hf z) (hcap z))

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem jointCoefficient_average_comparison {Ω Q : Type*} [Fintype Ω] [Fintype Q]
    {X : Q → Type*} [∀ d, Countable (X d)] [∀ d, MeasurableSpace (X d)]
    [∀ d, MeasurableSingletonClass (X d)]
    (q : FiniteProbabilityWeights Ω) (p : Ω → ∀ d, PMF (X d)) (S : Q → ℝ)
    (m : ∀ d, X d → ℝ) (f : Ω → ∀ d, X d → ℝ) (target : (∀ d, X d) → ℝ)
    {C G ε η : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hcap : ∀ ω, q.weight ω ≠ 0 → ∀ d x, |f ω d x| ≤ C)
    (hmask : ∀ d x, 0 ≤ m d x ∧ m d x ≤ G)
    (he : ∀ ω, q.weight ω ≠ 0 → ∀ d x, |S d*(p ω d x).toReal-m d x*f ω d x| ≤ ε)
    (hquad : ∀ x, |q.mean (fun ω => ∏ d, f ω d (x d))-target x| ≤ η)
    (x : ∀ d, X d) :
    |q.mean (fun ω => (∏ d, S d)*(dependentProductPMF (p ω) x).toReal) -
      (∏ d, m d (x d))*target x| ≤
        Fintype.card Q*ε*(1+G*C+ε)^Fintype.card Q + G^Fintype.card Q*η := by
  have hm0 : 0 ≤ ∏ d, m d (x d) := Finset.prod_nonneg (fun d _ => (hmask d (x d)).1)
  have hmG : (∏ d, m d (x d)) ≤ G^Fintype.card Q := by
    calc
      _ ≤ ∏ _d : Q, G := Finset.prod_le_prod₀ (fun d _ => (hmask d (x d)).1)
        (fun d _ => (hmask d (x d)).2)
      _ = _ := by simp
  apply finiteMean_masked_comparison_of_support q _ _ hm0 hmG hη _ (hquad x)
  intro ω hω
  exact jointCoefficient_product_error (p ω) S m (f ω) hC hG hε (hcap ω hω)
    (fun d y => by rw [abs_of_nonneg (hmask d y).1]; exact (hmask d y).2) (he ω hω) x

theorem jointCoefficient_principalTuple_comparison {Q D α : Type*}
    [Fintype Q] [Fintype D] [DecidableEq D] [Fintype α] [DecidableEq α]
    {X : Q → Type*} [∀ d, Countable (X d)] [∀ d, MeasurableSpace (X d)]
    [∀ d, MeasurableSingletonClass (X d)]
    (B : D → Type*) [∀ d, Fintype (B d)] [∀ d, DecidableEq (B d)] (h : D → ℕ)
    (L : PrincipalTupleIndex B h → ℕ) (hL : ∀ j, 0 < L j) (modulus : ℕ) (hm : 0 < modulus)
    (r : PrincipalTupleIndex B h → Option α → ZMod modulus)
    (hsize : ∀ j, (Fintype.card α+1)*modulus ≤ L j)
    (hsmall : ∀ j, scalarCubeGridBoundaryConstant α * ((modulus : ℝ)/L j) < volume.real (scalarCubeDomain α))
    (p : PrincipalIntegerTuples B h α L → ∀ d, PMF (X d)) (S : Q → ℝ)
    (m : ∀ d, X d → ℝ) (f : (JointBlockParameter B h α → ℝ) → ∀ d, X d → ℝ)
    (C K : ℝ≥0) (hC : 1 ≤ C) {G ε : ℝ} (hG : 0 ≤ G) (hε : 0 ≤ ε)
    (hcap : ∀ y d x, |f y d x| ≤ C)
    (hLip : ∀ d x, LipschitzOnWith K (fun y => f y d x) (Metric.closedBall 0 1))
    (hmask : ∀ d x, 0 ≤ m d x ∧ m d x ≤ G)
    (he : ∀ y, (principalResidueWeights B h L hL modulus hm r hsize).weight y ≠ 0 →
      ∀ d x, |S d*(p y d x).toReal-m d x*f (principalTupleNormalized L y) d x| ≤ ε)
    (x : ∀ d, X d) :
    |(principalResidueWeights B h L hL modulus hm r hsize).mean
      (fun y => (∏ d, S d)*(dependentProductPMF (p y) x).toReal) -
      (∏ d, m d (x d))*(∫ y, (∏ d, f y d (x d)) ∂jointBooleanSource h)| ≤
        Fintype.card Q*ε*(1+G*C+ε)^Fintype.card Q +
          G^Fintype.card Q*jointTupleQuadratureError (α := α) B h (Fintype.card Q) C K L modulus := by
  have hquad (x : ∀ d, X d) := sharedTupleProduct_riemann B h L hL modulus hm r hsize hsmall
    (fun d y => f y d (x d)) C K hC (fun d => hLip d (x d)) (fun d y => hcap y d (x d))
  exact jointCoefficient_average_comparison _ p S m (fun y => f (principalTupleNormalized L y))
    (fun x => ∫ y, (∏ d, f y d (x d)) ∂jointBooleanSource h) C.coe_nonneg hG hε
    ((abs_nonneg _).trans (hquad x)) (fun y _ => hcap (principalTupleNormalized L y)) hmask he hquad x

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem jointCoefficient_retained_test {Z Y Q : Type*} [Fintype Z] [Fintype Q]
    {Ω : Z → Type*} [∀ z, Fintype (Ω z)]
    {X : Q → Type*} [∀ d, Countable (X d)] [∀ d, MeasurableSpace (X d)]
    [∀ d, MeasurableSingletonClass (X d)]
    (pZ : FiniteProbabilityWeights Z) (q : ∀ z, FiniteProbabilityWeights (Ω z))
    (p : ∀ z, Ω z → ∀ d, PMF (X d)) (S : Z → Q → ℝ)
    (m : Z → ∀ d, X d → ℝ) (f : ∀ z, Ω z → ∀ d, X d → ℝ)
    (target : Z → (∀ d, X d) → ℝ)
    (s : Z → Finset (∀ d, X d)) (grid : Z → Y) (D : Z → (∀ d, X d) → ℝ)
    (φ : Y → (∀ d, X d) → ℂ)
    {C G ε η M : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hcap : ∀ z, pZ.weight z ≠ 0 → ∀ ω, (q z).weight ω ≠ 0 → ∀ d x, |f z ω d x| ≤ C)
    (hmask : ∀ z, pZ.weight z ≠ 0 → ∀ d x, 0 ≤ m z d x ∧ m z d x ≤ G)
    (he : ∀ z, pZ.weight z ≠ 0 → ∀ ω, (q z).weight ω ≠ 0 → ∀ d x,
      |S z d*(p z ω d x).toReal-m z d x*f z ω d x| ≤ ε)
    (hquad : ∀ z, pZ.weight z ≠ 0 → ∀ x,
      |(q z).mean (fun ω => ∏ d, f z ω d (x d))-target z x| ≤ η)
    (hD : ∀ z, pZ.weight z ≠ 0 → ∀ x ∈ s z, 0 ≤ D z x)
    (hφ : ∀ z, pZ.weight z ≠ 0 → ∀ x ∈ s z, ‖φ (grid z) x‖ ≤ 1)
    (hmass : pZ.mean (fun z => ∑ x ∈ s z, D z x) ≤ M) :
    ‖pZ.complexMean (fun z => ∑ x ∈ s z,
        ((D z x*(q z).mean (fun ω => (∏ d, S z d)*(dependentProductPMF (p z ω) x).toReal) : ℝ) : ℂ) *
          φ (grid z) x) -
      pZ.complexMean (fun z => ∑ x ∈ s z,
        ((D z x*((∏ d, m z d (x d))*target z x) : ℝ) : ℂ)*φ (grid z) x)‖ ≤
        (Fintype.card Q*ε*(1+G*C+ε)^Fintype.card Q+G^Fintype.card Q*η)*M := by
  apply retained_weighted_density_test_of_mass pZ s grid D _ _ φ (by positivity) hD hφ _ hmass
  intro z hz x _
  exact jointCoefficient_average_comparison (q z) (p z) (S z) (m z) (f z) (target z)
    hC hG hε hη (hcap z hz) (hmask z hz) (he z hz) (hquad z hz) x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PositiveWeightNormalization
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProbabilityWeights

open scoped BigOperators

theorem sum_pos_of_expect_pos {X : Type*} [Fintype X] (w : X → ℝ)
    (h : 0 < 𝔼 x, w x) : 0 < ∑ x, w x := by
  by_contra! hs
  have hz := div_nonpos_of_nonpos_of_nonneg hs (Nat.cast_nonneg (Fintype.card X) : (0 : ℝ) ≤ _)
  rw [← Fintype.expect_eq_sum_div_card] at hz
  exact (not_lt_of_ge hz) h

theorem ofPositiveWeights_div {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) {Z : ℝ} (hZ : 0 < Z) :
    ofPositiveWeights (fun x => w x / Z) (fun x => div_nonneg (hw x) hZ.le)
      (by rw [← Finset.sum_div]; exact div_pos hmass hZ) = ofPositiveWeights w hw hmass := by
  apply eq_of_weight_eq
  intro x
  change (w x / Z) / (∑ y, w y / Z) = w x / ∑ y, w y
  rw [← Finset.sum_div]
  field_simp [hZ.ne', hmass.ne']

theorem ofDensity_eq_ofPositiveWeights {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (htotal : (𝔼 x, w x) = 1) (hmass : 0 < ∑ x, w x) :
    ofDensity w hw htotal = ofPositiveWeights w hw hmass := by
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by
    intro hc
    rw [Fintype.expect_eq_sum_div_card, hc, div_zero] at htotal
    norm_num at htotal
  have hs : (∑ x, w x) = (Fintype.card X : ℝ) := by
    rw [Fintype.expect_eq_sum_div_card] at htotal
    simpa only [one_mul] using (div_eq_iff hcard).mp htotal
  apply eq_of_weight_eq
  intro x
  change (Fintype.card X : ℝ)⁻¹ * w x = w x / ∑ y, w y
  rw [hs]
  ring

theorem ofDensity_div_eq_ofPositiveWeights {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x, w x) {Z : ℝ} (hZ : 0 < Z)
    (htotal : (𝔼 x, w x / Z) = 1) :
    ofDensity (fun x => w x / Z) (fun x => div_nonneg (hw x) hZ.le) htotal =
      ofPositiveWeights w hw hmass := by
  exact (ofDensity_eq_ofPositiveWeights (fun x => w x / Z)
    (fun x => div_nonneg (hw x) hZ.le) htotal
    (by rw [← Finset.sum_div]; exact div_pos hmass hZ)).trans (ofPositiveWeights_div w hw hmass hZ)

end Erdos3.FiniteProbabilityWeights

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialSiteRemoval
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial CircleFourier
open scoped BigOperators Classical

theorem finiteSitePhaseRemoval_polynomial {h : ℕ} {S K J X : Type*}
    [Fintype S] [Fintype K] [Fintype X]
    (site : S → K → ℤ) (rows : Fin h → K → ℤ)
    (hremove : FiniteSitePhaseRemoval (X := X) (V := J → ℝ) site rows)
    (base : K → J → ℝ) (shift : X → J → ℝ)
    (P : MvPolynomial (K × J) ℝ) (hP : P.totalDegree ≤ h)
    (test : S → (J → ℝ) → ℂ) (htest : ∀ s v, ‖test s v‖ ≤ 1) :
    ‖𝔼 x, character ((eval (fun z => rowShiftedTuple base rows shift x z.1 z.2) P : ℝ) : CircleFourier.Circle) *
      ∏ s, test s (integerSiteValue (site s) (rowShiftedTuple base rows shift x))‖ ^ (2 ^ h) ≤
      ‖𝔼 u : Fin h → X, 𝔼 v : Fin h → X, character ((polynomialTopSymbol h P
        (fun i z => (rows i z.1 : ℝ) * (shift (u i) z.2 - shift (v i) z.2)) : ℝ) : CircleFourier.Circle)‖ := by
  have hc := hremove base shift (fun tuple => eval (fun z => tuple z.1 z.2) P) test htest
  simpa only [row_shift_difference_eq_topSymbol base rows shift P hP] using hc

theorem row_polynomial_site_cauchySchwarz {h : ℕ} {S K J X : Type*}
    [Fintype S] [Fintype K] [Fintype X] [Nonempty X] (hh : 0 < h)
    (site : S → K → ℤ) (rows : Fin h → K → ℤ)
    (hzero : ∀ s, ∃ i, (∑ k, rows i k * site s k) = 0)
    (base : K → J → ℝ) (shift : X → J → ℝ)
    (P : MvPolynomial (K × J) ℝ) (hP : P.totalDegree ≤ h)
    (test : S → (J → ℝ) → ℂ) (htest : ∀ s v, ‖test s v‖ ≤ 1) :
    ‖𝔼 x, character ((eval (fun z => rowShiftedTuple base rows shift x z.1 z.2) P : ℝ) : CircleFourier.Circle) *
      ∏ s, test s (integerSiteValue (site s) (rowShiftedTuple base rows shift x))‖ ^ (2 ^ h) ≤
      ‖𝔼 u : Fin h → X, 𝔼 v : Fin h → X, character ((polynomialTopSymbol h P
        (fun i z => (rows i z.1 : ℝ) * (shift (u i) z.2 - shift (v i) z.2)) : ℝ) : CircleFourier.Circle)‖ :=
  finiteSitePhaseRemoval_polynomial site rows
    (finiteSitePhaseRemoval_of_annihilates hh site rows hzero) base shift P hP test htest

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.WeightedScalarResidueCell
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

noncomputable def residueCellPosition {I : Type*} (L N K : ℕ)
    (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (k : Option I → Fin K) (t : Option I → Fin N) : Option I → ℝ :=
  fun i => progressionCellCorner (fun _ => N) (paddedResidueOffset L m res)
    (paddedResidueStep L m) k i + paddedResidueStep L m i * (t i).val

theorem scalarCubeResidue_supported_weight_cell (I : Type*) [Fintype I] [DecidableEq I]
    (L M N K : ℕ) (hL : 0 < L) (hN : 0 < N) (hK : 0 < K)
    (hcover : 2 * L ≤ K * N) (hupper : K * N ≤ 4 * L)
    (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) {Q : ℝ≥0} (hLip : LipschitzWith Q w)
    {δ η ζ B : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η) (hB : 0 < B)
    (hmesh : ∀ i, |paddedResidueStep L m i| * N ≤ δ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B)
    (hsupport : Function.support w ⊆ halfOpenScalarCubeDomain I)
    (hsafe : ∀ x, 0 < w x → ∀ y, dist y x ≤ δ → y ∈ scalarCubeDomain I)
    (herror : paddedResidueDensityCap I M * (Q * δ + B * η) ≤ ζ)
    (F : (Option I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hbias : ζ ≤ ‖(scalarCubeResidueWeights I L M hL m res hm hmM hsize).complexMean
      (fun z => (w (fun i => (z i : ℝ) / L) : ℂ) * F (fun i => (z i : ℝ) / L))‖) :
    ∃ k : Option I → Fin K,
      (∀ t : Option I → Fin N, residueCellPosition L N K m res k t ∈ scalarCubeDomain I) ∧
      η ≤ ‖𝔼 t : Option I → Fin N, F (residueCellPosition L N K m res k t)‖ := by
  have hcap : 0 < paddedResidueDensityCap I M := by
    exact mul_pos (by positivity)
      (scalarCubeResidueDensityCap_pos I M ((hm none).trans_le (hmM none)))
  have hpad := scalarCubeResidueWeights_padded_bias I L M (K * N) hL hcover hupper
    m res hm hmM hsize w hsupport F hbias
  have hthreshold : Q * δ + B * η ≤ ζ / paddedResidueDensityCap I M := by
    apply (le_div_iff₀ hcap).mpr
    nlinarith
  have hpad' := hthreshold.trans hpad
  obtain ⟨k, hinside, hphase⟩ := exists_interior_progression_cell
    (fun _ : Option I => K) (fun _ => N) (fun _ => hK) (fun _ => hN)
    (paddedResidueOffset L m res) (paddedResidueStep L m) w (scalarCubeDomain I)
    hLip hδ hB (show (Q : ℝ) * δ < Q * δ + B * η by nlinarith)
    hmesh hw hsafe
    (fun x => F (fun i => paddedResidueOffset L m res i + paddedResidueStep L m i * (x i).val))
    (fun x => hF _) hpad'
  refine ⟨k, hinside, ?_⟩
  have he (t : Option I → Fin N) := finiteRectangleRefinement_affine
    (fun _ : Option I => K) (fun _ => N) (paddedResidueOffset L m res) (paddedResidueStep L m) k t
  have hmean :
      (𝔼 t : Option I → Fin N, F (fun i => paddedResidueOffset L m res i +
        paddedResidueStep L m i *
          (finiteRectangleRefinement (fun _ : Option I => K) (fun _ => N) (k, t) i).val)) =
      𝔼 t : Option I → Fin N, F (residueCellPosition L N K m res k t) := by
    apply Finset.expect_congr rfl
    intro t _
    exact congrArg F (he t)
  rw [hmean] at hphase
  simpa only [add_sub_cancel_left, mul_div_cancel_left₀ _ hB.ne'] using hphase

end Erdos3

end

section

namespace Erdos3

def residueCellIntegerPoint {I : Type*} (L N K : ℕ)
    (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (k : Option I → Fin K) (t : Option I → Fin N) : Option I → ℤ :=
  scalarResidueGridPoint m res (fun i => (N : ℤ) * (k i).val + (t i).val - L)

theorem residueCellIntegerPoint_normalized {I : Type*} (L N K : ℕ)
    (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (k : Option I → Fin K) (t : Option I → Fin N) :
    (fun i => (residueCellIntegerPoint L N K m res k t i : ℝ) / L) =
      residueCellPosition L N K m res k t := by
  funext i
  simp only [residueCellIntegerPoint, scalarResidueGridPoint, residueCellPosition,
    progressionCellCorner, paddedResidueOffset, paddedResidueStep,
    Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  ring

theorem residueCellIntegerPoint_residue {I : Type*} (L N K : ℕ)
    (m : Option I → ℕ) (res : ∀ i, ZMod (m i)) (hm : ∀ i, 0 < m i)
    (k : Option I → Fin K) (t : Option I → Fin N) (i : Option I) :
    (residueCellIntegerPoint L N K m res k t i : ZMod (m i)) = res i :=
  scalarResidueGridPoint_residue m res hm _ i

theorem residueCellIntegerPoint_is_cube {I : Type*} [Fintype I] [DecidableEq I]
    {L N K : ℕ} (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (k : Option I → Fin K) (t : Option I → Fin N)
    (ht : residueCellPosition L N K m res k t ∈ scalarCubeDomain I) :
    IntegerScalarCube L (residueCellIntegerPoint L N K m res k t) := by
  apply (integerScalarCube_iff_normalized hL _).mpr
  rw [residueCellIntegerPoint_normalized]
  exact scalarCubeDomain_subset_halfOpen I ht

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem scalarCubeResidue_weighted_interior_cell (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M)
    (hsize : (Fintype.card I + 1) * M ≤ L)
    (hsmall : scalarCubeGridBoundaryConstant I * ((M : ℝ) / L) <
      volume.real (scalarCubeDomain I))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {r : ℝ≥0} (hr : 0 < r)
    (w : (Option I → ℝ) → ℝ) {B T : ℝ≥0} (hB : 0 < B)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
    {δ η ζ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hη : 0 < η)
    (hlarge : 2 * (M : ℝ) ≤ δ * L)
    (hmargin : ((Fintype.card I : ℝ) + 1) * δ < r)
    (herror : B * scalarCubeResidueCutoffBudget I A r L M +
      paddedResidueDensityCap I M *
        (((T : ℝ) + B * scalarCubeCutoffLipschitzConstant I A r) * δ + B * η) ≤ ζ)
    (F : (Option I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hbias : ζ ≤ ‖(scalarCubeResidueWeights I L M hL m res hm hmM hsize).complexMean
      (fun z => (w (fun i => (z i : ℝ) / L) : ℂ) * F (fun i => (z i : ℝ) / L))‖) :
    let N := residueCellLength δ L M
    let K := residueCellCount L N
    ∃ k : Option I → Fin K,
      (∀ t : Option I → Fin N, residueCellPosition L N K m res k t ∈ scalarCubeDomain I) ∧
      η ≤ ‖𝔼 t : Option I → Fin N, F (residueCellPosition L N K m res k t)‖ := by
  let N := residueCellLength δ L M
  let K := residueCellCount L N
  have hM : 0 < M := (hm none).trans_le (hmM none)
  have hN := residueCellLength_bounds hδ hδ1 hL hM hlarge
  have hP : 2 * L ≤ K * N ∧ K * N ≤ 3 * L := residueCellCount_padding hN.1 hN.2.1
  let b := inequalityBoundaryCutoff (fun _ : Bool × Finset I => (r : ℝ)) scalarCubeFace
  let g := fun x => w x * b x
  have hb (x) : b x ∈ Set.Icc (0 : ℝ) 1 := inequalityBoundaryCutoff_range _ _ x
  have hwabs (x) : |w x| ≤ B := by rw [abs_of_nonneg (hw x).1]; exact (hw x).2
  have hbabs (x) : |b x| ≤ 1 := by rw [abs_of_nonneg (hb x).1]; exact (hb x).2
  have hglip : LipschitzWith (T + B * scalarCubeCutoffLipschitzConstant I A r) g :=
    bounded_weight_cutoff_lipschitz w b hwabs hbabs hLip (scalarCubeBoundaryCutoff_lipschitz I A hA hr)
  have hg (x) : 0 ≤ g x ∧ g x ≤ B :=
    ⟨mul_nonneg (hw x).1 (hb x).1,
      (mul_le_of_le_one_right (hw x).1 (hb x).2).trans (hw x).2⟩
  have hsupport : Function.support g ⊆ halfOpenScalarCubeDomain I := by
    intro x hx
    exact scalarCubeDomain_subset_halfOpen I
      (scalarCubeBoundaryCutoff_tsupport_domain I (show (0 : ℝ) < r from hr)
        (tsupport_mul_subset_right (subset_closure hx)))
  have hsafe := scalarCube_cutoff_safe (show (0 : ℝ) < r from hr) hmargin g tsupport_mul_subset_right
  have hcut := FiniteProbabilityWeights.weighted_cutoff_bias_lower
    (scalarCubeResidueWeights I L M hL m res hm hmM hsize)
    (fun z => b (fun i => (z i : ℝ) / L)) (fun z => w (fun i => (z i : ℝ) / L))
    (fun z => F (fun i => (z i : ℝ) / L)) B.coe_nonneg
    (fun z => hb _) (fun z => hwabs _) (fun z => hF _) hbias
    (scalarCubeResidueCutoff_loss I L M hL m res hm hmM hsize hsmall A hA hr)
  apply scalarCubeResidue_supported_weight_cell I L M N K hL hN.1
    (residueCellCount_pos L N) hP.1 (by omega) m res hm hmM hsize g hglip
    hδ.le hη (show (0 : ℝ) < B from hB)
    (fun i => residueCellLength_stride_mesh hδ hδ1 hL hM hlarge (hmM i))
    hg hsupport hsafe _ F hF hcut
  simp only [NNReal.coe_add, NNReal.coe_mul]
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScalarCubeProductRiemannBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem scalarCubeGridBoundaryConstant_pos (I : Type*) [Fintype I] :
    0 < scalarCubeGridBoundaryConstant I := by
  unfold scalarCubeGridBoundaryConstant
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset]
  positivity

noncomputable def scalarCubeRiemannAllowance (I : Type*) [Fintype I] [DecidableEq I]
    (B K : ℝ) : ℝ := 2 * B * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) + K

theorem scalarCubeRiemannAllowance_nonneg (I : Type*) [Fintype I] [DecidableEq I]
    {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) : 0 ≤ scalarCubeRiemannAllowance I B K := by
  have hC := (scalarCubeGridBoundaryConstant_pos I).le
  have hV := (scalarCubeDomain_volumeReal_pos I).le
  unfold scalarCubeRiemannAllowance
  positivity

theorem scalarCubeGrid_small_error_of_length (I : Type*) [Fintype I] [DecidableEq I]
    {L M : ℕ} (hL : 0 < L)
    (hlarge : 2 * scalarCubeGridBoundaryConstant I * M / volume.real (scalarCubeDomain I) ≤ L) :
    scalarCubeGridBoundaryConstant I * ((M : ℝ)/L) < volume.real (scalarCubeDomain I) := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have hV := scalarCubeDomain_volumeReal_pos I
  have h := (div_le_iff₀ hV).mp hlarge
  rw [← mul_div_assoc]
  apply (div_lt_iff₀ hLp).mpr
  nlinarith [mul_pos hLp hV]

theorem scalarCubeResidueWeights_riemann_of_length (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (r : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1)*M ≤ L)
    (φ : (Option I → ℝ) → ℝ) {K : ℝ≥0} {B ε : ℝ}
    (hφ : LipschitzWith K φ) (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) (hε : 0 < ε)
    (hlarge : 2 * scalarCubeGridBoundaryConstant I * M / volume.real (scalarCubeDomain I) ≤ L)
    (htest : M * scalarCubeRiemannAllowance I B K / ε ≤ L) :
    |(scalarCubeResidueWeights I L M hL m r hm hmM hsize).mean
        (fun z => φ (fun i => (z i : ℝ) / L)) - ∫ x, φ x ∂scalarCubeMeasure I| ≤ ε := by
  have h := scalarCubeResidueWeights_riemann I L M hL m r hm hmM hsize
    (scalarCubeGrid_small_error_of_length I hL hlarge) φ hφ hB hb
  apply h.trans
  change scalarCubeRiemannAllowance I B K * ((M : ℝ)/L) ≤ ε
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have he := (div_le_iff₀ hε).mp htest
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hLp).mpr
  nlinarith

end Erdos3

end

section

namespace Erdos3
open MeasureTheory

def scalarCubeRiemannLog {A : Type*} [Semiring A] (D : A) : A :=
  (D + 1) ^ 2 + 4 * D + 2

theorem scalarCubeRiemannBoundary_le_exp (α : Type*) [Fintype α] [DecidableEq α]
    {D : ℝ} (_hD : 0 ≤ D) (hcard : (Fintype.card α : ℝ) ≤ D) :
    scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α) ≤
      Real.exp (scalarCubeRiemannLog D) := by
  let q := Fintype.card α
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ Real.exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h2q : (2 : ℝ) ^ q ≤ Real.exp q := by
    simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h2 q
  have h4q : (4 : ℝ) ^ q ≤ Real.exp (2 * q) := by
    simpa only [← Real.exp_nat_mul, mul_comm] using pow_le_pow_left₀ (by norm_num) h4 q
  have hb : scalarCubeGridBoundaryConstant α ≤ Real.exp (4 * q + 2) := by
    simp only [scalarCubeGridBoundaryConstant, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_finset, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ (Real.exp 1 * Real.exp q) * Real.exp (2 * q) * Real.exp 1 * Real.exp q := by
        gcongr
        exact Real.add_one_le_exp _
      _ = _ := by simp only [← Real.exp_add]; congr 1; ring
  calc
    _ = scalarCubeGridBoundaryConstant α * scalarCubeDomainDensity α := by
      rw [div_eq_mul_inv]; rfl
    _ ≤ Real.exp (4 * q + 2) * Real.exp (((q : ℝ) + 1) ^ 2) :=
      mul_le_mul hb (scalarCubeDomainDensity_le_exp α)
        (scalarCubeDomainDensity_pos α).le (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp only [scalarCubeRiemannLog]
      have hq : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
      change (q : ℝ) ≤ D at hcard
      nlinarith [sq_nonneg (D - q)]

end Erdos3

end

section

namespace Erdos3
open MeasureTheory
open scoped BigOperators

def progressionSliceLengthLog {A : Type*} [Semiring A] (D E F T : A) : A :=
  E + F + T + D + scalarCubeRiemannLog D + 5

theorem progressionSlice_scale_bounds
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {D E F T δ : ℝ} {S modulus : ℕ} (H step : ι → ℕ) (c : ι → ℤ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (_hF : 0 ≤ F) (hT : 0 ≤ T)
    (hcard : (Fintype.card ι : ℝ) ≤ D) (hq : (Fintype.card α : ℝ) ≤ D)
    (hδ : 0 < δ) (hδF : δ⁻¹ ≤ Real.exp F)
    (hm : 0 < modulus) (hmT : (modulus : ℝ) ≤ Real.exp T)
    (hS : Real.exp (progressionSliceLengthLog D E F T) ≤ S)
    (hstep : ∀ j, 0 < step j)
    (hsubset : ∀ j, integerProgressionSupport (c j) (step j : ℤ) (H j) ⊆
      Finset.Ico (0 : ℤ) (S : ℤ))
    (hdense : ∀ j, δ * S ≤ ((integerProgressionSupport (c j) (step j : ℤ) (H j)).card : ℝ)) :
    (∀ j, 2 ≤ H j) ∧
    (∀ j, (Fintype.card α + 1) * modulus ≤ H j) ∧
    (∀ j, scalarCubeGridBoundaryConstant α * ((modulus : ℝ) / H j) <
      volume.real (scalarCubeDomain α)) ∧
    (∑ j, (modulus : ℝ) / H j) ≤ Real.exp (-E) ∧
    (∀ j, (step j : ℝ) / S ≤ Real.exp (-E)) := by
  let B := scalarCubeRiemannLog D
  have hB : 0 ≤ B := by dsimp [B, scalarCubeRiemannLog]; positivity
  have hS0 : (0 : ℝ) < S := (Real.exp_pos _).trans_le hS
  have hSpos : 0 < S := by exact_mod_cast hS0
  have hδlow : Real.exp (-F) ≤ δ := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos F) hδ).mpr hδF
  have hHlow (j : ι) : Real.exp (E + T + D + B + 5) ≤ (H j : ℝ) := by
    calc
      _ = Real.exp (-F) * Real.exp (progressionSliceLengthLog D E F T) := by
        rw [← Real.exp_add]; dsimp [progressionSliceLengthLog, B]; congr 1; ring
      _ ≤ δ * S := mul_le_mul hδlow hS (Real.exp_nonneg _) hδ.le
      _ ≤ _ := by simpa only [card_integerProgressionSupport _ _ _ (hstep j)] using hdense j
  have hH2 (j : ι) : 2 ≤ H j := by
    have he : (2 : ℝ) ≤ Real.exp (E + T + D + B + 5) := by
      linarith [Real.add_one_le_exp (E + T + D + B + 5)]
    exact_mod_cast he.trans (hHlow j)
  have hHp (j : ι) : (0 : ℝ) < H j := (Real.exp_pos _).trans_le (hHlow j)
  have hr (j : ι) : (modulus : ℝ) / H j ≤ Real.exp (-(E + D + B + 5)) := by
    calc
      _ ≤ Real.exp T / Real.exp (E + T + D + B + 5) :=
        div_le_div₀ (Real.exp_nonneg _) hmT (Real.exp_pos _) (hHlow j)
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  have hcancel (a : ℝ) : Real.exp a * Real.exp (-(E + D + B + 5)) =
      Real.exp (a - (E + D + B + 5)) := by rw [← Real.exp_add]; rfl
  refine ⟨hH2, ?_, ?_, ?_, ?_⟩
  · intro j
    have hc : (Fintype.card α : ℝ) + 1 ≤ Real.exp D :=
      by linarith [Real.add_one_le_exp D]
    have hratio : ((Fintype.card α : ℝ) + 1) * ((modulus : ℝ) / H j) ≤ 1 := by
      calc
        _ ≤ Real.exp D * Real.exp (-(E + D + B + 5)) :=
          mul_le_mul hc (hr j) (div_nonneg (Nat.cast_nonneg _) (hHp j).le) (Real.exp_nonneg _)
        _ ≤ 1 := by rw [hcancel]; apply Real.exp_le_one_iff.mpr; linarith
    rw [← mul_div_assoc] at hratio
    have hn := (div_le_one (hHp j)).mp hratio
    exact_mod_cast hn
  · intro j
    have hb := scalarCubeRiemannBoundary_le_exp α hD hq
    have hx : (scalarCubeGridBoundaryConstant α / volume.real (scalarCubeDomain α)) *
        ((modulus : ℝ) / H j) < 1 := by
      calc
        _ ≤ Real.exp B * Real.exp (-(E + D + B + 5)) :=
          mul_le_mul hb (hr j) (div_nonneg (Nat.cast_nonneg _) (hHp j).le) (Real.exp_nonneg _)
        _ < 1 := by rw [hcancel]; apply Real.exp_lt_one_iff.mpr; linarith
    apply (div_lt_one (scalarCubeDomain_volumeReal_pos α)).mp
    simpa only [div_mul_eq_mul_div] using hx
  · calc
      _ ≤ ∑ _j : ι, Real.exp (-(E + D + B + 5)) := Finset.sum_le_sum (fun j _ => hr j)
      _ = (Fintype.card ι : ℝ) * Real.exp (-(E + D + B + 5)) := by simp
      _ ≤ Real.exp D * Real.exp (-(E + D + B + 5)) := by
        gcongr
        exact hcard.trans (by linarith [Real.add_one_le_exp D])
      _ ≤ _ := by rw [hcancel]; apply Real.exp_le_exp.mpr; linarith
  · intro j
    have hg := progression_slice_endpoint_geometry (c j) hSpos (hstep j) (hH2 j) hδ
      (hsubset j) (hdense j)
    have hHreal : (2 : ℝ) ≤ H j := by exact_mod_cast hH2 j
    have hmesh : (step j : ℝ) / S ≤ 4 * ((modulus : ℝ) / H j) := by
      apply hg.2.2.2.trans
      apply (div_le_iff₀ (by linarith : 0 < (H j : ℝ) - 1)).mpr
      rw [show 4 * ((modulus : ℝ) / H j) * ((H j : ℝ) - 1) =
        (4 * modulus * ((H j : ℝ) - 1)) / H j by ring]
      apply (le_div_iff₀ (hHp j)).mpr
      have hm1 : (1 : ℝ) ≤ modulus := by exact_mod_cast hm
      have hprod := mul_le_mul_of_nonneg_right hm1 (by linarith : 0 ≤ (H j : ℝ) - 1)
      nlinarith
    calc
      _ ≤ 4 * ((modulus : ℝ) / H j) := hmesh
      _ ≤ Real.exp 3 * Real.exp (-(E + D + B + 5)) := by
        gcongr
        · linarith [Real.add_one_le_exp (3 : ℝ)]
        · exact hr j
      _ ≤ _ := by rw [hcancel]; apply Real.exp_le_exp.mpr; linarith

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal BigOperators

theorem scalarCubeRiemannAllowance_mul_mesh_le (I : Type*) [Fintype I] [DecidableEq I]
    {L M : ℕ} (hL : 0 < L) (B K : ℝ) {ε : ℝ} (hε : 0 < ε)
    (htest : M * scalarCubeRiemannAllowance I B K / ε ≤ L) :
    scalarCubeRiemannAllowance I B K * ((M : ℝ)/L) ≤ ε := by
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  have he := (div_le_iff₀ hε).mp htest
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hLp).mpr
  nlinarith

theorem scalarCubeResidueWeights_pi_riemann_of_lengths {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (L M : J → ℕ) (hL : ∀ j, 0 < L j) (m : J → Option I → ℕ)
    (r : ∀ j i, ZMod (m j i)) (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I + 1)*M j ≤ L j)
    (φ : (J → Option I → ℝ) → ℝ) {K : ℝ≥0} {B : ℝ}
    (hφ : LipschitzWith K φ) (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B)
    (ε : J → ℝ) (hε : ∀ j, 0 < ε j)
    (hlarge : ∀ j, 2 * scalarCubeGridBoundaryConstant I * M j / volume.real (scalarCubeDomain I) ≤ L j)
    (htest : ∀ j, M j * scalarCubeRiemannAllowance I B K / ε j ≤ L j) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (fun j i => (z j i : ℝ) / L j)) -
      ∫ x, φ x ∂scalarCubeProductMeasure J I| ≤ ∑ j, ε j := by
  apply (scalarCubeResidueWeights_pi_riemann L M hL m r hm hmM hsize
    (fun j => scalarCubeGrid_small_error_of_length I (hL j) (hlarge j)) φ hφ hB hb).trans
  change scalarCubeRiemannAllowance I B K * (∑ j, (M j : ℝ)/L j) ≤ _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun j _ => scalarCubeRiemannAllowance_mul_mesh_le I (hL j) B K (hε j) (htest j))

theorem scalarCubeResidueWeights_pi_riemann_uniform_tolerance {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (L M : J → ℕ) (hL : ∀ j, 0 < L j) (m : J → Option I → ℕ)
    (r : ∀ j i, ZMod (m j i)) (hm : ∀ j i, 0 < m j i) (hmM : ∀ j i, m j i ≤ M j)
    (hsize : ∀ j, (Fintype.card I + 1)*M j ≤ L j)
    (φ : (J → Option I → ℝ) → ℝ) {K : ℝ≥0} {B ε : ℝ}
    (hφ : LipschitzWith K φ) (hB : 0 ≤ B) (hb : ∀ x, ‖φ x‖ ≤ B) (hε : 0 < ε)
    (hlarge : ∀ j, 2 * scalarCubeGridBoundaryConstant I * M j / volume.real (scalarCubeDomain I) ≤ L j)
    (htest : ∀ j, (Fintype.card J + 1 : ℝ) * M j * scalarCubeRiemannAllowance I B K / ε ≤ L j) :
    |(FiniteProbabilityWeights.pi (fun j => scalarCubeResidueWeights I (L j) (M j) (hL j)
      (m j) (r j) (hm j) (hmM j) (hsize j))).mean
        (fun z => φ (fun j i => (z j i : ℝ) / L j)) -
      ∫ x, φ x ∂scalarCubeProductMeasure J I| ≤ ε := by
  have hn : (0 : ℝ) < Fintype.card J + 1 := by positivity
  have he (j) : M j * scalarCubeRiemannAllowance I B K / (ε / (Fintype.card J + 1)) ≤ L j := by
    rw [div_div_eq_mul_div]
    convert htest j using 1
    ring
  apply (scalarCubeResidueWeights_pi_riemann_of_lengths L M hL m r hm hmM hsize
    φ hφ hB hb (fun _ => ε/(Fintype.card J+1)) (fun _ => div_pos hε hn) hlarge he).trans
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hn).mpr
  nlinarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.LowerMassWeightNormalization
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

theorem weight_div_range_of_lower {E : Type*} (w : E → ℝ) {B η : ℝ≥0} {Z : ℝ}
    (hη : 0 < η) (hZ : (η : ℝ) ≤ Z) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (x : E) :
    0 ≤ w x / Z ∧ w x / Z ≤ (B / η : ℝ≥0) := by
  have hη' : (0 : ℝ) < η := hη
  have hZ' : 0 < Z := hη'.trans_le hZ
  refine ⟨div_nonneg (hw x).1 hZ'.le, ?_⟩
  calc
    w x / Z ≤ (B : ℝ) / Z := div_le_div_of_nonneg_right (hw x).2 hZ'.le
    _ ≤ (B : ℝ) / η := div_le_div_of_nonneg_left B.coe_nonneg hη' hZ
    _ = _ := (NNReal.coe_div B η).symm

theorem weight_div_lipschitz_of_lower {E : Type*} [PseudoMetricSpace E]
    (w : E → ℝ) {T η : ℝ≥0} {Z : ℝ} (hη : 0 < η) (hZ : (η : ℝ) ≤ Z)
    (hw : LipschitzWith T w) : LipschitzWith (T / η) (fun x => w x / Z) := by
  have hη' : (0 : ℝ) < η := hη
  have hZ' : 0 < Z := hη'.trans_le hZ
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hZ']
  have hxy := hw.dist_le_mul x y
  rw [Real.dist_eq] at hxy
  calc
    |w x - w y| / Z ≤ ((T : ℝ) * dist x y) / Z := div_le_div_of_nonneg_right hxy hZ'.le
    _ ≤ ((T : ℝ) * dist x y) / η :=
      div_le_div_of_nonneg_left (mul_nonneg T.coe_nonneg dist_nonneg) hη' hZ
    _ = (T / η : ℝ≥0) * dist x y := by rw [NNReal.coe_div]; ring

theorem integral_weight_div_self {E : Type*} [MeasurableSpace E] (μ : Measure E) (w : E → ℝ)
    (h : (∫ x, w x ∂μ) ≠ 0) : (∫ x, w x / (∫ y, w y ∂μ) ∂μ) = 1 := by
  rw [integral_div, div_self h]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientModeLowerTerms
noncomputable section
namespace OAI

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem fullShiftExponent_multinomial (n : ℕ) : (fullShiftExponent n).multinomial = n.factorial := by
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), Nat.multinomial]
  simp only [fullShiftExponent_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Nat.factorial_one, Finset.prod_const_one, Nat.div_one]

theorem full_coefficient_sum_X_pow {R : Type*} [CommRing R] (n : ℕ) :
    ((∑ i : Fin n, X i : MvPolynomial (Fin n) R) ^ n).coeff (fullShiftExponent n) =
      (n.factorial : R) := by
  rw [coeff_sum_X_pow_of_fintype, fullShiftExponent_sum, fullShiftExponent_multinomial]
  simp

theorem affineShiftPullback_diagonal_homogeneous {I : Type*} {n : ℕ}
    (P : MvPolynomial I ℝ) (hP : P.IsHomogeneous n) (w : I → ℝ) :
    affineShiftPullback (fun _ => 0) (fun _ : Fin n => w) P =
      C (eval w P) * (∑ i : Fin n, X i) ^ n := by
  have hc : affineShiftCoordinate (fun _ => 0) (fun _ : Fin n => w) =
      (fun i => C (w i) * (∑ j : Fin n, X j)) := by
    funext i
    simp only [affineShiftCoordinate, map_zero, zero_add, Finset.mul_sum]
  change aeval (affineShiftCoordinate (fun _ => 0) (fun _ : Fin n => w)) P = _
  rw [hc]
  exact homogeneous_aeval_scaled P hP w _

theorem polynomialTopSymbol_diagonal {I : Type*} (n : ℕ)
    (P : MvPolynomial I ℝ) (w : I → ℝ) :
    polynomialTopSymbol n P (fun _ => w) = (n.factorial : ℝ) * eval w (homogeneousComponent n P) := by
  rw [polynomialTopSymbol, affineShiftPullback_diagonal_homogeneous _
    (homogeneousComponent_isHomogeneous n P), coeff_C_mul, full_coefficient_sum_X_pow, mul_comm]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial

theorem polynomialTopSymbol_add {I : Type*} (h : ℕ) (P Q : MvPolynomial I ℝ)
    (direction : Fin h → I → ℝ) :
    polynomialTopSymbol h (P + Q) direction =
      polynomialTopSymbol h P direction + polynomialTopSymbol h Q direction := by
  simp only [polynomialTopSymbol, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

theorem polynomialTopSymbol_eq_zero_of_degree_lt {I : Type*} {h : ℕ}
    (Q : MvPolynomial I ℝ) (hQ : Q.totalDegree < h) (direction : Fin h → I → ℝ) :
    polynomialTopSymbol h Q direction = 0 := by
  simp only [polynomialTopSymbol, homogeneousComponent_eq_zero h Q hQ, map_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

theorem polynomialTopSymbol_add_lower {I : Type*} {h : ℕ}
    (P Q : MvPolynomial I ℝ) (hQ : Q.totalDegree < h) (direction : Fin h → I → ℝ) :
    polynomialTopSymbol h (P + Q) direction = polynomialTopSymbol h P direction := by
  rw [polynomialTopSymbol_add, polynomialTopSymbol_eq_zero_of_degree_lt Q hQ, add_zero]

end Erdos3

end

section

namespace Erdos3

open MvPolynomial
open scoped BigOperators Classical

theorem full_coefficient_linear_pow {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → R) :
    ((∑ i, a i • X i : MvPolynomial (Fin n) R) ^ n).coeff (fullShiftExponent n) =
      (n.factorial : R) * ∏ i, a i := by
  rw [coeff_linearCombination_X_pow_of_fintype, fullShiftExponent_sum]
  simp only [ite_true, fullShiftExponent_multinomial]
  rw [(fullShiftExponent n).prod_fintype _ (fun _ => pow_zero _)]
  simp only [fullShiftExponent_apply, pow_one]

theorem linear_pow_totalDegree_le {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → R) :
    ((∑ i, a i • X i : MvPolynomial (Fin n) R) ^ n).totalDegree ≤ n := by
  have hsum : (∑ i, a i • X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro i _
    rw [smul_eq_C_mul]
    have hX : (X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
      simpa only [X, Finsupp.sum_single_index, id_eq] using
        (totalDegree_monomial_le (Finsupp.single i 1) (1 : R))
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hX)
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left n hsum).trans_eq (Nat.mul_one n))

theorem linear_power_full_difference {R : Type*} [CommRing R] (n : ℕ) (a : Fin n → R) :
    additiveBoxDifference n (fun (x : Fin n → R) (_ : Unit) => (∑ i, a i * x i) ^ n)
      (fun _ => 1) (fun _ => 0) () = (n.factorial : R) * ∏ i, a i := by
  have he : (fun (x : Fin n → R) (_ : Unit) => (∑ i, a i * x i) ^ n) =
      (fun x (_ : Unit) => eval x ((∑ i, a i • X i : MvPolynomial (Fin n) R) ^ n)) := by
    funext x _
    simp only [smul_eq_C_mul, map_pow, map_sum, map_mul, eval_C, eval_X]
  rw [he, full_mixed_difference_of_totalDegree _ (linear_pow_totalDegree_le n a),
    full_coefficient_linear_pow]
  simp

theorem linear_power_full_difference_algebra {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (n : ℕ) (a : Fin n → S) :
    additiveBoxDifference n (fun (x : Fin n → R) (_ : Unit) => (∑ i, x i • a i) ^ n)
      (fun _ => 1) (fun _ => 0) () = (n.factorial : S) * ∏ i, a i := by
  have hm := additiveBoxDifference_map n (fun _ => algebraMap R S)
    (fun (x : Fin n → S) (_ : Unit) => (∑ i, a i * x i) ^ n)
    (fun _ => 1) (fun _ => 0) ()
  simp only [map_one, map_zero] at hm
  simpa only [Algebra.smul_def, mul_comm] using hm.trans (linear_power_full_difference n a)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped TensorProduct

theorem homogeneous_substitute_scaled {I J R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] {h : ℕ}
    (p : VectorPolynomial I R W) (hp : Homogeneous h p)
    (w : I → R) (Q : MvPolynomial J R) :
    substitute (fun i => MvPolynomial.C (w i) * Q) p = (Q ^ h) ⊗ₜ[R] eval w p := by
  let f := substitute (V := W) (fun i => MvPolynomial.C (w i) * Q)
  let g : VectorPolynomial I R W →ₗ[R] VectorPolynomial J R W :=
    (TensorProduct.mk R (MvPolynomial J R) W (Q ^ h)).comp (eval w)
  change f p = g p
  apply eq_of_homogeneous_tmul f g h _ hp
  intro P hP v
  change MvPolynomial.aeval (fun i => MvPolynomial.C (w i) * Q) P ⊗ₜ[R] v =
    (Q ^ h) ⊗ₜ[R] (MvPolynomial.eval w P • v)
  rw [Erdos3.homogeneous_aeval_scaled P hP w Q]
  simp only [← MvPolynomial.smul_eq_C_mul,
    TensorProduct.smul_tmul, TensorProduct.tmul_smul]

theorem homogeneous_substitute_scaled_functional {I J R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] {h : ℕ}
    (p : VectorPolynomial I R W) (hp : Homogeneous h p)
    (w : I → R) (Q : MvPolynomial J R)
    (L : VectorPolynomial J R W →ₗ[R] R) :
    L (substitute (fun i => MvPolynomial.C (w i) * Q) p) = L ((Q ^ h) ⊗ₜ[R] eval w p) := by
  rw [homogeneous_substitute_scaled p hp w Q]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct Classical

theorem homogeneous_mode_diagonal_difference {I T R W : Type*} [CommRing R]
    [AddCommGroup W] [Module R W] {h : ℕ}
    (p : VectorPolynomial I R W) (hp : Homogeneous h p) (w : I → R)
    (A : Fin h → MvPolynomial T R) (L : VectorPolynomial T R W →ₗ[R] R) :
    additiveBoxDifference h
      (fun (x : Fin h → R) (_ : Unit) =>
        L (substitute (fun j => MvPolynomial.C (w j) * ∑ i, x i • A i) p))
      (fun _ => 1) (fun _ => 0) () =
        (h.factorial : R) * L ((∏ i, A i) ⊗ₜ[R] eval w p) := by
  let F : MvPolynomial T R →ₗ[R] R := (TensorProduct.curry L).flip (eval w p)
  have he :
      (fun (x : Fin h → R) (_ : Unit) =>
        L (substitute (fun j => MvPolynomial.C (w j) * ∑ i, x i • A i) p)) =
      (fun x (_ : Unit) => F ((∑ i, x i • A i) ^ h)) := by
    funext x _
    rw [homogeneous_substitute_scaled p hp w]
    rfl
  rw [he]
  have hm := additiveBoxDifference_hom F.toAddMonoidHom h
    (fun (x : Fin h → R) (_ : Unit) => (∑ i, x i • A i) ^ h)
    (fun _ => 1) (fun _ => 0) ()
  refine hm.trans ?_
  rw [linear_power_full_difference_algebra]
  change F ((h.factorial : MvPolynomial T R) * ∏ i, A i) = _
  have hc : (h.factorial : MvPolynomial T R) * ∏ i, A i =
      (h.factorial : R) • ∏ i, A i := by
    rw [MvPolynomial.smul_eq_C_mul, map_natCast]
  rw [hc, map_smul]
  rfl

theorem homogeneous_mode_diagonal_contractedRow {I T J R : Type*} [CommRing R]
    [Fintype J] {h : ℕ}
    (p : VectorPolynomial I R (J → R)) (hp : Homogeneous h p) (w : I → R)
    (A : Fin h → MvPolynomial T R)
    (L : VectorPolynomial T R (J → R) →ₗ[R] R) :
    additiveBoxDifference h
      (fun (x : Fin h → R) (_ : Unit) =>
        L (substitute (fun j => MvPolynomial.C (w j) * ∑ i, x i • A i) p))
      (fun _ => 1) (fun _ => 0) () =
        (h.factorial : R) * ∑ j, contractedRow L (∏ i, A i) j * eval w p j := by
  rw [homogeneous_mode_diagonal_difference p hp w A L, contractedRow_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators TensorProduct Classical

theorem coefficientModePolynomial_top_diagonal {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] {h : ℕ}
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    (p : VectorPolynomial I ℝ W) (hp : Homogeneous h p)
    (a : Fin h → K → ℝ) (w : I → ℝ) :
    polynomialTopSymbol h (coefficientModePolynomial L p) (fun i z => a i z.1 * w z.2) =
      (h.factorial : ℝ) * L ((∏ i, rowPolynomial (a i)) ⊗ₜ[ℝ] eval w p) := by
  have hphase (x : Fin h → ℝ) :
      MvPolynomial.eval (fun z => 0 + ∑ i, (a i z.1 * w z.2) * x i)
        (coefficientModePolynomial L p) =
      L (substitute (fun j => MvPolynomial.C (w j) * ∑ i, x i • rowPolynomial (a i)) p) := by
    have hv : (fun z : K × I => 0 + ∑ i, (a i z.1 * w z.2) * x i) =
        (fun z => ∑ i, a i z.1 * (x i * w z.2)) := by
      funext z
      simp only [zero_add]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hv, coefficientModePolynomial_eval L p (fun k j => ∑ i, a i k * (x i * w j))]
    apply congrArg (fun f : I → MvPolynomial K ℝ => L (substitute f p))
    funext j
    exact rowPolynomial_diagonal a x (w j)
  have hd := affineShift_difference_eq_topSymbol (fun _ : K × I => 0)
    (fun i z => a i z.1 * w z.2) (coefficientModePolynomial L p)
    (coefficientModePolynomial_degree L p hp) (fun _ => 1) (fun _ => 0)
  simp only [hphase, sub_zero, Finset.prod_const_one, mul_one] at hd
  exact hd.symm.trans (homogeneous_mode_diagonal_difference p hp w (fun i => rowPolynomial (a i)) L)

theorem coefficientModePolynomial_top_contractedRow {I K J : Type*} [Fintype K] [Fintype J]
    {h : ℕ} (L : VectorPolynomial K ℝ (J → ℝ) →ₗ[ℝ] ℝ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : Homogeneous h p)
    (a : Fin h → K → ℝ) (w : I → ℝ) :
    polynomialTopSymbol h (coefficientModePolynomial L p) (fun i z => a i z.1 * w z.2) =
      (h.factorial : ℝ) * ∑ j, contractedRow L (∏ i, rowPolynomial (a i)) j * eval w p j := by
  rw [coefficientModePolynomial_top_diagonal L p hp a w, contractedRow_apply]

theorem coefficientModePolynomial_top_integer_row {I K J : Type*} [Fintype K] [Fintype J]
    {h : ℕ} (frequency : (K →₀ ℕ) → J → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : Homogeneous h p)
    (a : Fin h → K → ℤ) (w : I → ℝ) :
    polynomialTopSymbol h (coefficientModePolynomial
      (coefficientFunctional (fun d j => (frequency d j : ℝ))) p)
      (fun i z => (a i z.1 : ℝ) * w z.2) =
      (h.factorial : ℝ) * ∑ j,
        (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * eval w p j := by
  have hprod : (∏ i, rowPolynomial (a i)).IsHomogeneous h := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => rowPolynomial (a i))
      (fun _ => 1) (fun i _ => rowPolynomial_homogeneous (a i))
  have hmap : MvPolynomial.map (Int.castRingHom ℝ) (∏ i, rowPolynomial (a i)) =
      ∏ i, rowPolynomial (fun k => (a i k : ℝ)) := by
    simp only [map_prod, rowPolynomial_map, Int.coe_castRingHom]
  rw [coefficientModePolynomial_top_diagonal
    (coefficientFunctional (fun d j => (frequency d j : ℝ))) p hp
    (fun i k => (a i k : ℝ)) w, ← hmap, integerContractedRow_apply frequency hprod]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators Classical

theorem coefficient_mode_site_cauchySchwarz {h : ℕ} {S K I X W : Type*}
    [Fintype S] [Fintype K] [Fintype X] [Nonempty X]
    [AddCommGroup W] [Module ℝ W] (hh : 0 < h)
    (site : S → K → ℤ) (rows : Fin h → K → ℤ)
    (hzero : ∀ s, ∃ i, (∑ k, rows i k * site s k) = 0)
    (base : K → I → ℝ) (shift : X → I → ℝ)
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    (p : VectorPolynomial I ℝ W) (hp : Homogeneous h p)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ s v, ‖test s v‖ ≤ 1) :
    ‖𝔼 x, character ((L (substitute (fun j => rowPolynomial
        (fun k => rowShiftedTuple base rows shift x k j)) p) : ℝ) : CircleFourier.Circle) *
      ∏ s, test s (integerSiteValue (site s) (rowShiftedTuple base rows shift x))‖ ^ (2 ^ h) ≤
      ‖𝔼 u : Fin h → X, 𝔼 v : Fin h → X,
        character ((polynomialTopSymbol h (coefficientModePolynomial L p)
          (fun i z => (rows i z.1 : ℝ) * (shift (u i) z.2 - shift (v i) z.2)) : ℝ) : CircleFourier.Circle)‖ := by
  simpa only [coefficientModePolynomial_eval] using
    row_polynomial_site_cauchySchwarz hh site rows hzero base shift
      (coefficientModePolynomial L p) (coefficientModePolynomial_degree L p hp) test htest

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators TensorProduct Classical

theorem coefficientModePolynomial_add_lower_top_diagonal {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] {h : ℕ}
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    (p : VectorPolynomial I ℝ W) (hp : Homogeneous h p)
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < h)
    (a : Fin h → K → ℝ) (w : I → ℝ) :
    polynomialTopSymbol h (coefficientModePolynomial L p + Q) (fun i z => a i z.1 * w z.2) =
      (h.factorial : ℝ) * L ((∏ i, rowPolynomial (a i)) ⊗ₜ[ℝ] eval w p) := by
  rw [polynomialTopSymbol_add_lower _ Q hQ]
  exact coefficientModePolynomial_top_diagonal L p hp a w

theorem coefficient_mode_with_lower_site_cauchySchwarz {h : ℕ} {S K I X W : Type*}
    [Fintype S] [Fintype K] [Fintype X] [Nonempty X]
    [AddCommGroup W] [Module ℝ W] (hh : 0 < h)
    (site : S → K → ℤ) (rows : Fin h → K → ℤ)
    (hzero : ∀ s, ∃ i, (∑ k, rows i k * site s k) = 0)
    (base : K → I → ℝ) (shift : X → I → ℝ)
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    (p : VectorPolynomial I ℝ W) (hp : Homogeneous h p)
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < h)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ s v, ‖test s v‖ ≤ 1) :
    ‖𝔼 x, character ((L (substitute (fun j => rowPolynomial
        (fun k => rowShiftedTuple base rows shift x k j)) p) +
          MvPolynomial.eval (fun z => rowShiftedTuple base rows shift x z.1 z.2) Q : ℝ) :
            CircleFourier.Circle) *
      ∏ s, test s (integerSiteValue (site s) (rowShiftedTuple base rows shift x))‖ ^ (2 ^ h) ≤
      ‖𝔼 u : Fin h → X, 𝔼 v : Fin h → X,
        character ((polynomialTopSymbol h (coefficientModePolynomial L p)
          (fun i z => (rows i z.1 : ℝ) * (shift (u i) z.2 - shift (v i) z.2)) : ℝ) : CircleFourier.Circle)‖ := by
  have hdegree : (coefficientModePolynomial L p + Q).totalDegree ≤ h :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (coefficientModePolynomial_degree L p hp) hQ.le)
  simpa only [map_add, coefficientModePolynomial_eval, polynomialTopSymbol_add_lower _ Q hQ] using
    row_polynomial_site_cauchySchwarz hh site rows hzero base shift
      (coefficientModePolynomial L p + Q) hdegree test htest

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientSliceEmbedding
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem exists_successive_localized_cells
    {X Y E G C D T U : Type*} [Fintype X] [Fintype Y]
    [Fintype T] [Nonempty T] [Fintype U] [Nonempty U]
    (p : FiniteProbabilityWeights X) (q : FiniteProbabilityWeights Y)
    (a : X → E) (b : Y → G) (cell : C → T → E) (other : D → U → G)
    (Good : C → Prop) (OtherGood : D → Prop) {ζ η θ : ℝ}
    (first : ∀ H : E → ℂ, (∀ x, ‖H x‖ ≤ 1) →
      ζ ≤ ‖p.complexMean (fun x => H (a x))‖ →
      ∃ c, Good c ∧ η ≤ ‖𝔼 t, H (cell c t)‖)
    (second : ∀ H : G → ℂ, (∀ y, ‖H y‖ ≤ 1) →
      η ≤ ‖q.complexMean (fun y => H (b y))‖ →
      ∃ d, OtherGood d ∧ θ ≤ ‖𝔼 u, H (other d u)‖)
    (F : E → G → ℂ) (hF : ∀ x y, ‖F x y‖ ≤ 1)
    (hbias : ζ ≤ ‖p.complexMean (fun x => q.complexMean (fun y => F (a x) (b y)))‖) :
    ∃ c d, Good c ∧ OtherGood d ∧ θ ≤ ‖𝔼 t, 𝔼 u, F (cell c t) (other d u)‖ := by
  have hfirst (x : E) : ‖q.complexMean (fun y => F x (b y))‖ ≤ 1 :=
    (q.norm_complexMean_le_mean_norm _).trans
      ((q.mean_mono (fun y => hF x (b y))).trans_eq (q.mean_const 1))
  obtain ⟨c, hc, hmiddle⟩ := first (fun x => q.complexMean (fun y => F x (b y))) hfirst hbias
  have hsecond (y : G) : ‖𝔼 t, F (cell c t) y‖ ≤ 1 :=
    (RCLike.norm_expect_le (K := ℂ)).trans
      ((Finset.expect_le_expect (fun t _ => hF (cell c t) y)).trans_eq (Fintype.expect_const 1))
  have hm : η ≤ ‖q.complexMean (fun y => 𝔼 t, F (cell c t) (b y))‖ := by
    rwa [q.complexMean_finset_expect]
  obtain ⟨d, hd, hlast⟩ := second (fun y => 𝔼 t, F (cell c t) y) hsecond hm
  refine ⟨c, d, hc, hd, ?_⟩
  rwa [Finset.expect_comm] at hlast

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem exists_finite_family_localized_cells (n : ℕ)
    (X E C T : Fin n → Type*) [∀ i, Fintype (X i)]
    [∀ i, Fintype (T i)] [∀ i, Nonempty (T i)]
    (p : ∀ i, FiniteProbabilityWeights (X i)) (a : ∀ i, X i → E i)
    (cell : ∀ i, C i → T i → E i) (Good : ∀ i, C i → Prop)
    (τ : Fin (n + 1) → ℝ)
    (localize : ∀ i (H : E i → ℂ), (∀ x, ‖H x‖ ≤ 1) →
      τ i.castSucc ≤ ‖(p i).complexMean (fun x => H (a i x))‖ →
      ∃ c, Good i c ∧ τ i.succ ≤ ‖𝔼 t, H (cell i c t)‖)
    (F : (∀ i, E i) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hbias : τ 0 ≤ ‖(FiniteProbabilityWeights.pi p).complexMean (fun x => F (fun i => a i (x i)))‖) :
    ∃ c : ∀ i, C i, (∀ i, Good i (c i)) ∧
      τ (Fin.last n) ≤ ‖𝔼 t : ∀ i, T i, F (fun i => cell i (c i) (t i))‖ := by
  induction n with
  | zero =>
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    rw [expect_empty_tuple]
    rw [FiniteProbabilityWeights.complexMean_empty_tuple] at hbias
    have he : (fun i : Fin 0 => a i (Fin.elim0 i)) =
        (fun i : Fin 0 => cell i (Fin.elim0 i) (Fin.elim0 i)) := Subsingleton.elim _ _
    rw [he] at hbias
    exact hbias
  | succ n ih =>
    let q := FiniteProbabilityWeights.pi (fun i : Fin n => p i.succ)
    let H (x : E 0) := q.complexMean (fun y => F (Fin.cons x (fun i => a i.succ (y i))))
    have hH (x : E 0) : ‖H x‖ ≤ 1 :=
      (q.norm_complexMean_le_mean_norm _).trans
        ((q.mean_mono (fun y => hF _)).trans_eq (q.mean_const 1))
    have hfirst : τ (0 : Fin (n + 1)).castSucc ≤
        ‖(p 0).complexMean (fun x => H (a 0 x))‖ := by
      rw [FiniteProbabilityWeights.complexMean_pi_fin_cons] at hbias
      simp only [dependent_fin_cons_map] at hbias
      exact hbias
    obtain ⟨c0, hc0, hmiddle⟩ := localize 0 H hH hfirst
    let G (y : ∀ i : Fin n, E i.succ) := 𝔼 t : T 0, F (Fin.cons (cell 0 c0 t) y)
    have hG (y) : ‖G y‖ ≤ 1 :=
      (RCLike.norm_expect_le (K := ℂ)).trans
        ((Finset.expect_le_expect (fun t _ => hF _)).trans_eq (Fintype.expect_const 1))
    have htail : (τ (Fin.succ 0)) ≤ ‖q.complexMean (fun y => G (fun i => a i.succ (y i)))‖ := by
      rw [q.complexMean_finset_expect]
      exact hmiddle
    obtain ⟨c, hc, hlast⟩ := ih
      (fun i => X i.succ) (fun i => E i.succ) (fun i => C i.succ) (fun i => T i.succ)
      (fun i => p i.succ) (fun i => a i.succ) (fun i => cell i.succ) (fun i => Good i.succ)
      (fun i => τ i.succ) (fun i => localize i.succ) G hG htail
    refine ⟨Fin.cons c0 c, ?_, ?_⟩
    · intro i
      exact Fin.cases hc0 (fun j => hc j) i
    · have he (t0 : T 0) (t : ∀ i : Fin n, T i.succ) :
          (fun i => cell i (Fin.cons c0 c i) (Fin.cons t0 t i)) =
          Fin.cons (cell 0 c0 t0) (fun i => cell i.succ (c i) (t i)) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have hmean : (𝔼 t : ∀ i : Fin (n + 1), T i,
          F (fun i => cell i (Fin.cons c0 c i) (t i))) =
          𝔼 t : ∀ i : Fin n, T i.succ, G (fun i => cell i.succ (c i) (t i)) := by
        rw [expect_dependent_fin_cons]
        simp only [he]
        exact Finset.expect_comm _ _ _
      rw [hmean]
      exact hlast

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

structure ScalarCubeLocalizationData (I : Type*) [Fintype I] [DecidableEq I] where
  length : ℕ
  modulusBound : ℕ
  length_pos : 0 < length
  modulus : Option I → ℕ
  residue : ∀ i, ZMod (modulus i)
  modulus_pos : ∀ i, 0 < modulus i
  modulus_le : ∀ i, modulus i ≤ modulusBound
  size : (Fintype.card I + 1) * modulusBound ≤ length
  gridSmall : scalarCubeGridBoundaryConstant I * ((modulusBound : ℝ) / length) <
    volume.real (scalarCubeDomain I)
  transitionBound : ℝ≥0
  transition_lipschitz : LipschitzWith transitionBound Real.smoothTransition
  radius : ℝ≥0
  radius_pos : 0 < radius
  weight : (Option I → ℝ) → ℝ
  weightBound : ℝ≥0
  weightLipschitz : ℝ≥0
  weightBound_pos : 0 < weightBound
  weight_range : ∀ x, 0 ≤ weight x ∧ weight x ≤ weightBound
  weight_lipschitz : LipschitzWith weightLipschitz weight
  normalized : (scalarCubeResidueWeights I length modulusBound length_pos modulus residue
    modulus_pos modulus_le size).mean (fun z => weight (fun i => (z i : ℝ) / length)) = 1
  mesh : ℝ
  mesh_pos : 0 < mesh
  mesh_le_one : mesh ≤ 1
  meshLarge : 2 * (modulusBound : ℝ) ≤ mesh * length
  margin : ((Fintype.card I : ℝ) + 1) * mesh < radius

namespace ScalarCubeLocalizationData

variable {I : Type*} [Fintype I] [DecidableEq I] (d : ScalarCubeLocalizationData I)

noncomputable def baseLaw : FiniteProbabilityWeights (IntegerScalarCubeBox I d.length) :=
  scalarCubeResidueWeights I d.length d.modulusBound d.length_pos d.modulus d.residue
    d.modulus_pos d.modulus_le d.size

noncomputable def point (z : IntegerScalarCubeBox I d.length) : Option I → ℝ :=
  fun i => (z i : ℝ) / d.length

noncomputable def source : FiniteProbabilityWeights (IntegerScalarCubeBox I d.length) :=
  d.baseLaw.reweight (fun z => d.weight (d.point z)) (fun z => (d.weight_range (d.point z)).1) d.normalized

noncomputable def cellLength : ℕ := residueCellLength d.mesh d.length d.modulusBound

noncomputable def cellCount : ℕ := residueCellCount d.length d.cellLength

noncomputable def cell (k : Option I → Fin d.cellCount) (t : Option I → Fin d.cellLength) : Option I → ℝ :=
  residueCellPosition d.length d.cellLength d.cellCount d.modulus d.residue k t

noncomputable def error (η : ℝ) : ℝ :=
  d.weightBound * scalarCubeResidueCutoffBudget I d.transitionBound d.radius d.length d.modulusBound +
    paddedResidueDensityCap I d.modulusBound *
      (((d.weightLipschitz : ℝ) + d.weightBound * scalarCubeCutoffLipschitzConstant I d.transitionBound d.radius) *
        d.mesh + d.weightBound * η)

theorem cellLength_pos : 0 < d.cellLength :=
  (residueCellLength_bounds d.mesh_pos d.mesh_le_one d.length_pos
    ((d.modulus_pos none).trans_le (d.modulus_le none)) d.meshLarge).1

theorem cellLength_lower : d.mesh * d.length / (2 * d.modulusBound) ≤ (d.cellLength : ℝ) :=
  (residueCellLength_bounds d.mesh_pos d.mesh_le_one d.length_pos
    ((d.modulus_pos none).trans_le (d.modulus_le none)) d.meshLarge).2.2.1

theorem cellCount_pos : 0 < d.cellCount := residueCellCount_pos d.length d.cellLength

theorem source_complexMean (F : (Option I → ℝ) → ℂ) :
    d.source.complexMean (fun z => F (d.point z)) =
      d.baseLaw.complexMean (fun z => (d.weight (d.point z) : ℂ) * F (d.point z)) :=
  d.baseLaw.reweight_complexMean _ _ _ _

theorem localize {ζ η : ℝ} (hη : 0 < η) (herror : d.error η ≤ ζ)
    (F : (Option I → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hbias : ζ ≤ ‖d.source.complexMean (fun z => F (d.point z))‖) :
    ∃ k : Option I → Fin d.cellCount,
      (∀ t : Option I → Fin d.cellLength, d.cell k t ∈ scalarCubeDomain I) ∧
      η ≤ ‖𝔼 t : Option I → Fin d.cellLength, F (d.cell k t)‖ := by
  rw [d.source_complexMean] at hbias
  exact scalarCubeResidue_weighted_interior_cell I d.length d.modulusBound d.length_pos
    d.modulus d.residue d.modulus_pos d.modulus_le d.size d.gridSmall
    d.transitionBound d.transition_lipschitz d.radius_pos d.weight d.weightBound_pos
    d.weight_range d.weight_lipschitz d.mesh_pos d.mesh_le_one hη d.meshLarge d.margin
    herror F hF hbias

end ScalarCubeLocalizationData

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

structure NormalizedScalarCubeSource (I : Type*) [Fintype I] [DecidableEq I] where
  length : ℕ
  modulusBound : ℕ
  length_pos : 0 < length
  modulus : Option I → ℕ
  residue : ∀ i, ZMod (modulus i)
  modulus_pos : ∀ i, 0 < modulus i
  modulus_le : ∀ i, modulus i ≤ modulusBound
  size : (Fintype.card I + 1) * modulusBound ≤ length
  weight : (Option I → ℝ) → ℝ
  weightBound : ℝ≥0
  weightLipschitz : ℝ≥0
  weightBound_pos : 0 < weightBound
  weight_range : ∀ x, 0 ≤ weight x ∧ weight x ≤ weightBound
  weight_lipschitz : LipschitzWith weightLipschitz weight
  normalized : (scalarCubeResidueWeights I length modulusBound length_pos modulus residue
    modulus_pos modulus_le size).mean (fun z => weight (fun i => (z i : ℝ) / length)) = 1

namespace NormalizedScalarCubeSource

variable {I : Type*} [Fintype I] [DecidableEq I] (s : NormalizedScalarCubeSource I)

noncomputable def baseLaw : FiniteProbabilityWeights (IntegerScalarCubeBox I s.length) :=
  scalarCubeResidueWeights I s.length s.modulusBound s.length_pos s.modulus s.residue
    s.modulus_pos s.modulus_le s.size

noncomputable def source : FiniteProbabilityWeights (IntegerScalarCubeBox I s.length) :=
  s.baseLaw.reweight (fun z => s.weight (fun i => (z i : ℝ) / s.length))
    (fun z => (s.weight_range (fun i => (z i : ℝ) / s.length)).1) s.normalized

end NormalizedScalarCubeSource

theorem scalarCube_weight_normalizer_bounds (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) {B K : ℝ≥0} (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B)
    (hLip : LipschitzWith K w) (hmass : ∫ x, w x ∂scalarCubeMeasure I = 1)
    (hlarge : 2 * scalarCubeGridBoundaryConstant I * M / volume.real (scalarCubeDomain I) ≤ L)
    (htest : 2 * M * scalarCubeRiemannAllowance I B K ≤ L) :
    1 / 2 ≤ (scalarCubeResidueWeights I L M hL m res hm hmM hsize).mean
      (fun z => w (fun i => (z i : ℝ) / L)) ∧
    (scalarCubeResidueWeights I L M hL m res hm hmM hsize).mean
      (fun z => w (fun i => (z i : ℝ) / L)) ≤ 3 / 2 := by
  have hbound (x) : ‖w x‖ ≤ B := by
    rw [Real.norm_of_nonneg (hw x).1]
    exact (hw x).2
  have h := scalarCubeResidueWeights_riemann_of_length I L M hL m res hm hmM hsize w
    hLip B.coe_nonneg hbound (by norm_num : (0 : ℝ) < 1 / 2) hlarge (by
      convert htest using 1
      ring)
  rw [hmass] at h
  have hh := abs_le.mp h
  constructor <;> linarith

end Erdos3

end

section

namespace Erdos3.ScalarCubeLocalizationData

variable {I : Type*} [Fintype I] [DecidableEq I] (d : ScalarCubeLocalizationData I)

noncomputable def integerOffset (k : Option I → Fin d.cellCount) : Option I → ℝ :=
  fun i => (d.residue i).val + (d.modulus i : ℝ) * ((d.cellLength : ℝ) * (k i).val - d.length)

theorem point_scale (z : IntegerScalarCubeBox I d.length) (i : Option I) :
    (d.length : ℝ) * d.point z i = (z i : ℝ) := by
  have hL : (d.length : ℝ) ≠ 0 := by exact_mod_cast d.length_pos.ne'
  change (d.length : ℝ) * ((z i : ℝ) / d.length) = _
  exact mul_div_cancel₀ _ hL

theorem cell_scale (k : Option I → Fin d.cellCount) (t : Option I → Fin d.cellLength) :
    (fun i => (d.length : ℝ) * d.cell k t i) =
      fun i => d.integerOffset k i + (d.modulus i : ℝ) * (t i).val := by
  have hL : (d.length : ℝ) ≠ 0 := by exact_mod_cast d.length_pos.ne'
  have he := residueCellIntegerPoint_normalized d.length d.cellLength d.cellCount d.modulus d.residue k t
  funext i
  have hi := congrFun he i
  change (residueCellIntegerPoint d.length d.cellLength d.cellCount d.modulus d.residue k t i : ℝ) /
    d.length = d.cell k t i at hi
  calc
    _ = (residueCellIntegerPoint d.length d.cellLength d.cellCount d.modulus d.residue k t i : ℝ) := by
      rw [← hi]
      exact mul_div_cancel₀ _ hL
    _ = _ := by
      simp only [residueCellIntegerPoint, scalarResidueGridPoint, integerOffset,
        Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring

end Erdos3.ScalarCubeLocalizationData

end

section

namespace Erdos3

open scoped BigOperators

theorem scalarCubeFamily_localize {n : ℕ} (I : Fin n → Type*)
    [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (d : ∀ j, ScalarCubeLocalizationData (I j)) (τ : Fin (n + 1) → ℝ)
    (hτ : ∀ j : Fin n, 0 < τ j.succ) (herror : ∀ j, (d j).error (τ j.succ) ≤ τ j.castSucc)
    (F : (∀ j, Option (I j) → ℝ) → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1)
    (hbias : τ 0 ≤ ‖(FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
      (fun z => F (fun j => (d j).point (z j)))‖) :
    ∃ k : ∀ j, Option (I j) → Fin (d j).cellCount,
      (∀ j (t : Option (I j) → Fin (d j).cellLength), (d j).cell (k j) t ∈ scalarCubeDomain (I j)) ∧
      τ (Fin.last n) ≤ ‖𝔼 t : ∀ j, Option (I j) → Fin (d j).cellLength,
        F (fun j => (d j).cell (k j) (t j))‖ := by
  let : ∀ j, Nonempty (Option (I j) → Fin (d j).cellLength) :=
    fun j => ⟨fun _ => ⟨0, (d j).cellLength_pos⟩⟩
  exact exists_finite_family_localized_cells n
    (fun j => IntegerScalarCubeBox (I j) (d j).length) (fun j => Option (I j) → ℝ)
    (fun j => Option (I j) → Fin (d j).cellCount) (fun j => Option (I j) → Fin (d j).cellLength)
    (fun j => (d j).source) (fun j => (d j).point) (fun j => (d j).cell)
    (fun j k => ∀ t, (d j).cell k t ∈ scalarCubeDomain (I j)) τ
    (fun j H hH h => (d j).localize (hτ j) (herror j) H hH h) F hF hbias

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

namespace ScalarCubeLocalizationData

variable {I : Type*} [Fintype I] [DecidableEq I] (d : ScalarCubeLocalizationData I)

noncomputable def lengthLoss : ℝ := 2 * d.modulusBound / d.mesh

theorem lengthLoss_pos : 0 < d.lengthLoss := by
  have hM : 0 < d.modulusBound := (d.modulus_pos none).trans_le (d.modulus_le none)
  exact div_pos (by positivity) d.mesh_pos

theorem length_le_lengthLoss_mul_cellLength :
    (d.length : ℝ) ≤ d.lengthLoss * d.cellLength := by
  have hM : (0 : ℝ) < d.modulusBound := by
    exact_mod_cast (d.modulus_pos none).trans_le (d.modulus_le none)
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d.modulusBound)).mp d.cellLength_lower
  unfold lengthLoss
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ d.mesh_pos).mpr
  nlinarith

end ScalarCubeLocalizationData

theorem reciprocal_product_le_of_lengths {J : Type*} [Fintype J]
    (a b c : J → ℝ) (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hlen : ∀ j, a j ≤ c j * b j) {Q : ℝ} (hQ : 0 ≤ Q) :
    Q / (∏ j, b j) ≤ Q * (∏ j, c j) / (∏ j, a j) := by
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => (ha j).le) (fun j _ => hlen j)
  rw [Finset.prod_mul_distrib] at hprod
  apply (div_le_div_iff₀ (Finset.prod_pos (fun j _ => hb j)) (Finset.prod_pos (fun j _ => ha j))).mpr
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hQ

theorem scalarCubeCell_inverse_product {J : Type*} [Fintype J]
    (I : J → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (d : ∀ j, ScalarCubeLocalizationData (I j)) {Q : ℝ} (hQ : 0 ≤ Q) :
    Q / (∏ j, ((d j).cellLength : ℝ)) ≤
      Q * (∏ j, (d j).lengthLoss) / (∏ j, ((d j).length : ℝ)) := by
  apply reciprocal_product_le_of_lengths _ _ _ _ _ (fun j => (d j).length_le_lengthLoss_mul_cellLength) hQ
  · intro j
    exact_mod_cast (d j).length_pos
  · intro j
    exact_mod_cast (d j).cellLength_pos

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

noncomputable def normalizedScalarCubeSourceOfMeanLower (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) (B T η : ℝ≥0) (hB : 0 < B) (hη : 0 < η)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith T w)
    (hZ : (η : ℝ) ≤ (scalarCubeResidueWeights I L M hL m res hm hmM hsize).mean
      (fun z => w (fun i => (z i : ℝ) / L))) : NormalizedScalarCubeSource I := by
  let p := scalarCubeResidueWeights I L M hL m res hm hmM hsize
  let Z := p.mean (fun z => w (fun i => (z i : ℝ) / L))
  have hZ0 : 0 < Z := (show (0 : ℝ) < η from hη).trans_le hZ
  exact {
    length := L, modulusBound := M, length_pos := hL
    modulus := m, residue := res, modulus_pos := hm, modulus_le := hmM, size := hsize
    weight := fun x => w x / Z, weightBound := B / η, weightLipschitz := T / η
    weightBound_pos := div_pos hB hη
    weight_range := weight_div_range_of_lower w hη hZ hw
    weight_lipschitz := weight_div_lipschitz_of_lower w hη hZ hLip
    normalized := finite_mean_div_self p _ hZ0.ne' }

end Erdos3

end

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def normalizedScalarCubeSourceOfWeight (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) (B K : ℝ≥0) (hB : 0 < B)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith K w)
    (hZ : 1 / 2 ≤ (scalarCubeResidueWeights I L M hL m res hm hmM hsize).mean
      (fun z => w (fun i => (z i : ℝ) / L))) : NormalizedScalarCubeSource I := by
  let p := scalarCubeResidueWeights I L M hL m res hm hmM hsize
  let Z := p.mean (fun z => w (fun i => (z i : ℝ) / L))
  have hZ0 : 0 < Z := by dsimp only [Z, p]; linarith
  exact {
    length := L, modulusBound := M, length_pos := hL
    modulus := m, residue := res, modulus_pos := hm, modulus_le := hmM, size := hsize
    weight := fun x => w x / Z, weightBound := 2 * B, weightLipschitz := 2 * K
    weightBound_pos := mul_pos (by norm_num) hB
    weight_range := fun x => by
      simpa only [NNReal.coe_mul, NNReal.coe_ofNat] using normalized_weight_range w hw hZ x
    weight_lipschitz := normalized_weight_lipschitz w hLip hZ
    normalized := finite_mean_div_self p _ hZ0.ne' }

noncomputable def normalizedScalarCubeSourceOfContinuousWeight (I : Type*) [Fintype I] [DecidableEq I]
    (L M : ℕ) (hL : 0 < L) (m : Option I → ℕ) (res : ∀ i, ZMod (m i))
    (hm : ∀ i, 0 < m i) (hmM : ∀ i, m i ≤ M) (hsize : (Fintype.card I + 1) * M ≤ L)
    (w : (Option I → ℝ) → ℝ) (B K : ℝ≥0) (hB : 0 < B)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ B) (hLip : LipschitzWith K w)
    (hmass : ∫ x, w x ∂scalarCubeMeasure I = 1)
    (hlarge : 2 * scalarCubeGridBoundaryConstant I * M / volume.real (scalarCubeDomain I) ≤ L)
    (htest : 2 * M * scalarCubeRiemannAllowance I B K ≤ L) : NormalizedScalarCubeSource I :=
  normalizedScalarCubeSourceOfWeight I L M hL m res hm hmM hsize w B K hB hw hLip
    (scalarCube_weight_normalizer_bounds I L M hL m res hm hmM hsize w hw hLip hmass hlarge htest).1

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

noncomputable def coefficientResidueSet (L m : ℕ) (r : ZMod m) : Finset ℤ :=
  (Finset.Ico 0 (L : ℤ)).filter (fun z => (z : ZMod m) = r)

noncomputable def emptyScalarCubeResidueEquiv (L : ℕ) (m : Option Empty → ℕ)
    (r : ∀ i, ZMod (m i)) :
    ↥((integerScalarCubeSet Empty L) ∩ scalarCubeResidueSet Empty L m r) ≃
      ↥(coefficientResidueSet L (m none) (r none)) where
  toFun x := by
    have hx := Finset.mem_inter.mp x.property
    have h0 := ((mem_integerScalarCubeSet L x.val).mp hx.1) ∅
    simp only [integerScalarCubeValue, Finset.sum_empty, add_zero] at h0
    exact ⟨x.val none, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr h0,
      (mem_scalarCubeResidueSet L m r x.val).mp hx.2 none⟩⟩
  invFun z := by
    have hz := Finset.mem_filter.mp z.property
    have hb := Finset.mem_Ico.mp hz.1
    let x : IntegerScalarCubeBox Empty L := fun _ =>
      ⟨z.val, Finset.mem_Ico.mpr ⟨by omega, hb.2⟩⟩
    refine ⟨x, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · apply (mem_integerScalarCubeSet L x).mpr
      intro t
      have ht : t = ∅ := Subsingleton.elim _ _
      simpa only [ht, integerScalarCubeValue, Finset.sum_empty, add_zero] using hb
    · apply (mem_scalarCubeResidueSet L m r x).mpr
      intro i
      cases i with
      | none => exact hz.2
      | some a => exact a.elim
  left_inv x := by
    apply Subtype.ext
    funext i
    apply Subtype.ext
    cases i with
    | none => rfl
    | some a => exact a.elim
  right_inv z := by apply Subtype.ext; rfl

namespace NormalizedScalarCubeSource

abbrev CoefficientDomain (s : NormalizedScalarCubeSource Empty) :=
  ↥(coefficientResidueSet s.length (s.modulus none) (s.residue none))

theorem baseLaw_coefficient_mean (s : NormalizedScalarCubeSource Empty) (f : ℤ → ℝ) :
    s.baseLaw.mean (fun x => f (x none : ℤ)) = 𝔼 z : s.CoefficientDomain, f z := by
  unfold baseLaw
  rw [scalarCubeResidueWeights_mean]
  exact Fintype.expect_equiv (emptyScalarCubeResidueEquiv s.length s.modulus s.residue) _ _ (fun _ => rfl)

theorem weight_empty_coordinate (s : NormalizedScalarCubeSource Empty)
    (x : IntegerScalarCubeBox Empty s.length) :
    s.weight (fun i => (x i : ℝ) / s.length) = s.weight (fun _ => (x none : ℝ) / s.length) := by
  congr 1
  funext i
  cases i with
  | none => rfl
  | some a => exact a.elim

noncomputable def coefficientDensity (s : NormalizedScalarCubeSource Empty) (z : s.CoefficientDomain) : ℝ :=
  s.weight (fun _ => (z.val : ℝ) / s.length)

theorem coefficientDensity_nonneg (s : NormalizedScalarCubeSource Empty) (z : s.CoefficientDomain) :
    0 ≤ s.coefficientDensity z := (s.weight_range _).1

theorem coefficientDensity_mean_one (s : NormalizedScalarCubeSource Empty) :
    (𝔼 z : s.CoefficientDomain, s.coefficientDensity z) = 1 := by
  have he := s.baseLaw_coefficient_mean (fun z => s.weight (fun _ => (z : ℝ) / s.length))
  have hn : s.baseLaw.mean (fun x => s.weight (fun _ => (x none : ℝ) / s.length)) = 1 := by
    have h := s.normalized
    simpa only [s.weight_empty_coordinate, baseLaw] using h
  exact he.symm.trans hn

noncomputable def coefficientWeights (s : NormalizedScalarCubeSource Empty) :
    FiniteProbabilityWeights s.CoefficientDomain :=
  FiniteProbabilityWeights.ofDensity s.coefficientDensity s.coefficientDensity_nonneg s.coefficientDensity_mean_one

theorem source_coefficient_mean (s : NormalizedScalarCubeSource Empty) (f : ℤ → ℝ) :
    s.source.mean (fun x => f (x none : ℤ)) = (s.coefficientWeights).mean (fun z => f z) := by
  apply (FiniteProbabilityWeights.reweight_mean s.baseLaw
    (fun z => s.weight (fun i => (z i : ℝ) / s.length))
    (fun z => (s.weight_range (fun i => (z i : ℝ) / s.length)).1) s.normalized
    (fun x => f (x none : ℤ))).trans
  rw [coefficientWeights, FiniteProbabilityWeights.ofDensity_mean]
  simp only [s.weight_empty_coordinate, coefficientDensity]
  exact s.baseLaw_coefficient_mean (fun z => s.weight (fun _ => (z : ℝ) / s.length) * f z)

theorem source_coefficient_complexMean (s : NormalizedScalarCubeSource Empty) (f : ℤ → ℂ) :
    s.source.complexMean (fun x => f (x none : ℤ)) = (s.coefficientWeights).complexMean (fun z => f z) := by
  apply Complex.ext
  · rw [FiniteProbabilityWeights.complexMean_re, FiniteProbabilityWeights.complexMean_re]
    exact s.source_coefficient_mean (fun z => (f z).re)
  · rw [FiniteProbabilityWeights.complexMean_im, FiniteProbabilityWeights.complexMean_im]
    exact s.source_coefficient_mean (fun z => (f z).im)

end NormalizedScalarCubeSource

end Erdos3

end

section

namespace Erdos3

structure FiniteCoefficientSlice where
  length : ℕ
  offset : ℤ
  stride : ℤ
  modulus : ℕ
  residue : ZMod modulus

namespace FiniteCoefficientSlice

abbrev Domain (s : FiniteCoefficientSlice) :=
  ↥(coefficientResidueSet s.length s.modulus s.residue)

def value (s : FiniteCoefficientSlice) (x : s.Domain) : ℤ := s.offset + s.stride * x.val

def radius (s : FiniteCoefficientSlice) : ℕ := s.offset.natAbs + s.stride.natAbs * s.length

theorem value_abs_le (s : FiniteCoefficientSlice) (x : s.Domain) : |s.value x| ≤ (s.radius : ℤ) := by
  have hx := Finset.mem_Ico.mp (Finset.mem_filter.mp x.property).1
  have habs : |x.val| ≤ (s.length : ℤ) := by
    rw [abs_of_nonneg hx.1]
    exact hx.2.le
  unfold value radius
  simp only [Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left habs (abs_nonneg _)))

end FiniteCoefficientSlice

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical

def coefficientSliceEmbedding (s : FiniteCoefficientSlice) (P : Set ℤ) (hstride : s.stride ≠ 0)
    (hP : ∀ x : s.Domain, s.value x ∈ P) : s.Domain ↪ P where
  toFun x := ⟨s.value x, hP x⟩
  inj' := by
    intro x y h
    apply Subtype.ext
    have he := congrArg Subtype.val h
    change s.offset + s.stride * x.val = s.offset + s.stride * y.val at he
    exact mul_left_cancel₀ hstride (add_left_cancel he)

noncomputable def coefficientSliceEvent (s : FiniteCoefficientSlice) (P : Set ℤ) [Fintype P] : Finset P :=
  Finset.univ.filter (fun x => ∃ z : ℤ, 0 ≤ z ∧ z < s.length ∧ (z : ZMod s.modulus) = s.residue ∧
    s.offset + s.stride * z = x.val)

theorem coefficientSliceEmbedding_range (s : FiniteCoefficientSlice) (P : Set ℤ) [Fintype P]
    (hstride : s.stride ≠ 0) (hP : ∀ x : s.Domain, s.value x ∈ P) :
    finiteEmbeddingRange (coefficientSliceEmbedding s P hstride hP) = coefficientSliceEvent s P := by
  apply Finset.ext
  intro x
  constructor
  · intro hx
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hx
    subst x
    have hs := Finset.mem_filter.mp y.property
    have hi := Finset.mem_Ico.mp hs.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.val, hi.1, hi.2, hs.2, rfl⟩
  · intro hx
    obtain ⟨z, hz0, hzL, hzr, hzx⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_map.mpr ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hz0, hzL⟩, hzr⟩⟩,
      Finset.mem_univ _, ?_⟩
    exact Subtype.ext hzx

noncomputable def conditionCoefficientSlice (s : FiniteCoefficientSlice) (P : Set ℤ) [Fintype P]
    (hstride : s.stride ≠ 0) (hP : ∀ x : s.Domain, s.value x ∈ P)
    (w : ℤ → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x : s.Domain, w (s.value x)) :
    FiniteProbabilityWeights P :=
  FiniteProbabilityWeights.conditionAlongEmbedding (fun x => w x.val) (fun x => hw x.val)
    (coefficientSliceEmbedding s P hstride hP) hmass

theorem conditionCoefficientSlice_complexMean (s : FiniteCoefficientSlice) (P : Set ℤ) [Fintype P]
    (hstride : s.stride ≠ 0) (hP : ∀ x : s.Domain, s.value x ∈ P)
    (w : ℤ → ℝ) (hw : ∀ x, 0 ≤ w x) (hmass : 0 < ∑ x : s.Domain, w (s.value x)) (f : ℤ → ℂ) :
    (conditionCoefficientSlice s P hstride hP w hw hmass).complexMean (fun x => f x.val) =
      (FiniteProbabilityWeights.ofPositiveWeights (fun x : s.Domain => w (s.value x))
        (fun x => hw (s.value x)) hmass).complexMean (fun x => f (s.value x)) :=
  FiniteProbabilityWeights.conditionAlongEmbedding_complexMean _ _
    (coefficientSliceEmbedding s P hstride hP) hmass _

theorem uniform_condition_coefficientSlice_mean (s : FiniteCoefficientSlice) (P : Set ℤ) [Fintype P]
    [Nonempty P] (hstride : s.stride ≠ 0) (hP : ∀ x : s.Domain, s.value x ∈ P)
    (hmass : 0 < (FiniteProbabilityWeights.uniform P).mass
      (finiteEmbeddingRange (coefficientSliceEmbedding s P hstride hP))) (f : ℤ → ℝ) :
    ((FiniteProbabilityWeights.uniform P).condition
      (finiteEmbeddingRange (coefficientSliceEmbedding s P hstride hP)) hmass).mean (fun x => f x.val) =
        𝔼 x : s.Domain, f (s.value x) := by
  refine (FiniteProbabilityWeights.uniform_condition_embedding_mean
    (coefficientSliceEmbedding s P hstride hP) hmass (fun x : P => f x.val)).trans ?_
  apply Finset.expect_congr
  · apply Finset.ext
    intro x
    exact ⟨fun _ => Finset.mem_univ x, fun _ => Finset.mem_univ x⟩
  · intro x _
    rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ResidueCutoffLengthBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

noncomputable def scalarCubeCutoffDerivativeNumerator (I : Type*) [Fintype I]
    (A : ℝ≥0) : ℝ :=
  (2 * 2 ^ Fintype.card I : ℕ) * ((A : ℝ) * ((Fintype.card I : ℝ) + 1))

theorem scalarCubeCutoffLipschitzConstant_eq (I : Type*) [Fintype I] (A r : ℝ≥0) :
    (scalarCubeCutoffLipschitzConstant I A r : ℝ) =
      scalarCubeCutoffDerivativeNumerator I A / r := by
  simp only [scalarCubeCutoffLipschitzConstant, scalarCubeCutoffDerivativeNumerator,
    NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one]
  ring

theorem scalarCubeResidueCutoffBudget_le_inverse_radius (I : Type*)
    [Fintype I] [DecidableEq I] (A : ℝ≥0) {r : ℝ≥0} (hr : 0 < r) (hr1 : r ≤ 1)
    (L M : ℕ) :
    scalarCubeResidueCutoffBudget I A r L M ≤ scalarCubeBoundaryConstant I * r +
      (2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) +
        scalarCubeCutoffDerivativeNumerator I A) * M / (r * L) := by
  have hD : 0 ≤ 2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) :=
    div_nonneg (by positivity [scalarCubeGridBoundaryConstant_pos I])
      (scalarCubeDomain_volumeReal_pos I).le
  have hr' : (0 : ℝ) < r := hr
  have hr1' : (r : ℝ) ≤ 1 := hr1
  have hscale : 2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) ≤
      (2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I)) / r := by
    exact (le_div_iff₀ hr').mpr (mul_le_of_le_one_right hD hr1')
  unfold scalarCubeResidueCutoffBudget
  rw [scalarCubeCutoffLipschitzConstant_eq]
  apply add_le_add le_rfl
  calc
    _ ≤ ((2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I)) / r +
        scalarCubeCutoffDerivativeNumerator I A / r) * ((M : ℝ) / L) :=
      mul_le_mul_of_nonneg_right (add_le_add hscale le_rfl) (by positivity)
    _ = _ := by ring

theorem scalarCubeResidueCutoffBudget_le_of_length (I : Type*)
    [Fintype I] [DecidableEq I] (A : ℝ≥0) {r : ℝ≥0} (hr : 0 < r) (hr1 : r ≤ 1)
    {L M : ℕ} (hL : 0 < L) {η : ℝ} (hη : 0 < η)
    (hradius : scalarCubeBoundaryConstant I * r ≤ η / 2)
    (hlength : 2 *
      (2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) +
        scalarCubeCutoffDerivativeNumerator I A) * M / (r * η) ≤ L) :
    scalarCubeResidueCutoffBudget I A r L M ≤ η := by
  have hr' : (0 : ℝ) < r := hr
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h := (div_le_iff₀ (mul_pos hr' hη)).mp hlength
  have hmesh :
      (2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) +
        scalarCubeCutoffDerivativeNumerator I A) * M / (r * L) ≤ η / 2 := by
    apply (div_le_iff₀ (mul_pos hr' hL')).mpr
    nlinarith
  exact (scalarCubeResidueCutoffBudget_le_inverse_radius I A hr hr1 L M).trans
    (by linarith)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.CoefficientModeDiagonalPolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

noncomputable def factorialContractedRow {K J : Type*} [Fintype K] {h : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin h → K → ℤ) : J → ℤ :=
  fun j => (h.factorial : ℤ) * integerContractedRow frequency (∏ i, rowPolynomial (a i)) j

theorem factorialContractedRow_eval {I K J : Type*} [Fintype K] [Fintype J] {h : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin h → K → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (w : I → ℝ) :
    MvPolynomial.eval w (integerRowPolynomial (factorialContractedRow frequency a) p) =
      (h.factorial : ℝ) * ∑ j,
        (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * eval w p j := by
  simp [integerRowPolynomial_eval, factorialContractedRow, Finset.mul_sum, mul_assoc]

theorem coefficientMode_diagonal_polynomial {I K J : Type*} [Fintype K] [Fintype J] {h : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin h → K → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : Homogeneous h p) (w : I → ℝ) :
    MvPolynomial.eval w (integerRowPolynomial (factorialContractedRow frequency a) p) =
      polynomialTopSymbol h (coefficientModePolynomial
        (coefficientFunctional (fun d j => (frequency d j : ℝ))) p)
        (fun i z => (a i z.1 : ℝ) * w z.2) := by
  rw [factorialContractedRow_eval]
  exact (coefficientModePolynomial_top_integer_row frequency p hp a w).symm

theorem factorialContractedRow_bound {K J : Type*} [Fintype K] {h : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin h → K → ℤ) {B : ℝ}
    (hb : ∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ)| ≤ B) :
    ∀ j, |(factorialContractedRow frequency a j : ℝ)| ≤ (h.factorial : ℝ) * B := by
  intro j
  simpa only [factorialContractedRow, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg h.factorial : (0 : ℝ) ≤ _)] using
    mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg h.factorial : (0 : ℝ) ≤ _)

theorem factorialContractedRow_nonzero {K J : Type*} [Fintype K] [Fintype J] {h : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin h → K → ℤ) (w : J → ℝ)
    (hw : (∑ j, (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w j) ≠ 0) :
    (∑ j, (factorialContractedRow frequency a j : ℝ) * w j) ≠ 0 := by
  have he : (∑ j, (factorialContractedRow frequency a j : ℝ) * w j) =
      (h.factorial : ℝ) * ∑ j,
        (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w j := by
    simp [factorialContractedRow, Finset.mul_sum, mul_assoc]
  rw [he]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)) hw

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ScalarCubePrimitiveBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

structure ScalarCubePrimitiveBudget {I : Type*} [Fintype I] [DecidableEq I]
    (s : NormalizedScalarCubeSource I) (A : ℝ≥0) (U : ℝ) : Prop where
  one_le : 1 ≤ U
  dimension_le : (Fintype.card I : ℝ) + 1 ≤ U
  modulus_le : (s.modulusBound : ℝ) ≤ U
  weight_le : (s.weightBound : ℝ) ≤ U
  weightLipschitz_le : (s.weightLipschitz : ℝ) ≤ U
  boundary_le : scalarCubeBoundaryConstant I ≤ U
  grid_le : 2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) ≤ U
  derivative_le : scalarCubeCutoffDerivativeNumerator I A ≤ U
  density_le : paddedResidueDensityCap I s.modulusBound ≤ U

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientModeRationalDecomposition
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators Classical

theorem coefficientMode_integer_row_decomposition {I K J : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype J] {n : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin (n + 1) → K → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : Homogeneous (n + 1) p)
    (N s : I → ℕ) (hs : ∀ k, 0 < s k) {ζ : ℝ} (hζ : 0 < ζ)
    (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((s k : ℝ) * (N k : ℝ)))
    (hbias : ζ ≤ ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      𝔼 y : Fin (n + 1) → ∀ k, Fin (N k),
        character ((polynomialTopSymbol (n + 1) (coefficientModePolynomial
          (coefficientFunctional (fun d j => (frequency d j : ℝ))) p)
          (fun i z => (a i z.1 : ℝ) *
            ((s z.2 : ℝ) * ((x i z.2).val : ℝ) - (s z.2 : ℝ) * ((y i z.2).val : ℝ))) : ℝ) :
              CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ ∏ j : Fin (n + 1) → I, (multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ)) ∧
      ∃ E : MvPolynomial I ℝ, ∃ Q : MvPolynomial I ℤ,
        integerRowPolynomial (factorialContractedRow frequency a) p =
          E + MvPolynomial.C (1 / (D : ℝ)) * MvPolynomial.map (Int.castRingHom ℝ) Q ∧
        ∀ α, |E.coeff α| ≤ (Fintype.card I : ℝ) ^ (n + 1) *
          (A ^ (n + 1) * multiaffineBiasBudget n ζ) / monomialScale H α := by
  let P := coefficientModePolynomial (coefficientFunctional (fun d j => (frequency d j : ℝ))) p
  let F := rowTopSymbolMultilinear (n + 1) P (coefficientModePolynomial_degree _ p hp)
    (fun i k => (a i k : ℝ))
  have hdiag (w : I → ℝ) :
      MvPolynomial.eval w (integerRowPolynomial (factorialContractedRow frequency a) p) =
        F (fun _ => w) := by
    simpa only [F, P, rowTopSymbolMultilinear_apply] using
      coefficientMode_diagonal_polynomial frequency a p hp w
  apply paired_multilinear_polynomial_approximation F
    (integerRowPolynomial (factorialContractedRow frequency a) p) hdiag N s hs hζ hN H hH hA hscale
  simpa only [F, P, rowTopSymbolMultilinear_apply] using hbias

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientFamilyLocalization
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem coefficientCubeFamily_localize {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : ScalarCubeLocalizationData Empty) (d : Fin n → ScalarCubeLocalizationData I)
    (τ : Fin (n + 2) → ℝ) (hτ : ∀ j : Fin (n + 1), 0 < τ j.succ)
    (hc : c.error (τ 1) ≤ τ 0)
    (hd : ∀ j : Fin n, (d j).error (τ j.succ.succ) ≤ τ j.castSucc.succ)
    (F : (Option Empty → ℝ) → (Fin n → Option I → ℝ) → ℂ)
    (hF : ∀ x y, ‖F x y‖ ≤ 1)
    (hbias : τ 0 ≤ ‖c.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
        (fun x => F (c.point z) (fun j => (d j).point (x j))))‖) :
    ∃ a : Option Empty → Fin c.cellCount, ∃ k : ∀ j, Option I → Fin (d j).cellCount,
      (∀ t : Option Empty → Fin c.cellLength, c.cell a t ∈ scalarCubeDomain Empty) ∧
      (∀ j (t : Option I → Fin (d j).cellLength), (d j).cell (k j) t ∈ scalarCubeDomain I) ∧
      τ (Fin.last (n + 1)) ≤
        ‖𝔼 t : Option Empty → Fin c.cellLength, 𝔼 u : ∀ j, Option I → Fin (d j).cellLength,
          F (c.cell a t) (fun j => (d j).cell (k j) (u j))‖ := by
  let : Nonempty (Option Empty → Fin c.cellLength) := ⟨fun _ => ⟨0, c.cellLength_pos⟩⟩
  let q := FiniteProbabilityWeights.pi (fun j => (d j).source)
  let H (z : Option Empty → ℝ) := q.complexMean (fun x => F z (fun j => (d j).point (x j)))
  have hH (z) : ‖H z‖ ≤ 1 :=
    (q.norm_complexMean_le_mean_norm _).trans
      ((q.mean_mono (fun x => hF z _)).trans_eq (q.mean_const 1))
  obtain ⟨a, ha, hmiddle⟩ := c.localize (hτ 0) hc H hH hbias
  let G (x : Fin n → Option I → ℝ) := 𝔼 t : Option Empty → Fin c.cellLength, F (c.cell a t) x
  have hG (x) : ‖G x‖ ≤ 1 :=
    (RCLike.norm_expect_le (K := ℂ)).trans
      ((Finset.expect_le_expect (fun t _ => hF _ x)).trans_eq (Fintype.expect_const 1))
  have htail : τ 1 ≤ ‖q.complexMean (fun x => G (fun j => (d j).point (x j)))‖ := by
    rw [q.complexMean_finset_expect]
    exact hmiddle
  obtain ⟨k, hk, hlast⟩ := scalarCubeFamily_localize (fun _ => I) d (fun j => τ j.succ)
    (fun j => hτ j.succ) hd G hG htail
  refine ⟨a, k, ha, hk, ?_⟩
  rw [Finset.expect_comm]
  exact hlast

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.CoefficientLengthProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem coefficient_inverse_product_le {n : ℕ} {a₀ b₀ κ C Q : ℝ}
    (a b : Fin n → ℝ) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hκ : 0 < κ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hlen₀ : a₀ ≤ C * b₀) (hlen : ∀ j, a j ≤ C * b j) (hQ : 0 ≤ Q) :
    Q / ((κ * b₀) * ∏ j, b j) ≤ Q * C ^ (n + 1) / ((κ * a₀) * ∏ j, a j) := by
  have hp := reciprocal_product_le_of_lengths (Fin.cons a₀ a) (Fin.cons b₀ b)
    (fun _ : Fin (n + 1) => C)
    (Fin.cases ha₀ ha) (Fin.cases hb₀ hb) (Fin.cases hlen₀ hlen) hQ
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hp
  calc
    _ = (Q / (b₀ * ∏ j, b j)) / κ := by ring
    _ ≤ (Q * C ^ (n + 1) / (a₀ * ∏ j, a j)) / κ :=
      div_le_div_of_nonneg_right hp hκ.le
    _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AffineCubeCoordinates
noncomputable section
namespace OAI

section

namespace Erdos3

def affineCubeCoordinates {I : Type*} (u : Option I → ℝ) (v : Option I → ℕ)
    (x : Option I → ℝ) : Option I → ℝ := fun i => u i + (v i : ℝ) * x i

def affineIntegerCubeCoordinates {I : Type*} (u : Option I → ℤ) (v : Option I → ℕ)
    (x : Option I → ℤ) : Option I → ℤ := fun i => u i + (v i : ℤ) * x i

theorem affineIntegerCubeCoordinates_cast {I : Type*} (u : Option I → ℤ) (v : Option I → ℕ)
    (x : Option I → ℤ) :
    (fun i => (affineIntegerCubeCoordinates u v x i : ℝ)) =
      affineCubeCoordinates (fun i => (u i : ℝ)) v (fun i => (x i : ℝ)) := by
  funext i
  simp only [affineIntegerCubeCoordinates, affineCubeCoordinates, Int.cast_add, Int.cast_mul, Int.cast_natCast]

theorem ScalarCubeLocalizationData.affine_point_scale {I : Type*} [Fintype I] [DecidableEq I]
    (d : ScalarCubeLocalizationData I) (u : Option I → ℝ) (v : Option I → ℕ)
    (z : IntegerScalarCubeBox I d.length) :
    affineCubeCoordinates u v (fun i => (d.length : ℝ) * d.point z i) =
      affineCubeCoordinates u v (fun i => (z i : ℝ)) := by
  congr 1
  funext i
  exact d.point_scale z i

theorem ScalarCubeLocalizationData.affine_cell_scale {I : Type*} [Fintype I] [DecidableEq I]
    (d : ScalarCubeLocalizationData I) (u : Option I → ℝ) (v : Option I → ℕ)
    (k : Option I → Fin d.cellCount) (t : Option I → Fin d.cellLength) :
    affineCubeCoordinates u v (fun i => (d.length : ℝ) * d.cell k t i) =
      fun i => (u i + (v i : ℝ) * d.integerOffset k i) +
        ((v i * d.modulus i : ℕ) : ℝ) * (t i).val := by
  rw [d.cell_scale]
  funext i
  simp only [affineCubeCoordinates, Nat.cast_mul]
  ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialScalarCubeLength
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped NNReal

namespace NormalizedScalarCubeSource

variable {I : Type*} [Fintype I] [DecidableEq I] (s : NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ε W : ℝ}
    (h : ScalarCubePrimitiveBudget s A U) (hε : 0 < ε) (hε1 : ε ≤ 1) (hW : 1 ≤ W)
    (hlen : localizationLengthBudget U ε W ≤ s.length)

noncomputable def polynomialLocalizationData : ScalarCubeLocalizationData I := by
  have hU0 : 0 < U := by linarith [h.one_le]
  have hδ := localizationMesh_pos h.one_le hε
  have hbase : U ^ 2 ≤ (s.length : ℝ) :=
    (localizationLengthBudget_ge_square h.one_le hε hε1 hW).trans hlen
  have hgrid : 2 * scalarCubeGridBoundaryConstant I * s.modulusBound /
      volume.real (scalarCubeDomain I) ≤ s.length := by
    calc
      _ = (2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I)) * s.modulusBound := by ring
      _ ≤ U * U := mul_le_mul h.grid_le h.modulus_le (Nat.cast_nonneg _) hU0.le
      _ ≤ _ := by nlinarith
  have hδL : 2 * U * W ≤ localizationMesh U ε * s.length := by
    simpa only [localizationMesh_length h.one_le hε] using mul_le_mul_of_nonneg_left hlen hδ.le
  exact {
    length := s.length, modulusBound := s.modulusBound, length_pos := s.length_pos
    modulus := s.modulus, residue := s.residue, modulus_pos := s.modulus_pos
    modulus_le := s.modulus_le, size := s.size
    gridSmall := scalarCubeGrid_small_error_of_length I s.length_pos hgrid
    transitionBound := A, transition_lipschitz := hA
    radius := ⟨localizationRadius U ε, (localizationRadius_pos h.one_le hε).le⟩
    radius_pos := localizationRadius_pos h.one_le hε
    weight := s.weight, weightBound := s.weightBound, weightLipschitz := s.weightLipschitz
    weightBound_pos := s.weightBound_pos, weight_range := s.weight_range
    weight_lipschitz := s.weight_lipschitz, normalized := s.normalized
    mesh := localizationMesh U ε, mesh_pos := hδ
    mesh_le_one := localizationMesh_le_one h.one_le hε hε1
    meshLarge := by
      have hw := le_mul_of_one_le_right hU0.le hW
      nlinarith [h.modulus_le]
    margin := (mul_le_mul_of_nonneg_right h.dimension_le hδ.le).trans_lt
      (localizationMesh_margin h.one_le hε hε1) }

theorem polynomialLocalizationData_source :
    (s.polynomialLocalizationData A hA h hε hε1 hW hlen).source = s.source := rfl

theorem polynomialLocalizationData_cellLength :
    W ≤ ((s.polynomialLocalizationData A hA h hε hε1 hW hlen).cellLength : ℝ) := by
  let d := s.polynomialLocalizationData A hA h hε hε1 hW hlen
  have hM : (0 : ℝ) < s.modulusBound := by
    exact_mod_cast (s.modulus_pos none).trans_le (s.modulus_le none)
  have hδ := localizationMesh_pos h.one_le hε
  have hδL : 2 * U * W ≤ localizationMesh U ε * s.length := by
    simpa only [localizationMesh_length h.one_le hε] using mul_le_mul_of_nonneg_left hlen hδ.le
  apply le_trans _ d.cellLength_lower
  change W ≤ localizationMesh U ε * s.length / (2 * s.modulusBound)
  apply (le_div_iff₀ (by positivity)).mpr
  have hm := mul_le_mul_of_nonneg_right h.modulus_le (by linarith : 0 ≤ W)
  nlinarith

theorem polynomialLocalizationData_error {η : ℝ} (hη : 0 ≤ η) :
    (s.polynomialLocalizationData A hA h hε hε1 hW hlen).error η ≤ ε + U ^ 2 * η := by
  have hM : 0 < s.modulusBound := (s.modulus_pos none).trans_le (s.modulus_le none)
  have hC0 : 0 ≤ paddedResidueDensityCap I s.modulusBound := by
    have hc := scalarCubeResidueDensityCap_pos I s.modulusBound hM
    unfold paddedResidueDensityCap
    positivity
  have hG0 : 0 ≤ 2 * scalarCubeGridBoundaryConstant I / volume.real (scalarCubeDomain I) := by
    have hg := scalarCubeGridBoundaryConstant_pos I
    have hv := scalarCubeDomain_volumeReal_pos I
    positivity
  have hH0 : 0 ≤ scalarCubeCutoffDerivativeNumerator I A := by
    unfold scalarCubeCutoffDerivativeNumerator
    positivity
  have he := polynomial_localization_error h.one_le s.weightBound.coe_nonneg hC0 hG0 hH0
    s.weightLipschitz.coe_nonneg (Nat.cast_nonneg s.modulusBound)
    h.weight_le h.density_le h.grid_le h.derivative_le h.weightLipschitz_le h.modulus_le
    (by exact_mod_cast s.length_pos) hη hε hε1 hW hlen
    (scalarCubeBoundaryConstant_pos I).le h.boundary_le
  let r : ℝ≥0 := ⟨localizationRadius U ε, (localizationRadius_pos h.one_le hε).le⟩
  have hr : (r : ℝ) = localizationRadius U ε := rfl
  have hq : (scalarCubeCutoffLipschitzConstant I A r : ℝ) =
      scalarCubeCutoffDerivativeNumerator I A / localizationRadius U ε :=
    scalarCubeCutoffLipschitzConstant_eq I A r
  change (s.weightBound : ℝ) * scalarCubeResidueCutoffBudget I A r s.length s.modulusBound +
    paddedResidueDensityCap I s.modulusBound *
      (((s.weightLipschitz : ℝ) + s.weightBound * scalarCubeCutoffLipschitzConstant I A r) *
        localizationMesh U ε + s.weightBound * η) ≤ _
  unfold scalarCubeResidueCutoffBudget
  rw [hq, hr]
  simpa only [mul_div_assoc] using he

end NormalizedScalarCubeSource

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

namespace NormalizedScalarCubeSource

theorem polynomialLocalizationData_lengthLoss {I : Type*} [Fintype I] [DecidableEq I]
    (s : NormalizedScalarCubeSource I) (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    {U ε W : ℝ} (h : ScalarCubePrimitiveBudget s A U) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : 1 ≤ W) (hlen : localizationLengthBudget U ε W ≤ s.length) :
    (s.polynomialLocalizationData A hA h hε hε1 hW hlen).lengthLoss ≤
      localizationLengthBudget U ε 1 := by
  change 2 * (s.modulusBound : ℝ) / localizationMesh U ε ≤ _
  calc
    _ ≤ 2 * U / localizationMesh U ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.modulus_le (by norm_num))
        (localizationMesh_pos h.one_le hε).le
    _ = _ := by
      have hU : U ≠ 0 := ne_of_gt (by linarith [h.one_le])
      unfold localizationMesh localizationLengthBudget
      field_simp
      ring

end NormalizedScalarCubeSource

theorem polynomialScalarCube_inverse_product {J : Type*} [Fintype J]
    (I : J → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (s : ∀ j, NormalizedScalarCubeSource (I j))
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ε W : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hW : 1 ≤ W) (hlen : ∀ j, localizationLengthBudget U ε W ≤ (s j).length)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    Q / (∏ j, (((s j).polynomialLocalizationData A hA (h j) hε hε1 hW (hlen j)).cellLength : ℝ)) ≤
      Q * (localizationLengthBudget U ε 1) ^ Fintype.card J / ∏ j, ((s j).length : ℝ) := by
  let d j := (s j).polynomialLocalizationData A hA (h j) hε hε1 hW (hlen j)
  have hp : (∏ j, (d j).lengthLoss) ≤ (localizationLengthBudget U ε 1) ^ Fintype.card J := by
    calc
      _ ≤ ∏ _j : J, localizationLengthBudget U ε 1 :=
        Finset.prod_le_prod₀ (fun j _ => (d j).lengthLoss_pos.le)
          (fun j _ => (s j).polynomialLocalizationData_lengthLoss A hA (h j) hε hε1 hW (hlen j))
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ]
  exact (scalarCubeCell_inverse_product I d hQ).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hQ) (by positivity))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.CoefficientModeRankContradiction
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators Classical

theorem coefficientMode_paired_bias_lt_of_rank {I K J : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype J] {n : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin (n + 1) → K → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : Homogeneous (n + 1) p)
    (W : Submodule ℝ (J → ℝ)) (N s : I → ℕ) (hs : ∀ k, 0 < s k)
    {ζ R B : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((s k : ℝ) * (N k : ℝ)))
    (hrank : HasLayerSamplingRank (n + 1) H R W p)
    (hrow : ∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ)| ≤ B)
    (hrowBudget : ((n + 1).factorial : ℝ) * B ≤ R)
    (hnonzero : ∃ w : W,
      (∑ j, (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w.val j) ≠ 0)
    (hdenom : (∏ j : Fin (n + 1) → I,
      (multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ))) ≤ R)
    (hcoeff : (Fintype.card I : ℝ) ^ (n + 1) * (A ^ (n + 1) * multiaffineBiasBudget n ζ) ≤ R) :
    ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      𝔼 y : Fin (n + 1) → ∀ k, Fin (N k),
        character ((polynomialTopSymbol (n + 1) (coefficientModePolynomial
          (coefficientFunctional (fun d j => (frequency d j : ℝ))) p)
          (fun i z => (a i z.1 : ℝ) *
            ((s z.2 : ℝ) * ((x i z.2).val : ℝ) - (s z.2 : ℝ) * ((y i z.2).val : ℝ))) : ℝ) :
              CircleFourier.Circle)‖ < ζ := by
  by_contra hn
  obtain ⟨D, hD, hDb, E, Q, heq, he⟩ := coefficientMode_integer_row_decomposition
    frequency a p hp N s hs hζ hN H hH hA hscale (le_of_not_gt hn)
  have ha (j : J) : |(factorialContractedRow frequency a j : ℝ)| ≤ R :=
    (factorialContractedRow_bound frequency a hrow j).trans hrowBudget
  obtain ⟨w, hw⟩ := hnonzero
  apply hrank.not_approximation hp (factorialContractedRow frequency a) ha
    ⟨w, factorialContractedRow_nonzero frequency a w.val hw⟩
  apply polynomialRationalApproximation_of_decomposition _ R _ E Q D hD
    (hDb.trans hdenom) heq
  intro α
  exact (he α).trans (div_le_div_of_nonneg_right hcoeff (monomialScale_pos _ hH α).le)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.PolynomialWeightedCubeMajorArc
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical
open CircleFourier

theorem booleanBlockPhase_bounded_stride_major_arc {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (N : Fin (n+1) → ℕ) (s : Fin (n+1) → Option α → ℕ)
    (u : Fin (n+1) → Option α → ℝ) (ξ : Finset α → ℝ)
    (J : Finset (Finset α)) (hJ : ∀ S ∈ J, S.card ≤ n+1)
    (hs : ∀ g r, 0 < s g r) {R : ℝ} (hR : ∀ g r, (s g r : ℝ) ≤ R)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ g, multiaffineBiasBudget n ζ ≤ N g)
    (hbias : ζ ≤ ‖𝔼 x : ∀ g, Option α → Fin (N g),
      character ((booleanBlockPhase ξ (fun g r => u g r+(s g r : ℝ)*((x g r).val : ℝ)) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ (multiaffineBiasBudget n ζ*R^(n+1))^J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S-(a S : ℝ)/D| ≤
        multiaffineBiasBudget n ζ / ∏ g, (N g : ℝ) := by
  have h := exists_common_rational_approximations (fun S : J => ξ S)
    (fun S => booleanBlockPhase_bounded_stride_entry N s u ξ S (hJ S S.property) hs hR hζ hN hbias)
  simpa only [Fintype.card_coe] using h

theorem moderateBooleanBlock_bounded_stride_major_arc {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (N : Fin n → ℕ) (s : Fin n → Option α → ℕ) (M k : ℕ)
    (u : Fin n → Option α → ℝ) (w : ℝ) (ξ : Finset α → ℝ)
    (J : Finset (Finset α)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hs : ∀ g r, 0 < s g r) (hk : 0 < k) {R : ℝ} (hR : ∀ g r, (s g r : ℝ) ≤ R)
    {ζ : ℝ} (hζ : 0 < ζ) (hN : ∀ g, multiaffineBiasBudget n ζ ≤ N g)
    (hM : multiaffineBiasBudget n ζ ≤ M)
    (hbias : ζ ≤ ‖𝔼 c : Fin M, 𝔼 x : ∀ g, Option α → Fin (N g),
      character (((w+(k : ℝ)*(c.val : ℝ))*
        booleanBlockPhase ξ (fun g r => u g r+(s g r : ℝ)*((x g r).val : ℝ)) : ℝ) :
        CircleFourier.Circle)‖) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ (multiaffineBiasBudget n ζ*((k : ℝ)*R^n))^J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S-(a S : ℝ)/D| ≤
        multiaffineBiasBudget n ζ / (((k : ℝ)*M)*∏ g, (N g : ℝ)) := by
  have h := exists_common_rational_approximations (fun S : J => ξ S)
    (fun S => moderateBooleanBlock_bounded_stride_entry N s M k u w ξ S (hJ S S.property)
      hs hk hR hζ hN hM hbias)
  simpa only [Fintype.card_coe] using h

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem weightedCubeBlock_major_arc {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (d : Fin (n + 1) → ScalarCubeLocalizationData I) (τ : Fin (n + 2) → ℝ)
    (hτ : ∀ j : Fin (n + 1), 0 < τ j.succ)
    (herror : ∀ j, (d j).error (τ j.succ) ≤ τ j.castSucc)
    (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    {R : ℝ} (hR : ∀ j i, ((d j).modulus i : ℝ) ≤ R)
    (hN : ∀ j, multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ (d j).cellLength)
    (hbias : τ 0 ≤ ‖(FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
      (fun z => character ((booleanBlockPhase ξ (fun j i => (z j i : ℝ)) : ℝ) : CircleFourier.Circle))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ (multiaffineBiasBudget n (τ (Fin.last (n + 1))) * R ^ (n + 1)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        multiaffineBiasBudget n (τ (Fin.last (n + 1))) / ∏ j, ((d j).cellLength : ℝ) := by
  let F : (Fin (n + 1) → Option I → ℝ) → ℂ := fun x =>
    character ((booleanBlockPhase ξ (fun j i => ((d j).length : ℝ) * x j i) : ℝ) : CircleFourier.Circle)
  have hF (x) : ‖F x‖ ≤ 1 := le_of_eq (norm_character _)
  have hsourceeq : (fun z : ∀ j, IntegerScalarCubeBox I (d j).length => F (fun j => (d j).point (z j))) =
      (fun z => character ((booleanBlockPhase ξ (fun j i => (z j i : ℝ)) : ℝ) : CircleFourier.Circle)) := by
    funext z
    have hx : (fun j i => ((d j).length : ℝ) * (d j).point (z j) i) =
        (fun j i => (z j i : ℝ)) := by
      funext j i
      exact (d j).point_scale (z j) i
    dsimp only [F]
    rw [hx]
  have hs : τ 0 ≤ ‖(FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
      (fun z => F (fun j => (d j).point (z j)))‖ := by
    rwa [hsourceeq]
  obtain ⟨k, _, hphase⟩ := scalarCubeFamily_localize (fun _ => I) d τ hτ herror F hF hs
  have hcell (t : ∀ j, Option I → Fin (d j).cellLength) :
      F (fun j => (d j).cell (k j) (t j)) =
      character ((booleanBlockPhase ξ (fun j i => (d j).integerOffset (k j) i +
        ((d j).modulus i : ℝ) * (t j i).val) : ℝ) : CircleFourier.Circle) := by
    have hx : (fun j i => ((d j).length : ℝ) * (d j).cell (k j) (t j) i) =
        (fun j i => (d j).integerOffset (k j) i + ((d j).modulus i : ℝ) * (t j i).val) := by
      funext j
      exact (d j).cell_scale (k j) (t j)
    dsimp only [F]
    rw [hx]
  have hm := Finset.expect_congr (s := Finset.univ) rfl (fun t _ => hcell t)
  have hp := hphase.trans_eq (congrArg norm hm)
  exact booleanBlockPhase_bounded_stride_major_arc (fun j => (d j).cellLength)
    (fun j => (d j).modulus) (fun j => (d j).integerOffset (k j)) ξ J hJ
    (fun j => (d j).modulus_pos) hR (hτ (Fin.last n)) hN hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem weightedModerateBlock_major_arc {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : ScalarCubeLocalizationData Empty) (d : Fin n → ScalarCubeLocalizationData I)
    (τ : Fin (n + 2) → ℝ) (hτ : ∀ j : Fin (n + 1), 0 < τ j.succ)
    (hc : c.error (τ 1) ≤ τ 0)
    (hd : ∀ j : Fin n, (d j).error (τ j.succ.succ) ≤ τ j.castSucc.succ)
    (shift : ℝ) (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    {R : ℝ} (hR : ∀ j i, ((d j).modulus i : ℝ) ≤ R)
    (hN : ∀ j, multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ (d j).cellLength)
    (hM : multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ c.cellLength)
    (hbias : τ 0 ≤ ‖c.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
        (fun x => character (((shift + (z none : ℝ)) *
          booleanBlockPhase ξ (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle)))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ (multiaffineBiasBudget n (τ (Fin.last (n + 1))) *
        ((c.modulus none : ℝ) * R ^ n)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        multiaffineBiasBudget n (τ (Fin.last (n + 1))) /
          (((c.modulus none : ℝ) * c.cellLength) * ∏ j, ((d j).cellLength : ℝ)) := by
  let F : (Option Empty → ℝ) → (Fin n → Option I → ℝ) → ℂ := fun z x =>
    character (((shift + (c.length : ℝ) * z none) *
      booleanBlockPhase ξ (fun j i => ((d j).length : ℝ) * x j i) : ℝ) : CircleFourier.Circle)
  have hF (z x) : ‖F z x‖ ≤ 1 := le_of_eq (norm_character _)
  have hsource (z : IntegerScalarCubeBox Empty c.length)
      (x : ∀ j, IntegerScalarCubeBox I (d j).length) : F (c.point z) (fun j => (d j).point (x j)) =
      character (((shift + (z none : ℝ)) *
        booleanBlockPhase ξ (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle) := by
    have hx : (fun j i => ((d j).length : ℝ) * (d j).point (x j) i) =
        (fun j i => (x j i : ℝ)) := by
      funext j i
      exact (d j).point_scale (x j) i
    dsimp only [F]
    rw [c.point_scale, hx]
  have hs : τ 0 ≤ ‖c.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
        (fun x => F (c.point z) (fun j => (d j).point (x j))))‖ := by
    simpa only [hsource] using hbias
  obtain ⟨a, k, _, _, hphase⟩ := coefficientCubeFamily_localize c d τ hτ hc hd F hF hs
  have hcell (t : Option Empty → Fin c.cellLength) (u : ∀ j, Option I → Fin (d j).cellLength) :
      F (c.cell a t) (fun j => (d j).cell (k j) (u j)) =
      character (((shift + c.integerOffset a none + (c.modulus none : ℝ) * (t none).val) *
        booleanBlockPhase ξ (fun j i => (d j).integerOffset (k j) i +
          ((d j).modulus i : ℝ) * (u j i).val) : ℝ) : CircleFourier.Circle) := by
    have hx : (fun j i => ((d j).length : ℝ) * (d j).cell (k j) (u j) i) =
        (fun j i => (d j).integerOffset (k j) i + ((d j).modulus i : ℝ) * (u j i).val) := by
      funext j
      exact (d j).cell_scale (k j) (u j)
    have hz := congrFun (c.cell_scale a t) none
    dsimp only [F]
    rw [hz, hx, ← add_assoc]
  have hm := Finset.expect_congr (s := Finset.univ) rfl
    (fun t _ => Finset.expect_congr (s := Finset.univ) rfl (fun u _ => hcell t u))
  have hp := hphase.trans_eq (congrArg norm hm)
  rw [expect_emptyCubeCoordinate (fun t : Fin c.cellLength =>
    𝔼 u : ∀ j, Option I → Fin (d j).cellLength,
      character (((shift + c.integerOffset a none + (c.modulus none : ℝ) * t.val) *
        booleanBlockPhase ξ (fun j i => (d j).integerOffset (k j) i +
          ((d j).modulus i : ℝ) * (u j i).val) : ℝ) : CircleFourier.Circle))] at hp
  exact moderateBooleanBlock_bounded_stride_major_arc (fun j => (d j).cellLength)
    (fun j => (d j).modulus) c.cellLength (c.modulus none)
    (fun j => (d j).integerOffset (k j)) (shift + c.integerOffset a none) ξ J hJ
    (fun j => (d j).modulus_pos) (c.modulus_pos none) hR (hτ (Fin.last n)) hN hM hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem affine_weightedCubeBlock_major_arc {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (d : Fin (n + 1) → ScalarCubeLocalizationData I) (τ : Fin (n + 2) → ℝ)
    (hτ : ∀ j : Fin (n + 1), 0 < τ j.succ)
    (herror : ∀ j, (d j).error (τ j.succ) ≤ τ j.castSucc)
    (u : Fin (n + 1) → Option I → ℝ) (v : Fin (n + 1) → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (ξ : Finset I → ℝ)
    (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    {R : ℝ} (hR : ∀ j i, ((v j i * (d j).modulus i : ℕ) : ℝ) ≤ R)
    (hN : ∀ j, multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ (d j).cellLength)
    (hbias : τ 0 ≤ ‖(FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
      (fun z => character ((booleanBlockPhase ξ
        (fun j => affineCubeCoordinates (u j) (v j) (fun i => (z j i : ℝ))) : ℝ) : CircleFourier.Circle))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ (multiaffineBiasBudget n (τ (Fin.last (n + 1))) * R ^ (n + 1)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        multiaffineBiasBudget n (τ (Fin.last (n + 1))) / ∏ j, ((d j).cellLength : ℝ) := by
  let F : (Fin (n + 1) → Option I → ℝ) → ℂ := fun x => character ((booleanBlockPhase ξ
    (fun j => affineCubeCoordinates (u j) (v j) (fun i => ((d j).length : ℝ) * x j i)) : ℝ) : CircleFourier.Circle)
  have hF (x) : ‖F x‖ ≤ 1 := le_of_eq (norm_character _)
  have hsource (z : ∀ j, IntegerScalarCubeBox I (d j).length) :
      F (fun j => (d j).point (z j)) = character ((booleanBlockPhase ξ
        (fun j => affineCubeCoordinates (u j) (v j) (fun i => (z j i : ℝ))) : ℝ) : CircleFourier.Circle) := by
    dsimp only [F]
    simp only [ScalarCubeLocalizationData.affine_point_scale]
  have hs : τ 0 ≤ ‖(FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
      (fun z => F (fun j => (d j).point (z j)))‖ := by simpa only [hsource] using hbias
  obtain ⟨k, _, hphase⟩ := scalarCubeFamily_localize (fun _ => I) d τ hτ herror F hF hs
  have hcell (t : ∀ j, Option I → Fin (d j).cellLength) :
      F (fun j => (d j).cell (k j) (t j)) = character ((booleanBlockPhase ξ (fun j i =>
        (u j i + (v j i : ℝ) * (d j).integerOffset (k j) i) +
          ((v j i * (d j).modulus i : ℕ) : ℝ) * (t j i).val) : ℝ) : CircleFourier.Circle) := by
    dsimp only [F]
    simp only [ScalarCubeLocalizationData.affine_cell_scale]
  have hm := Finset.expect_congr (s := Finset.univ) rfl (fun t _ => hcell t)
  have hp := hphase.trans_eq (congrArg norm hm)
  exact booleanBlockPhase_bounded_stride_major_arc (fun j => (d j).cellLength)
    (fun j i => v j i * (d j).modulus i)
    (fun j i => u j i + (v j i : ℝ) * (d j).integerOffset (k j) i) ξ J hJ
    (fun j i => Nat.mul_pos (hv j i) ((d j).modulus_pos i)) hR (hτ (Fin.last n)) hN hp

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators
open CircleFourier

theorem affine_weightedModerateBlock_major_arc {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : ScalarCubeLocalizationData Empty) (d : Fin n → ScalarCubeLocalizationData I)
    (τ : Fin (n + 2) → ℝ) (hτ : ∀ j : Fin (n + 1), 0 < τ j.succ)
    (hc : c.error (τ 1) ≤ τ 0)
    (hd : ∀ j : Fin n, (d j).error (τ j.succ.succ) ≤ τ j.castSucc.succ)
    (shift : ℝ) (t : ℕ) (ht : 0 < t) (u : Fin n → Option I → ℝ) (v : Fin n → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    {R : ℝ} (hR : ∀ j i, ((v j i * (d j).modulus i : ℕ) : ℝ) ≤ R)
    (hN : ∀ j, multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ (d j).cellLength)
    (hM : multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ c.cellLength)
    (hbias : τ 0 ≤ ‖c.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean (fun x => character
        (((shift + (t : ℝ) * (z none : ℝ)) * booleanBlockPhase ξ
          (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle)))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ (multiaffineBiasBudget n (τ (Fin.last (n + 1))) *
        (((t * c.modulus none : ℕ) : ℝ) * R ^ n)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        multiaffineBiasBudget n (τ (Fin.last (n + 1))) /
          ((((t * c.modulus none : ℕ) : ℝ) * c.cellLength) * ∏ j, ((d j).cellLength : ℝ)) := by
  let F : (Option Empty → ℝ) → (Fin n → Option I → ℝ) → ℂ := fun z x => character
    (((shift + (t : ℝ) * ((c.length : ℝ) * z none)) * booleanBlockPhase ξ
      (fun j => affineCubeCoordinates (u j) (v j) (fun i => ((d j).length : ℝ) * x j i)) : ℝ) : CircleFourier.Circle)
  have hF (z x) : ‖F z x‖ ≤ 1 := le_of_eq (norm_character _)
  have hsource (z : IntegerScalarCubeBox Empty c.length) (x : ∀ j, IntegerScalarCubeBox I (d j).length) :
      F (c.point z) (fun j => (d j).point (x j)) = character
        (((shift + (t : ℝ) * (z none : ℝ)) * booleanBlockPhase ξ
          (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle) := by
    dsimp only [F]
    rw [c.point_scale]
    simp only [ScalarCubeLocalizationData.affine_point_scale]
  have hs : τ 0 ≤ ‖c.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
        (fun x => F (c.point z) (fun j => (d j).point (x j))))‖ := by simpa only [hsource] using hbias
  obtain ⟨a, k, _, _, hphase⟩ := coefficientCubeFamily_localize c d τ hτ hc hd F hF hs
  have hcell (z : Option Empty → Fin c.cellLength) (x : ∀ j, Option I → Fin (d j).cellLength) :
      F (c.cell a z) (fun j => (d j).cell (k j) (x j)) = character
        (((shift + (t : ℝ) * c.integerOffset a none + ((t * c.modulus none : ℕ) : ℝ) * (z none).val) *
          booleanBlockPhase ξ (fun j i => (u j i + (v j i : ℝ) * (d j).integerOffset (k j) i) +
            ((v j i * (d j).modulus i : ℕ) : ℝ) * (x j i).val) : ℝ) : CircleFourier.Circle) := by
    dsimp only [F]
    rw [congrFun (c.cell_scale a z) none]
    simp only [ScalarCubeLocalizationData.affine_cell_scale]
    congr 2
    push_cast
    ring
  have hm := Finset.expect_congr (s := Finset.univ) rfl
    (fun z _ => Finset.expect_congr (s := Finset.univ) rfl (fun x _ => hcell z x))
  have hp := hphase.trans_eq (congrArg norm hm)
  rw [expect_emptyCubeCoordinate (fun z : Fin c.cellLength =>
    𝔼 x : ∀ j, Option I → Fin (d j).cellLength, character
      (((shift + (t : ℝ) * c.integerOffset a none + ((t * c.modulus none : ℕ) : ℝ) * z.val) *
        booleanBlockPhase ξ (fun j i => (u j i + (v j i : ℝ) * (d j).integerOffset (k j) i) +
          ((v j i * (d j).modulus i : ℕ) : ℝ) * (x j i).val) : ℝ) : CircleFourier.Circle))] at hp
  exact moderateBooleanBlock_bounded_stride_major_arc (fun j => (d j).cellLength)
    (fun j i => v j i * (d j).modulus i) c.cellLength (t * c.modulus none)
    (fun j i => u j i + (v j i : ℝ) * (d j).integerOffset (k j) i)
    (shift + (t : ℝ) * c.integerOffset a none) ξ J hJ
    (fun j i => Nat.mul_pos (hv j i) ((d j).modulus_pos i)) (Nat.mul_pos ht (c.modulus_pos none))
    hR (hτ (Fin.last n)) hN hM hp

end Erdos3

end

section

namespace Erdos3

open scoped NNReal

namespace NormalizedScalarCubeSource

variable {I : Type*} [Fintype I] [DecidableEq I] (s : NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {n : ℕ} {U ζ : ℝ}
    (h : ScalarCubePrimitiveBudget s A U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : localizedMajorArcLengthBudget n U ζ ≤ s.length)

noncomputable def majorArcLocalizationData : ScalarCubeLocalizationData I :=
  s.polynomialLocalizationData A hA h (localizationThreshold_pos h.one_le hζ (n + 1))
    (localizationThreshold_le_one h.one_le hζ hζ1 (n + 1))
    (by linarith [localizedMajorArcBudget_pos n h.one_le hζ]) hlen

theorem majorArcLocalizationData_source :
    (s.majorArcLocalizationData A hA h hζ hζ1 hlen).source = s.source := rfl

theorem majorArcLocalizationData_cellLength :
    localizedMajorArcBudget n U ζ ≤
      ((s.majorArcLocalizationData A hA h hζ hζ1 hlen).cellLength : ℝ) := by
  exact (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)).trans
    (s.polynomialLocalizationData_cellLength A hA h
      (localizationThreshold_pos h.one_le hζ (n + 1))
      (localizationThreshold_le_one h.one_le hζ hζ1 (n + 1))
      (by linarith [localizedMajorArcBudget_pos n h.one_le hζ]) hlen)

theorem majorArcLocalizationData_error {i : ℕ} (hi : i + 1 ≤ n + 1) :
    (s.majorArcLocalizationData A hA h hζ hζ1 hlen).error (localizationThreshold U ζ (i + 1)) ≤
      localizationThreshold U ζ i := by
  exact (s.polynomialLocalizationData_error A hA h
    (localizationThreshold_pos h.one_le hζ (n + 1))
    (localizationThreshold_le_one h.one_le hζ hζ1 (n + 1))
    (by linarith [localizedMajorArcBudget_pos n h.one_le hζ]) hlen
    (localizationThreshold_pos h.one_le hζ (i + 1)).le).trans
      (localizationThreshold_step h.one_le hζ hi)

theorem majorArcLocalizationData_lengthLoss :
    (s.majorArcLocalizationData A hA h hζ hζ1 hlen).lengthLoss ≤
      localizationLengthBudget U (localizationThreshold U ζ (n + 1)) 1 :=
  s.polynomialLocalizationData_lengthLoss A hA h
    (localizationThreshold_pos h.one_le hζ (n + 1))
    (localizationThreshold_le_one h.one_le hζ hζ1 (n + 1))
    (by linarith [localizedMajorArcBudget_pos n h.one_le hζ]) hlen

end NormalizedScalarCubeSource
end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal
open CircleFourier

theorem polynomial_affine_weightedCubeBlock_major_arc {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (u : Fin (n + 1) → Option I → ℝ) (v : Fin (n + 1) → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (hstride : ∀ j i, ((v j i * (s j).modulus i : ℕ) : ℝ) ≤ U)
    (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hbias : ζ ≤ ‖(FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun z => character ((booleanBlockPhase ξ
        (fun j => affineCubeCoordinates (u j) (v j) (fun i => (z j i : ℝ))) : ℝ) : CircleFourier.Circle))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        localizedMajorArcErrorBudget n U ζ / ∏ j, ((s j).length : ℝ) := by
  let d j := (s j).majorArcLocalizationData A hA (h j) hζ hζ1 (hlen j)
  let τ : Fin (n + 2) → ℝ := fun i => localizationThreshold U ζ i.val
  have hU := (h 0).one_le
  have hτ (j : Fin (n + 1)) : 0 < τ j.succ := localizationThreshold_pos hU hζ _
  have herr (j : Fin (n + 1)) : (d j).error (τ j.succ) ≤ τ j.castSucc :=
    (s j).majorArcLocalizationData_error A hA (h j) hζ hζ1 (hlen j) (by omega)
  have hN (j : Fin (n + 1)) : multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ (d j).cellLength :=
    (s j).majorArcLocalizationData_cellLength A hA (h j) hζ hζ1 (hlen j)
  have hb : τ 0 ≤ ‖(FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
      (fun z => character ((booleanBlockPhase ξ
        (fun j => affineCubeCoordinates (u j) (v j) (fun i => (z j i : ℝ))) : ℝ) : CircleFourier.Circle))‖ := by
    change localizationThreshold U ζ 0 ≤ _
    rw [localizationThreshold_zero]
    exact hbias
  obtain ⟨D, hD, hDb, a, ha⟩ := affine_weightedCubeBlock_major_arc d τ hτ herr u v hv ξ J hJ hstride hN hb
  refine ⟨D, hD, hDb, a, fun S => (ha S).trans ?_⟩
  have he := polynomialScalarCube_inverse_product (fun _ : Fin (n + 1) => I) s A hA h
    (localizationThreshold_pos hU hζ (n + 1))
    (localizationThreshold_le_one hU hζ hζ1 (n + 1))
    (by linarith [localizedMajorArcBudget_pos n hU hζ]) hlen
    (localizedMajorArcBudget_pos n hU hζ).le
  simpa only [Fintype.card_fin, localizedMajorArcErrorBudget, localizedMajorArcBudget,
    τ, Fin.val_last, d, NormalizedScalarCubeSource.majorArcLocalizationData] using he

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal
open CircleFourier

theorem polynomial_affine_weightedModerateBlock_major_arc {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (c : NormalizedScalarCubeSource Empty) (s : Fin n → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (hc : ScalarCubePrimitiveBudget c A U) (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hclen : localizedMajorArcLengthBudget n U ζ ≤ c.length)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (shift : ℝ) (t : ℕ) (ht : 0 < t)
    (u : Fin n → Option I → ℝ) (v : Fin n → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (hstride : ∀ j i, ((v j i * (s j).modulus i : ℕ) : ℝ) ≤ U)
    (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n)
    (hbias : ζ ≤ ‖c.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
        (fun x => character (((shift + (t : ℝ) * (z none : ℝ)) *
          booleanBlockPhase ξ (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle)))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ (localizedMajorArcBudget n U ζ * (((t * c.modulus none : ℕ) : ℝ) * U ^ n)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        localizedMajorArcErrorBudget n U ζ /
          ((((t * c.modulus none : ℕ) : ℝ) * c.length) * ∏ j, ((s j).length : ℝ)) := by
  let d j := (s j).majorArcLocalizationData A hA (h j) hζ hζ1 (hlen j)
  let e := c.majorArcLocalizationData A hA hc hζ hζ1 hclen
  let τ : Fin (n + 2) → ℝ := fun i => localizationThreshold U ζ i.val
  have hτ (j : Fin (n + 1)) : 0 < τ j.succ := localizationThreshold_pos hc.one_le hζ _
  have he : e.error (τ 1) ≤ τ 0 := by
    simpa only [τ, Fin.val_one, Fin.val_zero] using
      c.majorArcLocalizationData_error A hA hc hζ hζ1 hclen (i := 0) (by omega)
  have hd (j : Fin n) : (d j).error (τ j.succ.succ) ≤ τ j.castSucc.succ :=
    (s j).majorArcLocalizationData_error A hA (h j) hζ hζ1 (hlen j) (by omega)
  have hR (j : Fin n) (i : Option I) : ((v j i * (d j).modulus i : ℕ) : ℝ) ≤ U :=
    hstride j i
  have hN (j : Fin n) : multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ (d j).cellLength :=
    (s j).majorArcLocalizationData_cellLength A hA (h j) hζ hζ1 (hlen j)
  have hM : multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ e.cellLength :=
    c.majorArcLocalizationData_cellLength A hA hc hζ hζ1 hclen
  have hb : τ 0 ≤ ‖e.source.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
        (fun x => character (((shift + (t : ℝ) * (z none : ℝ)) *
          booleanBlockPhase ξ (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle)))‖ := by
    change localizationThreshold U ζ 0 ≤ _
    rw [localizationThreshold_zero]
    exact hbias
  obtain ⟨D, hD, hDb, a, ha⟩ := affine_weightedModerateBlock_major_arc e d τ hτ he hd shift t ht u v hv ξ J hJ hR hN hM hb
  refine ⟨D, hD, hDb, a, fun S => (ha S).trans ?_⟩
  have hcloss := c.majorArcLocalizationData_lengthLoss A hA hc hζ hζ1 hclen
  have hsloss j := (s j).majorArcLocalizationData_lengthLoss A hA (h j) hζ hζ1 (hlen j)
  apply coefficient_inverse_product_le (fun j => ((s j).length : ℝ))
    (fun j => ((d j).cellLength : ℝ))
    (by exact_mod_cast c.length_pos) (by exact_mod_cast e.cellLength_pos)
    (by exact_mod_cast Nat.mul_pos ht (c.modulus_pos none))
    (fun j => by exact_mod_cast (s j).length_pos)
    (fun j => by exact_mod_cast (d j).cellLength_pos)
    (e.length_le_lengthLoss_mul_cellLength.trans
      (mul_le_mul_of_nonneg_right hcloss (Nat.cast_nonneg _)))
    (fun j => (d j).length_le_lengthLoss_mul_cellLength.trans
      (mul_le_mul_of_nonneg_right (hsloss j) (Nat.cast_nonneg _)))
    (localizedMajorArcBudget_pos n hc.one_le hζ).le

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal
open CircleFourier

theorem polynomial_weightedCubeBlock_major_arc {n : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hbias : ζ ≤ ‖(FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun z => character ((booleanBlockPhase ξ (fun j i => (z j i : ℝ)) : ℝ) : CircleFourier.Circle))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        localizedMajorArcErrorBudget n U ζ / ∏ j, ((s j).length : ℝ) := by
  let d j := (s j).majorArcLocalizationData A hA (h j) hζ hζ1 (hlen j)
  let τ : Fin (n + 2) → ℝ := fun i => localizationThreshold U ζ i.val
  have hU := (h 0).one_le
  have hτ (j : Fin (n + 1)) : 0 < τ j.succ := localizationThreshold_pos hU hζ _
  have herr (j : Fin (n + 1)) : (d j).error (τ j.succ) ≤ τ j.castSucc :=
    (s j).majorArcLocalizationData_error A hA (h j) hζ hζ1 (hlen j) (by omega)
  have hR (j : Fin (n + 1)) (i : Option I) : ((d j).modulus i : ℝ) ≤ U :=
    (by exact_mod_cast (s j).modulus_le i : ((s j).modulus i : ℝ) ≤ (s j).modulusBound).trans
      (h j).modulus_le
  have hN (j : Fin (n + 1)) : multiaffineBiasBudget n (τ (Fin.last (n + 1))) ≤ (d j).cellLength :=
    (s j).majorArcLocalizationData_cellLength A hA (h j) hζ hζ1 (hlen j)
  have hb : τ 0 ≤ ‖(FiniteProbabilityWeights.pi (fun j => (d j).source)).complexMean
      (fun z => character ((booleanBlockPhase ξ (fun j i => (z j i : ℝ)) : ℝ) : CircleFourier.Circle))‖ := by
    change localizationThreshold U ζ 0 ≤ _
    rw [localizationThreshold_zero]
    exact hbias
  obtain ⟨D, hD, hDb, a, ha⟩ := weightedCubeBlock_major_arc d τ hτ herr ξ J hJ hR hN hb
  refine ⟨D, hD, hDb, a, fun S => (ha S).trans ?_⟩
  have he := polynomialScalarCube_inverse_product (fun _ : Fin (n + 1) => I) s A hA h
    (localizationThreshold_pos hU hζ (n + 1))
    (localizationThreshold_le_one hU hζ hζ1 (n + 1))
    (by linarith [localizedMajorArcBudget_pos n hU hζ]) hlen
    (localizedMajorArcBudget_pos n hU hζ).le
  simpa only [Fintype.card_fin, localizedMajorArcErrorBudget, localizedMajorArcBudget,
    τ, Fin.val_last, d, NormalizedScalarCubeSource.majorArcLocalizationData] using he

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.SubspaceLayeredModeSmoothRemoval
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped BigOperators NNReal

theorem smoothProductPMF_translation_test_le {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) (hS1 : ∀ i, 1 ≤ S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (φ : (I → ℤ) → ℂ) (hφ : ∀ x, ‖φ x‖ ≤ 1) (v : I → ℤ) :
    ‖(∑' x, ((smoothProductPMF S hS x).toReal : ℂ) * φ (x + v)) -
      ∑' x, ((smoothProductPMF S hS x).toReal : ℂ) * φ x‖ ≤
        4 * (3 : ℝ) ^ Fintype.card I *
          (((Fintype.card I : ℝ) * probabilityProfileLipschitz) * ‖rectangularLatticePoint 0 S v‖) := by
  have hsmall' : (2 * (1 : ℝ) + 2) ^ Fintype.card I *
      ((Fintype.card I * probabilityProfileLipschitz : ℝ≥0) : ℝ) * δ ≤ 1 / 2 := by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, show 2 * (1 : ℝ) + 2 = 4 by norm_num] using hsmall
  have hm := rectangular_profile_mass_lower (smoothProductProfile I) (smoothProductProfile_lipschitz I)
    0 S hS zero_le_one hδ hδ1 hmesh (smoothProductProfile_zero_outside I)
    (smoothProductProfile_integral I) hsmall'
  have ht := normalized_rectangular_translation_test_le (smoothProductProfile I)
    (smoothProductProfile_lipschitz I) 0 S hS1 zero_le_one
    (smoothProductProfile_zero_outside I) hm φ hφ v
  simpa only [smoothProductPMF, realWeightPMF_apply, rectangularWeight,
    rectangularLatticePoint_zero_origin, NNReal.coe_mul, NNReal.coe_natCast,
    show 2 * (1 : ℝ) + 1 = 3 by norm_num] using ht

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal

theorem smoothProductPMF_toReal_sum {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) :
    (∑' x, (smoothProductPMF S hS x).toReal) = 1 := by
  simp only [smoothProductPMF, realWeightPMF_apply, tsum_div_const]
  exact div_self (smoothProductSamples_sum_pos S hS).ne'

theorem smoothProductPMF_toReal_zero_off {I : Type*} [Fintype I]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) (x : I → ℤ)
    (hx : x ∉ rectangularWeightIndices 0 S 1) : (smoothProductPMF S hS x).toReal = 0 := by
  have hz := rectangularWeight_zero_off_indices (smoothProductProfile I) 0 S hS
    (smoothProductProfile_zero_outside I) x hx
  simp only [rectangularWeight, rectangularLatticePoint_zero_origin] at hz
  simp only [smoothProductPMF, realWeightPMF_apply, hz, zero_div]

theorem smoothProductPMF_shift_transfer {I X : Type*} [Fintype I] [Fintype X] [Nonempty X]
    (S : I → ℝ) (hS : ∀ i, 0 < S i) (hS1 : ∀ i, 1 ≤ S i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ i, 1 / S i ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card I *
      ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    (shift : X → I → ℤ) {r B : ℝ}
    (hshift : ∀ u, ‖rectangularLatticePoint 0 S (shift u)‖ ≤ r)
    (f : (I → ℤ) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hlocal : ∀ x, ‖𝔼 u, f (x + shift u)‖ ≤ B) :
    ‖∑' x, ((smoothProductPMF S hS x).toReal : ℂ) * f x‖ ≤
      4 * (3 : ℝ) ^ Fintype.card I * ((Fintype.card I : ℝ) * probabilityProfileLipschitz) * r + B := by
  apply finite_probability_shift_transfer (fun x => (smoothProductPMF S hS x).toReal)
    (rectangularWeightIndices 0 S 1) (smoothProductPMF_toReal_zero_off S hS)
    (fun _ => ENNReal.toReal_nonneg) (smoothProductPMF_toReal_sum S hS) shift f _ hlocal
  intro u
  apply (smoothProductPMF_translation_test_le S hS hS1 hδ hδ1 hmesh hsmall f hf (shift u)).trans
  calc
    4 * (3 : ℝ) ^ Fintype.card I *
        (((Fintype.card I : ℝ) * probabilityProfileLipschitz) *
          ‖rectangularLatticePoint 0 S (shift u)‖) ≤
      4 * (3 : ℝ) ^ Fintype.card I *
        (((Fintype.card I : ℝ) * probabilityProfileLipschitz) * r) := by
      gcongr
      exact hshift u
    _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators NNReal Classical

theorem smooth_row_shift_transfer {K I : Type*} [Fintype K] [Fintype I] [DecidableEq I]
    {h : ℕ} (N s : I → ℕ) (hN : ∀ i, 0 < N i) (rows : Fin h → K → ℤ)
    (S : K × I → ℝ) (hS : ∀ z, 0 < S z) (hS1 : ∀ z, 1 ≤ S z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / S z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × I) *
      ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {C r B : ℝ} (hC : 0 ≤ C) (hrows : ∀ i k, |(rows i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hscale : ∀ z, (h : ℝ) * C * ((s z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * S z)
    (Φ : (K → I → ℝ) → ℂ) (hΦ : ∀ b, ‖Φ b‖ ≤ 1)
    (hlocal : ∀ b : K → I → ℝ,
      ‖𝔼 x : Fin h → ∀ j, Fin (N j),
        Φ (rowShiftedTuple b rows
          (fun (y : ∀ j, Fin (N j)) j => (s j : ℝ) * ((y j).val : ℝ)) x)‖ ≤ B) :
    ‖∑' z : K × I → ℤ,
      ((smoothProductPMF S hS z).toReal : ℂ) * Φ (fun k j => (z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (K × I) *
        ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * r + B := by
  let : ∀ j, Nonempty (Fin (N j)) := fun j => ⟨⟨0, hN j⟩⟩
  apply smoothProductPMF_shift_transfer S hS hS1 hδ hδ1 hmesh hsmall
    (integerRowShift (N := N) rows s)
    (fun x => integerRowShift_normalized_bound rows s x S hS hC hrows hr hscale)
    (fun z => Φ (fun k j => (z (k, j) : ℝ))) (fun z => hΦ _)
  intro z
  simpa only [integerRowShift_real] using hlocal (fun k j => (z (k, j) : ℝ))

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators Classical

theorem coefficient_mode_finite_removal {I K J S : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype J] [Fintype S] {n : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin (n + 1) → K → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : Homogeneous (n + 1) p)
    (W : Submodule ℝ (J → ℝ)) (N s : I → ℕ) (hs : ∀ k, 0 < s k)
    {ζ R B : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((s k : ℝ) * (N k : ℝ)))
    (hrank : HasLayerSamplingRank (n + 1) H R W p)
    (hrow : ∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ)| ≤ B)
    (hrowBudget : ((n + 1).factorial : ℝ) * B ≤ R)
    (hnonzero : ∃ w : W,
      (∑ j, (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w.val j) ≠ 0)
    (hdenom : (∏ j : Fin (n + 1) → I,
      (multiaffineBiasBudget n ζ * ∏ i, (s (j i) : ℝ))) ≤ R)
    (hcoeff : (Fintype.card I : ℝ) ^ (n + 1) * (A ^ (n + 1) * multiaffineBiasBudget n ζ) ≤ R)
    (site : S → K → ℤ) (hzero : ∀ t, ∃ i, (∑ k, a i k * site t k) = 0)
    (base : K → I → ℝ) (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < n + 1)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1) :
    let shift : (∀ k, Fin (N k)) → I → ℝ := fun x k => (s k : ℝ) * ((x k).val : ℝ)
    let L := coefficientFunctional (fun d j => (frequency d j : ℝ))
    ‖𝔼 x : Fin (n + 1) → ∀ k, Fin (N k),
      character ((L (substitute (fun j => rowPolynomial
        (fun k => rowShiftedTuple base a shift x k j)) p) +
        MvPolynomial.eval (fun z => rowShiftedTuple base a shift x z.1 z.2) Q : ℝ) :
          CircleFourier.Circle) *
      ∏ t, test t (integerSiteValue (site t) (rowShiftedTuple base a shift x))‖ ^ (2 ^ (n + 1)) < ζ := by
  have hNp (k : I) : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos n hζ).trans_le (hN k)
  let : ∀ k, Nonempty (Fin (N k)) := fun k => ⟨⟨0, hNp k⟩⟩
  have hcs := coefficient_mode_with_lower_site_cauchySchwarz (Nat.succ_pos n) site a hzero base
    (fun (x : ∀ k, Fin (N k)) k => (s k : ℝ) * ((x k).val : ℝ))
    (coefficientFunctional (fun d j => (frequency d j : ℝ))) p hp Q hQ test htest
  exact hcs.trans_lt (coefficientMode_paired_bias_lt_of_rank frequency a p hp W N s hs hζ hN
    H hH hA hscale hrank hrow hrowBudget hnonzero hdenom hcoeff)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators NNReal Classical

noncomputable def coefficientModeTestedPhase {I K W S : Type*} [Fintype K] [Fintype S]
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (p : VectorPolynomial I ℝ W)
    (Q : MvPolynomial (K × I) ℝ) (site : S → K → ℤ)
    (test : S → (I → ℝ) → ℂ) (b : K → I → ℝ) : ℂ :=
  character ((L (substitute (fun j => rowPolynomial (fun k => b k j)) p) +
    MvPolynomial.eval (fun z => b z.1 z.2) Q : ℝ) : CircleFourier.Circle) *
      ∏ t, test t (integerSiteValue (site t) b)

theorem coefficientModeTestedPhase_norm_le {I K W S : Type*} [Fintype K] [Fintype S]
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (p : VectorPolynomial I ℝ W)
    (Q : MvPolynomial (K × I) ℝ) (site : S → K → ℤ)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1) (b : K → I → ℝ) :
    ‖coefficientModeTestedPhase L p Q site test b‖ ≤ 1 := by
  rw [coefficientModeTestedPhase, norm_mul, norm_character, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun t _ => norm_nonneg _) (fun t _ => htest t _)

theorem coefficient_mode_smooth_removal {I K J T : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype J] [Fintype T] {n : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin (n + 1) → K → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : Homogeneous (n + 1) p)
    (W : Submodule ℝ (J → ℝ)) (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R B : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : HasLayerSamplingRank (n + 1) H R W p)
    (hrow : ∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ)| ≤ B)
    (hrowBudget : ((n + 1).factorial : ℝ) * B ≤ R)
    (hnonzero : ∃ w : W,
      (∑ j, (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w.val j) ≠ 0)
    (hdenom : (∏ j : Fin (n + 1) → I,
      (multiaffineBiasBudget n ζ * ∏ i, (stride (j i) : ℝ))) ≤ R)
    (hcoeff : (Fintype.card I : ℝ) ^ (n + 1) * (A ^ (n + 1) * multiaffineBiasBudget n ζ) ≤ R)
    (site : T → K → ℤ) (hzero : ∀ t, ∃ i, (∑ k, a i k * site t k) = 0)
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < n + 1)
    (test : T → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) (hV1 : ∀ z, 1 ≤ V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × I) *
      ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {C r β : ℝ} (hC : 0 ≤ C) (ha : ∀ i k, |(a i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hmove : ∀ z, ((n + 1 : ℕ) : ℝ) * C * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ζ ≤ β ^ (2 ^ (n + 1))) :
    ‖∑' z : K × I → ℤ, ((smoothProductPMF V hV z).toReal : ℂ) *
      coefficientModeTestedPhase (coefficientFunctional (fun d j => (frequency d j : ℝ)))
        p Q site test (fun k j => (z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (K × I) *
        ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  have hNp (k : I) : 0 < N k := by
    exact_mod_cast (multiaffineBiasBudget_pos n hζ).trans_le (hN k)
  apply smooth_row_shift_transfer N stride hNp a V hV hV1 hδ hδ1 hmesh hsmall hC ha hr hmove
    (coefficientModeTestedPhase (coefficientFunctional (fun d j => (frequency d j : ℝ))) p Q site test)
    (coefficientModeTestedPhase_norm_le _ p Q site test htest)
  intro b
  apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) hβ
  have h := coefficient_mode_finite_removal frequency a p hp W N stride hs hζ hN H hH hA hscale
    hrank hrow hrowBudget hnonzero hdenom hcoeff site hzero b Q hQ test htest
  exact (show _ < ζ from h).le.trans hpower

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def lowerModePolynomial {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    (h : ℕ) (p : VectorPolynomial I ℝ W) (Q : MvPolynomial (K × I) ℝ) :
    MvPolynomial (K × I) ℝ := coefficientModePolynomial L (p - homogeneousPart h p) + Q

theorem lowerModePolynomial_degree {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    {n : ℕ} (p : VectorPolynomial I ℝ W) (hp : DegreeLE (1 : I → ℕ) (n + 1) p)
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < n + 1) :
    (lowerModePolynomial L (n + 1) p Q).totalDegree < n + 1 := by
  apply lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
  apply max_lt
  · exact (coefficientModePolynomial_degreeLE L _ (sub_homogeneousPart_degreeLE hp)).trans_lt
      (Nat.lt_succ_self n)
  · exact hQ

theorem lowerModePolynomial_eval {I K W : Type*} [Fintype K]
    [AddCommGroup W] [Module ℝ W] (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    (h : ℕ) (p : VectorPolynomial I ℝ W) (Q : MvPolynomial (K × I) ℝ) (b : K → I → ℝ) :
    L (substitute (fun j => rowPolynomial (fun k => b k j)) (homogeneousPart h p)) +
      MvPolynomial.eval (fun z => b z.1 z.2) (lowerModePolynomial L h p Q) =
    L (substitute (fun j => rowPolynomial (fun k => b k j)) p) +
      MvPolynomial.eval (fun z => b z.1 z.2) Q := by
  rw [lowerModePolynomial, map_add, coefficientModePolynomial_eval, map_sub, map_sub]
  ring

theorem coefficientModeTestedPhase_top {I K W S : Type*} [Fintype K] [Fintype S]
    [AddCommGroup W] [Module ℝ W]
    (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ) (h : ℕ)
    (p : VectorPolynomial I ℝ W) (Q : MvPolynomial (K × I) ℝ)
    (site : S → K → ℤ) (test : S → (I → ℝ) → ℂ) (b : K → I → ℝ) :
    coefficientModeTestedPhase L p Q site test b =
      coefficientModeTestedPhase L (homogeneousPart h p) (lowerModePolynomial L h p Q) site test b := by
  unfold coefficientModeTestedPhase
  rw [lowerModePolynomial_eval]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

theorem inhomogeneous_coefficient_mode_local_removal {I K J T : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype J] [Fintype T] {n : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin (n + 1) → K → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : DegreeLE (1 : I → ℕ) (n + 1) p)
    (W : Submodule ℝ (J → ℝ)) (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R B : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : HasLayerSamplingRank (n + 1) H R W p)
    (hrow : ∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ)| ≤ B)
    (hrowBudget : ((n + 1).factorial : ℝ) * B ≤ R)
    (hnonzero : ∃ w : W,
      (∑ j, (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w.val j) ≠ 0)
    (hdenom : (∏ j : Fin (n + 1) → I,
      (multiaffineBiasBudget n ζ * ∏ i, (stride (j i) : ℝ))) ≤ R)
    (hcoeff : (Fintype.card I : ℝ) ^ (n + 1) * (A ^ (n + 1) * multiaffineBiasBudget n ζ) ≤ R)
    (site : T → K → ℤ) (hzero : ∀ t, ∃ i, (∑ k, a i k * site t k) = 0)
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < n + 1)
    (test : T → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    {β : ℝ} (hβ : 0 ≤ β) (hpower : ζ ≤ β ^ (2 ^ (n + 1)))
    (base : K → I → ℝ) :
    ‖𝔼 x : Fin (n + 1) → ∀ j, Fin (N j),
      coefficientModeTestedPhase (coefficientFunctional (fun d j => (frequency d j : ℝ)))
        p Q site test (rowShiftedTuple base a
          (fun (y : ∀ j, Fin (N j)) j => (stride j : ℝ) * ((y j).val : ℝ)) x)‖ ≤ β := by
  have he (b : K → I → ℝ) := coefficientModeTestedPhase_top
    (coefficientFunctional (fun d j => (frequency d j : ℝ))) (n + 1) p Q site test b
  simp_rw [he]
  apply le_of_pow_le_pow_left₀ (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)) hβ
  exact (coefficient_mode_finite_removal frequency a (homogeneousPart (n + 1) p)
    (homogeneousPart_homogeneous _ _) W N stride hs hζ hN H hH hA hscale
    ((hasLayerSamplingRank_homogeneousPart_iff _ _ _ _ _).mpr hrank)
    hrow hrowBudget hnonzero hdenom hcoeff site hzero base
    (lowerModePolynomial _ (n + 1) p Q) (lowerModePolynomial_degree _ p hp Q hQ)
    test htest).le.trans hpower

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators NNReal Classical

theorem inhomogeneous_coefficient_mode_smooth_removal {I K J T : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype J] [Fintype T] {n : ℕ}
    (frequency : (K →₀ ℕ) → J → ℤ) (a : Fin (n + 1) → K → ℤ)
    (p : VectorPolynomial I ℝ (J → ℝ)) (hp : DegreeLE (1 : I → ℕ) (n + 1) p)
    (W : Submodule ℝ (J → ℝ)) (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R B : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget n ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : HasLayerSamplingRank (n + 1) H R W p)
    (hrow : ∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ)| ≤ B)
    (hrowBudget : ((n + 1).factorial : ℝ) * B ≤ R)
    (hnonzero : ∃ w : W,
      (∑ j, (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w.val j) ≠ 0)
    (hdenom : (∏ j : Fin (n + 1) → I,
      (multiaffineBiasBudget n ζ * ∏ i, (stride (j i) : ℝ))) ≤ R)
    (hcoeff : (Fintype.card I : ℝ) ^ (n + 1) * (A ^ (n + 1) * multiaffineBiasBudget n ζ) ≤ R)
    (site : T → K → ℤ) (hzero : ∀ t, ∃ i, (∑ k, a i k * site t k) = 0)
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < n + 1)
    (test : T → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) (hV1 : ∀ z, 1 ≤ V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × I) *
      ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {C r β : ℝ} (hC : 0 ≤ C) (ha : ∀ i k, |(a i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hmove : ∀ z, ((n + 1 : ℕ) : ℝ) * C * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ζ ≤ β ^ (2 ^ (n + 1))) :
    ‖∑' z : K × I → ℤ, ((smoothProductPMF V hV z).toReal : ℂ) *
      coefficientModeTestedPhase (coefficientFunctional (fun d j => (frequency d j : ℝ)))
        p Q site test (fun k j => (z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (K × I) *
        ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  have he (b : K → I → ℝ) := coefficientModeTestedPhase_top
    (coefficientFunctional (fun d j => (frequency d j : ℝ))) (n + 1) p Q site test b
  simp_rw [he]
  exact coefficient_mode_smooth_removal frequency a (homogeneousPart (n + 1) p)
    (homogeneousPart_homogeneous _ _) W N stride hs hζ hN H hH hA hscale
    ((hasLayerSamplingRank_homogeneousPart_iff _ _ _ _ _).mpr hrank)
    hrow hrowBudget hnonzero hdenom hcoeff site hzero
    (lowerModePolynomial _ (n + 1) p Q) (lowerModePolynomial_degree _ p hp Q hQ)
    test htest V hV hV1 hδ hδ1 hmesh hsmall hC ha hr hmove hβ hpower

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators

noncomputable def lowerLayerPolynomial {I K : Type*} [Fintype K] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (i : Fin m) (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j)) : MvPolynomial (K × I) ℝ :=
  ∑ j, if j < i then coefficientModePolynomial (L j) (p j) else 0

theorem lowerLayerPolynomial_degree {I K : Type*} [Fintype K] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (i : Fin m) (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j)) :
    (lowerLayerPolynomial i L p).totalDegree < i.val + 1 := by
  apply lt_of_le_of_lt (b := i.val) _ (Nat.lt_succ_self _)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _
  by_cases hji : j < i
  · rw [ite_eq_left hji]
    exact (coefficientModePolynomial_degreeLE (L j) (p j) (hp j)).trans
      (Nat.succ_le_of_lt hji)
  · simp [hji]

theorem lowerLayerPolynomial_eval {I K : Type*} [Fintype K] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (i : Fin m) (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j)) (b : K → I → ℝ) :
    MvPolynomial.eval (fun z => b z.1 z.2) (lowerLayerPolynomial i L p) =
      ∑ j, if j < i then L j (substitute (fun u => rowPolynomial (fun k => b k u)) (p j)) else 0 := by
  rw [lowerLayerPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : j < i <;> simp [hji, coefficientModePolynomial_eval]

noncomputable def layeredModeTestedPhase {I K S : Type*} [Fintype K] [Fintype S] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j)) (Q : MvPolynomial (K × I) ℝ)
    (site : S → K → ℤ) (test : S → (I → ℝ) → ℂ) (b : K → I → ℝ) : ℂ :=
  character (((∑ j, L j (substitute (fun u => rowPolynomial (fun k => b k u)) (p j))) +
    MvPolynomial.eval (fun z => b z.1 z.2) Q : ℝ) : CircleFourier.Circle) *
      ∏ s, test s (integerSiteValue (site s) b)

theorem exists_layered_mode_reduction {I K S : Type*} [Fintype K] [Fintype S] [DecidableEq S]
    {m : ℕ} {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)] (i : Fin m)
    (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (site : S → K → ℤ)
    (hfactor : ∀ j, i < j → ∃ M : (S → W j) →ₗ[ℝ] ℝ,
      ∀ q, DegreeLE (1 : K → ℕ) (j.val + 1) q →
        L j q = M (siteEvaluation (fun s k => (site s k : ℝ)) q))
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < i.val + 1)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1) :
    ∃ Q' : MvPolynomial (K × I) ℝ, Q'.totalDegree < i.val + 1 ∧
      ∃ test' : S → (I → ℝ) → ℂ, (∀ s x, ‖test' s x‖ ≤ 1) ∧ ∀ b,
        layeredModeTestedPhase L p Q site test b =
          coefficientModeTestedPhase (L i) (p i) Q' site test' b := by
  classical
  let Q' := lowerLayerPolynomial i L p + Q
  have hQ' : Q'.totalDegree < i.val + 1 :=
    lt_of_le_of_lt (MvPolynomial.totalDegree_add _ _)
      (max_lt (lowerLayerPolynomial_degree i L p hp) hQ)
  let low (b : K → I → ℝ) :=
    L i (substitute (fun u => rowPolynomial (fun k => b k u)) (p i)) +
      MvPolynomial.eval (fun z => b z.1 z.2) Q'
  obtain ⟨test', ht, he⟩ := exists_absorbed_integer_site_tests
    (fun j : {j : Fin m // i < j} => j.val.val + 1) site
    (fun j => L j.val) (fun j => hfactor j.val j.property)
    (fun j => p j.val) (fun j => hp j.val) low test htest
  refine ⟨Q', hQ', test', ht, ?_⟩
  intro b
  have hsplit : (∑ j, L j (substitute (fun u => rowPolynomial (fun k => b k u)) (p j))) +
      MvPolynomial.eval (fun z => b z.1 z.2) Q = low b +
      ∑ j : {j : Fin m // i < j},
        L j.val (substitute (fun u => rowPolynomial (fun k => b k u)) (p j.val)) := by
    rw [sum_split_at_layer i]
    dsimp [low, Q']
    rw [map_add, lowerLayerPolynomial_eval]
    ring
  unfold layeredModeTestedPhase
  rw [hsplit]
  exact he b

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators

theorem layeredModeTestedPhase_norm_le {I K S : Type*} [Fintype K] [Fintype S] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j)) (Q : MvPolynomial (K × I) ℝ)
    (site : S → K → ℤ) (test : S → (I → ℝ) → ℂ)
    (htest : ∀ s x, ‖test s x‖ ≤ 1) (b : K → I → ℝ) :
    ‖layeredModeTestedPhase L p Q site test b‖ ≤ 1 := by
  rw [layeredModeTestedPhase, norm_mul, norm_character, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun s _ => norm_nonneg _) (fun s _ => htest s _)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators NNReal Classical

theorem layered_mode_smooth_removal {I K T : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype T] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (i : Fin m)
    (frequency : (K →₀ ℕ) → J i → ℤ) (a : Fin (i.val + 1) → K → ℤ)
    (L : ∀ j, VectorPolynomial K ℝ (J j → ℝ) →ₗ[ℝ] ℝ)
    (hL : L i = coefficientFunctional (fun d j => (frequency d j : ℝ)))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (W : Submodule ℝ (J i → ℝ)) (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R B : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : HasLayerSamplingRank (i.val + 1) H R W (p i))
    (hrow : ∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ)| ≤ B)
    (hrowBudget : ((i.val + 1).factorial : ℝ) * B ≤ R)
    (hnonzero : ∃ w : W,
      (∑ j, (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w.val j) ≠ 0)
    (hdenom : (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ i, (stride (j i) : ℝ))) ≤ R)
    (hcoeff : (Fintype.card I : ℝ) ^ (i.val + 1) * (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (site : T → K → ℤ)
    (hfactor : ∀ j, i < j → ∃ M : (T → J j → ℝ) →ₗ[ℝ] ℝ,
      ∀ q, DegreeLE (1 : K → ℕ) (j.val + 1) q →
        L j q = M (siteEvaluation (fun t k => (site t k : ℝ)) q))
    (hzero : ∀ t, ∃ i, (∑ k, a i k * site t k) = 0)
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < i.val + 1)
    (test : T → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) (hV1 : ∀ z, 1 ≤ V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × I) *
      ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {C r β : ℝ} (hC : 0 ≤ C) (ha : ∀ i k, |(a i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hmove : ∀ z, ((i.val + 1 : ℕ) : ℝ) * C * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : K × I → ℤ, ((smoothProductPMF V hV z).toReal : ℂ) *
      layeredModeTestedPhase L p Q site test (fun k j => (z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (K × I) *
        ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  obtain ⟨Q', hQ', test', ht, he⟩ := exists_layered_mode_reduction i L p hp site hfactor Q hQ test htest
  simp_rw [he, hL]
  exact inhomogeneous_coefficient_mode_smooth_removal frequency a (p i) (hp i)
    W N stride hs hζ hN H hH hA hscale hrank hrow hrowBudget hnonzero hdenom hcoeff
    site hzero Q' hQ' test' ht V hV hV1 hδ hδ1 hmesh hsmall hC ha hr hmove hβ hpower

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem degreeLE_restrictCoefficients {I V : Type*} [AddCommGroup V] [Module ℝ V]
    (U : Submodule ℝ V) (p : VectorPolynomial I ℝ V) (hm : ∀ d, coefficients p d ∈ U)
    {w : I → ℕ} {h : ℕ} (hp : DegreeLE w h p) : DegreeLE w h (restrictCoefficients U p hm) := by
  apply (degreeLE_map_iff w h U.subtype Subtype.val_injective _).mp
  simpa only [map_restrictCoefficients] using hp

theorem coefficientModeTestedPhase_map {I K S V W : Type*} [Fintype K] [Fintype S]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (f : V →ₗ[ℝ] W) (L : VectorPolynomial K ℝ W →ₗ[ℝ] ℝ)
    (p : VectorPolynomial I ℝ V) (Q : MvPolynomial (K × I) ℝ)
    (site : S → K → ℤ) (test : S → (I → ℝ) → ℂ) (b : K → I → ℝ) :
    coefficientModeTestedPhase (L.comp (map f)) p Q site test b =
      coefficientModeTestedPhase L (map f p) Q site test b := by
  simp only [coefficientModeTestedPhase, LinearMap.comp_apply, map_substitute]

theorem layeredModeTestedPhase_map {I K S : Type*} [Fintype K] [Fintype S] {m : ℕ}
    {V W : Fin m → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (f : ∀ j, V j →ₗ[ℝ] W j) (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (V j)) (Q : MvPolynomial (K × I) ℝ)
    (site : S → K → ℤ) (test : S → (I → ℝ) → ℂ) (b : K → I → ℝ) :
    layeredModeTestedPhase (fun j => (L j).comp (map (f j))) p Q site test b =
      layeredModeTestedPhase L (fun j => map (f j) (p j)) Q site test b := by
  simp only [layeredModeTestedPhase, LinearMap.comp_apply, map_substitute]

theorem exists_subspace_layered_mode_reduction {I K S : Type*}
    [Fintype K] [Fintype S] [DecidableEq S] {m : ℕ}
    {V : Fin m → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module ℝ (V j)] (i : Fin m)
    (U : ∀ j, Submodule ℝ (V j)) (L : ∀ j, VectorPolynomial K ℝ (V j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (V j)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (site : S → K → ℤ)
    (hfactor : ∀ j, i < j → ∃ M : (S → U j) →ₗ[ℝ] ℝ,
      ∀ q, DegreeLE (1 : K → ℕ) (j.val + 1) q →
        L j (map (U j).subtype q) = M (siteEvaluation (fun s k => (site s k : ℝ)) q))
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < i.val + 1)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1) :
    ∃ Q' : MvPolynomial (K × I) ℝ, Q'.totalDegree < i.val + 1 ∧
      ∃ test' : S → (I → ℝ) → ℂ, (∀ s x, ‖test' s x‖ ≤ 1) ∧ ∀ b,
        layeredModeTestedPhase L p Q site test b =
          coefficientModeTestedPhase (L i) (p i) Q' site test' b := by
  let p' := fun j => restrictCoefficients (U j) (p j) (hm j)
  have hp' j : DegreeLE (1 : I → ℕ) (j.val + 1) (p' j) :=
    degreeLE_restrictCoefficients (U j) (p j) (hm j) (hp j)
  obtain ⟨Q', hQ', test', ht, he⟩ := exists_layered_mode_reduction i
    (fun j => (L j).comp (map (U j).subtype)) p' hp' site hfactor Q hQ test htest
  refine ⟨Q', hQ', test', ht, ?_⟩
  intro b
  simpa only [layeredModeTestedPhase_map, coefficientModeTestedPhase_map, p',
    map_restrictCoefficients] using he b

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators NNReal Classical

theorem subspace_layered_mode_smooth_removal {I K T : Type*}
    [Fintype I] [DecidableEq I] [Fintype K] [Fintype T] {m : ℕ}
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (i : Fin m)
    (frequency : (K →₀ ℕ) → J i → ℤ) (a : Fin (i.val + 1) → K → ℤ)
    (L : ∀ j, VectorPolynomial K ℝ (J j → ℝ) →ₗ[ℝ] ℝ)
    (hL : L i = coefficientFunctional (fun d j => (frequency d j : ℝ)))
    (p : ∀ j, VectorPolynomial I ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : I → ℕ) (j.val + 1) (p j))
    (U : ∀ j, Submodule ℝ (J j → ℝ)) (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (N stride : I → ℕ) (hs : ∀ k, 0 < stride k)
    {ζ R B : ℝ} (hζ : 0 < ζ) (hN : ∀ k, multiaffineBiasBudget i.val ζ ≤ N k)
    (H : I → ℝ) (hH : ∀ k, 0 < H k) {A : ℝ} (hA : 0 ≤ A)
    (hscale : ∀ k, H k ≤ A * ((stride k : ℝ) * (N k : ℝ)))
    (hrank : HasLayerSamplingRank (i.val + 1) H R (U i) (p i))
    (hrow : ∀ j, |(integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ)| ≤ B)
    (hrowBudget : ((i.val + 1).factorial : ℝ) * B ≤ R)
    (hnonzero : ∃ w : U i,
      (∑ j, (integerContractedRow frequency (∏ i, rowPolynomial (a i)) j : ℝ) * w.val j) ≠ 0)
    (hdenom : (∏ j : Fin (i.val + 1) → I,
      (multiaffineBiasBudget i.val ζ * ∏ i, (stride (j i) : ℝ))) ≤ R)
    (hcoeff : (Fintype.card I : ℝ) ^ (i.val + 1) * (A ^ (i.val + 1) * multiaffineBiasBudget i.val ζ) ≤ R)
    (site : T → K → ℤ)
    (hfactor : ∀ j, i < j → ∃ M : (T → U j) →ₗ[ℝ] ℝ,
      ∀ q, DegreeLE (1 : K → ℕ) (j.val + 1) q →
        L j (map (U j).subtype q) = M (siteEvaluation (fun t k => (site t k : ℝ)) q))
    (hzero : ∀ t, ∃ i, (∑ k, a i k * site t k) = 0)
    (Q : MvPolynomial (K × I) ℝ) (hQ : Q.totalDegree < i.val + 1)
    (test : T → (I → ℝ) → ℂ) (htest : ∀ t v, ‖test t v‖ ≤ 1)
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z) (hV1 : ∀ z, 1 ≤ V z)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hmesh : ∀ z, 1 / V z ≤ δ)
    (hsmall : (4 : ℝ) ^ Fintype.card (K × I) *
      ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * δ ≤ 1 / 2)
    {C r β : ℝ} (hC : 0 ≤ C) (ha : ∀ i k, |(a i k : ℝ)| ≤ C) (hr : 0 ≤ r)
    (hmove : ∀ z, ((i.val + 1 : ℕ) : ℝ) * C * ((stride z.2 : ℝ) * (N z.2 : ℝ)) ≤ r * V z)
    (hβ : 0 ≤ β) (hpower : ζ ≤ β ^ (2 ^ (i.val + 1))) :
    ‖∑' z : K × I → ℤ, ((smoothProductPMF V hV z).toReal : ℂ) *
      layeredModeTestedPhase L p Q site test (fun k j => (z (k, j) : ℝ))‖ ≤
      4 * (3 : ℝ) ^ Fintype.card (K × I) *
        ((Fintype.card (K × I) : ℝ) * probabilityProfileLipschitz) * r + β := by
  classical
  obtain ⟨Q', hQ', test', ht, he⟩ := exists_subspace_layered_mode_reduction i U L p hm hp site hfactor Q hQ test htest
  simp_rw [he, hL]
  exact inhomogeneous_coefficient_mode_smooth_removal frequency a (p i) (hp i)
    (U i) N stride hs hζ hN H hH hA hscale hrank hrow hrowBudget hnonzero hdenom hcoeff
    site hzero Q' hQ' test' ht V hV hV1 hδ hδ1 hmesh hsmall hC ha hr hmove hβ hpower

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AffineShortCoefficientMajorArc
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical NNReal
open CircleFourier

theorem booleanBlockPhase_frequency_mul {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (a : ℝ) (ξ : Finset I → ℝ) (x : G → Option I → ℝ) :
    booleanBlockPhase (fun S => a * ξ S) x = a * booleanBlockPhase ξ x := by
  simp only [booleanBlockPhase, Finset.mul_sum, mul_assoc]

theorem weighted_positiveCoefficient_major_arc {Ω I : Type*} [Fintype Ω]
    [Fintype I] [DecidableEq I] {n : ℕ}
    (p : FiniteProbabilityWeights Ω) (coefficient : Ω → ℤ)
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ a₀ T : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (ha₀ : 0 < a₀)
    (hcoefficient : ∀ z, p.weight z ≠ 0 → a₀ ≤ (coefficient z : ℝ) ∧ (coefficient z : ℝ) ≤ T)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hbias : ζ ≤ ‖p.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
        (fun x => character (((coefficient z : ℝ) *
          booleanBlockPhase ξ (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle)))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ T * (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        localizedMajorArcErrorBudget n U ζ / (a₀ * ∏ j, ((s j).length : ℝ)) := by
  obtain ⟨z, hz, hnorm⟩ := p.exists_positive_weight_norm_ge_mean (fun z =>
    (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun x => character (((coefficient z : ℝ) *
        booleanBlockPhase ξ (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle)))
  have hcz := hcoefficient z hz.ne'
  have hcpos : 0 < (coefficient z : ℝ) := ha₀.trans_le hcz.1
  have hczpos : 0 < coefficient z := by exact_mod_cast hcpos
  let c : ℕ := (coefficient z).toNat
  have hcZ : (c : ℤ) = coefficient z := Int.toNat_of_nonneg hczpos.le
  have hcR : (c : ℝ) = (coefficient z : ℝ) := by exact_mod_cast hcZ
  have hc : 0 < c := Nat.cast_pos.mp (by rw [hcR]; exact hcpos)
  have hscaled : ζ ≤ ‖(FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun x => character ((booleanBlockPhase (fun S => (coefficient z : ℝ) * ξ S)
        (fun j i => (x j i : ℝ)) : ℝ) : CircleFourier.Circle))‖ := by
    simpa only [booleanBlockPhase_frequency_mul] using hbias.trans hnorm
  obtain ⟨D, hD, hDb, a, happ⟩ := polynomial_weightedCubeBlock_major_arc s A hA h hζ hζ1 hlen
    (fun S => (coefficient z : ℝ) * ξ S) J hJ hscaled
  have hbound : 0 ≤ (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card :=
    (Nat.cast_nonneg D).trans hDb
  refine ⟨c * D, Nat.mul_pos hc hD, ?_, a, ?_⟩
  · rw [Nat.cast_mul, hcR]
    exact (mul_le_mul_of_nonneg_left hDb hcpos.le).trans
      (mul_le_mul_of_nonneg_right hcz.2 hbound)
  · intro S
    rw [Nat.cast_mul, hcR]
    have heq : (coefficient z : ℝ) * (ξ S - (a S : ℝ) / ((coefficient z : ℝ) * D)) =
        (coefficient z : ℝ) * ξ S - (a S : ℝ) / D := by
      field_simp [hcpos.ne', (Nat.cast_pos.mpr hD : (0 : ℝ) < D).ne']
    have hmul : (coefficient z : ℝ) * |ξ S - (a S : ℝ) / ((coefficient z : ℝ) * D)| ≤
        localizedMajorArcErrorBudget n U ζ / ∏ j, ((s j).length : ℝ) := by
      calc
        _ = |(coefficient z : ℝ) * (ξ S - (a S : ℝ) / ((coefficient z : ℝ) * D))| := by
          rw [abs_mul, abs_of_pos hcpos]
        _ = _ := congrArg abs heq
        _ ≤ _ := happ S
    calc
      _ ≤ (localizedMajorArcErrorBudget n U ζ / ∏ j, ((s j).length : ℝ)) / a₀ :=
        (le_div_iff₀ ha₀).mpr ((mul_comm _ _).trans_le
          ((mul_le_mul_of_nonneg_right hcz.1 (abs_nonneg _)).trans hmul))
      _ = _ := by ring

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators Classical NNReal
open CircleFourier

theorem affine_weighted_positiveCoefficient_major_arc {Ω I : Type*} [Fintype Ω]
    [Fintype I] [DecidableEq I] {n : ℕ}
    (p : FiniteProbabilityWeights Ω) (coefficient : Ω → ℤ)
    (s : Fin (n + 1) → NormalizedScalarCubeSource I)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition) {U ζ a₀ T : ℝ}
    (h : ∀ j, ScalarCubePrimitiveBudget (s j) A U)
    (hζ : 0 < ζ) (hζ1 : ζ ≤ 1) (ha₀ : 0 < a₀)
    (hcoefficient : ∀ z, p.weight z ≠ 0 → a₀ ≤ (coefficient z : ℝ) ∧ (coefficient z : ℝ) ≤ T)
    (hlen : ∀ j, localizedMajorArcLengthBudget n U ζ ≤ (s j).length)
    (u : Fin (n + 1) → Option I → ℝ) (v : Fin (n + 1) → Option I → ℕ)
    (hv : ∀ j i, 0 < v j i) (hstride : ∀ j i, ((v j i * (s j).modulus i : ℕ) : ℝ) ≤ U)
    (ξ : Finset I → ℝ) (J : Finset (Finset I)) (hJ : ∀ S ∈ J, S.card ≤ n + 1)
    (hbias : ζ ≤ ‖p.complexMean (fun z =>
      (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
        (fun x => character (((coefficient z : ℝ) *
          booleanBlockPhase ξ (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle)))‖) :
    ∃ D : ℕ, 0 < D ∧
      (D : ℝ) ≤ T * (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card ∧
      ∃ a : J → ℤ, ∀ S : J, |ξ S - (a S : ℝ) / D| ≤
        localizedMajorArcErrorBudget n U ζ / (a₀ * ∏ j, ((s j).length : ℝ)) := by
  obtain ⟨z, hz, hnorm⟩ := p.exists_positive_weight_norm_ge_mean (fun z =>
    (FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun x => character (((coefficient z : ℝ) *
        booleanBlockPhase ξ (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle)))
  have hcz := hcoefficient z hz.ne'
  have hcpos : 0 < (coefficient z : ℝ) := ha₀.trans_le hcz.1
  have hczpos : 0 < coefficient z := by exact_mod_cast hcpos
  let c : ℕ := (coefficient z).toNat
  have hcZ : (c : ℤ) = coefficient z := Int.toNat_of_nonneg hczpos.le
  have hcR : (c : ℝ) = (coefficient z : ℝ) := by exact_mod_cast hcZ
  have hc : 0 < c := Nat.cast_pos.mp (by rw [hcR]; exact hcpos)
  have hscaled : ζ ≤ ‖(FiniteProbabilityWeights.pi (fun j => (s j).source)).complexMean
      (fun x => character ((booleanBlockPhase (fun S => (coefficient z : ℝ) * ξ S)
        (fun j => affineCubeCoordinates (u j) (v j) (fun i => (x j i : ℝ))) : ℝ) : CircleFourier.Circle))‖ := by
    simpa only [booleanBlockPhase_frequency_mul] using hbias.trans hnorm
  obtain ⟨D, hD, hDb, a, happ⟩ := polynomial_affine_weightedCubeBlock_major_arc s A hA h hζ hζ1 hlen u v hv hstride
    (fun S => (coefficient z : ℝ) * ξ S) J hJ hscaled
  have hbound : 0 ≤ (localizedMajorArcBudget n U ζ * U ^ (n + 1)) ^ J.card :=
    (Nat.cast_nonneg D).trans hDb
  refine ⟨c * D, Nat.mul_pos hc hD, ?_, a, ?_⟩
  · rw [Nat.cast_mul, hcR]
    exact (mul_le_mul_of_nonneg_left hDb hcpos.le).trans
      (mul_le_mul_of_nonneg_right hcz.2 hbound)
  · intro S
    rw [Nat.cast_mul, hcR]
    have heq : (coefficient z : ℝ) * (ξ S - (a S : ℝ) / ((coefficient z : ℝ) * D)) =
        (coefficient z : ℝ) * ξ S - (a S : ℝ) / D := by
      field_simp [hcpos.ne', (Nat.cast_pos.mpr hD : (0 : ℝ) < D).ne']
    have hmul : (coefficient z : ℝ) * |ξ S - (a S : ℝ) / ((coefficient z : ℝ) * D)| ≤
        localizedMajorArcErrorBudget n U ζ / ∏ j, ((s j).length : ℝ) := by
      calc
        _ = |(coefficient z : ℝ) * (ξ S - (a S : ℝ) / ((coefficient z : ℝ) * D))| := by
          rw [abs_mul, abs_of_pos hcpos]
        _ = _ := congrArg abs heq
        _ ≤ _ := happ S
    calc
      _ ≤ (localizedMajorArcErrorBudget n U ζ / ∏ j, ((s j).length : ℝ)) / a₀ :=
        (le_div_iff₀ ha₀).mpr ((mul_comm _ _).trans_le
          ((mul_le_mul_of_nonneg_right hcz.1 (abs_nonneg _)).trans hmul))
      _ = _ := by ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.AffineFrequencyLift
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

noncomputable def affineLiftFrequency {K J A : Type*}
    (frequency : (K →₀ ℕ) → J → A) (d : Option K →₀ ℕ) : J → A := frequency d.some

theorem affineModeLift_coefficientFunctional {K J : Type*} [Fintype J]
    (frequency : (K →₀ ℕ) → J → ℝ) :
    affineModeLift (coefficientFunctional frequency) =
      coefficientFunctional (affineLiftFrequency frequency) := by
  apply LinearMap.ext
  intro p
  conv_lhs => rw [← sum_monomial_coefficients p]
  conv_rhs => rw [← sum_monomial_coefficients p]
  simp only [Finsupp.sum, map_sum, affineModeLift, LinearMap.comp_apply,
    dehomogenize_monomial, coefficientFunctional_monomial, affineLiftFrequency]

theorem affineModeLift_integerFrequency {K J : Type*} [Fintype J]
    (frequency : (K →₀ ℕ) → J → ℤ) :
    affineModeLift (coefficientFunctional (fun d j => (frequency d j : ℝ))) =
      coefficientFunctional (fun d j => ((affineLiftFrequency frequency d j : ℤ) : ℝ)) :=
  affineModeLift_coefficientFunctional _

theorem affineLiftFrequency_bound {K J : Type*} [Fintype K]
    (frequency : (K →₀ ℕ) → J → ℤ) {h : ℕ} {C : ℝ}
    (hbound : ∀ d, d.degree ≤ h → ∀ j, |(frequency d j : ℝ)| ≤ C) :
    ∀ d, d.degree = h → ∀ j, |((affineLiftFrequency frequency d j : ℤ) : ℝ)| ≤ C := by
  intro d hd j
  exact hbound d.some ((some_degree_le d).trans hd.le) j

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.MonomialCoordinateRows
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem rowPolynomial_single {K : Type*} [Fintype K] (k : K) :
    rowPolynomial (Pi.single k (1 : ℤ)) = MvPolynomial.X k := by
  simp [rowPolynomial, Pi.single_apply]

theorem exists_monomial_coordinate_rows {K : Type*} [Fintype K]
    (d : K →₀ ℕ) {h : ℕ} (hd : d.degree = h) :
    ∃ rows : Fin h → K → ℤ,
      (∀ i k, |(rows i k : ℝ)| ≤ 1) ∧
      (∏ i, rowPolynomial (rows i)) = MvPolynomial.monomial d 1 := by
  have hlen : d.toMultiset.toList.length = h := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset]
    exact hd
  rcases hlen with rfl
  let indices : Fin d.toMultiset.toList.length → K := fun i => d.toMultiset.toList[i.val]
  refine ⟨fun i => Pi.single (indices i) 1, ?_, ?_⟩
  · intro i k
    by_cases he : indices i = k <;> simp [he]
  · simp only [rowPolynomial_single]
    change (∏ i : Fin d.toMultiset.toList.length,
      (MvPolynomial.X d.toMultiset.toList[i.val] : MvPolynomial K ℤ)) = _
    rw [Fin.prod_univ_fun_getElem, Multiset.prod_map_toList]
    rw [Finset.prod_multiset_map_count]
    simpa only [Finsupp.toFinset_toMultiset, Finsupp.count_toMultiset] using
      (MvPolynomial.prod_X_pow_eq_monomial (R := ℤ) (s := d))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Fourier.LayeredFourierCharacter
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open CircleFourier
open scoped BigOperators

noncomputable def layeredCoefficientCharacter {I K : Type*} [Fintype K] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j)) (b : K → I → ℝ) : ℂ :=
  character (((∑ j, L j (substitute (fun u => rowPolynomial (fun k => b k u)) (p j))) : ℝ) :
    CircleFourier.Circle)

noncomputable def layeredSiteWeight {I K S : Type*} [Fintype K] [Fintype S]
    (Q : MvPolynomial (K × I) ℝ) (site : S → K → ℤ)
    (test : S → (I → ℝ) → ℂ) (b : K → I → ℝ) : ℂ :=
  character ((MvPolynomial.eval (fun z => b z.1 z.2) Q : ℝ) : CircleFourier.Circle) *
    ∏ s, test s (integerSiteValue (site s) b)

theorem layeredCoefficientCharacter_norm {I K : Type*} [Fintype K] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j)) (b : K → I → ℝ) :
    ‖layeredCoefficientCharacter L p b‖ = 1 := norm_character _

theorem layeredSiteWeight_norm_le {I K S : Type*} [Fintype K] [Fintype S]
    (Q : MvPolynomial (K × I) ℝ) (site : S → K → ℤ)
    (test : S → (I → ℝ) → ℂ) (htest : ∀ s x, ‖test s x‖ ≤ 1) (b : K → I → ℝ) :
    ‖layeredSiteWeight Q site test b‖ ≤ 1 := by
  rw [layeredSiteWeight, norm_mul, norm_character, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun s _ => norm_nonneg _) (fun s _ => htest s _)

theorem layeredModeTestedPhase_eq_weight_mul {I K S : Type*} [Fintype K] [Fintype S] {m : ℕ}
    {W : Fin m → Type*} [∀ j, AddCommGroup (W j)] [∀ j, Module ℝ (W j)]
    (L : ∀ j, VectorPolynomial K ℝ (W j) →ₗ[ℝ] ℝ)
    (p : ∀ j, VectorPolynomial I ℝ (W j)) (Q : MvPolynomial (K × I) ℝ)
    (site : S → K → ℤ) (test : S → (I → ℝ) → ℂ) (b : K → I → ℝ) :
    layeredModeTestedPhase L p Q site test b =
      layeredSiteWeight Q site test b * layeredCoefficientCharacter L p b := by
  unfold layeredModeTestedPhase layeredSiteWeight layeredCoefficientCharacter
  rw [AddCircle.coe_add, character_add]
  ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.NormalizedLatticeSheet
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def latticeBasisEquiv (Λ : Submodule ℤ E) (b : Basis I ℝ E)
    (hb : span ℤ (Set.range b) = Λ) : (I → ℤ) ≃ Λ :=
  (b.restrictScalars ℤ).equivFun.symm.toEquiv.trans
    (LinearEquiv.ofEq _ _ hb).toEquiv

theorem latticeBasisEquiv_coordinates (Λ : Submodule ℤ E) (b : Basis I ℝ E)
    (hb : span ℤ (Set.range b) = Λ) (z : I → ℤ) (i : I) :
    b.equivFun (latticeBasisEquiv Λ b hb z).val i = (z i : ℝ) := by
  change b.repr (((b.restrictScalars ℤ).equivFun.symm z) : E) i = _
  have h := b.restrictScalars_repr_apply ℤ ((b.restrictScalars ℤ).equivFun.symm z) i
  change (algebraMap ℤ ℝ)
    ((b.restrictScalars ℤ).equivFun ((b.restrictScalars ℤ).equivFun.symm z) i) = _ at h
  rw [LinearEquiv.apply_symm_apply] at h
  simpa using h.symm

theorem latticeBasisEquiv_synthesis (Λ : Submodule ℤ E) (b : Basis I ℝ E)
    (hb : span ℤ (Set.range b) = Λ) (z : I → ℤ) :
    (latticeBasisEquiv Λ b hb z).val = b.equivFun.symm (fun i => (z i : ℝ)) := by
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  exact latticeBasisEquiv_coordinates Λ b hb z i

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem exists_primitive_lattice_normal (Λ : Submodule ℤ E)
    (hspan : Submodule.span ℝ (Λ : Set E) = ⊤) (ξ : E) (hξ : ξ ≠ 0)
    (hint : ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ)) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧ ‖ζ‖ ≤ ‖ξ‖ ∧
      (∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ζ x = (n : ℝ)) ∧ w ∈ Λ ∧ inner ℝ ζ w = 1 := by
  have hf : normalFunctional ξ ≠ 0 := by
    intro hz
    have he := congrArg (fun f : E →ₗ[ℝ] ℝ => f ξ) hz
    change inner ℝ ξ ξ = 0 at he
    rw [real_inner_self_eq_norm_sq] at he
    have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    nlinarith
  obtain ⟨m, g, w, hm, hfg, hgint, hwΛ, hwg, _⟩ :=
    exists_primitive_lattice_functional Λ (normalFunctional ξ) hspan hint hf
  let ζ := (m : ℝ)⁻¹ • ξ
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have hg (x : E) : inner ℝ ζ x = g x := by
    have he := congrArg (fun f : E →ₗ[ℝ] ℝ => f x) hfg
    change inner ℝ ξ x = (m : ℝ) * g x at he
    simp only [ζ, real_inner_smul_left, he]
    field_simp
  have hsplit : ξ = (m : ℝ) • ζ := by
    simp only [ζ, smul_smul, mul_inv_cancel₀ hmR, one_smul]
  refine ⟨m, ζ, w, hm, hsplit, smul_ne_zero (inv_ne_zero hmR) hξ, ?_, ?_, hwΛ, ?_⟩
  · have ha : (1 : ℝ) ≤ |(m : ℝ)| := by
      have hmpos : (0 : ℤ) < |m| := abs_pos.mpr hm
      have hma : (1 : ℤ) ≤ |m| := by omega
      exact_mod_cast hma
    have hnorm : ‖ζ‖ = ‖ξ‖ / |(m : ℝ)| := by
      simp only [ζ, norm_smul, Real.norm_eq_abs, abs_inv, div_eq_mul_inv, mul_comm]
    rw [hnorm]
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one ha)).mpr
    exact le_mul_of_one_le_right (norm_nonneg _) ha
  · intro x hx
    rw [hg]
    exact hgint x hx
  · rw [hg]
    exact hwg

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def euclideanDualLattice (Λ : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) Λ

theorem mem_euclideanDualLattice (Λ : Submodule ℤ E) (ξ : E) :
    ξ ∈ euclideanDualLattice Λ ↔ ∀ x ∈ Λ, ∃ n : ℤ, inner ℝ ξ x = (n : ℝ) := by
  simp only [euclideanDualLattice, LinearMap.BilinForm.mem_dualSubmodule,
    Submodule.mem_one, innerₗ_apply_apply]
  exact forall_congr' (fun _ => forall_congr' (fun _ => exists_congr (fun _ => eq_comm)))

theorem realInner_nondegenerate : (innerₗ E).Nondegenerate := by
  constructor
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)

variable [FiniteDimensional ℝ E]

theorem euclideanDualLattice_eq_span_dualBasis (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] :
    euclideanDualLattice Λ = Submodule.span ℤ (Set.range
      (LinearMap.BilinForm.dualBasis (innerₗ E) realInner_nondegenerate
        ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ))) := by
  have h := LinearMap.BilinForm.dualSubmodule_span_of_basis (R := ℤ) (innerₗ E) realInner_nondegenerate
    ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ)
  simpa only [euclideanDualLattice, Module.Basis.ofZLatticeBasis_span] using h

instance euclideanDualLattice_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : DiscreteTopology (euclideanDualLattice Λ) := by
  rw [euclideanDualLattice_eq_span_dualBasis Λ]
  infer_instance

instance euclideanDualLattice_isZLattice (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : IsZLattice ℝ (euclideanDualLattice Λ) := by
  constructor
  rw [euclideanDualLattice_eq_span_dualBasis Λ]
  exact IsZLattice.span_top (K := ℝ)

theorem euclideanDualLattice_involutive (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : euclideanDualLattice (euclideanDualLattice Λ) = Λ := by
  have hsymm : LinearMap.BilinForm.IsSymm (innerₗ E) := ⟨fun _ _ => real_inner_comm _ _⟩
  have h := LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis (R := ℤ) (innerₗ E)
    realInner_nondegenerate hsymm ((Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ Λ)
  simpa only [euclideanDualLattice, Module.Basis.ofZLatticeBasis_span] using h

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_bounded_primitive_lattice_normal (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (ξ : E) (hξ : ξ ≠ 0) (hξdual : ξ ∈ euclideanDualLattice Λ) :
    ∃ (m : ℤ) (ζ w : E), m ≠ 0 ∧ ξ = (m : ℝ) • ζ ∧ ζ ≠ 0 ∧ ‖ζ‖ ≤ ‖ξ‖ ∧
      ζ ∈ euclideanDualLattice Λ ∧ w ∈ Λ ∧ inner ℝ ζ w = 1 ∧
      |(m : ℝ)| ≤ Real.exp Real.pi * ‖ξ‖ * latticeGaussianMass (euclideanDualLattice Λ) 1 0 := by
  obtain ⟨m, ζ, w, hm, hsplit, hζ, hnorm, hint, hwΛ, hw⟩ :=
    exists_primitive_lattice_normal Λ (IsZLattice.span_top (K := ℝ)) ξ hξ
      ((mem_euclideanDualLattice Λ ξ).mp hξdual)
  have hζdual := (mem_euclideanDualLattice Λ ζ).mpr hint
  exact ⟨m, ζ, w, hm, hsplit, hζ, hnorm, hζdual, hwΛ, hw,
    latticeGaussianMass_controls_integer_factor (euclideanDualLattice Λ) ξ ζ hζdual hζ m hsplit⟩

end Erdos3

end

section

namespace Erdos3

open Submodule _root_.Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def latticeSection (Λ : Submodule ℤ E) (W : Submodule ℝ E) :
    Submodule ℤ W := ZLattice.comap ℝ Λ W.subtype

instance latticeSection_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    (W : Submodule ℝ E) : DiscreteTopology (latticeSection Λ W) :=
  ZLattice.comap_discreteTopology ℝ Λ continuous_subtype_val Subtype.val_injective

noncomputable def orthogonalLatticeImage (Λ : Submodule ℤ E) (W : Submodule ℝ E) :
    Submodule ℤ W := Λ.map (W.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

theorem orthogonalLatticeImage_le_dual_section (Λ : Submodule ℤ E)
    (W : Submodule ℝ E) :
    orthogonalLatticeImage Λ W ≤ euclideanDualLattice (latticeSection (euclideanDualLattice Λ) W) := by
  rintro _ ⟨x, hx, rfl⟩
  apply (mem_euclideanDualLattice _ _).mpr
  intro y hy
  have hy' : (y : E) ∈ euclideanDualLattice Λ := hy
  obtain ⟨n, hn⟩ := (mem_euclideanDualLattice Λ y.val).mp hy' x hx
  refine ⟨n, ?_⟩
  change inner ℝ (W.orthogonalProjectionOnto x) y = (n : ℝ)
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, real_inner_comm]
  exact hn

theorem orthogonalLatticeImage_discrete (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (W : Submodule ℝ E)
    [IsZLattice ℝ (latticeSection (euclideanDualLattice Λ) W)] :
    DiscreteTopology (orthogonalLatticeImage Λ W) := by
  have hdis : DiscreteTopology (euclideanDualLattice (latticeSection (euclideanDualLattice Λ) W)) :=
    euclideanDualLattice_discrete _
  have hd : IsDiscrete (euclideanDualLattice (latticeSection (euclideanDualLattice Λ) W) : Set W) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr hdis
  exact isDiscrete_iff_discreteTopology.mp (hd.mono (orthogonalLatticeImage_le_dual_section Λ W))

theorem orthogonalLatticeImage_full (Λ : Submodule ℤ E) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] (W : Submodule ℝ E) [DiscreteTopology (orthogonalLatticeImage Λ W)] :
    IsZLattice ℝ (orthogonalLatticeImage Λ W) := by
  constructor
  change span ℝ (W.orthogonalProjectionOnto.toLinearMap '' (Λ : Set E)) = ⊤
  rw [Submodule.span_image, IsZLattice.span_top, Submodule.map_top]
  apply LinearMap.range_eq_top.mpr
  intro w
  refine ⟨w.val, ?_⟩
  apply Subtype.ext
  exact W.starProjection_eq_self_iff.mpr w.property

end Erdos3

end

section

namespace Erdos3

variable (ι : Type*) [Fintype ι]

noncomputable def standardEuclideanLattice : Submodule ℤ (EuclideanSpace ℝ ι) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)

instance standardEuclideanLattice_discrete : DiscreteTopology (standardEuclideanLattice ι) :=
  inferInstanceAs (DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)))

instance standardEuclideanLattice_full : IsZLattice ℝ (standardEuclideanLattice ι) :=
  inferInstanceAs (IsZLattice ℝ (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)))

theorem mem_standardEuclideanLattice (x : EuclideanSpace ℝ ι) :
    x ∈ standardEuclideanLattice ι ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = x i := by
  change x ∈ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) ↔ _
  rw [(EuclideanSpace.basisFun ι ℝ).toBasis.mem_span_iff_repr_mem ℤ x]
  simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  rfl

noncomputable def standardEuclideanPoint (z : ι → ℤ) : standardEuclideanLattice ι :=
  ⟨WithLp.toLp 2 (fun i => (z i : ℝ)), (mem_standardEuclideanLattice ι _).mpr (fun i => ⟨z i, rfl⟩)⟩

@[simp]
theorem standardEuclideanPoint_apply (z : ι → ℤ) (i : ι) :
    (standardEuclideanPoint ι z : EuclideanSpace ℝ ι) i = (z i : ℝ) := rfl

theorem standardEuclideanPoint_bijective : Function.Bijective (standardEuclideanPoint ι) := by
  constructor
  · intro z w h
    funext i
    have hi := congrArg (fun x : standardEuclideanLattice ι => (x : EuclideanSpace ℝ ι) i) h
    exact Int.cast_injective (α := ℝ) hi
  · intro x
    choose z hz using (mem_standardEuclideanLattice ι (x : EuclideanSpace ℝ ι)).mp x.property
    refine ⟨z, ?_⟩
    apply Subtype.ext
    ext i
    exact hz i

noncomputable def standardEuclideanEquiv : (ι → ℤ) ≃ standardEuclideanLattice ι :=
  Equiv.ofBijective (standardEuclideanPoint ι) (standardEuclideanPoint_bijective ι)

theorem standardEuclideanLattice_self_dual :
    euclideanDualLattice (standardEuclideanLattice ι) = standardEuclideanLattice ι := by
  ext x
  rw [mem_euclideanDualLattice, mem_standardEuclideanLattice]
  constructor
  · intro hx i
    have hi : EuclideanSpace.basisFun ι ℝ i ∈ standardEuclideanLattice ι :=
      Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := hx _ hi
    exact ⟨n, by simpa only [EuclideanSpace.inner_basisFun_real] using hn.symm⟩
  · intro hx y hy
    choose a ha using hx
    choose b hb using (mem_standardEuclideanLattice ι y).mp hy
    refine ⟨∑ i, a i * b i, ?_⟩
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp only [Int.cast_sum, Int.cast_mul, ha, hb]
    apply Finset.sum_congr rfl
    intro i _
    ring

end Erdos3

end

section

namespace Erdos3

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def orthogonalLatticeProjection (Λ : Submodule ℤ E) (W : Submodule ℝ E) :
    Λ →ₗ[ℤ] orthogonalLatticeImage Λ W :=
  ((W.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ).comp Λ.subtype).codRestrict
    (orthogonalLatticeImage Λ W) (fun x => ⟨x.val, x.property, rfl⟩)

theorem orthogonalLatticeProjection_surjective (Λ : Submodule ℤ E) (W : Submodule ℝ E) :
    Function.Surjective (orthogonalLatticeProjection Λ W) := by
  rintro ⟨y, x, hx, hxy⟩
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩

noncomputable def orthogonalLatticeKernelEquiv (Λ : Submodule ℤ E) (W : Submodule ℝ E) :
    latticeSection Λ Wᗮ ≃ₗ[ℤ] LinearMap.ker (orthogonalLatticeProjection Λ W) where
  toFun x := ⟨⟨x.val.val, x.property⟩, Subtype.ext
    (W.orthogonalProjectionOnto_eq_zero_iff.mpr x.val.property)⟩
  invFun x := ⟨⟨x.val.val, W.orthogonalProjectionOnto_eq_zero_iff.mp
    (congrArg Subtype.val (show orthogonalLatticeProjection Λ W x.val = 0 from x.property))⟩,
    x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem exists_orthogonal_lattice_split_basis {I J : Type*}
    (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bK : Basis I ℤ (latticeSection Λ Wᗮ)) (bP : Basis J ℤ (orthogonalLatticeImage Λ W)) :
    ∃ b : Basis (I ⊕ J) ℤ Λ,
      (∀ i, (b (Sum.inl i) : E) = (bK i).val.val) ∧
      (∀ j, W.orthogonalProjectionOnto (b (Sum.inr j) : E) = (bP j).val) := by
  let : Free ℤ (orthogonalLatticeImage Λ W) := Free.of_basis bP
  obtain ⟨b, hK, hP⟩ := exists_basis_of_surjection (orthogonalLatticeProjection Λ W)
    (orthogonalLatticeProjection_surjective Λ W) (bK.map (orthogonalLatticeKernelEquiv Λ W)) bP
  refine ⟨b, ?_, ?_⟩
  · intro i
    rw [hK]
    rfl
  · intro j
    exact congrArg Subtype.val (hP j)

end Erdos3

end

section

namespace Erdos3

open Module Submodule

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def integerBasisOfReal (Λ : Submodule ℤ E) (b : Basis I ℝ E)
    (hb : span ℤ (Set.range b) = Λ) : Basis I ℤ Λ :=
  (b.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hb)

theorem integerBasisOfReal_apply (Λ : Submodule ℤ E) (b : Basis I ℝ E)
    (hb : span ℤ (Set.range b) = Λ) (i : I) : (integerBasisOfReal Λ b hb i).val = b i := by
  simp only [integerBasisOfReal, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Basis.restrictScalars_apply]

theorem integerBasisOfReal_synthesis [Fintype I] (Λ : Submodule ℤ E) (b : Basis I ℝ E)
    (hb : span ℤ (Set.range b) = Λ) (z : I → ℤ) :
    ((integerBasisOfReal Λ b hb).equivFun.symm z).val =
      b.equivFun.symm (fun i => (z i : ℝ)) := by
  simp only [integerBasisOfReal, Basis.map_equivFun, LinearEquiv.trans_symm,
    LinearEquiv.symm_symm, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]
  exact latticeBasisEquiv_synthesis (span ℤ (Set.range b)) b rfl z

noncomputable def standardEuclideanLinearEquiv (J : Type*) [Fintype J] :
    (J → ℤ) ≃ₗ[ℤ] standardEuclideanLattice J :=
  ((EuclideanSpace.basisFun J ℝ).toBasis.restrictScalars ℤ).equivFun.symm

theorem standardEuclideanLinearEquiv_apply (J : Type*) [Fintype J] (z : J → ℤ) (i : J) :
    (standardEuclideanLinearEquiv J z).val i = (z i : ℝ) := by
  have h := latticeBasisEquiv_coordinates (standardEuclideanLattice J)
    (EuclideanSpace.basisFun J ℝ).toBasis rfl z i
  have he : (latticeBasisEquiv (standardEuclideanLattice J)
      (EuclideanSpace.basisFun J ℝ).toBasis rfl z).val =
      (standardEuclideanLinearEquiv J z).val := rfl
  rw [he] at h
  simpa only [Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr] using h

theorem standardEuclideanLinearEquiv_eq_point (J : Type*) [Fintype J] (z : J → ℤ) :
    standardEuclideanLinearEquiv J z = standardEuclideanPoint J z := by
  apply Subtype.ext
  ext i
  exact standardEuclideanLinearEquiv_apply J z i

end Erdos3

end

section

namespace Erdos3

variable (J : Type*) [Fintype J]

def standardLatticeSmallBox : Set (EuclideanSpace ℝ J) :=
  {x | ∀ i, |x i| < 1 / 2}

theorem standardLatticeSmallBox_isOpen : IsOpen (standardLatticeSmallBox J) := by
  unfold standardLatticeSmallBox
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (by fun_prop) continuous_const

theorem standardLatticeSmallBox_separates
    {x y : EuclideanSpace ℝ J} (hx : x ∈ standardLatticeSmallBox J)
    (hy : y ∈ standardLatticeSmallBox J) (hxy : x - y ∈ standardEuclideanLattice J) : x = y := by
  ext i
  obtain ⟨n, hn⟩ := (mem_standardEuclideanLattice J (x - y)).mp hxy i
  change (n : ℝ) = x i - y i at hn
  have hxi := abs_lt.mp (hx i)
  have hyi := abs_lt.mp (hy i)
  have hnlo : (-1 : ℝ) < n := by linarith
  have hnhi : (n : ℝ) < 1 := by linarith
  have hnlo' : (-1 : ℤ) < n := by exact_mod_cast hnlo
  have hnhi' : n < (1 : ℤ) := by exact_mod_cast hnhi
  have hn0 : n = 0 := by omega
  exact sub_eq_zero.mp (by simpa only [hn0, Int.cast_zero] using hn.symm)

end Erdos3

end

section

namespace Erdos3

open Module

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def orthogonalSectionKernelEquiv (Λ : Submodule ℤ E) (W : Submodule ℝ E) :
    latticeSection Λ W ≃ₗ[ℤ] LinearMap.ker (orthogonalLatticeProjection Λ Wᗮ) where
  toFun x := ⟨⟨x.val.val, x.property⟩,
    Subtype.ext (W.orthogonalProjectionOnto_orthogonal_apply_eq_zero x.val.property)⟩
  invFun x := ⟨⟨x.val.val, by
    have h := Wᗮ.orthogonalProjectionOnto_eq_zero_iff.mp
      (congrArg Subtype.val (show orthogonalLatticeProjection Λ Wᗮ x.val = 0 from x.property))
    change x.val.val ∈ Wᗮᗮ at h
    rwa [W.orthogonal_orthogonal] at h⟩, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def latticeLiftSection (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bP : Basis J ℤ (orthogonalLatticeImage Λ Wᗮ)) :
    orthogonalLatticeImage Λ Wᗮ →ₗ[ℤ] Λ :=
  basisSurjectionSection (orthogonalLatticeProjection Λ Wᗮ)
    (orthogonalLatticeProjection_surjective Λ Wᗮ) bP

theorem latticeLiftSection_rightInverse (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bP : Basis J ℤ (orthogonalLatticeImage Λ Wᗮ)) (x : orthogonalLatticeImage Λ Wᗮ) :
    orthogonalLatticeProjection Λ Wᗮ (latticeLiftSection Λ W bP x) = x :=
  basisSurjectionSection_rightInverse _ _ _ _

variable [Fintype I] [Fintype J]

noncomputable def latticeIntegerLift (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bP : Basis J ℤ (orthogonalLatticeImage Λ Wᗮ)) : (J → ℤ) →ₗ[ℤ] Λ :=
  (latticeLiftSection Λ W bP).comp bP.equivFun.symm.toLinearMap

theorem latticeIntegerLift_projection (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bP : Basis J ℤ (orthogonalLatticeImage Λ Wᗮ)) (z : J → ℤ) :
    Wᗮ.orthogonalProjectionOnto (latticeIntegerLift Λ W bP z).val = (bP.equivFun.symm z).val :=
  congrArg Subtype.val (latticeLiftSection_rightInverse Λ W bP (bP.equivFun.symm z))

noncomputable def latticeSignedCoordinates (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bW : Basis I ℤ (latticeSection Λ W)) (bP : Basis J ℤ (orthogonalLatticeImage Λ Wᗮ)) :
    Λ ≃ₗ[ℤ] (J → ℤ) × (I → ℤ) :=
  signedSplitCoordinates (orthogonalLatticeProjection Λ Wᗮ) (latticeLiftSection Λ W bP)
    (latticeLiftSection_rightInverse Λ W bP) (bW.map (orthogonalSectionKernelEquiv Λ W)) bP

theorem latticeSignedCoordinates_fst (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bW : Basis I ℤ (latticeSection Λ W)) (bP : Basis J ℤ (orthogonalLatticeImage Λ Wᗮ)) (x : Λ) :
    (latticeSignedCoordinates Λ W bW bP x).1 =
      -(bP.equivFun (orthogonalLatticeProjection Λ Wᗮ x)) := rfl

theorem latticeSignedCoordinates_symm_apply (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bW : Basis I ℤ (latticeSection Λ W)) (bP : Basis J ℤ (orthogonalLatticeImage Λ Wᗮ))
    (z : J → ℤ) (w : I → ℤ) :
    ((latticeSignedCoordinates Λ W bW bP).symm (z, w)).val =
      (bW.equivFun.symm w).val.val - (latticeIntegerLift Λ W bP z).val := by
  rw [latticeSignedCoordinates, signedSplitCoordinates_symm_apply]
  simp only [Submodule.coe_sub, Basis.map_equivFun, LinearEquiv.trans_symm,
    LinearEquiv.symm_symm, LinearEquiv.trans_apply]
  rfl

theorem latticeSignedCoordinates_reconstruction (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (bW : Basis I ℤ (latticeSection Λ W)) (bP : Basis J ℤ (orthogonalLatticeImage Λ Wᗮ)) (x : Λ) :
    x.val + (latticeIntegerLift Λ W bP (latticeSignedCoordinates Λ W bW bP x).1).val =
      (bW.equivFun.symm (latticeSignedCoordinates Λ W bW bP x).2).val.val := by
  have h := latticeSignedCoordinates_symm_apply Λ W bW bP
    (latticeSignedCoordinates Λ W bW bP x).1 (latticeSignedCoordinates Λ W bW bP x).2
  change ((latticeSignedCoordinates Λ W bW bP).symm (latticeSignedCoordinates Λ W bW bP x)).val = _ at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact eq_sub_iff_add_eq.mp h

end Erdos3

end

section

namespace Erdos3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

noncomputable def projectedLatticeLift (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (z : orthogonalLatticeImage Λ Wᗮ) : Λ :=
  (orthogonalLatticeProjection_surjective Λ Wᗮ z).choose

theorem projectedLatticeLift_projection (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (z : orthogonalLatticeImage Λ Wᗮ) :
    Wᗮ.orthogonalProjectionOnto (projectedLatticeLift Λ W z).val = z.val :=
  congrArg Subtype.val (orthogonalLatticeProjection_surjective Λ Wᗮ z).choose_spec

noncomputable def latticeSheetPoint (W : Submodule ℝ E) (z : Wᗮ) (u : W) : E :=
  u.val + z.val

theorem latticeSheetPoint_projection (W : Submodule ℝ E) (z : Wᗮ) (u : W) :
    W.orthogonalProjectionOnto (latticeSheetPoint W z u) = u := by
  change W.orthogonalProjectionOnto (u.val + z.val) = u
  rw [map_add, W.orthogonalProjectionOnto_apply_of_mem_orthogonal z.property, add_zero]
  exact Subtype.ext (W.starProjection_eq_self_iff.mpr u.property)

theorem latticeSheetPoint_projection_orthogonal (W : Submodule ℝ E) (z : Wᗮ) (u : W) :
    Wᗮ.orthogonalProjectionOnto (latticeSheetPoint W z u) = z := by
  change Wᗮ.orthogonalProjectionOnto (u.val + z.val) = z
  rw [map_add, W.orthogonalProjectionOnto_orthogonal_apply_eq_zero u.property, zero_add]
  exact Subtype.ext (Wᗮ.starProjection_eq_self_iff.mpr z.property)

noncomputable def projectedLatticeShift (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (z : orthogonalLatticeImage Λ Wᗮ) : W :=
  W.orthogonalProjectionOnto (projectedLatticeLift Λ W z).val

noncomputable def latticeSheetQuotient (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (z : orthogonalLatticeImage Λ Wᗮ) (u : W) : W ⧸ (latticeSection Λ W).toAddSubgroup :=
  QuotientAddGroup.mk (u - projectedLatticeShift Λ W z)

theorem latticeSheetPoint_reconstruction (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    (z : orthogonalLatticeImage Λ Wᗮ) (u : W) :
    latticeSheetPoint W z.val u =
      (u - projectedLatticeShift Λ W z).val + (projectedLatticeLift Λ W z).val := by
  have hs := W.starProjection_add_starProjection_orthogonal (projectedLatticeLift Λ W z).val
  change (projectedLatticeShift Λ W z).val +
    (Wᗮ.orthogonalProjectionOnto (projectedLatticeLift Λ W z).val).val = _ at hs
  rw [projectedLatticeLift_projection] at hs
  change u.val + z.val.val = (u.val - (projectedLatticeShift Λ W z).val) + _
  calc
    _ = (u.val - (projectedLatticeShift Λ W z).val) +
        ((projectedLatticeShift Λ W z).val + z.val.val) := by abel
    _ = _ := by rw [hs]

theorem latticeSheetPoint_sub_mem_of_quotient_eq (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    {z w : orthogonalLatticeImage Λ Wᗮ} {u v : W}
    (h : latticeSheetQuotient Λ W z u = latticeSheetQuotient Λ W w v) :
    latticeSheetPoint W z.val u - latticeSheetPoint W w.val v ∈ Λ := by
  have hm := QuotientAddGroup.eq_iff_sub_mem.mp h
  change ((u - projectedLatticeShift Λ W z) - (v - projectedLatticeShift Λ W w)).val ∈ Λ at hm
  have hl := Λ.sub_mem (projectedLatticeLift Λ W z).property (projectedLatticeLift Λ W w).property
  rw [latticeSheetPoint_reconstruction, latticeSheetPoint_reconstruction]
  convert Λ.add_mem hm hl using 1
  simp only [Submodule.coe_sub]
  abel

theorem latticeSheetQuotient_injective_on_region (Λ : Submodule ℤ E) (W : Submodule ℝ E)
    {Ω : Set E}
    (hΩ : ∀ x ∈ Ω, ∀ y ∈ Ω, x - y ∈ Λ → x = y)
    {z w : orthogonalLatticeImage Λ Wᗮ} {u v : W}
    (hu : latticeSheetPoint W z.val u ∈ Ω) (hv : latticeSheetPoint W w.val v ∈ Ω)
    (h : latticeSheetQuotient Λ W z u = latticeSheetQuotient Λ W w v) : z = w ∧ u = v := by
  have he := hΩ _ hu _ hv (latticeSheetPoint_sub_mem_of_quotient_eq Λ W h)
  constructor
  · apply Subtype.ext
    simpa only [latticeSheetPoint_projection_orthogonal] using
      congrArg Wᗮ.orthogonalProjectionOnto he
  · simpa only [latticeSheetPoint_projection] using congrArg W.orthogonalProjectionOnto he

end Erdos3

end

section

namespace Erdos3

open Module Submodule
open MeasureTheory

theorem normalizedLatticeSheet_point {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (Λ : Submodule ℤ Wᗮ) (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = Λ) (z : Fin n → ℤ) (u : W) :
    latticeSheetPoint W (latticeBasisEquiv Λ b hb z).val u =
      (normalizedOrthogonalChart W b).symm (u, fun i => (z i : ℝ) / (basisAxisScale b i : ℝ)) := by
  apply (normalizedOrthogonalChart W b).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, normalizedOrthogonalChart_apply,
    latticeSheetPoint_projection, latticeSheetPoint_projection_orthogonal]
  refine Prod.ext rfl ?_
  funext i
  change b.equivFun (latticeBasisEquiv Λ b hb z).val i / (basisAxisScale b i : ℝ) =
    (z i : ℝ) / (basisAxisScale b i : ℝ)
  rw [latticeBasisEquiv_coordinates]

theorem normalizedLatticeSheet_tsum_volume {E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (W : Submodule ℝ E) (Λ : Submodule ℤ Wᗮ) (b : Basis (Fin n) ℝ Wᗮ)
    (hb : span ℤ (Set.range b) = Λ) (Ω : Set E) :
    (∑' z : Λ, volume {u : W | latticeSheetPoint W z.val u ∈ Ω}) =
      ∑' z : Fin n → ℤ, volume {u : W |
        (normalizedOrthogonalChart W b).symm
          (u, fun i => (z i : ℝ) / (basisAxisScale b i : ℝ)) ∈ Ω} := by
  have h := (latticeBasisEquiv Λ b hb).tsum_eq
    (fun z => volume {u : W | latticeSheetPoint W z.val u ∈ Ω})
  simp_rw [normalizedLatticeSheet_point W Λ b hb] at h
  exact h.symm

end Erdos3

end

end OAI
end

